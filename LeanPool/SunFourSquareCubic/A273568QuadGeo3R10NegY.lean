/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R10Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R10.NegY
/-- Packed bitset 0 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask0 : Nat := sunMask% [
  "2ffa81affaf92ffa4ffffe45fffa0f7ffb91affa8f2ffec3fffb1f2ffe21ffff57fffff56ffa01fffa5d3f",
  "fb31ffff55affa21bffb813f328f7f464d3ff209ffffffff020f7f03f93ff20f7f064f3f0a19ffffffff4f",
  "4dffffffff8a89ff021d3f0e69ff03193f0a393f2389ffffff3ff3333ff333bff773fffbbffff3333ff3ff",
  "7ff7773ffbf33ffb73ffff77fffffffff333fff33f7fff77fff33f3ff3b3bfffbbffffffff47556ff6f7ef",
  "f655ffcedf6f4655ffffffffdedf6f4f756f6e55ff4655ef477fff6755ff565dfff675ffcedd6f46757f67",
  "d5ff3f81ff0f01ffff01ff0f01ff0f0fff0f05ffff1fff1ff3ff0f13ff2f01ff4f55ff2f21ff4f21ff0f1d",
  "ff0f21ffcfddff2f31ffaf812f26a36f67672ff2a3af2227ff262f6f22f32ff22f2f26e32f2a3b3fbb37ef",
  "6667ff23236f2223ff223f6fa223ff6677bfbbbbbfabeb6fefcf6f4f67ffffffff4fc7ff6fff6f4ff77fff",
  "5f6f4f576f4ff76f6f47ffcfcfffffff6f4fc7ff4f5f6f4f67ff4ff76f4f777f6fc72ff2812ff6032ff205",
  "fffffffff20f6ffa012ffa0f6ff64b2ffa116ffe45eff7c5aff3016ff241fff31d3ff339fffa11aff2217f",
  "f7c5ff2f81ff0f012fff41af0f85ff0f1f6f0f2f2fff0f3f1f532f0f112f2f01ef4f45af0f016f0f09ff8f",
  "9f3f1f31ff0f11ffffff3faf81affa892fc20f2ff201ff4f01ffc21f6f62012ff20f2f46472f4a112ffa09",
  "ff4645af43016f4201ff4f9d2f5261ffc2112f4221g114/af22c9af020d2ff209ef02f9ff820f6f22f9aff",
  "a8f3f17fbffffffff2af9efceddbf333bffffffff021d2ff62bff0239ef8aa9ff2389ffffff6f46f7fff6c",
  "7ef46c7ffffcf6f46d76ff6cf6f46c76f4ed76feec7ef46cfff67c76f4fd7ff46df6ff6e7ff4ff76f46e77",
  "f67e72ffa812f8a8f2fff03ffffffff1b3f6f2a012ffb8f2f0ec3ff0a912fab05ef4e45af2f21ef0a01ff0",
  "a1d2ffe23ff0a152f1a21bf2b8fffffff6f0303fff203ef8201ff0a0f6f02036ff2ff6f0743g12/ef4645f",
  "f03256f0201ff8a9d6f12f1ff82116f222f7f33916f66c56f56c56ff655ff66e7ff46cf6f4e456ff64f6f4",
  "647ef6e776f6e67ff5757ef675d6f4645ff565dffffffff46557fd7757f67c52f22f12f22112ff221fffff",
  "ffff20f6f6201ffffff2f27432faf912f2a21eff645ef23216f3201ffffff2fa223ff66552f22213f23812",
  "ff2812f12012ff205af13a1ff9affffffff2fff2fff564b2f1f116f3e01ef564faf33f36f9211fff31daf1",
  "2f1ff16116f5f653f33836f66c5efeecd6ff745ef6655ff66ff6f666feff64f6f66c76f6f776f6e45ff775",
  "5ef77456f6745ffeefd6f66e5ff66557f77777f67c5ffffff2f02016ff205ef46c5g12/2ff20f3f17532f0",
  "f112f2b01ef46c5af03016f4fffff9a9d3f1331ff0311ffffffbf2383ff2289ff220dfff2abff3b1ffffff",
  "fff220bfff68fff2f4bff3b39ff2b09ff6e4dffa309ffffffff3fffff266fffa23bfff339ffa3a92f26a72",
  "f8623fffeabaf062fffffffff66232ff62fff37732f0e372f2f23ff5777af07236f0623g14/c6336f4f67f",
  "fffff2f32a13f131fffffffaf2623ffff1f6f0a016ff20fffffff2f0a916f2a01ef4e45af0381ef021fff4",
  "65f2f0325ff82312f2321ff2381afaa99af8a99affaebaf8ac9ff8a8fffffffeffaafef8ecbefeefdafaa8",
  "9ffdecdaffbf9ef8a89ff8a9daf8ef9ff8a99ffeaabbfbb9g109/7ff7dd2f03893ff399af12f9ff22af7f1",
  "3992ff28f2f0edb2f2abb2ffad9ef46cdaf0789ff0689ff0f9fffffffff0af96f02a93faf892f2ac16f0ac",
  "12ffec1ef4fcfff5fdf6f4ac56ffacf2f0efb2f0aff2f2ac1ffdfd5af0bc1ffffffff4afd2f4ae1ff0fd13",
  "f0ae13f2bc1ffffff6fcf656fff45ef4f47ff7f6f7f5fd5efffcfffffff6f4f756fff45ef4f55efcfedff4",
  "f45ff4f5d6f4f65ff4f756f4f657fefdg109/2f62e36fa241fff241af0241ff12ff6f02412ff64f2ff6432",
  "f8af12f2a41ef5645ffffff7f1351ff025d2f0261ff02512f0261bf23c1"]

/-- Packed bitset 1 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask1 : Nat := sunMask% [
  "2ffa81affaf92ffa0ffffe45fffa0f7ffb11affa8f2ffe43fffb1f2ffa01ffff57fffff56ffa01fffa1d3f",
  "fb31ffff552ffa213ffb813f328f7f464d3ff209ffffffff020f7f03f93ff20f3f064b3f0a19ffffffff4f",
  "4dffffffff8a89ff021d3f0229ff03193f02393f2389ffffff3ff3333ff333bff333fffbbf7ff3333ff3ff",
  "7ff7773ffbf33ffb33fff777fffffffff333fff33f7ff777fff33f3ff333bffbbbffffffff47556ff677ef",
  "f655ffcedf6f4655ffffffffdedf6f4f556f6e55ff4655ef475fff4755ff565dfff675ffcedd6f46757f67",
  "d5ff3f81ff0f01ffff01ff0f01ff0f0fff0f01ffff1fff1ff3ff0f13ff2f01ff4f55ff0f01ff0f01ff0f1d",
  "ff0f21ffcfddff0f31ff2f812f22a36f67672ff223af2223ff222f6f22f32ff22f2f26632f2a333f3b33ef",
  "6667ff23236f2223ff223f2f2223ff6677bfbbbbbfabab6f6fc76f4f47ffffffff4f47ff6fff6f4ff77fff",
  "5f6f4f576f4ff76f6f47ffcfcfffffff6f4f47ff4f5f6f4f67ff4ff76f4f777f6fc72ff2812ff2032ff201",
  "fffffffff20f6ff2012ff20f2ff6432ffa116ffe45eff745aff3016ff201fff31d3ff331fff2112ff2217f",
  "f7c5ff2f81ff0f012fff01af0f01ff0f1f6f0f0f2fff0f3f1f532f0f112f2f01ef4f45af0f016f0f01ff8f",
  "9f3f1f31ff0f11ffffff3f2f81affa892f420f2ff201ff4f01ff421f6f42012ff20f2f46432f4a112ffa01",
  "ff4645af43016f4201ff4f1d2f5221ff42112f4221g114/2f22892f02092ff209af02f9ff020f6f02f9aff",
  "a8f3f17fbffffffff2af9efceddbf333bffffffff021d2ff22bff0219af8aa9ff2389ffffff6f46f7fff6c",
  "7ef46c7ffffcf6f46d76ff6cf6f46c76f4ed76f6ec7ef46cfff47c76f4fd7ff46df6ff6e7ff4ff76f46e77",
  "f67e72ffa812f0a0f2fff03ffffffff1b1f6f0a012ffb0f2f0e43ff0a112f2b01ef4e45af0f016f0a01ff0",
  "a1d2ffa23ff0a112f1a213f2b8fffffff6f0303fff203ef0201ff020f6f02036ff2ff6f0743g12/ef4645f",
  "f03016f0201ff8a9d6f12f1ff02116f022f7f33916f66c56f56456ff655ff6667ff464f6f46456ff64f6f4",
  "6476f6e776f6e67ff5757ef47556f4645ff565dffffffff46557f57757f67c52f22f12f22112ff201fffff",
  "ffff20f6f2201ffffff2f27432f2f112f2a01ef7645af23016f3201ffffff2f2223ff66552f22213f23812",
  "ff2812f12012ff201af1301ff9affffffff2fff0fff16432f1f112f3a01ef564faf33f36f1211fff31d2f1",
  "2f1ff12116f5f653f33836f66c5efeecd6ff745ef6655ff66ff6f66676ff64f6f66476f6f776f6e45ff775",
  "5ef77456f6745ffeedd6f6665ff66557f77777f67c5ffffff2f02012ff201ef4645g12/2ff20f3f17532f0",
  "f112f2b01ef4645af03016f0fffff9a9d3f1331ff0311ffffff3f2383ff2289ff2209fff22bff331ffffff",
  "fff220bfff20fff2f4bff3b19ff2b09ff664dff2309ffffffff3fffff222fff223bfff339ff23a92f26a32",
  "f0623fffeabaf062fffffffff06232ff62fff17732f0e332f2f23ff5777af07236f0623g14/06336f4f67f",
  "fffff2f32813f131fffffffaf2223ffff1f6f02012ff20fffffff2f0a112f2a01ef4645af03016f021fff4",
  "65f2f0321ff02312f0321ff2381afaa99af8a99affaabaf8a89ff8a8fffffffaffaafaf8ecbefcefdafaa8",
  "9ffdecdaffbf9ef8a89ff8a9daf8af9ff8a99ffaaabbfbb9g109/7f77dd2f03893ff399af12f9ff22af7f1",
  "3992ff28f2f06db2f2abb2ffa99ef46cdaf0389ff0289ff0f9fffffffff02b92f02a93f2f892f2ac12f0ac",
  "12ffac1ef4fcfff5fdf6f0ac12ffacf2f0ef32f0adf2f2ac1ff5fd5af0bc1ffffffff0add2f0ae1ff0fd13",
  "f0ae13f2bc1ffffff6f4f456fff45ef4f47ff7f6f7f5f55efffcfffffff6f4f556fff45ef4f55efcfcdff4",
  "f45ff4f5d6f4f65ff4f756f4f657f6fdg109/2f22c32f0241fff241af0241ff12ff6f02412ff24f2ff6432",
  "f0af12f2a41ef5645ffffff7f1351ff025d2f0261ff02512f02613f23c1"]

/-- Packed bitset 2 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask2 : Nat := sunMask% [
  "g15/bg19/bbffbffbg16/7fffff7fffffffffbf7ffffffbffffbg15/bf3fff7g11/bag10/7g11/3ffffef6",
  "g17/6g15/efffffeffbfffffffffb3fffffeg16/37fbff7fbg12/bff3ffffff77fffbffbffbf3ffff77fff",
  "ffffffbb7g29/bg15/7g18/7g40/77g11/7g10/77g11/eg11/bfffbfffffff7fffff3fffff3fffffffffbf",
  "bfffbf6g11/6fffff2fffffffffbf2g17/efffafafffffffefffafffag14/befffafafafe7ffafffbfff77",
  "effff7ffefefefafafffffffffbf7bg16/ebffffeg35/7fffff77g16/eg11/e7ffffffefffeg18/7g112/e",
  "7ffffffefffffafbg21/bfbff3ffffbfffbff3ffffffefff67efff2g11/7fffbg20/bffffffeffbfbffeff",
  "ffff7fffffffbg14/effffffffbfff7f7efffffeff7f7ffefffeg135/eg10/bbbg18/bffbbfbfbffbg12/e",
  "g23/bfffebffbfffefffeffffbfbg18/eg17/efffefffffefffeg37/eg142/7abfffffbffff7fffff3bfff",
  "3ffffffe3g16/67fffffffffbag12/bfff3fffffb6ffffbg112/a7g11/7eg18/bffffffffafe3ffffbfffa",
  "fe3ffffefffeff7ffb7bfffffffffafabfff7ffffffafffffebffffeg11/efeg17/eg21/e7ffffefefffff",
  "effff7ffffffeg11/efffefffffefffeff7g10/7fffeg19/7fffefffffeg13/77g20/eg13/7ffffff7g16/",
  "eg19/bffbafbffffbffffbfbfffebg10/eg22/bg13/bffabfbfffffffffbfbg17/bg15/bffffabfbffffff",
  "ffeg17/efffffbbg11/bg18/bfag15/2fffff3fffff7fffffbfbfff7fffff7fefff6fffff3g19/efffeg25",
  "/afag13/2fefff2fffffffffafbfffff6fffff7fffffffefff3fffefffafafafffffffafffafffffeg13/e",
  "fffefeg17/efffffefefeg11/efffffeg15/efffefeg13/eg133/eg17/efffefffeg15/eg39/efffffffff",
  "efe7g10/ebg26/bffbffafffbfabeffffff7eg13/efffafeffbffbg13/ebg16/6g11/7fffffffefffeg17/",
  "6fffff7fefffeg25/efffeg117/eff3g10/6bbffffbg12/bfffffbfff7bffbfffffef77ffff67g14/effff",
  "faf6bffffffbfffefffffef"]

/-- Packed bitset 3 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask3 : Nat := sunMask% [
  "g42/bg16/7g17/7g11/bg21/7g11/bg64/effffffffbfffffffffbg23/3ffbffffbg12/bff3g19/bg15/bg",
  "47/7g83/7g118/efffffffffeg29/efeg14/7g95/7g29/7ffffffeg136/7ffffffeg34/7g18/effff7eg50",
  "/bfbfffffffff7g31/bffffffefffffeff7f7ffffffeg148/bg78/eg242/7fbfffffbg15/3g35/bg17/7ff",
  "fffbg118/a7g11/7g19/bffffffffaff3ffffffffeg14/7ffb7g10/bffffff7g73/7g12/eg37/eff7g38/e",
  "g105/bffffbffffffbg38/bg16/ebfbfffffffffbg19/bg20/effbg33/bg32/bg35/bg11/eg29/eg29/bg5",
  "3/efffffffefffffbfffffffffeg23/eg247/eg65/eg41/bfffffffffbfebffffffffeg13/efffefffffff",
  "bg236/3g11/bbffffbg12/bg49/bffbg18/"]

/-- Packed bitset 4 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask4 : Nat := sunMask% [
  "g15/bg20/bffbffbg16/7g15/bffffffffbg38/bag22/3g40/efffffeg12/bg23/37fbff7fbg12/bff3fff",
  "ffff7g11/3g15/bbg119/7g23/eg11/bg11/7fffffbfffffbg17/6g11/efffffag33/efefffffffefffeg2",
  "3/efefeg13/77ffffffffefeg257/e7ffffffefffffbg23/bfbff3g11/3ffffffefff67ffffag11/7fffbg",
  "30/bfbfffffffff7g31/bffffffeg13/efffeg215/bfffeg250/7abfffffbffff7fffffbffff3g35/bag22",
  "/bg118/a7g11/7g19/bffffffffaff3ffffffffeff3ffffffffeff7ffbg11/affffff7g18/eg79/eg167/b",
  "ffbafbffffbffffffbfffebg50/ebg11/bg40/eg11/eg17/eg37/bfbg21/7g13/bfff7fffffffefffeg25/",
  "eg69/6g21/efffffffefffffffeg23/efffeg41/eg21/eg175/efffeg65/eg41/bfffffffffbfebfffffff",
  "feg13/efffafefffffbg31/6g11/7g11/eg17/6fffffffefffeg150/3g12/bffffbg12/bg49/bg21/"]

/-- Packed bitset 5 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask5 : Nat := sunMask% [
  "g15/bg19/bfffbffbg32/bf7g11/bg15/bf3g39/3g46/effbg10/3g22/37ffff7fbg12/bff3g17/bg17/bg",
  "31/bg88/7g11/7g23/bg17/bfffffbg15/bf6g65/ag18/bffffafaffff7g10/7g29/7bg17/bg221/7g14/b",
  "g23/bff3ffffffffbg13/77g16/7g31/effffbg17/bg30/eg17/eg327/eg143/abfffffbg10/bffffbffff",
  "fffbg27/bg24/effffbg112/a7g12/eg18/bffffffffaff3ffffffffafefffffffffeff7ffb7g10/afabff",
  "f7ffffffag65/eg18/7g174/bffbefbffffbffffffbfffeg34/bg16/abg11/bg40/abg10/eg17/efffffbb",
  "g30/bfbg15/bfffff7g13/bfff7fffffffefff7g25/efffeg65/eg21/efffefffefffffffefffeg19/efff",
  "eg41/eg21/eg19/eg155/efffeg55/efffffffffeff7g11/bg26/bffbffffffbfabffffffffeg13/efffef",
  "effbffbg14/bg16/6g11/7g29/6fffffffeg29/efffeg120/3g12/bffffbg12/bg19/ef7g27/af6bg10/ef",
  "ffffff"]

/-- Packed bitset 6 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask6 : Nat := sunMask% [
  "g35/bffffffbg46/bg17/3g39/3g49/bfffffffffbg23/3ffbg17/bff3g14/bffbg17/bg31/bg251/befff",
  "ffaffff7ffffffbfffffeg28/bg17/bg221/7ffffffeg34/7g18/effff7eg40/bffffffeffffbffeg29/eg",
  "12/7ffefffffeff7ffffffffeg148/bg21/bg20/eg31/bfffeg47/eg13/eg182/bfffffbg15/bfffffffbg",
  "27/bg23/bfffffbg112/a7g31/bffffffffaff3ffffffffeg14/7ffb7g10/bffbfff7g124/eff7g38/efff",
  "ffeg56/7g42/bffffbffffffbg38/bg16/ebg11/bg35/bffffebg35/bg32/bg35/bg11/eg29/eg29/bfag1",
  "5/eg13/ag29/efffffbfffffffffeg55/eg207/efffffffeg15/eg101/bffbffffffffeg17/eg119/eg124",
  "/3g12/bffffbg12/bfffffbffffbffbg35/bffbffffffbg11/"]

/-- Packed bitset 7 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask7 : Nat := sunMask% [
  "fffbf3ffffff7ffbg14/7ffbfbbffbff3ffff3ffffff7ffff7g11/7fffbffffffff3ffff7g15/bfbffbfaf",
  "ff676f7ff32g13/7f33fffff32f7f2g29/abafffefffffef7fff2fff7f6f7g13/7ff77f7ff37ffff77bfff",
  "ffffffbfb3ff3ff7ffff7fffffffffb73g15/bffffffff7fff77g17/bffffffff7f7f6fffffffff7g31/ef",
  "eg11/ef7fffeg13/77ffffff7fef7g11/efff6f6g17/7fff3fbfffffbg15/2f6fffffffffefefffefafff7",
  "f7fffffffffeg13/bfffbfbfffffff7fffbfffff3fffffffff7ffb7fff3f3ffff3ffffff7fff77g14/bfff",
  "ff7f7f7fbff7ff7g14/bg220/e7ffffefffffefffffbfffffffff3fbfffff2fff3ff3ffffffff3f73g10/6",
  "fffffbfffffffffbf77ff3g27/6ffbfbfffffffff7ff7ff3fb3fffff7ffff7g11/bffffffef6g11/efffaf",
  "ffffffefffffeg123/efefeffffbeffffffbg12/bffbafbffffbffffffffeffbg24/afffafffeg21/effff",
  "fffffeg63/eg11/eg20/76fffff7g13/7fff7f7fff7fffff6f7ff7ffffff6ffff7ffffffeffff7g20/7fff",
  "6f7ff7g21/73bffffbfff7f7f7f73bbfff3ff7ffff3g20/7f7ffffbbg12/7ffffff7f777ffff3bbg110/a7",
  "fffff7fffffbabg14/77fbffffffff2ff3ffffffff2be3ffffffff6ff7ffbbbfffffffffafa7ff67ffffef",
  "eg11/e77ff77f7fff7g27/7fffffffff6f7f67ffffffeffff7g12/effff7fff7g11/7g118/efeffffbag19",
  "/bffbafbfbffbffffffbfafebg14/efffffffffbfbfffffag12/bfbffe3ffff67fffff3g16/73fffff7fff",
  "feg11/ebg10/eg17/efffffe7fffff7fffff3fffff7bf6ff76fffffbbbff7g10/7fbb7ff77fff7ffbfffff",
  "f2f6f6g33/e7ff6f6f6g10/7ef7f777g10/77fffffff7f7g21/6fff67ffffffff7g11/7f7fffff67fff7ff",
  "ff7fe7fff7ffffffffefefffefffeg23/eg13/efefeg21/efffefeg11/efeg121/efefeg29/efffeg29/ef",
  "eg15/efffffefeg12/77fffff6ffffbffffffff7fff7f7bff7ffbffffbffbffffff2f2bf7ffffffef6g11/",
  "efff2fefffff2fff7f6ff7g12/efefff7fff7fffffffff7f7f7f7fffffffeg13/6fff6fffffffefefefffe",
  "fffff6f7fffffffff6g125/efeb7fef6ffffffbffffffff7fffffffff3g17/7f6f6g21/6fff7fef6g11/ef",
  "fffffb"]

/-- Packed bitset 8 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask8 : Nat := sunMask% [
  "g15/bg19/bbffbffbg16/7g15/bffffffffbffff7g141/b7ffff7fbg11/bbff3fffffff7g11/3g15/bg12/",
  "77g88/7g17/77g10/7g11/eg27/3g23/bg13/efffffeg359/e7g26/3fffffffafff3ff3ffffffff3ff3g10",
  "/6fffffbg11/77ff3g30/bfbfffffffff7g31/bffffffef6g11/efffefffffffefffffeg133/effffffbg6",
  "0/bfffag159/7g26/7g11/7g53/bg10/7ffffffbfff3g30/7ffffbg13/7fffffffff77ffffbfbg110/a7g1",
  "1/bfbg14/7ffbffffffff2ff3ffffffff2bf3ffffffff6ff7ffbg11/afffff67ffffeg13/e7g38/7g21/eg",
  "17/effff7fff7g137/bag19/bffbag13/bffffbg24/bg22/bfffbg11/bg89/bg18/bfbff7g10/7fbg19/bf",
  "6g35/efffefefeg39/7g47/7f7fffffeg11/eg19/efffeg63/eg17/efeg155/efffeg31/eg15/efffffffe",
  "g39/7g11/bfffffffffbf2fffffffffeg13/efffafefffff3g31/7g11/7fff7fffffffeg25/efffeffffff",
  "fff7f7g169/bg43/7g27/"]

/-- Packed bitset 9 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask9 : Nat := sunMask% [
  "g42/7ffff7ffffff7ffff7g168/7ffbfffffffbfffffffffbfbfffbff7g16/3g15/bffffffff7fff77g30/",
  "7g57/7g17/7g11/7g39/bg23/2g11/efffffeg17/eg344/7g26/3fbfffff7fff3ff3ffffffff3ff3g16/bf",
  "ffffffffbf77g30/7ffbfbfffffffff7fffffbffffffff7ffff7g11/bffffffef6g11/efffefffffffefff",
  "ffeg140/bg64/bg132/7ffffff7g19/7g21/7ffff7g11/7g26/7g26/bg14/73fbfff3ff7g25/7g20/7ffff",
  "ffff77fffff3fbg110/bg14/bg14/77fbffffffff2ff3ffffffff2ff3ffffffff6ff7g14/afffff6g19/e7",
  "ffffff7g31/7fffffffffeg11/eg17/effff7fff7g11/7g220/ebg11/bg40/eg11/eg23/eg12/bg19/bbg1",
  "3/7fbbffff7ffffffbffffffef6g35/e7ffef6f6g10/7g28/7g21/6ffff7ffffffff7g19/6ffff7ffff7fe",
  "ffff7g14/eg71/eg15/eg159/eg47/eg151/7fff7fffffffeg29/eg11/7g189/7g27/7g23/"]

/-- Packed bitset 10 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask10 : Nat := sunMask% [
  "g12/7g29/7g11/7g171/7f7g10/bg11/bffffff7ffff7g11/bg24/7fff7g18/bffffffff7f7f6g41/efeg1",
  "3/7fffeg13/7fffffff7fef7g39/7g23/ag11/efffffefffff7g11/eg344/7g26/7g23/7ff7g28/7g31/7f",
  "fbfbfffffffff7ff7ffbffffffff7g16/bffffffff6g11/eg11/efffffeg305/eg32/7g20/7fff7f7fffff",
  "ffffeg11/6ffff7ffffffeffff7g24/6g28/bg15/bfbfffbfffffffbg57/bg112/a7fffff7g22/77fbffff",
  "ffff2ff3ffffffff2bf3ffffffff6ff7ffbbg10/afffff6g19/e77fff7f7g31/7fffffffff6f7ff7ffffff",
  "eg17/eg139/efeffffbg23/bag13/bfaffbg24/bfbfffffag12/bffffe3ffff77fffffbg16/73fffff7fff",
  "feg11/eg11/eg23/e7fffff7fffff3fffff7bffff76ffffffbbg13/7ffbfff77ffffffbffffffefeg35/e7",
  "ffef6f6g11/ef7f7f7g19/7f7g21/6g25/7fffffffefffffffff7feg19/eg27/eg13/eg29/eg15/eg123/e",
  "feg33/eg29/efeg15/eg151/7g11/eg13/eg11/efffeg11/7g135/effb7fef6g15/7g29/eg23/6fff7fef6",
  "g11/effffffb"]

/-- Packed bitset 11 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask11 : Nat := sunMask% [
  "g15/bg19/bbffbffbg16/7g24/bg20/bfbg39/33fff2g41/efffff2fffffff7g22/37ffff7fbg12/bff3g1",
  "7/bfbg15/bg31/bg70/7g17/7g11/7g11/eg23/7fffffbfffffbg15/bf6g11/efffffag78/7g10/77g22/7",
  "g245/e7g34/afff3ff3ffffffff3f73g10/6fffffbg11/7g31/effbfbg17/bg23/bffffffefeg11/efffef",
  "ffffffeg383/7ff7g11/7g11/7g52/bbg16/bffffbfffffffbg57/bbg111/a7g11/babg17/bffffffff2ff",
  "3ffffffff2be3ffffffff6ff7ffbfbfffffffffafafff67ffffffeg11/eg39/7g11/7ff7g171/bag19/bff",
  "bafbfbffbffffffbfafebg14/efffffffffbfbg20/bffe3g11/3g23/7ffffeg11/ebg10/eg17/efffffe7f",
  "ffff7fffffbffffffbg11/bfbg15/bfffff7g13/bf6f7g33/efffefff6g65/eg21/7f7fffffeg11/eg19/e",
  "fffeg41/eg21/efffefeg13/eg159/eg31/eg15/efffffffeg12/7ffffffeffffbffffffff7g17/bffbfff",
  "fffbf2fffffffffef6g11/efffafefffff2g31/7fffffffff7f7g11/eg17/6fffffffefffefffffffff7f7",
  "g138/bg20/7g29/ef7g21/6fffffef6g11/effffffb"]

/-- Packed bitset 12 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask12 : Nat := sunMask% [
  "fffefffffeff7ffffffffefffffeff7g11/7g11/7ffeg52/7fffff666g15/aabf7f3fff3ff22f7f2g39/7f",
  "2e6fff3f3f3f2e3f7g11/bfffbf7fff7g11/bfffffbf3fffff7g39/7g19/bg13/6f7f6ffefffffeffffeeg",
  "26/ef6e7fffffffefef7fffeffffffe7fffff7fffffff6f7e7fffffffff3fffff3f3fffff3fff6fffff2f3",
  "fff3fbfffffbfff3g11/af2fffffffff2fffffefafffffffffafafffffffff2f3g23/bg19/7fff3f3g11/7",
  "fff7g11/bg11/7fffffbfffff7g231/3fffff2f2fefffffaf6fffff2f3f6f2fafafffaf3f3fffffffff6f6",
  "f6fffffffaf2fefffafffffffff7f3f3g34/bg10/eeg11/ag17/eg10/eg18/efffffbffffeeg232/67ffff",
  "f6ffff6g11/7ffffff6eg15/eeefffffffff6feg10/6fffff6efff7fffff77fffff7fffffaff3ffag16/bf",
  "bf6f2faf2ffbaf6f6fffffffff2fbfafffffffaf2fafffbaaffffeff6ffeafff3bbf2ffeafbffbg10/bbbf",
  "ffffbffffbffffbfbfffbfbffffbffffbg41/bbffffffbfffbffffffbg112/22ff3ff23f3ffag14/7f6fff",
  "ffffff3f2fffffffff3f2b2fffffffff2fffffbaafffffff7faf2fff777f3fa62g10/aff3fbfbfafffbg27",
  "/7fffffffff6f7e7fffffffafffffffbabfffff7fef3affff3f3f6f7f7f3ffbg116/3f322f7ff22fff7eg1",
  "4/3ff32fbf3fffffffff3f3b2fffffffbf3f2g15/333fff3bbg10/7ffff22ffff322ffff2ag15/2faffff6",
  "afffag11/abafffffffffaf2g15/666fffb33ffff73ffff3ffff2effbfaeaffffeafaffeg10/6fefeffe6f",
  "ffbfffffffffafag37/7fef6f6fffffffff7fff7f7f7fffffffefefffffffffef6fef6fff6g15/6fefffff",
  "ffefffffffefffffff7f6f6f6fffffffff6feg19/effeefefeeg14/effeefefefffffffffefeeeg15/eeef",
  "fffeffefeeg10/eeeg123/67ef3ff3bfaf72ffffffff7f7fff2ff2ffafafffffffff3ffbffffffffafffaf",
  "ffaeag15/3bffffffff3ffffffffaffff6eef2ffeefffffffff7fff6f6fef6ffaef3f2fffffffff2f2afff",
  "fffffaf2g12/eff6f6aefff3fff3f2eef3g13/efef7fff7fefffffff7f7f7f7fffefffeg13/7fff7ffffff",
  "fefefefffefefffff7f6fffffff7f7fefefeg117/72ff7fe26ffff26fffebffff7affffffff7g19/ee7g16",
  "/bfffff6ff7fe26fff737f7f66effff3ff"]

/-- Packed bitset 13 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask13 : Nat := sunMask% [
  "g117/77g28/33fff7g41/eg13/3g23/7g19/bg79/7f7feg55/ef7g11/7fffff7g11/7g15/7f7fffffbfff7",
  "fffffff7fffffbfffffbg15/af6fffffffffefffffefafffffffffafag35/bg23/3fbg291/7g15/7ffffff",
  "fbfffffbfff3g11/7f7g27/bf7g112/bg238/77fffff7ffff7g18/7g28/6g12/7fffff7efff7ffffff7g52",
  "/7g13/efffffffff7fffffffeg11/eg11/eg23/bg17/bffffbffffbg60/bg112/b7fffff7fffffbg28/2g1",
  "1/2befffffffff6fffffbg11/afefff77ffffffeg51/7g11/7g35/7g138/beg19/bffbefbfbfffffffffbf",
  "bbeg27/bbffffbbg17/bffff7ffffffbg28/eg11/ebg10/eg17/effffffbg16/bg13/bfbg21/7fffbfffff",
  "ffffbfag39/efff6g15/7f7g47/eg23/7fefffeg11/eg19/efffeg19/efffefefeg11/efeg25/efeg13/eg",
  "123/77g11/7g14/efffffffeg21/eg25/7g41/7g12/bffffbfffffffffbf2bffffffffef6g15/efebffff3",
  "g31/7fffffffff7f7g29/7fffffffefefffffefffffff7g136/bffffff7g15/7g29/ef7g27/eb6fff7ffff",
  "fffeffffbff"]

/-- Packed bitset 14 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask14 : Nat := sunMask% [
  "g12/7g17/7g11/7g11/7g61/6f7g19/7f3ffffffb6f7f3g43/7fff3fbf7f6f7g19/7fff7g17/bf3fffff7g",
  "39/7g19/bg13/6f7f6g41/efeg13/7fffefffffff7fffff7fffffff7fff7g39/7g23/ag11/efffffeg11/a",
  "g37/bg19/7fffff3g11/7fff7g23/7g251/7g15/7f7fff7g23/7f7g29/7g34/bg52/eg29/eg233/7g59/6f",
  "eg21/7fffff7g39/7f7fff7fffff6f7fffffffff6g11/ef7g23/7fff6g50/bg65/bg112/bg29/7g11/2g11",
  "/2bg10/6fffffbbafffffffffafafff7fffffefeg13/7g37/7fffffffff6f7f7fffffffeg15/7feg11/eg1",
  "25/7f7fef7ffb2g19/3ffb6g13/3f3f6g27/bfffff3fbg15/ebffff7g23/7g11/eg11/ebg10/eg36/bffff",
  "bfffffffefffffbfbg13/7fffffff6fffbfffffffffefag39/ef6f6g13/7f7f7g21/7g25/eg25/efffefff",
  "ffffff7feg19/efffeg23/efefeg11/efeg25/efeg11/efeg123/efefbffbbfbg17/bffbffafag12/bffff",
  "ffffefffefffafag15/bfffffffffbg121/efffffff7g11/7g11/eg17/7fffffffefefeg11/7g136/bff7f",
  "ef6ffffbg10/7fffffffff7g19/ef7g16/bffffffff7fff6g11/effffbff"]

/-- Packed bitset 15 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask15 : Nat := sunMask% [
  "fffefffffeff7ffffffffeffffffff7g23/7g81/bf7fffff3ffb7g43/7fff7fffffbf7fff7g19/7fff7g17",
  "/bf3g45/7g19/bg15/7feg41/efeg25/7fffff7fffffff6fff7g27/efffffbg29/ag11/afffffeg11/ag37",
  "/bg19/7fff7g13/7fff7g23/7g251/7feg17/7fffffeg17/7fff7fffffffeg17/7fff7g34/bg10/eeg11/a",
  "g17/eg334/eg12/eg29/afffffeg16/bfff7fbfff3ffbg14/3fbfffffffffbfbffffffaffffffff7ffefff",
  "fbbff7ffeg34/bfffffbffffffbg65/bg113/efffffe7g45/eg11/effffffeefffffffffef6g10/e6g10/a",
  "ffffffffafffbg37/effe7fffffffaffffffffabfffff7feffeffffff3fefff7fbffbg116/7ffeeffffaef",
  "fffeg14/3ffbeg13/3ffb6g28/b7ffffbg17/effffff7fffffeg39/efefffffffffef7g16/e6ffffb7ffff",
  "f7ffffbg11/eefffffafeffeg14/effe6fffbfffffffffefag37/7fefff6g13/7fff7g25/7fff7g43/7fff",
  "7g31/effeefffeeg17/eefffeg11/eeeg15/eeeffffeffefeeg11/eeg125/efbffbbfaffeg14/affag14/b",
  "ffbffffffffafffffffag17/bbffffffffbffffffffbffffffffbg26/bffffbg11/bbffffffffbfbg23/bf",
  "ffffffffbg33/7fffffffefffeg13/7fff7fffffffefeg13/7f6g11/efffeg118/afffffeeffffaffffeff",
  "ffffbg28/ee7g16/bfffffefffffa6ffffb7ffffeffffffff"]

/-- Packed bitset 16 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask16 : Nat := sunMask% [
  "g134/eg13/7g45/6fffffffbfbfff3g13/bfffbfffff7g19/bg45/7g19/bg13/7f7feg53/efff7g11/7fff",
  "ff7fffffffefff7g15/7fbfffffbfff6fffff2fffff3fbfffffffffbg11/bfefffffffff2fffffffafffff",
  "ffffafag11/bg23/bg23/7g47/bg243/7f7fefffffef6fffff6fffef6feg21/6f6fffffffff6g17/7f7g45",
  "/eg305/7g11/6g47/6g19/efff7g41/bfffff2fffbfffffffefffffffffbg11/bf2g23/3g41/bfffffbg11",
  "/bg53/bg149/6g23/6fefffffffff6fffffffefffffffffefefff7g71/7g29/7fffff7g131/7f7fffffeff",
  "f7g15/bfffffffbfffffffffbf3f6fffffffbf3g17/7fffffbg23/7g23/3g23/ag11/ag17/6fffffbg31/b",
  "fag17/efff7fffbfffffffffbfag37/7fefff6g15/7f7g21/7fffffff7g41/7g41/efffeg23/eg11/efeg1",
  "7/efffffffffeg13/eg123/7fffffffffeg17/efffffffeg21/eg25/7g23/7fffffffefffffffff7g17/bg",
  "11/2fffffffffaf2g15/ef6fffff3fffbfffefbg21/7fffffffff7f7g29/7fffffffefeg13/7feg11/efff",
  "eg125/7fffff6fffeg35/ef7g29/6fffff7fffffefffffff"]

/-- Packed bitset 17 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask17 : Nat := sunMask% [
  "bffbffbffbffbffbg18/bffffbbfbg32/bg11/bbg21/7ffffff77g15/6f6fffffffbff3ffffe7fffffb7g1",
  "1/7g21/6fffffffffbffb3fff7fffffffffbffbbffff37ffff7g14/bff3g14/bffbffffff7g10/3bffff7g",
  "11/bffffffbfbg13/5f7ffff7g10/dg17/dfffff7f7g10/77fffdg11/777ffff77fffdfffffd77ffffffff",
  "f3fffff1f3fffff2fff0fffff0fffff1f3fffffbfff9fffff0f7fffaf6fffffffff6fffff7f3fffffffff2",
  "f2fffdfffffbf3fffefffbff7fffff77ffffbaffffbfffff76g10/32fbff7g17/76g10/3effff3fffff32f",
  "fff7ffffffffbffbg113/bffbfffbfefffeg11/efefffafaffbafeffffffffbg12/efafffbffffbg11/bbf",
  "fffbffbffbbfffffffff3fffff3f3fefffffaf1fffff9fffef3fffffffffbf9fffff1fffff7f7fffff7faf",
  "1f7fef1f2fffffffff3f3fff1g23/dbffefffffffcfffffefffeg11/efffffffeffffffbffffffffefffff",
  "efcfffffffffefffffffdfffffdbg232/57fffff7ffef67ffffffffef6fffeff7ffefd7ffffefffffefeff",
  "fffffff7g11/67ffeff7efff5fffffd7efffffffbffbfffffbg16/bf7fff6f6fbfffffffefffff1bffbffb",
  "6fffffffbf2f3fff3b2fff7b3fffff2ffffbfffffb2fbf6bg10/9bbfffffafef8fffff8fefff8faffffbff",
  "ef8g15/efffefffcfffefcfefffefbfeg11/efbbeffffbffeg11/efff7g11/efffff6fffffffefffffffff",
  "7fffff7fffffffefff7fffff7g23/7fffffffff27fffff3fffffbeg15/6fefffffffffa7ffffafffff2bef",
  "ffffffff2fffff37g10/afefff77ffffbbffff6g23/7g29/7fffff7fefffffeg21/7fffff7fffffffefff7",
  "fffff67g11/76fff77ffff67ffff6f7ffff76fffe7ffff6f7g10/77g11/efffffffff67efff77fffff77ff",
  "f6fffffffffbf337ffff76fff77g14/bff3efbfb7ffffffffbf3f6fffffefbf3fffff7g17/bbg10/7fffff",
  "6fffff3bfffffbg16/3g11/affffffbffffabg10/ag17/6fffffbbfffffbffffefffaf3fffffff7fffffbf",
  "ag13/6f2fefff6fffbfffffaf7fbf2fffffff7faf6f3fff2f2g19/efffefffffffbf3fffff5f7fffffffaf",
  "afffffff7fff0f2fefff2fffffffff0fffffffefefff6fbfffffff2f3fff6f7fefafafff9fffafbf6fff6f",
  "ffffffffbf9bffbffbefff8bffff9g13/afffefffffffffbfabefffffefffffffff9bbfffebbfffeg12/ba",
  "fbffbg118/dfffffffffeg17/efffefefcfffffefffffffffefffffeg25/dfffefdfefffffffff6fffff5b",
  "ffffffefffffffff5fffffffffefffefff9fffff0fffff2befffffffaf0g11/efffef6bffff1fffbfdbefb",
  "f6bg14/efff6g11/6fff7g19/7fffff7fffff7fefcfffff4f7fff6f7fef6fffffffffefffeg115/bff3fff",
  "fb37ffff76fbf8bffff97ffffcf6fbff7ffbff7ffff8bffffab7ffff76fffffffffd77ffff7ffffa36fffd",
  "fffbf936fbfebff"]

/-- Packed bitset 18 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask18 : Nat := sunMask% [
  "g42/bg91/eg17/eg51/bg47/bg17/bg181/bfffffbg17/bfffffag35/bg63/bg293/eg53/efffffeg47/ef",
  "ffffffefffffeg23/eg15/efffffeg11/eg475/bfffffbg17/bg173/ag41/ag11/eg17/bg11/bg131/eg23",
  "/eg17/efffffeg99/bg11/bg55/eg53/eg117/eg29/eg29/bfag15/eg13/ag29/efffffbfffffbfffag263",
  "/efffffffeg21/eg29/eg77/eg17/eg97/efffffeg15/eg137/bfffffffbfffffffffbfffffbfffffffbg3",
  "5/bfffffffffbg11/"]

/-- Packed bitset 19 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask19 : Nat := sunMask% [
  "fffbffffffffbffbg26/bg44/bg22/7g23/6f7g10/3ffffeffffffb7g33/efffffffffbfff3g22/37ffff7",
  "g14/bff3g14/bffbg17/bbffff7g136/7g13/afff3fffff3fffffff3fffffbfffffffff2f7fffaf6g17/bf",
  "ffffffffaf2g11/3g23/ag23/3fbg33/eg11/bg237/7fffffffffefffffbfbfffffbg15/bfbfffff7fffff",
  "7f7fffffffefff7fefff2g11/7g31/eg13/eg23/eg15/efffffeg11/eg254/7ffff77g14/eff7g10/eg17/",
  "7g15/eff7efff7ffffff7g42/eg15/7g17/7fffff7feg23/eg23/afffbfffffbfffffffbffffbffffbg55/",
  "effffbg112/27g40/afffffafffff2befffffffff6fffff37g10/afefff77g34/7g29/7fffff7g35/7g139",
  "/eg19/bffbffbfbfffffffffbfbfeg33/bbg16/6g12/bg28/affffffbffffabg10/eg17/efffffbbg16/3g",
  "13/bfbg15/2fffff7fffbfffffef7fbf2fffffffffefffffff7f7g19/efffeg25/bfag13/6fefff3ffffff",
  "fff2fffffffeg17/3fffff7fefffefffffffafffeg23/eg27/eg13/eg27/eg13/eg151/efffffffeg21/eg",
  "33/eg23/efffffffff7g17/bfffff2fffff2bffffffffef6g15/efebffff3g27/efff6g11/7g23/7fffff7",
  "fffffffffefffff6fffffff7g13/efffeg131/6fffffffffbg23/bfffffef7g17/7fffffffffaf6g11/eff",
  "fffff"]

/-- Packed bitset 20 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask20 : Nat := sunMask% [
  "bg11/bg21/bfffffbg47/bg21/7fffffff7g15/7f7fffffffbg15/7g33/7fffffffffbfffbg13/bfffbfff",
  "ff7g19/bg17/bg21/bg23/bfbg115/bfffff1fbfffffafff5fffff2fffff1fbfffffbfff9fffff0fffffbf",
  "efffffffff6fffffffbfffffffff2fffffdfffffbfbfffffffbfffffffff7fffffag11/7g11/7g35/eg11/",
  "ag237/3fffffbfbfefffffbf5fffff9fffef3g11/9g11/7f7fffffffff1g17/3f3fff1g27/efffffffdfff",
  "ffefffeg19/eg15/efffffeg11/efffffffdg239/7g11/6fffffffffef6fffefffffffdfffffeg17/7g15/",
  "efffefff5fffffdfeg39/6feg15/5fffffffefffffffff6fffffffeg11/eg11/eg15/9fbfffffafffeffff",
  "f9fffffcfefffffffff8g15/efffffffcg13/bfeg11/efbfeg19/eg21/6g23/7fffffffeg43/7g29/6feg1",
  "5/efffff6fefffffffff6g89/7fffff7g29/7fffff7g139/6g19/bg17/bfff6fffffffbg43/7fffffbg23/",
  "7g23/ag11/ag17/6fffffbg131/7f7fffffffbfffffffff7fff7f7fffff3fffffffff3g15/bfffffffff3f",
  "ffff7fffbfbfffbfffbfff7g13/bf9fffbfffefffdg19/bg13/bfffeg17/bfffffbfffeg13/eg151/effff",
  "fffcfffffeg15/eg25/dg31/eg19/eg29/ag17/eg11/bfffeg19/efff6g11/7fff7g19/7fffff7ffffffff",
  "fcfffffff7fffff7feg11/efffeg123/bf7fffff6fffcfffff9g23/afffffaf7g17/7g11/6fffdfffff9f6",
  "fffffff"]

/-- Packed bitset 21 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask21 : Nat := sunMask% [
  "g12/bg21/bfffffbg47/bg29/7g25/bg15/7g43/bfffbg13/bfffbfffff7g19/bg17/bg45/bfbg121/dfff",
  "ffffefffdfffffeg17/dfffffcfffffffeg33/dg25/7fffffag23/7g181/bfffbfefffeg17/bg31/afffbg",
  "17/bg31/efffffffdfffffdfffeg13/dg13/7fffffffffdf7g21/dg23/dfffefffffffcfffffeg23/eg15/",
  "efffffeg11/efffffffdg275/dg47/dfffffdg35/bfffffff7g15/9g17/af3fffbfffffff3fffff3g11/2g",
  "127/eg21/6g23/7g11/7g39/ag31/efffffffffbfffffafffffefefffffffffeg17/bg155/eg17/eg79/6g",
  "37/bfff6fffffffbg43/efffffbg35/bg11/eg11/bg157/7fffffffbfeg13/6fefff3fffffffffag15/bff",
  "fffffbg11/bfbfffbfffafffeg13/bf9g11/dfffff9g13/bg13/bfffeg15/9g25/bg123/dg27/efffffffc",
  "fffffeg15/eg25/dfffefdg25/eg19/eg29/ag17/eg35/efff6g41/7fffffffffcfffffdfffffff7feg11/",
  "efffeg223/"]

/-- Packed bitset 22 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask22 : Nat := sunMask% [
  "676e7efeeeef6fefffffffff7f7f7f7f7fffffefee6fee6e666e6e6eeeeef7ff7g14/77f7f777f7ff66f6e",
  "ff6f6e6ffe6ebbbfbb7f777f3333fbg12/7733b3f3f333333733777777373333ffffff333f77bbbbbb3f33",
  "3b777f77f3333377777733ff3b236f22766f6e722ffafaafaa777f77ffbfbbf32f22232f22666fe6fe3f22",
  "a2ff26ffffffbaeffa666f7f6a2f36g12/33ff2a232e23f66f6f262efbbaaeabg13/32f2323ae23ffffff2",
  "7ae2ba2ff23223f67baafab232e3f622e7fff2e2366fe67ffffff2b23faffeffe337ffbbbaffafffffff77",
  "7fff327fa2327ff6f67fe2723fab3fffbabaffebbabfa2323faababfef323fa77f7fe23f3fe373333fffff",
  "ff333fbbbbbbb7777f7777bf7f333b337373377f77737f337b3ff33333f77bbbbbb373f3b33333ff3bb337",
  "7777f33f33babffaaffffffbbfffbbaffaag10/bffbffbbbbffbbeeffeeaeffaaaaffaabfffffbaffaafbf",
  "fbbfffffffaffaaeeffeeabffaag109/76e77f6fe7ef76efefffffff77f77ff7ff7ffeefeffeffef77f77f",
  "77f77fffffff76ffffeeefefeeefef66e77fffffff66e7ff7fe7e236223fefeef2262fbffffff7ff77777f",
  "bb3f36f3b6366236676ef266623f2ff23226f6fffffff6262bb2f7227f2e22366e6f727ff2bg108/232222",
  "76666e3222fabaeaaa77f777f733bff722222326f2666666262262a2ff22322f66baaaaa22223a2f3227g1",
  "2/67f66efffffffeeeeeab2ffababeaag19/3f733e6666626a22ffbff33622f66baafaa222afa337337f22",
  "22266666623f22a2f32f2fefefe32b2fababafa7777f7773bf3fb32f22337f26676f626b6f2f2fff322bff",
  "7fafafaaabafa2232f6f233f66776f6eff6fe3333f377f7ff3333fbbbbbff7777f777b3f3f333f33ff7f37",
  "7f7f73733f3b3fff33b3ff7ffffffbbfbfbb333f7ffffff7777f7f3f3fbg109/3222ff6666ef222fafaaba",
  "afffffff733f3f32222ff2622f77777f62262f2ff22f22f66faaaaafa2a3af62f26f22a22ff7777f7f66fa",
  "36a22f6666ea26ffag13/7f3bfffffffa3662fe66f6ee76666a2ffa2a2eff6baeaaaa2623ba26627f26222",
  "e66f66a3f23g109/33f2327666fe3222fafeeefeg13/33232fffffff7667e362233bfff32ff2ff6ffffffb",
  "aabba333337f2223f76667633fa3aff6223f6666ff662fbg13/773b3f366a3f36f23f77777f66223f2ff23",
  "f2ef67g13/6f667f2622bf7777ff3f22bab262a76766f6226fababeaa7f7f7f7737bbff666e23273a66666",
  "e662f2ab2ff2ag12/22263a33377ffe666e666f6effffff2f22677f666e2f22fbbfbeea7f7ff77f33f3fff",
  "2f26f66666f667e2f2262afffea2f2fe6bfaaea2f32ff6ff666ff2266ff66e62ff26a2322267766ff6666f",
  "efaaaae7777f77733b7f3222e232626ffffff262226fafffeffffffbbafafaaaabf322266f22226e766662",
  "3f32e23ff2376fffe73fffffaffaa77fff777ffb3fbffaa23ff22eeffee2eff22a2ff2222ffe6beffba22f",
  "f3a22ff36f6ff66eeffee63ff3a2322f276666e2222fababaaf777777f73fb3f32222232622666666afaba",
  "ee2ffaf2fff66baaaaaffffff322326f2222266666623f22e232232ffffff22a2faffffff7777777777f7f",
  "baaaaabaeaa6666f627222aaaff22232f66ffffff22f23f22222eff337366666623f22ea7a22276e66e37b",
  "3fbbfffbbf7f77f77b3b3ffaaaa27a62267e66666f666a6ff2fe7af66beabaa27e23a2ea226f6e6666fef6",
  "6fffffff7777776e76f67a3fafeffee777777f7f3b3f7a322672f226e676666f3f2e7ff32662f66feabaa6",
  "e333a666326f6af22666776f7f32a23fafa77ee6e2f6afafffffff77f7ffffffff76f2affffff67ef6ff76",
  "a2aa3ff2aabefeebbfabaa36a3a23ea2ef3fa2a6f6e6eabfaaa"]

/-- Packed bitset 23 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask23 : Nat := sunMask% [
  "676e7efeeeef6f6fffffffff777f7f777fffffefee6f6e6e666e6e666e6ef7ff7g14/77f7f777f7ff66f6e",
  "ff6f6e6ffe6ebbbfbb77777f3333fbg12/7733b3f3f333333733777777373333ffffff333f77bbbbbb3f33",
  "3b777777f3333377777733ff3b232f22766f6e322ffafaafaa777f77ffbfbbf32f22232f22666f66f63f22",
  "a2ff22ffffffbaaffa666f7f222f36g12/33ff2a232e23f66f6f222efbbaaeabg13/32f23232e23ffffff2",
  "72e23a2ff23223f67baafab232e3b222e3fff2e2366fe67ffffff2323faffeffe333ffbbbaffaffffff777",
  "7fff323fa2327ff6f67fe2723fab3fffbabaffebbabfa2323faababfef323fa77f7fe23f3fa333333fffff",
  "ff333fbbbbbbb7777f77733f3f3333333373377f77737f333b3ff33333f77bbbbbb333f3b33333ff333337",
  "7777733f33babffaaffffffbbfffbbaffaag10/bbfbffbbbbffbbeeffeeaeffaaaaffaabfffffbaffaabbf",
  "fbbfffffffaffaaeeffeeabffaag109/76e77f6fe7ef76efefffffff77f77ff7ff7ffeefeffeffef77f77f",
  "77f77fffffff76f7ffeeefefeeefef66e77fffffff66e7ff7fe7e236223fefeef2262fbffffff77777777f",
  "3b3f36f3323662366766f266223f2ff23226f6fffffff22623b2f7227f2622366667723ff2bg108/232222",
  "76666e3222fabaaaaa7777777733bff322222326f2666666262222a2ff22322f66baaaaa22223a2f3227g1",
  "2/67f66efffffffeeeee232ffababaaag19/3f73366666626222ff3ff33222f66baafaa2222fa333337f22",
  "22266666623f22a2f32f2fefefe3232fababafa7777f77733f3f332f22337f26676f62632f2f2fff3223ff",
  "7fafafaaabafa2232f6f233f26776f66ff6fe3333f377f7ff3333fbbbbbfb7777f77733f3f333f33ff7f37",
  "7f7f73733f3b3fff3333ff7ffffffbbfbfb3333f7ffffff7777f7f3f3fbg109/3222ff6666ef222fafaaba",
  "afffffff733f3f32222ff2622f77777f62222f2ff22f22f66faaaaaf2223af22f26f22222ff7777f7f66fa",
  "36222f6666ea26ffag13/7f3bfffffffa3662fe66f66e76666a2ff22a26ff6baeaaaa2623ba26227f26222",
  "e66f66a3f23g109/33f23276667e3222fafeeefeg13/33232fffffff76676362233bfff32ff2ff6ffffffb",
  "aabba333337f2223f76667633f23aff6223f6666ff262fbg13/773b3f36223f36f23f77777f66223f2ff23",
  "f26f67g13/6f667f26223f7777ff3f22b23262a76766f2226fababeaa7f7f7f7737bbf7666e23273a66666",
  "e262f2ab2ff2ag12/22263a33373ff6666e666f6effffff2f22637f666e2f22fbbfbaea7f77f77f33f3fff",
  "2f26f66666f66762f2262afff622f2f66bfaaea2f327f6ff666ff2262ff66662ff26a2322267766ff6666f",
  "efaaaae7777777733b7f32226232626ffffff262226fafffeffffffbbafafaaaabf322226f222266766662",
  "3f32e23ff2376fffe33ffffbaffaa77fff777ffb3fbffaa23ff22eeffee26ff22a2ff2222ff66baffba22f",
  "f3a22ff36f6ff66eeffee23ff3a2322f276666e2222fababaaf777777773fb3f32222232622666666afaba",
  "aa2ff2f2fff66baaaaaffffff322326f2222266666623f22a232232ffffff2222faffffff7777777777f7f",
  "baaaaabaeaa6666f6272222a2ff22232f66ffffff22f23f222226ff333366666623f22a27a22276e66e37b",
  "3fbbfffbb77f77777b3b3ffaaaa27a62267e66666f666a6ff2f27af66beabaa27a23a26a226f6e6666fef6",
  "6ffffff77777776676f6723fafeffee77777777f3b3f7232267272266676666f3f2e7ff32662f66feabaa6",
  "6333a662326f62f22666776f7f32a23fafa776e6e2f6afafffffff77f7ffffffff36f2affffff676f6ff76",
  "a2aa3ff2aabefeebbfaba236a3a236a2ef3fa2a6f6e6eabfaaa"]

/-- Packed bitset 24 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask24 : Nat := sunMask% [
  "ffeffffffeff7g25/efff7fefffffffff7feg23/7g11/6fffffffff7g118/77fffff7ffffbfffffbg10/bb",
  "ffffff2g16/3g18/7fffff6ffff7g12/bfffbbffffffff7f7f7g29/7ffff7g20/7f77g16/7fffffff7fff7",
  "g10/7ffffffff3g19/77ffffbfff2g11/2f2fffffffffefefffbfabff7f77g10/efff7ff7ff3ff3g331/7g",
  "26/7g23/7ff7g26/7f77g21/7f7ffffff3ffbfbfffffffff7fffffbfbffefff7f6ff3ffffffbffffbfffff",
  "fff6fffffffff7f66ff3f7fffffefffffeeg119/3bfff777f3fffffffffbbfff77fff77fffff3bf3f7ffbf",
  "fffffbf7ffbffffffff7f7g13/3fff3g13/7ff7g10/efeg57/efeg10/eg31/7ffffff7g13/7fffff7fffff",
  "ffffeg11/6ffff7ffffffeffff7fffeg16/7fff6f7g15/7ff7ff3ffffbffffffff7ffffff3fbfff3ff3fff",
  "f3g20/7g15/bf7ff7ffffffff77fffff3fbg110/b3bfff667g21/37ffffaaafff2ff7ffffffff6ff7fffff",
  "fff6fffffabg10/2f27ff2ebfff77g12/e7ff777g33/6fffffffffef6ff7ffffffefeff7ffeeeffff6ffef",
  "6ff7fff6g11/77g115/7f66fffffeg23/77g13/7f6ff7g20/efffffff77ff6g17/e3ffff66fffffag16/73",
  "ffffe6ffffeg11/eg11/eg23/66ffff77fffff7fffff7ab7ff66ffffffbbffffbffffffff77bbffe66fbf7",
  "ffbffffffef6g35/e6ff6f6f6g10/7e77f777g21/7fffffffff6f7fffffffff6ffff7ffffffff7ffffffef",
  "f7ff6ffffff67fff6ffff7ffffff77ffffff7ffffff6g27/6g43/7ffff7g10/6f7g121/eeffag19/bfbfff",
  "aabfafag11/ag15/bfafbfffffffbfbfbfffaebfefeeffbfffbg112/3ebffeefffffbfbfffffbfff77fffb",
  "3ffffaaeg27/efefffefffffe67fffaf6fffe6g128/7fff7faffeg10/7f7g27/6fffffffffefefefbfffff",
  "ff6f7f6fff6ffffefffffeefffffff"]

/-- Packed bitset 25 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask25 : Nat := sunMask% [
  "ffeg39/7g11/7g37/6g135/7g10/bg11/bffffff3g16/3g24/7ffff7g30/7g34/7g20/7f77g16/7g11/7g6",
  "3/2g11/efffffag17/eg344/7g26/7g23/7ff7g28/77g21/7f7ffffff7ffbfbfffffffff7fffffbfffffff",
  "f7f7ff7g11/bffffffff6g11/eg11/efffffeeg138/bbg18/bffffbg40/bg100/eg31/7ffffff7g19/7g21",
  "/7ffff7g11/7g20/7fffff7g26/bg15/3fbfff7ff7ffff3g20/7g20/7ffffffff77fffff3fbg140/77g10/",
  "6ff7ffffffff6ff7ffffffff6g17/efffff6eg18/e7g38/7fffffffffef7ff7g11/7fffeeffffeffeffff7",
  "fff6g11/77g124/eg94/e3g11/ag23/6g16/eg11/eg23/66g11/7g19/bbg13/7fbbffff6fff7ffbffffffe",
  "f6g35/e6ffef6feg10/7g28/7g21/6ffff7ffffffff7g19/67fff7ffff7ffffff7fffffff7ffffffeg27/7",
  "g48/7g10/6g127/eg19/bfbffffabfffeg27/bfffbg11/bfffeeffffeeffffffbg126/bfffffbfff77fffb",
  "7fffffeeg29/eg11/7g161/7g27/7g25/7f7g23/"]

/-- Packed bitset 26 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask26 : Nat := sunMask% [
  "ffeffffffeg28/eg17/eg35/6g129/7fffff7g21/bfffffff6g35/7fffff6g31/7f7f7g34/7g20/7f77g16",
  "/7g11/7g10/7ffffffff7g29/6g11/2f2g17/abff7g20/7fffff7g414/77g21/7ffffffff7ffbfbg15/bff",
  "ffeffffffffbg20/7g15/3fffffffefffffeeg119/7ffff7f7f7fffffffffbbffff7ffff7fffff7ff7ffff",
  "bg20/7f7g13/7fff3g29/eg109/7g41/7g16/7g20/7fffff7g21/7ffffbg15/7fffff7ff7ffff3g20/7g15",
  "/bffff7g15/7g113/7ffff6eg34/6ff7ffffffff6g11/7g17/eff7ff6g19/eg39/7fffffffffef7g14/7ff",
  "ffeffffeffeffff7g15/7g125/eg95/7g11/ag23/eg77/e6ffffffbg15/7bfffef6fff7ffbffffffefeg35",
  "/efffef6feg10/7g38/6f7fffffffff6g13/7ffffffeff7fffffffff67ffffffff7ffffff7g14/6g27/6g4",
  "3/7ffff7g10/6g334/7efffeeg18/7ffff7fffffeeg29/efffefffffef7fffef6fffeg133/7g45/7g15/bf",
  "ffffffff7f7fff7g19/"]

/-- Packed bitset 27 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask27 : Nat := sunMask% [
  "ffeffffffeff7g79/efffffffff7g119/7fffff7g21/bfffffff6g41/6g17/bfffbg11/7f7g29/7g27/7g1",
  "7/7g22/7ffffffff3g20/7ffffffff6g31/abff7ff7g20/7ff7g437/7ffffffff3ffbg17/bg50/3fffffff",
  "efffffeeg126/7f3g15/7g10/bbf7g27/7g13/7fff3g29/eg109/7g101/7g26/7fffff3ff7g62/3g113/7f",
  "fffeeg29/eafffag29/ag11/afffffbfbg17/eg71/effff7ffeg20/7g116/7ffffffffeg94/e7g11/ag17/",
  "bfffffeffffeg47/eg19/effffeefffffffbg15/bffffeeg51/efffefefeg49/eg32/eff7ff6g23/7g14/6",
  "g27/6g59/eg334/7efffeg19/7ffff7fffffeeg29/efffffffffe6ffffff6fffeg133/7fbg71/7fff7g19/"]

/-- Packed bitset 28 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask28 : Nat := sunMask% [
  "fffffffffeff7g29/7g11/7g167/7fffff7g21/bfffffff7g41/7g33/7f7g57/7g17/7fffffff7fff7g63/",
  "ag11/efffffag17/eg427/7g31/3ffbg11/7fffffbffffffff7g11/bg13/eg15/bfffffffefffffeeg292/",
  "efeg49/7g29/eg11/6g11/effffffffeg20/6g17/7ff7g23/3fffff3ff7g56/7fffff3g112/b3fffff67g2",
  "1/b7g10/ag11/eg11/eg17/af2g23/efffff7g43/eg11/effffffffeffffffffeffffffffeg12/7g115/7f",
  "e7fffffeg23/77g13/7feg31/7fffeg17/e3fffff7fffffag17/3fffff6ffffeg11/eg11/eg23/e6fffff7",
  "fffff7fffff7affff66fffffffbg14/7fffff66g13/efeg35/e6ffefef6g10/7ef7ff77g43/6g20/efffff",
  "effffff6ffff6g11/77g13/6g27/6g43/7g15/6g123/eeffag26/affbfag29/ag11/bfbfffaebg11/bg112",
  "/7efffeg19/7ffff7fffffeeg27/efefffffffffef7fffffffffe6g128/7fff7g61/bg11/7fff7g19/"]

/-- Packed bitset 29 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask29 : Nat := sunMask% [
  "ffeffffffeff7g25/eg41/7g11/6fffffffff7g119/7fffff7fag23/eff76fag29/efffffefff6g17/bfff",
  "ffffff7fff7f7f3f3ffbbfffbbg14/bf777ffff3g20/7f77bfbg11/3f7g22/7g10/7g59/bbffff33g10/3g",
  "12/3g114/eg35/bffffffbg28/affffffbg11/bffffffbffffbg110/effffffeffffeeg22/efffffeg30/e",
  "ffffeeffff6ff7g21/7ffffffff3f6afbg20/6g29/7g15/3f7ff7ffeff3ffeeg120/7fff6f6f3f6fffbfff",
  "bbffff7fffffffff6f2f7g25/7f7fffffefbf6bff7fff2g28/eeg11/bg53/bg17/bg10/3bg13/7fbffbfff",
  "ffbg14/7fffffbffbg23/7g11/bffffffff3g21/7fffff3f7ffbg21/7f77ffff3g20/7ff7ffffffbg10/7g",
  "15/3fbg111/77fff6eg12/bg15/3727ff2ff7g26/ag11/2ff7ff3f37g16/6fffffffbf7ffbg26/7g30/baf",
  "af72fbaf7ff7ffff23ffffffbff3bg115/7fffff7ffeg68/7ffff7g20/e77fffffffff6afbg20/6eb7ffff",
  "f3g23/7g16/77ff6f3bg16/effffeefefaffbfffffbg14/eeefffaffbg36/bfbfffffefefefefeg19/7f7g",
  "27/6f7g23/7ffffffeffffffff6ffff7fffff7fffeff7ff7fffff77fffffff6g26/76g37/efffffffff67f",
  "fffffefffef7ff7ffffffff7fffff7fffffffffbbg16/affffffbg24/bfffbffffffb2fffb7ffff67efffe",
  "fffffbbg219/76fffeeeg17/7fffffffffeeeg29/6fffefefffe6ffffef6fffef6g17/7fffffff6feg13/7",
  "fffffffffef6f7f7g25/efffffff7f7fff6f6f6g31/bf7eg59/effbf6fff3g23/"]

/-- Packed bitset 30 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask30 : Nat := sunMask% [
  "ffeffffffeg28/eg53/6g129/7fffff7g25/efff6fag29/efffffefff6g31/7f7f7ffffbfffffbg16/7fff",
  "fff3g20/7f77bfbg13/7g22/7g70/bbffffbbg10/7g12/7g335/efffffeg59/efffffeffff7ff7g21/7fff",
  "fffff7ffbfbg20/eg29/7g15/3f7fffffeff3ffeeg120/7fff7f7f7fffffffffbbffff7g11/bf7g25/7f7g",
  "13/7fff3g139/7g58/7g48/7g26/7ff7ffff3g20/7fffffffffbg10/7g15/7g113/77fff7g13/bg15/bfbf",
  "ffbg41/3ff7ff3f37g16/6g12/bg26/7g30/bafbff2fbef7ff7ffff33fffffffff7g125/eg73/7g21/7g11",
  "/ag23/eg85/bfffffbg23/bg36/bg65/6f7g23/7ffffffeg19/7g16/7fffffff6g27/6g47/67ffffffefff",
  "ef7g332/76fffeeg18/7g10/eg30/efffefffffe6ffffef6g142/eg62/bfefff3g23/"]

/-- Packed bitset 31 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask31 : Nat := sunMask% [
  "ffeffffffeg28/eg53/eg137/ag23/efffefeg71/7fff3f3fffffffbg45/7fffbfbg11/3g35/7g65/bg11/",
  "3g341/effffffefffffeg22/efffffeg30/eg35/7ffffffff3f6eg22/6g29/7g23/efffffeeg124/7fff3f",
  "7fffbfffbg15/7fbg27/7fffffffffbffbff7fffbg28/eg110/7g107/3f7g24/7ff7g35/bg26/3g113/7g1",
  "8/bg17/bg53/bg17/efffffffbg65/affaffbfffffffffbfffffffbff3g122/7ffeg68/7g25/e7g10/6eg2",
  "2/6eg52/6fbg97/bg35/7f7g27/6f7g23/7g51/eg27/eg55/efffeffff7g14/7fffffffffbg17/ag31/bff",
  "fbfffffff3fffbfffffffefffeg343/7feg29/7g25/efffffff7fffff7f6feg31/bg95/"]

/-- Packed bitset 32 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask32 : Nat := sunMask% [
  "ffeffffffeg28/eg191/ag27/efag29/eg37/7fffff7f7g27/7g29/7g40/7g76/bbg10/bg12/bg150/bg35",
  "/eg25/bg122/eg28/efffffeg30/effffeg30/7g34/eg59/eeg120/7fffffff3fffffbfffbg47/7fffffff",
  "bfffffffffbg41/bg71/bg10/3g14/7g101/7fffff3g26/7ff7g62/bg113/77g17/bg16/73g71/6fffffff",
  "bg65/affaffbfffffffff3g10/7g122/7ffeg94/e7g10/eeg22/eg55/3g22/eefefag23/efeg43/bfbffff",
  "fffffefefeg127/eg26/7g56/eg455/7feg23/efeg37/7fffffffeg33/bffeg92/"]

/-- Packed bitset 33 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask33 : Nat := sunMask% [
  "ffeffffffeff7g25/eg63/7g119/7fffff7fbg27/6fag29/efffffefff7g17/bfffffffff7fffff7f7g57/",
  "7g40/7g70/bbffffb3g23/3g335/eg65/eg35/7ffffffff3ffbg22/eg45/3g13/eeg120/7fffffff3fffff",
  "bg21/3f7g27/7g13/7fffbg124/7g14/7fbg29/bg47/bg21/7fffff3g26/7ff7g35/bg26/3g113/77g33/b",
  "73fffbg29/bg11/bg25/6fffffffbg62/bafaffaffbfffffffff3fffffffbff3bg115/7fffff7ffeg94/e7",
  "7g10/ag22/eeg54/7g17/effffeefefbg23/eeefffag39/bfbfffffffffefefeg49/eg41/7g27/7fffffff",
  "6g26/76g37/efffffffffefffffffefffef7ff7g329/76fffeeg28/eeg30/6fffefffffe7ffffffefffff7",
  "g25/eg73/eg33/bffeg92/"]

/-- Packed bitset 34 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask34 : Nat := sunMask% [
  "6fefffffeeff7g25/eg11/eeg50/6g11/7fff7f3ff3g17/7bffff3ffffbg23/bf7fbfbbbf3fb3g10/bf3ff",
  "fffff3fffff6fefff7fffff7fag17/bfffffefff6fafff6fefffffffffag11/bfeg27/3fffff7fef6fffef",
  "6f7feeg22/ef6f7feg19/efffff6fffefffffeeg17/eeg10/7g29/7fffff7fffff7fffff7g22/bbffffb3f",
  "fffbg18/7ff7ff7g10/b3ffbg14/bffffb3fffff7ff7ff77g15/bf7fbfbbbf7fffffffbfbfffbfbfffffff",
  "3ff3ffeg17/bg15/bg25/efffeg11/eg19/efffefag117/7ffffeg18/7fffffffffefffffefffffff7g22/",
  "effffefffffeg21/7fff7fffffff3ff3g24/7fffffff7ff7g12/bg23/bg127/7fff6fffffff3fefffbffff",
  "f7fff7fffffbfffef6fffffff7g11/bfffafffff6fffffefbfefffffffag27/efefffag36/6g16/bf6fffb",
  "fbfffeg11/bf3fffeeefffffff7g11/3fb7ffbffffffff7ffffbfffffffff7fb7g22/bfffffffffbfbffff",
  "fbfffffbg12/7ff7ff7ff7ff7ffbff3fffffbff7ff7fffff3fffff3ff7ff7ff7ff7ffffffffbg17/bffbg2",
  "3/bg113/77g34/77ffff7fffff77g55/efff6fffffffbg29/eff6g26/bffbfffffeg12/3fffffefeff7g11",
  "6/7fffff7ff6g23/77g10/7g42/7fffffff7fffffffe77fffffffffe2g17/3bfffeg12/77g41/3g22/eefe",
  "fafffbg13/bfffffefefffafffefeeffffffffbfffag21/bfffffffffefefefffffff7g11/afffffbfffff",
  "7g17/efffff6g11/ag11/bfffff6g23/2fffff6fe77fffffff6fe7g23/36g37/afabffffafefffff3fefff",
  "ef2ff3g326/eff76f7fe66g22/7ffffefefffffffffe6ffffffffefffefffff6fffffffefefffffffeffff",
  "f7g16/7ffffffef7fa3ffffffff7ff7fffff7ffffa3efffffffffe7ffffffffeg13/abaf6fffffffefbfff",
  "bfbg10/bff7fffff7feeff3ffag22/efffffffff7fefffffffffbg14/bffffebg17/effffffff"]

/-- Packed bitset 35 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask35 : Nat := sunMask% [
  "ffeffffffeff7g37/eg51/7g119/7fffff7fbg17/bfffffffff6fafff6fefffffffffag13/eg27/bffffff",
  "fff7fffff7f7g29/7g27/7g40/7g29/7fffff7g34/bbg29/7g16/bg37/7g17/7fffbg17/bg240/eg42/7g2",
  "2/eg44/3ffbg32/7g171/7fffffff3fffffbfffffffff7g11/7fffffff7g11/bfffffffff7fffffffbffff",
  "fffffbg27/efffffbg59/bfbg15/bfbg25/7fbg17/bg11/bg41/bfffffbg12/7ffffffff7g26/7fffff3ff",
  "7fffff7g56/bg113/77g34/77g71/6fffffffbg62/bg18/3fffffeg121/7fffff7ffeg94/e77g10/ag17/3",
  "bg59/3g22/eefefbg17/bfffffffefffafffefeg13/ag21/bfffffffffefefeg49/efffff6g11/eg41/7ff",
  "fffffff7fffffff6g26/76g37/efffffffffefffffffefffeffff7g329/76fffeeeg22/7ffffffefffffff",
  "ffeg13/efffffefffffffffefffffffefffff7g27/bbg23/befffffffffeg23/bbafefffffffefbfffffbg",
  "25/3ffeg32/7fefffffffffbg38/effffffff"]

/-- Packed bitset 36 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask36 : Nat := sunMask% [
  "ffefffffeeff7g25/eg11/eg51/7g127/ag27/efafffefeg23/eg144/7g35/7g41/7g40/bg23/bg13/7g17",
  "/7fffbfbg15/bfbg115/bg122/eg28/efffffeg30/effffefffffeg69/7g171/7fffffff3fefffbg19/eff",
  "fffffff7g21/7fffffffffefffffffbg27/efffffag59/bfbg43/3fbfffbg25/bg41/bg27/7fffffbg35/7",
  "g56/bg113/77g34/7g12/7g59/6fffffffbg81/3g10/7g116/7fffff7ffeg94/e7g10/eeg22/eg13/7g41/",
  "3g22/effefafffbg19/efefffafffefeg35/bfffffffffefefeg55/eg71/eg26/7g56/eg453/ef7feg23/e",
  "fefffffffffeg25/ef6fffffffeg29/eeff3ffeg32/7g59/"]

/-- Packed bitset 37 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask37 : Nat := sunMask% [
  "efeg47/eg51/eg113/efeg11/ag27/efafffefeg21/bfeg27/bfffffffefefffffffffeeg54/efffefffff",
  "feg29/7g35/7g41/7g71/7g28/bg33/eg17/bg77/efffefeg157/eg35/efffffeg21/7fff7g43/7ff7g286",
  "/ag36/6g24/bfffeg27/7g11/bfbfffbg25/b7g59/7g263/7g62/efff6fffffffbg29/effeg26/bffbg18/",
  "3fffffefeg119/7fffff7g26/7g11/7g50/7fffffffe7g10/eg36/77g41/3g25/efag25/efffafffefeeg3",
  "4/bfffffffffefefeg19/eg35/eg53/eg17/efeg71/efefffffffefffeg331/eff76f7fff7g29/efffffff",
  "ffe6g18/7fffffffffefffffffeg22/7ffffffff7feg24/7efffffffffe7g22/bfaf7fffffffefbfffbfbg",
  "10/bffffffff7fffff3g35/7feg24/bg32/"]

/-- Packed bitset 38 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask38 : Nat := sunMask% [
  "ffeg47/eg51/7g113/eg13/bg29/afffefefffffffffeg13/eg27/bg116/7g29/7fffff7g35/bg29/7g54/",
  "7g55/eg59/efffeg35/efbg117/7g23/7g51/efffffeg21/7fff7g43/7g289/bg55/efffbfbfffeg27/7g1",
  "1/bfbg17/bg45/bfbfffffbfffffbg12/7g35/bfffffbg65/bg113/77g34/77g67/efff6fffffffbg59/bf",
  "fbg18/3fffffeg121/7fffff7ffeg23/7g62/7fffffffe77g28/3bg17/7g41/3g25/efbg17/bfffffffeff",
  "fafffefeg13/eg21/bfffffffffefefefffffff7g47/6g11/eg17/6g23/7g17/6g67/ebffffafefffff3fe",
  "fffeg331/eff76g28/7ffffffefffffffffeg27/efefffffffefffff7g16/7ffffffff7g11/7ff7fffff7f",
  "ffff3efffffffffeg23/abaf6fffffffefbfffbfbg19/7fffff3ffeg32/7feg24/bffffebg26/"]

/-- Packed bitset 39 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask39 : Nat := sunMask% [
  "f7eefffffeff7g17/7g13/efffffeg28/7g11/7ffffffefff7ffffffbbffffff77f33f3g14/7fb7bffff37",
  "f7bbfff77ff7g15/bf7fbbbbbffffffff7fffff3bf3f77f77f7fff7ff7ffff7fff7f73fffffeefff7fff7f",
  "ffbfbff3ff7f77afff66efffffffffe7g11/aeffff6ef7ffaefbg13/3fff3fffffffffef6f67fefffffeg1",
  "5/7g22/e7ffffe7ff6fffefff67fe7ff7ffffffff7f6ffe6ffffffffbbfffffffff33ffffbfeg10/7fffff",
  "3fffffbffff7g17/ebafffbfag10/baffffbfffff7ffff77fffff7g11/3g23/bffff7fffff77ff7fffffff",
  "f7fffff7ff7fbbffff37ff3ff3fffff3ffff77ffff77ff7g220/efff7fe7ff7fefffffffff7ff7g20/7ff7",
  "g14/7fffffefefffefefff6g11/eff7ffffffff3efffffffff33f3g14/77fbfff3ffff73efff76g11/7fff",
  "fb2eg22/3fffffeeg233/efeffffffffeg23/7fffff6eg16/6efeffffffff6effff7fffff7fffffff7fff7",
  "f7fffff2fffffeff33f2ffffffff77ffff77bbfffbffff77bfff67g11/7ffffa3bffffbfaffabbafff3fff",
  "ff3bfff67f6fffff7fff3b3ff77f7fffbf7fffffbff77ffff77b3fff3f3ff7fffff77g11/7fffffbbg10/b",
  "fffff3bfffffffff7ff7fff3f3g113/6fff7e66ffffffffeeg12/7fff7f66fffeg19/eff6effffeeeeffff",
  "ffff6efeff7ff7ffff77g10/aeffffe6fag35/efff7g13/afffffbffaaffffb7g11/3fefff6fbffb3g110/",
  "7ffff77f6ff7bf2fffefeg15/3f37ffffffff7ff7g25/baffbff3ffbff3ffbfffffffb3fbffffe2eff7f77",
  "ffffag15/7f3fffff6effbeffff7ff7ffffffff7ffeff2ef6g14/6ffefffff7ff7f77ffbfbfffba7eff7f6",
  "efe3ffffbbfefffffffff7b7fffff66ff3bfffe6ef7g11/eg20/3bfffffffffe6ef6g10/6ff7ff77f7ff7f",
  "ffffeg17/effffffff6fff7fffffffefffffeffffffffeff6ffeg20/7ff77ff7f7ffffeeff67f6ffffeeg1",
  "7/66f77eg29/efefefeefff7efeff7ff7fffe66ff7f77g117/e6ef2fffffbffag10/bffffff2ffffafffef",
  "efffffffffefffffafffefbfag11/afafffbfbfffffff3fffbg111/e6efffeg16/7ff7f77f7fffffeeffff",
  "fffffef7fffffffe7ffefefefefffffff67e67ffeffeff7ff7fefefeg19/effbfffeg19/befffafffeeeg2",
  "2/eefefeebbbffeefbfffbfbfeeeg10/3faff77ee6f3ffafffffffff7ff7ffffffff7g10/77eg10/7fffff",
  "fefefbbfbbfb3ea3fffffaff3ff3f7ffeefffffff"]

/-- Packed bitset 40 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask40 : Nat := sunMask% [
  "fffffffffeff7g97/bffffff77f3ffbg16/b7ffffff7fffbg27/bfbbbg15/bfbf7ff77f7g11/7fff7f7g15",
  "/7fffffbfffffff7g39/7g19/bg13/ef7f6ffeg50/efff7fffefffeffeg14/7ffe7g19/bg55/efffbfag27",
  "/7g47/7g29/bfffff7fff7g13/7g255/7g91/3ffbg17/bffffffff7g25/eg29/eg233/eg59/efeffffffff",
  "feg18/7fffff7g34/bg33/effffffffeg16/bfff6ffeg41/bfffffbg65/bg113/7fffff67g33/eg23/efff",
  "ffffefffffffffefeg10/77g73/effffffffeffffff7g13/eg125/7ff6ff7ffeg23/77g69/e3fffff7ffff",
  "fag17/3fffffeffffeg23/eg30/7g12/effffeefffffffbg13/bffffffe6fffbg51/efef6g10/7ff7ff77g",
  "64/eff6ffeg23/7g14/6ffeg23/e6g37/effeg17/e6g334/7efffeg19/7ffff7fffffeeg25/efefeffffff",
  "fefef7fffffefffffffefefeg118/bff7fee6ffffag56/bffbffffefffffffeg10/eefffffff"]

/-- Packed bitset 41 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask41 : Nat := sunMask% [
  "ffeffffffeff7g31/eg57/7g119/7fff7f7g15/7fffffbfffffff7feg29/efffffefffffefbg13/bg15/7f",
  "7g57/7g111/bg75/7g27/7fbfffff3g23/7g230/eg65/eg44/3ffbg28/eg53/eg233/efeg59/eg34/7g14/",
  "7g19/bg11/bg35/bg11/bg12/7ffffffff7ff7g23/3fffff3ff7g62/3g113/7ffffef7g28/66fffeg29/eg",
  "11/eg25/efffffffbg62/baffffbg12/3fefffeg121/7ff7ff7ffeg23/77g69/e3g11/ag17/3g60/7g17/e",
  "ffffeefffffffbg13/bffffffeefffbg41/bfffffffffefefeg82/eff6ffeg29/7ffffffff6g26/76g37/e",
  "g15/7fffffeffff7g329/7efffeg24/7fffffeeg29/efffffffffe6ffffffefffff7g25/eg27/eg45/eg31",
  "/7f3ffag12/7g41/effffbffffeg13/7ffffeefffffff"]

/-- Packed bitset 42 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask42 : Nat := sunMask% [
  "g12/7g31/efffffeg51/7g14/7ff3ffbg17/7bfffffffffbg23/bf7fbfbbbg25/7g11/7fff7f7g15/7ffff",
  "fbfffff7fffefff6fefffffffffeg13/efffffeg21/3g15/7f6ffeg44/eg13/efffeffeg182/7fff7g19/b",
  "g29/7g249/7g46/eg44/3ffbg32/7g345/efffffffffeg30/7g28/bbg14/7g29/bfbg11/bg12/7fffffbg2",
  "9/bfffffbg65/bg113/7ffffff7g29/6fffeg31/efffffffffeg33/bg59/bffbg18/3g127/7ff7ff7ffeg2",
  "3/77g11/7g58/3g29/3g60/7g25/eg19/bfffffffefffbfffefeg35/bg27/7ff7ff7g35/6g11/eg14/eff6",
  "ffeg20/7g17/6g26/76g37/efefffffefefffff7g10/7g329/7eg28/7ffffffefffffffffeg19/efffffff",
  "efeeffffffefffff7g25/effbg23/befffffffefeg23/efefefffffffefbfffbfbg19/7fffff3ffeg32/7f",
  "eg24/bbfffebffffffbfffffbg13/"]

/-- Packed bitset 43 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask43 : Nat := sunMask% [
  "fffefffffeff7g17/7g78/bfffffff7ff3ff3g14/7fb7fffff77ffbbg23/bf7fbbbbbg23/7f7g11/7fff7f",
  "7ffffffeefffffff7fffffbfffffffffefff6eefffffffffeg12/aeffffeg22/bg13/ef7feffefffffeg52",
  "/efff6ffe7g13/7fff7ffffffffbg10/3fffffbfeg27/7g19/efffbfeg10/baffffbg10/7g53/7fff7g20/",
  "bffff3fff3ffbfffffbg242/7g17/7g44/efffffefffffeg14/7g19/bffbg50/bg265/efeffffffffeg29/",
  "eg18/efeffffffffeg31/bg26/7fbbfffbg10/7g17/bfbfffffffffbbfffffbfffffbbfff7g43/bbfffffb",
  "g46/bg18/bg113/6ffffe67ffffffffeeg12/7g10/eg22/eeffffeffeffffffffeefeg10/77g10/afffffe",
  "ffbg39/7g13/afffffbffaffffff7g11/3fffff7g121/7ff6ff7ff2fffefeg15/bf37g11/7g25/baffbffb",
  "ffbffbffbg16/2g29/3ffffffeffbg23/eeg19/efffff7ffff77g16/eeffffffffbfeg17/e6ffbbfffeeeg",
  "49/7g13/7ff77g37/7fff7g25/7g26/7g14/effeffffeeg17/eeg37/effeffffeg137/efff6ffffffffeg1",
  "7/2ffffffffefefffffffffefffffefffffffag13/bfffbfffffffff7g116/effffeg21/7ffffffffeefff",
  "ffffffeg15/efefefffffff6fff7ffeffefffff7g124/affffeeeffffag12/7g21/eg22/bfbfffffe7ffff",
  "feffbff7g13/"]

/-- Packed bitset 44 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask44 : Nat := sunMask% [
  "ebeafafff3fbf3f3fbeaeafafafffa72e2ff62f3fafae2fbffe2faeaeffafff7ff62e2ffeeeafa62fffbf6",
  "eefaeaebfaffffffe2e6fa3bb3733ff3ff33f3fbbbfbfb7ff77f33b73333f777fbb373ffffff33b33bffff",
  "ff3bb333bfbbbbfffffff7f77733bb33ffffff3bb3f323a3e23ff33b2fa3aafeeffeaff323fab32a2ff362",
  "fea32222a323f2e32ae6e76662a32faeebfaf2a3a2ffffff2fabf2ffffff26a3f623e2623ff33f23eaebfa",
  "eafa2ef2aa2aef2266f766faeaaaffffff23e22a66e666ffffffaeebfaa3f226f2e22323eb3ffffffff2e2",
  "f223f2f237f33b67fefeaffafa2af23222f23222f372faff3262f23262f27a66f67f6efe76affabaf2f23f",
  "f2f23232ff32ffffff66f6f63bb373ffffff7bf3bbbfbbfbffffff3bb3f73ff373fbb3337ff7773bbf3b7f",
  "f7777ff7ffffbbbbfffbbbfbb33f3bbbf3ffffff7ff7ffa3a26ab7f33bf7afeaaaaafaaaf26aaaa2fafbfb",
  "fbfea22ea2a22ea2a26be6e66ea2a22aaeaaaaa3a22bf2b2fae2abfafffffff2a2fa33b373g12/bbbbfb3a",
  "f27232fa62b2f3e2faa263f2a26232b26a76e76632aa63beabea7bb3f3f2a2f272abf2ffffff36aff26fa2",
  "72fff33f6bf6bafaaafa6af2326aa2326af37afea232eaa236ffffffeeeefe6ba2f2eeaabbeaa3bffaa2f2",
  "g12/6ab2f633bf733ff33b33b3bbbbbbfbbbffbbffffff33f3f3fbbbbb37b73f33b73b77f77733f373g13/",
  "7f77733bf33ffffff33bffff3ff62fff33ff7f6eefefafafff222f2f222f2f362fafff2fafaaaf2f2aaf6f",
  "666f2f222fefaaaf2fa22f2f22afffff2fffffff2f2f2g109/3ef62f7fb3bf3afeafaaafafffffff6aa22f",
  "2fb62faafa2f2ea22ffaf6afeeef6f3aa22ffbbbbf2aaa2faaaaaf3af32g12/7ff777ffffff33b3bbfffff",
  "f3bf33333bf3333f3f3fbf333f7f77733b3bb77f77733f333bfbbbbbbbffbf3b33333bb33ffffffbfb3f3e",
  "bbbeafffbbbefbbaaebbbfafbfbfaebbbaaebfbeafbfbaaebbbaaebbfaaefffeeebbfafeffbafebbbaafbb",
  "fag13/ebbbfaabaff2bffffbafaffabbbffbaafff3faaff6aafff2faaff6bbbff3bbbffbfffff7aaaff2ae",
  "affbfaaff2feeff6bbbff3ffffffeabff2ffe666f7ff7fffe6eefeeefefefe66f6e66ff6f766ffe6e6fefe",
  "eef6ee7efffffff6e666feefeef6ee66f6e667feeffeg12/7bbb7337fbbb33bbbbffffffbbfbfbffffff33",
  "fff3fbbb3377bb3377ff7fffffff33bb33bfbbfbf3bb73f3bf3333bf33ffffff7ffff723a272b7f37fa3a2",
  "afaaaafaffffffa2a22322f362faf22a22a2fa22a2fe6fe66633bbf3aeeafa22a223ffffff33bb33ffffff",
  "22a2f223f67237f3ff23f2baeafafa2afff2ffffff22f372faf23f22f23a22f23beffefe22f2f2fffbffaa",
  "fabaf3f2b22ffb3fffffff22f2f6afe26fffffffabeeafffffff2af22f2af22faafbeffafeaf26e22ff6e7",
  "6f66f66f2fe22fafeaaf22e22ff6e66f32eb3fffffffaafaffffaaeafffbbbebafabeafffaeafaaaeaaaea",
  "eeffeafaabbaeaaeaeeaaabaffffffeaaaaaefeeaafffffffbbbbbeaebbaffffffeaaaff33affe37f3fb23",
  "a3faabbffa3bf3fbf3e3fa27f3fafba3fa23a3fa23e3fa67e7fe23a3fbafabff63e3fef3f3fa23abfaffff",
  "ff27f3faffffff37f33b2fa2aabbbbfb2ff22222a22226f362fea22222a22222a22a6fe66722a222bfbbbb",
  "22a322fab222aaab32fffffff3b3f3g108/aba272bffbfb23a2aabaaafa2ff22f62e6222ff3f2fee766a2a",
  "222aaaaae76e6f662a222afaaaa22a226f2a22222ab32ffffff22a2f2abfaeaffffffaffaaaaafaffaafaa",
  "aaafaaeaafbfafafaaaaefabafafabaeefeeeaafaaaaffafaaffaaafaffaaabfbbfffffffeafafa2fa26f3",
  "7ff3g13/aeffaf26f22faef36fffe66ff6e2af26a26f77f77f27a22fffffff27e22ffef26f26ef7fffffff",
  "ffaaff23a66237f33b23a2aaaaaafe6af2f2a2a6f222f362ffffffa2a26222aa2af6f666ffffffaeaaaa22",
  "f222f2a232eaabbfffffff22aaffffffff37f3bf33f2aabaebfa3af222f3e22232f372ffe3223fe22232e3",
  "3e76f666beeaaffeeabb32e223f2e22232ebbfffffff73fbf3"]

/-- Packed bitset 45 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask45 : Nat := sunMask% [
  "ebeafa77f3fb73f3fbeaeafafafffa62e2ff62f3fafae2fbffe2faeaeffaf7f7ff62e2ffeeeafa62fffbf2",
  "e2faeaebfaffffff62e2fa33b37337f3ff33f3fbbbfbfb7ff77f33b33333f373fbb333ffffff33b33bffff",
  "ff33b333bfbbbbfffffff7f77733bb33ffffff33b3f323a36237f33b2fa3aaeeeffe2ff323f2b3222ff362",
  "faa32222a323f2a32a66e76622a32faeabfaf2a322ffffff2fabf2ffffff22a3f223e26237f33b23e2abfa",
  "eafa2af22222ef2266f766faeaaaffffff22e22a66e666ffffffaeebfa22f222f2e22323eb3ffffffff2e2",
  "f223f2f237f33b67f6feaffafa2af23222f23222f372faff3222f23222f23a66f67f66f676aefabaf2f23f",
  "f2f23222fb32ffffff66f6f63bb373ffffff3bb3bbbfbbfbffffff3bb3f33ff373fbb3337ff7773bbf3b7f",
  "f7777ff7f7ffbbbbbbfbbbfbb33f3bbbf3ffffff7ff7ffa3a26ab7f33bf3afaaaaaafaaaf22aa2a2fabbfb",
  "fbfaa22aa2a22aa2a22be6e66ea2a22aaeaaaaa2a22bf2b2faa2abfafffffff2a2fa33b373g12/bbbbfb3a",
  "f27232f26232f362faa26332a26232b26a76e76632a263beabea33b373f2a2f232abf2ffffff32aff26fa2",
  "72fff33f6bf2bafaaafa6af2326aa2326af372faa2326aa232ffffffeeeefe6aa2f2eeaabb6aa33ffaa2f2",
  "g12/6ab2f233bf7337f33b33b3bbbbbbfbbbfbbbffffff33f3f3fbbbbb33b33f33b33b77f77733f333g13/",
  "7f77733bf33ffffff33bffff3ff62fff33ff7f6eefafafafff222f2f222f2f362fafff2fafaaaf2f22af6f",
  "666f2f222fefaaaf2f222f2f222fffbf2fffffff2f2f2g109/3af62f7fb3bf3afaafaaafafffffff2aa22f",
  "2fb62faaf22f2aa22ffab2af6eef6f2aa22ffbbbbf2aa22faaaaaf3ab32g12/7ff777ffffff33b3bbfffff",
  "f3bf33333bf3333f3f3fbb333f7f77733b33b77f77733f333bfbbbbbbbffbf3b33333bb33ffffff3fb3f3e",
  "bbbeafffbbbefbbaaebbbfaebfbfaebbbaaebfbeafbfbaaebbbaaebbbaaefffeeebbbafefbbafebbbaafbb",
  "bag13/ebbbfaabaff2bffffbafaffabbbffbaafff3faaff2aafff2faaff2bbbff3bbbffbfffff7aaaff2ae",
  "affbfaaff2feeff6bbbff3ffffffaabff2ffe666f7ff7fffe6eefeeefefef666f6e66ff6f766ffe666fefe",
  "eef6e67efffffff6e666feefeef6e666f6e667feeffeg12/33bb7337fb3b33bbbbffffffbbfbbbffffff33",
  "fff3fbbb3333bb3377ff7fffffff33bb33bfbbfbf3bb33f3bf3333bf33ffffff7ffff723a27237f33f23a2",
  "afaaaafaffffff22a22322f362faf22222a2f222a2fa6fe66633b3f3aeaafa22a223ffffff33bb33ffffff",
  "22a2f223f27237f3ff23f2baaafafa2afff2ffffff22f372faf23f22f23222f23beffefe22f2f2fffbffaa",
  "fabaf3f2322ffb3fffffff22f2f22fe26fffffffabeaafffffff2af22f22f22faafbeffafaaf22e22ff6e7",
  "6f66f66f2fe22faeeaaf22e22ff6e66f22eb3fffffffaafaffefaaeafffbbbebafabeafffaeafaaaeaaaaa",
  "eafbeafaabbaeaaaaaeaaabaffffffeaaaaaeeaaaafffffffbbbbbeaabbaffffffeaaaff23affa37f3fb23",
  "a3faabbffa2bf3fbf3a3fa23f3fafba3fa23a3fa23a3fa67e7fe23a3fbafabff23a3faf3f3fa23abfaffff",
  "ff23f3faffffff37f33b2fa2aabbbbfb2ff22222a22222f362faa22222a22222a22a6fe66722a222bfbbbb",
  "22a322f2b22222ab32fffffff3b3f3g108/23a272bffbbb23a2aaaaaafa2ff22f22a2222ff3f2fee76622a",
  "222aaaaaa66e6f622a222aeaaaa22a222f2a22222ab32ffffff22a2f2abfaeaffffffaffaaaaafaffaafaa",
  "aaafaaaaafbfafafaaaaafabafafabaeefeeeaafaaaaffafaabfaaafaffaaabfbbfffffffaafafa2fa26f3",
  "7ff3g13/aeffaf26f22f26f36fffe66ff6a22f26a22f77f77f26a22fffffff27a22ff6f22f26ab3fffffff",
  "ffaaff23a26237f33b23a2aaaaaafa2af2f222a2f222f362ffffff22a22222a22af6f666ffffffaeaaaa22",
  "f222f2a232aaabbfffffff22a2ffffffff37f33f33f2aabaebfa3af222f2e22232f372ffe3223fe22232e3",
  "3a76f666baeaafbeeabb32e223f2e22232eb3fffffff33f3f3"]

/-- Packed bitset 46 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask46 : Nat := sunMask% [
  "effefffff7fffff7g14/77ffffe7f7g23/7g14/e7fffff7feg17/7fffbfbfffff7fff3f3fffffbffffffff",
  "f3bf3ffff77fffff7ffffffff3g11/bbf3fffbbbffffffff7f7fff7g22/3fff3f7feffffeefffafff3fffb",
  "faf3fff6fffef6f66ef7ffeefefe6efffffffffeeeffff2ffbg19/3fbg12/77f67eeefffeeffeffeffffff",
  "ffe7ff6fffffefffffffe7e66f66e7ffffffffeeefffe7f67ff6efef7fff7g13/6bg10/77ffffafffff2bf",
  "f3f22ff3f23ff7ffbff7f66ff7f62ff7f77ffffeeffffffffbffffffffbffbf33ff3fffffff77g17/bf3bg",
  "13/bbfbff3fff7ffbffff7fff7f3fff3ffff7g11/bbffffbbffbfbbf3bg13/7ffeg13/efefeeefffefffff",
  "efeg15/eeefffeeefeg13/efefeg32/bfbg20/3bf2ffbafaffbbfbfffbfffffeffff3ef2fffef7ffbaffff",
  "feffff7bf3fffaf2ff7bg10/3fffff6ffefffff77ffff7g14/6eee7feg11/eeefffffffffeeeeffefeffff",
  "eeeffeefffffee6g14/7ff7fffbg10/bbfbbffffffffbg10/bbfbfffbbfffffffffbbffbfffffffbbg265/",
  "bbff3effffeeg10/7fb3ff3fb6ffffffff6efffffff7ffeeefffbafbfffbfbff2fabffbffbff3bf3g38/bf",
  "3fff3bffff3f3fffbfffff7fffff3bg10/3g11/bfffff3b3fff3bg11/b3fffbfbffffffbffffbafeffbfff",
  "bfbfffffffffbfbefffffffefffffefbfafefffffffbfffffffffebffbffbbfag14/bbbg113/efff7ff7ff",
  "ffffffeeg10/6ee7fffff6fffefeffeffffffeefffffffff6ef7fffefeffefefffeefeg20/bfbffb7fbbfb",
  "3fbbg19/b3fffffbbf7ff7ff7ff7ff7fffffffbbffbfffbbfffffffff3bfffbbbfbg121/63ffff37f3ff6f",
  "f6ffeefeff2g11/63f3fffbff7ff7ff7feeffffeffeg14/aaffbff3f3bfbfffbfffffff33fbfffffafffff",
  "ffffbefaffffffffbff3ffafa2fffffeffbffefffff7ffee76ffef6ffffeffffffaafffffffffe6efffff3",
  "ffffffffbfbfffffbfffffbbfebefafeaffffebfabfffffffefffefffbfffeeefffeaaag14/efeeeffffff",
  "ffbbbg15/bbbff73ffff37f3fff3ffffaffffffbf3fff7ffff67f3fffbffff77ffff2bf3ff67f7ffa3ffff",
  "effbff63fffff3f7ff33g10/3ff3g14/6fe6effbfbffffffff66ee6f27f36g11/7f32a22ffffeg10/bbbfa",
  "afbbffab2efbbbfbg121/effafffffbff6fefafffeaff6ff37f6feeff6ff3ffffffffefef7ffffbbf7fe6f",
  "fefaf3fffag11/a3ag13/7fb3fffbfbffffffffbffbbfffffffbbfbbfffffffbbfbfffbg11/bfbbfffffff",
  "bbffbfffffffbffbbffbffbfffffbg10/bff7ffeg20/efffff66fe6fefffeffffffff7efff67fe6f77ffff",
  "e7ef7fffffff67fe7ffefeef77g17/3ffff77g11/aebff7bf3fffaafff73fbefffffffffefff72fbg15/ea",
  "baf72f3bff2a3bffbbfbg20/7f3bff3f2affaebfffbf33fffeaffffff7fffffffffeffff6e33fffffffffe",
  "fbffffbbffff23ff6f2aff3ffbg13/"]

/-- Packed bitset 47 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask47 : Nat := sunMask% [
  "g30/7ffffff7g41/7g29/bg11/3g17/bbfffffff7g29/7fffbfbffffffff7fffff7g28/7ffffffeefffaff",
  "fffffbfbfffff7fffffff66efffffffffe7g11/eeffff6g22/3fbg13/7feg11/eg12/7g22/67g17/7ff7g1",
  "1/7g13/7bg10/77ffffbg11/b3fffff3fffffbffff77g10/7ffffffeg17/bfffffbg10/77g17/bg34/7fff",
  "7g29/bffbffbffbg232/efffffffff7g19/7g29/efffffefeffffeefffeefffffeeg15/7g17/bg53/bg270",
  "/7fffffeeg28/6g18/eg10/6g11/7ff7g139/eg41/eg17/efffffffbg17/bg130/eeg10/7ffffffffeffff",
  "ffffeg17/6efffffffeffffffffeefeg31/bg39/7g13/bg27/bg121/77ffff7g12/effff7g12/3fffffbg3",
  "4/bafffff3g16/77g29/bff3ffbffbfffffeffbffffffff7g15/eg19/efffff3ffffffffbg17/bffffeag2",
  "0/efffbfffeeeg34/bbg21/7fffff7g41/7g11/7g17/7g41/eg27/eg33/bfbfaeffbfffbfffffbfbg133/7",
  "g35/efeg15/efffffffag13/ag13/7g137/eg15/effffffff7efffffffff77ffffefefffffffffeffffffe",
  "ffeff7g35/bfffffbfffffbfffff3g36/bfbff3ffbff3bfbffbbfbg32/aeffffbff7g21/eg31/7ffeffeff",
  "3g16/"]

/-- Packed bitset 48 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask48 : Nat := sunMask% [
  "fffeg26/7g86/7fffbf3g18/bffff7g30/7fffbbbg37/7fff7f7feffffeefffbfff3g11/6fffffff6eefff",
  "ffffffeg12/eeffffeg22/3g15/7f6ffeffffeeg18/6g19/6g12/eeffffffeffffefeg19/6g11/7g17/bg2",
  "9/7g24/bfffffbg10/7g18/bf3g14/bffbg14/7g26/bfffffffffbfffffbg13/7g221/eg64/eg17/eg33/b",
  "ffbg23/bg297/beffffeg29/eg18/efffffffbffefffffbffbfffbf3g38/bf3ffffbffffff3fffbg23/bg1",
  "7/bbbfffbbg12/7g17/bfffffbfffbfbg11/bg20/eg24/bbg16/bfbg113/effffff7ffffffffeeg19/6fff",
  "effffeg17/eef7fffffeffefefffeefeg31/bg62/bg18/bg121/7fffff7ff7ff7ff6fffefeg17/3fffbg34",
  "/befffffbfbg14/3bfbfffffeg10/eg10/bff3ffffbffffffeffbffffffff7g15/eg18/eefffff3g25/ebe",
  "ffffaffffffffbg11/efffbfffeeeg34/bbg21/7fffff7ff7ffffffffbffffffffbg11/3ffffffff7g26/b",
  "ff7g23/3ff3g14/6fe7fffbg54/bfbfbffbfffabbeffbffbg160/3g10/eg35/ebbg130/eg26/7fffffffff",
  "efffffffffefffffffff7fffffffeg16/effeg38/eebff7ff3g11/befffffffffeg22/eabaf7ef3fffeabb",
  "fffbfbg28/eg11/bbg11/7fffffffffeg17/effffffbbffffafffefaaffbffbg13/"]

/-- Packed bitset 49 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask49 : Nat := sunMask% [
  "fffffffff7fffff7g14/77g53/7g19/7g33/7ff7g11/7g44/7g22/7fffff7fefffffffffeg23/7fef7ffff",
  "fffe7g12/eg27/7g14/77fefeeefffffffeffeg12/eg19/eeg58/77g20/7g11/7ffeg17/eg22/77ff7ffff",
  "fff77g52/7g41/7g14/7g18/efffefffeg25/eg106/eg11/efffffefffffeg43/7fffff7g18/7g26/eg25/",
  "7g17/7g339/7g17/7ff7g56/7g140/eg23/eg19/eg174/eeg10/7ffffffffefffefeg20/effffffefeg77/",
  "7g38/7g136/7ff7g11/effeg35/eg26/7g14/7g19/eg13/7fffff7fffffefffffefffff7g15/eg18/7g32/",
  "efefeffeg20/effffffffeeg195/7fff7g52/7g142/efefffeffffff77g21/ef7g17/7g169/eg25/efffff",
  "ffff7g29/7g41/7ff7g57/7f7g29/7fffffffffeg65/7f7g20/"]

/-- Packed bitset 50 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask50 : Nat := sunMask% [
  "g30/77g47/7fffff7g56/7g11/7ffffffff7g29/7g34/7feffffeefffeg15/efffffff7eef7ffeffefe7g1",
  "1/eeffff6g22/7g15/7fefefefffffffeg11/eg23/eg21/7g11/7g25/7fffffefffff6fffff7g17/7effff",
  "6fffff7ffffffeg22/7g11/7g53/7fffff7g35/7g149/7g29/7eg11/efffffeg11/eg16/7g35/7fff7feg2",
  "3/efffffeg12/efffffeg16/7g342/7g17/7ff7g23/7g32/7ff7g137/efeg21/eg17/efeg17/efffffffff",
  "eg146/eeg10/7g14/effeffffffeg10/6efffffffeffefffffeeg67/7ffffffff7ff7g26/7g148/efffff6",
  "g11/eg17/efffffeg17/eg23/7g19/eg13/7fffff7fffffefffffeffffffffeef7fffffffffefffffffeff",
  "fffffffeg33/efefffeeg16/efffeffffffffeefffeeeg15/efefeg155/eg39/efeg20/eg186/ef7g17/7f",
  "ffeg13/eg151/efffffffff7fefffefffffffffefff6fff6f7fffffefefffffffff6fff7fffffeg73/77g2",
  "2/77fffff7g35/7fffffeg65/effeff7g16/"]

/-- Packed bitset 51 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask51 : Nat := sunMask% [
  "g15/7g17/7fffff7fffff7ffffeg16/7eg16/7feg14/efe7ffffffff7ff7ff33f3ffbg11/37f7bffff7fff",
  "bb3g21/bff3fbfbbbffffffff7f7ff77ff7fffffff3bf3ffffffff7fffff3fafffffffffafff2g11/6fffb",
  "f3f6fef7fffffffe7ffffffef2fbfeg27/3fbg12/77f3beafffbeafffefaag11/6fffeaag13/7eg10/beeb",
  "fffffffffae2eg16/7g14/77fffffffeffffffffb7f7bffff77fffff3feefeffffffff77fffffeg17/afab",
  "f33ff3ffffffff7f7g20/bg11/bfbbfffffffffbb3ff7ff7g22/bbfffffffffbbfff3bg10/7ff7g20/baff",
  "ffaafeefbg15/bffefeffffffffeeffffffffbg20/bg40/bag14/efffaeeffeeefffffffffefffffaefffb",
  "g12/aaefffbbg24/7fffff7g12/7ffff7g10/eeg15/effffffeg17/eg18/7g11/77g28/3ffffffbf7ff7ff",
  "ffffff7g26/7ffbg246/3affffaeg18/beffffffff6g11/effffffefafffffbffffffffbfbbffbbg28/bb3",
  "fffffffffbf3ff7fbffffff3fffbf3g21/bg17/bb3ff7bbg11/b7g21/bfffffbffffffbg10/bg23/bg17/b",
  "bg136/7ff7g20/7f7ffffff7ffff7g39/7f7g32/b7fbffffffffbbfbg15/bbb3ff7g17/bffbfbfbbffffff",
  "fff3bfffb3bf3g25/ebbffffbg12/bfbg11/ag13/eg13/eg16/bbfbfffffffebefffffffff77f7ff33f3ff",
  "fefeffbag13/3fffbf2fffffeg33/3f3ff3g11/23fbg15/beg10/af62ffff3ffffffeffbfeaffff77fffff",
  "fffeffffffeffffffaaffffffffee6effbff3g25/ebaffffaffffeefeag11/effbafbfeeeeg22/efafffff",
  "fffbbffffbg11/bafffffffff77f7ffa3e3ffbfffff7bf3fff7f3fffff3fffbe3ff67efffffffff67fffff",
  "3efffbfebfffffffffbf7ff3g11/2g17/6fe7fffbg10/7g17/66ef7g21/bfbffffffffab3efffff3g135/e",
  "fffffeffffff67ffff7fffff7g10/e6g18/7g15/e7g16/eg18/efffffefffefeeg16/eeg23/effffefffff",
  "ffffeffeg25/77ff7g13/efffeff7f7ffffffefffffffffe6ffffffff77fffff7ff7g14/effef77ff7g25/",
  "77e6ffffeaff6ff2ffffb7fffff3efffffffefe6fffffffff7g12/aaaffffffff7a2bfffbfbfffffffffab",
  "ffffffff77f7ff3ffffffaebfffefaaffffbffffff7fffffff7fe77g14/eefbffffbbffffffff7f3bf3bff",
  "bg13/"]

/-- Packed bitset 52 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask52 : Nat := sunMask% [
  "g114/7fffff3bf3g14/7ff7bffff7g27/bff7fbfbbbg37/7fffff7fefffffffffbfff3g11/6fffffff6fef",
  "ffffffffefffffffff6fbfeg27/3g14/77f7feeffffeeg18/6fffeg15/7g12/eeg10/eeg88/eg17/bfffff",
  "bg46/bffbg14/7g26/bfffffffffbfffffbg10/7ff7g20/bag10/bg18/eg10/eg30/bg152/7g57/eg60/3f",
  "fffffff7g288/beffffag29/eg20/efffffbffffffffbfbbffbbg40/bf3ffffbffffff7g27/bg23/bbg40/",
  "bffffffbg34/bg17/bbg139/7g29/7g79/bg59/bffbg18/bg127/7fffff7ff7fffefeg17/3g45/bfbg14/3",
  "bfbg16/eg18/3g18/7g32/efeffffff3g25/efeffffeffffffffbg11/efffbfffeeeg35/bg27/7ff7ffefe",
  "7ffbffffffffbfffff7fffff3ffffffff6feg21/bfebg26/3g17/6fe7g14/7g43/bfbffffffffabbefffff",
  "3g343/7fff7g29/efffffffffefffffffff7g24/effefffff7g25/7fe7ffffebff7ff3fffff7fffffbefff",
  "ffffffeg23/abafffffffffabbfffbfbg19/7fffff3g15/bg11/7fffffff7fef7g14/efffffffbbg10/bbf",
  "fbffbg13/"]

/-- Packed bitset 53 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask53 : Nat := sunMask% [
  "g102/eg17/3bf7g23/7ffffbbg26/bfbbg18/7fffffff3bg18/afffffffffbg19/bfffefeg21/bfeg27/bg",
  "17/bfeefffbfafffffbg16/ebag26/eebfffffffffag89/eg17/bfbfffbg60/bg29/bg10/bfffffbg35/af",
  "fffbbg20/bffeg41/bg168/eg111/7ff7g285/baffffag29/eg20/efffffbffffffffbfbbg32/bb7g23/7f",
  "ffff3g81/bfffffbg41/bg17/bg175/7g74/bg32/b3g20/bffffbffbfffffffffbfffffbff3g26/bbffffb",
  "g26/bg44/bbfbffffffffbg10/7fffff3bf7g23/3fffffbg39/bfbg14/2bfbg15/beg12/7g17/ebffff7g3",
  "3/effffffff3g25/efaffffeffffffffbg11/efffafbfeeeeg22/efafffffffffbg33/ag35/eg23/bg83/e",
  "eeg25/bffffffffafbeg349/7g43/e6g33/eg36/e6g11/3g11/7efffffffffe6g22/afafffffffffaabfff",
  "bfbg10/bffffffff7fffff3g37/eg16/efffffffbg11/bg20/"]

/-- Packed bitset 54 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask54 : Nat := sunMask% [
  "g102/efeg47/bbg28/bbbg14/7g11/bfbffffffff7fffffbfafffffffffbfff3g19/7feg10/7ffffffff6g",
  "31/3fbg15/bfeeg11/bg45/eebg11/bg41/eg29/eg35/bg64/bg29/bg15/7g11/7g29/bg21/bffeg194/7g",
  "15/eg73/7g49/7g29/bg246/3afffffeg49/efffffbg11/bg32/bbg30/bg58/bg226/7g125/bg20/bg73/e",
  "bbffffbg26/bg27/eg17/bfffffffffebeg15/3g38/eg35/bffbg11/2ffbg15/beg30/ebg28/abg17/3g25",
  "/efag34/eeeg22/efafffffffffbg33/bfeg35/eg23/eg15/bg36/bg54/bfbfffffffffbbg350/77g42/ee",
  "ffffffff7ffffff7g22/77g36/eafffffbg22/eeg22/ag17/bg11/abffffffff77ffff3ffffffbebg28/eg",
  "16/efffffffbg11/bffbg17/"]

/-- Packed bitset 55 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask55 : Nat := sunMask% [
  "g15/7g17/7g51/7g18/e7g33/7f7g57/7g22/7fffffffefffffffffefff7g19/7fef7ffffffff7ffffffef",
  "7g31/7g14/77fffeefffffffffefeg33/eg11/eeg12/7g17/7g14/77fffffffefffffffff7f7g15/efeg15",
  "/eg23/7g13/7g50/7ff7g38/7g11/7ff7g26/eeg23/eg107/efefffffffffefffffeg49/7fffff7g17/7g2",
  "7/effffffeg36/7g50/7ff7ffffffff7g26/7g249/7efffffeg40/effffffeg370/7g146/7g38/7g136/7f",
  "ffff7ff7fffffeg65/7g14/7g19/eg10/eff7ffff7g12/effff77ffffffffeffffffeg18/7ffffff7g25/e",
  "fefffffffffeg24/eeeg22/efeg169/7g56/7g142/efffffeg12/7g16/e7g18/7g33/eg117/77g16/effff",
  "ff7g18/eeffffffff77fffff7g22/77g36/effffff7fffff7g16/e7g22/efeffffffff7f7g27/7f7g10/ef",
  "fffefeg22/ef7g14/eeg16/7f7g20/"]

/-- Packed bitset 56 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask56 : Nat := sunMask% [
  "aaffff193f3f20ef0f002f1fc02f0f002f0f23afaff82fafffffff222f2f007fffffffff50af0ff0ffff62",
  "2f2f133f1fffffffff7fffb77fff55df5fffffff11ff1f115f1f195f1f31df1ffd5f7f3fff5ff37f3fffff",
  "ff115f5g13/737f3f575f5f37ff3fb9dfff73ffffb99fbf226f2f320f3f201fff201f2f3f9f3ffc4f6f300",
  "f6f222fafa0efffffffff608f2f62ff2feaafaf331f3ff2bf2f311fffffffff111f1f88cfcf6fff3f001f0",
  "f002f0f81cf1ff99f3f500f6faaafaf026fff0f1f1ffffffff0ff0f622f2f131f1f33bf3fb11fff2a7fff1",
  "91f9f084f8f080fdf2a2faf191f9ff98f8ffa1faf580fcf2f3faf2a6fff080ffff8cfafa8ff8feb2faf1b1",
  "f9f2abfbf391fffbbfffff7ff7ffaffafffffff327f6fffffff33ff2fff7faf327f6f767f6ff27fff327ff",
  "ff2ff6f36ff3ffbffaf337f3fffffffb77fffaeg10/cccfcffcaf9f8c8f8f8c8fff8d9f8ffd9fbfbeafefb",
  "fbfbfffffffac8f9fcd8f8fbdff9feeafaf9f9fffafffaffffffffaffff9f1f1f084f0f2a2f3f088f0f180",
  "f0f09cf0ffaff2f9c0f4f6e6ffffc6fff080f3f4ccf4fffff0f6a2f2f1b1fff2fff2f399fffaaffff511f1",
  "fc44fff020f9faa8fff222f2f059f0ff81f3f322fff666f6f006fff400f1ff48f2f20ff0f622f2ff31f1f2",
  "2bfafb99fffbfffff9f9fff8fdfcf8faf9fcf8f9fffffff8f8fafffffafdfcfcfafffafafefff8f9fbfcf8",
  "f8fffffffefbfaf9f9f9fafbfafbf9ffff37fffff1f1ff1df1ff11ffff55fdff11f1ff19f1ffd1f3ff11f5",
  "ffbbfbff9g11/1ff1ff9fffff33f3ff31ffff3bf7fff1fff2f7fff1f1f1f0f4f0f4f0fff0f0f0f0f2fffaf",
  "af8fff0f2f1f2fffffaf2f2fefff1f1f1fff8f0f2fff1f6fff2f1f1f1f6fff6f3f1fff22ffff511f1f084f",
  "0f842f1fffffff000f0f038f1ff88f2f104f4f2a2f6f006fff000fff408f0f22ff2f632f2f1f1f1faabf2f",
  "319fff327fff111f1f10cf0ff2ff3f3faf2f100f0f198f2ff82faff55fdf323f2f106fff900f1f72af2f30",
  "ff0f722f2f1f1f1f32ff2f311fffbfffff9f9f9f8fcf8f8f8f9f9f9f9fefdfcf8f8f8fff8fbf9f8fcfafaf",
  "af8fefff8fcf9fcfcfcfafff8fefffef9f9f9fafbfefbfbfff22ffff3fff3f0fff0ff0ff1f00ff0f00ff2f",
  "05ff0ff8ff2f11ff5f22ff2f00ffff20ff1f63ff6fa4ff0f66ff2f3fff3f23ffbf35fffffa7ffff19fdfff",
  "4ffff22g10/00fcfff8fefffffeff22feffa2feffffffff00fffffcfcffaffcff22feff31fdff6bfeff11f",
  "ff337fff113f1f91cf1fffffff110f0g14/92f2f110f4f332f2fff6fff33af3f5f8f8fb9ff8f732f2f1f1f",
  "1f77ff6f311fff6a7fffbfdf9f2a6faf480f9f4c4fff480f8f29af8ff80faf180fcfffffff08efff191f9f",
  "488f8fffffff6e6fef1b5f9f2abfaf391fff227g15/401fdf0f1f4fff1f4f019fcff81f7fffffff223f6f4",
  "47fff001f5f519f5fa8ffff627f6ffb9fdfabffef757fff7f7fff333f3f10ef0ff02f1f102f0f103f0f11b",
  "f8ff8ffaf322f6f766f6fffffff10af3f50af0fffffff766f6f13bf1f32ff2f757fffafffff999f9f88cf9",
  "f889f9f888f8f99bf9f898f8fff9fbf988fcfaaafffffffff888f9fccefcfecffffeaafafdfdfdfabbfaff",
  "fffffbbffff113f1ff17f1f3f3fbff17f1f113f3f11bf1fffffff333f7f333f3f5f7fff113f1ff5bf1f75f",
  "f5f73bf3f133f1fb3ff3f313fffbaffff331f1f105f0f100f1f5f4f4f108f0ff18f0ffc4f6f5fffff322f2",
  "f116fffffffff508f8ff8ff8fff2f2f9f9f9f32ff2ff11fff2fffff91ff1f00ff0f51ff1f9fff8f00ffff0",
  "1ff0ff8ff2f12ff4f22ffaf00ffff40ff9f40ff0f30ff4feaffaf93ff1f22ff3f31ffffabffff557f5f115",
  "f1f412f1fffffff676fff0f9f0ff90f2f110f4f232f6f096fff011f1fc58f0f21ff8f63ff2f131f1f23bff",
  "f3f9fffaag10/086f0f0a2f1f193f1f082f0f49af0ff8af2f182f4ffa2f2f2eefff882f1fffffff2cff2f6",
  "b2f2f1b3f1fafffafb93fff337fff99bfbf226f2fffffff000f0f802f0f818f0ff80f2f110fcf333f3f006",
  "fff200f1f5f9f1f22ff2f6a2f2ff31f1faabfafffffffb37fff555f5f115f3f111f1f111fff391f5f919f1",
  "ff91f3f113fff337fbff17fff111f1ff19f3f31ff1f73ff3f139f9f33bf3f755ffff27ffff11f9ff0ff0ff",
  "00f1ff11f1ff00f0ff18ffffc0faff00f6ff2af3ff06fffff0ffff8ff0ff8ff8fff6f2ff31f5ff6bf2ff11",
  "fff"]

/-- Packed bitset 57 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask57 : Nat := sunMask% [
  "aaffff113f1f006f0f002f1f002f0f002f0f23af2ff82f2fffffff222f2f007fffffffff50af0ff0ffff62",
  "2f2f133f1fffffff7f7fff337fff555f5fffffff11ff1f115f1f115f1f11df1ffd5f7f1fff5ff37f3fffff",
  "ff115f1g13/737f3f575f5f33ff3fb9dfff337fffb99fbf226f2f300f3f201fff201f2f3f9f3ffc4f6f300",
  "f6f222f2f206fffffffff608f2f20ff2feaafaf331f3ff2bf2f311fffffffff111f1f88cf8f2fff3f001f0",
  "f000f0f018f1ff91f3f100f6faaafaf006fff0f1f1ffffffff0ff0f622f2f131f1f33bf3f311fff2a7fff1",
  "91f9f084f8f080f9f2a2faf191f9ff98f8ff81faf180fcf2f3faf086fff080ffff88fafa8ff8f6b2faf1b1",
  "f9f2abfbf391fffbbffff777f7ffaffafffffff327f2fffffff33ff2fff7f2f327f6f767f6ff27fff327ff",
  "ff2ff2f32ff3ffbffaf337f3fffffff337fffaeg10/cccfcffc8f9f8c8f8f8c8fff8d9f8ffd9fbfbeafefb",
  "fbfbfffffff8c8f9fcd8f8fbdff9feeafaf9f9fffafffaffffffffa7fff1f1f1f084f0f2a2f3f080f0f180",
  "f0f098f0ffaff2f180f4f6e6ffffc6fff080f3f4ccf4fffff0f6a2f2f1b1fff2bff2f391fffaaffff111f1",
  "f444fff000f1f888fff222f2f019f0ff81f3f322fff666f6f006fff000f1ff08f2f20ff0f622f2ff31f1f2",
  "2bf2fb99fffbfffff9f9fff8fdf8f8f8f9f8f8f9fffffff8f8fafffffafdfcfcfafffaf8fefff8f9fbfcf8",
  "f8fffffffefbfaf9f9f9fafbfafbf9ffff37fffff1f1ff15f1ff11ffff55f5ff11f1ff19f1ff91f3ff11f5",
  "ffbbfbff9g11/19f1ff9fffff33f3ff31ffff3bf3fff1fff2f7fff1f1f1f0f4f0f0f0fff0f0f0f0f0fff8f",
  "8f8fff0f2f1f0fffff2f2f2f6fff1f1f1fff8f0f2fff1f6fff2f1f1f1f6fff6f3f1fff22ffff111f1f004f",
  "0f000f1fffffff000f0f018f1ff80f2f100f4f222f2f006fff000fff408f0f22ff2f632f2f1f1f1f22bf2f",
  "311fff327fff111f1f104f0ff2ff3f3f2f2f100f0f118f2ff80f2ff55f5f323f2f106fff100f1f72af2f30",
  "ff0f722f2f1f1f1f32ff2f311fffbfffff9f9f9f8fcf8f8f8f9f9f9f9fcfdfcf8f8f8fff8fbf9f8fcfafaf",
  "af8fefff8f8f9fcfcfcfafff8fefffef9f9f9fafbfafbfbfff22ffff3fff3f0fff0ff0ff1f00ff0f00ff2f",
  "01ff0ff8ff2f11ff5f22ff2f00ffff00ff1f63ff2f20ff0f62ff2f3fff3f23ff3f31fffff27ffff11fdfff",
  "4ffff22g10/00fcfff8fefffffeff22feff22feffffffff00fffffcfcff0ffcff22feff31fdff2bfeff11f",
  "ff337fff111f1f114f1fffffff110f0g14/90f2f110f4f332f2fff6fff332f3f5f8f0fb9ff8f732f2f1f1f",
  "1f77ff6f311fff2a7fff9f9f9f2a6faf080f9f4c4fff080f8f098f8ff80faf180fcfffffff086fff191f9f",
  "488f8fffffff6e6fef1b1f9f2abfaf391fff227g15/001f5f0f1f4fff1f4f019f4ff81f7fffffff223f6f4",
  "47fff001f5f519f5fa8ffff623f6ffb9fdfabbfef755fff7f7fff333f3f106f0ff02f1f102f0f103f0f11b",
  "f0ff8ff2f322f6f766f6fffffff102f3f50af0fffffff766f6f133f1f32ff2f757fffafffff999f9f88cf9",
  "f889f9f888f8f999f9f898f8fff9fbf988fcfaaafffffffff888f9fcccfcfecffffeaafafdfdfdfabbfaff",
  "fffffbbffff113f1ff17f1f3f3f3ff13f1f113f3f11bf1fffffff333f7f333f3f1f7fff113f1ff1bf1f75f",
  "f5f733f3f133f1f33ff3f313fffbaffff111f1f105f0f100f1f5f4f4f100f0ff18f0ffc4f6f1fffff322f2",
  "f116fffffffff508f0ff8ff8f7f2f2f9f9f9f32bf2ff11fff2fffff11ff1f00ff0f11ff1f9fff8f00ffff0",
  "1ff0ff8ff2f10ff4f22ff2f00ffff00ff1f40ff0f30ff0feaffaf13ff1f22ff3f31ffffabffff555f5f115",
  "f1f010f1fffffff676fff0f9f0ff90f2f110f4f232f2f016fff011f1f418f0f21ff0f63ff2f131f1f23bff",
  "f3f1fffaag10/086f0f082f1f193f1f082f0f09af0ff82f2f182f4ffa2f2f2a6fff082f1fffffff28ff2f6",
  "b2f2f1b3f1fafffaf393fff337fff999f9f226f2fffffff000f0f000f0f018f0ff80f2f110f4f333f3f006",
  "fff000f1f5f9f1f22ff2f622f2ff31f1faabfafffffff337fff555f5f115f1f111f1f111fff111f1f119f1",
  "ff91f3f111fff333f3ff17fff111f1ff19f3f31ff1f73ff3f131f1f33bf3f755ffff27ffff11f1ff0ff0ff",
  "00f1ff11f1ff00f0ff18ffff80f2ff00f6ff22f3ff06fffff0ffff0ff0ff0ff0fff2f2ff31f1ff2bf2ff11",
  "fff"]

/-- Packed bitset 58 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask58 : Nat := sunMask% [
  "bfffffbfffffbfffaffffffff4ffffffffbfffffbg14/effefbdg11/4fffffeg11/7g18/7fffffff7fffff",
  "ffbffffff77g10/7g10/bfff7g15/7f7g15/7fffffffffb7ff3fbg11/bfffbfbfff7ffffffff7ffffffff3",
  "fbfff7g13/b7g17/7ffffffff3g11/bff7ff3fb7g14/7fefffeg11/eg14/dfffffeff6ffeffefefffffeg1",
  "2/6ff7g14/7ff7ff7g12/dfffffdfeffddffffeg11/ddffffedfffffdfefffffefffffffffdg10/eg12/df",
  "fffefffffdffffbfffffffff7fffffag11/eg11/7fffffffb6fffff7g17/6ffefb6ffffffffeff7ff7ffff",
  "fffbg119/bg18/eg17/effffbg17/bg29/bg11/bfffffff3f3fff7fffb67ffffebffffe3f2fffffffffbg1",
  "0/67f6fbf7fffff3fffffff6fffff7ffffffff73f3fffffffbfbg11/dfffefdfefeg21/bg11/efffffefff",
  "ffffeg17/efffefffdfbfefffag231/3f7fbf5fffb77g11/1f7fbfbf7fff9fffb7ff7fff3f7fbfffffff5f",
  "fff7ff7fb7ff7fff7f7fff1f7fbfbf7fb7bfffb6ffffffffbffffffff6ffffffbfafff1f3ffddffffcffff",
  "f55fffb6ff6fbf7fffff1f3ff6ff6ff6ff7fff7f2fff1f3fffff2fbf3g11/9fbfffdfafefffffff9fbfffd",
  "fefff9fffff9g15/efffffefdfffefffefefffbfefffefffffffefbfefffbfffa6ffffbfffbfaffffff4ff",
  "fffcffafffff2fafffbg13/beff6fafffffafff3ff7ff7fa6ffffffffafffff3fe7fffff7ffffff7fffffd",
  "fffff5g17/5feg15/bfffff3fefffffffff1g22/7dg10/73ffff77fffffff3fffffbffffffff73fag15/bf",
  "fff77f6fff3f6g11/bfffffefffffbfff7g10/7ff7fffbffffe7fffffdfffff7fafff7ffffc5ffffe1fbff",
  "dbfbffc9ffffe3feffffffffdg11/cffefffffffff7fefff7fbfffbfaffd3g22/4g16/bg17/b6ff6ffdfff",
  "fbffffff5ff7fbeffffffff6fffffffbfffeffdffffff7fffffbfbfffff2fff7ffff63faffe7f6fffffbff",
  "efffff6ffeffe7g11/bf3g15/7fffffff7ff6ff2g115/bfffffff3f3fffffffbffffff57fbfff3f3fffbf3",
  "g14/77fffff7fffbfff7ff5ff7g11/3ff7bfffbfffffb5g10/bf9fffbfdfaffcdfffffdffffeffafffbfbf",
  "fedfffffffffbfbfeffdg11/dg23/effaffdbg13/7fffff6ff7g11/efffff7fffffeffffffff6g20/effff",
  "f7ff7ffffffff7ff7ffffffff7ffffafffffff7f7fff5f3fe5g16/afdfbffddfffff5f6fb7ff7fbf7fffaf",
  "5fffffffffa7ffbfffff6ff75f7fa7ffffbfffffaeg14/6ffffffffdg11/dff7ffdfffffcffefffffffbff",
  "fffafff7ffffffffeffffeg11/bfffeffdg16/ef7f6ffffffff67fefff7g10/cdffffdffeff7ff7ffdffff",
  "ffdfffffffffe6ff7feffffff7ff7fefffeffffffff77fffff7f7fbf7f3fb77fffff3fffff3fffbfbfbfff",
  "bffff77ffff77g21/b7ff3fffffffffbfbfb7bf3ff77g11/bg10/effffff9fffff9ffffd9ffffedffffebf",
  "ffffbg22/eg12/dffffebffffdbfff"]

/-- Packed bitset 59 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask59 : Nat := sunMask% [
  "g25/5ffffffffbg38/5g17/7g18/7fffffff7g14/77g25/7g33/7g13/bg17/bfffff7g56/7ffffffffbg17",
  "/bg123/dfffffffeffddffffeg17/edfffffdfefffffeg33/dg25/7fffffag11/eg11/7ffffffff6g23/6g",
  "17/7g149/eg17/eg83/67g35/7f7fff7fffff7g22/77g23/dfffffffeg23/bg11/efffffeg33/dfffffffb",
  "g231/7g23/dg11/dg23/7g17/7fffff5g16/effffffffbg15/bfag14/cfffff55fffffff7fff7fffff3f3f",
  "f6g12/7f3fff9fffffff3fff3g112/eg17/6fffffcffefffffeg35/7g39/7g31/eg15/bfffff3fefffffff",
  "ff3g22/7g12/3fffff7fffffffbfffffbffffffff73g22/7ffffff3g13/bg11/bfff7g17/bfffff7fffffd",
  "g11/7ffffd5fffffbfffffffbffd9fffff3feg20/dg12/7fffff7fffffbfbfff3g22/4g38/6ffdg11/5g36",
  "/7fffffbg16/77ffffeg11/eg24/bg17/7g137/7f7g14/5ffbg11/3g15/7fffff7g10/5g14/bff7bg23/9g",
  "10/ddfffffdffffeffafffffbffeg14/eg41/bfffbg154/ddfffffdg41/dg16/eg14/effffffffdg17/dff",
  "fffcffeg80/6ffeg20/dffefffff7ffdffffffdg22/7g232/"]

/-- Packed bitset 60 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask60 : Nat := sunMask% [
  "g134/7g21/bfff7g33/7fffffffffbfff3g13/bfffbfffff7g19/bg17/bg27/3g11/bfffffbfbg15/7feg3",
  "9/7g13/eg15/7g17/7g23/eg26/eg14/eg38/eg20/7fffffag23/7fffffffbeg23/effffbfffffffffeg13",
  "3/bg36/eg22/bg29/bg19/7f3fffffffbe7fffffbfffff3f2fffffffffbg11/7f7fff7fffff3g23/3f3fff",
  "ffffbfbg15/efffeg41/efffffffeg17/efffeg11/ag231/7g11/7g47/7g23/7g15/bfffffffffbg15/bff",
  "fff3f3g15/7fffbfff6fff7fffff3f3g11/7fff7f2fff3f3fffff2fbf3g13/bfffffafefffffffbfffffff",
  "efffffffffbg15/eg17/efffbfeg11/efbfefffbffffeg10/effffffeg14/6feg21/7fffffffeg11/effff",
  "fffffefffff7feg43/7feg21/7fefffffffff7g35/7g13/bfffffbg39/7g13/bg15/7g17/bg19/eg83/eg2",
  "6/eg38/6fffffffbg11/bg17/bfffeg33/7ffffe7g10/eg24/bg17/7g137/7f7fffffffbg13/7f7fffff7g",
  "15/7fffff7fffbfff7g17/bfffbfffbg17/bfffffbfffeffeg11/effaffffffffeg12/bfeg38/effag123/",
  "7g41/7g41/7g16/eg14/eg32/eg16/ag17/eg11/bfffeg19/efff6fffffffff7fffff7g25/7g19/efff7fe",
  "g11/efffeg134/effffffbg22/ebfffffbg40/ebfffffbfff"]

/-- Packed bitset 61 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask61 : Nat := sunMask% [
  "ffffff7fff3ff3ff6ffffffffbff3f77ff2ff3ffeg14/bffag13/73fffff3ffffffff2f77ff7g32/bfffff",
  "bff3ffbff3fffff7g14/7g14/7g14/3ff3ffffffff7ff3g13/bfffbf63ef6ffeefffafbfffaabfaf3fff7f",
  "feefffffffffeeffefe7eg10/2affff2ff3feaefaffbbfffffffff33bg13/7fefefefffffffeg11/e7g11/",
  "6ff7feeefef67efffefff7ffffffff7ff7f66ff7fffffff7fff7fffffff3affff3fffbf2befbfabefffabb",
  "fbf3bffbffbfffffabfff7bbfff6fffff7fefffeaafffffefbfffffffebafbffbffbf3bbfbf7ffffffbfff",
  "fffff7ffbffbg11/7fffffff7fff7fffffff7fff7f7fff7ffffffffbfffffbffff3fff3ffbffbf7bg130/b",
  "g17/bbffff3affffbbfffffag10/7g11/baffff7eg11/affff7bffffbg11/aaffffffff3fe7efffaaefffa",
  "bafff22af2fafffeffebfff3aafff66ef6f67efffe2affff6afafaaffbf6abf2ff7ff7f3bbfbfbbbfffbg1",
  "1/bg23/bg17/bfffbfffffffbfffbg25/bfffbg233/7ffbeffffeeg10/3ff7ff3ff7ffabffff2ef7fffff7",
  "ff7effff2affff3bffff2fffff3af6fffbf7ffbff7ff3bfff3bffff7g12/bffffbfafff3bafff3bfffffbe",
  "fffffffff3bbfffffffffbbaffffbafffbbffff7bafff7fbfff3fffff3fbg13/bfffefafefefffffbfbfef",
  "ffefffffefffafffffffffefafafefefffffefffffffffefffbfefffefffffbfffbfffffbfffaaffffbfff",
  "ffag11/abfffffaffffaffffffeffffbbffffbbg10/aeffffebffffaeffffeeg16/bg19/effffeeg10/6eg",
  "16/eefffffeg10/eefffffffeffefffff6efeff7g16/33ffff3fffbfb3ff3g26/bffff33ff7f73ff3fffff",
  "ffbbffbf7fbfbffffffff3bfff7fbf3f77ff7fbbbfffeeffffbfffffabffaffbffffefffffeaffafabffef",
  "faffffbag10/efffffbbffffeag17/bffbfbbffbfbbffff33g17/effffffff7fffbfff33ffeffbbfffffff",
  "ff76ff6fffffffbfbfffffffffbaffff73ff6ffbbfffbbffff77g14/7ff7ef2ffffffffbaf3ff2bf2fffff",
  "effafffff6bf7ff6ef6fffffffffaf3g14/7ef6fffbf3ff3ff3fffffffafffffbfffbfabefbfaag10/bbbf",
  "ffefffefffbffffeefffafafffffffffaaefbfefefefffffffeaafefffffffbbbfbfffffffbbffff3fff3f",
  "ffffffbffffffbff3ff7ff7f77ff7fffffff33ff7f33ff3f7fffffb3ff7ff7ffff77ff7f73ff3f73fffff3",
  "ff3f33g10/bfffbfbfffefbeg10/beafafffffeffeeg11/afafffeg10/eafaffeffbfffafbfffbfbfffffb",
  "g115/abg10/b3ffbffbg16/2g11/b3afff33g10/a3bfbff7afafffffff67ffaf73bfff73bfff3fbfffbbg1",
  "0/bfffbfffffffbbbg10/bfffffbbfffbbbffffbbfbfffffffbbbfbg11/bffbbfbffbbfbfbfffbfffbfff7",
  "7g22/efef7fefffefefffeffeeffff7efff77ff7f77ffffeeefffffffff67ff7f6eff6ff7g16/b3ffff7ff",
  "f7f33ff3fbbfffffbbfff3bffffb3ff7ffbbfff33bfff33g17/3bfbfb3ff3f73ff3ffbbfbf33bf3fffffff",
  "f3g11/3fffffaeffffbfffff2eg11/effff6efffffeg11/effffafffffeg11/3fffff7g10/"]

/-- Packed bitset 62 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask62 : Nat := sunMask% [
  "g16/eg41/eg149/3g13/bfffbfffff7g14/bffbfbg36/bfffffbff3g19/bbg14/7feg39/7g13/efff7g11/",
  "7feg15/7g17/bfffffbffbffffffbfffffffbffbfffffabfffffbg11/efffffefffffffbfffffffffafbff",
  "ffffffbbfbffffffffbffffffff7fffffbg23/7g32/bffffbfffffffffbg133/bg24/affffbbfffffag22/",
  "bg24/bffffbg21/3fefffffafefffffefffeeaf2fffffffffbg11/ef6fffffffffaffffeg12/bf3fffff7g",
  "83/bg361/bg25/bfffffag11/efffffffffbg11/bfaffffbg12/afffffbfffffffffbfbg13/bfffffafefe",
  "fffffbfbfffffefffffffffag15/efefffffefffffffffefffbfeg13/bfffffbffffeg10/eg23/eg29/eff",
  "fffefffffeeffffeg55/eg17/efffffeg11/eg49/bfffffbg53/bfffffbg27/bg130/eg16/bg21/6ffffff",
  "fbg11/baffffffff6fffffffbbg26/afffffffffaf3ffabf2ffffffffaffffffff7fffefefffffffffaf3g",
  "15/efffffff7ffbff3g115/bbffffffff3fffffffbfffffffff3fffff7fffff7fffffffbbfffffbg10/bg1",
  "5/7fffff3ffbffffffff3ffbg10/bfffffbfffeffeg23/eg12/afeg14/effaffeffbfffag145/bg19/bg12",
  "/bffffbbg10/bg35/bg42/bfffffbbffffbffffffbfffffffffbfbg23/bfffbfffffffbg31/7g29/7fffff",
  "ffffefffffffffefff7feg150/aeg11/eg16/eefffffeg22/eg11/bg16/"]

/-- Packed bitset 63 in the quad geo3r10neg y certificate. -/
noncomputable def certificateQuadGeo3R10NegYMask63 : Nat := sunMask% [
  "g30/7g105/bg11/7g29/7g17/7g25/bfffbf6fff7ffeeg11/bfbf3fff7fffeg15/eg12/afffffeff7feaef",
  "bg13/3fbg13/7feg39/7feg27/7fefff7g20/bg23/bg11/bfffffbg23/eg17/bg38/bg19/7fff7fffffff7",
  "fff7f7fff7g14/bffff3fff3ffbffbg152/bffff7bffffbbfffffbg10/7g11/bag17/bfffffbg26/7fffff",
  "ffffefffffffff7fffffeg17/6fef7fefffffeeeffffeg10/6eff7g19/bg11/bg23/bg17/bg11/bg483/bf",
  "ffffafefeg33/efafafefffffffefffffffffefffbfefffeg15/bg160/eefffffeg10/eefffffffeffffff",
  "ffeefeg25/bfffbfbfff3g35/7fffff7fffffffbg27/3fffffffbg113/7g18/eg16/7bg16/7fff6g19/baf",
  "fff7bffeg13/7g21/affffffffbff3ffbffbffffffffbffffffff7fffefefffffffffef7g17/6fffff3g23",
  "/bfffffbfeag11/bffffefffffffbffffeefffefag19/effffffffbbg27/7fff7g17/7fffffff7fff7ffff",
  "fff7fff7f7fffff7g17/7fff7f7fff7g35/effeg24/eg11/afag14/effaffeffbfffbfffffbfbg133/bfff",
  "bg19/2g13/efffbg11/abbg15/6fffag13/3fffffbbg10/bfffbg20/bfffffbg14/bfffffffbbg14/bffbf",
  "fbfffffbg49/eg17/7fff7f7fffffefefffffffff6fff7f7eg28/7fffff7g41/7g29/7g42/afffffbfffff",
  "bg41/bfffffeg11/bg16/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R10NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R10NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R10NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R10NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R10NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R10NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R10NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R10NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R10NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R10NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R10NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R10NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R10NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R10NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R10NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R10NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R10NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R10NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R10NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R10NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R10NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R10NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R10NegYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R10NegYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R10NegYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R10NegYMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R10NegYMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R10NegYMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R10NegYMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R10NegYMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R10NegYMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R10NegYMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R10NegYMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R10NegYMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R10NegYMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R10NegYMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R10NegYMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R10NegYMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R10NegYMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R10NegYMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R10NegYMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R10NegYMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R10NegYMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R10NegYMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R10NegYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R10NegYMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R10NegYMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R10NegYMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R10NegYMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R10NegYMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R10NegYMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R10NegYMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R10NegYMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R10NegYMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R10NegYMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R10NegYMask55
private noncomputable def m54 : Nat := (sunMask% ["g3240/"])
private noncomputable def m55 : Nat := (sunMask% ["g3240/"])
private noncomputable def m56 : Nat := certificateQuadGeo3R10NegYMask56
private noncomputable def m56c0 : Nat := certificateQuadGeo3R10NegYMask57
private noncomputable def m57 : Nat := certificateQuadGeo3R10NegYMask58
private noncomputable def m58 : Nat := certificateQuadGeo3R10NegYMask59
private noncomputable def m59 : Nat := certificateQuadGeo3R10NegYMask60
private noncomputable def m60 : Nat := (sunMask% ["g3240/"])
private noncomputable def m61 : Nat := (sunMask% ["g3240/"])
private noncomputable def m62 : Nat := certificateQuadGeo3R10NegYMask61
private noncomputable def m63 : Nat := certificateQuadGeo3R10NegYMask62
private noncomputable def m64 : Nat := certificateQuadGeo3R10NegYMask63
private noncomputable def m65 : Nat := (sunMask% ["g3240/"])
private noncomputable def m66 : Nat := (sunMask% ["g3240/"])
private noncomputable def m67 : Nat := (sunMask% ["g3240/"])
private noncomputable def m68 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 75778, 38690, 49903, 8150, 35869, 49816, 74564, 109801, 207893, 47127, 183659, 313, 36341,
    33217, 51715, 59086, 213931, 25790, 69983, 25404, 355, 217037, 25449, 115890, 47136, 224064,
    266, 8346, 50759, 32765, 115935, 32435, 82783, 108765, 198571, 33305, 198428, 28523, 92378,
    20608, 39246, 130984, 32351, 25929, 294339, 109840, 223023, 294983, 8918, 244562, 95875,
    193982, 198611, 245629, 39344, 47172, 115995, 39416, 224151, 184087, 9665, 9240, 1272, 76138,
    52491, 118173, 183677, 27712, 229246, 213078, 163214, 185058, 60120, 145549, 48465, 192714,
    110374, 1362, 21426, 85417, 80536, 130484, 32377, 249764, 222693, 294286, 273746, 91193,
    205980, 104504, 80221, 59775, 102829, 243867, 241340, 245988, 92528, 85618, 59911, 38744,
    151125, 22173, 197201, 156670, 80492, 50031, 45966, 103077, 107504, 9208, 198638, 207306,
    59647, 1319, 102836, 28620, 120649, 31966, 116770, 48059, 38811, 25684, 28740, 21390, 21559,
    169531, 256543, 40175, 61511, 246359, 51472, 110926, 289019, 104682, 72408, 131347, 141340,
    96216, 91396, 224229, 101709, 21719, 137126, 83145, 39969, 172145, 168901, 191199, 155152,
    268536, 75318, 229518, 110678, 280426, 212120, 61443, 79892, 47471, 232040, 37274, 157826,
    271523, 111283, 147021, 100565, 48894, 54913, 63197, 34261, 87247, 55040, 237651, 95653,
    248730, 119249, 147125, 4294, 224858, 207373, 269259, 60723, 1911, 71255, 144309, 72534,
    198907, 92503, 92558, 246044, 84931, 151874, 1791, 146070, 85751, 313904, 72593, 169246,
    122094, 131415, 154054, 217274, 121477, 53062, 110861, 172029, 36874, 11273, 188437, 23245,
    229343, 219601, 96988, 100775, 231488, 54767, 172483, 316879, 112208, 97109, 83603, 169365,
    231306, 158262, 97194, 3699, 182148, 107823, 216901, 12189, 30380, 3842, 179105, 72818, 55180,
    206418, 55192, 82304, 111614, 54058, 263695, 225039, 123678, 117297, 36030, 137963, 82655,
    83806, 152471, 77316, 241633, 75578, 2947, 12888, 155385, 228359, 135383, 185710, 145966,
    190608, 145736, 54260, 93570, 144612, 196383, 179226, 128294, 26508, 3343, 199167, 92759,
    168107, 301214, 71887, 152152, 27867, 47380, 288703, 30238, 96328, 53684, 53698, 104966,
    116526, 100813, 29700, 183702, 276732, 234961, 62165, 217547, 117122, 186035, 165859, 261548,
    91644, 34252, 3836, 62274, 141574, 166224, 22599, 144542, 217182, 242168, 212181, 30494,
    30502, 51366, 63869, 55382, 4120, 121768, 197117, 63434, 26932, 54097, 206673, 184627, 141439,
    136279, 22069, 208609, 287536, 271924, 41808, 199439, 12938, 32586, 12945, 203476, 77394,
    203418, 40422, 102877, 286542, 128414, 194443, 71490, 208442, 180463, 11987, 29798, 48930,
    55249, 236076, 27902, 194426, 111819, 63968, 224979, 146607, 51084, 101051, 190777, 139080,
    112707, 54228, 245819, 231024, 324382, 219823, 98043, 82137, 286583, 64472, 322781, 143253,
    143266, 5213, 223632, 208833, 144131, 64542, 252573, 263254, 206226, 296089, 242416, 307918,
    222469, 321434, 254209, 42119, 98191, 132421, 248143, 186357, 283389, 263937, 64828, 291935,
    167468, 289183, 219943, 322460, 325582, 14654, 287595, 193567, 14674, 314720, 108150, 238115,
    257087, 78400, 304374, 108182, 147972, 23819, 42260, 106093, 322909, 186497, 148084, 268851,
    65285, 191733, 139592, 78441, 290933, 176384, 272543, 139630, 318911, 133009, 320305, 261973,
    186624, 225898, 160196, 135530, 212669, 250338, 286644, 229135, 112878, 56274, 326151, 229766,
    322499, 248975, 215098, 66403, 192977, 125713, 176699, 130644, 238205, 125771]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [267114, 253607, 222510, 6153, 306911, 220288, 308756, 269664, 6188, 264239, 164586, 283740,
    297863, 197788, 194903, 133309, 242845, 43028, 84317, 248455, 314526, 267216, 125859, 301158,
    238315, 130105, 195011, 201116, 113349, 324183, 315384, 218348, 215284, 6801, 43528, 148713,
    296248, 198261, 279194, 16051, 187320, 289460, 161123, 187417, 173197, 180342, 312598, 73827,
    322534, 231615, 265901, 161232, 161259, 244673, 195433, 113970, 113986, 126706, 224012,
    259398, 307162, 119407, 57111, 308911, 114083, 233872, 57248, 260081, 294719, 314452, 228700,
    322547, 57452, 57515, 134239, 184766, 223256, 190187, 245944, 255179, 244193, 282130, 322575,
    190194, 264547, 258992, 89834, 311930, 319190, 311949, 117800, 300931, 142091, 313042, 7649,
    322585, 210143, 179837, 288011, 273123, 308347, 187726, 38312, 267580, 57808, 57904, 161880,
    161900, 50627, 121206, 114931, 141087, 141099, 114947, 57995, 273216, 44839, 256822, 17886,
    308420, 297392, 104359, 167088, 217865, 18110, 287030, 253622, 58297, 202447, 259486, 294247,
    103932, 205749, 99220, 101937, 68900, 326164, 18513, 308078, 312071, 262898, 173350, 293780,
    326129, 315394, 127489, 295524, 180745, 228782, 329318, 285248, 213508, 264921, 167885,
    247555, 173416, 247583, 68983, 165311, 69036, 304401, 213866, 167135, 325528, 322597, 295773,
    304180, 271390, 258650, 213299, 117980, 90779, 197184, 118901, 322614, 181476, 299600, 162646,
    287483, 265047, 178355, 127771, 279388, 202813, 115388, 19059, 289773, 101486, 322630, 135029,
    245867, 309804, 101512, 320685, 19233, 202888, 288829, 313257, 268136, 118039, 162756, 308475,
    320140, 256268, 206317, 31605, 268175, 295887, 123408, 192546, 121404, 162939, 69688, 298884,
    295151, 256277, 185570, 240556, 45666]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [35093, 27238, 20137, 240033, 20109, 27271, 20179, 129787, 59066, 115826, 20553, 109777, 91172,
    330, 206552, 51614, 91141, 59025, 20247, 204294, 413, 31902, 33420, 142, 8496, 177, 27288,
    141167, 198505, 70330, 166067, 36387, 32724, 25764, 20400, 116010, 145268, 81919, 108587,
    123604, 165, 70094, 85323, 25513, 231907, 70396, 190698, 32870, 94172, 432, 70050, 74655,
    32699, 45749, 217053, 31934, 216259, 115862, 80398, 21474, 277974, 25594, 20800, 35215, 39331,
    130476, 283519, 92419, 70064, 32684, 51830, 79924, 143030, 28919, 95948, 168803, 123797,
    185688, 25887, 102588, 36135, 235551, 221596, 272318, 171938, 151074, 22191, 237497, 35548,
    28540, 21355, 9695, 75993, 52834, 110400, 102610, 199045, 9951, 997, 21671, 27652, 93344,
    1131, 21371, 70899, 21526, 46206, 76126, 71216, 1459, 52729, 20848, 230818, 77183, 138471,
    189307, 53568, 63076, 137804, 29051, 34275, 92604, 60024, 217665, 52408, 145606, 47328, 22949,
    165704, 52512, 118249, 219311, 61897, 32509, 108813, 83445, 157721, 173815, 91273, 261084,
    71850, 237597, 248596, 154709, 11207, 110840, 10198, 124626, 219453, 191252, 94573, 112082,
    191444, 34127, 120729, 119886, 54907, 313490, 105072, 105090, 119065, 163665, 232157, 107648,
    55036, 55087, 128355, 276532, 248825, 4028, 37060, 72892, 158425, 79457, 207435, 165552,
    155082, 26331, 52806, 47421, 213646, 109996, 218197, 204617, 151194, 33968, 85357, 36653,
    25863, 224262, 143772, 91523, 104556, 168461, 166638, 151846, 141493, 82472, 198920, 60903,
    182001, 94512, 61370, 305205, 206629, 173939, 271506, 154733, 120478, 101761, 154947, 22428,
    10217, 10664, 102077, 110982, 36916, 30264, 11887, 84989, 94676, 219469, 81971, 229350, 54701,
    22541, 71527, 104979, 97036, 158539, 163864, 13180, 13187, 167200, 97140, 3686, 29373, 232385,
    168482, 219404, 169403, 208642, 41735, 208539, 53884, 107824, 34315, 199078, 156799, 53949,
    41747, 87019, 48678, 214467, 230520, 108865, 249816, 96592, 4278, 62587, 116685, 141634,
    13489, 117387, 169497, 158452, 224970, 118374, 292832, 22922, 158487, 169179, 5144, 5171,
    317030, 105791, 105792, 5240, 318842, 129488, 317372, 318849, 281698, 198117, 266857, 108202,
    308591, 65231, 225668, 23916, 5814, 238185, 209258, 176562, 125528, 148468, 170722, 319660,
    322714, 265929, 119417, 288335, 306077, 155847, 44266, 57789, 67992, 291185, 46779, 319326,
    215696, 235677, 168635, 202195, 156083, 90317, 238963, 221149, 234348, 251452, 259446, 101306,
    296429, 162260, 284711, 327422, 270701, 227402, 304161, 319578, 299569, 121288, 221262,
    115327]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [20090, 25260, 47085, 25272, 104, 224034, 150789, 47303, 275738, 214120, 39449, 25619, 145161,
    82267, 8685, 100318, 223070, 25539, 197999, 203356, 8981, 20832, 3152, 174927, 138567, 12013,
    4035, 198468, 464, 33289, 163322, 46190, 234908, 39600, 76848, 180795, 208011, 85841, 208052,
    111373, 26765, 172440, 204772, 185859, 219663, 239436, 182295, 13921, 208581, 232183, 274256,
    269319, 208408, 264052, 139466, 76371, 5973, 238709, 321972, 57642, 161693, 212809, 253732,
    196831]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25272, 25260, 47085, 28322, 51584, 224034, 104, 70015, 31741, 275738, 245076, 32234, 69941,
    145161, 94435, 74788, 39449, 188278, 217498, 29428, 214120, 79300, 85149, 20832, 223070,
    82188, 25539, 163322, 46190, 203356, 8981, 198681, 239370, 59854, 3152, 12013, 29416, 33289,
    1111, 82925, 102607, 30013, 234908, 39600, 94468, 76848, 180795, 11648, 205782, 146142,
    240995, 100544, 29631, 224349, 284268, 22466, 185859, 219663, 222438, 116630, 185918, 34297,
    182295, 13921, 63354, 135461, 232183, 54126, 269319, 301049, 76371, 5973, 95454, 95037,
    327904, 44019, 57642, 253732]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [25272, 47085, 35174, 82199, 231872, 104, 70015, 31741, 70543, 32234, 192621, 69941, 100219,
    275730, 35521, 217056, 102345, 45774, 188278, 29428, 206322, 217498, 74788, 46216, 59854,
    82188, 79300, 218097, 25619, 163322, 203356, 8981, 198681, 100318, 34297, 21335, 33289, 52379,
    1249, 234908, 35951, 94468, 76848, 185639, 11648, 172255, 191068, 208052, 157799, 146142,
    22466, 185859, 219386, 185918, 287106, 263469, 63354, 135461, 232183, 269319, 208408, 62992,
    105472, 98386, 139466, 159647, 95454, 264598, 74057, 180577, 184270, 202736]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [20090, 231872, 70543, 79232, 36432, 150789, 47303, 230873, 45774, 59362, 100219, 82267, 464,
    25619, 204115, 163233, 69941, 51562, 145161, 217498, 223070, 8685, 39449, 157784, 174927,
    198468, 1249, 52693, 116052, 234908, 35951, 46216, 100318, 208011, 207830, 172255, 191068,
    216324, 85841, 71310, 208052, 26765, 185859, 219663, 83757, 13921, 63354, 208581, 13649,
    55560, 208408, 105472, 264052, 139466, 276994, 95454, 264598, 161693, 114961, 162184, 196831,
    202736]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [35093, 20137, 47085, 25272, 27271, 32234, 20179, 118150, 51584, 145123, 69941, 129787, 104,
    206552, 20553, 59066, 82188, 198505, 20400, 109777, 115826, 31741, 27288, 32870, 91172, 33420,
    115862, 413, 8292, 35649, 142, 59025, 31902, 292, 70090, 70330, 36387, 25539, 32724, 102345,
    8496, 141167, 70015, 275738, 165, 277974, 85323, 192621, 190698, 245076, 70396, 229179,
    280365, 80398, 36413, 74788, 92469, 188278, 35548, 79300, 272318, 85149, 283519, 129317,
    185688, 79924, 216259, 59854, 217498, 39331, 33289, 21671, 54244, 239370, 29428, 203356,
    181841, 961, 224195, 180795, 79255, 21335, 102607, 198681, 154820, 25887, 102588, 35677,
    136748, 154732, 101761, 219453, 205957, 52014, 1111, 21355, 198711, 70907, 165704, 198808,
    52729, 1645, 96077, 84896, 165815, 219311, 157791, 261084, 53568, 137804, 120478, 124626,
    22466, 37502, 9947, 82925, 27553, 1131, 30013, 8981, 151318, 52350, 82241, 1678, 32509, 83445,
    242110, 11648, 10111, 77896, 205782, 27800, 189307, 157799, 237597, 146142, 259142, 63076,
    85919, 11207, 204179, 41239, 29631, 47368, 111302, 173981, 120729, 119872, 116630, 232159,
    76285, 34297, 4028, 63354, 199119, 105264, 131705, 141634, 4318, 13489, 204346, 12776, 54126,
    269319, 169179, 217665, 48546, 96240, 249179, 52408, 155080, 79213, 21118, 52806, 47328,
    47421, 33968, 85357, 141225, 230818, 224501, 168461, 263726, 283531, 272211, 157721, 144078,
    46023, 96225, 232115, 100328, 284268, 171901, 102813, 116964, 229350, 54701, 55874, 163864,
    13180, 13187, 167200, 157984, 169607, 122595, 54907, 120556, 266093, 3616, 105072, 79980,
    63764, 175654, 29373, 107648, 55036, 229397, 199078, 285314, 96506, 248825, 48678, 26841,
    194322, 62486, 249816, 96592, 158425, 5024, 142308, 132078, 77722, 120779, 163717, 62642,
    232183, 169497, 158452, 37812, 5104, 55647, 165552, 62992, 3081, 329052, 41934, 129488, 87808,
    108283, 152921, 204369, 141909, 125425, 191881, 238185, 176562, 219003, 276024, 296297,
    173172, 262377, 76495, 325378, 95037, 134154, 44019, 288335, 155847, 293550, 149277, 282171,
    44266, 326263, 300278, 319326, 195889, 168635, 134776, 156083, 197848, 196762, 90378, 259446,
    101306, 162296, 189129, 103971, 202620, 247692, 202736, 115327, 18953, 295014, 79047, 79572,
    183331, 313219, 221407, 239870, 210788, 296723, 48276, 58727]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [240033, 20109, 25457, 20193, 70131, 177, 145268, 145161, 70064, 45749, 94435, 82934, 330, 343,
    25594, 214120, 100287, 116010, 20832, 123797, 143030, 9835, 52147, 31755, 70050, 20848, 92419,
    102610, 74655, 28540, 8610, 151055, 163322, 102897, 52834, 1060, 1227, 237497, 104168, 223070,
    224349, 47679, 12013, 34127, 50105, 91141, 997, 59839, 52511, 22191, 95948, 10819, 10280,
    199045, 152140, 154947, 10217, 10263, 38840, 111373, 22541, 97036, 219663, 229377, 222438,
    92604, 34315, 55087, 128355, 156799, 77573, 107861, 182295, 131912, 13921, 120757, 206170,
    158413, 5144, 318842, 65078, 225534, 235200, 5814, 5973, 266512, 299573, 322321, 253146,
    45273, 284560]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [20099, 25457, 20174, 20193, 70131, 8394, 211142, 212485, 203187, 70277, 70064, 145161, 32333,
    198479, 203176, 25594, 27424, 94435, 198525, 153978, 20699, 104452, 249733, 123797, 92419,
    234891, 31755, 45749, 168036, 9329, 224349, 47679, 163143, 8620, 52379, 145385, 208097, 20832,
    223070, 12013, 29082, 70656, 222672, 52834, 203368, 75075, 9108, 20848, 217146, 143600, 10819,
    10280, 221606, 33777, 135334, 116298, 38840, 111373, 29325, 172065, 219663, 222438, 4924,
    128355, 131912, 13353, 13921, 206170, 2834, 158413, 56035, 318842, 65078, 207229, 5973,
    266512, 180732, 294232, 134767, 161996, 255780, 262827, 188074, 217648, 275564, 322267,
    269219, 284560, 198391]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [25457, 20174, 20193, 35174, 100219, 70131, 212485, 211142, 150786, 70277, 203187, 45743,
    123600, 304254, 198479, 198525, 123797, 94435, 32333, 116010, 9329, 131055, 194204, 1060,
    207135, 21474, 108793, 21504, 47679, 163143, 47208, 1585, 29118, 169053, 8610, 52379, 145385,
    116232, 70656, 168774, 237497, 102610, 143600, 10819, 4856, 154947, 10217, 181926, 10263,
    53093, 181889, 97036, 240827, 111530, 107861, 193843, 206170, 2834, 56035, 299323, 257469,
    242971, 321448, 296312, 95454, 327915, 134767, 262827, 188074, 217648, 275564, 322321, 253146,
    99671, 45273, 284560, 273735]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [240033, 20109, 35174, 204294, 100219, 177, 224034, 108587, 145268, 123604, 330, 100287, 9695,
    46216, 25594, 116010, 123797, 143030, 76786, 91141, 206322, 70050, 20848, 92419, 70543, 45774,
    28540, 52379, 102897, 70656, 1227, 237497, 100318, 95948, 110840, 34127, 131936, 1249, 244795,
    22191, 26429, 102610, 21474, 10280, 53440, 199045, 154947, 10217, 181926, 10263, 102077,
    112082, 22541, 191444, 185859, 158539, 229377, 313490, 240827, 92604, 34315, 55087, 156799,
    77573, 120757, 206170, 158413, 63379, 105791, 105792, 301049, 318842, 298005, 318849, 281698,
    304574, 235200, 159647, 95454, 251452, 284711, 180577, 253146, 45273, 284560, 202867]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [35093, 21, 47085, 35174, 25272, 27267, 32234, 20179, 69941, 51584, 8292, 20553, 31741, 206552,
    292, 206322, 223, 100219, 177, 330, 27288, 47166, 212485, 51656, 35521, 36387, 33420, 70015,
    272318, 70543, 32739, 35548, 116010, 45743, 35649, 304254, 74790, 188278, 47208, 131093,
    25619, 240115, 961, 218097, 54244, 59621, 46216, 207135, 29132, 21474, 240107, 25887, 50816,
    237497, 59854, 222345, 9695, 198808, 26429, 102607, 85353, 168774, 217581, 102588, 181841,
    76786, 21335, 52379, 52729, 151318, 38883, 180358, 21504, 206091, 21355, 1249, 70656, 1151,
    8956, 52512, 154820, 219311, 181682, 154732, 22466, 29373, 219386, 63791, 213591, 206133,
    63354, 96608, 204346, 62642, 9947, 60024, 52408, 21694, 82241, 118249, 96077, 25863, 189274,
    263726, 60903, 242110, 3243, 268309, 191068, 261084, 46300, 157799, 175626, 146142, 172014,
    169288, 96113, 48831, 10581, 96225, 181926, 10690, 10263, 116935, 123980, 173981, 146288,
    184853, 224632, 232159, 240827, 107648, 55079, 124337, 248825, 290747, 254075, 194322, 143639,
    4167, 193843, 242181, 63379, 13464, 142308, 185960, 23604, 179053, 12776, 62937, 105472,
    245982, 21230, 102896, 76029, 141225, 3115, 52823, 280412, 168381, 261618, 175204, 138897,
    259298, 244804, 121444, 305205, 189307, 199063, 10496, 146162, 110840, 124626, 47483, 100328,
    180295, 266093, 63764, 3686, 175654, 105090, 53869, 34315, 285314, 86967, 263469, 143161,
    103330, 55220, 280485, 55373, 4057, 40835, 141634, 132078, 56035, 164028, 141704, 105791,
    310147, 293142, 292897, 321517, 321526, 314318, 299067, 249552, 290372, 78417, 84160, 257469,
    159647, 14911, 302851, 322714, 78709, 223871, 327915, 288335, 289552, 258344, 149277, 281174,
    44266, 17106, 156083, 325291, 259446, 101306, 311219, 188078, 180577, 184270, 127597, 309293,
    90671, 227582, 46867, 202736, 302836, 265061, 239870, 253146, 99671, 45273, 284560, 202867,
    118924, 296723, 118499, 121623, 69751, 297548, 325727, 163119, 153962, 167988]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20137, 240033, 118150, 204294, 59066, 413, 115826, 198505, 28308, 109777, 104, 129787, 142,
    8496, 108587, 82188, 100287, 36413, 9900, 59949, 102345, 217056, 145268, 280365, 141167,
    130476, 92419, 79300, 45774, 70094, 185639, 198766, 239370, 216259, 33512, 198681, 79924,
    235551, 95948, 277974, 52014, 145606, 1131, 165704, 35951, 9329, 185688, 165815, 157721,
    208052, 219453, 54907, 313490, 34297, 158425, 13489, 5144, 39331, 28540, 21671, 47282, 168461,
    138471, 107578, 83445, 71793, 168912, 144078, 172255, 266415, 53568, 137804, 11207, 120478,
    104641, 154947, 29631, 47368, 10712, 36916, 116630, 142300, 3616, 105072, 124712, 55036,
    245139, 4028, 120757, 206170, 135461, 72892, 96592, 158676, 77722, 163717, 169179, 298005,
    129488, 108202, 141909, 191881, 238185, 134154, 114246, 117790, 314273, 35805, 264598, 326263,
    46779, 168635, 167847, 45153, 221407, 210788, 180143, 107167]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [20137, 20174, 203125, 118150, 59066, 413, 70277, 150786, 82188, 109777, 104, 70090, 129787,
    115862, 142, 102345, 36413, 145123, 174831, 70330, 275730, 280365, 141167, 85149, 239370,
    198479, 9329, 129317, 79924, 216259, 108793, 161, 32333, 85156, 52014, 30013, 1060, 198681,
    224195, 194204, 165815, 118998, 39331, 248216, 26056, 1131, 165704, 185688, 61174, 154947,
    219453, 120556, 34297, 199119, 105264, 13489, 12826, 169179, 21671, 82925, 21165, 52614,
    52511, 1585, 29104, 71793, 11648, 27800, 4856, 11207, 29631, 169053, 181889, 116630, 63802,
    229397, 48678, 4028, 199289, 131705, 12406, 2834, 158425, 120779, 163717, 232183, 26273,
    78274, 129488, 159282, 299323, 108283, 204369, 42368, 141909, 191881, 207229, 326263, 134767,
    262827, 18563, 18717, 295014, 281329, 221407, 58727]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [27245, 203125, 118150, 39200, 20522, 51820, 279, 70330, 70277, 150786, 20582, 82188, 145123,
    154322, 108587, 204534, 28447, 70090, 217056, 188948, 116034, 185639, 45755, 79924, 92419,
    239370, 235551, 32333, 27367, 150986, 52014, 49520, 9329, 145439, 166154, 48360, 85156,
    248216, 26056, 47623, 48521, 185688, 231940, 185747, 207177, 144078, 192746, 129960, 208052,
    128277, 63156, 63802, 34297, 199289, 110275, 39668, 47282, 76003, 21404, 1585, 272211, 92515,
    2193, 206512, 4856, 204743, 104641, 219453, 276316, 181889, 116577, 93147, 116630, 208526,
    245139, 12220, 229397, 103308, 78090, 214458, 224772, 46343, 235074, 103438, 35353, 12406,
    138440, 37642, 5024, 13489, 308153, 63628, 174028, 12906, 182254, 13729, 192925, 159367,
    322917, 225556, 108194, 256127, 225674, 207229, 195591, 316954, 179810, 323200, 262827,
    106849, 309030, 18717, 47013, 228096, 156365, 115728]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [69879, 240033, 413, 28308, 20522, 150786, 279, 70330, 28447, 115826, 109777, 108587, 100287,
    39378, 48003, 49459, 145268, 185639, 51820, 235551, 32333, 217056, 36521, 92419, 216259,
    198731, 45774, 39787, 204115, 95948, 85156, 240077, 118609, 166154, 4792, 129358, 104641,
    154947, 219453, 313490, 138440, 5144, 39331, 145606, 35951, 171938, 76003, 151194, 21404,
    3138, 83445, 71793, 168914, 129960, 208052, 173967, 224332, 128277, 2512, 93147, 97140,
    120556, 142300, 182063, 55036, 245139, 40804, 105264, 120757, 12406, 158425, 272354, 37642,
    46393, 236613, 308153, 158676, 232532, 174028, 169179, 130617, 129488, 108202, 299317, 322683,
    181184, 5693, 264647, 127180, 323200, 326780, 167847, 106849, 196770, 115476, 107167]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [21, 8131, 20137, 240033, 35174, 69941, 28308, 81919, 115826, 91172, 109777, 70543, 330, 100219,
    50802, 413, 20247, 51656, 8496, 177, 76693, 35521, 35548, 70015, 115862, 116010, 206322,
    166067, 145268, 70094, 25325, 217056, 108587, 85127, 100287, 58994, 25594, 25513, 240077,
    157540, 48003, 32398, 25619, 21474, 39331, 150932, 79924, 92419, 235551, 216259, 118609,
    45774, 35243, 76146, 95948, 168803, 115906, 185588, 20800, 222358, 28540, 25887, 204115,
    237497, 116115, 130390, 198766, 59949, 27652, 1249, 46216, 217581, 102588, 171938, 39787,
    185639, 102897, 9695, 21394, 52512, 168774, 25863, 63379, 60024, 217665, 48546, 145606, 47282,
    22949, 70801, 1348, 151319, 118247, 53488, 301006, 129416, 129358, 53568, 246248, 34275,
    92604, 206170, 242202, 158425, 191395, 23604, 206350, 1521, 35951, 151194, 59621, 85353,
    240195, 102850, 49985, 77409, 102040, 265270, 216297, 83445, 60903, 96081, 191068, 261084,
    274215, 71310, 208052, 151459, 174866, 181682, 157799, 175626, 146142, 244453, 204743, 110840,
    224332, 104641, 154947, 10198, 10664, 155265, 219453, 110982, 146288, 184853, 313490, 142300,
    3616, 37410, 63791, 232159, 124712, 55036, 287106, 55087, 199261, 167340, 193843, 120757,
    96608, 272354, 116685, 213724, 141634, 204346, 179053, 5144, 55731, 245982, 9947, 155082,
    79213, 45926, 71057, 47417, 75046, 52850, 109996, 116052, 218205, 198808, 76003, 85368, 36653,
    143772, 168461, 138471, 166638, 189274, 83108, 138525, 207830, 34003, 11043, 85775, 118331,
    213117, 221676, 110619, 268738, 284793, 206729, 138327, 172255, 216324, 305207, 11137, 3455,
    237597, 206629, 231269, 10496, 248596, 146162, 120478, 22411, 10581, 10217, 124626, 228414,
    116931, 184168, 147541, 173981, 2512, 97140, 266093, 213005, 2582, 175654, 208527, 105090,
    219386, 199601, 168482, 13860, 219404, 34315, 276532, 248825, 3949, 302785, 48680, 230520,
    4001, 261653, 37060, 204332, 4167, 63354, 145015, 40835, 132074, 39032, 158676, 30556, 63558,
    158452, 138449, 13649, 94723, 96906, 56035, 174028, 5106, 158487, 208408, 87403, 81192, 41595,
    182255, 165552, 105472, 130617, 261381, 225295, 41957, 105791, 159148, 236646, 244093, 129488,
    159249, 106041, 98386, 179488, 139466, 47535, 78417, 311514, 108202, 65231, 5693, 159647,
    204369, 102244, 286119, 113329, 274901, 177146, 117578, 279737, 209654, 187097, 300880, 67718,
    322714, 78709, 223857, 78729, 288335, 184734, 16941, 218907, 258344, 306430, 126819, 314273,
    155847, 89708, 243144, 134339, 35805, 44266, 264598, 326263, 73997, 67992, 210113, 245289,
    17106, 114587, 177696, 127180, 168635, 156083, 325291, 167798, 296429, 327422, 270701, 180577,
    167847, 304161, 106849, 184270, 44975, 257370, 196831, 202736, 19012, 241159, 79047, 108459,
    45273, 45288, 123023, 202871, 118924, 107167]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [20090, 69879, 27238, 35093, 150789, 204294, 79232, 20109, 129787, 20474, 432, 47303, 27288,
    27271, 206552, 20553, 59066, 51830, 8685, 130476, 39449, 203401, 277974, 230873, 145161,
    70102, 45749, 231907, 71216, 231946, 72892, 79457, 283519, 997, 52693, 213646, 1459, 22191,
    3128, 208011, 1709, 108813, 157721, 190711, 181946, 174927, 208581, 249816, 4278, 207435,
    169179, 264052, 322683, 284336, 139545, 256116, 238185, 176562, 125528, 264749]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [35093, 20109, 32234, 27271, 25272, 59066, 204294, 20553, 31902, 36387, 206552, 20179, 129787,
    223, 198505, 51562, 29132, 39378, 280365, 27288, 230873, 218097, 130476, 203401, 26429, 51830,
    222345, 272318, 277974, 231907, 28919, 72892, 997, 52379, 25639, 165704, 52729, 22191, 180358,
    185688, 3128, 61897, 137836, 199045, 77491, 23160, 100558, 96592, 207435, 62642, 33420, 21355,
    52408, 198711, 26331, 70656, 173761, 213646, 33968, 219311, 77183, 168912, 157721, 198920,
    181946, 61370, 189307, 296855, 129157, 154709, 137804, 96113, 36916, 105072, 107648, 53884,
    213591, 199078, 55220, 214467, 135461, 249808, 96629, 4278, 13489, 117387, 169497, 4534,
    37812, 169179, 310147, 308591, 256116, 225668, 65369, 238185, 176562, 190216, 291185, 264749,
    259446, 101306, 221262, 221407, 180143]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [69879, 25434, 79232, 32234, 49459, 27267, 279, 51562, 32304, 59066, 206552, 51820, 45749, 223,
    29132, 198731, 20522, 240107, 27367, 39378, 222345, 230873, 52729, 145309, 20582, 47208,
    82958, 22191, 224632, 33512, 70656, 165704, 21694, 28876, 180358, 156497, 129157, 40134,
    104689, 83657, 12406, 242181, 4278, 138440, 232532, 82823, 48462, 74854, 38883, 154820, 1709,
    92742, 190711, 181946, 230729, 92564, 29223, 257436, 244804, 281573, 122376, 46077, 96113,
    10167, 54670, 29311, 240153, 219665, 216353, 213591, 237797, 304480, 37642, 71183, 216914,
    101012, 4534, 322683, 284336, 139545, 65369, 250615, 320553, 284494, 16852, 216092]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [69879, 27238, 69929, 115849, 25434, 79232, 150789, 28421, 82199, 32304, 20474, 51562, 204294,
    39378, 47303, 51820, 150801, 192621, 8643, 27290, 45749, 222345, 28597, 94375, 223, 178940,
    230873, 39449, 173761, 144180, 145309, 20582, 240107, 997, 71210, 45978, 28876, 180358,
    288971, 70766, 101685, 25639, 48462, 74854, 82958, 22191, 31934, 208011, 1709, 108813, 155118,
    185086, 190711, 181946, 230729, 86181, 29223, 257436, 244804, 138263, 53008, 74950, 174927,
    188313, 129157, 122376, 61522, 46077, 96113, 96138, 104689, 213591, 237797, 304480, 208581,
    96592, 4278, 71183, 216914, 55450, 101012, 4534, 50318, 37759, 232532, 98015, 200111, 268224,
    322683, 65172, 284336, 65208, 84176, 139545, 200471, 191979, 16852, 314127, 259278, 210597]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [35093, 32234, 20179, 49816, 27267, 82188, 141167, 145123, 48296, 142, 118150, 51584, 198479,
    292, 8292, 20582, 48375, 150786, 212485, 211142, 35548, 8231, 206552, 81915, 69983, 203187,
    25908, 70330, 70277, 77119, 45743, 107459, 50759, 70090, 32333, 102345, 32435, 35215, 92469,
    198428, 190698, 229179, 245078, 197444, 185654, 129305, 306334, 154007, 193430, 163120, 39416,
    188278, 294339, 198571, 48360, 47172, 74790, 230866, 304254, 28612, 155080, 203356, 1060,
    93001, 221569, 217121, 59831, 198808, 21165, 9329, 100360, 84880, 185688, 39657, 59854,
    185058, 194204, 245982, 9208, 47421, 54244, 25684, 757, 9900, 150986, 1111, 52408, 79213,
    109996, 33649, 137150, 189028, 28955, 294286, 60279, 33618, 131055, 21230, 9240, 102607,
    52512, 38883, 961, 239370, 150961, 121639, 35677, 136748, 21355, 116232, 26346, 82850, 102578,
    51468, 145439, 1151, 222672, 76138, 52614, 1645, 141225, 222693, 96240, 52379, 92542, 118249,
    154795, 52602, 151318, 52729, 103077, 85372, 27712, 271204, 185747, 1919, 40175, 224255,
    47368, 22466, 102888, 70656, 244795, 75991, 59647, 8956, 218178, 96077, 143600, 77843, 280412,
    206001, 223405, 182015, 242110, 157791, 27800, 10114, 48624, 157845, 121479, 86258, 146264,
    23245, 55809, 108858, 52511, 75075, 207373, 96216, 124208, 218659, 144309, 272211, 190622,
    77427, 131287, 216324, 129960, 120406, 121444, 46292, 146142, 80508, 217251, 34043, 155231,
    116271, 48831, 110861, 77275, 10643, 163516, 169053, 27859, 10263, 171901, 181897, 116200,
    96328, 83437, 141495, 151888, 124048, 259298, 204147, 224302, 137836, 305207, 40099, 4856,
    38991, 152154, 29631, 29637, 208168, 47380, 129969, 11963, 100665, 103196, 224564, 120729,
    41682, 34248, 111530, 124360, 192872, 206133, 4028, 194322, 35353, 72859, 96612, 279305,
    103464, 304319, 13537, 63940, 263221, 49044, 228446, 145862, 56035, 269327, 41629, 145736,
    30262, 142270, 11354, 71490, 55874, 97050, 157953, 107784, 124652, 199845, 63764, 54913,
    230753, 62229, 158322, 172547, 144656, 285314, 22578, 166224, 22599, 101810, 54006, 12260,
    242168, 236076, 30502, 63869, 290747, 211277, 217194, 105264, 48992, 131705, 135461, 2834,
    62587, 5024, 142308, 4342, 81092, 163717, 204932, 248332, 147653, 175793, 163728, 103492,
    245460, 91720, 185977, 253855, 207740, 61810, 29950, 12776, 41109, 63628, 51084, 22098,
    101049, 37812, 105472, 163548, 172353, 78004, 29325, 122587, 54701, 94226, 95362, 245132,
    129987, 208526, 107648, 216901, 93667, 53869, 53884, 86967, 48930, 47510, 152242, 188356,
    62421, 63354, 34324, 35272, 204916, 197117, 193495, 299862, 205105, 132078, 185960, 105318,
    104855, 92768, 112443, 158788, 111833, 97544, 62843, 249851, 139050, 41035, 105448, 199772,
    13674, 169158, 112039, 182254, 62992, 203476, 319762, 272428, 218296, 284286, 103582, 101059,
    81261, 300245, 181059, 181074, 105628, 186235, 144728, 139319, 281398, 93933, 189752, 278238,
    105718, 174960, 252150, 73204, 164183, 159096, 324414, 41914, 139373, 239558, 242389, 276661,
    250079, 248897, 194545, 280552, 181133, 238033, 196438, 186359, 132511, 310176, 235173,
    214860, 64926, 321517, 197135, 299067, 108150, 98367, 78400, 42185, 147925, 299323, 139494,
    256103, 289936, 283589, 139592, 314775, 65358, 225674, 274538, 310928, 65459, 254428, 155461,
    276431, 200537, 108297, 164366, 42465, 225764, 326280, 302315, 242571, 154209, 42499, 328555,
    248940, 233147, 326289, 189788, 283642, 153041, 15098, 108352, 302015, 219003, 276024, 164486]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [296297, 173150, 278550, 271115, 187320, 161081, 270047, 184697, 173193, 67635, 67660, 325388,
    323052, 195470, 286871, 67818, 119942, 188690, 325341, 195591, 57650, 149277, 258992, 157212,
    311930, 217827, 315070, 293600, 308952, 313075, 300278, 264694, 244517, 144056, 263369,
    149607, 121146, 227055, 288041, 229163, 90088, 114835, 243443, 121940, 134680, 127188, 218087,
    202129, 135735, 164961, 57944, 210321, 134767, 134776, 204043, 258535, 281238, 325291, 98933,
    303381, 197848, 316272, 197862, 101282, 18073, 212265, 212945, 58262, 18165, 171371, 101306,
    313902, 262827, 103932, 31523, 99220, 188074, 171492, 272093, 210541, 315160, 252198, 297434,
    326129, 18563, 127526, 18717, 24839, 217648, 206949, 167135, 121296, 45022, 272157, 305916,
    275564, 216034, 221320, 18953, 304907, 251583, 202813, 107015, 265061, 101486, 183331, 313219,
    245867, 309804, 99705, 196152, 320685, 101521, 320174, 302513, 196207, 202888, 288829, 107108,
    202908, 218468, 239260, 268136, 109332, 213895, 323418, 202978, 324034, 45404, 74347, 251699,
    69492, 256842, 258700, 180186, 173572, 298604, 302973, 171651, 273363, 210989, 19725, 162867,
    207694, 101634, 295887, 123562, 48276, 327210, 25158, 35080, 58830, 45582, 302593, 183585,
    108542, 271040, 100205, 45655, 298370]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 75778, 47085, 20174, 8150, 20193, 25272, 25457, 35869, 33420, 115862, 207893, 27288, 70131,
    234891, 192621, 70015, 161, 25594, 69941, 59066, 198525, 27424, 59086, 31741, 20400, 8394,
    33217, 82783, 109777, 213931, 272318, 153978, 20553, 413, 91174, 104, 59025, 47198, 36413,
    217498, 92378, 129787, 8610, 244406, 35649, 290291, 163143, 355, 108765, 174831, 25790, 85323,
    129317, 79924, 21313, 203176, 80384, 180795, 47136, 85149, 25929, 224151, 116770, 145549,
    168036, 165782, 207135, 283444, 84896, 33688, 80221, 33289, 21430, 228268, 213078, 230818,
    38744, 25539, 31755, 74708, 32724, 32739, 52014, 9665, 198711, 29430, 198638, 52806, 180759,
    151127, 29416, 27553, 1272, 30013, 94601, 1319, 8981, 85618, 52823, 850, 181841, 224195,
    219311, 171879, 77896, 232115, 47679, 13489, 21335, 245996, 217665, 145385, 198681, 102836,
    52350, 172137, 10819, 168381, 39969, 155152, 33777, 53477, 259142, 163808, 85919, 11207,
    36798, 101761, 217274, 11295, 173981, 23303, 172065, 117122, 169367, 2567, 29373, 232159,
    40269, 276538, 224772, 55395, 13353, 199119, 62494, 117311, 26920, 232183, 54126, 78274,
    12938, 9947, 249179, 21118, 1131, 70907, 165704, 21390, 52491, 33968, 123104, 1678, 28882,
    154820, 29118, 120649, 155095, 224501, 91396, 283531, 151153, 46023, 189207, 169246, 212120,
    174884, 154052, 96225, 219453, 100328, 284268, 53093, 84979, 26768, 299144, 23419, 169607,
    105072, 175654, 3836, 72802, 229397, 141574, 96506, 2713, 49630, 179292, 55373, 103434, 4120,
    13921, 12406, 147125, 123678, 72188, 225040, 102116, 120773, 175366, 26932, 111819, 54097,
    184627, 141439, 63968, 26273, 12888, 27005, 55664, 4697, 323969, 98043, 307918, 287205,
    292897, 314318, 249552, 280722, 176384, 148474, 266467, 95037, 304046, 226854, 294719, 137726,
    282171, 44260, 319326, 68648, 31433, 251467, 296802, 259446, 271177, 162296, 278974, 99346,
    103971, 258644, 265045, 178355, 123536, 221407, 239198, 268175, 128052, 118499, 198391,
    239290, 276290, 211111, 240556]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20099, 32870, 20525, 32765, 145161, 109801, 198505, 224064, 95806, 283519, 280365, 123797,
    80536, 277974, 79255, 20699, 38811, 25404, 94435, 45749, 104452, 249739, 21671, 102829,
    203368, 102678, 36681, 217037, 166088, 52834, 31966, 85865, 142902, 2410, 63076, 120478,
    128355, 2733, 131912, 137963, 204098, 93344, 208097, 207300, 9108, 28740, 221606, 77864,
    204179, 116298, 38840, 111373, 219663, 13187, 157984, 122595, 222438, 55036, 4924, 53997,
    55192, 121768, 295223, 169497, 121829, 235099, 271924, 13690, 32586, 318842, 109202, 301671,
    238185, 266512, 312598, 243008, 126706, 89731, 17068, 236762, 180732, 294232, 174634, 296426,
    295544, 247692, 322267, 268493, 217940]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [25359, 20525, 76666, 145161, 198505, 50740, 183659, 231879, 25794, 8191, 206987, 70363, 8682,
    95806, 115959, 283519, 79255, 280365, 228167, 45749, 26036, 20699, 249739, 80536, 342, 150831,
    248216, 141253, 207300, 277491, 268323, 240253, 204098, 28521, 52834, 203368, 116367, 2410,
    40141, 120478, 51214, 112251, 131912, 93386, 208097, 166088, 59682, 46262, 77864, 156871,
    207410, 116298, 205957, 38840, 219663, 2679, 4924, 128355, 144676, 124920, 53997, 63833,
    204317, 117279, 295223, 22871, 235099, 13690, 79745, 122663, 324269, 222493, 108283, 236411,
    243008, 89731, 180732, 118855, 296426, 213285, 101400, 259048, 99669, 216135, 171788]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [27245, 21, 25359, 8097, 76666, 92365, 145161, 109801, 228167, 206987, 8682, 51754, 183659,
    70406, 115959, 118317, 95806, 141253, 45755, 80536, 112251, 49442, 204098, 29082, 150831,
    70440, 36128, 31958, 192746, 53440, 330, 28521, 26056, 166088, 116367, 175222, 46262, 77864,
    156871, 40141, 268323, 60646, 175291, 240253, 183716, 2679, 144676, 204317, 276774, 137252,
    295219, 26265, 108064, 22871, 32586, 122663, 132421, 324269, 35779, 108283, 180732, 277964,
    213285, 101400, 291508, 31624, 129076, 69761]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [27245, 21, 35174, 32765, 145161, 109801, 224064, 183659, 80536, 277974, 115890, 79255, 207300,
    25404, 47208, 21671, 208097, 31966, 21474, 217037, 141253, 102829, 21504, 175222, 192746,
    110678, 172014, 137963, 85156, 26056, 301214, 120478, 204179, 289019, 122595, 266093, 63156,
    12189, 62274, 72818, 53997, 204317, 87037, 276774, 4167, 141634, 204346, 121829, 22069,
    271924, 155385, 32586, 82137, 132421, 147866, 304374, 108283, 238185, 327915]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 8097, 75778, 47085, 25359, 25272, 20174, 8119, 20193, 25457, 228167, 92365, 70015, 192621,
    161, 76666, 204098, 25594, 51754, 27288, 183659, 198525, 142205, 8392, 104, 31741, 49442,
    272310, 203218, 217464, 91174, 25794, 20553, 32762, 47198, 36413, 28508, 70406, 45755, 32739,
    129813, 8682, 80384, 28521, 8620, 25790, 95806, 206987, 28569, 153978, 115959, 80536, 342,
    35649, 141253, 143037, 25539, 150831, 129317, 180795, 249179, 116770, 198638, 53124, 1585,
    70847, 189014, 243903, 129787, 51884, 198711, 50899, 165782, 203382, 178944, 31755, 20538,
    32724, 29082, 118538, 480, 27553, 156817, 116367, 25886, 277491, 180759, 38731, 38744, 118317,
    568, 52014, 151125, 39592, 48553, 8981, 116793, 198681, 9166, 129604, 207135, 228268, 224195,
    9874, 163210, 80221, 172244, 156744, 26674, 47679, 169367, 112251, 77774, 48731, 29416, 33289,
    245996, 145385, 144449, 21559, 52660, 219311, 175222, 151385, 151862, 171966, 302945, 171879,
    33777, 205782, 54545, 71956, 175291, 284268, 240253, 217545, 2567, 2679, 204317, 26886,
    138442, 13489, 102116, 223091, 108064, 21335, 224151, 217667, 82925, 29430, 1131, 30013,
    166088, 1319, 28579, 154820, 21430, 36128, 10819, 204440, 168381, 146725, 155152, 156871,
    46023, 189207, 188318, 207410, 123915, 104583, 154052, 10217, 173981, 23303, 95341, 94583,
    26768, 23419, 172065, 163652, 29373, 224644, 144676, 49630, 13338, 103434, 37586, 13921,
    117279, 137252, 199119, 62494, 12406, 204903, 147125, 116659, 96592, 103009, 37658, 26912,
    175366, 111819, 22747, 224970, 26265, 4500, 55543, 292843, 63968, 271924, 12888, 79745, 27005,
    122663, 231024, 78301, 42068, 324269, 287205, 292897, 321300, 236675, 242495, 188607, 280722,
    148474, 113809, 123311, 95037, 161290, 130202, 226854, 89562, 326369, 180732, 277964, 118855,
    213261, 310512, 127442, 101400, 265045, 221407, 216135, 49370, 222145, 234650, 268175, 129076,
    100005, 100028, 211111, 240556]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35861, 207893, 8150, 76931, 8191, 69941, 27424, 217498, 35908, 59066, 283519, 413, 50740,
    20699, 79924, 213931, 244406, 33217, 45814, 21313, 26036, 290291, 52806, 84896, 35323, 11295,
    123678, 54126, 20400, 8451, 108764, 208097, 85618, 28877, 287527, 219236, 172137, 91396,
    169246, 239417, 205957, 26726, 222421, 84979, 266666, 105072, 229397, 152440, 54097, 13690,
    55664, 4697, 105849, 314318, 249552, 222493, 142791, 31433, 278974, 99346, 149956, 117964,
    118499]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21, 39159, 58958, 76931, 454, 27426, 224071, 20699, 69941, 33217, 8451, 247941, 59052, 116013,
    70449, 82836, 184478, 27676, 84896, 35908, 26036, 108764, 207949, 70757, 100423, 35185, 21641,
    20400, 157552, 101682, 28877, 287527, 33771, 91392, 91232, 116423, 120527, 11295, 23256,
    154388, 205957, 163618, 4221, 236166, 152440, 111769, 54097, 54126, 37830, 13690, 235150,
    170154, 187453, 295421, 24684, 308352, 142791, 123385, 115282, 196103, 211057]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 27245, 58958, 35861, 184035, 454, 27426, 59086, 47166, 120426, 85584, 247941, 59052,
    116013, 8451, 27676, 85563, 9265, 77991, 35908, 26036, 196965, 39668, 157552, 20843, 35185,
    242000, 116423, 199313, 51658, 266589, 49904, 207949, 184478, 70757, 101682, 49565, 1311,
    102822, 28877, 120637, 287527, 224513, 91396, 263183, 136307, 281361, 23206, 124369, 189816,
    242209, 21641, 71611, 311423, 14451, 235150, 249552, 14911, 170154, 7249, 295421, 308352,
    202604, 123385, 117964, 196103, 102313]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 27245, 35861, 47166, 27424, 59086, 189161, 35908, 219222, 69941, 33217, 222327, 79924,
    247941, 116013, 39668, 266589, 330, 157552, 52806, 100423, 116034, 21641, 49565, 21390, 85618,
    120637, 287527, 91396, 242000, 105072, 242209, 54097, 13690, 311423, 105849, 225366, 5356,
    235150, 314318, 249552, 35779, 121592, 123385, 196103, 118499, 69761]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 21, 27245, 8097, 25359, 20174, 228167, 35861, 92365, 47166, 70015, 277654, 51658, 161,
    204098, 116013, 8281, 49442, 35908, 49904, 183659, 51754, 20522, 104, 76666, 59086, 217464,
    8394, 32762, 222327, 95806, 28508, 32739, 39191, 70406, 8682, 47198, 115959, 25539, 203176,
    80536, 35649, 85156, 143037, 180795, 33305, 244562, 129317, 25886, 85563, 330, 196965, 8980,
    70847, 129604, 93341, 178944, 221522, 45755, 116774, 1131, 1319, 224195, 33241, 1311, 116793,
    28579, 76764, 116365, 120637, 29416, 141253, 76127, 52489, 165782, 263183, 129138, 173884,
    23303, 110275, 178978, 94498, 151125, 48731, 145372, 26056, 49565, 228231, 25956, 21694,
    82241, 48521, 266627, 224513, 168381, 242000, 302945, 77991, 26196, 156744, 32523, 224314,
    260666, 230383, 268327, 34072, 172321, 230914, 224622, 169365, 82631, 146320, 204317, 152270,
    152421, 112004, 2951, 224151, 217667, 39668, 249179, 82925, 22949, 145422, 70440, 123104,
    26364, 1585, 21559, 301025, 91396, 53440, 131411, 174866, 231316, 188318, 207410, 123915,
    54538, 281361, 136755, 263188, 26674, 241391, 23206, 240243, 217545, 163653, 62209, 55937,
    29838, 34274, 2677, 96482, 216445, 175499, 179292, 168502, 29892, 107921, 179316, 4175,
    152310, 62530, 116659, 96592, 138440, 2854, 4318, 182208, 182317, 186114, 130814, 37658,
    26912, 147699, 51068, 108068, 292843, 152692, 180312, 271924, 132033, 27005, 311423, 222465,
    14451, 232721, 5356, 235150, 324269, 317056, 322843, 166917, 249552, 5503, 299282, 35779,
    225584, 237332, 299338, 23916, 14911, 174168, 5896, 170146, 148474, 293257, 7249, 135647,
    327915, 319923, 121592, 255305, 201767, 207771, 17685, 277964, 293764, 210597, 329622, 252613,
    103971, 123385, 150140, 129076, 128960, 69761, 271033, 163093, 150745, 211888]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [25471, 27288, 25594, 51785, 109801, 36387, 69941, 27424, 20553, 189161, 272318, 521, 219222,
    8610, 31741, 192621, 91174, 129787, 198525, 153978, 28569, 102896, 287527, 79924, 180759,
    31958, 9874, 29082, 150831, 206987, 50899, 231940, 163214, 219311, 171879, 52014, 71192,
    48553, 29430, 157552, 145535, 52350, 156817, 21426, 21474, 171966, 40141, 259142, 154052,
    172029, 37314, 47679, 175291, 173981, 93147, 116630, 79980, 131843, 206442, 225040, 22747,
    216914, 55543, 63968, 12888, 122663, 132421, 104317, 280722, 319180, 89562, 44266, 277206,
    326369, 297905, 296647, 196103, 268175]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [25471, 58958, 25272, 27288, 25594, 8119, 51785, 33419, 142205, 36387, 120426, 8610, 272310,
    228179, 521, 192621, 59052, 198525, 808, 31741, 207949, 28569, 129787, 20553, 91174, 118538,
    150831, 85338, 287527, 9265, 29082, 269029, 27676, 85584, 110022, 35185, 219311, 116423,
    266589, 568, 52014, 206987, 47403, 29430, 157552, 101682, 50899, 27394, 47720, 166088, 102822,
    180759, 80221, 35292, 171966, 175291, 184076, 199015, 41282, 116630, 2654, 63224, 124369,
    189816, 225040, 193350, 102116, 242209, 22747, 224970, 63968, 12888, 112707, 122663, 231024,
    104317, 277206, 308352, 99347, 202604, 196103, 268175]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [25471, 35174, 25272, 28308, 8119, 100217, 109801, 33419, 228179, 521, 8610, 59052, 207949,
    79664, 25859, 9265, 31741, 290296, 568, 118538, 150869, 198648, 85338, 223835, 216914, 29082,
    465, 150831, 48553, 166088, 85584, 151780, 131085, 21474, 37314, 189816, 206987, 269029,
    47403, 184478, 157552, 101682, 27394, 47720, 102356, 102822, 240189, 52779, 257659, 231940,
    31958, 35185, 35292, 60762, 94196, 124033, 216880, 244804, 274243, 157809, 10673, 36807, 2654,
    158340, 124369, 93711, 105198, 83742, 103410, 4089, 199281, 107980, 41872, 327170, 246436,
    191672, 104317, 268850, 7644, 277206, 277243, 323200, 285068, 202604, 18860, 99516, 69274,
    123408, 203089, 128184, 45647]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [25471, 35174, 25594, 51785, 28308, 100217, 109801, 36387, 74560, 228179, 521, 59052, 219222,
    8610, 192621, 272318, 70543, 25859, 51820, 31741, 223835, 465, 85338, 85584, 219311, 173981,
    29082, 150869, 102896, 31958, 166638, 157811, 189816, 199281, 216914, 207203, 52014, 71192,
    184478, 27394, 47720, 145535, 82958, 116074, 183677, 52779, 181841, 231940, 21474, 35292,
    60762, 94196, 72534, 171958, 172029, 37314, 36807, 93147, 116630, 182063, 158340, 22747,
    224970, 63968, 112707, 78709, 219132, 89562, 35798, 44266, 277222, 7784, 104415, 127679,
    150715, 128184, 45647]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 8097, 27245, 35174, 20174, 35869, 47166, 189161, 69941, 27288, 70015, 74560, 20553, 277654,
    161, 20522, 192621, 102646, 59086, 8464, 33217, 183659, 76666, 51785, 272318, 109801, 31741,
    91174, 222327, 219222, 330, 36387, 253906, 35610, 92378, 116770, 35649, 45755, 224064, 8579,
    70543, 32739, 175136, 85188, 115959, 141253, 80536, 33305, 85156, 25929, 205980, 8724, 20820,
    102896, 1249, 28629, 129317, 79924, 21504, 240107, 47208, 224151, 173684, 25886, 49565, 52823,
    263676, 163214, 110275, 198638, 183677, 120649, 850, 207135, 31958, 21474, 219311, 173981,
    21335, 151125, 26056, 1319, 45966, 21694, 48521, 1585, 271059, 116034, 168381, 192746, 46023,
    244804, 261084, 84947, 80635, 101761, 184457, 179292, 55395, 12362, 4167, 71192, 9947, 33241,
    52491, 59621, 82241, 3115, 156817, 181841, 171958, 53440, 189716, 11783, 154732, 172029,
    37314, 289019, 152177, 173884, 180773, 169607, 93147, 169365, 63156, 29373, 232159, 131843,
    141574, 96506, 224772, 103438, 13489, 263212, 62709, 310599, 72274, 102450, 222987, 51068,
    108064, 112004, 145535, 154820, 29104, 91396, 50930, 39969, 155152, 10496, 36798, 217274,
    100328, 55795, 85946, 141554, 180295, 116630, 163653, 199603, 186035, 240827, 246103, 218482,
    72101, 229397, 47790, 103330, 204317, 87037, 4057, 276774, 199119, 12406, 119249, 123678,
    152471, 77316, 22747, 12538, 23622, 12554, 124802, 97535, 166117, 315230, 71162, 111884,
    245639, 36042, 158726, 151296, 294136, 295238, 48719, 216914, 184627, 116728, 63968, 91739,
    2951, 119295, 4609, 87401, 32586, 3083, 311423, 14334, 286095, 192915, 132421, 292897, 132585,
    276594, 314318, 249552, 322917, 35779, 147972, 268838, 268851, 191781, 280722, 42368, 176384,
    282943, 209235, 235478, 78709, 327915, 89566, 324328, 319923, 44266, 121592, 258395, 173247,
    308040, 263385, 212421, 149820, 7956, 44839, 259446, 299543, 311219, 127597, 162536, 258650,
    90771, 311335, 90851, 288908, 150216, 310421, 101565, 25119, 101596, 107230, 293880, 302578,
    190493, 173584, 207674, 268175, 128133, 115697, 69761, 298898, 153962]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 25359, 47085, 8150, 100219, 33420, 109777, 104, 413, 47198, 25272, 174831, 129787, 8394,
    198525, 82783, 28523, 8610, 203176, 47136, 207306, 168774, 180358, 21313, 76786, 115890,
    85417, 213078, 178944, 224195, 80221, 355, 29430, 21118, 59775, 53997, 4035, 175366, 155385,
    52014, 178978, 245996, 9665, 1131, 60120, 8981, 198681, 1678, 85618, 28882, 21430, 27534,
    108793, 3243, 77896, 212120, 175626, 11207, 37274, 154054, 118998, 124626, 47679, 34072,
    131484, 36916, 122595, 117122, 266093, 3836, 55040, 12189, 62274, 49630, 141634, 204346,
    111819, 54097, 232183, 26273, 12938, 307918, 287205, 23819, 42367, 141909, 148474, 162307,
    309293, 103971, 259048, 123408, 69670]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 25359, 25471, 47085, 92365, 25594, 49442, 95806, 104, 142205, 47198, 25272, 51658, 204098,
    8394, 8682, 198525, 8610, 203176, 51754, 165782, 178944, 70847, 224195, 355, 153978, 116367,
    213078, 171879, 240243, 129787, 48731, 29416, 29430, 21430, 50832, 9874, 21097, 77991, 49630,
    175499, 29892, 175366, 52014, 178978, 39668, 249179, 1131, 1311, 8981, 198681, 70440, 52350,
    1678, 85618, 143037, 141296, 301025, 204440, 242000, 156871, 260666, 27814, 166648, 11207,
    154052, 263188, 47679, 268323, 172321, 117122, 112251, 158055, 2567, 62209, 3836, 224644,
    117279, 206372, 137252, 179316, 225040, 138442, 26920, 111819, 54097, 147699, 55543, 12938,
    122663, 307918, 235142, 324269, 287205, 104317, 148474, 277964, 177928, 103971, 149956]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [43, 25359, 35588, 28308, 92365, 100217, 49442, 104, 28447, 204098, 47198, 51656, 8394, 8682,
    51820, 51754, 196965, 8610, 203176, 95806, 465, 70847, 168774, 224195, 21097, 70406, 145372,
    1131, 49520, 76127, 1311, 76764, 180358, 165782, 50832, 166638, 77991, 169251, 230383, 4035,
    199289, 8281, 52014, 178978, 94498, 39668, 249179, 35623, 59775, 1284, 1521, 8980, 70440,
    59737, 1678, 116365, 52779, 25863, 71704, 231940, 301025, 208123, 242000, 26204, 27814,
    166648, 3576, 123636, 263188, 166185, 131484, 37331, 172321, 112251, 82631, 62209, 182063,
    103308, 146320, 214458, 41760, 29892, 137252, 62530, 206582, 138440, 147699, 232721, 235142,
    324269, 287205, 23819, 237332, 148474, 35798, 7784, 260223, 17687, 277964, 177928, 325188,
    312812, 210597, 297905, 252613, 292461, 309030, 103971, 149956, 271033, 163093]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [74534, 8150, 35588, 100219, 47127, 28447, 279, 213520, 51656, 95806, 27367, 223, 207698, 51820,
    47136, 276703, 173699, 32304, 35521, 8281, 206322, 145372, 207306, 168774, 213078, 76786,
    70373, 49520, 168038, 21194, 80221, 191068, 169251, 355, 115890, 52014, 178978, 9665, 59775,
    76127, 47623, 85618, 28579, 76764, 180358, 50832, 102853, 77991, 11137, 110721, 62209, 175499,
    199289, 205805, 94498, 60024, 39668, 8980, 59737, 21426, 85417, 27534, 231940, 166638, 208123,
    26204, 174866, 175626, 207410, 172014, 154054, 252496, 271523, 172321, 276316, 54652, 117122,
    82631, 182063, 13860, 3836, 55040, 103308, 53997, 214458, 137252, 138440, 249831, 112515,
    219705, 96838, 54097, 55552, 190777, 12938, 307918, 287205, 193567, 23819, 237332, 307810,
    291018, 148474, 259398, 185236, 179837, 17106, 308347, 134647, 312812, 180008, 210597, 300165,
    297905, 309030, 309293, 165311, 320124, 123408, 249703]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [35093, 74547, 27245, 35861, 35174, 28308, 74560, 51584, 198479, 92313, 95806, 8281, 8292,
    20582, 20522, 51656, 277654, 51820, 154322, 51754, 100217, 334, 109801, 342, 20538, 217498,
    85129, 70406, 231897, 35649, 32739, 48041, 79232, 45755, 25422, 465, 70090, 245806, 168704,
    25740, 173470, 85156, 8724, 8600, 85188, 163120, 36521, 241817, 190702, 229179, 82752, 196965,
    104447, 108765, 49565, 49520, 26346, 59686, 76138, 52779, 25859, 52379, 28672, 145372, 92706,
    145627, 102685, 77141, 203394, 71105, 104526, 150969, 231940, 31958, 10035, 21474, 52218,
    1311, 837, 84825, 25886, 70578, 239370, 79951, 145284, 198790, 59784, 27757, 757, 9329, 975,
    166058, 102608, 241869, 131041, 116774, 141253, 1249, 76127, 59737, 48521, 296836, 142656,
    261503, 94508, 52489, 85372, 26056, 1521, 82241, 28882, 21335, 96240, 21404, 118249, 76764,
    77127, 96077, 1284, 102853, 300555, 11783, 46292, 282835, 118279, 1151, 52602, 183677, 185710,
    271206, 203418, 168381, 166638, 144309, 190716, 77991, 244804, 144491, 27800, 174866, 142897,
    219436, 189897, 10496, 27814, 3576, 121477, 77275, 10647, 228414, 33241, 82850, 91205, 104621,
    249789, 100466, 137124, 83109, 2003, 145736, 131407, 60940, 302945, 77192, 53440, 206516,
    110898, 182106, 180284, 123636, 123164, 224241, 37314, 27840, 131484, 173884, 54652, 305205,
    61403, 154698, 241368, 80635, 123623, 154964, 288798, 268323, 289019, 221740, 172321, 288703,
    180773, 36807, 219586, 86345, 129969, 123128, 180463, 141523, 248807, 33811, 230275, 97160,
    3760, 30366, 13243, 246103, 107823, 100924, 37547, 302784, 214362, 83742, 107884, 97347,
    235082, 40781, 4152, 147189, 79717, 199678, 73002, 237014, 174959, 72274, 111916, 219705,
    117432, 97695, 108064, 269319, 112004, 87401, 175605, 120527, 100328, 111342, 75443, 86361,
    224458, 96945, 78004, 96988, 230895, 107762, 229357, 22541, 22575, 94226, 111452, 116547,
    183702, 128994, 72068, 217545, 93147, 175458, 183716, 53819, 41659, 3632, 163653, 63766,
    208526, 199595, 216353, 199603, 97229, 240827, 216901, 100932, 93681, 63247, 103308, 192874,
    78090, 97338, 46343, 236150, 80992, 87037, 224789, 103438, 35353, 276774, 137252, 256063,
    4175, 237753, 242181, 135463, 62530, 205818, 46393, 109485, 23604, 111769, 92768, 40999,
    122178, 91707, 146518, 145881, 61786, 158726, 151296, 152604, 12750, 253855, 12752, 216914,
    37105, 51068, 63589, 104256, 174028, 206693, 2951, 188385, 81196, 55658, 164028, 152744,
    172336, 100775, 53749, 29761, 117011, 117037, 30316, 214230, 180956, 277300, 41334, 48894,
    82631, 182063, 158304, 41735, 124716, 158340, 13294, 221632, 121746, 276532, 124405, 214458,
    111614, 63880, 29888, 224825, 252780, 107980, 206582, 237549, 32531, 129404, 138735, 138440,
    5024, 266673, 182317, 186114, 112412, 172587, 49031, 145870, 256952, 103492, 112515, 77736,
    185520, 12699, 213617, 12718, 246024, 86108, 96838, 295238, 207740, 48719, 62924, 55552,
    97697, 75578, 13729, 228359, 83984, 285343, 290305, 208676, 256670, 64159, 97810, 319351,
    216455, 73104, 64218, 30773, 181069, 97880, 256687, 232621, 232630, 290576, 310871, 315780,
    97903, 214693, 269465, 311423, 324414, 105791, 310147, 105792, 5216, 321470, 242391, 169745,
    82529, 14447, 34507, 50354, 235150, 287205, 64750, 186357, 283379, 5364, 263937, 147804,
    64904, 235167, 235175, 321526, 176251, 194578, 98345, 301895, 65151, 220093, 181203, 5683,
    65270, 314775, 184676, 312404, 42400, 314510, 254428, 246512]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [244903, 155461, 323531, 276328, 73338, 148210, 200537, 291018, 164366, 242571, 109238, 142425,
    182589, 42636, 172879, 272245, 200777, 302185, 225866, 293257, 299205, 242971, 190175, 266519,
    73765, 278581, 161081, 133990, 184697, 165999, 180342, 262406, 126654, 84533, 301377, 182817,
    322532, 270068, 67660, 161223, 301717, 323052, 195441, 314976, 235478, 304768, 283210, 197522,
    205554, 182895, 189523, 299464, 327915, 226834, 262494, 322642, 231257, 251187, 238833,
    114197, 137743, 57532, 277139, 323081, 44081, 264540, 308930, 243090, 283089, 183953, 89646,
    149277, 203949, 7555, 275375, 305665, 185236, 324328, 270264, 319923, 281174, 319722, 323132,
    57739, 89872, 134416, 313042, 308954, 205649, 68048, 311181, 255341, 313075, 223575, 322132,
    177594, 17157, 7784, 205741, 119530, 161675, 17377, 187774, 280137, 263638, 305698, 247313,
    121146, 154284, 17550, 303512, 227103, 255567, 323146, 90054, 210255, 263385, 323011, 153592,
    255588, 266182, 114812, 31313, 245596, 177846, 81674, 68369, 171115, 278753, 227217, 68428,
    78808, 17687, 277964, 329218, 261241, 295482, 234247, 295081, 292379, 135751, 115007, 267639,
    306441, 293699, 137118, 127323, 179925, 212265, 115115, 162127, 190312, 253794, 108391,
    325188, 127384, 99203, 178123, 247482, 180008, 212848, 305845, 210597, 289732, 267786, 244281,
    18603, 309030, 309293, 248482, 247604, 106880, 45001, 121296, 221235, 94107, 38570, 221273,
    183298, 188151, 117980, 31554, 162613, 178307, 311335, 45352, 323418, 213912, 156641, 178654,
    288162, 69492, 310421, 303472, 286002, 292523, 69562, 178703, 171696, 173584, 102298, 162867,
    153874, 247869, 228012, 150544, 295883, 123408, 312381, 328523, 69671, 211012, 128960, 128133,
    228951, 118109, 308124, 228117, 58830, 100112, 163093, 192595, 45647, 100172, 249694, 325149,
    69869]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [21, 32234, 49818, 48296, 20179, 51715, 35548, 192621, 272318, 39200, 47166, 59086, 150786,
    206322, 224064, 48375, 51785, 8464, 50759, 28447, 35523, 183659, 45743, 20443, 32304, 212485,
    223, 27367, 374, 70330, 20363, 25449, 193430, 76666, 198533, 74661, 39344, 198571, 33305,
    154007, 222327, 85243, 154571, 25929, 48572, 217056, 173699, 222345, 128253, 20820, 35885,
    47421, 100360, 100443, 100380, 115890, 115995, 79213, 25684, 21694, 150986, 70543, 155080,
    28579, 185630, 121639, 240107, 54244, 92489, 151318, 71192, 110300, 102896, 29104, 85563,
    21194, 276362, 4792, 129138, 123143, 70656, 85511, 8980, 145422, 1585, 168774, 120649, 28740,
    185747, 263726, 175204, 2193, 75364, 80508, 248596, 157845, 172315, 110275, 151125, 52408,
    145535, 142683, 203348, 1319, 47623, 8956, 52512, 141225, 75075, 22173, 154820, 91396, 124208,
    261084, 169255, 34043, 10263, 110982, 173981, 263791, 218482, 197661, 55395, 147203, 228446,
    23725, 21230, 35623, 222672, 70783, 85353, 3115, 218178, 41629, 166154, 190622, 22226, 141493,
    311388, 242000, 121444, 26204, 199063, 110736, 129157, 40175, 224332, 146918, 46318, 53074,
    53611, 10217, 35701, 29637, 181926, 23245, 22466, 55809, 63156, 62209, 41682, 104752, 143161,
    63826, 103330, 224772, 280485, 63323, 290747, 103410, 254075, 13908, 204880, 279305, 41778,
    151713, 33021, 249902, 222987, 193759, 199360, 132003, 63628, 29978, 272285, 154795, 9242,
    116232, 83437, 167285, 39969, 92515, 259298, 32010, 77491, 116892, 54436, 301206, 11229,
    231474, 96113, 48831, 152154, 29631, 169053, 27867, 152177, 171901, 169365, 105090, 63791,
    63802, 186035, 55937, 13860, 62242, 34315, 206133, 119910, 3949, 242168, 55220, 48680, 175499,
    41760, 47510, 175529, 77625, 199289, 131666, 12362, 12406, 225039, 79441, 13464, 197117,
    137963, 63434, 61721, 236613, 143076, 263212, 112443, 175793, 62709, 13537, 97516, 93772,
    35740, 235592, 245460, 102450, 124988, 112580, 305082, 112642, 23650, 208351, 185977, 208228,
    101012, 224979, 51084, 96906, 81177, 169158, 5104, 72379, 182254, 32586, 105472, 203476,
    55731, 75014, 132308, 64515, 263870, 181133, 293106, 159392, 235192, 292704, 322917, 322909,
    194631, 103676, 268851, 307810, 173607, 200518, 157084, 154209, 319065, 182614, 73418, 207229,
    31012, 323187, 164486, 101194, 286869, 67818, 218881, 288335, 122284, 137752, 270340, 300931,
    323033, 244267, 173247, 134545, 134569, 247406, 68305, 177782, 212421, 288554, 121948, 57993,
    202220, 325291, 323200, 312812, 173350, 106849, 24839, 90767, 271390, 174674, 171640, 302578,
    101634, 320124, 275723, 69751, 276265, 153948, 118127, 163119, 100205]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [69879, 8097, 203187, 82188, 27267, 25908, 115794, 211142, 33217, 79194, 69941, 102646, 69983,
    70277, 48326, 118150, 70015, 207893, 47127, 207698, 36455, 188278, 102588, 213078, 81915, 279,
    175136, 27534, 219205, 32333, 145439, 110337, 31741, 74790, 48360, 150869, 21165, 59621,
    102836, 52511, 185639, 216259, 77427, 230383, 9208, 102607, 92542, 47282, 70801, 76029,
    181841, 205980, 191068, 10114, 172029, 276316, 146288, 131843, 12220, 205805, 139024, 91720,
    198638, 59775, 91307, 192714, 52614, 94479, 156819, 52823, 850, 294286, 154849, 151874, 94559,
    155231, 80312, 217274, 74970, 117122, 261548, 232159, 55040, 145015, 123678, 96612, 37642,
    81094, 152471, 12561, 124802, 310599, 71162, 245639, 96748, 54097, 87115, 208624, 12938,
    164183, 225556, 23819, 237332, 139592, 252836, 78709, 114835, 18563, 150216, 293880, 171651,
    128069, 156365, 45582, 183585, 45655, 74498]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [8097, 74532, 27267, 82188, 203195, 79194, 118150, 211142, 228175, 69941, 8231, 49442, 69983,
    70277, 79829, 211154, 141167, 70015, 91122, 102345, 150881, 290296, 188278, 204098, 25908,
    129305, 206552, 81915, 102646, 175136, 230866, 48360, 79664, 36455, 74788, 150869, 92542,
    223835, 1645, 145439, 60279, 9900, 185058, 29082, 32333, 102607, 21165, 59621, 52511, 102578,
    222693, 39657, 60762, 178978, 145607, 82958, 52614, 116074, 103077, 165782, 137150, 205980,
    59854, 141574, 204317, 78139, 32430, 9208, 109996, 52729, 45966, 27712, 52823, 168038, 181841,
    122289, 294286, 1919, 143119, 154849, 129960, 261515, 230383, 172029, 10673, 37331, 34274,
    147046, 183734, 197637, 53999, 54006, 12260, 194322, 152310, 2834, 96612, 81092, 4388, 158115,
    112461, 146471, 310599, 249831, 41035, 91720, 23819, 237332, 139592, 225674, 236302, 325235,
    14956, 209235, 161463, 187591, 35798, 277243, 260223, 276223, 288041, 228729, 114835, 328855,
    252613, 297434, 103971, 221320, 183585, 100148, 45655]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [81874, 8097, 28273, 35515, 82188, 32264, 207104, 28838, 8231, 203195, 20468, 79829, 115794,
    48326, 129595, 230866, 253519, 45979, 219205, 76693, 74788, 81915, 204098, 25825, 94479,
    59886, 51913, 237455, 33548, 59235, 102345, 102607, 1451, 52511, 216259, 92821, 9493, 29082,
    47224, 92542, 47720, 47282, 230680, 36653, 46216, 60762, 100494, 10673, 37331, 4089, 279,
    79664, 145607, 60127, 100344, 109998, 82958, 223835, 156819, 253535, 94196, 138389, 231002,
    26674, 206110, 3831, 12220, 191389, 78139, 96612, 207461, 29911, 108047, 132114, 188527,
    91720, 245489, 315432, 159233, 220035, 143930, 193386, 68812, 328855, 252613, 103971, 284541,
    193146, 99613, 328188, 156365, 183585, 268042]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [81874, 69879, 35515, 82188, 28838, 69941, 207104, 48326, 20468, 79829, 47129, 25825, 279,
    59235, 231799, 115794, 198731, 33548, 175136, 129595, 39848, 219205, 237455, 92821, 81915,
    253517, 47282, 1451, 204115, 52572, 216259, 9493, 29082, 79664, 94479, 181841, 151874, 146288,
    193709, 60127, 82958, 223835, 59621, 36653, 46216, 156819, 28876, 60762, 60833, 138389,
    100494, 104641, 172029, 197224, 112251, 12220, 86585, 205805, 123678, 37642, 12561, 139024,
    97581, 71570, 245489, 120802, 197244, 112669, 87115, 63968, 146591, 5091, 3023, 208624,
    223716, 164183, 296070, 14351, 327173, 315432, 159235, 23819, 314757, 139494, 139592, 32159,
    68812, 297910, 252613, 103971, 150216, 69441, 293880, 289795, 156365]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 8097, 28273, 207104, 48296, 82188, 49816, 203195, 91122, 35548, 118150, 204098, 47166,
    20179, 115833, 8231, 79194, 211142, 150786, 32304, 35908, 130961, 76693, 48375, 35215, 50759,
    129305, 76666, 45743, 8464, 70330, 36455, 154007, 212485, 94172, 306334, 74788, 222327,
    183659, 33305, 244562, 188278, 292, 79829, 150869, 52511, 81915, 102345, 230866, 240107,
    21694, 8980, 131085, 243877, 29082, 47421, 9864, 96025, 79664, 249179, 203356, 60156, 60279,
    118207, 9877, 75850, 110300, 47720, 54244, 82958, 1319, 145422, 85584, 168038, 59872, 185630,
    9835, 222693, 121639, 150986, 110275, 102356, 223835, 52614, 240189, 28579, 29104, 221522,
    276362, 92821, 301025, 185747, 169255, 129138, 10673, 151125, 52408, 154795, 30013, 85511,
    151318, 75075, 165782, 85478, 93341, 85563, 91396, 60762, 77414, 190622, 34043, 240228, 37331,
    22466, 62209, 4089, 178978, 145607, 35623, 244795, 116074, 141225, 22173, 218178, 294286,
    207156, 94196, 124208, 41629, 144596, 154849, 1737, 311388, 124033, 259298, 75318, 190584,
    40175, 261515, 157811, 54538, 120496, 48831, 10217, 26674, 169053, 27867, 10263, 146228,
    152177, 23245, 55809, 224622, 317467, 147046, 183734, 197637, 290747, 103410, 55395, 260533,
    146471, 152539, 111884, 91720, 306284, 51084, 245982, 123143, 116232, 1684, 1585, 116365,
    96216, 242000, 216880, 207410, 241391, 29631, 37304, 241408, 146264, 96328, 100863, 206110,
    169365, 277345, 55937, 37021, 112317, 234980, 34274, 263791, 62242, 12260, 242168, 78121,
    62370, 2815, 175499, 47510, 62389, 191389, 78139, 241974, 168502, 62436, 199281, 204880,
    61639, 142922, 152310, 225039, 96612, 138753, 61721, 182208, 194366, 129741, 143076, 30573,
    263212, 112443, 244033, 158115, 27904, 97544, 151713, 151756, 154173, 249831, 40355, 108047,
    122200, 157012, 112642, 208351, 185977, 103036, 61810, 2926, 13615, 96872, 29965, 22098,
    169158, 180312, 54204, 112039, 72379, 182254, 56087, 83079, 119079, 203476, 30808, 208847,
    181133, 105907, 310176, 289161, 191672, 276594, 303860, 239590, 65183, 237332, 125335, 106214,
    108301, 65586, 42499, 182574, 88050, 42651, 170146, 164486, 286869, 67818, 119942, 161463,
    297246, 137752, 222802, 57704, 187591, 217827, 252980, 130215, 234034, 7644, 277243, 289570,
    173247, 296794, 134602, 228729, 222834, 171076, 31384, 294730, 294741, 104415, 231143, 252613,
    314134, 305884, 103971, 284541, 193146, 24839, 327144, 69150, 69167, 99516, 150140, 328188,
    326040, 171651, 299238, 156365, 183585, 156385, 268042, 271033, 150745]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [74532, 141167, 27267, 272318, 32234, 69983, 70015, 51785, 211154, 59086, 25359, 33424, 206552,
    8682, 39200, 224064, 48360, 70277, 175136, 109996, 70608, 70543, 25908, 102646, 32762, 20820,
    92542, 1645, 100360, 145439, 39657, 185058, 192621, 102607, 168774, 261084, 274243, 248596,
    21165, 103077, 8956, 8973, 154820, 70847, 236576, 151565, 11229, 32430, 374, 71192, 21230,
    145385, 218197, 102822, 52729, 70440, 26364, 3115, 27712, 100380, 9900, 21194, 39983, 301206,
    110736, 188318, 129157, 146918, 172029, 207141, 143161, 197661, 194322, 152270, 107921, 2834,
    81092, 62709, 62843, 101049, 272285, 164183, 103676, 225674, 173607, 201703, 212421, 114835,
    286967, 325291, 312812, 297434, 58513, 90767, 221320]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [74532, 8119, 141167, 27267, 69983, 25272, 25359, 116013, 28508, 211154, 33424, 20174, 206552,
    217464, 8682, 70277, 206987, 51913, 207949, 70608, 25539, 228179, 59052, 70449, 25908, 48360,
    8852, 92542, 45979, 129317, 185058, 9265, 145141, 198716, 8956, 70823, 1645, 70847, 84880,
    92988, 32684, 521, 32762, 48553, 47403, 85338, 60127, 21165, 103077, 257659, 39657, 179071,
    236576, 285314, 143161, 93711, 55313, 4020, 138676, 54102, 118538, 32435, 52363, 145385,
    218205, 53124, 26364, 253535, 224195, 9900, 35185, 269258, 129851, 188318, 61579, 34072,
    108850, 41665, 2654, 197950, 191354, 2677, 207141, 117213, 105198, 214373, 2834, 123669,
    179137, 62711, 62843, 164183, 244837, 327170, 317056, 244099, 64926, 322843, 173607, 201703,
    277206, 17478, 243443, 328681, 325291, 285068, 202604, 18860, 315692]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [203125, 141167, 184061, 8119, 27267, 25236, 32264, 129786, 28838, 39404, 33424, 20443, 25359,
    59235, 8682, 8490, 129595, 207949, 217464, 70277, 175136, 9516, 109998, 987, 141207, 32762,
    256037, 59314, 115995, 36653, 48572, 1210, 228179, 51913, 116013, 510, 8852, 20979, 45979,
    145438, 70608, 92988, 45774, 253519, 48553, 47403, 198716, 70823, 46216, 70847, 120349,
    184506, 301206, 236576, 93711, 48966, 54102, 145141, 85338, 9324, 60127, 52921, 218205,
    141236, 102822, 103077, 38867, 100442, 205895, 36735, 179071, 23134, 224332, 104233, 77537,
    288704, 71552, 3686, 37453, 72110, 197950, 191354, 2677, 105198, 55313, 4218, 63512, 156805,
    211966, 248400, 145919, 105393, 245489, 244837, 64926, 176212, 189348, 216992, 201703, 130720,
    277206, 243443, 312812, 90915, 315692, 150652, 178909]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [81874, 32264, 25236, 28838, 272318, 39200, 222345, 32234, 115794, 59235, 129595, 20363, 20443,
    109998, 48572, 27367, 256037, 45979, 100360, 51913, 25449, 32351, 59314, 70277, 145141,
    217056, 253519, 9516, 47224, 92542, 222672, 230680, 987, 70440, 36653, 46216, 154820, 49837,
    100443, 21194, 9493, 46318, 46100, 197657, 198533, 248634, 71192, 60127, 145535, 142683,
    70801, 218205, 20979, 1451, 253535, 216259, 156458, 11229, 231474, 224332, 231002, 288704,
    245149, 40695, 152242, 152270, 4218, 156805, 245489, 4468, 103676, 176456, 101178, 189348,
    312812]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [8081]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 30 m54 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [8081]
private theorem eq55 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [21, 69879, 192621, 47166, 28308, 58976, 58994, 165448, 203144, 32304, 223, 51820, 51656, 35521,
    51754, 100219, 206322, 48375, 25557, 107459, 50802, 27367, 70094, 48043, 48326, 279, 20582,
    266, 207698, 36455, 75893, 32398, 171831, 49962, 20828, 33497, 223586, 25619, 115995, 217056,
    224108, 145216, 74628, 70555, 25740, 108587, 33512, 129595, 100287, 102330, 244406, 193430,
    120349, 80552, 48107, 128253, 231799, 52489, 59621, 85368, 47417, 25684, 222672, 21404, 38883,
    94479, 94375, 216259, 198731, 47282, 70801, 218205, 198808, 198766, 36688, 235551, 9242,
    48540, 81921, 92419, 76146, 185639, 219266, 102387, 204115, 145309, 197201, 46216, 82850,
    28876, 217665, 79213, 46207, 85353, 217581, 925, 143728, 60086, 9761, 214156, 45926, 9691,
    76111, 100344, 59737, 76029, 245982, 60024, 1249, 3115, 1284, 52602, 104218, 120651, 1521,
    142681, 102829, 9200, 141253, 116219, 3138, 189274, 151846, 4792, 60903, 92558, 72565, 144612,
    205016, 2121, 275952, 110619, 268742, 29223, 11726, 144110, 232110, 26516, 29239, 169531,
    121444, 206512, 181682, 79892, 172014, 11180, 85884, 121722, 206091, 231474, 224332, 96113,
    10581, 219453, 110982, 147541, 276316, 173981, 146288, 12105, 232159, 94697, 87247, 55087,
    211300, 37642, 22028, 97516, 93772, 147251, 33021, 152578, 76057, 305082, 12699, 213617,
    96906, 3023, 3045, 139080, 102715, 83437, 100466, 300555, 138525, 39969, 141493, 138389,
    169221, 92515, 92742, 151874, 234918, 23008, 85729, 53338, 211343, 313904, 207378, 286393,
    259552, 129838, 172255, 191068, 274215, 71850, 169251, 305207, 291323, 131415, 224725, 77491,
    116892, 157799, 282835, 260729, 301214, 40134, 23078, 61511, 246359, 94219, 11229, 154732,
    257619, 198995, 157845, 121479, 53074, 62019, 48855, 35985, 261521, 41272, 219576, 36807,
    2501, 72068, 277300, 48874, 48896, 138654, 29798, 29838, 107823, 100926, 245149, 12220, 95653,
    37477, 205805, 147125, 35272, 138440, 141634, 301855, 152471, 182317, 75564, 146437, 174943,
    12561, 21617, 14007, 158443, 311609, 72262, 232288, 103492, 111916, 124988, 219705, 145881,
    223439, 23650, 246024, 265282, 253855, 138449, 120802, 155361, 112669, 87115, 105448, 211975,
    101012, 22864, 104256, 22922, 174028, 241635, 12906, 272285, 77795, 112707, 23725, 55731,
    71255, 2003, 217222, 26158, 100502, 10998, 131296, 21808, 61268, 157908, 208052, 53488, 71395,
    206629, 110736, 146162, 228387, 146185, 55770, 188437, 152200, 104682, 46118, 217545, 40613,
    53835, 182063, 219386, 63791, 240163, 188337, 13860, 218482, 30380, 213591, 103286, 2819,
    63434, 213724, 266673, 112443, 40952, 80006, 62723, 72989, 97477, 71570, 235592, 245647,
    112642, 103506, 204205, 96801, 96838, 216914, 218572, 55535, 13649, 81177, 47822, 75578,
    208431, 163795, 269349, 142881, 204658, 53008, 122099, 204743, 10596, 41638, 29363, 40804,
    304480, 121768, 193843, 96571, 239501, 131735, 244038, 207204, 55560, 105472, 41850, 237936,
    324382, 236820, 237952, 105791, 205223, 132308, 214764, 236646, 327173, 252573, 129488,
    159249, 257087, 78400, 314757, 108202, 299317, 286622, 84160, 322683, 103676, 148084, 5664,
    106162, 325996, 159575, 5693, 236688, 65270, 98555, 191756, 65358, 32159, 250136, 159723,
    42391, 310953, 232988, 286096, 283277, 326101, 209089, 173607, 266908, 200518, 305300, 154209,
    254559, 73418, 246632, 289253, 225870, 323308, 286119, 253605, 269634, 194877, 6153, 295276,
    56446, 298093, 113022, 133309, 312571, 320490, 306984, 309384, 43007]
private theorem eq56c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [125826, 267216, 250524, 304690, 177127, 66841, 250560, 292050, 213401, 209654, 201205, 211496,
    187097, 148713, 198261, 140326, 313395, 155599, 133603, 294624, 300880, 320553, 16064, 153271,
    175035, 291328, 133692, 195244, 318254, 88814, 126248, 175052, 179714, 250874, 265781, 313831,
    238569, 241760, 318258, 31181, 16404, 135592, 135610, 294508, 247072, 226545, 299894, 113700,
    252697, 38151, 322714, 326125, 218067, 282120, 79770, 78709, 184228, 233872, 197522, 259180,
    67924, 182899, 231246, 251187, 142095, 294544, 316680, 187663, 264647, 114546, 179837, 17106,
    161640, 17157, 134503, 282201, 149446, 265997, 255401, 243255, 312641, 130250, 24749, 114670,
    134534, 247313, 210216, 121150, 308019, 266502, 306643, 44555, 293643, 149758, 271147, 114754,
    188812, 288554, 179902, 315647, 76569, 130264, 44775, 149920, 292379, 90248, 141099, 251351,
    218510, 90278, 142502, 204043, 306441, 324868, 273216, 142790, 195905, 138113, 255740, 260992,
    259278, 162243, 251494, 101323, 247463, 229063, 180574, 31533, 234387, 295502, 304161, 210597,
    308078, 262869, 58475, 262898, 173350, 293780, 326129, 106849, 211739, 312724, 180903, 228782,
    213510, 309030, 322622, 19012, 239142, 251583, 127771, 309790, 101486, 183335, 322628, 324134,
    323381, 213456, 253146, 324419, 108704, 293853, 101521, 115468, 202871, 286484, 99779, 216852,
    218470, 307788, 239260, 69411, 227814, 107167, 107169, 35491, 292511, 323418, 19494, 45404,
    104058, 307831, 227901, 178681, 302973, 171640, 293880, 19725, 153872, 228800, 150561, 320124,
    162908, 123408, 328760, 19798, 315375, 268493, 58713, 162949, 228038, 100045, 45508, 211012,
    118109, 178833, 308120, 276265, 156365, 298898, 47069, 115754, 163119, 206972, 228860, 118136,
    100205, 268079]
private theorem eq56c450 : m56c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0,
  1) c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -2, 1) (1, 0, 1)
  (c56c0 ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [49424, 240033, 8131, 69894, 49903, 35174, 25434, 69941, 49816, 70015, 28391, 198000, 28421,
    183659, 330, 59086, 219205, 82783, 20468, 198533, 25449, 184060, 45749, 217037, 47129, 217459,
    49459, 355, 8358, 79232, 192644, 115890, 20492, 32685, 109892, 39378, 69983, 8327, 150801,
    175136, 185043, 25325, 185588, 198571, 116024, 39416, 93320, 39331, 240107, 28597, 31966,
    118613, 145268, 223023, 59901, 237497, 31698, 48003, 249764, 157572, 115906, 45774, 32765,
    118572, 102588, 28905, 122294, 70543, 241884, 70578, 181841, 294286, 168803, 59102, 8346,
    50759, 245988, 121742, 154623, 241846, 145606, 49565, 110005, 82958, 35951, 171938, 168774,
    9516, 70766, 92528, 151151, 74854, 39787, 151319, 48546, 48462, 48465, 192714, 116052, 151194,
    52512, 85626, 1362, 198907, 188313, 104641, 169367, 237797, 179053, 158809, 22845, 101685,
    1408, 59775, 145549, 207306, 76003, 118173, 22173, 38811, 25863, 28620, 49985, 102040, 137168,
    83145, 185086, 92503, 92564, 179226, 286542, 26508, 91439, 10429, 3409, 71310, 110691, 165515,
    211241, 2324, 219159, 281573, 80635, 152116, 116269, 61522, 271523, 22411, 96138, 10635,
    172029, 40568, 37314, 224368, 54670, 180295, 78038, 184853, 97140, 117122, 197222, 96455,
    313490, 213005, 142300, 55921, 216353, 54956, 219404, 72082, 80703, 237753, 120757, 63379,
    272354, 116685, 130584, 30556, 266738, 213602, 266291, 156471, 83852, 207443, 62843, 27626,
    156528, 249851, 22817, 96733, 146498, 112528, 121810, 80038, 77355, 5144, 26056, 33241, 52850,
    144180, 103077, 36653, 107555, 28740, 198853, 156497, 1911, 203513, 168461, 166638, 224229,
    1709, 263726, 60833, 83445, 72534, 168914, 179005, 288971, 96081, 207830, 181946, 32939,
    77192, 141358, 231985, 224418, 11043, 22308, 218220, 85775, 118331, 131200, 284793, 257436,
    246051, 75318, 94626, 85865, 110678, 280426, 122094, 77220, 138263, 212120, 48765, 29259,
    237597, 175626, 219357, 219431, 10496, 301006, 77528, 110840, 37274, 120478, 10217, 10664,
    104233, 288798, 10712, 47380, 245431, 123980, 2512, 144523, 158020, 83657, 12088, 13818,
    184520, 2582, 208527, 105090, 303784, 29818, 259587, 34261, 124712, 131843, 34275, 246103,
    93667, 62242, 287106, 34315, 248730, 40835, 242181, 13464, 22711, 197117, 137963, 191395,
    97405, 40325, 158676, 77316, 248332, 22791, 62711, 158718, 12660, 97535, 155055, 86665,
    193709, 172593, 97581, 102450, 155330, 112515, 193757, 179169, 246394, 156556, 208349, 219530,
    71183, 184627, 121829, 4534, 37759, 287536, 91739, 101051, 62937, 144719, 5106, 158487,
    208408, 81192, 41595, 182255, 54228, 158842, 32578, 130617, 203313, 109058, 41914, 244093,
    276424, 325073, 319691, 139630, 42581, 269574, 168555, 24377, 279737, 274963, 252303, 250615,
    16051, 323859, 220639, 250795, 226379, 67718, 119407, 313591, 16852, 140751, 288327, 184734,
    114197, 314127, 223573, 7735, 251222, 127180, 273215, 215760, 47919, 260364, 57995, 156083,
    17902, 179992, 327422, 270701, 180577, 167847, 298301, 297910, 282364, 127493, 247581, 68983,
    265047, 216092, 115388, 323590, 123023, 118924, 294433, 19406, 303442, 99840, 285998, 69522,
    247817, 157436, 150544]
private theorem eq57 : m56 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -4, 3) (1, 0, 1) c57
  = m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [204282, 8150, 115849, 69929, 47599, 115862, 413, 35869, 189183, 51562, 8496, 82199, 207893,
    192683, 35588, 150789, 33217, 70352, 163214, 8643, 109801, 36341, 85478, 35845, 188285, 25513,
    136210, 85283, 156670, 95948, 115826, 108570, 1319, 180358, 91193, 60120, 183673, 45978,
    21536, 129157, 244453, 129416, 104689, 29853, 123739, 27652, 25639, 116341, 85391, 1892,
    83108, 235698, 190608, 124029, 190711, 2111, 213117, 128294, 72593, 2380, 236576, 46077,
    154947, 10166, 175654, 3836, 208539, 92604, 55036, 237651, 96608, 4278, 124505, 39032, 224858,
    23640, 40999, 222987, 83859, 48696, 159148, 209142, 218348, 16120, 207596, 322547, 259486,
    99289, 205772, 108459, 309804, 213872, 307415, 284206, 45425, 253661, 203039]
private theorem eq58 : m57 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [35093, 74534, 8150, 33217, 413, 36341, 115826, 313, 35869, 47599, 163214, 130975, 25474,
    123739, 212485, 33305, 153989, 222345, 36521, 205980, 207893, 104426, 85478, 109801, 28447,
    20522, 240077, 173684, 95948, 74564, 25513, 85156, 91193, 82823, 27652, 70656, 60120, 8956,
    180358, 85417, 129157, 55036, 71057, 91307, 75046, 1319, 27712, 83108, 190608, 188303, 244804,
    261084, 2193, 26204, 75364, 174927, 231269, 236576, 129416, 53568, 144199, 154947, 86055,
    116623, 231306, 3632, 224632, 219665, 3836, 225039, 167353, 236613, 224858, 37077, 91711,
    54097, 224979, 190777, 194397, 199439, 135383, 75014, 64436, 214715, 159148, 87851, 209142,
    141883, 314452, 81627, 295079, 325291, 259486, 293764, 196770, 49313, 108459, 309804, 213872,
    307415]
private theorem eq59 : m57 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 18 30 m59 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [8081]
private theorem eq60 : m57 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [8081]
private theorem eq61 : m57 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [35093, 27245, 35869, 35174, 69941, 70015, 183659, 49818, 59086, 198479, 35588, 32739, 39200,
    109801, 70330, 231897, 198533, 219205, 74560, 47129, 217459, 50759, 8281, 20522, 154322,
    25449, 20443, 25809, 115890, 85156, 668, 330, 92313, 8292, 240107, 59784, 85188, 130975,
    175136, 36521, 145284, 31966, 96027, 33305, 74661, 104426, 173470, 25929, 198571, 28569,
    110337, 173684, 102588, 181841, 961, 198790, 20363, 222345, 116052, 185630, 70578, 28905,
    205980, 92528, 294286, 10035, 155080, 49565, 102836, 48519, 21355, 102896, 8956, 837, 116232,
    76003, 85618, 168774, 60568, 199063, 80508, 28672, 70656, 91307, 47623, 22173, 145627, 28620,
    28740, 168381, 263726, 166154, 175204, 53440, 244433, 26204, 75364, 151481, 296855, 129157,
    271523, 22411, 152154, 288798, 10263, 146976, 171901, 73002, 228446, 193709, 71192, 85511,
    70783, 192714, 52512, 25863, 1944, 166638, 83109, 84931, 207830, 10429, 122094, 54436, 47447,
    118279, 146142, 94559, 10496, 152116, 180284, 104641, 172029, 10217, 228414, 181926, 27867,
    180295, 93147, 169365, 3632, 63764, 2582, 216353, 72082, 34315, 91685, 62709, 124802, 97535,
    310599, 97585, 249902, 102450, 222987, 96748, 146554, 142574, 108064, 63972, 81192, 21335,
    151125, 21230, 26056, 1151, 145535, 207306, 141225, 154820, 137126, 60833, 96081, 32939,
    77194, 188303, 244804, 261084, 2193, 144491, 11137, 40175, 119124, 85894, 80635, 217274,
    37314, 23245, 86055, 175458, 199845, 208526, 199595, 105090, 63802, 104752, 12157, 240827,
    131843, 246103, 72780, 62242, 103308, 48172, 40835, 12406, 242181, 123678, 13464, 137963,
    81094, 46393, 236613, 40325, 158676, 92768, 111833, 266738, 154135, 97581, 41778, 232280,
    91707, 249851, 112515, 121810, 158726, 80038, 22845, 185520, 295238, 219530, 71183, 184627,
    12780, 77355, 22069, 199772, 224979, 287536, 97697, 194397, 112006, 63662, 5104, 208408,
    87401, 208624, 239465, 164028, 32586, 228359, 203476, 75014, 223716, 164183, 64515, 182476,
    23819, 139494, 292915, 268838, 65194, 65231, 256127, 299354, 307810, 314510, 254428, 155461,
    252836, 176444, 186572, 98809, 323180, 248426, 259398, 67818, 57157, 313587, 67848, 327915,
    314452, 288327, 322547, 114197, 121592, 258395, 245289, 81627, 7735, 288011, 7784, 244267,
    280137, 173557, 306475, 157299, 303512, 74070, 90054, 153596, 140999, 114835, 260315, 267580,
    7956, 50627, 295081, 57993, 156083, 271862, 325291, 215831, 127489, 309293, 90851, 288908,
    153791, 309873, 310421, 190478, 150544, 192546, 162939, 273466, 121623, 128069, 69652, 128133,
    228117, 115728, 45647, 153962]
private theorem eq62 : m56 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -4, 1) (1, 0, 1) c62
  = m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [74534, 240033, 25434, 8150, 32234, 217037, 184060, 28391, 36341, 33217, 32765, 49459, 20468,
    212485, 355, 25474, 163214, 123739, 39378, 249764, 60291, 207893, 198000, 45774, 45966,
    237497, 168803, 102646, 39331, 122294, 95948, 45755, 82783, 153989, 39416, 71057, 145549,
    82958, 241884, 245988, 151194, 145268, 82823, 9947, 48546, 9516, 1319, 171938, 52823, 1362,
    107555, 85417, 156497, 269259, 265266, 198907, 3409, 169246, 110691, 188313, 53568, 184853,
    197222, 313490, 142300, 224632, 266291, 193757, 47208, 52408, 145606, 59775, 60120, 35951,
    21390, 103077, 82241, 118173, 183677, 27712, 1911, 168461, 190608, 72534, 92503, 246044,
    181946, 94512, 85865, 71310, 280426, 77220, 212120, 174866, 175626, 71887, 219431, 96225,
    22466, 54670, 117122, 231306, 96455, 55921, 219404, 3836, 34275, 287106, 272354, 191395,
    116685, 4294, 175793, 12660, 46460, 62843, 37077, 27626, 156528, 96733, 132124, 83296, 207740,
    54097, 4534, 232532, 190777, 62937, 144719, 41595, 182255, 5144, 158842, 135383, 322909,
    148030, 181184, 284336, 191733, 325073, 319691, 284494, 184734, 7649, 187671, 44391, 230041,
    187801, 243307, 262626, 174518, 44653, 134649, 127180, 260364, 17902, 99220, 180577, 167847,
    326164, 167885]
private theorem eq63 : m62 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [74534, 74547, 115794, 32234, 142205, 20179, 150786, 82188, 32765, 31741, 33217, 35649, 20468,
    48296, 49459, 465, 198000, 342, 207893, 355, 70277, 39378, 154007, 231940, 163214, 69983,
    79232, 102646, 48360, 81915, 212485, 237455, 153989, 85563, 150986, 45755, 188278, 54244,
    271206, 82823, 39416, 9329, 850, 239370, 145439, 51584, 163120, 123143, 52408, 71057, 49520,
    45966, 118173, 28579, 52823, 85417, 77427, 27800, 10114, 80312, 184853, 63156, 5024, 190777,
    74790, 96240, 52379, 198638, 1319, 21390, 82241, 27712, 76764, 77127, 96077, 52779, 38811,
    91396, 190608, 199033, 242000, 280426, 169246, 11783, 174866, 46300, 71887, 34043, 123164,
    224241, 96225, 172321, 22466, 180773, 96328, 117122, 82631, 242051, 55040, 100932, 93681,
    145015, 191395, 175793, 139024, 12660, 46460, 41489, 174959, 27626, 132124, 199360, 245040,
    151769, 83296, 151296, 54097, 63628, 269327, 182254, 13729, 12938, 98345, 225556, 181184,
    220126, 200537, 184382, 308347, 263638, 243307, 44653, 121940, 202220, 137118, 127384, 99220,
    180577, 100005, 128960, 228951, 58830]
private theorem eq64 : m62 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-1, -8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 18 30 m64 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [8081]
private theorem eq65 : m62 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 30 m65 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [8081]
private theorem eq66 : m62 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [8081]
private theorem eq67 : m56 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [8081]
private theorem eq68 : m56 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (-3, -4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-8,5) (1,0,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-8,7) (1,0,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-8,1) (1,0,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-8,3) (1,0,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-8,1) (1,0,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-8,3) (1,0,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-4,1) (1,0,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-8,5) (1,0,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-8,7) (1,0,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-4,3) (1,0,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-8,-3) (1,0,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-8,-1) (1,0,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,2,5) (7,-8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-8,-7) (1,0,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,2,5) (5,-8,-5) (1,0,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-8,-7) (1,0,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-8,-5) (1,0,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-4,-3) (1,0,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,2,5) (3,-8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-8,-3) (1,0,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-8,-1) (1,0,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-4,-1) (1,0,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,-2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-8,-3) (1,0,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-8,-1) (1,0,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-4,-1) (1,0,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-8,-7) (1,0,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-8,-5) (1,0,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-4,-3) (1,0,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-4,-3) (1,0,1) R10.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-4,-1) (1,0,1) R10.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-2,-1) (1,0,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-8,7) (1,0,1) R10.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-8,5) (1,0,1) R10.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-8,5) (1,0,1) R10.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-8,7) (1,0,1) R10.union m57 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-4,3) (1,0,1) R10.union m56 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-8,3) (1,0,1) R10.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-8,1) (1,0,1) R10.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-8,1) (1,0,1) R10.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-8,3) (1,0,1) R10.union m62 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-4,1) (1,0,1) R10.union m56 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-4,1) (1,0,1) R10.union m56 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (5,2,5) (-3,-4,3) (1,0,1) R10.union m56 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,2,5) (-1,-2,1) (1,0,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,2,5) (0,-1,0) (1,0,1) R10.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 29 dirs17 dirs29 (5,2,5) (0,-1,0) (1,0,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo3.R10.NegY
