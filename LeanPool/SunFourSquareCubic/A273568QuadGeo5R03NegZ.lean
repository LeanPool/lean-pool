/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R03Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R03.NegZ
/-- Packed bitset 0 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask0 : Nat := sunMask% [
  "g13/5090af32b2afffffffffb0af1391af10bfaf50f0af10f8afdcdcef11f1bf1090af33bfbfffffff1f90",
  "ff50f0ffb2bfaf1fd0eff092eg12/c8611aaa622affffffa8ff0a8f481a8840ff884f0aa84f0bffffff99d",
  "f9ba8400ag12/9df19ffd511b9840fa88f00eg144/b1131bffffffb3f33bd55d5f9111fbffffff919f1bdd",
  "dddf91191bb1f91b91111bffffffbff33ffffffff5d5ffddff5fd9913bg12/c20f0e911f1bffffffcfff0a",
  "911ffb881ffa800f0a888f8ec44fce9f5f1ba00f0a81ff0fffffff80ff0ff42f0ad51ffb99ff9g19/c8898",
  "a888afaffffff88fb9acfccdf888cfa898f8af8ff9accccce999d9faacc8a89f88bffffffaafaeffe88fa8",
  "a98fe88f8cec888aag12/c0018aa0020ag18/89f8fa888f8a800f0affffff91311ba0002ag13/2f20fffff",
  "ffc020fa82f19ec9283eg13/2e32ag13/2ff2aa22a3aa222feef2f2ab3af2fee666ebbbbbbe2222ba3222b",
  "ffffffaafaaff6a22aa262faffffffeae22ag12/cff98f9ffb9bffffff8ffa8aaffabaffffff8fff8aafff",
  "8acffccebffbbfffffff8ff8cbffffff8ffa8ffff8aaeffcfe8ff8aecff8eag18/8c068fffffffaff6fa88",
  "4cdaf804fa880f8accffcedcf4cf99f59baaa6aa89048bffffff88ff8ffc4cce980eff9ff59fcc44feg12/",
  "c3052f82432affffff8af36ag12/920f2a820f2ac6446ed7557fa6106a83013bffffff83f02ffe802affff",
  "ff83f03eg18/cf3ffa8f0f0affffff8fff0e8f0f1fbf3fff8f1f0a9f1f1bcf4f6e9f1f1fff3f3b8f0f0bff",
  "ffffafff0fff0f4a8f0g11/0ffag18/c44eceffffffc4f6cec44cdecff4fef66ffef77fffc44ccedd55dfe",
  "4f4ceff5ccfffffffe6f6eff4c4cec454fef4f4cefe66eeg12/d0211ag12/98f38abb2b3f9003fa900ffa9",
  "40f0adf454e95111bb1018b91010fffffff98f99ff5555f9001fag144/c5c54eg12/80f20a80981e80c1fa",
  "a2af2a80cf0acfc45f91911fe4c45e89ff8bffffff80f00fffffff8382faf2f00ec8802ag12/c5f30a8102",
  "fag12/810a1a8542fa818f4affffffc5464eb1331bf1f2fa83f20bffffff81ff0ffd9a8b81f6fa8dfa8ec9",
  "022ag132/c0092b800afbffffffc4fe4g13/80ff0b800f0bcf4d4fd55d5faff90bd10c0bffffff90f82fff",
  "280f800dfbffffffc88f2bg12/cf010a8f022ag12/afc89a8f00ff8f0f0aaf2ffacf46fe9f111bffffffff",
  "000bffffffdff44fff000a8ff4fa8ff10ecf00fag12/efabfaa62ffaffffffe2f2faa22afeaa2ffaffffff",
  "a22ffee676ffbf3ffba2affaa362ffffffffa2f2fff6a2faa222faa2f2fefa22feg13/98feab9025afffff",
  "fb1f34affffffff00faffffffb3af6ff54f4eb11f5bbb0f4ab9004bfffffff5f46ff5f04ab140fab1f04ef",
  "d44feg12/c001fa81230effffff80f20f980f1a8104fa8f0f0a802f0acf444e99f99bf0100b8300fbfffff",
  "fa2fa2ff40f0f8000fa80f30fc988eag12/dc110fc4120fffffff84f2ff84189fccdcff841f2f841f0fc5f",
  "4cf95311fa410fffd988fffffffaff62ffc988f8414ffaff00fcc102f"]

/-- Packed bitset 1 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask1 : Nat := sunMask% [
  "g13/1090af32b2afffffffffb0af1391af10bfaf10f0af10f0afdcdcef11f1bf1090af33bfbfffffff1f90",
  "ff50f0ff32bfaf1f90eff092eg12/c8611aaa622affffffa8ff0a8f481a8840ff884f0aa84f0bffffff99d",
  "f9ba8400ag12/99f11ffd511b9840fa88f00eg144/b1131bffffffb3f33bd55d5f9111fbffffff911f1bdd",
  "dddf91111bb1f11b91111bffffffbff33ffffffff555ffd5ff5fd9113bg12/c20f0a911f1bffffff8fff0a",
  "911ffb801ffa800f0a888f8ec44f4e9f1f1ba00f0a81ff0fffffff80ff0ff42f0a911ffb99ff9g19/c8898",
  "a888afaffffff88fb9acfccdf8888fa898f8af8ff9accccce99999faa888a89f88bffffffaafaaffe88fa8",
  "a98fe88f88ec888aag12/c0010aa0020ag18/89f8fa888f8a800f0affffff91311ba0002ag13/2f20fffff",
  "ff8020fa82f11ec9203eg13/2232ag13/2ff2aa22a3aa222feaf2f2ab32f2fe6666ebbbbbba2222ba3222b",
  "ffffffaafaaff6222aa222faffffffea222ag12/cff98f9ffb9bffffff8ffa8aaffabaffffff8fff8aafff",
  "8acffccebffbbfffffff8ff88bffffff8ffa8ffff8aaeffcfe8ff8aecff8aag18/88068fffffffaff6fa88",
  "0c9af804fa880f8accffcedcf4cf99f59baa26aa89048bffffff88ff8ffc44ce9806ff9ff59fcc44feg12/",
  "c3012f82032affffff82f32ag12/920f2a820f2ac6446ed7557fa2102a83013bffffff83f02ff6002affff",
  "ff83f03eg18/cf3ffa8f0f0affffff8fff0e8f0f1fbf3fff8f1f0a9f1f1bcf4f6e9f1f1fff3f3b8f0f0bff",
  "ffffafff0fff0f0a8f0g11/0ffag18/c446ceffffffc4f6cec44cdecff4fef66ffef77fffc444ced555dfe",
  "4f4ceff54cfffffffe6f6eff444cec454fef4f4cefe66eeg12/d0211ag12/90f30ab32b3f9003fa900ffa9",
  "00f0adf454e91111bb1010b91010fffffff98f99ff5555f9001fag144/c5c54eg12/80f20a80981e8081fa",
  "a2af2a808f0acfc45f91911fe4c45e89ff8bffffff80f00fffffff8382faf2f00ec8802ag12/c1f30a8102",
  "fag12/810a1a8102fa810f0affffffc5464eb1331bf1f2fa83f20bffffff81ff0ffd9a8b81f2fa89fa8ec9",
  "022ag132/c0092b800afbffffffc4fe4g13/80ff0b800f0bcf4d4fd55d5faff90b91080bffffff90f82fff",
  "280f8009fbffffffc80f2bg12/cf010a8f022ag12/af889a8f00ff8f0f0aaf2ffacf46fe9f111bffffffff",
  "000bffffffdff44fff000a8ff0fa8ff10ecf00fag12/efabfaa22ffaffffffa2f2faa22afea22ffaffffff",
  "a22ffee676ffbf3ffba22ffaa322ffffffffa2f2fff622faa222faa2f2fefa22feg13/98feab1025afffff",
  "fb1f34affffffbf00faffffffb32f6ff54f4eb11f5bb30f4ab1004bfffffff5f46ff5f04ab100fab1f04ef",
  "d44feg12/c001fa81230affffff80f20f900f1a8100fa8f0f0a802f0acf444e99f99bf0100b8300fbfffff",
  "fa2f22ff40f0f8000fa80f30fc988aag12/d4110f84120fffffff84f2ff84181fccdcff841f2f841f0fc5f",
  "44f95311fa410fffd988fffffffaff22ffc988f8410ffaff00fcc102f"]

/-- Packed bitset 2 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask2 : Nat := sunMask% [
  "g16/bbffffbg11/eeff7ffffffffeffffbbfffffaffcdffffdffffffdfbff7g17/efag11/aeff6faeg16/b",
  "bff77bffffffffeffeeff4fbafeeffffaffbbg13/ddffff97fbbg31/affaeg259/bffbg17/eeffffffff7f",
  "fff3ffbbfffffef66feefffffff7fffbg20/7g10/bg24/ddg15/effffffdfffffccfffdffbffdfffffdddf",
  "ffdddfffffdbg32/8fceffcceag134/bfffbg16/effa6ffaff66fefffffbffffffff6eefffffffff7fffff",
  "7g17/efeg16/6eag157/e6ffffc6g16/cfffffdfffffbffffff7g16/cg17/e6g17/ddffff77g11/7g19/bf",
  "f5ffefff4feffddfffffdfbff7g18/4g11/dg25/bff7g23/7g14/bff5ffeffffffff7fffff5g35/6ffag19",
  "/77g16/e6ffffffffef7g23/7ffffff7g17/dg10/effeeff7g16/bfdbg14/effeefb6fbff4cffefffffff4",
  "4ffeff45eeffddfff17dbfff5g17/57g154/ddg15/7fffff9dfbff7f5fffbffbbf5dffbffd5fffdfdfff5f",
  "dg35/dbffdd7bbg19/7f7g21/7e7g16/efeeg46/effff7eag139/77g12/eg64/6eeg35/bfff7fbg21/75g1",
  "0/7ffbff77g17/dbg16/5bg10/dbfff77fbg133/bdffbff7g10/7ffeeffffffff5efffffffff7g11/ddfff",
  "fbfffbg21/eg11/eeefd7ffeg14/ddfbfff7g11/6efffcfbbffd4ffffffbfffefffffe4eg10/dbg21/cfag",
  "15/ceebg14/dffff7f7g11/7fff75g10/dfffff55ffff5f5fffdfffff57fffffddg15/dfdg15/df7ff"]

/-- Packed bitset 3 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask3 : Nat := sunMask% [
  "g16/bg45/ddg34/eg17/7fbg17/bg21/cg10/ag23/d7g347/7feffffffff7g24/7g35/ddg22/dg10/dffff",
  "fdfffffddg13/bg39/eebg134/bfffbg19/afffag11/bg44/eg18/6eag181/dg35/cg18/eg17/ddg40/7ff",
  "eg77/bg41/bff7g11/7g41/6ffag38/7g10/7g23/7g24/dg17/7g16/bfdbg20/b6g16/44ffeff75effffff",
  "ff17fbg200/bg15/bf7fffbfff7fffffffff7g43/7fbg64/eg52/7g220/eeg36/bg42/bff7g18/dbg17/bg",
  "15/77fbg239/eg15/dg22/efbg15/effffff4eg11/bg21/efbg15/eeeg15/dg22/77g16/ddffff5f5fffff",
  "ffff57ffffffdg15/dfdg20/"]

/-- Packed bitset 4 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask4 : Nat := sunMask% [
  "g16/bg45/cdg36/bg11/bfff6g19/bg21/cffffeeffffag24/7g34/effbeg259/bffbg17/eeffffffff7ff",
  "ffffffbfffffff6efeefffffff7fffbg20/7g10/bg25/dg15/eg13/cfffffffffdfffffdfdg45/8fcg141/",
  "bfffbg19/afffaffeefeg50/eg18/eeeg164/6g71/6g59/7ffefff6feg11/bg21/6g37/bg26/7g14/bff7f",
  "feffffffff7g41/6ffeg38/7ffffffffeg50/dg14/eff7g16/bfdg15/efffefbffbff4cffefffffff44ffe",
  "ffcdeefffffff17g196/7fffffbffbffffffffbfffbf7fffbfff7fffffffff7g38/bffff7g45/7f7g71/7f",
  "eg153/eg64/eeg36/bg27/75g16/7g18/dg17/7bg10/dbfff77g156/eeg41/bg35/efffffeg15/dg17/eef",
  "ffefbffffdg10/effffffceg33/efbg16/eeg15/dg18/7fff75g16/55ffff5f5fffffffff5fffffffdg38/"]

/-- Packed bitset 5 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask5 : Nat := sunMask% [
  "g38/7g14/bfffffbfffdffffdffffffdg40/7ffeg17/bfff7g19/bfffffffefffbg13/dfffffdg299/bffb",
  "g47/eg33/7g73/bffdg11/dddfffffdbg38/eeeag134/bfffbg20/7ffbg11/bfffffffffeefffffffff7g2",
  "3/eg18/6eag181/dfffffdfffffbg23/cg17/eeg17/ddfffff7g34/5g11/ddfffffdg64/7g53/7g83/7g59",
  "/dg17/7g16/bfdbg38/ccffffffdefffddfff9fdbg177/ddg21/dg15/bf5dffbfff5fffdfffff7fdg39/df",
  "7fbg19/7g44/eg52/7eeg139/7g78/6eg36/bfff7fbg40/7g17/dbg17/bg15/77fbg175/7g11/ddffffbg4",
  "1/d7g17/ddfbfff7g18/bbg14/effffff5eg10/dbg21/cfbg15/eeebg14/dffff7f7g15/77g16/ddffff5f",
  "dfffdfffff57ffffffdg15/dfdg17/7ff"]

/-- Packed bitset 6 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask6 : Nat := sunMask% [
  "g16/bg30/efffffbfffffaffcdg11/dfbg20/efag15/7g19/bffff7g18/bffefffffag323/bffbg27/7g16",
  "/6efeffffffff7fffbg20/7g66/cfffffffffdfffffffdg11/dg177/bfffbg19/a6ffag11/bg44/efeg16/",
  "6eg158/eefffffeg16/dg35/cg18/eg17/ddfffff7g31/bff5ffffff4g11/dfbg21/4g37/bff7g23/7g14/",
  "bff7g11/7g41/6g41/7ffffffffeg50/dg17/7g16/bfdbg20/befbffccffefffffffccffeffcdeffffffff",
  "9fdg22/dg178/bg11/bfffbf7fffbfff7fffffffff7g43/7g21/7g23/7eg72/7g141/7g78/eeeg35/bfff7",
  "g23/7dg16/7g18/dbg16/5bg15/77g142/7g23/deg31/bg21/eg16/7g17/dg23/efbg15/efffffeg35/efa",
  "g17/eg15/dffffff7g15/77g16/ddffff5f5fffffffff57ffffffdg15/dfdg20/"]

/-- Packed bitset 7 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask7 : Nat := sunMask% [
  "g14/d9bg16/bafffffbg15/efbfffcdg34/efag10/dbfffefeg14/bfbbg14/8ffaeffcfbffec6fffaffeeg",
  "43/dd3bffffffff8fffeg157/bf3bbf5dffff5d5fffffffff5dfbbfdddfffffffff5fffff1d3fbg32/ddg1",
  "5/3ffbg17/aaf3fffbfefffefffffbfffffff6efeefffffff7fffbf3ffbg14/6efabfffffffbg25/dbg14/",
  "8ffbbfffffffcfffeffffeafdffbbfdfdg13/bg19/efffbfffffff8fcg141/bffbbg19/aeffaffe7feffff",
  "eaffffbg23/bbg14/e7abg15/6eg16/bg19/bfffffag11/afffffbfffeg19/bg15/bfbfffffffffafefffe",
  "g35/7ffffefffffc5g15/df5g16/d5g15/dfdg11/dffffcdg15/3f7g15/bfbfag17/effeffaffe6fefffff",
  "ff7fffbf3f3fbg14/e6g37/bg17/eg17/efffffbfffffeg11/bffdffbg14/effbg14/cg41/dffffffffeff",
  "fffeg44/dg14/eg19/3f1g15/cffeefbefbff4c7fefffffff4cfbeffc5eefffffff1fffff1dg17/d5g155/",
  "7g15/3fafefbffbefffffefbffeaf7efbeffe6fffffffff7ffffffffbbg27/abfffe6eg16/bg21/3fffbf7",
  "f7fffbfffbg45/bfbg151/3d9bbg15/eg15/effebffffffffcdeg14/7dg17/eaag15/dg17/dfbg27/e4fff",
  "fffeeffeffeffdffeg14/d9fbg15/3bg10/9beffc4g156/eeffffffffe6g31/bfff7g17/afbfffffffffef",
  "effe6g16/dg16/8ffaff9cfbffdffffffffeffcefffffcfeffffffff9g23/cefag17/eg15/d1bg14/5f3ff",
  "f7dfbffffffffdfffff5dffff5f5fffffffff5fffffdd9bg14/df9bg10/9bfffffff"]

/-- Packed bitset 8 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask8 : Nat := sunMask% [
  "g16/bg17/efffffbg59/ag11/bfffefeg17/bg14/effeeffcfbffeeffffaffeg56/8fffeg259/bffbg17/e",
  "eg17/bg19/7fffbg31/bg25/dg15/eg11/cffffffffeffdg53/8fcg141/bfffbg19/afffeg10/eg45/efeg",
  "16/eeg159/efffffeg71/eg62/eg17/bg21/eg37/bg41/bg20/dg35/eg41/dffffffffeg50/dg14/eg19/b",
  "fdg15/effeefbffbff4cg10/4cffeg13/1ffffffdg190/7fffffbffbffffffffbfffbf7g17/7g38/bffff7",
  "g39/3fffbf7f7g207/bffbbg15/eg66/bg35/bg28/5g35/dg18/bg10/dbffff7g157/efffffffff7g31/bg",
  "21/eg11/efefff7g36/efffefbg11/efffeg41/efag17/eg15/ddg17/7fff7dfbg14/5dg16/5ffffffddg2",
  "9/dbfffffff"]

/-- Packed bitset 9 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask9 : Nat := sunMask% [
  "g14/ddbg17/afffffbg15/efbg39/efag11/bfffefeg17/bg14/cffefffffbffefffffaffeg56/9g163/7f",
  "ff5dffff5f5fffffffff5dg22/7d7g51/3ffbg17/aafffffbfefffffffffbg23/bg20/efabfffffffbg25/",
  "dg15/9ffbffffffffdfffffffffeg55/9fcg141/bfffbg19/bg20/bg24/bg17/bg53/bfffffeg11/afffff",
  "bg23/bg17/bfffffffffefffffeg40/efffffedg34/ddg17/dg11/dffffcdg15/3g21/ag20/effeg13/7ff",
  "fbfbfffbg15/eg37/bg41/bg23/bg14/effbg14/eg41/dg14/eg44/dg14/eg19/3f7g15/dffeefbffbff4e",
  "7fffffffff4cffeg13/1fffff3dg17/ddg297/3fffbf7g57/bg151/3ffbbg15/eg45/7g20/bg33/dfbg28/",
  "7g13/eg20/dffbg16/bg12/effdg158/efffffffff7g31/bfff7g17/efbg15/6g33/cffafffcfbffdfffff",
  "fffeffceg41/efag17/eg15/d5g15/5f7fff7g17/ddg16/5ffffffddg38/"]

/-- Packed bitset 10 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask10 : Nat := sunMask% [
  "g16/bg45/cdg34/efag11/bfffefeg17/bg23/bffefffffaffeg56/afffeg259/bffbg30/efffffbffffff",
  "f6efeefffffff7fffbg94/effffffffdfdg45/8fcg141/bfffbg19/aeffeg10/eg45/e7eg16/6eg159/eff",
  "fffeg16/dg35/dg18/eg62/efff6feg11/bfff7g17/6g37/bg41/bfffffeg14/dg35/eg41/dffffffffeg5",
  "0/dg14/eg19/bfdg21/befbff4cffefffffffccffeffc5eefffffff1ffffffdg17/d5g177/bffbffffffff",
  "bfffbfffffffff7fffffffff7g38/bffff7g39/7fffff7f7g292/eeeg35/bg28/5g35/dg17/7bg10/dbfff",
  "f7g167/6g31/bg21/eg11/efeg20/dg23/cfbg11/efffefffffefeg33/efag17/eg15/dg22/7dg16/ddfff",
  "f5f5fffffffff5ffffffddg15/dfdg20/"]

/-- Packed bitset 11 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask11 : Nat := sunMask% [
  "g14/d9bg16/bafffffbg15/efbg39/efag11/bfffefeg14/bfbbg14/8ffaeffffbffef6fffeffeeg46/bff",
  "ffffff9g167/7fffffff7g33/7f7g51/3ffbg17/eafffffffefffefffffbg23/bf7ffbg17/ag50/9ffbfff",
  "fffffdg65/9fcg141/bffbbg19/aeg13/eeg28/bg15/effbg15/eeg159/efffffeg35/dg35/cg16/7f7g17",
  "/bfag17/effeffag13/7fffbfffbg17/eg37/bg17/eg17/efffffbg17/bffdg17/effbg14/eg41/dffffff",
  "ffefffffeg44/dg14/eg19/3f1g15/cffeefbffbg15/cffeg13/1fffff7dg17/ddg155/7g15/7feg18/eff",
  "feg16/7g37/effffe7eg38/3fffbf7g55/bfbg151/3fbbbg15/eg15/effebg25/7g18/eaag33/dfbg27/e6",
  "g34/dbg17/bbg12/effc7g157/efffffffff7g31/bg21/afbg15/6g16/dg19/afffcfbg11/efffeg41/efa",
  "g17/eg15/dg16/5fffff7dg17/dg16/5ffffffdg30/9ffffffff"]

/-- Packed bitset 12 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask12 : Nat := sunMask% [
  "g14/6fefff7ffeg14/7fffff5ffeff4fcg15/5fffff5g23/7g17/7ffeg15/5dffef7feg16/dffcfffffeff",
  "cg14/dfffffdfdg297/e6feeff7fdg21/7g10/eeffffeffceffffffff5fdg21/7fdg39/eeg22/dcffffefe",
  "ffdfffffffcdffdddfffffddffffcdg32/eeeeg16/5cffff7deg21/efeffffdg16/5fffff5g41/efeg14/e",
  "feg21/7ffffeeefeff6feffffffffefeeeffffffff77ffffe6eg14/ee6eg14/ef6eg140/deg16/dfffffce",
  "g10/efffffdfffffdg12/eg16/ceg16/eeg17/cdfffff7feg26/4fffff5ffffff5ffff55fffff5ffffeg18",
  "/4g34/7ffeff6g23/7fffff5fdfff5g11/5fffff7g83/7ffffffffeff6fffff7fffffffceg10/dfffffeg1",
  "5/dg17/7g16/efdg27/ccffefeeffffccffffffdeeffddfffdddffffedeg15/ddg153/7d5g21/dfffff7dd",
  "fff7fffffddffffff5fff5dffff7d5g39/dd7g15/7ffeef76ffeg19/76ffff7eg13/eef777fff7f7fffff7",
  "eg33/67eeg133/67feff66eg58/efeg15/6eeg33/75dfff7g19/dfff7g18/7ffff7g12/5dg16/5dg15/77g",
  "19/efefffeg19/eg11/efffff6f6g17/6g33/ef6g21/dg24/dg22/ddfffffffdg38/ddg17/c5ffffe7g23/",
  "cg10/eg17/d5g22/cfeg15/ceeg15/5fcff5f6dg14/77fdffddcffff5feffddffff5f4fff5f5fff55fffff",
  "fccg14/dffcg14/d56ef"]

/-- Packed bitset 13 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask13 : Nat := sunMask% [
  "g20/7ffeg14/7g13/dg15/5g29/7g17/7ffeg15/dfffff7feg380/7g11/efffffffcfffffffff7fdg23/dg",
  "39/eg23/ddfffffffffdg11/dddfffffddffffedg32/eeeeg16/dg53/7fffffdg82/7g24/eefffffffff7f",
  "ffffeeeg14/eefeg16/6eg140/dg23/dg17/dfffffdg12/eg16/ceg35/ddfffff7feg32/5ffffff5ffff55",
  "fffffdg23/4g40/6g23/7g23/7fffff7g101/7g19/dfffffeg15/dg17/7g18/dg27/ddg10/ccffffffdeff",
  "fddfffdfdffffefeg15/dg155/ddg21/dfffff7fdg17/7fff5fffff7fdg39/df7g21/7effeg19/7g20/eff",
  "7f7g46/efeeg139/66g59/efeg15/6eeg35/dfff7g23/7g18/7ffff7g31/dg15/77g166/dg22/ddfffffff",
  "dg38/dg18/ddffffe7g23/dg10/eg18/dg22/cfeg15/eeeg15/dffff5f7g15/77g16/ddffff5fdfff5fdff",
  "f57g22/dg19/7ff"]

/-- Packed bitset 14 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask14 : Nat := sunMask% [
  "g20/7ffeg14/7ffffffffeffffeg15/5g29/7g17/7g24/7feg19/efffffeffeg14/dg336/7g19/eeg32/7g",
  "299/7g13/eg10/eeg15/efeg14/eeg18/6eg141/eg16/dfffffceg16/dfffffdg12/eg16/cg17/eeg17/dd",
  "fffff7feg32/5ffffff5ffff55g29/4g40/6g23/7g11/7g11/7fffff7g92/effffffff7g59/7g18/dg39/c",
  "cffffffdeeffddfffdfdffffefeg15/ddg154/ddg21/dfffff7fdfffffffffddffffff5fff5dffff7fdg40",
  "/d7g21/7effeg19/7effff7g14/eef7f7g47/7eg140/66g59/efeg15/6eeg39/7g23/7g18/7ffff7g12/dg",
  "17/5g16/77g189/ddg47/dg17/dfffffeg35/eg41/cfeg17/eg15/dffffff7g15/77g16/ddffff5f5fff5f",
  "5fff57ffffffdg15/dg19/7ff"]

/-- Packed bitset 15 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask15 : Nat := sunMask% [
  "g23/eg14/7fffff5g23/7g47/7g18/ddffff7g18/dg11/dg351/7g11/efffffffcfffffffff7fdg23/dg15",
  "4/ddg35/dg22/5g41/eg40/7g22/efeefffffffff7fffffefeg14/eeg18/6eg140/dg17/dfffffdg17/dff",
  "fffdg12/eg16/ceg36/dfffffffeg32/dffffffdfffffdg29/cg64/7fffffffdfffdg119/7g59/7g58/ddf",
  "fffffdeffffdffffddffffefeg15/dg156/dg21/dffffffddg17/7fffdffffffd5g39/dd7g21/7fffeg19/",
  "77g19/eff777g12/eg33/efeg140/6g62/eg15/7eeg63/7g18/7ffff7g47/77g189/dffffffffdg38/ddg1",
  "8/dfffff7g23/dg10/eg17/ddg22/cfeg15/ceeg22/6g33/ddffff5fcfff5fdffff5ffffffeg15/dg19/6f",
  "f"]

/-- Packed bitset 16 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask16 : Nat := sunMask% [
  "g14/6fefff7ffeg14/7ffffffffeff4fdg15/5g29/7g17/7g18/ddffef7g18/dffeffffffffdg14/dfffff",
  "ffdg298/6feeg26/7g19/ceg10/dg21/7fdg154/dcg28/efeffffdg22/dg41/eg16/efeg21/7g11/7g12/e",
  "eg15/efeg14/ee7g15/ef6eg141/eg16/dfffffceg10/efffffdfffffdg12/eg16/ceg35/edfffffffeg26",
  "/cfffffdffffffdffffddg10/eg18/cg34/7ffeff6g23/7fffff5fdfff7g11/5fffff7g95/7fffff7fffff",
  "ffdg51/7g58/ddffffffdeeffddfffffdffffefeg15/ddg177/dfffff7ddg17/5fff5dffff7fdg40/d7g21",
  "/7effeg19/7efffffeg13/eef7f7g48/eg134/67feff67g61/eg15/7eeg35/dfff7g23/7g18/7ffff7g12/",
  "7dg16/5dg15/77g19/efffffeg39/6g17/6g35/6g69/ddfffffffdg39/dg17/edffffe7g23/cg10/eg18/d",
  "g22/cfeg16/eeg15/7fcffff7g28/5ffffddffff5f5fff5fdffff7fffffffcg14/dffdg16/7ef"]

/-- Packed bitset 17 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask17 : Nat := sunMask% [
  "g14/c93fffaf2ag14/b93bfffffeffcfeeff9faaffcdfeff9fbbffb9bbffbbg11/93fffaf2ffffbfffffd2",
  "effef6g13/eaf33ebaf32g16/bbff8f7ffecff6eg12/b9ffbfbffb3g13/bdf3bffdf73ff8f3ffaaf7g146/",
  "b3b33bg13/7ffffbfb7g12/3bffffffbbbbbbffffffbfb33g10/3bffffffff7f7ffffff7g19/c2ef3eb7ff",
  "3g19/88dffec4cfeeffffbfcfcfee9fffbbb9ff3bafff2ffffffff0ff3ff4ffaff5g148/e2e3bfb2a3aag1",
  "8/abfefeeeeffeffaffaffffffbbbbbbb3fbfbg13/6f6bg13/b3f3bfefeeg15/2e33bg19/3bbfbg10/6eff",
  "ffffefe66fbbbbbbfbbbfbafaf6fffffffaafabff6a3fbf2f2ffffffffeee66g139/beag16/9fffff88fff",
  "dfdffffeffffddffff9bfffffbfffffdcg16/cefffffffff9fffffcecg15/cfc5bfbff3bag26/cfeeff8fa",
  "acfd4eedfddffbfbbfb9f99ffffffffabf6ffffc4efffffff8bf0beg18/effffabfaffag18/bfbfffcfdff",
  "effbffbefeffe9f9fffffbffb8f8fffffffffafffffffaffbg14/cg45/cffcfeffeffeffffffcfcceefffd",
  "fffffdffffddffffffffeff6ffffd4fffff4fffff4eeffe6g15/2e1feg19/bbb3g14/c8f2adfc56eff99fb",
  "f1b9bfdd832fffffffd8f9bff5d57ffff5g146/dfc57g20/dfdfff0c5fff6ef6ffccf6fffc47f9999bff7f",
  "d7f9fffbg20/3f2fffff02fdec46g19/b3a7fag13/5ffff85e7fec5ef6g13/b9ffbbf1fbfbg12/91ff3ffd",
  "bbbbf1f7ff8ffbaeeff76g133/e2eb3bb2eafbg24/c4ff6ffccfeg19/ddcc6fffffff90f83fffaa2ff4fdf",
  "fffffffceff6g13/cfc13fbfaf3ag15/bbbcf86g14/cfc6fe9f99bbffffffff817g10/47ffff1bbfff4ffa",
  "fff3ecfc4g141/bbffbg20/bg11/bffffddffff99ffbfbg17/dfffffdf9fbf9f9fff9f9ffffddg16/cffaf",
  "fag17/bf3beffffecfcf6fffef6bcfcf6ebfffbbffbf3bg12/bfff3fff8f2fffffffafff2fefffeg15/df7",
  "fffb36g14/db9fffcddffffdf6ffc9f6ff5f5effdf9fff5b9fffddfeg10/77ffdfffff6f7fffff16ffff57",
  "f"]

/-- Packed bitset 18 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask18 : Nat := sunMask% [
  "g16/bfffefbeg16/bbfffffeffffeffffffafffffeffdg31/bg17/eg14/bfbbffaf3bg17/bffefffffeffe",
  "g14/dfffffffbg27/9fbg267/bffbfffffbg24/eg16/eeg11/bffffbg14/7g299/bfffbg10/eg10/6g33/e",
  "e3fffffbg10/e6eg141/eg16/dfffffdeg16/dg11/bg23/dg18/eg24/3fag39/6fefffffffffbfbg21/6g3",
  "7/bffeffbg35/bfffffeffdffffffffbffdg86/eg32/dg52/bf9g21/bffbg14/ccffefffdeeffdffff9f9f",
  "fffdg17/ddfffffdg148/ddg21/dfffff7fdfffffffffddffffff5fffdddfff7fdffffffbg20/bfbg10/d7",
  "g21/3effag13/7fffff7efffffffeg46/bfffbg13/7eg136/bbff6effbg56/dg17/eaaffffdg12/eg17/bf",
  "ffeffag20/eeg17/6feg15/1g17/1bg15/e6g221/bfffffbg28/dffbffeg19/bbg10/efffeg20/bg20/efa",
  "g17/eg15/dffffff3g33/ddffff5f5fffdfdfff5ffffffdg16/dg22/"]

/-- Packed bitset 19 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask19 : Nat := sunMask% [
  "g15/bbfffeg19/bg17/afffedg34/efag10/dbfffefeg14/bfbbffeg23/eg23/9ffbg26/dffbffdfffffbg",
  "189/bfffffffbfbbbg61/bffbg26/cfffeg16/eefffffbg25/cffaffdg269/bfffbg19/bg29/bg30/effbf",
  "efeg10/eeeg141/eg16/dfffffdeg16/dg35/dg18/eg26/eg32/effafffffeg32/eeg11/efeg23/bffeffe",
  "g35/bffeffeg32/effbg63/cfeg14/edfefffdg11/dg29/cfeg21/dg21/bffbg15/efeeffedeefff9fffff",
  "ffffdg19/dfffffdg149/dg21/dfffffdfdg10/efefffedfffdfdg41/cffffedeg68/bfffbg27/bfbg153/",
  "bbbfeeg77/eaaffefdg12/eg17/bfffeffeg20/eeg16/effffffbbbg27/bbffffefffffffeffeg194/bg27",
  "/bfbg38/eg35/efeg11/bg27/efag17/eg62/dfdfffdf9fffffffffdg17/dg13/9ffffffff"]

/-- Packed bitset 20 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask20 : Nat := sunMask% [
  "g68/dg94/dg23/dg29/dg304/dg23/dg570/dfffffdg17/dffffdg30/dg34/dfddg40/dffffffdffdfddff",
  "ffffffdg20/dg86/dfdfffffffffdfdg102/dfffffdfffffdffffddg93/ddffffffdffffddfffffdfffddg",
  "17/ddg152/dfdg22/dffffffdg21/dddg45/dfdg321/dddg51/dfdg27/dfdg21/dfdg11/ddg17/dg14/dfd",
  "g191/dg47/dg17/dg119/dg24/dg15/ddffffdfdfffdfdfffffdfffdg17/dg22/"]

/-- Packed bitset 21 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask21 : Nat := sunMask% [
  "g16/bfffbfbg17/bg15/bfbfffffffffbg29/bfbg11/bg20/bfbbfbbfbg21/dg23/dg29/dffbffbfbg152/",
  "bbbbbbg18/bg16/bffffffbbbbbbg61/bffbfbfffbg19/9g23/9ffffbg25/dffbg152/bfbffbbbbbbg18/b",
  "g13/bffbffffffbbbbbbg37/bfbbg46/bfbg24/bfbbfbg26/bbfbfffbg152/bg24/dg17/dffff9bg11/dg1",
  "7/dg10/bfffffdg23/bffbbbg32/bfbg52/bg25/bbfbffbg18/bg13/bfffffffff9fbfffffffffdg19/bff",
  "bg81/dfffffdg11/dg29/dg47/bbg15/bffbfffdffffb9fbfffffffdg19/dg152/dg24/dg28/ddg10/dg35",
  "/dg24/bbffbg13/dffff9g23/b9fffbg25/dbffbffffff9g229/bbg14/dg17/dfffbfbfbfbbg15/bbbdg23",
  "/9fbfbbg27/bbbg12/dg181/bg11/bffbg27/bfbfffffffffbg25/bffbg20/bg17/bffffffbfffbg27/bfb",
  "fffffffbfffbg27/bbg15/df9g16/bffffdfdfffdf9fffffffffdg17/dg13/9ffffffff"]

/-- Packed bitset 22 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask22 : Nat := sunMask% [
  "ff88f5f3ea26f38a15f3ab26fffffff1c804ff8885f3fe26ffffffff8f06f98944fbbafefffffff18844f5",
  "ff64f5a805f18804f5fc4fff8c25f5cc641ffff893f22953f21911f20affffff13f20a33f22a11f61c99ff",
  "c8ffffff31f31999fa99g12/55ff6c95f209f1fa08f5f75f91f26c55f66cg122/99f39f9f99ffffffb9b99",
  "bffffff119313119191119515ffffff1f9f91ffffffbbbbbbffffff119311f7ff77559f91f19513f5f55f1",
  "19f3555d5751f99f11f8000138f101fa012ffffff118000f1b111998c8c9ffac8ffffff31f1409988d8fff",
  "fff11800f55ff641f8801f1888ff5fc4f118224ffffffbff8f89bf88893f81f1bf002ffffff15f00211f4f",
  "011ff04bbfafaffffff31f18099f89cffffff33ff3255ff6435f201f3ff22f5f64f51f02477f6e69f88f8f",
  "989889b88fcb9b8aaffffff9f888f9f8888b9fc8cffffffdf8fcfb98988bbaabag12/ddffecbd8a89fffff",
  "ffdfccfb988bcddccfcff8cf0198800f3ff1011a9f2g12/1188011f8c0f99fac81f9f133f99ff9988b8fff",
  "fff91881055fff49f8889ff88f0f7fc4f1fc8f455cc649f8efc9d9f9bbbbfbf9dae8affffff99ae88ddcfc",
  "e998e8c9dfec89f8f88bbafaa998e98fffffff9ae88ddffec9d9ff9fdfffdfffecf998eaeddceecdf88ffb",
  "9898f9bac9f9db88fffffff99888fddcccf99ccafffffffffafafb99d9fdfdddfffffff9988ffddffeffff",
  "ffff9f88ffdfccf9b88bfddccef3ffaf637b3f233a33233a226ffffffbfeaaaffffff33af26fffeee7faf2",
  "233f322bbeabeffffffbbbaea77ff6ef7a623ffeeeef7f66f33a2ae77f6661f88f07fd4543fa2725fa252f",
  "fffff1f80501f82503fa6769ffadc1fbf503f8f509f88d8ffffff1f80505fff7f3ff051ffa27afff4ff5ff",
  "4745fc4f41f8ef21f84a21f85921fa483g12/1f8482fffffffffeca1f8f8abf85829fad9fffffff1f94825",
  "fffe61f868fff8efafff4cf9f8ceeffeee6ff8ff0f3a22af380f0ffa002fffffff18402f3a222f19715fff",
  "fffff8ff0f19502f98899fffffff18f20f5ff64fd8889ff8400f5f44ff18024ffffff5f8cf0519511dbccd",
  "851fd13ffffff51ac08ffffff518404dffee85f8f10718501db8c98ffffff718580f7ff66578401f1f400f",
  "5f44f73a626ddccecffffff55c44657d557g12/55c4f6d5c446f5c446fffece5fcf4675c546g12/55c446d",
  "dff66fffffff7f777f5f75f77c4e655c5661f9df11191f1379151d1b5fbffffff19915111915f119d55ddf",
  "fdd1f9f513fb37399f9f9ffffffd99fd95dff751591f1f19171f5f55f519f7577f7773ffaf23fa2223fa23",
  "23fe222g12/7fa222bfafaebffafa3faf2f3fa3e6bfafbaffffff3fa2a27fff763fa223ffa622fff77f3fa",
  "626ffeeee1fc8f033a22233a23211a002g13/98f00d5f4f499fac8g12/ddccdcffffff11c00055ff649d88",
  "a9f3a226f5f54f19812f55c56cfffaf8ff8248ff8299ffa20affffffff9399ff8208ff86fcfffeecffaffa",
  "ff8308ff9a98ffffffff8248ffff6cff8209ffd39bfff64fffc66cffc76cg120/1fa8f8f1af0cf3af3951b",
  "11bfffffffdeffc11f10f51b40f9bffc83faf0931a10899a898fffffff1a00855ff7d15a019f1a018f5f4f",
  "f33fa2e75e46c9faff8fd8f88df8f99ddaf8affffff9d8f889d8fa8bd8f8c9dffcf9f8f88ffffff9f8f98f",
  "fffff9d8ff8ddffec9f9f9bfdaf88ffffff9fafacddcfecffffff93804f5fc45f1fa06fffffff11806f118",
  "04f998ccf99ffcf1f8f6f31814f99f8ffffffff11804f75ff6f15844ff1f04ffff44ff1806fffffff"]

/-- Packed bitset 23 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask23 : Nat := sunMask% [
  "ff88f5f3aa26f38a15f3ab26fffffff18804ff8805f3fe26ffffffff8f06f18904fbbabefffffff18804f5",
  "ff64f5a805f18804f5fc4fff8825f5cc641ffff811f22913f21911f20affffff11f20a33f22a11f61c99ff",
  "c8ffffff31f31999fa99g12/55ff6c15f209f1f208f5f75f11f22c55f66cg122/99f39f9f99ffffff99b99",
  "bffffff119313119111119515ffffff1f9f11ffffffbbbbbbffffff119311f7ff77159f11f19113f5f55f1",
  "19f3555d5751f99f11f8000138f101fa012ffffff118000f1b111998c8c9ffac8ffffff31f100998898fff",
  "fff11800f55ff641f8001f1800ff5f44f118224ffffff9ff8f899f88813f01f11f002ffffff11f00211f0f",
  "011ff04bbfafaffffff31f10099f898ffffff33ff3255ff6415f201f3ff22f5f64f11f02477f6669f88f8f",
  "989889b88f899b8aaffffff9f888f9f888899fc8cffffff9f8f8fb98988bbaabag12/ddffec9d8a89fffff",
  "ffdfccf9988bcddccfcff88f0118800f3ff1011a9f2g12/1188011f8c0f99fac81f9f133f99ff9988b8fff",
  "fff11881055fff49f8889ff88f0f5fc4f1f88f455cc649f8ef8999f9bbbbfbf99ae8affffff99ae88ddcfc",
  "e998e8c99fec89f8f88bbafaa998e98fffffff9ae88ddffec9d9ff9fdfffdfdfecf998eaeddceec9f88ff9",
  "9898f9b889f99b88fffffff99888fddcccf998cafffffffffafafb9999fdfdddfffffff9988ffddffeffff",
  "ffff9f88ffdfccf9988bfddccef3ffaf233b3f233a33233a222ffffffbfaaaaffffff33af26fffeee3faf2",
  "233f322bbaabaffffffbbbaaa77ff66f7a223ffeeeef7f66f33a22677f6661f88f05fd4543fa2721fa252f",
  "fffff1f80501f82503fa6769ffad81fbf503f8f509f88d8ffffff1f80505fff7f1ff051ffa272fff4ff5ff",
  "4745fc4741f8ef21f84a21f85921fa483g12/1f8482fffffffffeca1f8f823f85829fad9fffffff1f94825",
  "fffe61f868fff8efafff4cf9f8caeffe6e6ff8ff0f3a222f380f0ffa002fffffff18002f3a222f19715fff",
  "fffff8ff0f19102f98899fffffff18f20f5ff64fd8889ff8000f5f44ff18024ffffff5f8cf0519511db8c9",
  "851f513ffffff51a400ffffff518404d9fee85f8f10718501d98c98ffffff518500f7ff66558401f1f400f",
  "5f44f73a626ddccecffffff55c44657d557g12/55c4f655c446f5c446fdfece5fcf4675c546g12/55c4465",
  "5ff66fffffff7f777f5f75f55c46655c5661f99f11191f113915111b1f3ffffff11915111915f119555ddf",
  "fdd1f9f513fb37399f9f9ffffff999fd955ff751591f1f19171f5f55f119f7577f7773ffaf23fa2223fa23",
  "23fa222g12/3fa222bfafaebffafa3faf2f3fa322bfafbaffffff3fa2227fff763fa223ffa222fff77f3fa",
  "226ffeeee1f88f033a22233a23211a002g13/18f0055f4f499fac8g12/ddccdcffffff11800055ff649d88",
  "a9f3a222f5f54f11812f55c564fffaf8ff8208ff8219ffa20affffffff9319ff8208ff86fcfffeecffaffa",
  "ff8308ff9a98ffffffff8208ffff6cff8209ff931bfff64fffc66cffc76cg120/1fa8f8f1af08f3af3911b",
  "11bffffffddeffc11f10f11b40f99ffc81faf0931a10899a898fffffff1a00855ff7d15a019f1a018f5f4f",
  "f33f22e55e46c9f8ff8fd8f889f8f999daf8affffff9d8f889d8fa89d8f8c9dffcf9f8f88ffffff9f8f98f",
  "fffff9d8ff8ddffec9d9f9bfdaf88fdffff9fafacddcfecffffff11804f5fc45f1fa06fffffff11806f118",
  "04f998ccf99ffcf1f8f6f31814f99f8ffffffff11804f55ff6f15804ff1f04ffff44ff1806fffffff"]

/-- Packed bitset 24 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask24 : Nat := sunMask% [
  "g13/7db3g16/aafffefbg15/afag20/7ff7ffffffff5ac6fff8cag10/c3fffee6g14/bf3bg16/eeebfffbf",
  "fff6ffbbffeeg39/6effbfbbg13/7ff6eg155/77d5dff5f5f5f5ffffffdfdff5g18/75d777ffffff7g17/5",
  "fff7dg18/33ff3g17/2ff1ff3ffdffffbg29/71bf3g11/6ffbafafffffff39g22/b7fbbg14/5fbb3f5fff5",
  "f5fff4bffafag37/df6effbfffbfffffff9fabffff7g14/dfddfdg18/dfeffdg12/dfffeg33/cefdg18/df",
  "ecg15/bff33g19/bff77fffffffbffffbfbf3g19/bbbf33ffffffffbffbffbffbg12/7fff7g13/bg22/9df",
  "fffefffefc9ffff99ffffag23/bg17/dffffff9ffeffdffeg14/9bffbg16/efffdcfffffecg10/eg22/9d9",
  "g17/cffffffff9ffdbfdfceg14/33ff33g15/bbafffffff7fff6fffffeffef32g18/bbfbfbfffffff7eef3",
  "ffeeffffffffbffabeg18/bff7f3g17/0bffff0fff7fffffffcbfbff1g18/3fbff3ffffff7ffff1ffaffbg",
  "12/7fe7g14/dff7g22/dff7g11/edfeffeg18/5ff7f7g14/deg16/eeeg14/3f1f5g13/dfffef3fff3f5f7f",
  "5ffffffff8ff0g19/19g12/df9ffcdfdfffffff7f3g281/b7fb3fffff7fff7ffffffbffff3g30/7fb7f3fb",
  "bbg152/33f333g33/ae9g24/77d777ffffffffaeebffbbbg13/7fcf6g15/dfbdg16/b9ffdf79ffe6fefffe",
  "eefffffag20/9g11/c66dffffbg10/77cffc76g156/efffffffff7g10/ag23/b33fffffff7faffbfffafbg",
  "12/7ff6g14/dg18/dffaffdcfbffdefff9dffefdfcfeg19/9dg12/bfffffafag31/7fd57g14/5fb7fb7g10",
  "/bdffffffdf7g19/35d17fffffff77b77ffff9g11/1ffffffff"]

/-- Packed bitset 25 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask25 : Nat := sunMask% [
  "g15/bbg17/afffffbg15/efbg32/dffefffefag10/dbfffefeg16/bbg17/efffffbffff6ffffffeg40/7ff",
  "fbfbg177/5g41/5g53/3g20/eff3g41/3g14/effbefeffffffffbg26/bg14/dffbffffffffdfffffffffeg",
  "43/bg11/9ffbg140/bffbbg19/bg20/bg23/bbg71/bfffffefffefffffffbfffffag23/bg33/eg35/effff",
  "efffffecg35/dg17/eg11/dffffeeg15/3g19/bfag20/effag19/bfbfbfffffff7feffffeeg35/7fbg27/7",
  "g13/bg23/bg14/effbg14/e7g55/effeg76/3f3g15/dfffef3fffff5f7g10/effeg19/3g13/dfffffdg293",
  "/bfff3fffff7g53/bfbg153/7f7g63/7f7g17/bbg35/bg17/bbfffffffff7ffffffeefffffeg33/7efffff",
  "bg16/7g157/efffffffff7g35/3g17/afbg15/6g33/dffaffdffbffdffffffffefffeg41/efag34/5g15/5",
  "fbfff7g43/9fffffffff7g19/bffffffff"]

/-- Packed bitset 26 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask26 : Nat := sunMask% [
  "g15/bbg17/efffffbg53/efffffag11/bfffffeg16/bbg16/eefbfffbffffffffbffeg46/bg17/eeg254/b",
  "g20/effbg59/bffefffffffbbg25/bbg14/dfbfffdfffdg51/eeffbg11/9fbbg100/eg23/eg18/bbg36/bf",
  "ffbg226/dg62/bffdbg20/bffbg16/bfag22/bag33/efffffeffffffffbg52/9g11/dfffffdg35/dfffffb",
  "g30/dg46/eg77/dg13/dfffffffffbfdfffdg11/9g33/dfdg297/bffbbg16/bg42/bfbg276/bdg23/9fffe",
  "fefffeeefffffag33/eedffffbg12/dffffeg220/afbg15/eg14/dg18/dg11/dg10/dg80/dg15/dffffbg7",
  "4/bffffffff"]

/-- Packed bitset 27 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask27 : Nat := sunMask% [
  "g15/bbg16/aafffffbg15/afbg39/afag10/cbfffefeg14/bfbbg17/eeffffbg11/eeg43/bffbg272/bffb",
  "g17/eff9ffbffdg35/9ffbg14/bafag35/bg14/dffbbfffffffdfffeg49/bfffbfffffff9ffbg140/bffbb",
  "g19/bg18/bfbg21/bfbbg14/bffbg151/bg30/ecg10/eg24/dg17/cg11/dffffeeg15/bg19/bfag17/effe",
  "ffag19/bfbfbg14/eeg11/efeg23/bg17/eg17/effbffbg20/bffbg14/affbg71/effeffeg73/bf9g15/df",
  "ffffbfffffdg12/affeg19/9bg17/edg297/bg59/bbbg153/bfbbbg33/aebg44/bbbg15/efeg17/bg27/ee",
  "fffffeeeg46/bg12/effefeg177/bg24/bg17/afbg15/eg33/dffaffdfffffdffffffffefffeg41/afag34",
  "/dg15/dg49/bg29/9ffffffff"]

/-- Packed bitset 28 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask28 : Nat := sunMask% [
  "g15/bbg16/abfffffbg15/afbg33/afffffaeg12/bfffeg16/bfbbg16/eg19/eg43/bfbg17/eg255/bg29/",
  "dg53/bag10/9g22/bffbbg14/dfbbg62/bfffbg111/eg23/eg18/bbg36/bfbfbg33/bffbffbg153/bbffbg",
  "16/eg10/ecg10/eg42/effffffffbffdbfffeeg14/bbffbbg15/bbg12/efffffeffffbag33/efbfffeffff",
  "ffffbffafeg23/bg23/bg11/eg41/bffaffbg71/efffffeg39/eg17/eg17/dg15/dg11/dg12/affbg33/df",
  "bffeg12/bg284/bg17/bg37/bfffffbg192/bg40/aeffffbbbg15/eg19/bg24/bffeefefffefeg38/eefff",
  "fffbg12/effeg179/ag35/effffffafbg15/eg14/dg18/dffbffffffffdg10/dfeg35/bg42/dg15/dffffb",
  "g55/bg18/bffffffff"]

/-- Packed bitset 29 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask29 : Nat := sunMask% [
  "g13/bfbbg16/8afffefag15/efbffffffffbbg23/afeffffag12/bfffedefbg12/bfbbfbbfffefffffffff",
  "efeg13/bfffeg12/bbfabg22/efffffag17/efeg123/bg14/bbbbbbg34/bbffffffbbbbbbg36/bg11/bg12",
  "/bffffbfbg13/effffffffdefffffffeg13/bfbg23/affffbffeffffffff9g22/bffbbfbbfbbg10/bbbfff",
  "ffbg52/effbfffbfffffffbffbg10/8fdg11/dbbbaabfffffffffafffffffbg24/bbbabbg21/ef9g13/dff",
  "fdfffefffffdf9g10/b9ffbffbg12/dffffdfffdffffffff9fffbfffffffbfbdbdg180/bbffbfbfffaffff",
  "ffffdffefffefefffeg11/eg51/bfffbfffefefbffffefffffffbffbbbbffeeg10/aag10/eeg10/bag11/e",
  "g36/bg14/dfcg14/bffbg17/8g11/cfffffcffffffffbdg31/bg17/eg52/effffffeg39/eg17/eeeg15/df",
  "dffbaabfffffffdfdbbffffabfdfffdffffffffeff9fffffffdbabdg21/ce9fffeabfffffffff9bg19/dff",
  "dfdg12/ddfceeg15/eecdffffdfffffffffcfcg27/eeg159/bg15/9ffffffffdfdfffffd9ffffdffffffbb",
  "f9fbg18/dfbdf9fffbg23/efeg14/eeeeg22/eefffeg19/eg27/eeg15/efeffff8g14/bbfaag15/efaffff",
  "ffffbfbeg39/aeeffffbbffffffffbf9ffffedeffffef8g10/bdffbffbg16/e8ffeefefffeeefffffaffff",
  "ffffbfbag20/aee9ffffbg12/dffefeg124/eg16/bbbbg21/eefffffffbfefbbffffffbfbabg21/affbfff",
  "afbg15/eef9g11/dfffffffefbfffffffddffbffffffffdefffffffffdfeg78/dffffbbfffffffff9ffffb",
  "ffffffdfffffbffffbfefffffffffbff9g22/adfffbg13/bffffffff"]

/-- Packed bitset 30 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask30 : Nat := sunMask% [
  "g15/bg17/dffffffbg53/eg17/bfffffeg16/bbg16/eg15/bg43/efffffag357/bffeffffffffbg22/bffb",
  "bg16/bg60/effbg11/bffbg100/eg23/eg18/bbg234/bfffbg91/bfffbg23/bbg17/ag10/eeg11/eg48/bg",
  "52/9g11/dfffffdg41/bg70/effffffeg39/eg17/eeg18/dg13/dfffffffffbfdfffdg11/dg35/9fffffbf",
  "ffffffffbg284/bg58/bg70/eefffeg47/eg18/eg137/bdg23/9fffefefffeeefffffeg33/eedffffbg12/",
  "dffffeg216/bfffafbg15/eg14/dg18/dg11/dg10/dg80/dg15/dffffbffffffdg67/bffffffff"]

/-- Packed bitset 31 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask31 : Nat := sunMask% [
  "g13/bfbg17/8bfffffbg17/bg33/bffffffeg12/bffffdg15/bfbbg16/eg15/bfffeg39/efffffbg273/bg",
  "29/deg52/bg11/9g22/bffbbg16/bbg118/afffffffbg51/efbg21/eg18/bbg36/bfffbg193/bbffbg27/e",
  "g11/eg51/bfffbfffeg16/bffbbg16/bg12/eg10/bag48/bg52/8g11/cfffffdg41/bg77/eg39/eg17/eg1",
  "7/dfdg13/dfdfffffffbfdg12/effdg33/df9fffffbfffffffffbg284/bg10/dfffffd9g35/dfbff9g71/e",
  "g68/eg52/bfbg41/efffffbbg16/dg18/bdg23/8ffeefefffefeg38/aef9ffffbg12/dffeg179/eg35/aff",
  "bfffefbg15/eg14/dg18/dg11/defffffffffdfeg78/dg15/9ffffbffffffdfffffbffffbg37/bdfffbg13",
  "/bffffffff"]

/-- Packed bitset 32 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask32 : Nat := sunMask% [
  "g33/9ffffffbg26/bg24/bffffffbg12/bffffdffbg17/bbg46/bbg31/bg260/bg17/bfbg22/dg22/bg25/",
  "bffffbg11/9g28/bbfbbg10/bg89/9fdg13/bbbbbfffffffffbg61/9g13/dfffdfffffffffdf9g14/bffbg",
  "21/dg24/bdg186/bfffbffffffffdg76/bfffbfffffffbg17/bbg88/bg14/dfdg14/bffbg17/9g11/dffff",
  "fdfffffffffdg31/bg158/bbbbfffffffdg11/dg15/dfffffffdfbfdg23/9g15/bbg60/dfffffdffffffff",
  "fdfdg204/9ffffffffdffffffffdg11/bbf9fbg18/dffff9fffbg265/9g35/9g28/bbg20/bff9ffffbg12/",
  "dg146/bbbbg42/bffbbg21/bffbfffffbg18/9g30/dg11/dg10/dg85/bbfffffffff9ffffbffffffdg22/b",
  "ff9g22/bdfffbg13/bffffffff"]

/-- Packed bitset 33 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask33 : Nat := sunMask% [
  "g14/ebbffbabbefffffffbf8bffff9bffbfebeffffffffbfbef9a9fefbbg10/dfcfeffffffffeafffbaabf",
  "fffeffffacbfffefff9g11/dbfbbfbbfbbffffffffbffbfffffffd9ffbf9g11/b9fbbf99fbbg20/dfbfffb",
  "fbbffdffffddffffdg127/bbfbg12/bbbbbbfffffffffbbfffffffbbbfbg11/bbffffffbbbbbbg20/bffbf",
  "fbfbbffffffbbg10/dffffbffffffdbefbbbfffbg14/dffff99efbe9ffffaffffffbffffe9dfffbffffffd",
  "dg10/9ffffbfbefbffdfffff9efbeffffffbff8faffffff9ff9bfbffabafffffffff9bfdffdff9fffbeg12",
  "/bff9fa9ff9bg29/bbfffeffdfffbeffffffbfbafaffffffbbfbffbbbbbbfffffffffabfbffbbfbbfebeff",
  "ffffffbfffffffffbbbbbbg21/efbg13/bbbbffffeffffaefefffffffbffbbg27/dfffffafaffbfbfbfb9f",
  "fbfb9bbffffffffeffeffffffbfa8fbffabfbfffcffbfe8feffecg122/dfa8ffffffff9bffbfbfbabg14/d",
  "fdffb9ecg10/afbfb9fdbfdffdfffffffffdecg15/bfaffffffff9ff8bfdfecffbffafeffffffbbebbbbbf",
  "abefffffffffbbfffffffbbafbefffefeffafbabbfbbabbfbbg21/beffffeefffffeffbffafeffffffbfad",
  "faffffffbfeffbffaffag12/bffffabfffffbffffeffbffebfaffabfbdg10/edfeffffffbffffbffaffbff",
  "fdg11/dffdfeefeg45/efeffeffeffedfedffdffffffffdffdg10/eeffffeefffffcffffecfeffeeffffaf",
  "faffffffffedffffaabafffffff9fdfffffbbff9bfbfffffffffaffafdbdbaf9b9fbfffffffdeffeffffff",
  "fdb8fbffeefffdfcg146/dffdg15/dfcffddfdfffdecfffffeffffeffffdedg14/dfeg29/edffdffdffffb",
  "ffbg13/bbffbg12/9dffff9dffffdfffffffbffbffffff99fffbg18/ddbffffbbfffffffffdfbg143/efff",
  "ffeeg26/9bfafbg26/eeffffffffbfaafbffabbffdfdffffffffdfedfffffafaffffffffebbbffaabag15/",
  "bbaffaefefffefeffffffffabbbffbbbbffffffffeg11/eefffffbbbfffeffffeefeffeg123/bfaafbg13/",
  "bbbg14/bffbfffbbeffbbfffbffafffbbebfbbbbffbfffffffffeg10/effffbfefbfffeffbbfaffffeefff",
  "feffaffffffdfeffbffafbafffffffdffbffdfffefdfffe9g10/bg18/ddeffeffffff9fbffbffafbbfffff",
  "f9fafbg21/edffbfabfffffffff9ffffbdf9fff9edffbfffffffafffb9a9ffb9f9fffffffffdg10/bdadff",
  "fbg11/9a9ffffffff"]

/-- Packed bitset 34 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask34 : Nat := sunMask% [
  "g15/bbfffafbg10/abfffffbffffeg10/bfbfffffffffbg24/effffafbffffefffffcbfffeg16/bfbbfbbf",
  "bbffffffffbffbg31/bbffbg26/bffbg157/bbbbbbfffffffffbbg23/bbffffffbbbbbbg61/bffbfbfffbg",
  "20/dfffeg18/bffffbfffffffdg17/bffbffdg154/bbbbbbg16/bg15/bfffffffffbbbbbbg21/eg15/bfbb",
  "ffffeg15/bffbbg38/bfbfffffffbfbfbg22/effffaffbfffeg10/eeg134/dbffffbg24/decg20/dffdfff",
  "ffffffdfdg17/effffffff9ffdffdfecg15/bffbfbbfbbefffffffffbbg21/afbag33/effffeefffffeffb",
  "ffefeg23/bffaffag17/bg14/bfffffffffbfbg29/affbg74/effeffffffdffdg11/dg17/efffffcfffffc",
  "feffeeg17/dg15/dffffffffbg15/affaffffffffb9fbfffffffdg13/dffffeffffdfdg273/bbffbg42/bb",
  "fffbg25/bbg161/eeg71/effffabbffffdg10/eg18/bbfffaffag16/baffeeg22/bbbbg21/efffffbbffff",
  "efffffffeffeg143/bbg34/bg11/bffbg29/bg30/dfffffffafbffffffffdffbffffffffdg34/dg19/afbg",
  "39/bbfffffffffdg24/bfffffffffbff9fffffffffdg31/9ffffffff"]

/-- Packed bitset 35 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask35 : Nat := sunMask% [
  "g15/bbg16/8bfffffbg15/bfbffffffffbbg23/effffbaag12/bfffeg16/bfbbfbbfbbg11/bg13/bg17/bb",
  "ffbg26/bfbbg157/bbbbbbfffffffffbbg23/bbffffffbbbbbbg23/bg12/bg24/bffbfbfffbg20/defffbg",
  "17/bg30/beg10/9ffbg19/9ffdbfbffeg11/dbg103/bbbbbbg12/bg29/bbbbbbg21/efbg21/eg18/bbg38/",
  "bfbfffffffbfbfbg27/bffbg150/9bffbfbfffbg21/ecg23/dg29/effffffff9ffdbfdfeeg14/bbffbbbbf",
  "abefffffffffbbfffffffffeffefffefeffbfbag32/beffffeeffffffffbffafeg23/bffaffag17/ag11/e",
  "fffffeffffffffbdg25/bffaffbg71/efffffefffffffffdg29/eg11/dfffffeg17/dg15/dfdffffffbffd",
  "g12/bffeffffffffb9fbg21/dfbffeg297/bg11/dg17/bbfffbg18/dg170/eg27/bfbg40/beffffbbbg16/",
  "dg18/bfffbffbg17/affeefefffefeg14/bfbbg20/eeffffffbg10/efeffeg143/bbg34/bfffffffffbfbf",
  "fbg20/effffffefbg14/eeg14/dfffffffeg10/dg11/dffff9g86/dffffbbfffffffff9ffffbg11/bfffff",
  "ffbfffffffffbff9g21/dbdfffbg13/9ffffffff"]

/-- Packed bitset 36 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask36 : Nat := sunMask% [
  "g15/bbffbbfbg16/9bffbg12/bfbffdfffffbbg12/dg15/bbg12/dbg20/bfbffbbfbg21/9g23/dg29/bg11",
  "/dg148/bbbbbbg18/bbbg14/bffffffbbbbbbg26/bfbbfffffffbg23/bffbbbfffbg19/99g22/9dfffbfff",
  "fffddg17/bffbg151/bbfbffbbbbbbg15/bbfbbg12/bfffffffffbbbbbbg37/bfbbg63/bfbfffffffbfbbb",
  "g27/bbg152/9bffbfbffbbg16/dfff9fdg15/dfdffdffdfffffffffdg17/bg10/bfffbfdg17/bfffbfbbfb",
  "bg19/bbbg11/bfbbg72/bffffbffbffbg18/bg13/bfffffffffbfbg29/bffbg81/dfffffdg41/dg23/dg23",
  "/bbg15/bffbfffdffffb9fbfffffffdg238/dg35/dg24/bbffbg13/dffff9g23/99fffbg25/bbfffffffff",
  "dg229/bbbg13/dffdg17/bbbffbfbg16/bbbffbg23/bbbbg27/bbbg157/bbg23/bg11/bg10/bbffbg25/bf",
  "ffbfffffffbfbg25/bffbg38/bg18/dg19/bfffffffff9g26/dffffbbg15/df9g16/bffffdfdfff9f9ffff",
  "fffffdg17/bg11/9f9ffffffff"]

/-- Packed bitset 37 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask37 : Nat := sunMask% [
  "g33/9bffff9bffffeg10/bfbef9effefbbg23/eefffbaag10/efbg25/bbg23/dg17/9fffffdg29/bfbg142",
  "/bffbg12/bbbbbbfffffffffbbg24/bffffffbbbbbbg28/bbffffffbbg28/bfffbg19/ddeg21/9dg29/beg",
  "10/9efbg12/eg17/eg10/bfdg28/effffbg42/effffffffbffag12/bbbbbbg12/bffbg16/bfffffffffbbb",
  "bbbg37/bfbbfffffffffag53/bfbfffffffbfbbbg27/abffffffffbfeaffffeeg124/ag15/bfbfbg16/dff",
  "fdecg10/bfbff9ffffdffdg38/bffbbfdfeefffffffeg12/bbfabefffffffffbbfffffffffeg11/bfbbfff",
  "fffbfffbg22/effffeeg11/efeffffffffaffag14/affag17/bg14/bffeffaffeffbg29/affbg83/eg27/e",
  "fffffeg17/eg22/abfafffffff9fdfffffbbg15/bffeffbffaf9b9fbg21/dffffeg280/bg22/dg23/9bfff",
  "bg18/dffffffbg241/bbg16/dfffffffag35/bffeeg16/affbffbfbbg20/effffffbbbg14/eg125/affbg1",
  "4/bbg17/bfffffeg16/efffffbg23/effffffefbg14/eefffffffag14/eg10/dg11/dg54/effbg38/abfff",
  "ffffff9g11/dedg10/bfffffaffffff9g21/dedfffbg11/9e9ffffffff"]

/-- Packed bitset 38 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask38 : Nat := sunMask% [
  "ffag30/99ffff8bffffefeg10/9ef9efdefbbffeg13/dfffeffaefffbaafeg10/bfffedff9g17/99g10/df",
  "fbfffffffffdffffdg12/bfffbb9fbfbg12/ddfffffffffbfbfbg14/dg127/bbg14/bbbbbbg30/bfffbbff",
  "ffffbbbbbbg25/bffbbffffffbbffbfffffff9fbbg14/9fbbbffffffff9fabffffffffdefff9g12/9ffffb",
  "9bbg14/ddffffdfaefffbaafffffffff9ffbg10/efeg12/bffebeg10/bfbffffbg23/ag29/bg21/effffba",
  "fag12/bbbbbbfffffffffaffbffbfag23/ebbbabag17/efffefbg21/efeffacfag12/9dbbfbg21/ddfbffa",
  "fe9fff9bffffffbfb8beg12/dffffeffffffffaaffffffffdff8feffeeg122/dfb9g14/9fbf9ffffffffdf",
  "ddffffdffffedg12/bffbbfdffffdg14/dg23/9bf9bfdfefffbffffeg12/bbafbeg10/bfffffffffeffeff",
  "fffeffffbbffffffbfffbeg20/bffbffeffeffffffbffffefffffeffecfeg14/affag17/afffffffffedef",
  "ffffeffafffffbg29/aafafffffffffcfefffdfeg39/efefffffffffefffffffefffffeg23/efffefffffe",
  "feg15/efeg20/babafffffff9fdfffffabafdffdg12/effbfdaf9b9fbg20/bcfbffeefefffffffff9bg25/",
  "ddg10/ddfcdg13/dffefeffffdfffefdffffcfeg17/efffffffffefeg14/effeg138/d9g16/9fffffffffd",
  "fdfffdf9fffdfffffffbbfffbg18/dffffbg29/bg14/effeg17/affeffefffffeg14/bffag20/bfffffaff",
  "bg14/eg21/b9fb9g25/bbfbdg32/dg13/bbfffffffbbfbfffffdfffffefag35/affeefefffefeffffffffa",
  "ffaffbfbag17/effaefbffffbbfffffffffefeffeg123/9fa8fbg13/dbbdg16/9fffdfcdfffffdfffffdbf",
  "dafdfbdb9g20/dfaffbffaefbg14/ecff9feffag14/effaffffffddffff9ffffefdefdfffffffdfffdg12/",
  "eg23/bffeffag12/dfeffeg18/bfaafffffffff9ffffbff8fffdecdfbbffffbfffffffafffbff8g22/acff",
  "fbg11/9faffffffff"]

/-- Packed bitset 39 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask39 : Nat := sunMask% [
  "ffag30/9bfffffbg17/bffffffffbbg16/dffffffeffffbaag12/bfffffffbg17/bbg13/bg32/bbfbg29/b",
  "g142/bbg14/bbbbbbg34/bbffffffbbbbbbg25/bffbbffffffbg13/bg15/bfbg22/deg21/bg18/dffffffa",
  "ffffbag10/9g28/bfffbg11/bffffffbg80/bafeg12/bbbbbbfffffffffaffbg29/bbbbbbg21/efbg21/ef",
  "fffbdg41/dg12/bfffffffbfbfbg27/bg141/dff9g14/bfffbg21/edg23/dg14/dg23/bffdbfdfefffbfff",
  "feg12/bbffbeg10/bg12/efffffeffffbbg48/bffffeffffffffedfeg14/bffbg17/ag11/efffffeffffff",
  "ffbg29/affbg77/eg29/efffffffffeg17/eg22/babbfffffffdfdffffffbffdg23/dbbfbg20/bcfbffeeg",
  "11/bbg283/9g29/bbfffbg18/dg167/bbfbbg26/bfbg47/bbffffffffbfbfffffdfffffefag35/affeefef",
  "ffefeg14/bfbbg17/effaefbffffbg10/efeffeg125/eeg16/bbg23/eg22/bg23/effffffefbg14/eeff9f",
  "eg17/eg10/dg11/deg95/abfffffffff9ffffbffffffdedfffbg16/bff9g22/adfffbg11/bfbffffffff"]

/-- Packed bitset 40 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask40 : Nat := sunMask% [
  "ffbg30/9bg23/9ffffffffbbg16/dg11/bfbg12/bffffdg20/bbg46/bbfbfbg27/bg142/bg15/bbbbbbg34",
  "/bbffffffbbbbbbg25/bffbbffffffbg29/bfbg45/bg30/bg11/bg28/bfffbg11/bg87/bg15/bbbbbbffff",
  "fffffbg32/bbbbbbg50/bffbg13/dbffbg34/9bffffffffbfbg187/9fffbffffffffdfdg11/dg12/bg10/d",
  "g14/dg29/dg145/bffbg17/bg26/bg32/bg158/bbbbfffffffdg11/dffdg20/dbbfbg39/bbg25/ddg49/dg",
  "188/dg17/9fffffffffdfffffff9fffdfffffffbbfffbg18/dg34/bg62/bg32/bg143/bg35/bg26/bfbbg2",
  "8/bg159/bbg37/bffffffffbbg31/bg49/dg11/dg10/dfffdg81/bbfffffffff9g11/dfdfffbffffbg11/b",
  "ff9g23/dfffbg11/bfbffffffff"]

/-- Packed bitset 41 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask41 : Nat := sunMask% [
  "ffag30/9bffff9bffffeg12/bef9effefbbffeg17/effeffffbaag12/bg25/b9g13/bfffffffffdg22/b9f",
  "bg27/bg144/bg15/bbbbbbg35/bffffffbbbbbbg28/bbffffffbbg41/bg12/eg16/bffffbbg24/effffbeg",
  "10/bffbg12/eg12/bfffbeg10/bfbg28/eg56/bffag12/bbbbbbg12/bffbg25/ebbbbbag50/ag55/bfffff",
  "ffffbfbg27/abffffffffdffaffffeeg124/bg15/9fbfbffffffffdfdfffffdffffedg12/bffbbffffffdg",
  "14/dg26/bbfdfeg125/effeg14/bffag17/ag17/effafffffbg29/aefbfffffffffcfeg65/efffffeg23/e",
  "fffefffffeg17/eg25/efffffffdfdfffffffffdg15/efffffefdfdg23/cffffeeg278/d9g16/bg29/bbff",
  "fbg18/dg168/dg65/dg14/bg24/ag35/affeeg16/affbffbfbag17/effefffffffbbg14/eg125/affbg14/",
  "bbg17/bfffffeg16/efffffbbg22/effffffefbg14/eeffffeffag14/effafffffffdfffffffffeg56/eff",
  "bg36/bfabfffffffff9g11/decg16/afffbff8g22/ecfffbg11/9faffffffff"]

/-- Packed bitset 42 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask42 : Nat := sunMask% [
  "ffbg30/9bg23/9ff9ffdffbbg28/bfbg38/99g10/dffbfffffffffdg17/bfffbb9fbfbg170/bg15/bbbbbb",
  "g30/bffffbffffffbbbbbbg25/bffbbffffffbfffbfffffffffbg17/bbg11/bbg31/bffbg29/bg12/bg25/",
  "bfffbg11/bg87/bg15/bbbbbbg42/bbbbbbg50/bffbg13/dbbfbg34/9bffffffffbfbg28/bg158/9fffbff",
  "ffffffdfdg11/dg12/bffbffdffffdg14/dg24/bfbg148/bffbg17/bg59/bfffffffffdfffffdg153/dg11",
  "/dffdg17/dffdg116/dffffdg188/d9g16/bg17/9g11/bbfffbg18/dg34/bg35/bg26/bg32/bg37/dffdg6",
  "2/dg14/bg24/bg35/bg28/bbg28/bbg140/bffbg13/dbbg17/bfffdffdg12/bfdbfdffdbbg20/dg10/bg23",
  "/bg17/bffffffddffff9g103/bbfffffffff9g11/dfdg20/bff9g23/dfffbg11/bfbffffffff"]

/-- Packed bitset 43 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask43 : Nat := sunMask% [
  "f8ff88fa8f89f88f8ff8af8af89f89f88f8cfd9f99fccf88fffffffc9f88f8fff9ff9f98fffffffecfceg1",
  "3/aafag14/abf8fa8d9f8afd988e8f999b8f98fa8d989a8db8cfcd988bcd98fffffffffd988ecfdccecdfd",
  "daaf988fdddddg12/a9dd99g144/9f8988f8f98899b99baff98d88fb8efc89889ddb99fffffffcf988ecfd",
  "cc8899988a89f8cccffdg12/8889c9g18/8f88a88f9a88efabaa9fa99f8f8b8f8f88ccff88f98fdc88ffff",
  "ffff8988aff8c88ff8988faf88g18/8f8889g12/cf8f8g121/cdecec89bc8ce9a88f99b99bf9a98989a88f",
  "ffffff8de888fffffffff9f8ffffff89b8988be888fdfcccg12/89a889g12/cfaa8fcc8cf8ac8f89eccccd",
  "ffac8acf8f898c988cfc88f8ddfdddg12/acf8ca8e98988f8889dccfccg12/8c88f9g12/ce8a8f89f8f8f9",
  "f8f8c9f8f89df8fa89f9f989fafefff8f8bdf9fffffffffdf9f8aff8f8ffffff8bf9facdfcg14/89f8fbg1",
  "2/effaff8f8f8afdffaac88f9a98affaa88f8bbaafaefccf8b8ccf8ffffffffcff8ab8ffcb88df9afa8f8a",
  "fccfceg12/dccfcg13/ca8f9f8ef8c8f999d9cdccce9ffbca88c9c98fc8edfff9dd8cc8c8fffffffc89cca",
  "bfaea9898d88efac8ccccccg12/88a8c9g19/88a98999999eeaabab8a89a8a89f9afafbeffaaba8cc898ff",
  "fffffc8998a8f8d88898989b999fccccfcg12/888899g18/af8888cf8888cf88889fa88a9f8bf99f88ccg2",
  "0/9999aff8ccffb9988f88a8cfccdcg12/8ffa89g12/cf8a8ff98988f89b8af889f8feefeef8cf89ff998c",
  "fc8989g13/d9bf9fff9cafc99f9fb898afccfcdg13/88d89g13/a8b8fdffddd9ff999dff9999ff99b9fffb",
  "f9ff9bdfff9b99ff999fffffffffd99fffbff9ff9999ffd99fffddg13/bffbbbg12/dfff9fccefcccffecf",
  "ccceccdceeceffffffccceecfcceccdecfccg13/cfeecccdedccececcccceccg12/cddecdg12/cececffff",
  "fff999999fbbfbb99bf9bfddfdd99999dfddddd9dd999g12/b9f9d999b9b9ffffffdffdddg12/999999g13",
  "/bbbbfcfccfccfccfecffcfcdfeeffcfcffdefeefeffccfecfdcfeffffffffcdfceffdfceffeffcfccfccf",
  "ccg14/dffdfdg12/cfcfff8c98f88e9ac8ecb8c89cf8de8c9bc98cdcccfc9ff8ccfcfcfffffffcddccbff9",
  "df8c98d8ffffffccdcccg12/8c98cg13/ee9aef9888c88889cccf88c898acca8a89c98f8fccfd8acfcec8f",
  "ffffffffc89c8a8fcf8889fd88f88c8cccdccg12/9999d9g12/cf8aef88f9a8ffffffc8f8a898ffaa88f9a",
  "988f8acfcf8ac8cf8affffffffcf9ffa8fae8ffffff8af8a8fcfdecg12/99f9b9g12/eafaaff99b99f9999",
  "9f9f999fffffffbf999f9999g10/bbbfffffffd9999fdffddf99d9bfb9b9dg19/b9b99g13/b9b9f8f88888",
  "f88cfff88889fa8ff8f89c9afaaefff8cc88fc888ffffffff8f89affff88ff89cff98c8ffddddg12/8f888",
  "g13/df8a8fccfccc8898cac898ccf8b8eb8fb9c99f9cccfc98c8ccdcccfffffffc99c8a8f8c888fcfc8f98",
  "ccccdeccg12/89b8cdg12/cf9acf"]

/-- Packed bitset 44 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask44 : Nat := sunMask% [
  "f8ff88fa8f89f88f8ff8af8af89f89f88f8cfd9f99fccf88fffffffc9f88f8fff9ff9f98fffffffecfceg1",
  "3/aafag14/abf8fa8d9f8afd988e8f999b8f98fa8d989a8db8cfcd988bcd98fffffffffd988ecfdccecdfd",
  "daaf988fdddddg12/a9d999g144/9f8988f8f98899b99b8ff98988fb8efc89889ddb99fffffffcf988ecfd",
  "cc8899988a89f8cccffdg12/888989g18/8f88a88f9a88efabaa9fa99f8f8b8f8f888cff88f98fd888ffff",
  "ffff8988aff8c88ff8988faf88g18/8f8889g12/cf8f8g121/cdecec89b888c9a88f99b99bf9a98989a88f",
  "ffffff8de888fffffffff9f8ffffff89b8988ba888fdfcccg12/89a889g12/cbaa8f8c88f88c8f89cccccd",
  "ffa88a8f8f898c988cfc88f8ddfdddg12/acf8ca8e98988f8889dccfccg12/8c88f9g12/ce8a8f89f8f8f9",
  "f8f8c9f8f899f8fa89f9f989fafefff8f89df9fffffffffdf9f8aff8f8ffffff8bf9facdfcg14/89f8fbg1",
  "2/ebfaff8f8f8af9ffaac88f9a98affa888f8bbaafaefc8f8b8ccf8ffffffffcff8ab8ffcb889f9afa8f8a",
  "fccfceg12/dccfcg13/ca8f9f8af8c8f999d9cdccce9ffbca8889c98f88edfff9d98cc8c8fffffffc89c8a",
  "bfaea9898d88afac8ccccccg12/88a8c9g19/88a98999999eaaaba98a89a8a89f9afafbeffaaba8cc898ff",
  "fffffc8998a8f8d88898989b999fccccfcg12/888899g18/8f88888f8888cf88889fa88a9f8bf99f888cg2",
  "0/9999aff8c8ffb9988f88a8cfccdcg12/8ffa89g12/cf8a8ff98988f89b8af889f8feefeef88f89ff998c",
  "fc8989g13/d9bf9fff9caf899f9fb898afccfcdg13/88989g13/a8b8fdffddd9ff999dff9999ff99b9fffb",
  "f9ff9bdfff9b99ff999fffffffff999fffbff9ff9999ff999fffddg13/bffbbbg12/dffb9fccefcccffecf",
  "ccceccdceeceffffffccceecfcceccdecfccg13/cfeecccdedccececcccceccg12/cddecdg12/cececffff",
  "fff999999fbbfbb99bf9bfddfdd99999dfddddd9dd999g12/b9f9d999b9b9ffffffdffdddg12/999999g13",
  "/bbbbfcfccfccfccfecffcfcdfeeffcfcffdefeefeffccfecfdcfeffffffffcdfceffdfceffeffcfccfccf",
  "ccg14/dffdfdg12/cfcfff8c98f88e9ac8ccb8c89cb8da8c9bc98c98ccfc9ff8ccfcfcfffffffcddccbff9",
  "df8c98d8ffffffccdcccg12/8c98cg13/ce9aef9888c88889c8cf88c898a8ca8a89c98f8fccfd8acf8ec8f",
  "ffffffffc89c8a8f8f8889fd88f88c8cccdccg12/9999d9g12/cf8aef88f9a8ffffffc8f8a898ffaa88f9a",
  "988f8acfcf8a88cf8affffffffcf9ffa8fae8ffffff8af8a8fcfdecg12/99f9b9g12/eafaaff99b99f9999",
  "9f9f999fffffffbf999f9999g10/bbbfffffffd9999fdffddf9999bfb9b99g19/b9b99g13/b9b9f8f88888",
  "f888fff88889fa8ff8f8989afaaafff88888fc888ffffffff8f89affff88ff898ff9888ffddddg12/8f888",
  "g13/df8a8fccfccc8898cac898c8f8b8eb8fb9c99f98ccfc98c8ccdcccfffffffc99c8a8f8c888f8f88f98",
  "c8ccdeccg12/89b8c9g12/cf9acf"]

/-- Packed bitset 45 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask45 : Nat := sunMask% [
  "g14/efcffffffeffffeg15/cffeffffffffdg11/dg49/dg16/ddffeg20/dffcg22/ecffffeeffdefdg17/d",
  "fddg167/effffffffdfddg20/cfdcffcfdfffffffffcg62/dfffffeg13/cg13/efffefffeecfffffcfefce",
  "g20/dfdg151/efeccffffffffdefeg13/efeefeg24/efeccg20/dedcg13/dfeecg15/eeeg44/efeeeeefef",
  "fefeeffffefeg14/eeeg15/efeeg139/ddfffffcdfeffffffffdffdffcdg10/efffffdffffddfffffeffff",
  "feffeg14/cdfcg31/efeeeedfffdecdcg15/dcecfffffffffdddffffffffdcdcffcefeceecefdg14/deceg",
  "40/cffcfcg17/ddg10/cdffeffcdfcfdcg10/eeg16/dddg45/dg29/ddfffffddffffdffdffdg69/dcfeg26",
  "/ddffffffdefffddffffcdeefceg16/dddg152/ceeeg21/dfffffecg16/cfeffccdfffdfdg39/deceg20/d",
  "dfffffddg15/ddddg15/dfddg13/dg18/dfddg43/eg17/effffeffffffffefffeffffeffffffefcffeg38/",
  "cg15/eefcefdcfeffccdfeg13/ccfdfffffffffcddg20/dcffcg15/dccg31/cfeddffefffeeeeg10/dffdf",
  "ceceg14/ecfefecfdfffcffcfffcefdg15/dddg13/dfceg14/cefcfedcfffecdg11/dfdg15/cffffeffefe",
  "ffffffcefcfefeg37/eg63/dfffffddfffffdfdg39/dg17/ecffdffdffcfcfeg10/dffeffcg10/efffffff",
  "ffdffdg28/cceg15/ceeg17/cefffcffffffeffffffffdfddg14/cddfffdfccefcfcffffdcfefcfecg14/d",
  "ffcg15/decf"]

/-- Packed bitset 46 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask46 : Nat := sunMask% [
  "g14/efeffffffeffffeg15/dffeg87/ddg23/dg36/eg304/dfffffeg27/efffffffeeffffffffefceg22/d",
  "g154/dcg11/eg16/efeg27/ccg22/dcg16/eg16/efeg44/efeeefefeffffeeffffefeg14/eeeg15/efeeg1",
  "40/dg17/dfffffcg17/dfffffdfffffeg23/cg38/eefffffeg32/dg12/cfffffeeeg21/ceg45/cg17/dg10",
  "1/dg42/dfffffdg70/dg29/dffffffdfffffdffffddg22/dg178/dffffffdg22/dffffffdg41/dg170/eg1",
  "7/effffffffcffeg38/dg16/effeffffeg60/eg16/eeg156/efefffeg31/efffffffeg123/dffffffdfdg5",
  "7/edg10/cfeg16/cg23/dg28/cceg15/ceeg22/eg15/dfdg15/ddffffdfcfffdfcffffdcfffffeg15/dg19",
  "/eff"]

/-- Packed bitset 47 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask47 : Nat := sunMask% [
  "g14/efeffffffeffffeg15/cg23/dg66/ddffeg20/dffcg23/dfffffefffeg19/dfddg287/eg13/cg13/ef",
  "ffefffeedfffffefefceg22/dg151/effdcffffffffdffeg13/effeg26/effccg20/dfdcg13/dg19/efeg4",
  "4/effeeffffffefeeffffeg16/eeg166/dg17/cg11/efffffdffffddfffffeg23/cg34/efefeefffffecg3",
  "1/dfffffffffdfddffeffeeeeg20/ceg43/cfcg17/dg11/dfffefffffdfdg11/eg17/dfdg45/dg36/ddfff",
  "fdfffffdg69/dcfeg26/ddffffffdefffddffffcdefffeg17/dg153/dg24/dffffffdg21/dddfffffdg39/",
  "dfdg255/eeffeffefeg60/eg16/eeg31/cfeddffefffeeeeg10/dffdfceceg14/ecfffedfdg11/efdg16/d",
  "dg13/dfdg15/effffefefffeg31/effffeg11/eefefeg103/dfffffdffffffffdg57/edffffffffcfcfeg1",
  "3/effcg10/eg12/dg28/cfeg35/cg11/effffffffdfdg15/ddffffdfdcffdfdffffddffffffcg14/dffdg1",
  "9/"]

/-- Packed bitset 48 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask48 : Nat := sunMask% [
  "g16/effffffeg20/dg477/cg13/efffeffffecfffffefefceg22/dg151/effccg55/effdcg22/ddg13/dg1",
  "9/efeg44/effeefefeg10/eg16/eeeg159/dg23/cg22/ddfffffeffffffffeg14/cffcg31/effeeefffffe",
  "dg41/dffcfffffeeeffffdg16/ceg43/dg19/dg15/efffffeg13/eg17/dg77/ddg11/dfffffdg100/dffff",
  "ffdfffffdffffddg22/dg153/ceeeg21/dfffffecg16/cffffccffffffdg39/dfdg183/effffeffffffefc",
  "ffeg38/dg15/eefceffdfeg20/ccfdg32/dfffcg15/dccg33/effffeg22/eeeeg20/efffffeffeffffeg51",
  "/cffcfefcfffedg12/dfdg20/effffeffffffeefcfeg118/dg57/eefffffdg17/dffeffcg20/dffdg28/cc",
  "eg15/dg20/efffcg15/dfdg17/dfffdfdfefdfcfffffdfefffeg15/dg22/"]

/-- Packed bitset 49 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask49 : Nat := sunMask% [
  "g16/cffffffeg20/dg11/dg78/ddg23/dffcg28/eeffdefdg17/dfddg200/cfdeg14/dg82/cg13/effffff",
  "ffedfffffcfefceg20/dfdg154/ccg28/eg29/dcg22/dcg33/eeg45/efffeg14/eg16/eeeg165/dg14/dff",
  "cg17/dffffddfffffefffffeffeg14/dg34/effeeefffffefdg16/ddecg11/dffffffffddfdffdefeeefcg",
  "17/dfceg40/eg22/dg11/cdg22/eeg16/dddg75/ddffffffdffffdffdffdg69/dg30/dffffffdeffffdfff",
  "fcdeffceg16/ddg153/ceeeg21/dfffffecg16/cffffddffffdfdg39/dfdg28/dg35/dffdg13/dg18/dfdd",
  "g151/eefeeffefeg56/dcffcg15/decg31/cfedfffeg17/dffdfceceg15/dffffdg12/cefdg33/dg15/cef",
  "cfefefffefdg11/dfdg25/effffffcefcfefeg116/dg57/ecg26/effcg10/efffffffffdffdg28/cfeg35/",
  "eg20/dfdg17/dfffdfdeffdfdfffffdfffcg17/dffeg19/"]

/-- Packed bitset 50 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask50 : Nat := sunMask% [
  "g14/df9ffbbfbbf9dffbfffffffdffbbg13/d9f9bf9fffbff9fbbffffffffdg17/bfbg14/bbg16/bf99fbb",
  "fbfffbfbfffffffffdf99ffdf9g11/bbffffffffdg11/dfdg14/bdfd9g157/bbbbbbfffbg12/bbbffbg13/",
  "bffffffbbbbbbg26/bg37/bbbfffbfffdg15/9fdg13/bfbfffdf9fffbbg24/dfdf9bg12/dfdf9g134/bfbf",
  "fbbbbbbfbfbfbg12/bg14/bfbffffffbbbbbbg44/bbg28/dffbfffffffdf9fbg18/bdf9dbbf99bbfffffff",
  "fdfdg13/bd9bfbg15/bdg139/bbfffff9dg13/dffddg13/9fb9ffdf99ffbffffffffddfdg13/dddfdg13/d",
  "fdf9g13/dfdddfbffbfbf9f9fbg12/bdd9g10/99dfbbfbfb9bd9fbffffffdddddg13/9df9dbg34/bbbfbfb",
  "bffddfbg10/bfffddg10/9d9bbffffb9f9dbbffffffdfddg14/9f9d9bg81/ddffffdffffffffdfdfdg13/d",
  "g17/dfdg28/9fffbfffffffffbfbg13/d9bfbfff9dbff99fbfffffffddg16/dddg152/dfdfdg20/dffdfff",
  "dg16/dffffdddg27/dfdfdg13/dfdg22/bbfbbfddg12/ddf9fddg14/b9f9db99bdbbffffffdffddg13/9d9",
  "99bg13/bbbbg136/bg39/ddddg19/dddddg13/9f99dg15/9bg14/dfd9dfbbbffbfbdffbfffffffdfbdfdfd",
  "bg14/b9fdfb9d9ffbfffffffddddg13/9df9dg13/df9g15/dbfdbbbbfffbf9fdfbfffffffdfdbf9dg11/df",
  "fffb9fffbg13/dfdg14/9fffbbg13/bffbg26/bfbg17/bg10/bbfffdffdfffbffbg28/dbg32/dfbbbfbfff",
  "ffdffbg11/bdg13/dfbbbffffbbfffbfffffffffdg15/9f9fbg17/bg15/d9dfffbbfffffbfffffffffdfdd",
  "ffdddfffffffffd99fff9f9dff9fdfffffffffddfdg14/dbfdg16/bdf"]

/-- Packed bitset 51 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask51 : Nat := sunMask% [
  "g16/dfffffffffdg29/dg11/dg67/dg23/dffdg23/dg29/dfddg301/dg21/dfdg33/dg525/dg16/dg17/df",
  "fffddg29/dg78/dfffffffffdfddffffffffdg20/dg46/dg17/dg11/dfffffffffdfdg114/ddffffdg105/",
  "ddffffffdffffddfffffffffdg17/dddg152/dg24/dffdfffdg21/dddg45/dfdg43/dfdg18/dffdg32/dff",
  "dg194/ddg21/ddffdg49/dffddfffffffffdg10/dffdfdfdg16/dffffdfdg10/dffdg16/ddg13/dfdg184/",
  "dg84/dg71/dg37/dg20/dfddffdddfffffffffddffffdfddffdfdfffffffffdffdg14/dffdg19/"]

/-- Packed bitset 52 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask52 : Nat := sunMask% [
  "g14/df9ffbbfbffbdg10/dffbg14/d9f9ffdffffff9fbg27/bg34/bfbffbbfbg21/dg23/dg28/bg161/bbb",
  "bbbfffbg14/bg16/bffffffbbbbbbg26/bg37/bbbfffbfffdg15/9fdg13/bfffffdf9fffbbg28/bg13/dfd",
  "g136/bfbffbbbbbbfbg16/bg16/bffffffbbbbbbg87/bg26/bfbbbg25/bfbbg158/bffffffbdg13/dffdg1",
  "4/9fffffff99ffbffffffffdffdg55/bffbfbfbfbg28/bg39/bffbfbg36/bfbffbffddg12/bfffddg10/bf",
  "ffffffff9f9dbfffffffdfddg14/bfbffbg81/ddffffdffffffffdfdfdg33/dg28/bg13/bg15/d9ffbfffd",
  "dfff99fbfffffffddg171/dfdfdg23/dfffdg69/dfdg22/bbffbg16/df9g23/99bffbg24/bfbfbbg193/dd",
  "fdg19/dddddg13/bfbbg32/dfdbdfbbbfffffdg10/dfbdfdfdg16/dffff9d9ffbfffffffdffdg13/bffbg1",
  "4/dfdg179/bffffdffdfffbffbg29/bg32/dffbffbfffffdg14/bg14/dffbffffffbfffbfffffffffdg15/",
  "bfbfbg33/dfffffbbfffffbfffffffffdfddffdddfffffffffd9ffffdfddffdfdg50/"]

/-- Packed bitset 53 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask53 : Nat := sunMask% [
  "g16/dfffbffbfdfffbfffffffdg18/9ffbfdffffffdg29/bg34/bf9fffbfbg21/dg13/bfffffffffdg11/d",
  "g16/bdfdg159/bfbbbfffbg109/bffffbg19/dg53/dfdf9bg151/bfbfffffffffbfffbg172/dg14/dg19/b",
  "g141/bfffff9g14/dffdg17/dfffffdg28/ddg43/bfbfdf9fbg14/ddg10/b9g10/ddffffffffddffdg13/9",
  "df9fbg38/bffbfffdfbg10/bfffdg11/9dg10/dg27/9f9ddbg87/dg75/dfffbfffffffffbg16/9bfbfffff",
  "fffdg10/dg18/dg153/dg24/dffffffdg16/dg52/dfdg22/bbfbbfdg13/ddfdg18/dfdg14/dg17/9db99bg",
  "13/bfbg178/ddg20/ddffdg13/dfdfdg31/dffddffbbffffbfffbfffffffdfbdfdfdg16/dffffffdg10/df",
  "fdg13/dffdg14/dfdg15/dbfdfffffffbf9fdfbfffffffdfdffddg17/dg34/9ffffbg13/bg29/bfbg28/bb",
  "g79/bffbffffffffbg26/dffbg36/bf9fbg35/dfffbffffffbfffffffffdfddffdfdg10/b9fffdfdfffdfd",
  "g27/dbfdg16/bff"]

/-- Packed bitset 54 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask54 : Nat := sunMask% [
  "g16/9ffbbfbff9g11/dffbg15/9f9ff9ffffff9fbg27/bg34/bfdffbbfbg21/df9g11/bfffffffffdg11/d",
  "fdg14/bg161/bbbbbbfffbg14/bffbg20/bbbbbbg26/bg43/bg19/bg15/bfbfffffbg33/bg152/bfbffbbb",
  "bbbfbfffbg12/bg23/bbbbbbg45/bg63/df9ffff99bg11/dg15/bbg158/bbfffff9g14/dffdg14/9fbbfff",
  "fb9ffbffffffffdffdg31/dg23/bffbfbfbfbfbg12/bffbg10/bbffbbfbfbg30/bffbfbg36/bfbfbbfffdg",
  "12/bfffdg11/9d9fffffffbf9fbbfffffffffdg14/bfbfbbg81/dfffffdffffffffdfffdg31/dfdg28/dff",
  "fbfffffffffbg16/dffffffbfbff9bfffffffffdg200/dfffdg69/dfdg22/bbfbbfdg14/df9g17/bbffffb",
  "bbffbg24/bfbfbbg13/bg180/dddg19/ddfddg15/bbg17/bg14/dffbffbbbffffbfffbfffffffdfbdfdfdb",
  "g15/9fffbbf9g10/dffdg13/bffbg14/dfdg184/dg74/bbbfbffffffffbg12/dg13/dfbbffffffbfffbg25",
  "/bfbfbg34/dffffbbfffffbfffffffffdfddffdddg10/99fff9f9fff9fdg28/bg21/"]

/-- Packed bitset 55 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask55 : Nat := sunMask% [
  "g13/8bfcffffffag10/cefdfffdfcdg11/9ff9fffffbfffffbg10/dg15/bg34/9f9f9fbfbg15/dfffffdfd",
  "g11/9f9g19/dg17/dfdf9g149/af8f9aaf9f9bbfff9bffcffeeg25/cfdg11/dfffdg46/affeffffbbfbfff",
  "fbfbffbbfffffffffbffdcffcg10/abfbbffbfacfffbbefefdcg20/9999g149/cfbebcffffffffbfbb9fff",
  "fcg39/efcg21/ef89g25/dfffbfdecddg10/b9fcfedefffffffdfdg15/cf9fafefabffffdfdffefdg14/ce",
  "cf9g25/bfdf9fbfff9fffdfffffdfdg11/dg18/bffdfbfffffffffdg23/dfbg25/dg11/9fffab9ffbbg10/",
  "dg18/bbffffbd9fffbfffffeffffeg14/dffcg28/9fdefeeeefffbfabdfbf9fffeefffffffdfecg10/b9fd",
  "bffbfbdcf8fbdefeecdcefcg14/dfcedg26/ddfdfffffffffcfffffdfdg14/dg11/cdffffffffcg13/eg17",
  "/ddfdg32/b9f9fffbbbg10/dg21/99f9fffbfffff9fbffddfdg21/bbg26/efbfag13/dffb9fffffffdb9fd",
  "g14/9bf9fffdfffff9ffffefeg20/ccda9g150/cceefdfcfefefffffffcfefefdfffdfecg16/cfffeccfff",
  "fdedefcg19/ddg15/dfdfffffffffbfd9f9ffbfbbfbffbbfdfffdg30/bdfbfffbfbbfffffffdg18/db999g",
  "13/bfbg129/edffceefeeefcfcfefffffffdfecefdfffdccfdg10/ddfdfffdfffdfdffffffffdcffcg14/e",
  "decg25/aac9fcdfedeffaffefbbfff9ffffcefdfbdfceceg15/dfffbcfffffcffcfffcefcg33/dbg14/caf",
  "8effcfffab9f9fdfcfeeefdf9g20/bffbffffffffcefcfcfeffeg44/bf9f9fbf9bg10/bbfffffdg21/b9g1",
  "2/bbffffddg37/bfbg16/afaafffcg11/eefffbdfdcfccg10/dff9bffffacfffbg27/88ag15/dbffffffff",
  "fcfcfef9beccfcfcebbff9f9fffecffdfdddg14/bbf9bcf9faf8fcfffffdccfcffdg14/dbfedg18/"]

/-- Packed bitset 56 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask56 : Nat := sunMask% [
  "g13/cffcffffffeg13/dffffffdg11/dg364/cfdg11/dfffdg46/eg35/cg13/effffffffecfffffefefdeg",
  "173/effefcg57/efcg21/efdg33/eg46/efffefefeg10/eg16/eeeg29/dg11/dg41/dg35/dg86/dg10/eff",
  "ffeg17/cg28/dffeffeeefffffeg21/cg23/cfffffeeeffffcg16/ceg63/dg21/eg13/eg17/dg36/dg40/d",
  "g12/dfffffdg55/eg44/dffffffdfffffdffffeg23/dg153/cceeg21/dfffffecg16/cffffccffffdedeg3",
  "8/dfdg250/edfffeefeeffdfeg15/dffffccfdg32/dcffcg14/edeg26/eeffffffeffffeg22/eeeeg20/ef",
  "ffffeffefffeeg51/cffcfffcfffeg13/dfdg32/cefcfefeg116/dg57/efeffffdg17/dffefccg20/dg31/",
  "cceg15/dg10/cfcfefffffefcfcg15/dfdg21/cfdfefcfcfffffdfefcg17/dg22/"]

/-- Packed bitset 57 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask57 : Nat := sunMask% [
  "g16/dg20/dfffdfddg11/dffdg75/dfdg19/dfffffdfdg33/dg17/dfdfdg157/dfdfffffdg33/dfdg11/df",
  "ffdg82/dg23/dfffffffffddg20/dfddg149/dg64/dg23/ddg298/dg25/dg62/dfdg13/dfffdg12/dffdg1",
  "1/dffffffffddfdffdffffdfdffdg14/dfdfdg45/dfdg14/dg11/ddg40/ddfdg33/dfdg38/ddfdffffffff",
  "fdfffffdfdg67/dfffdg26/dffdg38/dffdg151/dfffdg19/dfffdffdg16/dg10/dfdffdg20/dg15/dfdg2",
  "62/dg36/ddfdg38/dfdg154/dfffdfffffdfdfdfffffffdfdg32/dffdfdg51/dfdg64/ddg63/dg19/dfffd",
  "g10/dffdg38/ddg27/dfdg11/dg15/dfdg21/dfdfffdfdfffffdg21/dg22/"]

/-- Packed bitset 58 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask58 : Nat := sunMask% [
  "g16/9ffbbfbbfdg11/dffbdg14/9f99f9fff9ffbfbbg10/dg14/bg17/bg10/bffffdf9fdfdbbfbg15/df9f",
  "ffdddg10/d9fdfdfdfdfddg10/dfdfdg12/b9ddfdg151/bffbbbbbbbbfffbbg37/bbbbbbg54/bffffffffb",
  "ffffffbffffbbg28/bbfbffbffbffbg26/bffbbg145/bfbffffbfbffbbbbbbfbffbbg36/bbbbbbg55/dbg1",
  "9/bg32/df9ffffbbbffffdfffdffdg14/db9g17/bfffffffff9fff9f9fff9bffbg17/bfdg15/bfbbffbf9f",
  "fffffdfffffdg17/9ffbfbg15/bfffffffffdffffffff9bbbfffbf9g14/9ffdg14/9bbbfffbb9ffbbffffd",
  "g19/ddg16/dbg11/b99f9ffffffbffbfbfdf9f9fffffffffbddffddg10/b9ffbbfbfbfdddffdffffdddfdd",
  "dg42/9999f9ffffffbbbbbbfbfdf9fffffffffbbffddg11/999fffffffbb9fbbdfdddfdffdfdg12/999999",
  "g33/9f9g38/9999bff9ffffb9fbfffdfddfffddg12/bffbbbg12/dfdg11/bbfbg13/dffb9fffffffdfbg16",
  "/9bf9fffbfbfd9bg28/dfb9g14/dbffffffffbffbg29/bg56/bffffbg31/dfffdg19/dffddffdg16/dfffd",
  "ffffffdfdfddg20/dfdg13/dfdfffffffff9999f9ffffbbbbbfbbfdfffdfffffffffddddfdg15/b9fbfdbb",
  "bbbbffffffdffffdg12/999999g13/bfbg128/dfdffdg44/ddddg36/dddfdg25/9b9ffdfff9f9fbbffffbf",
  "9f9fffffffdfbdfdfdg13/ddf9fdf9bf9g10/dfddg31/dfdg16/9f9bfbbfffbf9f9b9fffffffdf9bfddfdg",
  "14/bbfbffffffffdffdfdfdfdfdg12/9fffb9g25/9bdf9f9f9b9fffffffbfbbg27/bbbbfdfffdffbdbbfff",
  "fddg23/dg13/bfbffffffffbfbbfffff9bbbfbffffffbfbg10/dddffdg10/9fb9ffffffbfffbg10/dddg14",
  "/9d9g13/dffbfffffffff9b9fff9fbfffbbbfffffbfffffffffdfddffdfdg10/b9fff9f9fff9fdfffffddg",
  "20/9b9dg19/"]

/-- Packed bitset 59 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask59 : Nat := sunMask% [
  "g16/9fffffbbg13/dg18/9fb9fffffbffffbbg10/dg48/dfbfdfdfbfbg21/dfdg11/bfffffffffdg11/dg1",
  "7/dfdfdg157/bfbbbfffbbg97/bffffffffbffffffbffffbbg28/bbfbffbg35/bbg152/bfbfffffffffbff",
  "bbg97/dg20/bg32/df9fffffbbg11/dg14/dg149/dg11/bfffff9g14/dffdg14/dfbbfffff9g29/dg30/d9",
  "f9fffffffffbfbfdf9f9g14/ddg10/b9ffbffbfbfdfdffffffffddffdg43/bfd9f9fffffffffbfffffdf9f",
  "ffffffffbbfffdg11/999g11/bbg26/99f9g74/99f9bffbfffff9fbg27/bbbg27/bfbg13/dffb9fffffffd",
  "fbg16/9bf9fffbfbfffbg28/dfb9g151/dfffdg19/dfffdffdg16/dg36/dg15/dfdfffffffffbfd9f9ffff",
  "fffbffbbfdfffdfffffffffdddg18/b9fbfffbffbfffffffdg18/db999g13/bfbg178/ddddg38/dfdg25/b",
  "bdffdfffdfffbfffffbfff9fffffffdfbdfdfdg16/9fffbg13/dffdg33/dg16/9f9fffffffbf9f9bdfffff",
  "ffdf9bg19/bffbg36/b9g25/bfdf9g15/bg28/bbg13/bg64/bbg23/ddg13/dfb9g10/bg27/9fbg26/9f9ff",
  "fffbg11/bfffffffffdfddffdfdg10/b9fff9f9fff9fdg27/dbg21/"]

/-- Packed bitset 60 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask60 : Nat := sunMask% [
  "g16/9ffbbfbffdg11/dg18/9f9ff9ffffffbfbg11/dg43/bffffffffdffbbfbg21/dfdg11/9fffffffffdg",
  "11/dfdg14/bbg158/bbbbbbbbfffbg38/bbbbbbg54/bffffffffbffffffbg34/bbfbffbffbg32/bbg154/b",
  "ffbbbbbbg42/bbbbbbg55/dbg52/df9ffffbbbg11/dg15/bbg147/dg10/bbfffff9g14/dffdg14/9fbbfff",
  "fb9ffbg25/ddg16/dg13/99fbffffffbffbfbfdfdg16/ddg10/b9ffbbfbfbffddffffffffddfddg43/b99d",
  "fbffffffbbbfbbfffdg12/bffddg11/9dbfffffffbbffbbg25/99d9bg74/999bbff9ffffb9fbffffffdfff",
  "dg13/bffbfbg12/dfdg28/dg11/dg30/dg47/dfffffffffbg89/bffffbg58/dfffdg53/dfdg13/dfdfffff",
  "ffffb9dffbfffffffbbffbfdg14/dfdfdg15/b9ffffbbbffbffffffdg17/999fdbg13/bg250/9bdg10/bbf",
  "fffbfffbfffffffdffdfdfdg16/9fffbbfbg10/dffdg31/dfdg130/dg53/dg74/bbbfbffffffbg14/dffdg",
  "10/dfbbffffffbfffbg10/dg16/9dbg16/bfffffffff9f9g10/bffffffbfffffffffdfddffdfdg10/b9fff",
  "9f9fff9fdg27/9bfdg19/"]

/-- Packed bitset 61 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask61 : Nat := sunMask% [
  "g16/9ffbbfbffdg42/bfbg11/dg52/dffbbfbg21/dddg15/dfdfffddg10/dfdg174/bbbbbbbbfffbbg37/b",
  "bbbbbg54/bffffffffbg44/bffbffbg179/bffffffffbffbbbbbbg42/bbbbbbg55/dbg19/bg32/df9ffffb",
  "bbg11/dg14/dfdg33/dfffbbffbg38/bffbfbg12/dg38/bfffffffffdffffffff9fbbfffff9g14/dffdg16",
  "/bbffffb9g29/dg17/bg130/bbbffbffffffbbbfbg17/bg25/bbffbbg63/9fbg42/bff9ffffbbfbffffffd",
  "g35/dfdg28/dg41/ddg29/dg17/dfffffffffbffbg150/dfffdg53/dfdg13/dfdfffffffffbf9ffbfffffb",
  "bbbffbfdg14/dg19/bbffffbfbffbffffffdg36/bg250/9b9ffffffffbfbbffffffffbfffffffdffdfdfdg",
  "16/9fffbbfbg10/dffdg33/dg18/bbfbffffbfffdg32/bffbg17/dg51/dg47/dg74/bbbfbffffffbg14/df",
  "fdg20/bfffbg11/dg15/ddg17/bfffffffff9fffffdffffffbg16/dffdffdg17/9fffff9g29/dffdg19/"]

/-- Packed bitset 62 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask62 : Nat := sunMask% [
  "f1915fffffff95d11fbbb33ff99fdff5dd5f95f91ff999bfffffff91911f99bf1fb3993fffffffddd55f93",
  "fffff7f77ff3b33fffffff9f913fd191ffb991ffb999ffbbd1ffbbb3fffdd5fffdd5fffffffff991ffbff1",
  "ffb991ffb9b1fffdddfffffffffdd5ffb99ffffdf5ffbbb7g15/dd5fff9ff5f99ffdb99ff5bbbff7bf9ffd",
  "bddff5f9dff5b9bff7f99ffdb99ff5bbbff7bbfff7g11/7f99ff5bfdffffbbfffbffffff99ff7ffbfffbb3",
  "b33bffffffb3f73bbbbbbbffb3bbf7f77fbffb3bbbf33ff7f77fb3f3fbb3bb3bb3bb3bfffffffff77fb3bf",
  "3bfff77fbbb33bffffffb3bf3ff3bbffdbd13b9fd5bb93d13bbff33bfbdfbfd7d57ff7fd7f9bd9bf97f53b",
  "93d1bb93f13bb3d97bffffffdfd57fffffffd7d5ffb3f33bffffffb3df3fd3f1ff9f9f9bdf9fbb9fdf1bbf",
  "bf3bff9f9bdfdf5f9fff1b9f9f3f9fff9bffff1f9fbffbbf9f3bffffffdfdf5f9fbf1bdfdf5g15/9fffdfb",
  "ffbf3b33bb3b3bbb3f3fbbbb33bfbbfbbffffffb7fb3fbbb73fbbfb3bb3b33bffbbbbbbbb3bfffffffff77",
  "fb3bf3bf7f77ff7f77fffffffb3b33ff7f7ff95911f9d919g14/d939fd5d5g14/95f11f95911f9db11fbf9",
  "9bfffffffdfd55f959f1fd5d55fb7b37fffffff95d13fd5d5ffbbffbffffffff9d99bbffbbbffffffddddd",
  "f9ff99bb9d9ff9df99b99d99bbbfbbbbdd9bbffffffdfdddf9ddf9bddddffbbfbbbffffff99f9bffbfbffd",
  "5939f9191bf9fd19fbbb3bff991fff5d5dfdffddf99b1ffbbf3ff91919f91b19fb199bfffffffdddfdf9fd",
  "f9fd5d5dff7f7ffffffffb3f3bfd193ff9199fb9591fbd5d57fbfb33ff9919bf5d55fffffffbf913fdff55",
  "f9391fbb3b33bbf9dbbffffffdddd5fb3bf3bfdd75fbbbbbbffffffddfdfffffffff9971b99959b99d51bb",
  "fb73bf995bbffffff9dfd1b9995bf99ff1b99953fbbb73bbb9d3bffffffddddff9d9f5bfff77fbbb73bfff",
  "fff9f957ffbb7fbb9911b91919b99d99bbbb7fbg15/d5fffffff91f11b9f991b93b11bbb99bbffffffddd7",
  "5f959ffbd5d55fb3b3fbffffff91917fd5d7ff9991fb99b19bfdd55fbbb3fbf9f19bddd5ff9df91f99913f",
  "bbf33b9991fb9fb11bb999fbffffffddd57fffffffdfdd5fbbb33bffffff9d913ff999fbffffff91919bdd",
  "df5fbbbf7bffffffd5d55f95f93b9d913fb3f37b91f11b99b11bg18/d5df7fd5d55fbbbbbbg12/d5d5ffff",
  "ffffdf9fdbffff7bffffffff9fdbdfdf5fdfffdfff9fffdfff5bffff7bffbf5bffbf7bffffffdfdf5fdfdf",
  "dfffffffffbf7bffffffdf9fffdf9ffb9f9fff919fdb99dfdbbbbf7bf99ffbd5ff5fb5ff5b9f9f7fd5ff5f",
  "919f5b95bf5fb19f7bffffffdfdfff919f5bd5df5fb3bf7bffffff939f7ff3bffb939dfbd7d5ff93f5fbbb",
  "b7fbfbb5fbd7d5ff9ffdfb9fdfff9bfdfb97b5fbd3fdffb39ffbffffffdfd5ff9b9ffbd7d5ffb3b7fbffff",
  "ff9b9dffdb9dfbffffffb3b3bbf5f55ffff77fffffffdff55fffffffddd57f91f13b99999bf1b11bf59f3b",
  "ffffffddd55f919f5ff7ff7fb3b33bg12/d391fb91d11b919ffb91d13bbbb33fff999bd7d55f9df99b999b",
  "3ff1f11b9f91fbf1b11bb59f3bffffffddf55fb3ff3bdfd55fb3f33bg12/d59ffb97f11b91d19b99f99bbb",
  "b33bf9919bddddff9df99b99913fffffff93911bb3f37bbf993ffffffffdd55f919f5bd5d55fb7b33fffff",
  "ff91f13ff1b1fbbfb37b91b1fb91f17bfff7fffbb1dbd5ff5ffdf9db99b17ff1f1fbffbb7bb1b15fb1b97b",
  "ffffffdff55f91bffbd5ff5ffbbbfbffffff91b97fd9b5fbf9999b91919b91d15bbbb7fbfbbbbbf7f77f95",
  "fdfbddd57fffffff91d13bb5b11bb199bfffffffddd55ff9bf1bd5d55fbfbf3bffffff91b13ff191fbf19f",
  "1bf1919ff1d5ffffbb3bf9b19bf5d57ff5f91ff9d53ffff91bf1911bf1b11ff1b93bg13/7ff3bf5d55ff3b",
  "f7bfffffff1913fffffff"]

/-- Packed bitset 63 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask63 : Nat := sunMask% [
  "f1915fffffff91d11fbbb33ff99fdff5d55f95f91ff999bfffffff91911f91bf1fb3993fffffffddd55f93",
  "fffff7f77fb3b33fffffff9f913fd191ffb991ffb991ffbbd1ffbbb3fffdd5fffdd5fffffffff991ffbff1",
  "ffb991ffb9b1fffdddfffffffffdd5ffb99ffffdf5ffbbb7g15/dd5fff9ff5f99ffdb99ff5bbbff7bf9ffd",
  "bddff5f9dff5b9bff7f99ff5b99ff5bbbff7bbfff7g11/7f99ff5bfdffffbbfffbffffff99ff7ffbfffbb3",
  "b33bffffffb3f73bbbbbbbfbb3bbf7f77fbffb3bbbb33ff7f77fb3b3fbb3b33bb3bb3bfffffffff77fb3bf",
  "3bfff77fb3b33bffffffb3bf3ff3b3ff93d13b9fd5bb93d13bbbf33bfbdfbfd7d57ff7fd7f9bd9bf93f53b",
  "93d13b93f13bb3d97bffffffdfd57fffffffd7d5ffb3f33bffffffb3df3fd3f1ff9f9f1b9f9fbb9fdf1bbf",
  "bf3bff9f9bdfdf5f9fff1b9f9f3f9fff9bffff1f9fbffbbf9f3bffffffdfdf5f9fbf1bdfdf5g15/9fffdfb",
  "ffbb3b33bb3b3bbb3f3fbbbb33bfbbfbbffffffb7fb3fbbb73fb3f33bb3b33bffbbbbb3bb3bfffffffff77",
  "fb3bf3bf7f77ff7f77fffffffb3b33ff7f7ff95911f95919g14/d939fd5d5g14/95f11f95911f95b11fbf9",
  "9bfffffffdfd55f959f1fd5d55fb7b37fffffff95d13fd5d5ffbbffbffffffff9d99bbbfbbbffffffddddd",
  "f9ff99bb9d9ff99f99b99d99bbbfbbbb9d9bbffffffdfdddf99df9bddddffbbfbbbffffff99f9bffbfbff9",
  "1939f9191bf9fd19fbbb3bff991fff5d5dfdffddf99b1ffb3f3ff91919f91b19fb199bfffffffdddfdf9f9",
  "f9fd5d5dff7f7ffffffffb3f3bfd193ff9191fb9191fbd5d57fbfb33ff9919bf5d55fffffffbf913fdff55",
  "f9391fbb3b33bbf9d3bffffffddd55fb3bf3bf5d75fbbbbbbffffffddfdfffffffff9971b99959b99d51bb",
  "bb73bf995bbffffff9dfd1b99953f99ff1b99953fbbb73bbb9d3bffffffddd5ff999f5bfff77fbbb73bfff",
  "fff9f957ffbb7fbb1911b91919b99d99bbbb7fbg15/d5fffffff91f11b9f911b93b11bbb99bbffffffddd7",
  "5f919ffbd5d55fb3b3fbffffff91917fd5d7ff9991fb99b19bfdd55fbbb3fbf9f19bddd5ff9df91f99913f",
  "bbf33b9991fb9fb11bb999fbffffffddd57fffffffdfd55fbbb33bffffff99913ff999fbffffff91919bd5",
  "d75fbbbf7bffffffd5d55f95f93b99913fb3f37b91f11b91b11bg18/d5df7fd5d55fbbbbbbg12/d5d5ffff",
  "ffffdf9fdbffff7bffbfffff9fdbdfdf5fdfffdfff9fffdfff5bffbf7bffbf5bffbf7bffffffdfdf5fdfdf",
  "5fffffffffbf7bffffffdf9f7fdf9ffb9f9fff919fdb99dfdbbbbf7bf99ffbd5ff5fb5ff5b9f9f7fd5ff5f",
  "919f5b91bf5fb19f7bffffffdfdfff919f5bd5df5fb3bf7bffffff939f7ff3bffb9395fbd7d5ff93f5fbbb",
  "b7fbfbb5fbd7d5ff97fdfb9b9fff9bfdfb93b5fb93b5ffb39ffbffffffdfd5ff939ffbd7d5ffb3b7fbffff",
  "ff9b9dffdb9dfbffffffb3b3bbf5f55ffff77fffffffdff55fffffffddd57f91f13b99999bf1b11bb19f3b",
  "ffffffddd55f919f5ff7f77fb3b33bg12/d391fb91911b919ffb91d13bbbb33fff919bd7d55f95f91b9993",
  "3fb1f11b9f91fbf1b11bb19f3bffffffddf55fb3ff3bdfd55fb3f33bg12/d19ffb93f11b91919b99f99bbb",
  "b33bf9919bddddff9df99b99913fffffff93911bb3f37bbf993ffffffffdd55f919f5bd5d55fb3b33fffff",
  "ff91f13ff1b1fbbfb37b91b1fb91f17bfff7fffbb1dbd5ff5ffdf9db99b17ff1f1fbbfb37bb1b15fb1b97b",
  "ffffffdff55f91bffbd5ff5ffbbbfbffffff91b17fd1b5fbf9999b91919b91d15bbbb7fbfbb3bbf7f77f95",
  "fdfbddd57fffffff91913bb1b11bb1993fffffffddd55ff1bf1bd5d55fbfb73bffffff91b13ff191fbf19f",
  "1bf1919ff1d5ffffb33bf9b19bf5d57ff5f91ff9953ffff11bf1911bf1b11ff1b93bg13/3ff3bf5d55ff3b",
  "f7bfffffff1913fffffff"]

/-- Packed bitset 64 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask64 : Nat := sunMask% [
  "g14/db9ffbbbbff99g10/df99ffbbbbfffffffff9f9ff9bffffb9bbfffffffffdddg14/bbbg10/99bfffff",
  "ffb9ffffbffbffbbfbffbbfbfffdg17/9fbg14/b9fbfffdg11/dg11/dfffffbg28/9ffffb9ffffbbffffbf",
  "ffffbg12/bg58/bffffff9g11/bbbfbbg12/bbbbbbfffbfbg12/bbfbbg10/bfbbbbbbfbbbbbbg25/bbfbff",
  "fffffbbbfbfffffffdbddfb9fdfbfdbf9bbbffbbfffdg12/dffbbffbfffffffdfd9bfbff9bbbbd9fbfffff",
  "fdffdg10/ddfffbfbbffffffffbdfbfdbg126/bfbbbbffbfbbfbffbbbbbbfbbffbffffffbffbbfbbffbfff",
  "ffffffbbffffffffbbbbbbg37/bbbbffffffffd9dffbddf9g15/9g29/999fbdf99fbf99bfffffffffdfdff",
  "ffffffddddfffbbffffffffbdf9bfffddg122/df9f9f9df9bf9fdf9fbbfbbff99g12/ddf99f9ffffffffdf",
  "9d9fbbfbbfb9f9bffffffffddfdg25/bbfbbfdf9bffbfbfffbffbfbffffffbffbbffbfbfbg12/bfbbbffff",
  "fffffbbfbbbfbfbbfffbbg25/bfbfbg20/9f9bffdddfbfffbbbfbfbbff9dfbffffff9ffd9b9ffdbfffffff",
  "ff9dffbfbfbbbf9dbbffffffdfddg16/bfbbffffff9g12/ddfdfdddddfffdfdg37/dfdddffffddffffdfff",
  "fffffdddfdffffffffddfdg13/ddfdffdfdffff99dfbfbfbbbffddfffbfbfbf9fffbfffffffdfbbg15/9bf",
  "bffbd9bf999fbfffffffddg11/dddg14/d9bbg13/dffd9bdfffdfbbfffbg12/9dfdbbddfdffffffffdffd9",
  "fb9ff9g25/dffddffbffbbg24/dfffdffffffbffffffffbffbffffffdfffdfff9g23/bffbffffffdfdfdg1",
  "5/bfffffffffdf9fffdfdfffffffff99dfdbfffffffbbffbf9dffbfffffffdffdf9f9g15/bfbfffb9bffbg",
  "18/dddfdg13/df9ffffbbg130/bfbbbg42/dfdddfffffffffdfffffffffdddddg14/bbbbbg12/db99fff9f",
  "f9bf9dffbffdbfbfbbbbfff9ffbfffffffdfb9bf99bbg14/9bb9bfd9fbbfffffffdffdfffffffffdfdffbf",
  "bg16/9g123/bfbffbddfdff9bf9fbfffffffbb9fbfffffffff9dbffbbg10/bbfffdffdfbfbffbfffffffff",
  "ddfffffffddffdffbfffbffffffffb9fffbbfffffff9bffffbf9fdfdbffbffbffbffbffffff9ffffbdg11/",
  "dfdfbbffffffbf9fbfffffffdfdfdg15/bfbbffffff9fbfbffffffffddfdff9d9dfffddffffbbfff9bbfff",
  "ffffffdf9dff9ddg10/99fff9b9dff9f9g21/ddddffbbg10/999ffffffff"]

/-- Packed bitset 65 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask65 : Nat := sunMask% [
  "g16/9g20/df99fffffbfffffffffbf9ff9ffffffbg28/bbbg11/dg23/bffbbfbg21/dg23/dg29/bg34/bff",
  "ffbbffffbg18/bg95/bbbbbbg18/bfffbg12/bffffffbbbbbbg26/bfbffffffffbg26/bfbfffbg19/bfffb",
  "g13/bfffffbbg10/dg21/bg154/bffbbbbbbg18/bfffbfffffffffbfffffffffbbbbbbg37/bfbg68/bff9d",
  "fbfb9bg11/dg15/bbffffffffbdf9fffffdg134/9fff9fbg21/dffdg14/bfbbffffb9ffbffffffffdffdg2",
  "5/bbffffdg23/bffbbg19/bfffbfffffffffbfffbbfbfbbfffbg26/bfbfbg30/bfffbbbfbfbbg16/bbbffd",
  "bfffffffffbfffbffffbbfffbfffffffdffdg16/bffbg81/ddffffdffffffffdfffdg25/dffdg23/dg23/b",
  "bg15/bffbfffddbffb9fbfffffffdg177/bg22/dg37/dfffdg31/dg24/bbffbg13/dffdf9g17/bfffffb9b",
  "ffbg36/dg229/bg36/bffffbg18/bdg22/bfbffbffbg10/dg16/bg179/bg21/dffdfbfbffbfffffffffddg",
  "14/bfffbfffffffffbg25/bffbg20/bg17/bg18/dg19/bfffffffff9g26/dffffbbg15/df9dffdfdg10/bf",
  "fff9f9dff9f9g27/bg11/9f9ffffffff"]

/-- Packed bitset 66 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask66 : Nat := sunMask% [
  "g15/bbg20/df9ffffffbfffffffffbf9ff9fffffbbg28/bbbg12/bg22/bffbbfbg21/9g16/b9fbfffdg29/",
  "bg34/dg95/dg13/bffbg12/bbbbbbg18/bbffbg12/bffffffbbbbbbg26/bfbfffffffbbg32/bg19/bbffbg",
  "13/bfffffbbg29/bffbffffffffbffbg129/bffbffffffbffbffbbbbbbg12/bffbffbbffbfffffffffbfff",
  "ffffffbbbbbbg37/bfbbfffffffffbg53/bf9fffffffffbbbg27/bbg11/bg140/dfffbfbfffbg16/ddf99f",
  "dg12/bfbbfbfffffdg38/bbfbbfdg127/bffbg10/bbffbfbbg15/d9bffffbfffffffffbfffffbffbffffbg",
  "27/bffbg81/dfffffdg38/dffdg23/dg47/dfffdfdg69/bfffbg13/dfdbbfdfdg51/bffbbg157/bg17/dff",
  "df9g17/bfffffbbfffbg265/bffbg13/dg20/bfbg21/bbbffbg17/bbfbffbfbbg27/bg179/ddg20/dg63/b",
  "ffffff9ffffbg18/9g22/bg41/bffffff9g26/dffffbbg15/dfddff9fdg10/bfffffb9fff9f9g27/bbg10/",
  "9f9ffffffff"]

/-- Packed bitset 67 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask67 : Nat := sunMask% [
  "g16/9ffbbfbff99g10/dfdffffffbfffffffff9f9ff9ffffff9fbg11/dg14/bbg11/9dg14/bffbffbfffff",
  "bbfbg21/dfbg15/dfffffdg11/dg17/bg28/bg11/bffffbfffffbg12/bg95/bbbbbbfffbg14/bffbbg19/b",
  "bbbbbg25/bbfbffffffffbbg15/bfffbffffbfffffbbg19/bfffbg10/bbfbffbffbffbg29/bbg146/bffbf",
  "fffbffbbbbbbfbfffbg12/bfffbg19/bbbbbbg37/bbbg15/ddf9g15/9g41/99bg11/dg15/bbg11/9ffffdg",
  "129/bdffbf9fff9fbbfffff9g14/dffdg14/9fbbffffb9ffbffffffffdffdg26/bffffdg133/dddfffffff",
  "bfbfbbffddg12/bf9g13/9dffffffffbfffbbffffffdffdg16/bfbbg74/dddffffdfffffdffffffffddffd",
  "g26/dfdffdfdg28/dg11/dg18/dg10/ddg10/dg49/dbbg27/dbffffdg11/dg42/bbg28/dffffffbg22/dff",
  "fdg23/bffbg26/bg11/9fffdfdfffffffffb9dfdbfffffffbbffbfddg10/dffdf9fdg15/bfffffb9bffbg3",
  "8/9ffffbbg130/bfffbg44/dfdg38/bbffbg13/b9g10/bdffffffbfffbbbffff9ffbfffffffdfbffffdbg1",
  "5/9fffbfdg11/dg17/bfbg16/9g130/dg32/dg20/dg68/bf9ffffbffbfffffbffbg12/dg13/dffbffffffb",
  "f9fbg27/bfbg26/9f9fffffdffffbbfffffbfffffffffdfddffdddg10/99fff9f9fff9f9g27/bbg10/99ff",
  "fffffff"]

/-- Packed bitset 68 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask68 : Nat := sunMask% [
  "g16/bffffffff9bg10/df9ffffffbfffffffffbf9ff9ffffffbbg12/dg14/bbbg10/bg15/bffbffbfffffb",
  "bfbfffdg17/dg16/b9fbfffdg11/dg17/bg160/bbbbbbfffbg14/bfffbg13/bffbffbbbbbbg25/bffbffff",
  "ffffbbg15/bfffbg10/bbg19/bfffbg10/bffbffbffbffbg29/bbg145/bbffbffffbffbbbbbbg18/bfffbf",
  "ffffffffbbffffffffbbbbbbg37/bbg19/bg15/bg29/bb9fffffffffbbbg11/dg15/bbfffffffffdg136/b",
  "ffbbfbfffbfbffbfff9g13/ddf9dfdg12/bfbbfffffdfdfffffffffdffdg26/bfffffffbg138/bbffbfbbf",
  "ffdffffffffbfff9f9ffdg10/bdffffffffbfffbbg26/bfbbg75/dfffffdfffffdg39/dffffdg30/dg11/d",
  "g29/dg62/bbg24/dffdbfdg57/bbg144/bbfffbfffffffbfffbf9fffbfffffffdffdfdg17/bfffffbbfffb",
  "g43/bg131/bfffbg85/bfffbg13/bg15/bfffffbffffffffbffbg35/bg50/bg163/dg20/dg70/bffffbfff",
  "ffbfffffbffffff9g22/bffffffbg15/dg18/bg25/bfbfffffdffffbbg15/dfddffdfdg10/b9fffdf9fff9",
  "f9g27/bbg10/9bfffffffff"]

/-- Packed bitset 69 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask69 : Nat := sunMask% [
  "ffbg22/9fffffffddf9ff9fff9fbbfffffff9fbf9fb9ffdffbbg15/bg12/bbbg12/bg13/bffbffffffffbb",
  "fbfffdg17/dfbg14/b9fbfffdg16/bg12/bg144/bffbg12/bbbbbbffbbfbg13/bfbbfffffffbffbfbbffbf",
  "fbbbbbbg12/bffffbfffffffbffbbffffffbbffbfffbbffffffffbfffbg10/bbg22/bbfffffffbffbffbff",
  "bffbffbg29/bg12/bg12/bfffffbffffffbffffbfffffbffffffbffffbg18/bg10/bg17/bg29/bffbfbbbb",
  "ffbbffffffbbbbbbg12/bffbfffbbfbg15/bbfbbbbbbbg12/bffffbg19/bffbfffffffffbfbfffffbg14/d",
  "fbg28/bb9fffffffffbbbg14/dg12/bbfffffffffdffbg128/dffbfbffbbfffffffbfffbff9fbfffdfddfd",
  "ffddffbfdg12/bfb9fddffffdg14/9g24/bffbfd9fbg124/bfbbg14/bfbbfffdg12/9bfffdg10/bdffffbf",
  "fbffffbg27/bfbbg14/bg15/dg26/dg14/dffdfffffdfffffdg14/ddffffdg17/ddffffdg30/dffffddfff",
  "fdffffffdg20/dffdg22/dfffdg13/dg18/bffbfdg17/ddfddfdffdfffdfdg44/dffddffbffbg13/ddfdg1",
  "28/bffffbfffffffbfffff9fffbffffffbfffdg13/9fffffbfffffbbfffbg12/9dfffbdfffdg20/bfffbff",
  "fffbg13/bfffbfbbg14/bg14/bg10/bbffbg25/bfffbg14/bffbfffffffbffbbg42/9g30/dg11/bffbbg12",
  "/dbfffbg11/bg14/bffbg11/bffbg17/bffbfffffbg17/bg11/bg14/bfffffffbbbfffbbffffffbffbbfff",
  "fdfbdffdff9fff9bg12/bfb99ffffffbbffbbg13/9ffffbfffddg13/9fffbffff9g33/dffffffffdffdg17",
  "/dffdffdg22/dfffdg20/dfffffdfffbfbfbfbdffdfffbfffbfffbfbffffff9ffdg14/9ff9fbfffffffffd",
  "g31/bffffff99fffff9fdfbfffffffffbfffffdffffbbg17/ddff9fdg10/b9ffffb9dff9f9g23/ddffbbg1",
  "0/9g10/"]

/-- Packed bitset 70 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask70 : Nat := sunMask% [
  "ffbg30/ddfdff9ffffffbfffffffdfff9ff9fffffbbg28/bbbg12/bg13/bffbffffffffbbfbg21/dg17/9f",
  "ffffdg16/bg12/bg144/bg15/bbbbbbg30/bffffbffffffbbbbbbg12/bffffbfffffffbffbbffffffbbffb",
  "fffbbffffffffbfffbg10/bbg23/bg19/bffbg29/bg12/bg129/bffbfbffbbffffffbbbbbbg12/bffbfffb",
  "ffbg19/bbbbbbg12/bg37/bfffffffbg47/9fffffffffbbbg27/bbg146/bffbbfffffffbfffbffffffffdf",
  "ddffffdfffbfdg12/bffbfffffffdg14/9g24/bffffddfbg124/bffbg14/bfbbg16/bbg20/bfffffffbg27",
  "/bffbg14/bg154/dg11/dg23/dg26/dg32/bffbg20/dfddfdffdfffdfdg51/bffbg145/bffffbfffffffbg",
  "16/bg17/dg11/bbfffbg12/9dfffbdg24/bg131/bffbg74/dg11/bffbg13/dg16/bg29/bffbg17/bffbfff",
  "ffbg17/bg11/bg14/bg184/dfffffdg22/dfffdg30/bg17/bg12/9g17/9ffffbg41/bffffff9ffffffdg13",
  "/bg10/bbg17/dfff9fdg16/bffff9f9g23/ddffbbg10/9g10/"]

/-- Packed bitset 71 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask71 : Nat := sunMask% [
  "ffbg36/bffffffbg11/bffbfffffbbg28/bfbg26/bffbffffffffbbg23/dg17/bfffffdg16/bg12/bg144/",
  "bg15/bbbbbbg42/bbbbbbg12/bffffbfffffffbffbbg14/bbffffffffbfffbg10/bg24/bg19/bffbg29/bg",
  "31/bffffffbffffbg12/bg52/bg29/bffbffbfbffbbffffffbbbbbbg19/bffbg15/bffbbbbbbbg12/bg37/",
  "bfffffffbg47/9fffffffffbfbg14/dg12/bbg146/bffbbfffffffbfffbg10/ddffffdg18/bffbffdffffd",
  "g14/9g32/bg142/bffbg17/bg20/bg35/bffbg14/bg166/dg20/dffdg59/bg22/dffddfdffdg57/bffbg14",
  "5/bffffbg24/bg17/9g11/bffffbg18/dg28/bfffffbg35/bg25/bbg47/bg10/bffbg74/dg14/bg30/bg29",
  "/bffbg26/bg17/bg11/bg14/bg166/dg17/dffdg60/bfffffbg11/bg12/9g17/dg46/bg17/bfffffffffbg",
  "10/bbg17/dfff9fdg23/9g23/dfffbbg21/"]

/-- Packed bitset 72 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask72 : Nat := sunMask% [
  "g25/9g17/bfbbfffffffdfff9ff9fffffbbg43/bg13/bffbffffffffbbfbfffdg17/dfbg14/b9g22/bg173",
  "/bbbbbbffbbg15/bfbbg13/bfffffbbbbbbg12/bffffbg19/bffbfffbbffffffffbfffbg10/bbg22/bbfff",
  "ffffbfffffbfffffbffbg42/bg133/bbg10/bbbbbbg20/bfbg18/bbbbbbbg12/bffffbg19/bffbg17/bg47",
  "/9fffffffffbbbg175/bffbbfffffffbfffbff9g17/bg14/bfbbfffffffdg14/dg24/bfffffffbg142/bfb",
  "bfffdg17/dg11/dg12/bg103/dffdfffffdfffffdg14/ddffffdg17/ddg35/dg17/dg23/dg26/dg32/bffb",
  "g32/dg46/dffddg22/dg128/bffffbfffffffbfffff9fffbg24/dfffffbfffffbbfffbg12/9dfffbg25/bf",
  "ffbg127/bffbbg42/dg30/dg29/bfffbg11/bg14/bffbg14/bg20/bfffffbg17/bg26/bg184/dg67/bg13/",
  "bfffbfbg24/9ffffbfffffffffdg38/9dfffffffdg11/bg10/bbg21/9fdg11/dfffffffff9f9g23/dg15/9",
  "g10/"]

/-- Packed bitset 73 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask73 : Nat := sunMask% [
  "g43/bfbg12/bfbbfffffbbg15/bg41/bffbffffffffbbfbfffdg17/dfbg14/bbg22/bg173/bbbbbbg42/bb",
  "bbbbg12/bffffbg26/bbg12/bg10/bg23/bbfffffffbfffffbfffffbffbg177/bfffbffffffbbbbbbg20/b",
  "fbg18/bbbbbbbg12/bffffbg40/bg47/bfffffffffbfbg14/dg160/bffbbfffffffbfffbffdfffffffdfff",
  "ffffffbg14/bfbbfffffffdg14/9g30/bfbg142/bfbbfffdg29/dg12/bg45/bg148/dffffdg12/dg23/dg2",
  "2/dfffdg32/bg22/dffddffffffffdg46/dffddg151/bffffbg42/9fffffbfffffbffffbg18/dg28/bg116",
  "/bg134/bg32/bg26/bg17/bg26/bg14/bffffffbg11/dffdg32/bffbg14/9ffffbfffdg23/bg63/dg65/bf",
  "ffbfffffffbfffbg30/9ffffbg59/bg20/bg22/9g23/9g52/"]

/-- Packed bitset 74 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask74 : Nat := sunMask% [
  "g16/9ffbbfbff99fdffffffffdfdffffffbfffffffff9f9ff9ffffff9dbffffffffdffdg14/bg12/ddg14/",
  "bfb9ffbffdffbbbbg21/dd9g10/99fffdfdfffddg10/dfdg14/bbbg17/dfffffffffbfffffffffdfbffffb",
  "ffffdbg106/bbbbbbbbfffbbfffffffbffbfffffbbg13/bffbfbbbbbbbg37/bbg15/bfffbfbffbbffffbbg",
  "22/bbg10/bbfbffbffbffbg26/bffbbg145/bbbfbffffbffbbbbbbg22/bg18/bbbbbbbg37/bbbg15/d9fbg",
  "15/9b9g32/dfdffff99bg10/ddg15/bbg11/9ffffdg19/bbbffbfbg33/bfbbffbfbg30/bbfbbbfffffffdf",
  "ffffffbffffffff9df9bfbff99fbbfbfff9g13/ddffdf9g11/99fbbffffb9f9bg11/dg26/bfbffdbfbg128",
  "/b99dbbffffffbfbfbbfdddffffffffbfffbfddg12/9dbfffffffbbffbbfffffffdg17/bbfbbffffffff9g",
  "17/99bbfff99bfbbffbg32/999bbff9fffbb9fbfffffffdffdg13/bbfbfbfffffff9b9ffdfdg19/dffffff",
  "ffdffdffffffffdfffffddg11/dg10/ddg40/ddfffffdfffffffff9ff9fbg24/9ff9bfdffdg50/bffbbbg1",
  "2/dg22/bffffffffbfdbffffffdfffdfffdg23/bffbg26/bffbffffffffbfffdfdfffffffffb99ffbbffff",
  "bbbbffbf99ffbfffffffdffdfdfdg11/9fdbbdffffb9bffbg37/b9ffffbfffbg246/9b9fffbffffbbbbfff",
  "ffdffbffffff9dffffdfdg16/9fffbbdg11/dg16/bbg16/dfdffbg10/bbfffbbfbffffbffdddg13/dfd9bg",
  "13/bffbg17/ddg13/bffbbg10/bfffffbfbg37/dffdg20/dg66/bbbfbfffdbbfbffbffbbfbffffff9fffff",
  "dffdg10/dfbbffffffbfbfbg11/dg15/bfbbfffffffff9fffffbfffffffff9g12/bffff9g11/dffdffddg1",
  "1/9ffff9fffff9bg28/bbg10/99fffffffff"]

/-- Packed bitset 75 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask75 : Nat := sunMask% [
  "g16/9ffbbfbffdg11/dfdffffffbfffffffff9f9ff9ffffff9dbg11/dg14/bg12/ddg14/bff9fffffdffbb",
  "fbg21/df9g11/9fffdfdfffdg11/dfdg14/bbg158/bbbbbbbbfffbg11/bfffffbbg19/bbbbbbg37/bbg15/",
  "bffffffffbfffffbbg23/bg10/bbfbffbffbffbg29/bbg145/bffffffffbffbbbbbbg22/bg19/bbbbbbg37",
  "/bbbg15/d9g52/dfdffff99bg11/dg15/bbg11/9ffffdg129/9dffffffff9fbbfffff9g14/dffdg14/9fbb",
  "ffffb9ffbg11/dg26/bffffdg132/dddffffffffbfbfbbfffdg12/bffdg12/9dbfffffffbbffbbg25/bbfb",
  "bffffffff9g17/ddfffffddg39/dddffffdfffffdg12/dg28/dffdfdg28/dg30/dg10/ddg40/ddfffffdff",
  "fffffff9ffdfbg27/dffdffdg50/bffffbg12/dg45/dfffdg69/dfdfffffffffb9dffbfffffffbbffbfdg1",
  "1/dffdfdfdg15/bfffffbbbffbg38/dffffbg250/9b9g10/bbffffffffbfffffffdffffdfdg16/9fffbbdg",
  "11/dg34/dfdg163/dg20/dg66/bbfffffffbbfbffffffbg14/dffdg10/dfbbffffffbfbfbg11/dg15/bfbg",
  "10/9fffffbfffffffff9g12/bg16/dffdffddg11/9ffff9fffff9g29/bbg10/99fffffffff"]

/-- Packed bitset 76 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask76 : Nat := sunMask% [
  "g16/9ffffffff9bg10/dfdffffffbfffffffffbfbff9ffffffbg13/dg43/bffbffbfffffbbfbg21/dfbg15",
  "/dg17/dg69/bg106/bbbbbbbbfffbg17/bbg13/bffbffbbbbbbg37/bbg15/bfffbg10/bbg22/bbg10/bbfb",
  "ffbffbffbg176/bbfffffffbffbbbbbbg22/bg19/bbbbbbg37/bbg19/bg16/bg40/bbbg11/dg163/bffbbf",
  "bfff9fbffffff9g13/ddg17/bfbbfffffdfdg12/dg26/bfffffffbg142/bfbbfffdffffffffbfffbfdg13/",
  "bfffffffffbfffbbg38/bg72/dfffffdg39/dffffdg30/dg11/dg29/dg41/dg16/bg29/9ffdbfdg71/dg22",
  "/bffffffffbffbffffffdfffdg27/bffbg38/bfffdg11/bffffbfffffffbbffff9fffbfffffffdffdg19/b",
  "fffffbbbffbg38/bffffbfffbg246/bfffffbffffbg11/bffffffdfffffdg22/bbg47/dffffbg157/dffdg",
  "20/dg67/bffbfffdbbffffbfffbfbffffff9g22/bffffffbg15/dg34/bfffffffffbg12/bffff9g11/dffd",
  "ffdg12/bffffdfffff9g41/9bfffffffff"]

/-- Packed bitset 77 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask77 : Nat := sunMask% [
  "g16/9ffbbfbffdg35/9ffffffbg13/dg27/dg15/bfb9ffffffffbbbbg21/dddg15/dfdfffddg12/dg174/b",
  "bbbbbbbfffbbg10/bg26/bbbbbbg38/bg24/bg44/bffbffbffbg176/bffffffffbffbbbbbbg42/bbbbbbg3",
  "8/bg16/d9g18/bbg32/dffffff9bbg45/dg20/bbffbfbg36/bffbfbg51/bffffffffbdffffffff9fbbffff",
  "f9g14/dffdg16/bbffffb9ffbg11/dg32/bg130/bbbffbffffffbfbfbbg16/bg25/bfffbbg38/bg17/99fb",
  "fff9bbg42/bff9ffffbbfbg38/bfffdfdg28/dg41/ddg41/dfffffdfffffffff9ff9g29/9ffdffdg68/dg4",
  "5/dfffdg69/dfdfffffffffbf9ffbffffffbbbffffdg14/dfdfdg15/bdffffbfbffbg38/dffffbg250/9b9",
  "ffffffffbfbbffffffffbfffffffdffffdfdg20/bbdg11/dg34/dfdffbg160/dg20/dg66/bbfffffffbbfb",
  "ffbfffbg14/dffdg20/bfbfbg11/dg34/bfffffffff9g12/bg16/dffdffdg17/9fffff9bg41/bfffffffff"]

/-- Packed bitset 78 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask78 : Nat := sunMask% [
  "g16/dffbbfbffdffdg32/9ffffffbg13/dg43/bff9ffffffffbbbbg21/df9g15/dfdg72/dfbg119/bbbbbb",
  "fffbbg16/bbg13/bfffffbbbbbbg38/bg30/bg23/bg14/bfffffbffbg176/bg11/bbbbbbg22/bg18/bbbbb",
  "bbg38/bg16/dg19/bbg32/dffffffbbbg67/bffbfbg36/bffffbg51/bffffffff9dfdffffffdfbffffffbg",
  "34/bbffffb9fdbg11/dg32/bg133/dffffffffbfbfbbfffdg14/dg23/bfffbbg38/bg18/9fbfffdg44/bff",
  "dfffbbbg44/dg21/dffffffffdffdg14/dg23/dg58/9ff9g32/dg71/dg33/dg85/dg11/bffffbfffffffbb",
  "ffff9fffbg30/bfffffbbbffbg43/bg250/bg22/bg12/dg22/bbg47/dffffbg11/bffffffbffffbffffdg1",
  "3/dff9g35/ddg98/dg67/bffffffdfbffffbfffbg38/bg15/dg34/bfffffffff9g12/bffff9g17/dg17/df",
  "ffff9bg41/bfffffffff"]

/-- Packed bitset 79 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask79 : Nat := sunMask% [
  "g25/9bfdg14/bbbfffffffffbbfbf99ffffbbbbg14/d7fffff7ff7g15/bf3g13/bffbffffffffbbbbfffdf",
  "7g15/dbbfffff7ffbbbbffb9f7g21/dg31/7g140/bbbbbbffbbg15/bfbbg13/bfffffbbbbbbg28/7ffffff",
  "ffbbf3ffbbbg12/bg10/bbg22/bbfffff3fbff3bfbff7ffbffbg42/3ffff3g128/bbfffbffffffbbbbbbg2",
  "0/bfbffbfbg13/bbbbbbbg37/bbfbg16/bbg16/3g21/5f7fff7b3bffdf7ffffbbbg14/5g23/7ff3ff7f7g2",
  "0/bffbfbg25/dff9fbbfffbbffffbbdfbfbg12/dfffffdg17/ddfffffbfbffffffffbffbbfffffffbfffbf",
  "f9f1g15/bfffffbfbffbff7bfbbf7ffb9f9bg13/dg24/bffbffbf3g142/bfbbfff5g17/dffffff5ffff7ff",
  "ffffffbfffbbg12/dg25/bg28/bbg28/bf3ffffbbbb93f5fbfbb9bg13/d5ffffd7fdg14/91bffffff7g27/",
  "dffdg14/dg23/dg22/dfffdg13/ddg16/bbfbg35/77g38/7ffffd7fd5g22/dg128/bffffbffffffbbfffff",
  "9fffbg19/5ff7fbbfffb9fffffbbfffbg19/7ff7g14/bfffffbfffbg246/bffffbg17/bg14/bg20/bbg49/",
  "bg13/bbffffffbfbfbbffffdg16/13g19/bfffbg13/dffffffffddg13/bfff7ffff3g48/7ff5ffffffff7f",
  "fdg23/5fffff7ff7g32/bfbfbffffffbbfffbfffbfbg24/bbfbfbffffffb9fdg15/dg22/9dfffffbf9fbff",
  "fffff3ffbfffffffffbffbf9fffbg13/9ffbfffff5fffbf7ffffffff9bg22/7ff7g14/1bf3fffffff"]

/-- Packed bitset 80 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask80 : Nat := sunMask% [
  "g25/bbg16/bbbg10/bfbfbbfffffbbg43/bg13/bffbffffffffbbbbfffdg17/dbbg14/b9g23/dg172/bbbb",
  "bbffbbg15/bfbbg13/bfffffbbbbbbg37/bbfbg17/bg10/bbg22/bbfffffffbffbffbfffffbffbg176/bbg",
  "10/bbbbbbg20/bfbg18/bbbbbbbg37/bbfbg17/bg16/bg28/bbbfffffffffbbbg14/dg26/bg133/bffbbff",
  "fffffbfffbff9f9g15/bg14/bfbbfffffdfdg39/bfffffffbg142/bfbbfffdg42/bbg38/bg72/dfffffdg1",
  "4/ddffffdffdg14/ddg35/dg17/dg23/dg22/dfffdg32/bg82/dffddg151/bffffbg17/bg24/bffffbbfff",
  "ffbffffbg47/bg251/bg17/bg14/bg20/bg50/bg13/bbffffffbg26/dg38/dffffffffddg13/bffffffffb",
  "g63/dg67/bffffffffbbfffbfffbfbg24/bffbffffffffbbfdg15/dg22/9dfffffbfbfbfffffffbg12/bff",
  "ff9g17/9ffbfffffffffbg10/9g41/9bfbfffffff"]

/-- Packed bitset 81 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask81 : Nat := sunMask% [
  "g43/bbbg12/bffbfffffbbg57/bffbffffffffbbbbfffdg17/dbbg14/b9g23/dg172/bbbbbbg19/bfbbg13",
  "/bfffffbbbbbbg44/bbg12/bg10/bg23/bbfffffffbfffffbfffffbffbg177/bfffbffffffbbbbbbg20/bf",
  "bg18/bbbbbbbg58/bg57/bfbg14/dg160/bffbbfffffffbfffbffffdg15/bg14/bfbbfffffffdg14/dg30/",
  "bfbg142/bfbbfffdg42/bg109/dffdfffffdg14/ddffffdffdg51/dg17/dg23/dg22/dfffdg32/bg82/dff",
  "ddg151/bffffbg42/bfffff9fffffbffffbg47/bg251/bg119/bffffffbg47/bg17/dffffffffdg23/bg63",
  "/dg65/bfbfbffffffbbfffbg30/bffffbfffffffffdg15/dg31/dfbg10/bfffffffffbffffdg17/9ffbg20",
  "/9g52/"]

/-- Packed bitset 82 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask82 : Nat := sunMask% [
  "g25/bbg16/bbg23/bg57/bffbffffffffbbbbg21/dg17/df7g21/dg172/bbbbbbfffbg15/bfbbg13/bffff",
  "fbbbbbbg38/bg30/bg23/bg14/bfffffbffbg47/bg128/bbg10/bbbbbbg22/bg18/bbbbbbbg38/bg36/3g3",
  "3/df7ffffbbbg14/5g23/7fffff7f7g20/bffbfbg36/bffffbg18/dfffffdg24/bfbffffffffbg11/bffff",
  "ffbf1g15/bg16/bbfffffffdg45/bf3g142/bfbbfff5g38/bfffbbg12/dg25/bg69/b7f5fffbbbg14/d5ff",
  "ffd7fdg15/7fffffff7g27/dffdg14/dg23/dg22/dfffdg31/bg38/7g44/dffdg152/bffffbg17/bg30/bf",
  "ffffbffffbg22/7g271/bg22/bg14/bg20/bbg64/bffffffbffffbffffdg16/1g38/dffffffffddg86/dg2",
  "3/dg43/bffffffffbbfffbfffbg38/bbg17/dg29/bfbfbfffffffbg12/bffbf9fffbg13/dg23/9bg25/7g1",
  "5/bfffffffff"]

/-- Packed bitset 83 in the quad geo5r03neg z certificate. -/
noncomputable def certificateQuadGeo5R03NegZMask83 : Nat := sunMask% [
  "g25/bbg16/bbg22/bbg57/bffbffffffffbbbbg21/dfffffff7ffffffffb9f7g21/dg172/bbbbbbffbbg15",
  "/bfbbg13/bfffffbbbbbbg44/bg24/bg23/bg14/bff7ffbffbg177/bfffbffffffbbbbbbg22/bg18/bbbbb",
  "bbg58/bg16/bg40/bbbg14/5g29/7g22/bffbfbg25/dg10/bffffbfdg16/dfffffdg24/bg10/bfffbfffff",
  "ffbfffbffbf1g15/bg16/bbfffffffdg14/dg30/bf7g142/bfbbfff5g24/5g17/bbg99/7ffffffff93f5fb",
  "fbb9bg13/d5ffffdffdg23/7g27/dffdg14/dg23/dg22/dg36/bg37/77g38/7ffffd7fd5g151/bffffbfff",
  "fffbg10/bg22/7fffffff9fffffbffffbg22/7g24/bg251/bg17/bg36/bg64/bffffffbffffbg21/5g20/b",
  "g26/dg72/7ff5g11/dg23/5fffff7ff7g32/bfbfbffffffbbfffbfffbfbg36/bbg17/dg33/bfffffffbffb",
  "fffffffffbffbf9g17/dffffffff5g14/9bg25/7g25/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R03NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R03NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R03NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R03NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R03NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R03NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R03NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R03NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R03NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R03NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R03NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R03NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R03NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R03NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R03NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R03NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R03NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R03NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R03NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R03NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R03NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R03NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R03NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R03NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R03NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R03NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R03NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R03NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R03NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R03NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R03NegZMask30
private noncomputable def m30 : Nat := (sunMask% ["g2880/"])
private noncomputable def m31 : Nat := certificateQuadGeo5R03NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo5R03NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo5R03NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo5R03NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo5R03NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo5R03NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo5R03NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo5R03NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo5R03NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo5R03NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo5R03NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo5R03NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo5R03NegZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo5R03NegZMask44
private noncomputable def m44 : Nat := certificateQuadGeo5R03NegZMask45
private noncomputable def m45 : Nat := certificateQuadGeo5R03NegZMask46
private noncomputable def m46 : Nat := certificateQuadGeo5R03NegZMask47
private noncomputable def m47 : Nat := certificateQuadGeo5R03NegZMask48
private noncomputable def m48 : Nat := certificateQuadGeo5R03NegZMask49
private noncomputable def m49 : Nat := certificateQuadGeo5R03NegZMask50
private noncomputable def m50 : Nat := certificateQuadGeo5R03NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo5R03NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo5R03NegZMask53
private noncomputable def m53 : Nat := certificateQuadGeo5R03NegZMask54
private noncomputable def m54 : Nat := certificateQuadGeo5R03NegZMask55
private noncomputable def m55 : Nat := certificateQuadGeo5R03NegZMask56
private noncomputable def m56 : Nat := certificateQuadGeo5R03NegZMask57
private noncomputable def m57 : Nat := (sunMask% ["g2880/"])
private noncomputable def m58 : Nat := (sunMask% ["g2880/"])
private noncomputable def m59 : Nat := certificateQuadGeo5R03NegZMask58
private noncomputable def m60 : Nat := certificateQuadGeo5R03NegZMask59
private noncomputable def m61 : Nat := certificateQuadGeo5R03NegZMask60
private noncomputable def m62 : Nat := (sunMask% ["g2880/"])
private noncomputable def m63 : Nat := certificateQuadGeo5R03NegZMask61
private noncomputable def m64 : Nat := certificateQuadGeo5R03NegZMask62
private noncomputable def m64c0 : Nat := certificateQuadGeo5R03NegZMask63
private noncomputable def m65 : Nat := certificateQuadGeo5R03NegZMask64
private noncomputable def m66 : Nat := certificateQuadGeo5R03NegZMask65
private noncomputable def m67 : Nat := certificateQuadGeo5R03NegZMask66
private noncomputable def m68 : Nat := certificateQuadGeo5R03NegZMask67
private noncomputable def m69 : Nat := certificateQuadGeo5R03NegZMask68
private noncomputable def m70 : Nat := certificateQuadGeo5R03NegZMask69
private noncomputable def m71 : Nat := certificateQuadGeo5R03NegZMask70
private noncomputable def m72 : Nat := certificateQuadGeo5R03NegZMask71
private noncomputable def m73 : Nat := certificateQuadGeo5R03NegZMask72
private noncomputable def m74 : Nat := certificateQuadGeo5R03NegZMask73
private noncomputable def m75 : Nat := certificateQuadGeo5R03NegZMask74
private noncomputable def m76 : Nat := certificateQuadGeo5R03NegZMask75
private noncomputable def m77 : Nat := certificateQuadGeo5R03NegZMask76
private noncomputable def m78 : Nat := certificateQuadGeo5R03NegZMask77
private noncomputable def m79 : Nat := certificateQuadGeo5R03NegZMask78
private noncomputable def m80 : Nat := certificateQuadGeo5R03NegZMask79
private noncomputable def m81 : Nat := certificateQuadGeo5R03NegZMask80
private noncomputable def m82 : Nat := certificateQuadGeo5R03NegZMask81
private noncomputable def m83 : Nat := certificateQuadGeo5R03NegZMask82
private noncomputable def m84 : Nat := certificateQuadGeo5R03NegZMask83

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [27160, 18350, 188521, 23857, 105815, 68818, 107647, 76167, 18374, 214874, 43522, 128594, 30342,
    33180, 107668, 125772, 71535, 275, 193388, 64292, 120485, 175, 53849, 134900, 83743, 41338,
    105901, 64115, 78807, 78819, 370, 7616, 176225, 69562, 83711, 113469, 70730, 71632, 42845,
    27706, 47986, 71913, 74699, 54301, 144391, 33310, 211371, 76815, 193616, 1165, 34047, 78972,
    211558, 69579, 33290, 87352, 24563, 33948, 951, 34076, 131439, 7927, 54592, 71660, 1126,
    24286, 194397, 128049, 176408, 258963, 7831, 64328, 121887, 7726, 225946, 36177, 161315,
    24407, 45489, 226725, 128078, 109017, 151053, 79242, 144300, 8328, 71809, 180422, 106543,
    151038, 139787, 169492, 128040, 31423, 149178, 69118, 223364, 182968, 19245, 54896, 227043,
    131382, 64837, 100245, 119057, 206384, 24653, 78381, 106185, 211388, 133213, 19702, 27946,
    20503, 109535, 101045, 173386, 21241, 75289, 95988, 231017, 192812, 141898, 48637, 2397,
    31840, 9031, 176609, 96125, 45537, 80272, 85984, 169540, 242256, 71961, 122039, 152187,
    190677, 194858, 77336, 113728, 1704, 55203, 132645, 11887, 2295, 101193, 135487, 2319, 108486,
    140643, 122446, 169553, 20039, 92686, 172875, 112241, 84845, 279793, 33209, 66662, 154667,
    93934, 96394, 88495, 66726, 66738, 102260, 21714, 122286, 31683, 177454, 244757, 162095,
    58186, 211456, 96564, 47111, 2882, 34362, 21003, 58377, 140378, 206036, 101285, 109570, 48446,
    56582, 36674, 189529, 223494, 190567, 9545, 30623, 142413, 239808, 176852, 161407, 197466,
    34309, 106703, 204706, 83819, 65708, 92584, 101993, 174958, 110042, 190902, 44462, 168651,
    106876, 33321, 2655, 46633, 235589, 168611, 112991, 122290, 120995, 72192, 80526, 114811,
    33268, 2770, 37879, 132698, 2794, 3687, 156995, 37368, 2844, 166438, 58286, 184443, 140367,
    43288, 184546, 247722, 141983, 97000, 86527, 102939, 172777, 25588, 145512, 184467, 76614,
    155571, 37564, 155674, 114024, 128790, 9475, 163833, 56711, 46076, 195810, 106797, 28478,
    108588, 145282, 79922, 92905, 28509, 190483, 75179, 122468, 107903, 50130, 74480, 12908,
    74501, 233330, 102241, 89430, 112276, 57019, 101729, 44616, 250206, 44640, 220328, 195760,
    57333, 177461, 66000, 200895, 66972, 226642, 145223, 136243, 136715, 21111, 29925, 93214,
    140462, 56833, 49368, 65294, 12059, 150900, 190799, 109832, 80701, 136733, 3920, 282796,
    114895, 13182, 114986, 244358, 279537, 240961, 199306, 90498, 267377, 90639, 223759, 97197,
    129608, 191096, 154921, 195382, 44859, 256151, 272719, 71315, 157264, 222557, 146159, 282803,
    229550, 256993, 173226, 201398, 142998, 257447, 170469, 4672, 99409, 278852, 260256, 177850,
    260287, 223878, 235939, 97497, 123180, 254932, 165624, 123241, 77945, 133409, 226105, 201560,
    222232, 282821, 143096, 274087, 201676, 178011, 146406, 220812, 38615, 137430, 230031, 42003,
    240097, 272778, 81168, 262907, 281715, 115531, 195104, 265684, 25769, 123538, 282841, 207713,
    178162, 268594, 276648, 201969, 265347, 51233, 217270, 217295, 123809, 278811, 217318, 271609,
    178325, 29040, 231798, 215266, 81731, 210240, 242923, 247454, 132354, 244646, 15077, 160783,
    27033, 123984, 5804, 107233, 167123, 224391, 278719, 273811, 61140, 75829, 29150, 81823,
    110357, 143282, 133502, 276383, 199138, 158499, 224565, 238043, 5961, 263782, 231992, 271656,
    221308, 233482, 280379, 233285, 39642, 23125, 271310, 132410, 165707, 202334, 226315, 124394,
    61575, 249829, 246929, 282853, 186143, 162639, 104148, 280312, 234367, 272960]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [215399, 67983, 162718, 116777, 175758, 237681, 128381, 61716, 168219, 260516, 261602, 237708,
    124636, 273875, 32310, 164092, 257261, 141376, 165833, 164773, 282876, 252719, 217619, 179079,
    250721, 252184, 258340, 239319, 111556, 111060, 6888, 217704, 6910, 62041, 208875, 253318,
    268875, 34969, 282885, 236491, 138627, 282909, 209012, 117245, 217809, 224983, 16806, 217853,
    225000, 269728, 237915, 159068, 233164, 253951, 256870, 232518, 242982, 167600, 241925,
    248741, 167689, 282919, 213877, 234864, 172435, 91668, 85111, 213957, 100216, 91718, 40542,
    171829, 165888, 270539, 254627, 159425, 198405, 117817, 40685, 218861, 209387, 125450, 194176,
    209397, 282938, 161137, 270911, 274242, 125567, 203358, 63344, 139245, 63387, 282953, 17894,
    17926, 282969, 276206, 209636, 63509, 172496, 274206, 23725, 23737, 198421, 274357]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [181187, 31125, 7343, 35869, 30241, 32794, 68793, 31137, 42348, 68778, 131355, 23905, 7375,
    87338, 100470, 43833, 18557, 78677, 77048, 64136, 26176, 71496, 24930, 85562, 193249, 210832,
    46505, 150245, 205333, 64051, 24356, 139881, 18957, 203633, 26260, 87378, 74410, 18827, 24299,
    113515, 63991, 113323, 183818, 188537, 36061, 85602, 154499, 88731, 31402, 88312, 257099,
    180312, 64860, 23953, 92555, 96031, 106350, 119932, 111903, 71547, 44011, 88865, 200245,
    228584, 48849, 19562, 111231, 150364, 270975, 118377, 85163, 188271, 96098, 99732, 48295,
    54501, 125782, 85666, 19440, 182981, 98716, 65044, 142385, 36121, 1178, 19839, 8202, 937,
    74979, 128692, 219020, 135387, 113880, 25129, 58231, 34692, 172919, 126052, 8601, 151743,
    27527, 33555, 64612, 74398, 76817, 192631, 33246, 36540, 142497, 176764, 132970, 114201,
    129005, 50791, 44592, 96864, 26865, 149338, 25573, 29944, 27308, 171450, 109123, 144309,
    254221, 165241, 94145, 235455, 46593, 112863, 125846, 197596, 101100, 267253, 34460, 2240,
    222035, 48941, 48959, 69369, 56102, 142568, 188603, 20601, 35565, 250171, 206006, 122612,
    56747, 69808, 37070, 135923, 165513, 122241, 50109, 34497, 233713, 89268, 20714, 274520,
    34534, 75317, 80359, 30016, 37189, 2572, 95116, 161667, 165164, 80071, 49589, 114614, 166037,
    90041, 120543, 10333, 26813, 102325, 72622, 166392, 136533, 114110, 136569, 142870, 256005,
    142702, 246360, 69984, 20973, 110132, 83882, 266409, 90226, 11556, 11590, 212026, 97029,
    98817, 66084, 95302, 223548, 155561, 274424, 215973, 282987, 283007, 250249, 259090, 4854,
    151262, 251307, 218557, 206118, 94026, 162477, 267975, 60761, 245005, 278673, 224360, 137825,
    171034, 257639, 153124, 185783, 30726, 208294, 237605, 186178, 213462, 196702, 130877, 16696,
    256036, 62388, 221605, 216339, 267927, 274321, 76051, 107492, 91962, 218080, 93717, 274259,
    125594, 154329, 148940]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [63816, 78318, 47247, 23893, 70599, 76476, 110843, 47412, 64171, 24310, 41216, 7942, 210548,
    19050, 183765, 26566, 53931, 24134, 106294, 64754, 181094, 34053, 72094, 73585, 215099, 70836,
    160566, 204538, 211347, 34181, 181713, 114228, 220428, 164260, 18784, 43852, 8955, 54018,
    121818, 176558, 92494, 69130, 79210, 35618, 98887, 163862, 48455, 74048, 35515, 206760,
    212429, 172755, 152039, 49537, 161662, 20143, 71292, 70070, 216802, 268660, 173523, 253842,
    78569, 123921, 258715, 260702, 273999, 209469]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [23893, 70599, 76476, 43554, 64171, 24174, 108075, 110843, 47412, 27369, 41216, 26566, 83686,
    181459, 204536, 24134, 142313, 34053, 183765, 31613, 70836, 106294, 27429, 215099, 92494,
    74909, 47890, 24714, 53931, 70902, 73585, 258237, 9772, 79314, 114478, 180654, 177228, 43852,
    8955, 54018, 119853, 8210, 35618, 163862, 55396, 144956, 211347, 11861, 26617, 2270, 35515,
    119128, 212429, 169646, 172755, 161662, 131999, 96421, 20143, 243194, 20890, 145740, 247738,
    268660, 173523, 263731, 4535, 201338, 13853, 78569, 104107, 174209, 274452, 46371, 214051,
    273999, 209469, 274006]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [63816, 78318, 47247, 27219, 35884, 107773, 110843, 19050, 391, 64234, 7942, 187523, 183849,
    72094, 199968, 183765, 74378, 160566, 142313, 64754, 181094, 8210, 121818, 215099, 225965,
    18784, 69275, 42506, 274467, 43869, 141850, 114228, 220428, 24524, 106294, 106131, 54018,
    47978, 176558, 77286, 98883, 72149, 75307, 176781, 189243, 189252, 49537, 212646, 89491,
    114682, 142905, 233650, 190325, 164260, 71292, 70070, 252261, 253842, 123921, 130657, 46432,
    261915]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [78318, 47247, 70599, 76476, 107773, 83724, 108193, 108075, 64234, 64265, 110843, 41216, 48268,
    7942, 83686, 142313, 34053, 70836, 43554, 105826, 18784, 24134, 72094, 215099, 7896, 53931,
    27429, 69275, 8210, 74378, 35618, 114228, 243194, 180654, 96625, 160566, 43852, 8955, 47978,
    42506, 98883, 145255, 163862, 211347, 26617, 35515, 9772, 212429, 189252, 172755, 86085,
    20143, 89491, 99127, 142905, 190325, 71292, 247738, 98846, 268660, 173523, 263731, 201338,
    253842, 178490, 214051, 32688]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [181187, 23893, 31125, 70599, 68793, 7343, 26145, 35869, 32794, 31137, 42348, 131355, 87338,
    43554, 18557, 181459, 203633, 113327, 100470, 64136, 142313, 150236, 76476, 64051, 108193,
    69059, 150245, 64171, 87378, 36018, 64265, 53931, 85612, 108075, 63991, 24174, 83686, 41216,
    500, 24134, 188537, 8047, 111231, 209805, 83724, 88731, 27369, 228586, 85499, 99733, 70836,
    33961, 24219, 33555, 34053, 119853, 36061, 200245, 26487, 31613, 676, 92555, 48082, 106350,
    19562, 192631, 41369, 165254, 8601, 31402, 182981, 237244, 219020, 188271, 79025, 142385,
    43852, 19839, 937, 189815, 160640, 78479, 85980, 165243, 79274, 10175, 114614, 166392, 151743,
    27429, 25068, 199820, 65451, 65044, 33246, 135387, 254221, 211347, 42517, 112863, 11861,
    48959, 79415, 44146, 132970, 165423, 49119, 9772, 166198, 11242, 49589, 102283, 20143, 101790,
    129389, 243194, 96864, 99127, 34692, 172919, 110132, 223527, 180654, 247738, 25573, 41584,
    893, 34141, 8210, 211839, 254383, 44360, 181661, 72149, 74188, 200671, 26617, 2240, 222035,
    69369, 135524, 35515, 195508, 56102, 119128, 3230, 142568, 165390, 160903, 188603, 37070,
    169646, 219480, 92887, 50109, 34534, 75317, 75335, 80359, 2572, 95116, 96421, 270701, 77610,
    95251, 114826, 136533, 114110, 142702, 20973, 225989, 58303, 83882, 28837, 266409, 177228,
    96625, 195546, 181374, 223548, 273658, 90458, 268660, 274437, 173523, 201338, 140953, 210729,
    238811, 4850, 271028, 14846, 273536, 178490, 278673, 224360, 257639, 111805, 178577, 273826,
    208294, 213433, 229080, 213462, 15810, 225718, 208538, 165332, 174209, 130877, 199712, 196764,
    6491, 218765, 16696, 253391, 63028, 234938, 274321, 198198, 141617, 242671, 261977, 273380]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [53767, 68778, 30241, 26176, 77048, 43833, 23905, 46505, 85562, 24930, 210832, 47324, 18957,
    24299, 193249, 183818, 23953, 205341, 18827, 70902, 88865, 76817, 48268, 48295, 180312,
    118377, 44011, 84727, 113880, 204536, 26260, 106294, 128692, 26566, 176764, 114201, 44592,
    1178, 48849, 27527, 29944, 27308, 74909, 72117, 216133, 111955, 46593, 101100, 2270, 142497,
    229786, 122241, 34497, 233713, 89268, 165164, 20890, 58231, 114478, 97029, 155561, 223684,
    115290, 219540, 78569, 237605, 104107, 52135, 196702, 52349, 46371, 267927, 169198]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [53767, 47273, 30241, 192584, 30820, 47324, 64234, 71782, 205745, 205341, 139979, 135077,
    100833, 18784, 68863, 27308, 76817, 190166, 216537, 206454, 118356, 84727, 204536, 1070,
    70892, 25024, 107711, 74394, 70822, 19425, 169110, 72117, 200342, 114203, 195591, 44592,
    161921, 70902, 88865, 48209, 269105, 216133, 46593, 125847, 101100, 172019, 2270, 74048, 9531,
    36948, 75118, 66444, 66485, 122241, 92722, 34497, 216651, 44480, 136569, 114478, 183412,
    121732, 110163, 155561, 223684, 38201, 115290, 172985, 38627, 5605, 235344, 237605, 104107,
    52135, 52253, 6370, 273857, 91798, 274339, 260639]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [47247, 68778, 30241, 77048, 23905, 46505, 85562, 210832, 43833, 24930, 205341, 18957, 24299,
    24356, 193249, 64234, 183818, 205745, 18827, 180312, 88865, 48268, 48295, 76286, 128692,
    118377, 44011, 113880, 26260, 8202, 76817, 42506, 74979, 176764, 114201, 136787, 80071, 44592,
    149338, 65406, 1178, 48849, 27527, 29944, 27308, 107711, 111903, 85666, 46593, 125846, 197596,
    101100, 129005, 122241, 72622, 58231, 71292, 97029, 155561, 171034, 237605, 104107, 52135,
    196702, 267927]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [53767, 23905, 176196, 43833, 142115, 30820, 35959, 210832, 18827, 100935, 47324, 64234, 19413,
    205745, 183818, 135077, 100833, 70902, 48268, 48295, 54063, 72622, 70892, 69275, 74398, 42506,
    139979, 216537, 259998, 216133, 1755, 9531, 114201, 66444, 3314, 65406, 27527, 25024, 109123,
    107711, 24585, 70822, 190166, 200342, 46593, 101100, 24749, 229786, 30011, 119282, 44480,
    121025, 112298, 136569, 114478, 71292, 43303, 110163, 134624, 38201, 115290, 235773, 122967,
    207394, 172985, 236105, 104107, 52135, 283015, 195308, 160818, 153688, 283033, 91798, 274339]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [76155, 181187, 35869, 31131, 78318, 68793, 47247, 131355, 68778, 35884, 27219, 23905, 46505,
    205333, 107773, 193249, 87378, 26213, 77048, 210832, 64234, 43833, 64136, 150245, 142313,
    74066, 24055, 53917, 29663, 160597, 85562, 24299, 26260, 92555, 199968, 215099, 74378, 127491,
    110835, 18957, 72094, 42506, 220228, 111903, 64860, 54725, 209805, 18784, 113323, 7896,
    270975, 54661, 180312, 228584, 141850, 160566, 1178, 48849, 200245, 150364, 75037, 18827,
    188537, 183849, 100919, 88865, 151743, 99732, 47978, 118377, 26237, 36113, 106131, 76825,
    76286, 36303, 65044, 113880, 267253, 75307, 20828, 58231, 85602, 27527, 27308, 1220, 96031,
    106350, 74398, 119932, 46827, 77286, 144415, 161487, 176685, 72145, 200919, 204419, 79735,
    176764, 174913, 45553, 2572, 272609, 177128, 166037, 10333, 212646, 72622, 136569, 142870,
    57128, 30503, 99127, 142905, 190325, 71292, 149338, 66084, 8202, 69275, 109123, 48295, 8210,
    144309, 184128, 98883, 145255, 254221, 112863, 2240, 3072, 48941, 240742, 114228, 79314,
    69808, 50000, 109711, 50017, 127775, 69518, 129168, 189252, 154644, 37189, 86085, 96804,
    102801, 156790, 269854, 46092, 26813, 44592, 102325, 89491, 114826, 136532, 114110, 10390,
    169841, 183040, 246362, 57250, 110132, 277813, 90226, 11556, 126052, 97029, 145770, 93264,
    282987, 283005, 177563, 277200, 58970, 263731, 90648, 283044, 283056, 99352, 227273, 253842,
    269441, 4916, 170544, 250477, 77965, 141117, 274761, 60409, 278357, 152976, 107221, 283077,
    14940, 283101, 14962, 5744, 208149, 153124, 130657, 85371, 30724, 208294, 98182, 216339,
    83362, 68556]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7355, 87338, 100470, 24930, 42348, 154499, 36061, 257099, 30359, 7942, 64051, 391, 54426,
    121818, 98716, 64034, 937, 113509, 71547, 203672, 220035, 31396, 74893, 54501, 220428, 50791,
    34692, 88731, 24219, 19839, 19562, 192631, 85208, 73585, 127190, 128692, 142385, 129072,
    176987, 34460, 55538, 20438, 87617, 35565, 250171, 122612, 56747, 44471, 30960, 229738,
    238238, 166392, 229849, 142702, 233650, 69984, 11590, 164260, 212026, 218557, 267983, 130446,
    123921, 137825, 257639, 165095, 46432, 76051]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [7343, 132550, 87338, 100470, 24930, 42348, 31137, 64051, 108193, 36061, 100935, 48268, 257099,
    98716, 139881, 937, 127017, 71547, 83724, 31402, 182981, 163862, 50791, 140305, 243194, 34692,
    24219, 19839, 19562, 85210, 54501, 128692, 135408, 34460, 181587, 142497, 35565, 56747,
    114614, 86382, 229738, 166392, 96864, 256005, 142702, 180654, 11590, 164260, 98846, 95302,
    215973, 80873, 259090, 80974, 218557, 121226, 283111, 257639, 98300]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [132550, 87338, 7355, 100472, 24938, 42348, 7594, 154499, 183, 84611, 194366, 30359, 7942,
    106076, 189830, 83724, 936, 127190, 113509, 71547, 27315, 220035, 19839, 106106, 29720, 31402,
    74893, 100935, 54426, 109457, 107654, 198991, 65483, 87617, 155389, 140305, 98846, 85208,
    88861, 54501, 45469, 210537, 128700, 135408, 188735, 181587, 79801, 25227, 250171, 122612,
    194287, 152071, 50791, 86382, 30960, 229738, 229849, 233651, 69986, 165536, 80873, 218557,
    224220, 267983, 121226, 130446, 260674, 272374, 165095, 46432, 91962, 198860]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [132550, 84611, 139881, 134887, 36061, 69053, 100935, 257099, 7905, 211518, 48268, 113509,
    106076, 98716, 83724, 27315, 936, 24585, 54426, 127017, 109457, 198991, 220035, 24219, 29720,
    74893, 19562, 127190, 45469, 65483, 155389, 86382, 140305, 243194, 34692, 19835, 106106,
    192631, 85208, 210537, 163862, 181587, 142497, 87617, 122612, 56747, 194287, 3314, 89322,
    229738, 166392, 256007, 165536, 11590, 98846, 215973, 152445, 140953, 259090, 146282, 224220,
    121226, 191598, 283111, 257639, 165095, 98300, 215943, 68570, 273380]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [47247, 132550, 26145, 7343, 42348, 23905, 108084, 131359, 43554, 35884, 43833, 176196, 24147,
    105915, 64136, 27283, 71497, 26213, 108193, 139881, 139731, 142313, 53917, 30285, 88731,
    210832, 205922, 113483, 215464, 92555, 100935, 64234, 24219, 27429, 48268, 24585, 131413,
    183818, 484, 83724, 242712, 83760, 512, 74382, 126683, 54063, 111231, 257099, 211518, 205745,
    75088, 36061, 466, 182981, 85612, 25024, 8202, 74398, 19562, 76286, 70836, 77140, 19514,
    151743, 27527, 893, 8047, 127017, 200245, 270975, 54471, 24342, 54797, 65406, 109123, 106350,
    31361, 19413, 165254, 88366, 136791, 232905, 1220, 69275, 48295, 47978, 70984, 46827, 119908,
    64446, 163862, 79415, 120600, 177335, 8210, 135358, 161487, 1755, 197493, 75335, 3314, 161667,
    222470, 86382, 102325, 72622, 10390, 99127, 34692, 20975, 28824, 164260, 71292, 13099, 78522,
    1071, 47055, 135408, 77198, 112863, 199291, 55514, 48870, 26617, 3072, 181587, 229786, 79274,
    223450, 198462, 69808, 274520, 129168, 189252, 58609, 89330, 96421, 272609, 243194, 112298,
    114110, 180654, 43303, 98846, 94482, 107086, 85210, 78479, 98883, 172085, 76241, 197596,
    74188, 200657, 194252, 164862, 35565, 44225, 94830, 155389, 206760, 30011, 119282, 83861,
    12067, 145157, 205799, 102125, 129153, 194287, 112105, 125972, 195006, 87499, 66640, 2572,
    44567, 37287, 140305, 183040, 94432, 30503, 2850, 142905, 273642, 28837, 90226, 11590, 136641,
    126052, 203880, 149718, 25621, 152376, 107027, 56497, 164648, 20223, 244368, 58970, 152445,
    283128, 166624, 99352, 166709, 140953, 220630, 227273, 259090, 269441, 207394, 99973, 204848,
    146282, 278258, 162501, 137610, 81268, 270710, 236105, 229691, 121226, 283101, 222691, 224319,
    278673, 283144, 257639, 103617, 130657, 126208, 272931, 103782, 51684, 87923, 256751, 283157,
    248527, 162672, 174209, 164444, 265024, 283173, 126800, 227834, 32335, 195308, 250651, 6505,
    196784, 16307, 250669, 117073, 108422, 237161, 132923, 250775, 283188, 219822, 158898, 283203,
    269713, 283033, 183244, 193945, 42152, 247329, 160534, 205899, 263203, 151374, 148515, 163116,
    209282, 283231, 274339, 273380]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [181187, 35869, 32794, 68793, 78318, 31137, 78677, 87338, 27219, 68778, 150245, 77048, 100470,
    18557, 24930, 24174, 193249, 69059, 113327, 87378, 26237, 24299, 188571, 64051, 94617, 107773,
    18957, 83686, 188537, 190166, 31613, 209805, 203633, 85499, 85562, 19839, 99733, 8881, 7896,
    180312, 24134, 88865, 183610, 111903, 132970, 41216, 183849, 31402, 72094, 937, 192631,
    220228, 43805, 150364, 128692, 118377, 189811, 120434, 228584, 113880, 77286, 190526, 166037,
    229738, 166392, 43852, 1178, 88861, 219020, 188271, 65044, 145255, 222035, 142497, 176764,
    109653, 56102, 142568, 28516, 86085, 250151, 106886, 46092, 114614, 177128, 10333, 72547,
    89491, 96864, 58231, 210703, 110132, 97029, 12664, 283005, 277200, 253842, 178490, 283111,
    30726, 208294, 237605, 241704, 196702, 130877, 241742, 16696]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [0, 181187, 63834, 32794, 68793, 43504, 26142, 31137, 105826, 87330, 18557, 138, 63861, 69059,
    113327, 35959, 64171, 150236, 64051, 24174, 142115, 53931, 188537, 100833, 87378, 121862,
    41216, 27369, 203633, 31613, 188269, 160640, 24134, 69620, 1014, 99733, 937, 192631, 220228,
    189815, 219020, 44011, 65044, 44342, 9652, 72524, 43852, 8601, 48082, 106152, 26487, 120434,
    192738, 156663, 24749, 142497, 69369, 9531, 142568, 89964, 261063, 270701, 229738, 166392,
    96864, 128172, 142702, 225989, 110132, 83882, 223527, 43270, 184676, 235773, 122967, 4736,
    172985, 173880, 208294, 213433, 208515, 52135, 280018, 214675, 253876, 234496, 6491]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [76155, 33851, 0, 26142, 68793, 78318, 31131, 27219, 35539, 121934, 87378, 26237, 24134, 27315,
    937, 111889, 118377, 99732, 74893, 48209, 109457, 18676, 183849, 220035, 29944, 45469, 267253,
    79735, 176764, 72524, 46092, 177128, 10333, 166392, 136569, 136092, 58231, 110132, 223527,
    178490, 283111, 171748, 208149, 30726, 208294, 81982]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [33851, 0, 63834, 43504, 68795, 63861, 24174, 26142, 204264, 142115, 24134, 26237, 121934,
    35539, 190413, 108099, 100833, 35959, 8881, 139818, 211874, 256397, 260713, 69059, 45469,
    225965, 188271, 24749, 9586, 139773, 71134, 937, 48209, 106152, 88861, 43822, 34151, 18676,
    43852, 78902, 48082, 64683, 44011, 28080, 85858, 79735, 2458, 261063, 12244, 10333, 166392,
    110132, 80200, 97029, 126070, 22135, 14768, 30726, 52059, 186147, 237605, 73961, 280018,
    214675, 253876, 234496, 168344, 73356, 249983, 117304, 148172]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [43504, 18350, 42348, 107645, 23885, 193361, 26145, 43554, 138, 181051, 71497, 85499, 53834,
    24174, 142115, 35986, 71535, 27251, 18784, 83703, 47405, 150236, 30342, 113469, 100470, 35959,
    35970, 105901, 100439, 30285, 85612, 108075, 64234, 108193, 64012, 18676, 7616, 134900,
    142313, 83743, 27283, 23986, 24147, 18710, 8202, 135302, 27828, 119853, 64265, 131364, 516,
    64328, 183807, 64342, 466, 18982, 193630, 126683, 47986, 199820, 242250, 121862, 105962,
    127491, 222374, 1111, 45489, 141832, 27706, 48209, 200247, 151687, 54301, 35539, 36303,
    100833, 676, 219446, 151700, 69579, 34043, 99733, 48082, 151447, 182981, 8909, 8822, 215464,
    111312, 33310, 211874, 205745, 188271, 47757, 108266, 212325, 151053, 109017, 70730, 19514,
    1014, 31552, 79015, 200342, 43852, 107711, 30537, 118356, 106350, 19562, 88082, 106320, 25068,
    180420, 34141, 961, 55539, 169608, 132787, 20503, 30833, 172085, 119363, 74188, 1692, 10736,
    216550, 9475, 1729, 192812, 1755, 194252, 69733, 79744, 79415, 119953, 142568, 36948, 176870,
    88952, 212397, 66444, 235578, 169646, 55818, 26797, 9850, 176114, 78479, 132579, 211839,
    55415, 169548, 134752, 128956, 200408, 140495, 113985, 72149, 36527, 206657, 200657, 106562,
    109406, 75306, 218871, 10068, 212546, 114203, 49119, 79281, 114214, 56187, 199043, 9247,
    197466, 34309, 92584, 55760, 33013, 119282, 163892, 12067, 79970, 3314, 250151, 66662, 44482,
    57948, 102801, 4023, 114614, 74216, 44616, 28721, 122334, 41650, 181661, 128961, 9433, 71961,
    169577, 235155, 2240, 223494, 9531, 34263, 72391, 69827, 21537, 240080, 92921, 145157, 206787,
    199555, 200751, 133253, 2519, 169995, 125968, 84845, 37722, 2577, 11242, 96421, 177058,
    270701, 102241, 102283, 28691, 212448, 25345, 101790, 114827, 3580, 114110, 89569, 96864,
    90123, 183044, 128172, 2882, 127273, 46669, 70007, 21950, 110132, 83882, 11590, 195546,
    211941, 98832, 21064, 12664, 84113, 44784, 110905, 106481, 200896, 231592, 3922, 25639, 12877,
    58580, 2015, 192738, 156663, 223407, 71866, 134543, 98887, 3230, 200716, 46949, 56300, 88546,
    50109, 12908, 98948, 50681, 262756, 254646, 37155, 30629, 88495, 12244, 28679, 120036, 90053,
    50807, 77616, 187601, 176917, 129389, 41714, 3589, 20878, 2751, 94432, 26864, 151091, 34692,
    75366, 102464, 3761, 71257, 142915, 11567, 177228, 140842, 166060, 22103, 58481, 11682,
    136723, 94482, 98875, 240810, 44342, 3976, 127609, 25361, 95224, 110865, 90111, 164232,
    120678, 120109, 31765, 43270, 110163, 149718, 83925, 99228, 38072, 78532, 10590, 58859,
    201129, 250222, 281528, 132847, 271794, 134624, 283243, 201207, 271357, 269018, 115117,
    191018, 214510, 233930, 272688, 90639, 277238, 97197, 115172, 273447, 222996, 13326, 283046,
    166682, 90708, 38201, 231244, 80934, 235773, 157327, 122967, 168928, 229550, 273183, 246318,
    235853, 90934, 140974, 90944, 250352, 42723, 250372, 166774, 164755, 223878, 31018, 283256,
    228663, 137263, 212950, 283268, 223908, 250441, 77977, 268260, 100008, 103017, 238984, 150959,
    103053, 113415, 273744, 190208, 280252, 272801, 14635, 249204, 107939, 32171, 239046, 272830,
    155055, 276648, 265347, 196406, 283284, 167050, 152997, 130297, 283309, 118708, 51300, 246737,
    249276, 283323, 278809, 271854, 260426, 219940, 178325, 237400, 14769, 251410, 215266, 202078,
    273536, 210240, 218695, 236159, 227437, 173880, 283339, 119804, 178490, 111752, 283344,
    283144, 269262, 257639, 111497, 231892, 264257]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [103605, 251463, 61136, 279361, 231949, 22990, 211310, 128333, 263040, 137942, 196616, 73194,
    255112, 224534, 251509, 196658, 138032, 84366, 263060, 242561, 51709, 271660, 248480, 103868,
    191704, 213326, 239158, 256751, 283374, 275232, 23125, 271310, 221341, 143468, 193035, 186029,
    124394, 249820, 282849, 52092, 213462, 126796, 251547, 234438, 237657, 147591, 52222, 245192,
    174209, 164444, 211787, 280018, 214675, 52300, 182061, 230339, 238328, 193312, 178995, 260880,
    124636, 189775, 127141, 150692, 141380, 250651, 208731, 219187, 252682, 116945, 250669, 6730,
    247139, 280071, 167364, 61945, 196875, 109436, 16532, 183114, 219221, 104707, 224857, 243796,
    220155, 272309, 275370, 273502, 16806, 217838, 217849, 110643, 82794, 283381, 121509, 183244,
    52702, 75979, 52762, 256868, 225738, 247329, 127482, 148172, 243003, 52827, 70473, 265958,
    189086, 221646, 248615, 243887, 162984, 153984, 199767, 150148, 204375, 261789, 245430,
    257278, 160532, 205899, 263203, 221766, 266582, 223069, 236609, 225766, 209282, 199909,
    234899, 84543, 141536, 17337, 245921, 139097, 245967, 150196, 91798, 218025, 246086, 83401,
    263713, 154275, 278787, 203432, 255465, 92182, 95848, 87110, 118141, 18117, 180102, 283394,
    203534, 41147, 73507, 18254, 92396, 187445, 265075]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [188523, 23893, 53767, 70599, 23857, 68818, 7343, 27160, 47273, 105815, 31125, 203633, 18557,
    113327, 87378, 193388, 47324, 53849, 120485, 87338, 83724, 30820, 183197, 69059, 33180,
    125772, 53931, 18842, 30271, 78829, 64171, 192584, 74029, 64051, 41216, 85541, 45444, 370,
    24134, 41338, 74699, 36018, 71660, 484, 8095, 550, 24244, 133213, 71805, 135044, 47547, 70892,
    33555, 33948, 24585, 8047, 258963, 259998, 87323, 48151, 27369, 121887, 190166, 88731, 1070,
    200188, 139979, 54847, 175454, 151651, 70836, 128078, 48341, 27501, 206418, 176528, 183939,
    273422, 144300, 36889, 79274, 71632, 24563, 28077, 211388, 237244, 139807, 160640, 88512,
    77336, 41584, 8601, 48162, 24219, 71913, 8210, 200293, 205998, 257364, 216077, 72117, 228586,
    112905, 84727, 135667, 83833, 65007, 122039, 113728, 9545, 135524, 56102, 101045, 108563,
    195591, 161407, 89840, 80046, 136603, 140378, 25588, 8328, 71809, 937, 48275, 131437, 31509,
    19457, 189815, 28080, 71950, 10613, 75289, 69677, 206036, 73668, 211347, 42517, 46593, 112863,
    152187, 172019, 74048, 108486, 142413, 195508, 10175, 32996, 188603, 37070, 56781, 49368,
    92905, 184399, 74501, 75317, 190902, 2651, 44567, 93014, 243194, 244757, 109766, 74544,
    248934, 93085, 172919, 58286, 58303, 169915, 78522, 145572, 78381, 21241, 135358, 85984,
    216133, 94145, 69347, 200013, 48637, 101228, 37046, 220296, 177408, 66485, 258980, 12004,
    79922, 150900, 190483, 195716, 252832, 80359, 128110, 195006, 50258, 154806, 190799, 66726,
    136484, 166394, 200861, 121025, 10390, 114478, 183412, 72689, 225989, 195764, 184443, 122389,
    154823, 177461, 247738, 96625, 172777, 197695, 226642, 136251, 121594, 126106, 37570, 242431,
    115080, 268660, 242474, 269988, 146159, 146197, 170469, 269441, 269857, 165624, 185325,
    273769, 176064, 14846, 247454, 224360, 208121, 111801, 160792, 107233, 224391, 143282, 103782,
    224607, 124302, 213433, 241601, 104107, 52135, 208538, 162672, 112647, 196764, 16096, 138233,
    179079, 239308, 186453, 138518, 160281, 253391, 265573, 224992, 62452, 210471, 253951, 186821,
    100063, 172435, 163116, 53257, 17441, 167840, 98419, 187252, 242024, 204246, 18260]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [181187, 35869, 18374, 76167, 63834, 32794, 31137, 35404, 63882, 64115, 74162, 63991, 74410,
    188537, 150245, 70710, 76817, 100694, 169492, 79025, 260712, 42845, 8404, 189859, 19425,
    169110, 206454, 71782, 43111, 68863, 92555, 204536, 36121, 70902, 951, 500, 219020, 65044,
    45537, 260110, 1126, 87352, 192631, 107796, 96125, 269105, 55396, 125847, 1677, 2270, 119128,
    49935, 219480, 58604, 109411, 28509, 98928, 92722, 74480, 114079, 89430, 96825, 46633, 50401,
    37821, 114811, 13060, 37360, 58377, 97000, 66972, 155561, 235652, 283420, 244855, 77945,
    255917, 5605, 116312, 272960, 208579, 6491, 126383, 82649, 218765, 153688, 117733]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [0, 47224, 35360, 23905, 47260, 176196, 139731, 35404, 96076, 109115, 63882, 78337, 211558,
    42374, 100096, 194701, 169492, 74410, 8460, 19425, 19263, 74162, 43822, 68863, 150245, 70710,
    35425, 106543, 500, 225904, 135109, 54617, 71782, 8647, 45537, 70902, 54018, 951, 149243,
    30555, 65044, 125847, 55211, 109515, 10798, 9652, 58604, 74480, 114079, 12958, 261063, 195641,
    50401, 3507, 70046, 121733, 155561, 273584, 38418, 5605, 258556, 88438, 73961, 73307, 272978,
    121338, 82527, 6491, 82649]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [0, 181187, 68793, 76167, 63834, 23905, 31137, 176196, 188537, 100096, 190413, 79025, 65044,
    92555, 42845, 65406, 70902, 69275, 106543, 500, 135109, 219020, 89430, 223527, 150245, 1126,
    87352, 951, 192631, 8020, 30555, 64837, 227043, 254383, 55396, 219848, 1669, 48959, 49935,
    28509, 74480, 261063, 173492, 3507, 114811, 25380, 58186, 260110, 66953, 97000, 66972, 201179,
    268008, 38418, 4736, 236105, 272960, 283015, 6491, 195308, 158793, 252164, 153688]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [0, 35360, 76167, 203616, 63834, 23905, 188552, 36008, 139731, 96076, 176196, 77439, 43911,
    78337, 190413, 100096, 74162, 43673, 35425, 19263, 181482, 139773, 63983, 69275, 8460, 106152,
    225904, 135109, 211338, 54869, 43822, 30623, 109515, 9652, 195641, 50415, 106543, 54617,
    55845, 45537, 55396, 125847, 58604, 122129, 75179, 114079, 152038, 261063, 3425, 3507, 11535,
    166149, 2963, 201179, 268008, 283425, 38418, 4736, 258556, 73961, 73307, 143503, 74295,
    153688]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [0, 188523, 35364, 53765, 7343, 63834, 23905, 27160, 63882, 31125, 203633, 113327, 87338,
    139881, 159832, 47273, 33176, 78337, 74842, 53931, 192584, 69059, 205230, 74029, 176196,
    18842, 180275, 181482, 181409, 78829, 210839, 36008, 96076, 64171, 88745, 35425, 550, 199279,
    135044, 484, 193389, 43144, 214268, 24244, 256379, 8095, 424, 8047, 502, 74100, 175454, 70836,
    100777, 94671, 154500, 34071, 194701, 75075, 19263, 183939, 41216, 43673, 24134, 63983,
    131576, 1286, 48341, 20278, 225904, 211518, 151651, 601, 176528, 74162, 139807, 8328, 77056,
    100096, 24585, 19074, 189166, 135109, 30555, 54617, 31509, 211338, 205998, 20247, 112146,
    1309, 43911, 187481, 54869, 160654, 8647, 43822, 240221, 163887, 8601, 70892, 71805, 71809,
    26341, 1220, 33948, 71913, 64458, 106152, 106543, 200293, 734, 71950, 181073, 248015, 135667,
    46577, 109535, 133000, 195593, 195613, 9198, 9202, 169800, 50852, 85541, 71632, 133213, 48151,
    24563, 54018, 183754, 8460, 48275, 47978, 8210, 113667, 84727, 268087, 211347, 219848, 79663,
    94758, 65521, 111681, 125847, 9545, 144973, 119740, 56102, 108563, 9652, 190902, 152038,
    80414, 50415, 101729, 3507, 106917, 136603, 120070, 235552, 140367, 140378, 25588, 145580,
    149243, 215718, 189815, 28080, 142463, 72136, 46593, 77219, 152187, 36889, 66358, 69347,
    10752, 55258, 214898, 150767, 109515, 48637, 212713, 75126, 205393, 177408, 258980, 58604,
    89840, 88607, 248037, 190483, 125876, 129033, 11144, 66559, 80359, 114079, 12958, 251111,
    261063, 173492, 195641, 272608, 44567, 3425, 10335, 136484, 187543, 42584, 243194, 121025,
    142681, 248934, 37411, 114478, 172919, 58286, 225989, 195764, 58303, 184443, 11535, 70046,
    206847, 96625, 31801, 133796, 166149, 190877, 140395, 2963, 75406, 10601, 273584, 90498, 4345,
    97212, 242474, 4488, 97301, 261220, 268008, 283425, 38418, 4736, 160961, 177899, 137274,
    244855, 191304, 283449, 229995, 280228, 127313, 222674, 130420, 221156, 81865, 39402, 103782,
    213433, 15700, 208515, 258556, 191844, 52150, 208538, 88438, 124523, 73961, 239232, 73307,
    112647, 175770, 241742, 269973, 168344, 121320, 160281, 265573, 7136, 82898, 167602, 214745]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [23893, 70599, 47224, 23857, 68818, 47260, 78699, 87378, 106005, 45444, 53849, 68993, 139731,
    19425, 26394, 30271, 68863, 258963, 71782, 128078, 74410, 211388, 169492, 216133, 42374,
    30820, 83724, 183197, 139773, 70710, 131437, 65065, 165241, 73668, 122039, 142413, 10175,
    74501, 216588, 80852, 104333, 138233, 82649]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [7278]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [23893, 70599, 203616, 23857, 68818, 53849, 188552, 139731, 45444, 176223, 176560, 30820, 83724,
    139773, 71660, 64051, 53997, 77439, 48849, 69275, 211388, 109766, 190413, 183197, 74699,
    47734, 65065, 75281, 85984, 216133, 120827, 101045, 79923, 86202, 86208, 80046, 226642,
    121594, 219924, 52105, 104333, 258314, 138233]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [33851, 210822, 47260, 30820, 78699, 204511, 106005, 230993, 188552, 53979, 26358, 26394, 77439,
    48849, 70805, 113723, 188953, 54091, 205379, 108486, 183197, 384, 8112, 198865, 71782, 47734,
    195792, 86202, 66654, 46626, 136013, 44330, 258314, 52457, 228247]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [0, 188523, 203616, 7343, 76167, 63834, 23905, 68818, 105815, 63861, 27160, 43522, 33180,
    139881, 78829, 69059, 190413, 176196, 139731, 120485, 188552, 183197, 212, 18725, 139773,
    105915, 550, 175454, 78337, 83724, 484, 8047, 231210, 71660, 1126, 225965, 211518, 70836,
    64837, 183939, 128049, 94704, 88781, 237219, 194397, 54592, 127017, 19413, 151651, 206418,
    54797, 198865, 8020, 135109, 54869, 256397, 100096, 33948, 30555, 260713, 69275, 74699, 64458,
    30623, 119740, 24538, 1220, 27429, 85210, 106152, 8210, 24407, 78371, 36889, 24749, 34151,
    108486, 142413, 164862, 3251, 9652, 173492, 50852, 133213, 24219, 106543, 47978, 24585,
    135358, 135408, 77198, 98721, 206036, 231017, 101287, 9957, 101045, 211602, 75179, 76593,
    3425, 21714, 86382, 3507, 24813, 229820, 244757, 142905, 41776, 273642, 206847, 164260,
    197695, 140378, 166149, 46982, 145572, 101934, 3937, 71632, 33555, 44029, 141873, 94145,
    219848, 135667, 112863, 199291, 136783, 190695, 79725, 9504, 109971, 258980, 122129, 89842,
    12004, 79922, 92905, 129153, 66640, 44471, 251111, 261063, 131988, 272609, 44567, 112991,
    101729, 114811, 200861, 243194, 142681, 109766, 136092, 25380, 58186, 156995, 99127, 21931,
    34337, 69941, 225985, 195764, 79547, 184443, 140814, 28837, 66953, 71282, 97000, 136667,
    169915, 22135, 184467, 78522, 50538, 126106, 184676, 157169, 201338, 268008, 235795, 73841,
    140953, 220630, 210729, 170469, 227273, 4736, 283471, 283420, 223901, 204848, 236105, 15355,
    103782, 61348, 25946, 87923, 270428, 227764, 246929, 124460, 186147, 259267, 127380, 213487,
    73961, 239232, 265839, 126800, 283015, 121320, 258314, 6505, 196853, 143610, 40035, 250775,
    62018, 127422, 217704, 239424, 110560, 110576, 217809, 225000, 159010, 125026, 253951, 42152,
    138982, 263991]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [53767, 23857, 26142, 132550, 203633, 47273, 18557, 64292, 193388, 74029, 87330, 87378, 113327,
    176239, 26213, 53931, 211371, 53849, 8095, 205922, 64136, 24244, 176528, 36008, 92555, 78807,
    24134, 8328, 65406, 211558, 128078, 109535, 64051, 64171, 8601, 71809, 131437, 211388, 227043,
    232905, 87352, 937, 951, 48341, 121887, 160640, 28080, 122039, 2319, 195613, 89430, 102325,
    90226, 70892, 100935, 189815, 205998, 21241, 135405, 85984, 152187, 113728, 9545, 10175,
    74480, 30451, 2655, 57019, 49706, 37287, 72622, 37368, 58286, 235552, 140367, 136715, 50566,
    195906, 201179, 146159, 278852, 269441, 207394, 165624, 61168, 133502, 213433, 208515, 208538,
    241742, 6491, 195308, 179079]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [53767, 23857, 35364, 203633, 47273, 31125, 193389, 74029, 113327, 87338, 192584, 53931, 18842,
    211363, 20278, 73632, 8095, 53849, 36008, 24134, 1286, 24244, 176528, 35425, 198991, 47734,
    139807, 160654, 205379, 109535, 64051, 70892, 77439, 71809, 131439, 74100, 215718, 211338,
    79027, 734, 240221, 163887, 195613, 85541, 64171, 8601, 48849, 77056, 937, 48341, 211388,
    205998, 28080, 8647, 10613, 9549, 125876, 195641, 49706, 58286, 235552, 181482, 20247, 8328,
    24563, 8460, 48275, 71913, 43822, 21241, 55845, 135405, 216133, 46593, 152187, 120827, 109515,
    48637, 152038, 33321, 50415, 57019, 136484, 50478, 93085, 58303, 11535, 154823, 90226, 140367,
    96639, 154837, 25588, 31801, 190869, 283425, 176064, 283475, 81865, 39402, 213433, 208515,
    258556, 52105, 52150, 208538, 196697, 112647, 175770, 241742, 16096, 61972, 143599, 210471,
    167602]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [33851, 128594, 23857, 68795, 132550, 47247, 26142, 204264, 125772, 205922, 53958, 53849,
    193388, 24342, 384, 211371, 109535, 88026, 78807, 43837, 142342, 65406, 937, 100935, 47734,
    9586, 113483, 232905, 8328, 87352, 8881, 28080, 85858, 109626, 90226, 176408, 71913, 48295,
    120584, 48637, 108588, 122468, 102125, 21605, 74480, 152038, 66703, 216201, 89430, 21730,
    35666, 102325, 37287, 141983, 86527, 80200, 126070, 136715, 56497, 155674, 107086, 2963,
    176064, 29073, 156038, 16096, 195308, 16307, 179079, 283033, 105021]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [210822, 26142, 35364, 203633, 35406, 47273, 100451, 31125, 180239, 212307, 127062, 95966,
    73580, 113723, 211338, 20278, 36008, 384, 176223, 8601, 73632, 209819, 205379, 211861, 88026,
    18842, 181095, 113667, 259809, 24342, 35884, 134954, 113483, 70892, 71134, 120428, 176375,
    211388, 47734, 9590, 164288, 35425, 48849, 77056, 131439, 161348, 734, 10613, 85858, 109626,
    9549, 102125, 195641, 49706, 235552, 99193, 21136, 902, 20247, 71805, 34053, 100935, 8460,
    205998, 21241, 145257, 94758, 46595, 152187, 135716, 74048, 9106, 56102, 119975, 56133,
    136791, 9202, 242088, 44405, 152038, 66703, 49552, 181214, 10333, 250182, 56980, 175903,
    11398, 126904, 57275, 102916, 141979, 80200, 154837, 10556, 13099, 90494, 191141, 283492,
    176064, 283475, 61168, 81865, 208431, 15664, 134157, 15739, 52105, 52150, 196697, 112647,
    175770, 43002, 198687, 126634, 32496, 132533]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [0, 188523, 35364, 203616, 210822, 76167, 63834, 23905, 31125, 203633, 47273, 78337, 74834,
    33180, 205230, 139731, 193389, 176196, 190413, 180239, 120485, 188552, 134954, 212, 36008,
    35425, 181482, 18842, 384, 88745, 199279, 53997, 550, 139773, 43144, 73632, 127062, 24244,
    8095, 100606, 111241, 74100, 424, 85541, 160597, 176223, 113723, 7726, 127021, 41374, 198865,
    225904, 120428, 30555, 161348, 205998, 47734, 134776, 18725, 24042, 77056, 94671, 20278,
    135109, 211338, 55016, 151649, 64837, 79027, 211861, 71805, 189152, 215718, 54676, 139807,
    734, 205379, 131576, 1286, 64458, 34071, 112146, 113667, 54869, 163887, 8601, 70892, 20247,
    77439, 48849, 26341, 19063, 181095, 106131, 100096, 183754, 106152, 1309, 94704, 43822,
    113806, 108486, 9549, 145090, 108573, 212713, 250182, 3515, 50852, 48111, 106319, 1220, 69275,
    33938, 48341, 106543, 55826, 10613, 135358, 94145, 254236, 211574, 231017, 94758, 233703,
    111681, 86031, 26737, 10752, 144973, 119740, 56102, 9610, 211602, 9202, 58604, 169800, 102738,
    131988, 163933, 195641, 272609, 44567, 101729, 75356, 136050, 237998, 216103, 140779, 235552,
    99193, 141979, 25588, 166149, 108397, 50897, 3937, 8172, 69207, 34053, 8460, 74699, 47978,
    181073, 25089, 131663, 98721, 268087, 145257, 219848, 135667, 128977, 152187, 36889, 135716,
    69710, 26617, 87590, 109515, 101228, 121984, 75126, 205407, 50017, 57771, 239854, 258980,
    50060, 198325, 232685, 86202, 163847, 194285, 242088, 129033, 11144, 66559, 152038, 66640,
    45553, 3331, 80414, 50323, 3425, 10333, 175903, 11398, 142681, 34337, 225985, 11535, 66932,
    102916, 206847, 155356, 96639, 21032, 154837, 199631, 106465, 44330, 126106, 160102, 140943,
    31977, 10601, 122760, 233776, 207088, 95451, 273584, 122837, 13256, 173612, 272025, 268008,
    136945, 210729, 197782, 207354, 283492, 4736, 283471, 283420, 283449, 170739, 217295, 225797,
    283510, 176064, 283532, 5510, 147035, 279992, 81865, 198588, 221191, 39402, 217499, 15664,
    208515, 52105, 259277, 52150, 15895, 73961, 196697, 112647, 175770, 258314, 23174, 43002,
    198687, 219718, 82824, 120788]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [53767, 7343, 68818, 105815, 192584, 113327, 139881, 53931, 69059, 74029, 78829, 105915, 43522,
    96076, 43673, 8047, 160654, 83724, 211518, 175454, 9198, 64171, 194397, 54617, 176528, 74162,
    133213, 8328, 8020, 70836, 28080, 8647, 79663, 46577, 65521, 30623, 109535, 76593, 244757,
    140367, 140378, 145572, 183197, 48151, 48275, 189815, 183939, 71950, 219033, 55845, 211347,
    46593, 112863, 125847, 150767, 48637, 122129, 89842, 10974, 79922, 92905, 75179, 50415,
    112991, 136013, 136484, 243194, 30503, 195764, 58303, 70046, 31801, 133796, 97057, 190869,
    219924, 130420, 103782, 138086, 213433, 213487, 124523, 239232, 16096, 143610, 32496, 167602,
    263991]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [33851, 53765, 47252, 35406, 69059, 42358, 74411, 74029, 100451, 53979, 181409, 212307, 160654,
    96076, 78829, 26358, 26386, 53931, 70805, 113496, 209819, 74162, 195792, 100630, 109477,
    28080, 8647, 56133, 9198, 31801, 145572, 183193, 154500, 88731, 1243, 8112, 48268, 71913,
    183939, 46593, 125847, 45949, 36942, 195593, 28201, 102075, 200758, 30505, 195764, 58303,
    70046, 140367, 190869, 103276, 249292, 173289, 103782, 138086, 213433, 124523, 239232, 16096,
    280097, 236536, 121498, 32496, 7136, 167602]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26142, 42358, 7343, 139727, 105815, 68818, 100451, 35406, 69059, 74411, 105915, 212307, 88026,
    78829, 194397, 8033, 83724, 181454, 231210, 259809, 24342, 54797, 36093, 209819, 256397,
    95952, 902, 71134, 24384, 70836, 85858, 238200, 56133, 76593, 136013, 244757, 145572, 183197,
    73580, 85210, 131439, 183939, 20319, 46595, 74048, 9106, 10974, 79922, 75179, 102075, 66703,
    197651, 181214, 50415, 243194, 195764, 140814, 136190, 97057, 184676, 140953, 212977, 219924,
    110378, 137905, 103782, 208431, 15739, 239232, 283013, 195298, 121498, 32496, 254061, 276331]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [33851, 139727, 26142, 35406, 42358, 27315, 100451, 212307, 53979, 181409, 181454, 26358,
    109477, 26386, 74411, 189702, 19441, 209819, 28080, 195792, 256397, 26552, 71139, 24384,
    113496, 100812, 100630, 85858, 238200, 56133, 154500, 902, 106522, 45690, 1243, 48268, 131439,
    183939, 125847, 48444, 205257, 118442, 28201, 102075, 200758, 66703, 156786, 197651, 136013,
    30486, 46651, 30505, 58303, 70046, 190869, 244954, 249292, 110378, 137905, 280831, 208431,
    15739, 124523, 68013, 195298, 208853, 121498, 32496, 68311, 167602, 276335]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [0, 78318, 31131, 68795, 27160, 26142, 132550, 107647, 63861, 26213, 150236, 121796, 159832,
    142113, 83724, 27219, 105915, 205922, 36018, 210832, 26237, 43837, 142313, 27315, 29663, 370,
    18676, 7616, 134776, 18710, 43053, 29681, 232905, 105962, 111889, 30797, 8033, 197452, 127491,
    35539, 120429, 893, 8346, 131364, 144881, 134985, 43144, 242712, 127017, 108099, 36179,
    211556, 109457, 111231, 139818, 225965, 64639, 54746, 144249, 30805, 48209, 36303, 121934,
    109123, 100935, 144391, 46827, 128040, 19211, 194824, 144940, 205745, 36399, 198299, 1071,
    128049, 85208, 19075, 211388, 198991, 26407, 24342, 64687, 106185, 183849, 71646, 19835,
    106106, 8432, 252825, 43822, 27308, 120434, 87352, 71913, 1262, 42845, 74893, 88861, 135656,
    57682, 79715, 205269, 194252, 9170, 49140, 27527, 78479, 238614, 80272, 79607, 161455, 200386,
    56537, 181587, 240742, 79707, 79735, 9549, 9586, 10206, 37637, 1532, 31225, 65483, 235455,
    211574, 161953, 247518, 200919, 2212, 1714, 190178, 36674, 49909, 9149, 3251, 136791, 2458,
    36973, 176844, 69246, 95988, 55436, 172085, 48420, 200521, 9106, 197493, 239808, 79295,
    150506, 127775, 28509, 190483, 79945, 129168, 189252, 11088, 3322, 237101, 58609, 89330,
    106876, 72455, 161667, 31906, 96421, 80050, 50396, 267943, 10333, 20828, 74216, 136073, 33268,
    58076, 58175, 142870, 37368, 2854, 28775, 77692, 28791, 30981, 3761, 41776, 90257, 141983,
    98817, 157029, 197704, 110163, 37509, 90306, 203880, 36814, 22103, 11631, 180659, 21111,
    152376, 56497, 57586, 57640, 66165, 2978, 108588, 72427, 79856, 49382, 122240, 109045, 25294,
    98928, 133253, 157044, 211910, 102125, 129153, 194287, 28542, 171992, 66640, 86085, 168651,
    2562, 65302, 44482, 57948, 2577, 102794, 134243, 156961, 235108, 86382, 90076, 215037, 157060,
    72591, 136846, 89491, 183040, 250206, 30503, 93084, 122352, 89624, 142905, 106998, 57247,
    216727, 233651, 270258, 165536, 102500, 210031, 66024, 136196, 84082, 66070, 142233, 11665,
    78522, 34384, 50566, 140395, 107086, 45719, 35751, 222865, 112874, 145282, 28200, 28001,
    107895, 154644, 166097, 57019, 122290, 93958, 21825, 58723, 162095, 20924, 151101, 34337,
    183654, 99173, 184546, 136641, 219860, 226053, 142211, 109236, 204277, 164648, 42717, 3911,
    226073, 212040, 244358, 201129, 250218, 240969, 282987, 244368, 115080, 201198, 274218,
    119679, 254792, 67274, 58970, 191019, 59015, 13247, 267377, 210718, 90699, 115332, 80934,
    173579, 157266, 261216, 166740, 220630, 181236, 246304, 4653, 142998, 278852, 227286, 259766,
    13712, 266763, 170495, 253842, 238769, 235949, 204862, 137274, 165624, 275547, 235985, 212968,
    219674, 41993, 177956, 278258, 91061, 14094, 274085, 271987, 123388, 241225, 240097, 141123,
    269574, 43429, 81227, 268277, 213014, 25769, 283536, 270710, 170717, 29016, 115612, 123583,
    253005, 137771, 50957, 275582, 173805, 249869, 283566, 25799, 113415, 283574, 225435, 225876,
    123712, 257553, 107939, 272146, 278026, 277726, 227410, 199879, 81531, 224220, 283592, 283608,
    111176, 242171, 249240, 81634, 75769, 249276, 202030, 85073, 130356, 188854, 14768, 236105,
    229691, 273536, 51447, 121226, 14889, 81767, 60694, 222691, 170940, 236159, 169303, 283621,
    280764, 250532, 243559, 267614, 244220, 126521, 214847, 22833, 215325, 39191, 39221, 264300,
    227458, 260674, 172366, 27037, 283144, 116231, 236351, 281784, 158474, 276383, 156038, 119578,
    210352, 30726, 147082, 190036, 130719, 279513, 116422, 61317]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [81982, 283643, 279466, 254738, 275708, 29169, 283658, 29192, 15566, 51923, 247954, 162593,
    248527, 52047, 52059, 168443, 237605, 280312, 147460, 186222, 256350, 70360, 15915, 276408,
    283672, 249554, 279127, 6319, 191976, 283013, 276396, 116881, 196776, 127141, 195308, 104377,
    165024, 104394, 32379, 283689, 252652, 245247, 160826, 227950, 138355, 127152, 199316, 280071,
    132923, 117104, 208869, 278519, 183112, 202740, 250788, 219822, 196941, 144741, 138635,
    282909, 217824, 68286, 141533, 229204, 193945, 82968, 143798, 52874]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [76155, 76167, 23857, 47247, 188521, 35884, 23905, 53849, 69053, 105903, 193249, 125772, 68826,
    83743, 64136, 160566, 113483, 53997, 47583, 215099, 8058, 160597, 74378, 199968, 189643,
    78819, 200247, 118293, 7594, 24119, 54426, 132824, 106076, 220228, 64188, 1220, 176412, 27725,
    113623, 69562, 29944, 24547, 936, 33525, 75037, 64234, 69579, 29720, 69275, 33310, 76815,
    45489, 70984, 54661, 227057, 36121, 70730, 220035, 27706, 127190, 45469, 142149, 144415,
    206036, 168425, 114024, 48521, 1165, 25024, 43980, 119932, 1325, 47978, 19713, 24407, 150364,
    78381, 19413, 96125, 87545, 71961, 101106, 159918, 48446, 231220, 2295, 145048, 85602, 100919,
    8202, 54301, 211371, 8210, 25077, 85228, 113880, 89034, 77286, 87426, 140462, 20319, 134543,
    98883, 145255, 254238, 176685, 267253, 19930, 118506, 1704, 192802, 155514, 279793, 272609,
    72622, 133194, 99127, 194949, 229831, 184443, 226021, 90226, 165559, 98846, 155571, 99884,
    155674, 177381, 200203, 106350, 75075, 129072, 113728, 28367, 3072, 74424, 198968, 49843,
    12033, 249781, 92707, 274520, 74501, 37700, 92980, 80015, 129226, 195521, 256069, 193651,
    96394, 88495, 269840, 66726, 177128, 30960, 112991, 212646, 175028, 37840, 102325, 136532,
    3687, 101808, 58330, 66953, 43303, 172777, 149718, 42927, 87748, 94486, 22253, 89817, 58520,
    3920, 93264, 268648, 269135, 177563, 277200, 263731, 191096, 201250, 250278, 234074, 123036,
    99409, 149825, 222894, 137407, 201676, 165651, 203907, 180755, 274761, 265684, 43451, 214512,
    137678, 60409, 85339, 173040, 107221, 263584, 217318, 81731, 283101, 207999, 233070, 261470,
    236245, 5804, 39272, 232778, 208149, 224457, 272931, 116490, 124216, 256751, 267660]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [181187, 46505, 68778, 183, 205333, 35445, 154499, 77048, 85562, 78807, 26260, 199, 175, 30359,
    204504, 24055, 54592, 92555, 128700, 71535, 113469, 85134, 223364, 118377, 31632, 74066, 1178,
    88865, 44103, 951, 194028, 64328, 7726, 54725, 227098, 73832, 96031, 99732, 33948, 1466,
    133231, 26616, 55203, 176764, 72192, 140305, 229849, 114459, 182604, 58231, 69927, 247722,
    145223, 279537, 90639, 256496, 279357, 170544, 270133, 152976, 267983, 245005]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [134855, 205333, 43522, 87378, 85562, 105815, 68778, 139881, 175, 77048, 78807, 26260, 54592,
    92555, 24055, 78972, 951, 121862, 71535, 113469, 24286, 194028, 64328, 211518, 8909, 118377,
    95966, 33948, 223364, 102260, 69927, 30291, 99732, 54725, 85984, 155342, 55203, 176764, 83861,
    89322, 72192, 140305, 243194, 10390, 136568, 229849, 58231, 110132, 247722, 145223, 279537,
    152445, 13326, 140953, 31018, 137473, 152976, 217270, 267983, 255580, 87923]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [118, 183, 134855, 74664, 35445, 68778, 85562, 154499, 78807, 35958, 95978, 26260, 204504, 199,
    190385, 121862, 78972, 24055, 951, 95966, 128700, 36425, 79596, 19877, 204522, 105937, 24141,
    85134, 74066, 99732, 44103, 194028, 8909, 118377, 227098, 181106, 27399, 30420, 54725, 160023,
    26616, 48535, 176764, 79984, 193578, 215164, 114826, 229849, 114459, 182604, 58231, 126070,
    73832, 145223, 279494, 13326, 128223, 254690, 227212, 123043, 170544, 268242, 270133, 240341,
    283707, 152742, 227351, 146820, 267983, 175958, 198589, 147100, 124230]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [118, 134855, 43522, 139881, 105815, 35958, 95978, 204504, 121862, 36208, 33948, 7873, 74044,
    24286, 1036, 45640, 54869, 113459, 34027, 64452, 132770, 211518, 36425, 79596, 95952, 204522,
    18692, 99732, 30420, 223364, 8909, 127527, 85774, 142463, 169608, 26616, 102260, 194029,
    27399, 47867, 19877, 113955, 1755, 83861, 205414, 250190, 72192, 243194, 136568, 90247, 90683,
    128223, 227212, 31018, 170544, 214956, 268242, 91150, 180739, 240341, 240400, 73928, 267983,
    25849, 277449, 275659, 175958, 255580, 84397, 124230]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [33851, 76167, 188521, 23857, 47247, 43504, 139881, 68826, 23905, 176196, 33180, 139731, 43896,
    190413, 125772, 43608, 105815, 108193, 78819, 160597, 225946, 200245, 484, 83743, 211187,
    95966, 113483, 183939, 1220, 206441, 85602, 69275, 64234, 70730, 8210, 54661, 113459, 45469,
    76815, 237219, 70836, 142819, 29944, 8202, 194029, 24407, 8909, 64837, 54797, 3271, 176412,
    33948, 54301, 194397, 24585, 8881, 48444, 55203, 192802, 101193, 108486, 48268, 74699, 28082,
    26617, 3072, 135773, 1729, 198968, 1755, 256397, 272609, 4138, 140305, 243194, 136532, 10390,
    209955, 22253, 155674, 48295, 134817, 112863, 36552, 164848, 237252, 102691, 122468, 74501,
    112105, 125972, 37700, 92980, 44462, 71216, 66703, 49539, 12244, 177096, 122680, 58627,
    112991, 175028, 120995, 244757, 136568, 3683, 99127, 160011, 69927, 78504, 184443, 10495,
    66953, 90226, 80200, 94954, 98846, 149718, 42927, 58814, 155571, 73114, 276356, 107221,
    191506, 29073, 283101, 271317, 283724, 185882, 272931, 255580, 87923, 191745, 187859, 124460,
    259937, 162639, 158684, 208539, 116730, 188661, 124535, 265428, 261602, 82420, 168344, 6460,
    196784, 208749, 39904, 247112, 52490, 233095, 109436, 250775, 228041, 23325, 225000, 263955,
    42152, 148172]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [76155, 42348, 53849, 105901, 215091, 92555, 139773, 78807, 106076, 139989, 193249, 54426,
    71535, 64136, 69579, 951, 223364, 119908, 74188, 220035, 1165, 24219, 19245, 71961, 200657,
    19930, 159918, 145048, 118293, 47986, 64328, 75037, 267253, 118506, 256069, 37840, 72622,
    112298, 229831, 58330, 226021, 247722, 172777, 99884, 118722, 81731, 207999, 271116, 224319,
    15077, 5804, 264620, 208149, 256751]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [78337, 42348, 128594, 24174, 43554, 53849, 71535, 78729, 384, 139773, 466, 139989, 182981,
    211874, 109535, 204522, 88026, 142342, 65412, 100833, 220035, 24219, 64458, 106152, 142149,
    119908, 57701, 133758, 69758, 223142, 3331, 72622, 47986, 951, 128078, 113728, 260713, 119282,
    75179, 21605, 152038, 3976, 49526, 88495, 269854, 66726, 77650, 112298, 114110, 169930, 83925,
    146903, 130504, 29088, 257639, 264620, 247813, 256743, 246929, 186147, 237681, 126800, 16806,
    247329]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [78677, 128594, 203632, 193249, 215099, 41347, 204522, 27240, 95978, 54426, 74100, 24364, 384,
    106076, 35958, 127190, 200267, 36144, 187523, 69562, 160566, 18692, 198865, 106152, 26386,
    145048, 88026, 64188, 69579, 1157, 65412, 200203, 1386, 142149, 36425, 119908, 189842, 71961,
    19930, 118506, 159918, 57701, 109608, 72013, 72622, 53979, 36121, 220035, 43980, 64452,
    127527, 8652, 31438, 267253, 188735, 21289, 36915, 79764, 10213, 110008, 21605, 184609,
    205414, 269840, 66726, 250190, 215174, 77650, 220328, 58330, 226021, 30060, 12672, 99884,
    85339, 173040, 73928, 81731, 277449, 275659, 207999, 175958, 208149, 249920, 224455, 153346,
    256743, 217512, 237681, 6391, 256789, 52513, 268757, 186613, 224983]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [78337, 42348, 24174, 215099, 182402, 204522, 27240, 95978, 139773, 384, 74100, 211884, 88026,
    106076, 36144, 35958, 109533, 142342, 53979, 198865, 106152, 200267, 100833, 69149, 1846,
    18692, 65412, 24219, 1014, 94857, 200203, 1386, 142149, 26386, 140546, 120584, 43852, 902,
    43972, 64458, 119908, 8652, 8815, 159918, 57701, 133758, 111711, 128878, 260713, 211081,
    49401, 232685, 110008, 21605, 152038, 3976, 250190, 77650, 112298, 109548, 226021, 99884,
    223564, 146901, 240400, 275659, 247813, 185945, 280028, 6391, 138377, 179088, 276331]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [23857, 68826, 88325, 105815, 26176, 134855, 18859, 35884, 118, 105903, 29636, 203632, 69053,
    193249, 189643, 183193, 190385, 24364, 125772, 204522, 27240, 204504, 120485, 95976, 95952,
    35958, 212, 7594, 210517, 69309, 160597, 47583, 18692, 83743, 53979, 181489, 64188, 8058,
    149235, 530, 74044, 24119, 215099, 200237, 225946, 160566, 384, 45469, 54426, 121887, 74378,
    36144, 199968, 7873, 200267, 76815, 189485, 697, 85774, 108266, 34027, 71808, 121862, 106076,
    259809, 31613, 176497, 24547, 28051, 69275, 936, 1386, 69654, 45640, 139919, 42420, 100919,
    29944, 33525, 64452, 194393, 106552, 35574, 187523, 1209, 198865, 181106, 28315, 27399, 8630,
    8909, 127527, 151649, 29720, 1036, 119932, 54301, 19166, 134817, 127190, 142149, 94313,
    132770, 46512, 54661, 75037, 36425, 189842, 100863, 168425, 114024, 1755, 145048, 79764,
    182344, 64234, 94351, 200203, 43980, 211363, 8652, 31438, 113884, 77286, 140462, 184145,
    206036, 159918, 3072, 79408, 55690, 10213, 73682, 28028, 272609, 120532, 101722, 119397,
    226021, 12672, 68981, 220035, 27706, 176412, 70972, 34076, 8020, 33636, 47867, 132933, 85224,
    79596, 154601, 19877, 219848, 114000, 71961, 267253, 188735, 19930, 118506, 87558, 79688,
    48494, 36552, 49847, 48521, 2295, 69733, 26625, 113764, 12033, 249781, 251023, 79922, 21605,
    120650, 274520, 80015, 129226, 166473, 250190, 161700, 37840, 4136, 214366, 41714, 133194,
    66953, 90226, 165559, 114516, 30060, 25584, 160083, 36121, 64726, 19702, 112156, 131811,
    168959, 132579, 134543, 144415, 98721, 145255, 168572, 21289, 26616, 28367, 19944, 21338,
    161530, 129005, 1918, 225598, 89258, 83867, 211081, 49401, 92707, 110008, 74120, 49482,
    145334, 134570, 242347, 79984, 200791, 195525, 49539, 50769, 219303, 112987, 95219, 102325,
    89519, 176953, 109548, 136568, 2883, 206902, 37411, 181529, 76410, 220328, 209955, 90247,
    43303, 126070, 70118, 44738, 42927, 155571, 99884, 21135, 132704, 223564, 94486, 22253,
    155674, 31590, 65382, 93264, 268648, 283739, 216915, 90683, 166709, 276442, 254690, 268706,
    123036, 149825, 129774, 170544, 268242, 137407, 91150, 196252, 217165, 274761, 46706, 240341,
    137678, 227351, 191413, 176140, 260412, 88613, 85339, 173040, 146820, 107221, 278809, 240400,
    73928, 81731, 25849, 277449, 158159, 283101, 275659, 267242, 60720, 270325, 261470, 175958,
    232778, 208149, 227554, 224457, 198589, 224541, 74792, 276219, 81943, 84397, 185945, 241522,
    150623, 153421, 232133, 208513, 147379, 202420, 279111, 104177, 260505, 230298, 194594,
    261603, 71408, 6391, 249610, 39822, 256789, 138220, 52490, 52513, 167338, 138376, 162938,
    74311, 268757, 250775, 283751, 224983, 217853]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [76155, 76169, 47247, 183, 53849, 74664, 35445, 154499, 26260, 78807, 85134, 70705, 45489,
    118293, 78819, 33310, 188703, 24524, 78381, 70984, 128700, 69562, 1165, 19686, 1220, 99732,
    44103, 19713, 150364, 19413, 96125, 86237, 41793, 47445, 8202, 71140, 89017, 30420, 20319,
    129072, 113728, 127084, 192802, 193578, 194054, 215164, 72622, 114826, 149718, 145223, 279494,
    270181, 99409, 177940, 270133, 267983, 233070, 236245, 147100, 124230, 256751]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [76155, 33851, 183, 53841, 35445, 47247, 23905, 113459, 70705, 36208, 26386, 33948, 89017,
    24748, 70641, 78819, 1220, 45489, 57701, 135773, 74424, 192802, 132797, 65412, 8202, 48295,
    33310, 8210, 113728, 181576, 48444, 145616, 205414, 12244, 72192, 99127, 10495, 98846, 149718,
    86549, 243521, 271317, 233070, 227437, 283766, 236253, 249920, 110439, 116490, 124230, 256751]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [7269]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [7269]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [33851, 23856, 47247, 88325, 139881, 176196, 203632, 139731, 74411, 105815, 142101, 29636,
    24356, 43606, 95978, 204522, 190413, 113459, 88026, 384, 215099, 113487, 36144, 35958, 34027,
    69309, 160597, 47583, 484, 53979, 64755, 106076, 200267, 676, 27240, 151623, 74100, 95952,
    70641, 332, 94857, 28315, 18692, 1386, 45469, 8909, 69149, 142819, 71808, 24286, 190259,
    47978, 35574, 26386, 36425, 189842, 24748, 79764, 109533, 29944, 24547, 27604, 75037, 70836,
    54797, 8652, 1755, 1220, 64771, 1014, 43980, 33948, 198865, 134817, 142149, 8881, 188735,
    48444, 145048, 56622, 119128, 113764, 26650, 68981, 65412, 1209, 70972, 200203, 48268, 74699,
    194029, 194397, 118506, 79688, 159918, 57701, 128611, 1729, 48974, 36552, 69729, 25206,
    110008, 73682, 166473, 122680, 120532, 250190, 58719, 58091, 144352, 209955, 226021, 67006,
    86549, 85054, 43852, 168491, 19702, 33636, 55160, 87558, 21289, 161530, 211602, 225598, 12004,
    211081, 49401, 251023, 111355, 76372, 145616, 74120, 75179, 49482, 145334, 21605, 80364,
    205414, 152038, 156772, 195525, 71216, 50277, 49539, 169835, 200638, 50769, 12244, 177073,
    74137, 120044, 37271, 122161, 215174, 72192, 77650, 214366, 89519, 28741, 21867, 99127, 10495,
    96601, 140035, 80200, 30060, 94954, 126070, 142730, 155571, 223564, 94486, 22253, 185322,
    201936, 176140, 146820, 133473, 107221, 146901, 5352, 278809, 240400, 118722, 73928, 29073,
    25849, 283101, 275659, 39130, 271317, 60720, 283766, 236253, 120206, 269262, 175958, 260448,
    74775, 249920, 258723, 198589, 276219, 81943, 241515, 276259, 187859, 270429, 147379, 238442,
    279111, 227776, 260505, 230298, 280028, 6391, 180913, 271703, 52490, 233095, 283791, 167338,
    179088, 196835, 162938, 74311, 219210, 186532, 198903, 217853, 167625, 276331]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [23905, 43504, 204504, 105903, 200237, 41347, 7594, 108193, 83743, 42420, 189643, 8210, 181489,
    85602, 54426, 68826, 29720, 28051, 24407, 189485, 225946, 21437, 64234, 33525, 54301, 106152,
    54661, 64837, 3271, 160566, 70730, 220035, 176412, 69275, 1036, 24585, 76815, 127527, 31438,
    71961, 19930, 135773, 132797, 101193, 10213, 154806, 272609, 4136, 114516, 149718, 160083,
    74044, 902, 181106, 69654, 267253, 49843, 111711, 129005, 242347, 274520, 269840, 112991,
    101722, 66953, 90226, 165559, 70118, 98846, 12672, 42927, 99884, 25655, 81493, 88613, 160729,
    263887, 191506, 81731, 277449, 261470, 227554, 224455, 110439, 84397, 232133, 259937, 202420,
    237681, 194594, 264675, 261603, 210420, 256789, 196784, 52513, 268757, 250775, 224983]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [76167, 42348, 23905, 182402, 139727, 43504, 47252, 139773, 24959, 85602, 183939, 43896, 64234,
    200245, 68998, 211884, 188269, 24519, 106152, 24407, 54661, 79781, 142342, 176412, 54301,
    43996, 76815, 31552, 55488, 128878, 1884, 1918, 272609, 119399, 46651, 102572, 902, 69275,
    24585, 111711, 142568, 125861, 125972, 37735, 101722, 212663, 37453, 83882, 127288, 66953,
    90226, 98846, 42927, 99884, 266896, 191506, 189577, 243584, 22924, 141220, 283724, 221347,
    143470, 208539, 52513, 138377, 250775, 46764, 46910, 228041, 110643, 263955, 148172]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [7269]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [76167, 7308, 158, 42354, 47009, 182402, 43504, 139727, 74706, 134887, 24959, 139773, 47252,
    68998, 105903, 85602, 24519, 142342, 34405, 111650, 106152, 43996, 69654, 140097, 211884,
    188269, 183939, 55488, 9161, 47488, 33525, 1036, 113496, 128878, 119397, 114516, 160083, 902,
    64830, 101306, 216551, 261037, 111711, 212583, 142568, 36948, 125861, 242347, 261063, 228616,
    101722, 212662, 46651, 37453, 66953, 210043, 98846, 42923, 25655, 275626, 202168, 22924,
    110439, 84397, 51672, 221347, 194594, 256828, 23342, 275864]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [33851, 76167, 18374, 26145, 214874, 31131, 43504, 35406, 63861, 26176, 78337, 139881, 139731,
    176196, 204522, 100439, 83703, 142342, 18725, 100470, 190413, 43606, 134776, 384, 139773,
    53958, 73580, 363, 113483, 316, 95952, 193616, 484, 36179, 225965, 18903, 74100, 92458, 8479,
    31361, 222414, 94635, 64280, 183793, 160597, 151623, 121855, 151038, 126855, 209804, 79242,
    94704, 189152, 24342, 64837, 188269, 176514, 30580, 8482, 183939, 43822, 149223, 8709, 144266,
    144290, 85612, 88026, 35574, 8909, 70836, 46530, 71120, 71660, 48097, 106131, 24655, 34131,
    54676, 45782, 54793, 64771, 48209, 8881, 211884, 71646, 106319, 48268, 74699, 54291, 194029,
    128734, 134817, 140097, 43852, 198865, 71805, 54955, 199816, 190259, 27604, 48179, 112156,
    65412, 194397, 961, 142819, 256397, 48849, 36889, 190695, 9957, 79707, 132797, 3167, 109626,
    9549, 128827, 49119, 65620, 164848, 79281, 210651, 260713, 25206, 9652, 2458, 215464, 106152,
    46595, 112874, 85858, 66326, 135728, 128611, 26617, 1714, 109406, 48444, 28382, 204420,
    133120, 48974, 254446, 45952, 161528, 36913, 9590, 56144, 211602, 1903, 131439, 172085, 69710,
    9464, 31239, 199032, 120584, 135494, 114201, 142568, 223142, 32996, 160903, 34214, 9247, 9308,
    44225, 29881, 101993, 74478, 37103, 50223, 131963, 44471, 66662, 44482, 50277, 261063, 3345,
    102833, 2629, 177073, 163933, 35666, 212663, 80148, 58719, 46960, 21950, 66932, 200895,
    102916, 172168, 247943, 71282, 67006, 94969, 3052, 111711, 199043, 243203, 273430, 92686,
    46056, 235578, 140079, 106241, 108185, 55818, 166198, 44405, 125972, 129186, 86241, 156772,
    154644, 66640, 66703, 209932, 131988, 133014, 200630, 161667, 49552, 89349, 12244, 37771,
    177058, 155541, 102255, 272609, 44567, 21730, 10333, 187591, 161687, 25369, 129389, 77650,
    129414, 58115, 41759, 93069, 2844, 160011, 66866, 136638, 11492, 35685, 249897, 141979,
    207033, 85295, 136667, 80200, 30060, 173470, 126070, 25579, 169930, 84113, 71103, 10556,
    151837, 223564, 120453, 37564, 108397, 242836, 50897, 65382, 101934, 2978, 108510, 135624,
    57701, 74201, 257108, 167961, 9771, 69808, 49297, 259884, 69425, 209898, 69477, 96257, 198325,
    121561, 232685, 75179, 76593, 211918, 21605, 11060, 77379, 233632, 254646, 12958, 11197,
    207004, 209840, 156786, 99032, 206890, 90053, 252195, 109548, 24813, 229820, 58130, 10390,
    37328, 132002, 212243, 11470, 177461, 96577, 140035, 66953, 206847, 21019, 142211, 154693,
    98846, 203880, 42923, 69525, 80686, 58481, 50491, 11665, 100281, 94482, 11782, 140892, 200896,
    121081, 160102, 75718, 196406, 133473, 266896, 111742, 111176, 246737, 222949, 153064, 278809,
    240400, 171899, 202030, 267408, 269233, 176064, 261440, 29073, 283101, 283798, 5587, 39191,
    252138, 39211, 112467, 119804, 208042, 283817, 111778, 130504, 160781, 39264, 264620, 32214,
    270363, 116231, 161041, 236351, 208200, 5902, 221142, 153167, 61168, 137905, 276383, 202231,
    258723, 81882, 264652, 70283, 185882, 23026, 124189, 147082, 110439, 174013, 51642, 265738,
    51827, 147200, 275688, 113010, 187859, 283643, 208431, 187877, 29169, 283157, 51923, 215381,
    186079, 234320, 52059, 186147, 151271, 283830, 234363, 126796, 70352, 158689, 147591, 52222,
    265802, 178867, 52253, 283853, 165005, 283867, 280028, 82350, 104297, 281228, 263948, 253193,
    121320, 130966, 174231, 180913, 195298, 165047, 253901, 280838, 247112, 245247, 167338,
    147795, 138377, 259308, 162938, 167364, 250764]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [230426, 205079, 250775, 6892, 62018, 127422, 239367, 276288, 250064, 16588, 251674, 272265,
    138514, 186532, 73372, 73387, 68235, 280127, 23325, 217805, 196958, 168120, 232429, 104892,
    275370, 104896, 16715, 280785, 257914, 209046, 217824, 269727, 225000, 110643, 148134, 264784,
    249739, 131318, 167570, 120788, 229148, 283885, 265956, 62537, 263991, 245430, 175640, 283888,
    35186, 86940, 283905, 17267, 154161, 275455, 283930, 17337, 182921, 125291, 93596, 17455,
    283231, 26042, 192431, 91787, 216527, 83326, 283938, 139164, 91845, 45360, 139190, 63200,
    258411, 91916, 95755, 53497, 166266, 280736, 273530, 276249, 139314, 228491, 197353, 276206,
    203432, 139437, 163543, 63533, 203460, 141680, 87106, 228853, 143914]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [0, 27160, 42348, 26142, 23905, 105815, 132550, 47247, 33180, 24174, 35959, 108193, 43837,
    18676, 43896, 64012, 64096, 64234, 83743, 7616, 200239, 78420, 105901, 47616, 182981, 83724,
    29681, 127017, 200245, 205745, 8202, 100833, 237219, 100935, 113459, 24585, 215730, 31552,
    29735, 70730, 902, 19514, 1014, 87352, 35539, 108486, 128049, 69275, 33948, 64458, 19075,
    194252, 9106, 197493, 3271, 33694, 1071, 34405, 92662, 100974, 133758, 181587, 140546, 1729,
    56622, 69733, 20503, 56187, 100777, 24219, 125828, 47922, 85210, 180550, 1755, 9132, 142546,
    136791, 37637, 2562, 80050, 235108, 112991, 247408, 72591, 72603, 200861, 58076, 243194, 2751,
    3683, 21931, 57275, 235295, 209955, 110180, 11631, 77718, 183849, 106350, 8815, 27935, 165493,
    223450, 237252, 225594, 119282, 102691, 28001, 101665, 79922, 76372, 92921, 129153, 129168,
    11088, 28542, 28028, 184609, 152038, 49526, 215512, 3331, 58609, 102199, 96421, 102210, 92775,
    58627, 86382, 122290, 86389, 4138, 136846, 150771, 10376, 118479, 136568, 58186, 183044,
    26864, 156995, 99127, 69927, 247597, 216727, 30981, 46659, 273642, 167982, 11567, 164260,
    86527, 84082, 149718, 36814, 180659, 99212, 22135, 166149, 13099, 110905, 78522, 10571,
    126106, 31590, 12877, 152997, 231748, 219924, 251414, 229691, 252398, 81765, 233032, 271317,
    173880, 22833, 283339, 256648, 27037, 283144, 230162, 103617, 263040, 156038, 61214, 25946,
    226282, 143470, 162639, 276408, 237657, 270065, 249580, 258314, 208731, 162876, 252652,
    259846, 109436, 265455, 16532, 124797, 117155, 180963, 104733, 253318, 228041, 62353, 141533,
    229204, 283381, 256868, 247329, 148172, 138982, 68344, 283964]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [63834, 188521, 23857, 18350, 68818, 68795, 71535, 43554, 78829, 193388, 134908, 109444, 210832,
    27219, 120429, 139818, 205922, 8210, 466, 108099, 105915, 176408, 20278, 36399, 24749, 7509,
    1111, 109123, 211371, 69149, 47734, 181454, 142313, 1126, 133213, 106324, 54661, 47807, 48922,
    240742, 119740, 195793, 90226, 155674, 107086, 69579, 65406, 1157, 47986, 99733, 48082, 24407,
    64687, 28082, 36527, 55203, 2240, 192812, 79735, 189411, 108588, 145616, 199555, 79945,
    102125, 44462, 168651, 31916, 250190, 101729, 102325, 86432, 114110, 46651, 126904, 184443,
    140814, 90257, 11590, 83925, 145512, 102549, 30993, 265220, 81982, 256751, 39577, 124394,
    246929, 249820, 208539, 237681, 214675, 124636, 68186, 16806, 105021, 70473]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [63834, 188521, 18350, 35364, 68795, 42358, 182402, 139727, 71535, 35986, 47273, 35970, 78829,
    35425, 43554, 134908, 182295, 215074, 120428, 105915, 176375, 281354, 466, 209819, 212307,
    1111, 20278, 69149, 47734, 205379, 119953, 7509, 34053, 113723, 19127, 734, 212325, 74411,
    181454, 18692, 1243, 8210, 756, 37735, 99193, 155356, 100451, 176223, 142313, 70892, 20247,
    1126, 99733, 48082, 24384, 183888, 64830, 2240, 9475, 192812, 119740, 56133, 169800, 102125,
    227033, 2519, 57948, 250182, 101729, 46651, 34692, 70007, 140814, 43270, 199617, 83925,
    283978, 81865, 124394, 259267, 52150, 239232, 237681, 214685, 175770, 6393, 124636, 23174,
    198687, 196968, 276331, 52858, 70473]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [23856, 68795, 42358, 139727, 182402, 74411, 27240, 85640, 210832, 88715, 205922, 139818,
    109444, 18521, 252526, 27219, 410, 24519, 181454, 18692, 43053, 109123, 105915, 27315, 28315,
    34053, 200267, 108099, 47460, 26463, 142149, 85795, 19127, 69149, 49909, 9149, 7509, 232897,
    1126, 29944, 94857, 200203, 43972, 144391, 1262, 100812, 54661, 47807, 64687, 756, 240742,
    9170, 128878, 163817, 37735, 145403, 30486, 46651, 37509, 155674, 27527, 1220, 168491, 1386,
    24407, 111889, 189411, 184372, 108588, 211081, 102125, 2599, 31916, 66756, 250190, 37310,
    145432, 212362, 37453, 90257, 109236, 30993, 265220, 275659, 196575, 210352, 276219, 81982,
    221347, 6205, 193035, 186222, 208539, 15915, 73265, 126800, 6391, 32379, 52490, 179088,
    276331, 62521]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [63834, 23856, 29630, 42358, 139727, 182402, 68795, 47273, 27240, 85640, 74411, 111257, 134900,
    182295, 109444, 139818, 27219, 410, 181454, 43053, 139807, 105907, 27315, 281354, 71682, 734,
    205379, 43698, 24519, 34053, 20278, 200267, 466, 47734, 119953, 47460, 18692, 1243, 144391,
    43996, 71721, 209819, 212325, 182334, 7509, 176223, 26463, 94857, 43972, 108099, 64830, 69149,
    64687, 756, 2240, 128878, 37735, 27527, 1211, 99733, 24384, 113723, 100812, 121966, 56133,
    131624, 2599, 31916, 129235, 250190, 136060, 86432, 11399, 30486, 46651, 140779, 66000, 90271,
    189987, 37515, 199617, 57624, 21169, 30993, 265220, 218663, 81865, 81982, 264185, 210387,
    186222, 214675, 219191, 179092, 45238, 52792, 276335]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [0, 63834, 26142, 42358, 23905, 73529, 139727, 107645, 29630, 35364, 182402, 33180, 47273,
    35959, 85541, 53834, 100451, 43896, 134887, 74411, 240, 111257, 53979, 64012, 205230, 134900,
    83741, 35425, 410, 200239, 23986, 181454, 120428, 212307, 47460, 281354, 205379, 7509, 105901,
    168491, 225904, 182981, 193389, 18692, 27315, 109006, 33884, 205745, 36008, 113469, 1014,
    1243, 151671, 19441, 100833, 69149, 209828, 139807, 183336, 64234, 24042, 902, 209819, 47734,
    734, 176223, 200202, 20278, 35539, 8202, 34053, 64458, 100812, 64830, 31552, 119953, 20247,
    100912, 92662, 19514, 34071, 43996, 128708, 2240, 119740, 142530, 182334, 70892, 34405, 19063,
    69275, 106350, 24384, 27828, 88082, 212325, 169577, 188807, 20503, 142546, 161993, 128878,
    56187, 114399, 37735, 101729, 247412, 80505, 99193, 206947, 70730, 69579, 42838, 77056, 8172,
    33938, 119853, 113723, 24585, 113667, 111681, 128740, 48583, 215641, 168369, 56133, 120617,
    109704, 75124, 21537, 169800, 101665, 150500, 240080, 86202, 200751, 95034, 88182, 152038,
    49526, 3331, 131624, 194428, 30629, 102210, 192724, 250182, 21745, 136060, 3515, 150771,
    200861, 102340, 58076, 10376, 58723, 89569, 183044, 36769, 30486, 46651, 131713, 34692, 72678,
    184340, 228926, 102464, 156840, 140767, 206065, 140779, 167982, 43270, 11567, 189987, 154837,
    25584, 37515, 199617, 90331, 160083, 11631, 58424, 71301, 21088, 22135, 166149, 192852,
    106465, 102577, 21140, 78532, 231592, 78549, 77807, 98875, 152997, 244954, 231748, 251410,
    230101, 22803, 242923, 271319, 39137, 5622, 173880, 147035, 110378, 224499, 81865, 219423,
    280339, 263060, 76702, 243666, 103873, 78645, 275232, 224689, 15739, 258159, 259277, 52150,
    196697, 214685, 175770, 82465, 150692, 219187, 162876, 34930, 237774, 23174, 226355, 138392,
    198687, 283997, 104711, 23369, 257897, 141533, 121498, 52727, 280870, 247329, 148172, 276335,
    213775]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [42348, 18350, 105815, 134954, 18569, 71535, 180239, 127060, 108193, 215074, 111241, 35986,
    18676, 466, 199279, 118356, 210822, 83724, 100777, 131576, 231450, 35970, 181482, 99733,
    100692, 163887, 145090, 183193, 183754, 180550, 133758, 181587, 1729, 119975, 189940, 102738,
    11088, 129033, 200758, 2519, 262756, 2882, 120678, 70007, 21032, 126106, 240810, 279992,
    147351, 237681, 219602, 228041, 196968]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [42348, 18350, 78319, 134954, 53858, 71535, 180225, 127060, 108193, 100606, 111241, 199265,
    47757, 78795, 96015, 127021, 466, 210822, 35986, 189702, 181482, 18676, 24983, 118356, 231450,
    35970, 131576, 45690, 26552, 99733, 43980, 94671, 100692, 88377, 56102, 195792, 212713,
    235552, 1294, 183754, 233703, 192775, 200549, 189940, 9202, 84773, 28201, 102738, 102075,
    129033, 197651, 155656, 136013, 210610, 106917, 2882, 11517, 209955, 96639, 126106, 240810,
    198588, 221199, 124357, 147351, 219210, 228041, 219718, 196968]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [42348, 53, 144, 23856, 47247, 105815, 18569, 210830, 215074, 111636, 193601, 189702, 127021,
    31452, 199265, 118356, 231450, 18676, 43980, 192775, 133758, 183849, 45690, 94857, 171859,
    8815, 48881, 1729, 20485, 119975, 12117, 11088, 200758, 2519, 210610, 72603, 136842, 70007,
    209955, 86527, 30642, 127306, 210177, 5567, 218663, 279992, 217451, 271635, 219703, 276408,
    272245, 228041]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [53, 144, 78319, 23856, 35933, 74716, 47260, 134954, 53858, 18569, 69563, 108193, 199265, 96015,
    78795, 215074, 127021, 111636, 193601, 31452, 24983, 134238, 100692, 210830, 189702, 70972,
    43980, 88377, 192775, 133758, 26552, 94857, 183754, 171859, 255494, 222869, 233703, 48881,
    49908, 233331, 197651, 136013, 210610, 12385, 145756, 209955, 86527, 30642, 107092, 210177,
    218663, 221199, 217451, 124357, 258533, 252434, 52352, 272245, 275780, 193124, 62520, 68352]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [0, 23856, 27160, 26142, 42358, 68795, 47247, 47252, 105815, 139727, 132550, 182402, 105907,
    35958, 7509, 27240, 85640, 74411, 74706, 18692, 24959, 43837, 134887, 27219, 43698, 64096,
    88715, 18525, 47460, 64557, 71682, 54151, 109444, 410, 24519, 139818, 43053, 200267, 108099,
    252526, 7616, 127021, 36144, 53979, 8432, 70972, 69149, 205745, 29681, 27315, 71808, 30805,
    109123, 111650, 111889, 676, 113459, 168491, 142149, 18676, 34405, 1014, 200203, 43996, 33636,
    206476, 240742, 9161, 128878, 232905, 94857, 19702, 144391, 100974, 1386, 35539, 1729, 56622,
    9149, 184372, 36948, 183849, 1071, 902, 125828, 43980, 47922, 85208, 100812, 85795, 47807,
    134483, 181576, 133758, 163776, 119128, 142546, 163817, 37735, 90076, 72603, 119399, 58076,
    30486, 46651, 37453, 207043, 11631, 107092, 203894, 368, 132950, 27527, 1211, 93823, 74893,
    9924, 36552, 205269, 261037, 69729, 165493, 9132, 184272, 136791, 237252, 211081, 251023,
    111355, 73682, 129168, 152038, 71216, 69886, 2599, 49539, 169835, 50769, 31916, 235108, 92775,
    228616, 129235, 250190, 57019, 37795, 247408, 72192, 33268, 10376, 37310, 118479, 58175,
    99127, 145432, 257397, 235295, 223526, 209955, 90271, 210031, 189987, 86527, 85054, 102572,
    56497, 136301, 12830, 31590, 30993, 98875, 5263, 81664, 214961, 265220, 284007, 275659,
    202168, 173880, 266253, 283766, 15024, 256648, 27037, 283144, 269262, 236264, 230166, 260448,
    196575, 210352, 217451, 276219, 270429, 39608, 221347, 143470, 219703, 279072, 186222, 186243,
    15915, 276408, 73265, 230298, 276396, 16020, 82437, 52352, 243739, 219191, 284017, 179088,
    244227, 199176, 219210, 16556, 180963, 196941, 110603, 141533, 105033, 276335, 245910, 125092]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [33180, 42348, 23905, 210832, 95978, 205922, 64234, 142113, 43896, 29636, 70641, 107647, 87352,
    56187, 31552, 49909, 83724, 332, 142313, 34027, 100935, 9170, 37509, 128049, 24585, 45469,
    159918, 113764, 108588, 125861, 102125, 86382, 136846, 183040, 273642, 96601, 210043, 142730,
    22249, 5352, 156038, 247813, 61214, 130705, 208539, 6391, 252652, 141435, 46910, 256828,
    228041, 263955, 167625, 148172]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [63834, 158, 33180, 42348, 29630, 23905, 119119, 111257, 43896, 134900, 200239, 83741, 182981,
    119953, 20278, 71721, 209819, 47742, 734, 56187, 64234, 87352, 24384, 64458, 113723, 24585,
    64830, 31552, 10830, 210610, 200861, 29735, 34053, 128049, 106350, 1036, 100935, 121966,
    48881, 10736, 176828, 206603, 101665, 95055, 11108, 12984, 3331, 96421, 150771, 183040, 58263,
    273642, 66000, 25480, 11567, 199617, 160083, 57624, 218663, 81865, 219423, 272245, 162876,
    23174, 117155, 228041, 133101, 148172]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [158, 7308, 42348, 210832, 47009, 95976, 205922, 111257, 203632, 29636, 107647, 70641, 195442,
    142113, 142313, 47583, 7743, 209819, 49909, 47488, 26237, 100935, 47972, 64830, 36425, 9170,
    28859, 37509, 160083, 332, 36018, 128049, 113496, 24585, 45469, 1453, 255494, 121966, 175003,
    159918, 101306, 113764, 125861, 95055, 11108, 12984, 214366, 37896, 94954, 210043, 142730,
    5352, 120206, 156038, 61214, 193034, 275722, 141439, 256828, 23328, 251697, 167625, 68352]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [63834, 144, 7308, 53, 73529, 111257, 29636, 200239, 134900, 83741, 195442, 142113, 111636,
    227043, 95978, 7743, 47972, 209819, 47488, 68981, 24384, 54583, 113723, 64830, 255494, 734,
    56187, 160083, 26237, 1036, 1453, 7701, 47742, 121966, 101306, 48881, 195680, 176828, 113764,
    88546, 101665, 125861, 95055, 211435, 11108, 12984, 210620, 12385, 200861, 66000, 37896,
    25480, 11567, 199617, 142730, 115939, 218663, 81865, 219423, 280849, 242579, 275722, 208653,
    252434, 141435, 280870, 148172, 68352]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [63834, 210830, 23856, 53, 47247, 144, 35364, 47260, 42358, 181050, 105815, 29630, 119119,
    139727, 132550, 107645, 27240, 182402, 111257, 47273, 47405, 134887, 27251, 85541, 74706,
    83671, 71497, 134900, 240, 96077, 27315, 27219, 47460, 410, 24519, 83741, 111636, 200239,
    206346, 53979, 225904, 107662, 74411, 127021, 181402, 1243, 203735, 902, 168491, 70972, 28304,
    182981, 205379, 161315, 18692, 43980, 47663, 56121, 107773, 176263, 189702, 69275, 200275,
    20278, 209819, 69149, 734, 1014, 19702, 100812, 100833, 47742, 139807, 151049, 183849, 92662,
    77056, 45690, 94857, 43996, 676, 107796, 36654, 133758, 11887, 163776, 109515, 142546, 9161,
    56187, 37053, 210620, 24384, 113723, 171859, 255494, 54756, 192775, 26736, 1729, 128878,
    176871, 161403, 48796, 112276, 12385, 235295, 11567, 189987, 57398, 160083, 57519, 206947,
    100912, 34405, 26341, 1036, 27384, 64830, 222869, 9924, 220373, 48881, 10736, 206848, 9610,
    87617, 35658, 233615, 48734, 9748, 20066, 55753, 69779, 92584, 266674, 171981, 206628, 180582,
    75124, 88546, 251023, 101665, 49467, 12117, 95055, 215490, 11108, 34559, 88205, 3322, 152038,
    166111, 12984, 3331, 69886, 11206, 2599, 4014, 250182, 20142, 193708, 247412, 149519, 75356,
    33268, 102340, 10376, 58098, 36769, 30486, 46651, 21931, 145432, 119413, 58263, 140767,
    267504, 209955, 210031, 57414, 86527, 30642, 199617, 11631, 77718, 22135, 166149, 127306,
    192852, 106465, 99228, 56497, 12830, 57624, 98875, 107092, 210177, 81664, 185507, 218663,
    196575, 81865, 219423, 217451, 61383, 271635, 132413, 52047, 210387, 6269, 61754, 39747,
    178936, 127649, 213533, 276279, 252434, 82437, 52352, 272245, 243739, 162876, 192037, 23174,
    210433, 236466, 23369, 257897, 141533, 283381, 121498, 280870, 268795, 193124, 276335, 68352,
    236588, 275890, 205899, 263207, 62890, 209272, 203155, 53374, 256232, 139245, 63450, 139411,
    163553]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [0, 23905, 33176, 26142, 96015, 53858, 106350, 119953, 1071, 43896, 35959, 113459, 64012, 35425,
    30805, 111889, 35539, 142530, 69579, 65406, 34053, 31552, 212325, 194908, 88182, 200758,
    131624, 50769, 66756, 101729, 58076, 183040, 228926, 140779, 20176, 181128, 67105, 78532,
    275659, 147035, 224499, 186243, 276408, 199176, 228041, 52727, 148172]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [0, 78319, 23905, 33176, 35933, 26142, 69563, 53858, 96015, 106350, 119953, 193601, 199265,
    35959, 64012, 35425, 7618, 74902, 119740, 43896, 113459, 69579, 26552, 34053, 183754, 31552,
    212325, 233703, 142530, 3239, 169800, 86202, 88190, 131624, 197661, 136013, 101729, 58076,
    183040, 228926, 145756, 206065, 90331, 78532, 22803, 147035, 224499, 70389, 82465, 269286,
    148172, 62520]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [7308, 26142, 109444, 85640, 96015, 53858, 29636, 7743, 195442, 53917, 8432, 119953, 214253,
    332, 43053, 1071, 100852, 149205, 47488, 26237, 108243, 1386, 47972, 111889, 35539, 74902,
    106035, 181576, 9149, 239808, 164614, 71808, 30805, 36144, 31552, 134491, 101306, 206702,
    195680, 111355, 125861, 31916, 45870, 3459, 44581, 58076, 2883, 90271, 20176, 67105, 275722,
    186243, 15915, 276408, 230298, 165361, 199176, 180963, 110603, 52727, 148172, 221778, 214765]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [78319, 7308, 108084, 96015, 69563, 235505, 53858, 47488, 200342, 119953, 214253, 66396, 26237,
    35425, 7618, 1386, 47972, 111889, 74902, 149205, 181576, 239808, 164614, 97000, 69579, 42838,
    71808, 19524, 26552, 34053, 108243, 206476, 31552, 212325, 142530, 3239, 89281, 3459, 44581,
    58066, 2883, 228926, 145756, 206065, 20988, 155477, 263369, 165361, 269286, 62520, 214765]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 2, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (1,2,4) (7,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (1,2,4) (7,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (1,2,4) (5,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (1,2,4) (5,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (1,2,4) (7,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (1,2,4) (7,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (1,2,4) (5,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (1,2,4) (5,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (1,2,4) (7,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (1,2,4) (7,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (1,2,4) (5,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (1,2,4) (5,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (1,2,4) (7,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (1,2,4) (7,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (1,2,4) (5,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (1,2,4) (5,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (1,2,4) (3,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (1,2,4) (1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (1,2,4) (-5,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (1,2,4) (-7,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (1,2,4) (-3,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (1,2,4) (-1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo5.R03.NegZ
