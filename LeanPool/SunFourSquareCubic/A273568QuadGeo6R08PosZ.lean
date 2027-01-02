/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R08Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R08.PosZ
/-- Packed bitset 0 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask0 : Nat := sunMask% [
  "ffffff9dff15999f55ffffffb9bf35ffffff999f35ffffffbbbf37d99f15ffbfbfdddfddbfbf3799bf1599",
  "ff5fffffff9f9f1fbfbfffd9bf1f9bdf15fe46fdcf4e65de4745ffffffce6675g18/cf4ec5cfcfcdefefef",
  "dfdfdfffffffce66c5cef64fffffffcecfffffffffce47cdfe4e45g126/dcf811b80f51ffffff982031fff",
  "fff980011fffffff8fc11980011bf223fddfdddba26339ce091baf23fffffff9a2f19bf22ffd80111980f1",
  "5g120/8f08f1ff3fb38800c1ffffffaa62b3fffffffa22b3ffffff880cf18a40c1bf62a3bf99d9aa27a3ff",
  "ffffcff88fffffff8a0f89fff6ffef0181a80885ffffffcc6e45880055ffffff88a8b9ffffff880001ffff",
  "ffc8880ffc2101af22239dd99fbbf733aa22f3c8f00fffffffce0f81af2fffc845858808058a08018f0801",
  "8a0051g18/8a4005ffffff9a0805ce4455af3263fb9df9bbf7338a21518af00g13/afabffff01018a0a05f",
  "fffffeffa33af2273ffffffaf223fffffffaf3ff3ffffffaf2a23afa22feff6f7bfbbfbaf2723ef666fbff",
  "22fffffffaf2f23af2affffffffafaa67e80001ac082da80041g18/b91111ffffffa84801b95991af22f3b",
  "bbbbbaa2f23a82001aff88fffffffaa0f11af2ffff9111feb1af58f0f119ff801aff041ffffff8f2f31fff",
  "fffff2223ffffff8f2c058f0005af2223df999faf26f3af3f018ff00fffffff8f0f11eff6ffff01f18f082",
  "5c80001dd1911c800c1ffffffc82f31ffffffc90001ffffffc8fa01c80041ef2223f999dfea2727cc6445e",
  "afaaffffffffaff01ef67ffc9110fc80805ff261f8f8fcf8f004fffffff8f21g10/0f0fffffff8f080f8f0",
  "00faf222f9f999fbf2f2f8fa00fafff2fffffff8f0f0fffffffff010fff0a0f8809439c89f3f84943fffff",
  "f88f9f3ffffff88090bffffff8a0913880903ef6f67dddddfaa6f2388af03a8fb0fffffff8a0f03af2bfff",
  "fffff890907g121/80f0ffffffffa2263g19/c0f0ffffffff80801f81011ff236ff9b9fbfffffff82001f8",
  "f84ffffffffa8f89fffffff80f81f88f8fafaf23af2a23af226bffffffff2233ffffffaf3323ffffffaf2f",
  "23aff223af3223ffbbfbaf262bbf33b7affa2g13/afa2ffef2323af2a37g120/af6f23ffffffbff373ffff",
  "ffbfeafbffffffaf72a3ffffffaf6a23af6f63af72b3bffbbbefe667eff22beff62fffffffaf7fa3af66ff",
  "ef6323bf7b37ad40018d0801890061ffffffdd64f5ffffffff00c1ffffffa90801890041afaaabbbbbbbfb",
  "26f3ffffff89f40ffffffffb8f89af26ffd94305f9082588fcf98cf8f9aafff3ffffff8af0f7fffffff8ff",
  "f1ffffff88ffff88f4f1bff3f39ff9f9aaf6f788f0f988f2ffffffffcafff1fff2ffc8f3f1f8f8f5g240/c",
  "f644fcf6fffcf644fffffffeff6ffffffffcf744fffffffcf6c4fcf644fefeeefdfffffff777fffffffcff",
  "4cfffffffcfef4fef66ffefe54fcf6c4f8aaffbfcaff9g12/88eff9ffffff8aaff9ffffffccefcd88af8fa",
  "faffbbfbfbbaaefab8cef8988ff8fffffff8aaf89ffafffc8af9b89af8dba3227ae3f3ffa7263ffffffaab",
  "afbffffffaa32a3ffffffaa3a23ea72abff7777bbbbbbfa3623ae3f23aaf22fffffffaa3f2bafbafffffff",
  "faafaf78a0f11ee6e77881051g30/9988998f0011ff233399999daf26338f211188f2g14/afa2ffc80191d",
  "a0895fa8401fef881faa377fffffffebf31fffffffac889fffffffa8803fa8f01ffa223ffdddffbf733faa",
  "f01faff0ffffffffa8f11fff3fffb9111fa8f0d8f00418ff841af0441ffffff8ff071ffffff8f004ffffff",
  "f8f0fc18f0041ff22639f99d9ffffff8f2f418ff0g10/0f41bf33ffcf0141af2b77c8004fae2bf39c0f43f",
  "fffff886f73ffffff890143ffffffc8084388004fef22e39dd9dbaa2663892143c8f0ffffffff8a0fe3af6",
  "2fff84143ffffff"]

/-- Packed bitset 1 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask1 : Nat := sunMask% [
  "ffffff9dff15999f55ffffff99bf35ffffff999f35ffffffbbbf37999f15bfbfbfdddfddbfbf3799bf1599",
  "ff1fffffff9b9f1fbfbfffd99f1f999f15fe46f5cf4e45de4745ffffffce6675g18/cf4e45cfcfcdefefef",
  "dfdfdfffffffce6645cef64fffffffcecfffffffffce4745fe4e45g126/9cf811980f51ffffff982031fff",
  "fff980011fffffff8f811980011bf223fddddddba2633982011baf23fffffff9a0f11bf22ffd80111980f1",
  "5g120/8f00f1ff3fb38800c1ffffffaa22b3fffffffa22b3ffffff8808f1880081bf22a39f9999aa27a3ff",
  "ffff8ff88fffffff8a0f81fff6ffcf0181880885ffffffcc4c45880051ffffff88a8b9ffffff880001ffff",
  "ff88080ff80101af222399999fbbf733aa22f388f00fffffff8a0f01af2fffc801018808058a00018f0801",
  "8a0051g18/8a0001ffffff9a0801ce4455af3223fb99f9bbf7338a21118af00g13/afabffff01018a0805f",
  "fffffaffa33af2273ffffffaf223fffffffaf3ff3ffffffaf2a23af222feff6f7bfbbbbaf2723ef6667bff",
  "22fffffffaf2f23af22ffffffffaf2a27a80001ac0801a80041g18/b91111ffffffa80801b91111af22f3b",
  "bbbbbaa2f23a82001aff88fffffffaa0f11af2ffff9111fa918f58f0f119ff8018ff041ffffff8f2f31fff",
  "fffbf2223ffffff8f08018f0001af22239f999faf26f38f3f018ff00fffffff8f0f11eff6ffff01f18f082",
  "5c80001dd1911c80041ffffffc82f31ffffffc90001ffffffc8f801c80001ef2223d9999fea2723cc6445e",
  "afaaffffffffaff01ef67ffc9110fc80805ff001f8f8f8f8f004fffffff8f21g10/0f0fffffff8f080f8f0",
  "00faf222f9f999fbf2f2f8f200fafff2fffffff8f0f0fffffffff010fff080f8809039c09f3f80943fffff",
  "f88f9f3ffffff880903ffffff880913880903ef6f67dddddfaa2f23882f0388f90fffffff8a0f03af2bfff",
  "fffff890907g121/80f0ffffffffa2263g19/80f0ffffffff80801f81011ff232ff999fbfffffff82001f8",
  "f00ffffffffa8f89fffffff80f01f88f8faf2f23af2a23af2263ffffffff2233ffffffaf3323ffffffaf2f",
  "23aff223af3223ffbbfbaf2623bf3333aff22g13/af22ffef2323af2a37g120/af6f23ffffffbff373ffff",
  "ffbfeafbffffffaf7223ffffffaf6a23af6f23af7233bffbbbef6667aff223aff22fffffffaf7f23af62ff",
  "ef6323bf7b378900018d0801890061ffffffdd6475ffffffff0001ffffff890801890001afaaabbbbbbbfb",
  "26f3ffffff89f00ffffffffb8f89af22ffd90101f9082588f8f98cf8f9aafff3ffffff88f0f3fffffff8ff",
  "f1ffffff88ffff88f0f1bff3f39ff9f9aaf6f388f0f188f0ffffffff8afff1fff2ffc8f1f1f8f8f5g240/c",
  "f644fcf6fffcf644fffffffeff6ffffffffcf744fffffffcf6c4fcf644fefeeefdffdffff777fffffffcff",
  "44fffffffcf6f4fef66ffcf654fcf6c4f88affbfcaff9g12/88aff9ffffff88aff9ffffffccefcd88af8fa",
  "faffbbbbfbbaaafab88af8988ff8fffffff8aaf89ffafffc8af9b89af8dba3223ae3f3ffa3263ffffffaab",
  "afbffffffaa3223ffffffaa3a23aa3223ff7777bbbbbbfa3623aa3f23aaf22fffffffaa3f23afbafffffff",
  "faafaf7880f11ee6e77881051g30/9988998f0011ff2333999999af26338f211188f0g14/af22ffc801119",
  "80815fa8001fef801faa373fffffffabf31fffffffa8889fffffffa8803fa8f01ffa223ffdddffbf733faa",
  "f01faff0ffffffffa8f11fff3fffb9111fa8f058f00418ff8418f0041ffffff8ff071ffffff8f004ffffff",
  "f8f0f418f0041bf22639f99d9ffffff8f2f418ff0g10/0f41bf33ffcf0141af2b7788004fae2bf3980f43f",
  "fffff882f73ffffff890143ffffff88084388004faf22639999dbaa266389214388f0ffffffff8a0f63af2",
  "2fff80143ffffff"]

/-- Packed bitset 2 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask2 : Nat := sunMask% [
  "ffffff9fffbg13/bfbg45/bfbfffbfbfffbbg10/bf9fbg13/dfdg28/ef7g22/6fefffffffffeg17/7fffff",
  "feeffffffffeeg17/7g160/dd7g32/bfb7fffffffffbg10/bbbg15/dg125/9fbff9ffbffbg12/aeefbbfff",
  "ffffeeg10/eaffdg12/bfbfd9bfbffbffffffeffeafffffffefefedg12/eeefeg129/9d9bg26/cfdffffff",
  "ffa8fbg14/b9ffbbffffbbbbffffbffdg27/dfdg11/bg13/bfe7g10/7ff7ffffffff7fbbfffffffff7f7bf",
  "fffbbf67e3fffffffff6ffffffffbfffa3g14/efe7g63/7g23/dcg37/9ffdbg13/afbg21/dfbffdg18/bfb",
  "ffbafbfeg31/effffdd9ddd9g19/bbffbfffffffdf5d7ffffffeaffeg14/ddfdffffffffe76ffeffeeg25/",
  "cc5dc5g120/ddffdfdfdg15/eeg11/cffdfffffffce4g11/6fffdddfdfeffff7eeffffefffdfffffffee6g",
  "15/eg127/bfbg32/e6g24/7efffbg10/ef7effffefffffffffeafag14/eefefbffffbg20/a7g22/eg20/ba",
  "ff6fbffffffaffeg28/7g246/dbfdffdg16/eg21/efag15/bfbffbg26/bfb9g14/eceg38/efff7ffffffc8",
  "g22/affefffffffffef6ffffffffeafffbg13/dfff7g360/bbbffbg18/efeg21/eeeg15/bfffbbffeffbbe",
  "ffeffaffaffffffffaafbbg14/efeg121/9bfff9g43/bfff9g18/aff6f3afffffabf6g26/defcf5fffdg21",
  "/eg24/ag11/effffffdfffffffffabffffag11/abffbg14/dfff9f9ddbdfffdg13/bffffbffffffffccfff",
  "fffffcf8febffffffffeffffffdfbg15/cg28/eg123/"]

/-- Packed bitset 3 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask3 : Nat := sunMask% [
  "ffffffdfffbg13/bfbg45/bfffffbfbfffbg11/bfdfbg13/dg85/7ffffffeeffffffffeeg216/7g21/bbg1",
  "5/dg133/bg17/efbffffffffeeg29/bfdg16/eafffffffffefeg14/eeg131/bg29/eg28/bbfffbfffffbbb",
  "ffffbg44/bg13/bfeg11/7g33/bf77eg10/eg28/eg90/dcg151/dddddg32/dffdg26/ddfdffffffffefeff",
  "effeeg25/ccdddg121/ddffdfdfdg15/eg12/cffdg25/dfdfdfefffffeeg16/ee7g15/eg127/bfbg32/e6g",
  "29/bg10/ef7fffffeg27/eeg78/6g288/bg63/bg29/bfbg15/eeg794/aff6ffffffffabf6g29/eg81/afff",
  "ffag36/bg35/cg201/"]

/-- Packed bitset 4 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask4 : Nat := sunMask% [
  "ffffff9fffbg13/bfbg51/bfbg89/eg11/eg425/bffbg16/bbg20/bffdg14/bg179/9ddbg37/aag16/bfff",
  "fbfffffbfbg63/bg28/bg192/9fffbg13/ag23/dffffdg18/bfffffefffeg62/bg22/eag29/efeg164/dfd",
  "g28/cffdfffffffdfcg11/efffdfdfdffffffffeg197/eg26/eg14/effeg63/ag23/eg21/affeg290/dg19",
  "/eg21/efbg141/bg431/efeg21/eeeg15/bg15/eg229/effeffeg103/eg17/bg63/bg14/cffffffffcf8ff",
  "bffffffffeffffffdg170/"]

/-- Packed bitset 5 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask5 : Nat := sunMask% [
  "ffffff9fffbg13/bfbg51/bfbfffbg13/dfbg99/7ffffffeeffffffffeeg178/df7g35/7g21/bbg389/bfb",
  "bg55/bfffbbfffffbfbg49/bg13/bfeg14/7g29/bbf77eg10/effffffffbfffa3g105/dcg37/dfffbg13/e",
  "g53/efffeg38/9fdddg19/bg11/dffdg26/dffdffffffffef6ffeffeeg151/dfffffdfdg31/dg25/dfdfdg",
  "27/6g178/eg41/ef7effffefffffffffeffag24/bg65/bfff6g11/eg338/bg31/bfbg91/bg14/7ffffffff",
  "fbfffbg623/dg66/eff6ffffffffeff6g117/eg36/9ddbffffdg28/dg29/dfbg15/dg152/"]

/-- Packed bitset 6 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask6 : Nat := sunMask% [
  "ffffff9fffbg13/bg15/bg31/bfffbfffffffbg11/9fdfbg13/dfdffdfeeefffffeg69/e7fe7fef6efffff",
  "fffeeg10/effffff7ff7g126/dg30/bf7g35/77g20/b7f3ffffffff9ffffdfdf5g131/bbg13/eeebbfffff",
  "ffeeebbg24/bfdfd9g12/cffeafffffffcfefedffffffefcfcfeccefdg120/afeeabaffebbg26/eg28/bff",
  "fbbbf733aa7773bbff3g27/6e7g10/ebg13/bfeg14/3g29/bbf6723ff766ffffeg28/ef77ffffffeffcg62",
  "/efffffeefe6feffccg20/dfddg16/cbg15/efbfffffffffeffbg32/effbffffebg26/edffffeffdccdcdd",
  "g19/bffbbfffffffbfefbg25/9dddffbfffffefeffeffebg19/cddddfccddddg120/ccffdfdfdg15/eeg11",
  "/eff7g25/dddfdfef7f7feeff77eeff7fffffffee7ff7g12/cddfdg122/8cf8g32/eeg40/a7767f9fcffff",
  "fffffaffaffffffff8ff8dfecfdffffffbg65/bfff6fbff7g29/effbff7g247/bfeffeg17/eg38/bg17/af",
  "feag11/bfffffffffefefffeeg608/eg18/efeg47/eefefffffeffeeg25/effeffdbdf99effeg56/99dd9d",
  "af6673ffffffaaf6g20/c8cd99de4cd5feg71/bfffbfafffbfag23/bfffffeefffffddddfffddbg26/e7g2",
  "8/ddf9g168/"]

/-- Packed bitset 7 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask7 : Nat := sunMask% [
  "ffffffdfffbg13/bg47/bg11/bg11/bfdfbg13/dfdg83/7ffffef6fffffffffeg11/eg136/dg32/7g35/7g",
  "21/bg11/9ffffdg150/eefbffffffffeeg48/eag11/efffffffffcfcffccg161/eg33/bfffffbf7fffbg31",
  "/eeg12/bg13/bfeg45/bf67ag10/eg28/eg75/eg14/dcg20/dfddg118/dg47/eg44/effeg20/dddddfccdd",
  "dg127/dg17/eeg11/eg34/eg23/ee7g15/eg126/bg77/bf7fffbfdg21/9ffdfffdfdg76/6g34/eg333/bff",
  "fbg11/bg11/efffeeg627/eg61/eeg103/ef66ffffffffabf6g21/bfffffeeeg81/bfffffag23/bg19/dg2",
  "8/e7g200/"]

/-- Packed bitset 8 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask8 : Nat := sunMask% [
  "g24/bg47/bg11/bg11/9fdfbg13/dfdffdfeg78/7ff7feg11/eg11/eg205/7g21/bffbffffffff9ffffdff",
  "fdg132/bg25/eeg61/edffffffffcfcffccffdg126/affffbg26/eg36/7b3bf7ff3bfffbg27/eg195/eg11",
  "/effdcg20/dfddg33/eg47/effbfffffbg26/edfffffffdg246/dg17/eg47/eg10/7g12/ef7g15/eg126/b",
  "g77/bfff7f9g23/9ffddffdfdffffffbg69/7fbff7g29/effbg346/bg707/eg32/bfffbeg65/efefffffff",
  "ffaag26/bbfeeg76/bfffbfbfffbg25/bg19/dfbg26/e7g200/"]

/-- Packed bitset 9 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask9 : Nat := sunMask% [
  "ffffffdfffbg13/bg51/bfffffffbg11/9fdfbg13/dfdg12/eg69/e7ffffef6effffffffeeg10/effffff7",
  "g129/dg32/7g35/7g21/bg11/9ffffdg374/ebbg55/bfffbbfffb3bb77g47/ebg13/bfeg14/7g29/bbf67a",
  "3fffffffffeg28/eff7fffffffffdg77/dcg22/ddg16/dbg66/bffffeg28/dfffffffdddfdddg19/bfffbf",
  "ffffffffeg27/9fddffffffffefeffeffeg20/ddfddfccfdddg120/dfffffdfdg15/eg41/dfdfdfefffffe",
  "fffffeg11/ef7g15/eg126/9dfdg32/eg41/a77eff9fcfffffffffaffag14/ecfdffffffbg65/bfff6fbg3",
  "2/effbff7g249/eg59/bg17/bfffbg11/bg11/eg729/dfddeffeg56/ddddddef66f7ffffffeff6g20/cdcd",
  "dddf4cd5g122/dddffffddg58/dfbg168/"]

/-- Packed bitset 10 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask10 : Nat := sunMask% [
  "g24/bg15/bg43/bg11/9fdfbg13/dfdffdg80/7ff7feffeffffffffeg11/eg169/7g35/77g20/bff3fffff",
  "fffbffffdfffdg367/affffbg26/eg36/7b3bb7773ffff7g160/dg62/efffffffff7fefffcg22/ddg16/dg",
  "16/eg47/effbfffffbg26/edfffffffdg246/dg17/eg47/efffffffff77efff7fffffffef7g15/cfdfdg12",
  "2/bg77/bf77ffbg11/bg11/bffddffdfdffffffbg69/7fbff7g29/effbg330/bfffbg11/bg707/eg32/bff",
  "fbeg65/efefffffffffabg22/dbdd99decdddg83/bg32/eg12/dg28/e7g200/"]

/-- Packed bitset 11 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask11 : Nat := sunMask% [
  "ffffff9dff9dg12/bfffbfffffffbfffbg13/d9ffffffffbfdfdfddffffbfbbffbg87/efefffffffffefeg",
  "15/eg168/dg26/bcfcg14/bfddffbfeffffdfdfffefeffffeg23/eeg290/bdfff9g13/dffffbffffbfffff",
  "fbfffffbbg40/9fddd9bfdd99g24/bffcfdffffffffcfadffdfdfbfffebfbfff9bfffffbg23/bfeg25/bbg",
  "12/afefffffffffbffffbffffffefffabffffbfeg10/bg32/eeg15/ddddffdddfdg43/ddddfffeg41/eg15",
  "/9ffff99fffbg13/affffbg18/cfffadbfff9fafffafffffffafffffafffag19/eg18/bfffbffffbg14/bf",
  "fbffffffffbffbbffffffefffbffbffffefffbbfbffffeeffaffefeg44/dfdfdg13/afeg13/9fffffffcfe",
  "fbf9fdd9fffefff9fdd9fbfffbg43/dfdfffdfddg29/ddfffffffdfcfffdfddffffefefdfdddfffffffffe",
  "feg21/eg172/cff9g15/ddffffefeff9fdfbfffffffafeag37/bffffbg20/effbffffffbfffbbffffffffe",
  "fabffffffafffabfffffbaffeg26/efeg140/bg23/bfffffffffefbg22/bbfffffbfffefffffeag21/eg15",
  "/bdfdffddfffdg14/eg21/efefbfbbg10/bfffbg31/afeg21/ddfdf9g54/9ffff9bffffffbg400/bbfffbg",
  "18/efeg10/efffdffffffefefedb9ff9feffffbbfffbbfeffbfeeefeg21/eg294/eg22/effbg14/eg39/9f",
  "dddbdffddg13/ag11/bffcdfffffffcfcfeb9fdddfffefebdffddbffffffafeg159/"]

/-- Packed bitset 12 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask12 : Nat := sunMask% [
  "ffffffbfffbg13/bfffbg37/dfdfddffffffbg103/eg186/dg27/cfcg20/bg12/efeg28/eeg314/bffffbf",
  "fffffbfffffbbg40/bffffbffdd9bg48/bffffffbg10/bg23/bfeg25/bg13/bg27/bbg50/eeg76/eg41/eg",
  "21/9fffbg13/affffbg18/dfffadffffffbfffafffffffbfffffafffeg38/bfffbg19/bg22/eg16/bg13/e",
  "feg167/dg29/ddfffffffdg17/dffddg206/eg24/efeg14/effeg37/bffffbg20/eg25/abffffffbfffabf",
  "fffffaffeg26/eg263/dg19/eg21/eg53/efeg24/dfbg60/bffffffbg400/bbfffbg18/efeg21/effffdg1",
  "2/bffffffefffffeg24/eg294/eg22/effbg54/bffffbdg17/bg14/cffffffffdfdfebffffffffeffbfffd",
  "g170/"]

/-- Packed bitset 13 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask13 : Nat := sunMask% [
  "ffffffbfffbg13/bfffbg141/eg11/eg186/dg27/cfcg22/eg12/eg29/eg504/bg13/bfeg25/bbg17/bg33",
  "/eg140/dfffbg13/effffbg18/dfffadg10/afffffffefffffefffeg38/bg23/bffbg19/efffbg14/bg11/",
  "efeg158/dfffffdffdg29/ddfffffffdg17/dffddg206/eg24/efeg14/effeg37/bffffbg20/eg25/abg10",
  "/abfffffbeffeg290/dg41/eg17/bg35/ag26/dfbg890/effbg54/9fdddbdffddg13/bg14/cffffffffdfc",
  "febffffffffeffbfffdfbg168/"]

/-- Packed bitset 14 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask14 : Nat := sunMask% [
  "g10/bg189/eg168/dg27/cfcg17/dffbg12/efeg344/bffffbffffffbfffffbg171/bbg12/ag28/bg50/ee",
  "g22/ddg94/eg15/bfffffdfffbg13/affffbg18/cfffadffffffbfffafffffffafffffbfffag19/eg18/bf",
  "fffffffbg14/bffbg19/efffbfffffffefffbfffffffeeffeffefeg62/ag27/bg19/bg56/dg29/dfffffff",
  "fdffffffffdg219/eg26/eg14/efeg90/afffffffefffabffffffeg206/eg24/bg10/efffffeag43/dg41/",
  "eg53/efeg24/dfbg60/bffffffbg400/bg79/eg23/eg294/eg40/eg39/bfffffdg17/bg14/cffffffffdff",
  "febg10/ebg12/bfeg159/"]

/-- Packed bitset 15 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask15 : Nat := sunMask% [
  "g10/bg43/d9ffffffffbg11/bg105/eg186/dg27/cfcg14/bfddffffeg10/efeg325/9g13/dfffffffffbg",
  "12/bbg170/bbg12/ag16/bffffffefffbbffffbg46/eg15/ddddfffddg46/dddfffeg63/dfffbg13/effff",
  "bg18/cfffadg10/afffffffefffffffffeg19/eg18/bg23/bffbffffffffbg10/efffbffbffffffffbffff",
  "fffeeffeffefeg44/dfdfdg13/ag23/cfffbf9ffd9g17/bg43/dffffffffdg29/ddfffffffdfffffdffdg2",
  "19/cffdg15/ddg21/afeg67/bg22/abg10/abffffffeffeg26/eg257/bfffffdg41/efffffbbg46/ag26/d",
  "fbg67/bg799/eg25/bg54/bfffffdfffdg13/bg14/cdfffffffdfffebdfdfdfffefebg174/"]

/-- Packed bitset 16 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask16 : Nat := sunMask% [
  "g24/bffff5fffffffbff3g11/bfd9df9dffffbg11/b7fffff7bbg10/9fdf1g13/dbdf95fffffffffeeg39/",
  "cfcdffcfcdffefefffdfdffffffffe77f7feffcffffffffeeg11/cffdff5ff5g126/dffd5g26/9f11g11/b",
  "f99f99fff733ffffffffbf73ffffbfffbffbffffffffb7f1fffffffd9ddff99df9g487/effa3bg12/af67g",
  "13/3ffffffefebabaffabg10/bfbef6723g18/afefag13/afea77fdf5ddfffc6g44/dfdddfff6fffffffff",
  "efff7fff667ffffcffffffffeffdffffffffdfddffffef5ffffffdfff8g13/cffff1g18/dfff8deff9fdff",
  "ffafdff99feffff3efffe3cfffcfffffffcfff9g10/9f9cffdf5fbf3g20/cbg11/9f2ffffffffcffbffc9f",
  "8fffff2fff9f9ffeaf7fffef6ffeg12/ag10/d9f9g10/7fdfcfcfdg13/cf6dg12/dfffffffefcddfefeeff",
  "ff6e7fdffddfffff7feffe7fefff7fffffffff4f5fffffffffcddfffffff9f5bfbbfc9fbg12/affbf3ffff",
  "fffffd4fffffffcfff9bdfe9fbff6f6fffffffff6f2fafff63afff0fffffff8f4f0g13/8fc99g122/9dg34",
  "/cff0fffffffffc989f8d89fffe36ffdf9fbfffffffaf26bf8ff4ffffffffacf8g14/8cf9fbffffbg20/6f",
  "7bfffffffff72bffffffefffabfffeabffffabfffffbef76fbbf77ffbfff2g19/efefafaf6e3g241/bff1f",
  "faffb2g13/dffdfdfffffffff1c5fffffffff98fa9f9cfffffafbffbg14/89ff8ffffffffbff9fffffffd9",
  "fb8df9ff3599fdfb9ff9fbg12/dffff7fffffff9fffbg12/bbfffffff3f39ffbfffbf7f7bbf3fbfdg10/db",
  "g10/dffbfbf9fbg242/dff5dg19/eff6g11/4ffffffffefffefdffddffffeefdffffffff77fffffffcfffc",
  "fffffffcfffcg13/cffc5g243/5fddefee7g37/dfddfdcfecddffefffddddddef66f7fff7f7eg23/cccddd",
  "de4cd5fffffffffaeg17/bbfffffffffaabffffffffebabffefabffeaabg16/ebffffafffffffffefbg10/",
  "bbfffefbf9fddd9cffd4g13/9ff775fffffffff54fffffffdfcfc9ffcdc9ff6f639fddd9g12/8g13/4g21/",
  "d95fdfafeg15/cf6f7ffffffff9ffcfffffffcfcfcf88dfcfff6fefdddfffebefefbf7fffc8g10/cbcg10/",
  "9cfffffffff"]

/-- Packed bitset 17 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask17 : Nat := sunMask% [
  "g24/bffff7g22/bg23/bg19/9fdf7g28/eeg39/efefffffffffefeg14/e7g16/eeg150/dg29/7g22/7g12/",
  "7fffffffffbg11/b7g510/ebg13/bfe7g13/7g10/bbg17/bff67ag52/deg52/7g24/cg41/bg41/adg10/ag",
  "17/eg62/bg13/6ffffffffeg14/6fff9fdfffffffffef6g158/dfffffffcg15/effff7g10/7fffffffcg13",
  "/6f7g13/efff7fffff7fffffffcf6f7g176/eg24/e76ffdfdfffffffffaf76ff9g11/affeg24/bg20/ef7b",
  "fffffffff77g11/abg10/abfffffbfff6g12/eg277/eg59/bg413/dg23/eg14/effffffffefffeg10/eeg3",
  "1/efffeg261/dfddefeeg40/dffdffffffffefffdddfddef66g106/effbg56/ddd9fffddg39/cff9ffffff",
  "ffeffbfffdf9g26/dg141/"]

/-- Packed bitset 18 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask18 : Nat := sunMask% [
  "g40/bg11/bg11/bg19/bg11/9fdfbg13/dfdg13/eg41/eg11/eg14/e7ffffeffeffffffffeg18/7g160/bf",
  "7g22/7f3g10/77g20/b7f3ffffffffbffffdfdfdg610/ceg52/6g13/7ffff67ffffcg22/ddffffeg12/8g4",
  "1/ag11/ag12/bffffebg27/dfffffffdg264/eg27/dfffffffff7f7g13/efff77efff7fffffffef7f7g13/",
  "cfdddg122/bdg34/eg24/e76g14/af76ffbg11/affag14/ecfdffffffbg34/3g11/abg10/abfffffffff6f",
  "bff77g28/efffff6f7g241/bfffffbfffbg53/bg19/bfffbg11/bg741/dfddefeeg40/ddfdffffffffefff",
  "ffffffefefffffffffeg23/cfcddddfccddg50/effbffffffffeefbg17/bg14/eg17/efffffdddffffddg2",
  "8/77fffffffffcff9ffffffff6ff3g78/efeg10/bg12/efefffffffff6fefffffffefffefbf7g15/ebeg10",
  "/befffffffff"]

/-- Packed bitset 19 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask19 : Nat := sunMask% [
  "g37/bffbg11/bg11/bg11/bg52/eg52/eg16/eg200/bg23/bffffffffbffbg529/effebbg12/ag16/bffff",
  "ffefffbbg75/eeg52/eg66/bg13/effffbg22/ag11/afffffffefffffffffebg37/bg23/bg11/bfeffffff",
  "ffeg14/effffffffeafffffefeg44/efeg15/eg23/eg13/eeg56/bg47/efffbg11/eg13/bfffeg194/effb",
  "g38/afeebg36/bg47/efffag11/afffffffeffeffbg407/bffffbg29/bg31/bfffffbfffbg315/efffffff",
  "fefffeg10/eg426/eg28/ebbg10/efffffffffeeabg16/eg37/bg51/ebffffffffefebg55/bffffafeg28/",
  "bg24/efeg13/bg41/"]

/-- Packed bitset 20 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask20 : Nat := sunMask% [
  "g40/bg11/bg11/bg11/bg41/bg10/eeg41/eg11/eg14/eg197/bfbbg23/bg16/bg27/bffffbbffbg487/ef",
  "fag14/ag16/bffffffffebbbg18/efefbg37/effeg11/eeg52/eg18/eg34/eg12/bg18/bg22/ag11/ag17/",
  "ebg27/bg134/efeg15/eg25/eg12/eg46/efffffffffbffbffbg17/affffbg22/bbffffffffefeffffffff",
  "fefafafffebg30/afebbg158/eg14/bbg25/afeebg31/aefbg41/eg11/ag11/ag10/eg34/efffffefbg745",
  "/effeg11/eg23/eeg49/effeg371/ag18/bbfffffffffabg10/bebffffffffeaag17/eg33/eg53/effbfff",
  "fffffeffbg91/bg24/efeffffffffbffefbg30/befffffffff"]

/-- Packed bitset 21 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask21 : Nat := sunMask% [
  "b359d9g18/bf79f1b75d11f35b91fffffffbffbbf7ff77f35b31f37f33b37d31bf5b11b3fff3ffffffb3f9",
  "1g13/b359396e5fce665fc6g18/665f56765f4g11/ee777f77eedfce675f4667ff4ee65f47f6ff46fefffe",
  "66ff5ffffffffedfce665f4efaf8c8facffcg19/ac8d8fbcacffffffffbd9fffeeefefaca88faf88afffff",
  "ffada9afacf88fafaf8fef88ffffffffacd88fbf999ffffff6e4444g12/2b40002a40103a7280fffffffac",
  "8f8eeeeee2a42016e46656ff444eb5af4aa4f40fafff8faf22fffffffaacf882a40082262ea224000g18/2",
  "25050335b19fffffffac88876f66723f2023f4408235521225200b34f20fafff823f00fffffffeecdcfaac",
  "8f8ffffffa25001g12/a24200a24050f24200fffffffac89cef67f6a65200b35151ff4400a25a00fffffff",
  "afefaa2f00fffffffeecdcfa24458g120/aac8e9afc8e8g13/242f0224030ffcfecfffffffec8a9fe66762",
  "243f0a24031fb44202a5220a26f20fff9fff3f22fffffffaacda8g126/2640c8264040g18/2e4f5037424f",
  "fffffffef8c877777f2f434f264040274440265f40a66f48fef8f8aef8cfffffffaec9c836406bffc8c8fa",
  "cc8cg13/acf8afae898faca88fffffffac88cffeefefacf88fac88ffbcc88fadac8fffffffaf8fafafa8ff",
  "ffffffae988fedcecg246/3fff00g12/2fff00afc898g15/c986fe6fe2f42002f40442f4f202fff22af6f2",
  "2ffffff2ff21g13/2f4008f2f4f8ffff00g15/948f2f010f2ff32fffffffaf888f6f666f2f200f2f000fff",
  "400fffa00f2ff00fffffffaff8ffffffffeff88f2f00a22c6ff22e600g12/22c6102fc61136c6f2fffffff",
  "bdf9977f777a2c64022c600ffffff62d600a2cf00fafef82afe0fffffffaacf8922cf0af24fc8ffc888g13",
  "/24f40fa401ff6420ffffffffac888f7f666f25308f25000ff44f0f25280f24f40fbf9fff2f00ffffffffa",
  "c9f8fa4f0c234fc8634000g12/234000234030774644fffffffbc8886ff676234a0f23401063f404235200",
  "af4f0ffbfdf9abfaafffffffabdd88335119226ffba26ffag12/a2effaffffff3f6ffafffffffaeffafeef",
  "ee337f3b22ff2a23ef6a627f2aa26f2afffffa22ff2fffffffaaefab326f2baaeafeaac8acg12/aed88caf",
  "c89dbaffccffffffffddddeeeeeeaaca8cabe8adffffffaadaffaaef8cfafafeaaf88fffffffafc98cbacf",
  "8cg121/bf9fff3f11dg13/3f119f3f119f3fff9fffffffbfbbbf7fffff3f319f3f119fbf51bf3f319f3ff1",
  "bfbf9f9f3f13g10/dddffffffa2d0ff2f4g15/2263ffaacfff3262fffffffffeccfff666ff22ffff2241ff",
  "234cff2f52ffa34ffffff8ff22f8ffffffffaad9ff2260g123/eeafbfac8adg13/acf89feccdg14/ac8edf",
  "eeeeffaca89facf99fbcc89fedecdfacfadfaf9f9fbf98ffffffffbd99bfbe88f7751f9ff4030g12/7a400",
  "1624090724200fffffffaeaaaeeeeee6a4200624010675c016f5280ef6f22faf9f862f10fffffffefc9f8f",
  "fffff22cfd962c410g12/23f01036cf10bacef8fffffffbc8b876e67723c21022f0102fc411ffffffa2cfb",
  "0faf8f923f0ffffffffaac99862c418bf4fceaf6223g12/af4102afdcdabf422fffffffffc88afff777afc",
  "202af4f02ef4446af7f02af4f42fffcffafff0fffffffefcdcfaf4f0af240dff2f010g13/24010fa4110f2",
  "421fffffffffc898f66676f24f30f24010f34410faded8ff4f10fefcfcf2f0g15/24f18g24/a24f4022405",
  "4bbdbd9ffffffffccc8667666666262f24040234460a75260fffffffaf8fa22f8fffffffffac9c8f24448"]

/-- Packed bitset 22 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask22 : Nat := sunMask% [
  "b359d9g18/bf59f1b35911f35b11fffffffbffbbf7ff77b35b11b37b33b35d11bf5b11b37ff3ffffffb3f9",
  "1g13/b35919665fce665f46g18/665f56765f4g11/ee777f77eedfce675f4667ff46665f47e6ff46fefffe",
  "66ff5ffffffffedfce665f4efaf8c8facff8g19/ac898fbca8ffffffffbd9fffeeefefaca88faf888fffff",
  "ffada98facf88faf8f8faf88ffffffffac988fbd999ffffff6e4444g12/2b40002a40103a5200fffffffac",
  "8f8eeeeee2a42016e44456ff4442b52f0aa4f00fafff8faf22fffffffaacf882a40082262ea224000g18/2",
  "25010335311fffffffac88866f66723f2002f4000235501225200a34f00fafff823f00fffffffeecdcfaac",
  "8f8ffffffa25001g12/a24000a24010f24200fffffffac898ef67f6a25200b35111ff4400a25200fffffff",
  "afafaa2f00fffffffeecdcfa24018g120/aac8e9afc8a8g13/240f0224030ffcfecfffffffac8a9f666762",
  "243f0224031f34420225220a24f20fbf9fff3f22fffffffaac9a8g126/2640c8264040g18/264f5037424f",
  "fffffffef8c87777772f434f264040274440265f40a64f40fef8f8aef8cfffffffaec9c8364049ffc8c8fa",
  "c888g13/acf88fac898faca88fffffffac888ffeefefacf88fac88ffbcc88fada88fffffffaf8f8faf88ff",
  "ffffffac988fedcccg246/2fff00g12/2fff00afc898g15/8986f66f62f42002f40002f4f002f7f22af6f2",
  "2ffffff2ff01g13/2f4008f2f0f8ffff00g15/100f2f010f2ff32fffffffaf888f6f666f2f200f2f000fff",
  "400fff200f2ff00fffffffaff8ffffffffaff88f2f00822c6ff22c600g12/22c6102fc61132c6f0fffffff",
  "bdf9977f77722c60022c600ffffff22d600a2cf00fafef822f60fffffffaacf8922cf08f24fc8fbc888g13",
  "/24f00f2401ff2420ffffffffac888f7f666f25300f25000ff44f0f25200f24f00fbf9fff2f00ffffffffa",
  "c9f8f24f08234fc8234000g12/234000234010774644fffffffbc88867f67623420f23401023f400235200",
  "af4f0ffbf9f9abfaafffffffabd988335119226ffb226ffag12/226ffaffffff3f6ffafffffffaeffaeeef",
  "ee337f3b22ff2a236f2a227f2aa26f2afffffa22ff2fffffffaaefab326f2baaeafeaac88cg12/aad88caf",
  "c89dbaff8cffffffffddddeeeeeeaaca8cabc88dffffffaadaffaacf8cfafafeaaf88fffffffafc98cbacf",
  "8cg121/bf9fff3f119g13/3f119f3f119f3fff9fffffffbfbbbf7f77ff3f319f3f119f3f519f3f319f3ff1",
  "9fbf9f9f3f11g10/dddffffff2250ff2f4g15/2263ffaacfff3262fffffffffeccfff666ff22ffff2241ff",
  "2344ff2f52ffa34ffffff8ff22f0ffffffffaad9ff2240g123/aeafbfac889g13/acf89feccdg14/ac889f",
  "eeeeffaca89facf99fbcc89fedecdfacf89faf9f9fbf98ffffffffbd999fbc88f7351d9ff4010g12/62400",
  "1624010724200fffffffaeaaaeeeeee6242006240106354016f5200ef6f22faf9f862f10fffffffefc9f8f",
  "fffff22cfd922c010g12/23f01022cf10bacaf8fffffffbc89866e67723c21022f0102fc411ffffffa2cf1",
  "0faf8f923f0ffffffffaac99822c018af4fcaaf6223g12/af4102afd89abf420fffffffffc88aff7777af4",
  "202af4f02ef4446af5f02af4f02fffcffafff0fffffffefcdcfaf4f0af240dff2f010g13/24010f24110f2",
  "421ffffffffbc898f66676f24f10f24010f34410fada98ff4f10fefcfcf2f0g15/24f18g24/224f4022405",
  "0bbdbd9ffffffffc8c8667666226262f24040234440235240fffffffaf8f822f0fffffffffac9c8f24048"]

/-- Packed bitset 23 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask23 : Nat := sunMask% [
  "g24/bffbfbfffffffffbg32/bfffffffdffdbffffbffffffbff9bg13/bfdfbdfeffffffffeg26/6ffeg38/",
  "77ff7f6ffe7fffffffeg11/effeffffffffefffbffcg30/beg15/eg23/dfdbg15/bfffffffffecd89fff99",
  "dg37/bf3g32/7ff77g20/bf33ffffffffbffffbbfb9g132/bg13/aebabfffffffaebeg13/efeg24/bd9g12",
  "/eeffcfffffffeecdcfaacdddg120/bfebebbfebebg26/efeg14/e6f77g13/bff333b7bf3f37fbbfffffff",
  "3fbag145/effdg27/7g34/6ffffff7ff57efffcdg21/ddg33/eg29/eg17/effbfffffdg26/e9fffffffdg2",
  "46/bffffbg12/2fff23g42/2f7f2fbfff73afffafffffff6ff3g14/afdd9dg120/bbffffbfffdg13/33ff7",
  "ffffffff7fff7g12/77ff77g18/73ff77bbdffdffffffbbffdffffffffbffddbbdfdfffffebffeffbg27/3",
  "eg34/7fbff7ffbg26/effbffefbfefefefefebg14/337377g24/6ff777g12/73f777337777g13/bfbeffff",
  "fffefffffbffbg122/bffbg33/bg41/bfbg15/bfbbg10/bbffbg607/bg24/effffffffbfbg15/eg20/bbff",
  "fbfbffffeffffffffafbag163/bg47/efffffbffffbg12/ag11/efefffafeg12/dfbg14/7777ffffffffe7",
  "7g15/67f7g84/e76f67fffffffbfbg14/667767g12/236763b75371g12/aaf9fffffffffac9d9ffffff"]

/-- Packed bitset 24 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask24 : Nat := sunMask% [
  "g24/bg47/bg11/bg11/bg19/dffdfeg77/77ff7f6ffe7fffffffeg11/eg202/7ff77g20/bf73ffffffffbg",
  "141/bg25/aeg44/bg13/effefffffffffcdeffecffdg126/bffffbg26/eg37/333f7ff3ff7fbg223/6ffff",
  "ff7ff7fefffeg22/dg34/eg47/effbg32/edfffffffdg264/eg47/6f7f7fffff77g12/6g17/efdg124/bg3",
  "5/7g41/bfffffbfffdg19/bffffffdffffffffbg69/7fbff7g29/effbffeg343/bg707/eg223/eg35/efef",
  "ffefeg12/dfbg26/e7g104/efeg10/bg36/efefbffffbg12/aag11/bfffbffffff"]

/-- Packed bitset 25 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask25 : Nat := sunMask% [
  "g72/bg11/bg11/bff9g19/dfeg35/7ffeg38/7fff7feffe7fffffffeg11/eg11/efffbg34/eg42/bg15/bf",
  "ffffffffefda9g78/7ff77g22/73ffffffffbg141/bg69/bfbg13/eg11/efffffefffdg120/bfffebbffff",
  "bg64/333ffff3ffffbg10/bag148/dg27/7g34/6ffffff7ffffeg26/dg85/bg33/9g272/eg47/6fff7ffff",
  "f77g12/eff7g14/effdg122/bbffffbg30/7g41/bffffbbfffdg19/bg85/7g53/bg62/77f77733f777g13/",
  "bfbg140/bg98/bbg695/bffffbfbffffeffffffffeffeg211/eg23/ag17/eg14/dfbg27/7g152/efffffbf",
  "fbfbg12/eaf9fffffffffbf9f9ffffff"]

/-- Packed bitset 26 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask26 : Nat := sunMask% [
  "g72/bg11/bg11/bfffbg15/dffdfeffffffffeg68/77ff7f6ffe7fffffffeg181/7g35/77g20/bff3fffff",
  "fffbffffffffdg132/bg25/aeg61/dfffffffffcdefeecdddg369/dg62/effffff7ff7fefffcg22/ddg33/",
  "eg47/effbg32/edfffffffdg264/eg47/ef7f7fffff77eg11/eg17/effddg122/bg35/7g41/3ff77fbfffd",
  "fffffffbffdffffffffbffffffdfdffffffbg33/7g35/7fbff7g29/effbffeg343/bg707/effffffffeffe",
  "g222/bg32/eg12/dfbg27/7g104/efeg10/bg34/e76767b77773g12/eag11/bfffbffffff"]

/-- Packed bitset 27 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask27 : Nat := sunMask% [
  "g39/bg32/bg10/dbffffbffffffbff9bg13/bffffdfeg35/7ffeg38/7fff7f6ffe7fffffffeg14/effffff",
  "ffefffbffdg30/beg15/eg23/dffbg15/bfffffffffecda9g45/7g35/77g22/73g177/ebeg13/efeg52/ec",
  "fefeefdfdg369/dg27/7g34/6ffffff7ffffeg26/dg34/eg29/eg17/effbfffffdg26/e9g254/bg17/6fff",
  "77g48/bfff73afffafffffff6ff3g14/affdbdg121/bg23/7g11/7fff7g13/7ff77g19/bfffffbfffdffff",
  "fffbg11/bfffffbg43/7eg34/7ffff7g29/efffffffbfefeffffffbg14/77777g25/6ff77g13/77f77f337",
  "77g14/bfbg14/bffbg879/bg17/eg20/bg11/effffffffeffeg286/777fffffffff77g15/e7g88/7f77fff",
  "ffffbfbg14/777777g12/737773f75371g13/bf9fffffffffbd9f9ffffff"]

/-- Packed bitset 28 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask28 : Nat := sunMask% [
  "bffdg49/bg10/b9g17/dbffffbfffffffffbbg18/dfefffeg31/6ffeg38/7fff7feffe6ffffffeeg11/eff",
  "fefefffefefdfbffdffdg28/efffffffffddfffeefffffefedg14/dfbbfecfag10/9fffffffffecdb9g57/",
  "dg47/73g149/73g26/e766g12/efeff6afffe2g16/77g12/efff7ffffffffeefffeefffeg120/baefebbff",
  "ffbg13/66ffeffffffffeffeg13/e6f7ebf7ffag12/bbffbbfb7fbbfffffffbfbaffffffffeeffeg132/7f",
  "fdf7g67/7ffffeefffeffffffeg12/efdfefffffffffdfag19/eeg29/effffffffbg17/dg13/afbfffffff",
  "ffae9g254/bffff9g16/eeg21/dbffffffeg18/bfffbbbfffaafffffffffbg14/bffdbg121/bbffff3fff7",
  "g13/77ff7ffffffff7fff7g11/977ff77b3fff1g13/bffffbbfff9fffffffbff7ffffffffbdfffbbfffffa",
  "fffeg31/6f7eg20/77ffeg13/b7g28/eeffefaffbeefeffe7fd57g13/676777g24/7fff77abffbg13/3357",
  "35g13/bfbbg13/bff9fdfbfffbg18/eeeffeg25/eefefbbfffbg16/bbafefeaffffffafffafffffffffeff",
  "bbeffbg367/bfdg51/23g16/7fdfffabefffffffffbff9fffffffffafbg253/bg21/7effffffff7f7g15/e",
  "effefbfffag15/3bbff6feeg150/bg26/7g25/bfff7fffffffag17/7afeffeffffffag17/affffefeeffff",
  "ff3f3g13/6e776fffffff7ff7g12/bffe7fff3efb2g17/bg15/3g44/e66g33/ef6g15/b753g14/eaf9ffff",
  "fffffac9fffaffff"]

/-- Packed bitset 29 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask29 : Nat := sunMask% [
  "g84/bffffbfffffffffbbg18/dfefffeg31/7ffeg38/7fffffeffe7fffffffeg11/efffffefffefefffbff",
  "fffdg28/eg42/bg15/bfffffffffefdbdg105/73g150/bg29/eg12/effffeg36/eg12/effffeefffeg124/",
  "ebbffffbg29/eg16/7eg18/bffffbffffbbfffffffffbag218/7ffffeffffeg21/dg119/9g254/bffff9g1",
  "6/eeg29/eg18/bffffbg15/bg14/bffdg123/bffff3fff7g13/77ff7ffffffff7fff7g13/7ff77g19/bfff",
  "fbbfffdg19/bffffbbg130/7fff7g13/77f777g24/7fff77g18/33f777g13/bfbbg13/bffbg870/eg30/eg",
  "21/bfbffffeeg246/ag17/ag16/3g17/eg171/bg14/eaf9fffffffffaf9ffffffff"]

/-- Packed bitset 30 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask30 : Nat := sunMask% [
  "g84/bffffbfffffffffbbg18/dfefffeg31/6ffeg47/e7fffffffeg17/efffefefffbffdg31/eg15/eg28/",
  "ecfag10/bfffffffffefdbdg105/73g177/efeeg12/efeg52/efffffefffeg366/7ffdg74/effffeg21/dg",
  "34/eg29/eg42/bg11/9g254/bg77/bfffag10/bg14/bffdbg131/7g14/7g11/7fff7g13/7ff77g29/9g31/",
  "bg35/7ffeg74/bffbfefffff7fff7g13/6f777g25/7fff7g38/bfbbg13/bff9g566/efeg12/dfffffffffe",
  "g305/eg32/eeg246/bg32/7g16/e776g10/7g15/e7g41/7g46/7g70/bf9fffffffffbf9ffffffff"]

/-- Packed bitset 31 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask31 : Nat := sunMask% [
  "g53/bg11/bg55/efffeg31/6ffeg74/efffefeg60/eg335/e776g12/efffffaffffag43/efffffefffeg12",
  "2/efeg33/effeg17/eff7ffeg299/ag59/bg43/afbg254/bg45/bg61/bfffbg127/3fff7g26/7fff7g11/b",
  "f7ff77f7fff3g48/bffffffag35/6ffeg20/77g46/efffffbffbfeg59/abg52/bffbfffbfffbg49/effffb",
  "bfffbg52/bg470/eg255/bg31/7g23/bfffeg227/bg65/efefffffff3g43/bfff7fff3eff2g163/bfbfffb",
  "ffff"]

/-- Packed bitset 32 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask32 : Nat := sunMask% [
  "g39/bbg11/bbffff77ff7f33ff7f33ff7ff3ff5ff5bffffbffffffbfff3g13/bfddfdfe5fffefffcg41/eg",
  "11/ef677f67ffffffe75f67f6ff47ffffffeeg12/dfefffdffffafdf9ffcg28/beacg15/eefffbeeabfafa",
  "effffffffadadbfaffabg19/bcd89g30/7f757g10/39g10/9g14/7f777f7ff77fff5bffbfff7g11/3fffff",
  "ffbfdfffffd99g607/6ff44g26/7f75g10/ccdg10/ef66f66f67f7f766ff67efff4dffffffefffefffffff",
  "effdcffffeffffefd9ffed8g14/eeg23/efafffeffffbefafffebaffbffabfafbc9g13/eff8ffffffffbe9",
  "fdfefdfdg246/3fff0g13/6ffff7g21/c9b7fe6ffff66232ff267ffffff2fff63afff23ffffff2fff1g13/",
  "afe89ff3f7f9ffff7g17/7dfffffff3ff73fffffffffbd9f7f77ffbf773fbfbfbfff773g10/51fffffffbf",
  "fdg11/dffbfbdffacefffff71g14/6eef5fffffffee6f3g10/99fffffff3ef6ff7e6fbfffffff2f663f2ff",
  "01fffffffaff0g11/89facf9ff34g34/7ff2g11/aff7f66ff77f2ffb76ffff66fff357fff3ff6ffffffff3",
  "ff3ffffffffbcffffbcfbfe3ffff6ff8g14/effcg23/8ff6ff6fff3feff63f2ff67f6ffffffffag12/bg10",
  "/abfdffbff9g363/bf9fffff1g15/7f57g22/bbff7fffffbffbff7f77ffffffff3f35ff3ff3ffffffff3ff",
  "3g10/ddffffffff7dfff6feg15/66e7fffffffff6e6g10/ccfff6feffffffffeefffff7eeff6ffeffe7g10",
  "/7g11/efddffeeecg243/777ffff543g14/ef4fffffffffafe8g11/affefefffff62f6af63f677e2f6f5fc",
  "fefff6fffffff62ff2g20/3ffd96fff3g13/67ff75fffffffafffbg10/b977fff7f3ff3322ff376ffff3ff",
  "ffffe3fff3ffffff23g10/ebffbbfefffdffefefffeaag28/abfffffffffeaabffffffffeeabffefabfffe",
  "efffffebffffebg10/ag15/efbff65ddffff51g14/66777fffffff3f71fffffffffcf99f66777f76f33ff6",
  "733g17/1fffffff2g48/7f75fffffffbfbdbg11/b777777f777f7f3737b337773b75371g13/bg11/bd9f9f",
  "fddff"]

/-- Packed bitset 33 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask33 : Nat := sunMask% [
  "g40/bg11/bg11/bg18/dbg11/bfffbg13/bffffdg10/eg41/eg11/eg14/7fff7f6ffe7fffffffeg181/3bg",
  "10/9g23/77ffffbg18/3fffffffffdfffffdf9g607/effdg42/cdg18/effffff7ff77efffcdg21/ddg17/c",
  "g15/eg23/efafffffffffefag12/bffffd9g26/e9fffffdfdg246/bg17/effff7g21/d9bg24/bfff73afff",
  "afffffffeg17/affd9g122/bg50/ddg10/7g14/3f777fbffddfffffffbffdg14/bdfdg41/2g11/ag11/ag1",
  "0/7ffff7g29/efffffefbg986/eg11/effeg11/eg35/effffffffeffeg20/bfffbeg45/b9g10/bbffffffe",
  "ffffbffffffebfffbg19/bffbffefffdg50/ebfbffffffffeffbg17/bfffffbg26/eg12/ddg16/777fffff",
  "ffff77fffffffffcff9ffffffff6ff3g80/7f77fffffffbfbfbg11/bffffffff77f7fffffff37773f77373",
  "g13/bg11/bfffbffffff"]

/-- Packed bitset 34 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask34 : Nat := sunMask% [
  "g39/bbg11/bbg10/bbg18/bffffbg24/bffffdfedg61/eg20/6ffd7g22/effffffffefdfbffdg30/beg15/",
  "efffffefeg46/da9g45/7bg10/dg48/3g628/dg29/7g13/dg30/effffdffffffeg14/dg10/efdbfffddg15",
  "/eg23/efafffefffffefag35/bg10/9g254/bg44/d9b7ff7g26/afffbfffffff6g17/affd9g122/bdfffff",
  "ffdg14/7g15/3g10/d9fffffff3g23/3ffd9g10/dg14/bffdg41/eg11/afffffffff7fag53/bfeffffffff",
  "9g41/9ff6ff7fffbg52/bff9g363/bfffffffbg15/7g25/bbffffffffbffbg20/bffbg428/bg17/eg234/e",
  "ffbg92/6777fffffffff77fffffffffeffbff67ffff6ff3g23/7g56/7f77fffffffbfbfbg11/b777f77ff7",
  "ff7g43/bf9f9ffffff"]

/-- Packed bitset 35 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask35 : Nat := sunMask% [
  "g39/bbg11/bg11/bg49/bg15/eg41/eg11/eg17/eg29/effffffffaffffffeg28/bfag22/eeebg13/bfbg2",
  "7/bffebg45/bbg10/bg29/bg36/bg607/effeeg41/eg19/efffffeeffeg34/eg12/bg41/ag11/ag12/bfff",
  "febg27/bg254/bg55/efeg13/afffebg30/afebbffbg35/bfffbfffffffffbg13/bg11/bg43/aeg22/efef",
  "ffffffffeg14/bbffffffffefeg14/afeebg28/abfaefbfffeg37/eg11/ag11/ag10/eg40/efbg482/bfbf",
  "ffffbg41/bbg26/bfbg524/eg45/bbg18/effffbg30/efffbffeffffffefeffffaeg28/ag11/aabfffffff",
  "feebg18/bg34/bg51/effbffffffffeffbg174/"]

/-- Packed bitset 36 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask36 : Nat := sunMask% [
  "g39/bg13/bg60/bg11/efffeg41/eg11/eg47/effffffffaffffffeg28/bebeg20/befeg94/bbg10/bg678",
  "/eg41/eg55/efffeg32/eg26/affffffffbffag44/bfbfffeg250/bfffeg103/afebbffbg35/bfffbfffff",
  "ffffbfbfffffffbg83/eg26/bffffffffbffeg50/effbffbeg37/eg11/ag11/ag44/bffffffefbfefffffe",
  "ffbg14/eg26/bfffffffffbg46/abffffbffbg371/bg41/bfffffffffbffbg63/eg28/eeg69/efffffefeg",
  "369/eg17/eg12/afffbg10/bbg61/eg12/ebeg29/bfffffffffebabg10/bg53/bg26/eg24/efbbffffffff",
  "efbg175/"]

/-- Packed bitset 37 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask37 : Nat := sunMask% [
  "g52/bbg10/bbg53/bfeffeffeffeg25/767f6g11/eff77f77ffffff67g44/efeeffeffafffbfeeg29/efef",
  "fffffffbffffffeffffbefafffffeg22/bfbg48/7ff777ffffff7f77f7g11/bg12/7ff777g23/bg30/7e6g",
  "40/eeg15/7g42/effffeeg11/e73g15/66777fffffffe6767fffffffeefbfef6fffff7fa3ffff77g19/eff",
  "fbg13/efffffeg370/3ef3g29/7fffffffffefffb7ff7fffffffffef7f7g21/bfbg12/bffbfffffffbffef",
  "fbfeefeg14/eeg22/aefafffefffffefabg25/bfffbg13/afbg254/3fff6g41/bb6fe7g11/7f7g42/affba",
  "ffafffbffff6g26/7ff77g11/bf6f767f3ffebf6f767g37/effeg16/77g14/7fff7fffffff7f7f7g10/bbf",
  "7f777f7fff3f7f7f7g23/bg22/bbfaeg22/66g10/6ffeffffffffaffaffffffff37faffeff6g20/bg17/af",
  "ffffaffafefffefefefeg13/efeg13/effffffffbefefeffffffbffefeg41/bbffafbffbfffbfffbbf7g15",
  "/eeeg22/beffffeefeffb7fbb6eff6g24/bg12/bfffefbbffbbg396/7767g15/66g52/effffeg127/effff",
  "febg16/eg23/efefffeg38/bg15/bfffffbaffffffbg18/7ef7ffffffff777g16/effeffbffebeeg23/aff",
  "fbg153/bg40/effbg65/bfafffffef37g14/6e777fffffff7f77fffffffffefbbf7e77ff3efb3f6f777g43",
  "/afffbg120/"]

/-- Packed bitset 38 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask38 : Nat := sunMask% [
  "g53/bg11/bg55/effeg32/effeg80/efffbg34/eg15/efffffefeg28/bg752/3ff3g29/7g13/bg39/bg17/",
  "bg13/bg19/eeg23/efafffefffffefag44/bfbg254/bg45/bbg60/bfffbg130/77g14/7g11/7f7g15/7f77",
  "ff7g59/beg34/7ffeg11/affffffff77fag44/bfffffbffbfefffeg19/eg29/effffffbffeg49/bffbg520",
  "/e7g357/7g17/efffffbg29/ag198/effbg67/efffffff3g15/6e777fffffff7f77fffffffffeffbffe7ff",
  "f7efb3g174/"]

/-- Packed bitset 39 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask39 : Nat := sunMask% [
  "g53/bg67/effeg32/effeg14/77f77g55/efffffeg38/eg21/efeg28/bfbg77/bg41/bg73/eeg58/effffe",
  "eg29/eeg11/e767fffffffeffffeg36/efffbg19/eg370/3ff3g29/7fffffffffeg43/bfbg12/bffbg13/b",
  "g19/eeg22/eefafffffffffefag26/bg17/afbg254/bg45/bbg60/bfffbg130/77g28/7g15/7f77ff7g59/",
  "aeg34/6ffeffffffffeffaffffffff77fag44/efffffaffbfeg23/efeg23/eg10/bg52/bffbfffbfffbg18",
  "/eeeg28/efffffb7g32/bg12/bfffffbg403/e7g69/effffeg250/bg31/7g23/bg29/bfffbg153/bg40/ef",
  "fbg67/efffffff3g15/eeg10/7g12/effbfff7fff7efb7g174/"]

/-- Packed bitset 40 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask40 : Nat := sunMask% [
  "g53/bg106/eg11/eg13/67g44/effffffffaffffffeg29/efeg20/befefffffeg22/bg50/7ff777fffffff",
  "ff7f7g11/bg15/777g56/6g41/eg15/7g47/eeg490/3ff3g29/7g13/bg13/ef7f7g36/bffbg10/eg47/efa",
  "fffffffffefag26/bg17/bfbg254/3fff7g58/7f7g42/affbfffag35/7ff77g19/3ffeff6f76g41/eg16/7",
  "7g14/7g13/7g21/7fffff7f7g51/beg34/7ffeg11/affffffff37fag26/bg17/bffffffffbfefffefeg17/",
  "eg27/effffffffbffefeg41/bbffbfbffbg520/e7g74/eg270/eg11/7g23/bffffeeg23/ag157/bg40/eg7",
  "0/efffffff37g14/eg11/7ff7fffffffffefbbfffffff7efbff7ff77g168/"]

/-- Packed bitset 41 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask41 : Nat := sunMask% [
  "g119/bg40/eg80/ag36/efeg21/eg30/bfbg63/7f7g53/bg73/eeg58/efffffeg490/3ff3g29/7ffffffff",
  "feg19/7g38/bffbg57/befag11/ag44/bg256/bg45/bg61/bffbfffag62/eg44/eg19/7g29/7g21/7fffff",
  "ff7g51/aeg22/eg11/7ffeffffffffeffaffffffff37fag26/bg17/afffffeffafefffeg19/eg15/efffff",
  "fffbffeffffffffbffeg43/bbffbfbffbg27/eg69/bg23/bg398/e7g69/effffeg134/bg42/eg58/bfffff",
  "bag38/7g23/bg29/bfffbg153/bg109/bfefffffff3g15/eg11/7g12/efbffffffff7efbg50/efffbg120/"]

/-- Packed bitset 42 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask42 : Nat := sunMask% [
  "f9d88df9f88bfffaebfffag11/cdffbfaaff9d8abfff8a9fffffffffaabffd889f9d88ff9dcf9g19/9dffb",
  "f9db9g13/cefeefcfcccdcededdcfcccdcecddfffffffdfcccfffccedffffffceefcfcecccdcecccdfeccf",
  "dg18/ceeeffcfccddffffff89ec8d99ec8b8fe8df88f8cd8bec89aaeabf8ae8fdebeafbcfe9f9ffffff98e",
  "a8988e8c988e89d98ecc9g18/88e8fbc9e899ffffff89f8fd88c88b8fc8e988f88dcfcccd8af8ff88f889c",
  "9f8a9g12/cceecfdcecfdc8f889fdceddg19/8ccfbd9ddf9ffffffffebaff8c88fffc8cff8d88ffbcc8ffa",
  "c89ff8ca8fffe88ffffbfffffffff8ea8ff8c88ff8cf8ff8cccg20/acffffdc8dg127/8fdfadaaffebafff",
  "ef89df8d8fdf898adf9ffcdf89d9df9bdfffb9ffffff88ff8988df8f99ffb9baffeg19/88dffbc9df99g13",
  "2/c8c89bafeafb88d8bd8bccb98ac8ff8cc899ddddddcfe8b9g12/c9d89b88d899g24/98c8fbc9c899ffff",
  "ffcdcccdcecccfcfcccdccdccfcfcccfceccdfeeeeefcdccdfcfccedg12/eefeefdccccfffeeeg19/cccff",
  "ffdddfdffffff99fd9dd9ff9b8ff9c98afd8d8ffff9cafb9f88f989c9f989ffffadffffffaaffaf88ff898",
  "af98998ffc9g18/c8fdfbcff99dffffffabfaaf8af8afbff9ff88f8af8bfcaf8affff88f8bfc9f8afcff8a",
  "fffffff88fabf98f8af88ffaf98fceg19/9cf8ffd9f9bfffffff9fddbd88c8db8fc8d9fafbbf8bccf98ac8",
  "9fffffffd9c89dcff8b9ffffff8aea9988c89998c89998dcd9g18/98c8fbdfc899ffffff8fd88d8fd8cbaf",
  "d8cf8fd88d8ffc898ff89f8fd889cfdc89g12/8ffec98fd889dfdccd9fdfc9g18/8fd8fbcfdcddg138/afe",
  "eeb9ddddd8bccc98accdf88ccc9cfccedcfcce9g12/d9ccc9c8ccc9d8fcd9g18/aaeefbg12/dfec8ddffdd",
  "fcfffc9cffc8dffec8bcfec9fcfeca9cfec89cfeca9ffffffcfef89cfee89cfec89fffec9g18/cfecffcfe",
  "c9g247/efeeff89cafb8fc8d9cddddd8bccdfafc8df89c8d9c9c8d9cfc8f9ffffff8bead9afeafbf9c8f99",
  "9ecd9g18/abeffbf9cad9g126/a9cf8daaeafbfffffffafaaf9bcf899ac8fffffffff9c889cfcaf9ffffff",
  "fceecda8c88f88ff8998ccc9g18/88c8fbcdccfdffffff89d9fdffffffbffbff88d9fdffffff8ad9ff88d9",
  "fdcdfdfdcff9fdffffff88fbfd88d9fd88d9fddcddg20/88dbffcfdbfdffffff89ffbd88f88b8fffc9abfa",
  "afffffff8af8ff8af8f9c9f889cff8e9ffffffa8faf988f8a999f99ffffcfdg18/aaf8fbc9fcb9ffffffff",
  "ebafffe89bffe8c9fff8adfffc8dffe89fffe889ffe889ffe8a9fffffffffecfffe889ffe889ffeccdg20/",
  "e8fbffe899g246/efeaafffefeffffbfffffaafefeeabefeeffefeaafefeabbeffaebffffffefeaaffffff",
  "fefeaabffeeeg19/efeeffefeabbffffff9dd99d98cc9b9fc8c9fafeaf9bcc89beeebf98c889dfc98ddfef",
  "a9ffffff98eb899fef8bffffff98ccc9g18/9ae9fbg12/8fe88f88c8fb9fc8cd98fc8dbfeeeb8ac8ffaaef",
  "afc9c989dffff9ffffffcceecdcccccd88c88999dfd9g18/88c8fbc9cc99ffffff"]

/-- Packed bitset 43 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask43 : Nat := sunMask% [
  "f9d88df9f88bfffaebfbfag11/cdffbfaaff9d8abfff8a9fffffffffaabffd889f9d88ff9dcf9g19/9dffb",
  "f9db9g13/cefeefcfcccdcededdcfcccdcecddfffffffdfcccfffccedffffffceefcfcecccdcecccdfeccf",
  "dg18/ceeeffcfccddffffff89e88d99e88b8fe8df88f88d8bec89aaeabf8ae8fdebeafbcfe9f9ffffff98e",
  "a8988e88988e89d98ecc9g18/88e8fbc9e899ffffff89f8fd88c88b8fc8e988f88dcfcccd8af8ff88f889c",
  "9f8a9g12/cceecfdcecfd88f889fdceddg19/8c8fbd9d9f9ffffffffebaff8c88fffc8cff8d88ffbcc8ffa",
  "c89ff8ca8fffe88ffffbbffffffff8ea8ff8c88ff8cf8ff8cccg20/acffff9c89g127/8fdfadaaffabafff",
  "ef89df8d8fdf898adf9ff8df89d9df9bdfffb9ffffff88ff8988df8f99ffb9baffeg19/88dffbc9df99g13",
  "2/88c89bafeafb88d8bd8bccb98ac8ff88c899ddddddcfe8b9g12/89d89b88d899g24/98c8fbc9c899ffff",
  "ffcdcccdcecccfcfcccdccdccfcfcccfceccdfeeeeefcdccdfcfccedg12/eefeefdccccfffeeeg19/cccff",
  "ffdddfdffffff99f99d99ff9b8ff9c98af98d8bfff98afb9f88f989c9f989ffffadffffffaafbaf88ff898",
  "af98998ffc9g18/88f9fbcff99dffffffabfaaf8af8afbff9ff88f8af8bfcaf8affff88f8bfc9f8afcff8a",
  "fffffff88fabf98f8af88ffaf98fceg19/98f8ffd9f9bfffffff9fd9bd88c89b8fc8d9fafbbf8bccf98ac8",
  "9fffffffd9c89dcff8b9ffffff8aea9988c89998c89998dcd9g18/98c8fbdfc899ffffff8fd88d8fd88baf",
  "d8cf8fd88d8ffc898ff89f8fd889cfd889g12/8ffa898fd889dfdccd9fdfc9g18/8fd8fbcfdcddg138/afe",
  "eeb99dddd8bccc98accdf88ccc9cfccedcfcce9g12/99ccc988ccc998fcd9g18/aaeefbg12/dfec8ddffdd",
  "fcfffc9cffc8dffec8bcfec9fcfeca9cfec89cfeca9ffffffcfef89cfee89cfec89fffec9g18/cfecffcfe",
  "c9g247/efeeff89cafb8fc8d9cddddd8bccdfabc8df89c8d9c9c8d9cfc8f9ffffff8bead9afeafbf9c8f99",
  "9ecd9g18/abeffbf9cad9g126/a9cf8daaeafbfffffffafaaf9bcf899ac8fffffffff9c889cfcaf9ffffff",
  "fceecda8c88f88ff8998ccc9g18/88c8fbcdccfdffffff89d9fdffffffbffbff88d9fdffffff8ad9ff88d9",
  "fdcdfdfdcff9fdffffff88fbfd88d9fd88d9fd98ddg20/88dbffcfdbfdffffff89ffbd88f88b8fffc9abfa",
  "afffffff8af8ff8af8f9c9f889cff8a9ffffffa8faf988f8a999f99ffffcfdg18/aaf8fbc9f8b9ffffffff",
  "ebafffe89bffe8c9fff8adfffc8dffe89fffe889ffe889ffe8a9fffffffffecfffe889ffe889ffeccdg20/",
  "e8fbffe899g246/efeaafffefaffffbfffffaafefeeabefeabfefeaafefeabbeffaabffffffefeaaffffff",
  "fefeaabffeeeg19/efeeffefeabbffffff99d99d98c89b9fc8c9fafaaf9bcc89baeabf98c889dfc98ddfef",
  "a9ffffff98eb899fef8bffffff98ccc9g18/9ae9fbg12/8fe88f88c8fb9fc8cd98f88dbfeeab8ac8ffaaef",
  "afc9c989dfffb9ffffffcceecdcccccd88c88999dfd9g18/88c8fbc9c899ffffff"]

/-- Packed bitset 44 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask44 : Nat := sunMask% [
  "f9dffff9ff9g23/dg17/bdg10/bfffffffffdf9g49/eefefffffeffeefeffefffffeg29/efefffffffffee",
  "feg27/eeeg141/eccefffccefaafcafeffecfaffcffbcfcdg19/efeecfffffffeffc8ffdefdg22/dg260/e",
  "fffefefffefbbdf9g11/dfffffc9g10/bfffffffafff99ffffffb9ffbfbfffeg19/edg142/cffcdbefeeff",
  "8ffcbd8ffefb8ffcffbffff9ffffffefffbbg50/ecg15/ddddffecccfffcccdffdddg16/eeg62/ccg15/9f",
  "fffddfffbffffffdcfffad8ffff9cfffbg17/adffffffbfffafffffff8fffff9fffeg19/cg17/bbfffffff",
  "fbfffffffafffefabffbfffffffbbfeffffffffefffbg19/aaffaffafeeg20/eg19/dffcfcfdfcfccdffff",
  "fffaffeffafffbg13/cfffbfffffffffeeffffffff9fdf9g43/9ffffffffdfffffdcfffff8g16/dcg19/df",
  "ffcg13/9fffeg171/efffffddddfffffffffcdff9ffcfffffffffdff9g19/9dccff9fcdg21/eeg14/dffdf",
  "dffffffcfffefcfffadfffeebcffcbffffdf9ffffffcfffafffffffcfefa9ffffffcffdg26/cffdg260/d9",
  "dffbdffdfddfddfddffffffffdg26/9ffff9g36/bbg136/bfffffffeefbg12/9ffffbdg17/dfdg11/eefff",
  "fffff9fffffffeeg20/dfcg135/9fffffcfffffcfffcdag22/dffffffcfffedffffffaffffdffffff9fff9",
  "g25/ag39/bfffff9g12/dg34/9fffefdg21/eg263/efeg10/eaffffeeffffefffffeeg11/eg11/bg15/eee",
  "g37/bfffffddcedfffcfcdfbffaf9bfeadfffeffb9fcc9g10/e9ffffff9fef89g12/9deedg21/eg15/dfff",
  "dfcfcfffdfcfff9eff8fbfffefaffffffeffefffffffdg23/8cdf9g25/8ecg15/"]

/-- Packed bitset 45 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask45 : Nat := sunMask% [
  "fddffffdff9g23/dg29/bfffffffffdf9g292/dffffcfffbfffbffffeffbffcffbffeg35/cbffdeg24/dg2",
  "66/efffffbfdg20/bg18/affffbffffffbfffffbg23/eg143/dffddfefeeff8ffffd8ffefb8ffdg14/efff",
  "fbg50/ecg15/ddddfffddfffffeefffdfdg81/cg15/9ffffddfffbffffffddfffff8ffff9cg21/afffffff",
  "bfffafffffffafffffbfffeg19/cg18/bffffffffbfffffffefffeffbffbg19/efffbg19/eeffaffafeeg4",
  "3/dfdfdfefeeffffffffafffffafffbg17/bg19/bfdf9g43/9ffffffffdfffffdcfffffbg37/dfffeg13/9",
  "fffeg171/efffffdfdg10/effffffdg32/ddccff9fcdg49/efffefefffeffffefbeffebffffffbg10/afff",
  "ffffefffabffffffeg293/ddffffdffffddffffddg215/bg10/bg12/bffffbg42/bfffffffeg301/bfffff",
  "bg47/9fffeg23/eg319/bg55/bfffffdfffffffdfffffffaf9ffffffffeffbffcg12/ebffffff9fffebg12",
  "/9feg23/eg135/"]

/-- Packed bitset 46 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask46 : Nat := sunMask% [
  "fddfffffffbg23/dg29/bfffffffffdf9g290/efcffffcg12/effbffcffbcfcg22/eg12/cbffdg25/dg272",
  "/bfdfdg11/dfffffd9g10/bg11/bbfffffff9ffbg169/cffcdbeffeff8ffffd8ffeff8ffcffbffff9fffff",
  "fefffbbg51/cg15/ddddfffddfffffcffffdfdg81/dg15/dfffffdfffbffffffddfffedcffff9cg21/adg1",
  "0/afffffffefffffffffeg19/cg35/efffffffffbg19/efffbg19/efffeffefeeg43/cfcfdfcfccdffffff",
  "fafffffafffbg13/cfffbfffffffffeg11/df9g43/9ffffffffdfffffdcfffff8g16/ddg23/eg13/9fffeg",
  "171/efffffdfdg10/cdffdffdg12/bg19/9dccff9fcdg49/efffefefffefffffffeffeg18/afffffffefff",
  "ag37/eg263/ddffffdffdfddffffddffffffffdg68/bg377/9fffffcfffffcfffefag29/cfffefffffffag",
  "15/9g25/ag39/bg18/dg34/9fffefdg341/bg55/bfffffdffedfffcfcdffffafdffebdfffeffbffcdg11/e",
  "9ffffffffefabg12/9fffdg157/"]

/-- Packed bitset 47 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask47 : Nat := sunMask% [
  "ffdg31/dg17/bg11/bfffffffffdf9g297/ccefeefeefefffefeffcfffffeg20/efffefffffffeffceffdg",
  "25/dg266/efffefbfff9g11/dfffffdg11/bfffffffafffbg11/bfffffeg19/edg148/effeff8ffcfd8fff",
  "fb8ffcfffffffdffffffeffffbg50/ecg134/9g16/dcfffef8ffff9cg21/ag11/afffffffcfffff9fffeg1",
  "9/cg17/bg17/afffefafffbfffffffbg11/efffbg19/efffaffeffeg20/eg19/dffffffffefefffffffffe",
  "fffffeg41/dfdfdg43/9g14/dcfffffbg37/dg17/bfffeg190/cdfffffdg34/eeff9fcdg21/eeg26/efffe",
  "fefffefffffefefffbg17/afffffffefffag312/dffdffdg41/bg174/bg79/eg301/bfffff9g12/dg34/df",
  "ffeg23/eg319/bg55/bg13/dffffbffaf9fffaffffeffbffcfbg10/ebffffff9fffabg12/9g25/eg135/"]

/-- Packed bitset 48 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask48 : Nat := sunMask% [
  "ffdg31/dg17/bg11/bfffffffffdf9g297/ccg11/efffffcfffffeg23/eg11/efffdg25/dg266/efffefbf",
  "ff9g11/dfffffd9g10/bfffffffafffbbg10/bg25/eg149/effeff8ffffdcffefb8ffcffbffff9ffffffef",
  "fffbg51/cg134/9g16/dcfffefcffff9dfffbg17/ag11/afffffffcfffff9fffeg19/cg17/bg17/afffffe",
  "fffbfffffffbg11/efffbg19/efffefffffeg40/dffffffffcfdcdfffffffeffeffafffbg17/bg10/effff",
  "ffffdfdf9g43/9g14/dcfffff8g16/ddg37/9fffeg171/efffffdfdg10/cdfffffdfffffffffdg24/eeff9",
  "fcdg37/dg11/cfffefcfffafffffefcffebg13/cfffafffffffefffag37/cg272/dfdfffffdfffffffffdg",
  "31/bg36/bg137/bg23/dfffffdg17/dfdg12/eg16/eg159/9g11/cfffedag22/dffffffcfffefffffffag1",
  "1/dfff9g25/ag39/bfffff9g12/dg34/dfffeg301/ag10/eg30/bg16/eg38/bg13/dfddffffafdbfeadfff",
  "effbffcd9g10/ebg10/abg12/9ffedg49/dfcfffbfffafffffefag17/dg24/eff9g25/8edg15/"]

/-- Packed bitset 49 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask49 : Nat := sunMask% [
  "fbfaeg10/aebg15/efffbfaag10/eabfffffffffeabfffffffbfaag49/eefeffeg11/effeffeeeg18/efff",
  "fffffefefffffffffeffefffeeeg26/efeeg10/eeefffeffbfffag11/effffeabffffag22/eeabffffffff",
  "eabfffeeebg26/eabbffffffbbfbg26/bbfbfffbfbbbg33/bbg32/bfffbg246/afffefafffefafffefag11",
  "/efffffffffabg10/bbffffffefffabg10/bg31/efffbg133/ebfafbaffafbafffffeffffbabfaffaffffb",
  "ffffffeffabbg18/ebfabg31/ebeafbffffffffeeefffeeeffffeffffffeffffffffeeg47/eeeg37/bbfff",
  "ffbffbbbffbfbefffefeffffbeafbbg17/afffffffafffafffffffeafbffbaffebg24/effbffffffffaffa",
  "ffffffffbffbffafffffeffeffffffffaffaffffffffeg11/effeffffffffefffffbffeg29/bffffffffbf",
  "ffffefefffaffaffffffbfeffeffaffbbg13/effabfffffffafeabg10/bbfbg31/eabfffffffaffbffbffb",
  "fbaffbefffffafffffffaffbbfefffeg19/afffebg10/efbfffebg171/eebfffffffbfefbfaeefffag13/e",
  "ebg19/bfffffafefbg38/eeefffffffefffefefffafffffffefeebfefffefffffffefffafffffffefefaff",
  "fffffffeeg32/efefbg253/bbffffbffbg14/bffbffbbfbg11/bffffffffbffbg45/bfbg128/abefffaaea",
  "g12/afffffffbafag17/eg10/eeg15/aeeeg28/eg128/bg11/afffefafffafffffffafffffag11/efffeff",
  "fffffag15/bg405/eeefffffeffffbffffffefffffbbfffeffffffbg10/aebfffffffffbbg16/eeg28/bbb",
  "ffffffbffbfffeeeffbfffebffffaffbfebffeeeffbafaabg10/abffffffffebabg12/bafeebg36/afffef",
  "ffffffbfffffbfffafffffffaaffffaaffag19/efefeffffffffaffafbg30/befbfffffff"]

/-- Packed bitset 50 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask50 : Nat := sunMask% [
  "g52/bg11/bg11/bg52/eg52/eg214/bg38/bg301/bg22/bg23/bg180/effefbffffffafffffefffffaffef",
  "ffffffbffffffefffbbg18/efffbg51/eeeg119/bg11/efeffffbffffbg17/ag11/afffffffefffffffffe",
  "bg54/efffffeg14/effffffffeg14/effffffffeffffffffeg44/efeg15/efffffafffbg13/efffbffffff",
  "fffeeg12/bg43/bg21/ag17/eg23/eg13/bfffeg190/efffbg15/bg25/bfefbg54/efffefffffffeffeg14",
  "/efffag11/afffffffffeg525/bbfffffffeg53/eg15/afeg158/bg17/ag11/ag17/efffeg23/bg413/eg2",
  "2/eg18/eg11/bg17/eg37/bffffffffeg12/affffebg10/eeg11/ebffffffffefabg72/bfffefffffffaff",
  "ffffeffeg37/bg41/"]

/-- Packed bitset 51 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask51 : Nat := sunMask% [
  "g37/bffag11/bg11/ag11/ag49/effeg22/eg18/eg10/eg45/efeg17/eg23/eafffffag22/eeebffffffff",
  "eafffffffbg26/ebfbg39/bfffffbbg565/effag14/effffffffafffffffbffffffeffabbg21/bbg31/eff",
  "bfbg14/eeeg20/eeg49/eg47/bg18/bffffbg17/ag11/ag10/bffffffebg27/bg248/bffbffbg26/bbg29/",
  "eg13/bfffebg187/aeefffeg13/eebg25/ag72/eeg14/efffag11/ag10/eg32/efeg495/bffag41/eg11/e",
  "g15/eg160/bg75/bg413/eg22/effffffbg10/aebfffffffffbbg17/eg37/bffffffffeg17/ebfffefffff",
  "fbg12/abffffffffefabg85/eg30/efeffffffffbffefbg30/befffffffff"]

/-- Packed bitset 52 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask52 : Nat := sunMask% [
  "g52/bg11/bg183/effffffeg11/efffffafffffeg22/eefbfffffffffag34/eag374/efffefefffefbg11/",
  "eg10/bg10/bfffffffefffbbg46/bg133/effaffeffeffafffffeffffbaffaffbffffbffffffefffbbg18/",
  "effag34/eag138/bfffffffefffefeffffbffffbg17/ag11/afffffffefffffffffebg36/bffbg14/affff",
  "feg11/bg11/eg23/eg53/efffffeffeffffffffeffeffaffbbg13/efffbg10/ag11/bg44/bffbfffffbfff",
  "fffefffffag37/effffbg16/ebg181/bfefffbfeg45/bg52/efffefefffafffffffeffebg13/efffafffff",
  "ffefefag45/efbg495/eag52/eeg15/aeg30/eg128/bg11/efffefag41/ag429/eg11/eg10/eg18/ebg10/",
  "bg17/eg37/bfffffffeeffffffefffffaffbfebffffeffbffffbg10/abffffffffefabg72/bfffafffffff",
  "ag42/eg36/efffffffff"]

/-- Packed bitset 53 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask53 : Nat := sunMask% [
  "g17/bg21/bg13/bg11/bfffffffbfbg50/effeg22/eg29/efffffffffeffeg32/effeg16/effbfffeg16/e",
  "efffffag22/eeg11/affffeffbg26/eag372/efefffefafffeg23/ebg10/bbg54/efffbg133/effafbaffe",
  "fbefffffeffffffffefffffffbffffffefffbbg21/ag32/effag129/bfffffbffbbg10/effffffbfbffbg1",
  "7/ag11/affffffffbfffffbfffbg276/effbfffffffbg10/bg11/bg30/bg17/bg171/eeffffffffbfefffb",
  "eefffbg41/bg42/efefffffffefffefefffafffffffffefffffffefffffffefffafffffffffefag43/efef",
  "bg496/ag12/bffffffffag19/eg11/eg15/eg31/eg128/bg11/afffffag465/efffffeg11/efffffbffffe",
  "ffffffbg10/eeg10/bbg17/eg37/bffffffeeeffbfffebffffaffffffffeeffffbfbfbg10/abffffffffef",
  "abg174/"]

/-- Packed bitset 54 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask54 : Nat := sunMask% [
  "ffdg36/bg12/bg11/bfffdf9fffdb9g175/cfedffafffff8fffffafefffaffdfdffffffcg11/9ffff9ffff",
  "fffffdff9feff9g18/dffdfbg13/dfdg10/ccefedfeefefddefeffffffffeg20/ecfeeffeefffeffeeffdc",
  "eg23/dg254/bg11/efffefbdff9dffffffefffdfffffd9g10/bbffffffadff9bffffdfffffbfffffeg19/e",
  "dg148/effeffaffabfbffffbafffffaffafbffffffeffffbg16/bg33/eefbg132/9ffdg11/dfdcfffef8ff",
  "ff9dfffbg17/ag11/afffffefcffdaf9fffe9g18/cffdfbg12/bg17/affbafafffbfffffffaffbffffffff",
  "efffbg19/efffefffffeg20/eg16/dfddffffffffdffcdfffffffdfddfdg37/edfdfdfdcdg43/9ff9g11/c",
  "cfafff8dg12/aff8fbg18/9ffef9ffffafffffff9fffe9g168/efefffffffff8fddcf8befdfafffdffffff",
  "fffdg16/bg10/d9fddg19/bbeeg14/dffddfffffffcfffcfcfff8fffffcfcfef9feg11/cfffafffffffcff",
  "f8fffefcffffdfffffeg20/cffdg269/dfdffffffbg28/bffffffbffbf9g13/dg22/bffffbg132/bg23/df",
  "dfffdg17/cfdg12/effffcfefcfffffffcfeg21/cefbg12/9fddg14/bbfbffffffff9bffffbff9ffffffff",
  "dg53/9g17/9g11/cffffdag22/bffffffcffffbffffffabfff9feffbfdfff9g25/affffbg15/bg10/eedff",
  "ffbbffffd9dffeffffffcddg10/bg10/effffeffffff9dfffecfdg20/ecg275/eafefffefefffffeg27/bf",
  "ffffffefffbg25/efeeg14/bg18/bfeaf9fdd8dffefffbff8d9g10/abffffff9dff89ffef8fffffff9fccc",
  "dg19/eeffbg24/dfcfcf9dff8fbfffefag17/dg24/eff9fbg23/8fcg15/"]

/-- Packed bitset 55 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask55 : Nat := sunMask% [
  "ffdg49/bg11/bfffffffffdf9g298/cefeffeefefffefeffffffffeg20/effeefffffffeffeeffdg25/dg2",
  "66/efffefbfff9g11/dfffffdg11/bfffffffafffbg11/bfffffeg19/edg148/effeffaffebffffffbffff",
  "ffeg11/effffbg50/eeg134/9g16/dcfffefcffff9dg21/ag11/afffffffcfffff9fffeg19/cffffbg12/b",
  "g17/afffafefffbfffffffag11/eg23/efffefffffeg20/eg92/dg43/bg14/dcfafffbg13/eg41/bfffeg1",
  "83/dfcfffefdfffffdg38/9fddg37/dffdg12/efcfffafffffefcfefbg13/cfffafffffffcfffag10/dfff",
  "ffeg295/dg47/bg13/dg22/bffffbg132/bg23/dfdfffdg17/dfdg12/effffffffdfffffffeg159/9g11/c",
  "ffffdag29/cg53/ag31/efdfffffbfffff9fffefffffffddg34/dfffeg23/eg277/bg41/bg55/bg18/bffa",
  "fdfdfafffefffbffffbg10/ebffffff9fffabg12/9g25/effbg26/efefbfffafffffefag42/effbg25/afe",
  "g15/"]

/-- Packed bitset 56 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask56 : Nat := sunMask% [
  "g52/bg11/bg187/efffffafffffefffffafffffag11/eg11/bffffbg12/bffffbg23/bg27/eefeffeefeff",
  "fefeffffffffeg23/eefffffffeffeeg295/efffefbfffbfffffffeg10/bg10/bfffffffafffbbg16/eg19",
  "/eg149/effeffaffebffffffbafffffaffffbffffffeffffbg51/eg152/efffefeffffbffffbg17/ag11/a",
  "fffffffefffffffffebg18/effffbg12/bg17/afffafefffbfffffffag11/efffbg19/efffefffffeg157/",
  "bg17/afffbg13/eg23/bffffbg12/bffffbg184/effbg47/bg52/efffefefffafffffefefffbfeg11/efff",
  "afffffffefffag16/eg518/bg62/eg41/eg134/bg11/efffffag29/eg53/ag39/bfffffbg352/eafffffeg",
  "35/bg40/eg14/bg18/bffafffffafffffffbffffbg10/abg10/abg12/bffeeg24/bg28/efbfffafffffefa",
  "g42/effffbg23/eg17/"]

/-- Packed bitset 57 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask57 : Nat := sunMask% [
  "ffdg49/bg11/bfffffbfffdg177/efffffafffffefffffefffffaffdffffffffcg11/9g14/dff9g26/dg29",
  "/cefeffeefefffefeffffffffeg20/ecfeeg16/eg23/dg266/efffefbfff9fffffffefffdg17/bfffffffa",
  "dffbg17/eg19/edg376/9g16/dcfffefeffff9dg21/ag11/afffffefcfffff9fffeg19/effffbg12/bg17/",
  "efffefeg11/ag11/eg23/efffefffffeg37/dfdg120/dg11/cdfefff9g13/effffbg21/eg200/efdfcfbbf",
  "fdfafffdfffffffffdg16/bg13/ddg19/bg33/cfcfff8fffffcfcfff9feg11/cfffafffffffcfffafffffe",
  "ffffdfffffeg295/dg47/bg36/bg137/bg25/dfffdg17/cfdg29/dfeg37/9fddg14/bbg10/dfffffbg11/d",
  "g53/bg17/9g16/dag22/bffffffcffffbfffffffbffffffffbg31/affffbg28/dfffffbfffff9dg10/ddg3",
  "39/eafefffefeg33/bg40/eg14/bg18/bffafffdf8g23/afffffff9dffbfffffafffffff9fdfcg20/eg32/",
  "efbfffafffffefag42/eg28/eg17/"]

/-- Packed bitset 58 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask58 : Nat := sunMask% [
  "g39/bg12/bg11/bg10/bg176/efffffafffffefffffefffffag11/eg11/bg419/bg11/efffefbfffbfffff",
  "ffeg21/bfffffffafffbg17/eg19/eg149/efffffaffabg13/affafbffffffeffffbg51/eg152/efffefef",
  "fffbffffbg17/ag11/afffffffefffefffffebg18/effffbg12/bg17/effbafeg11/affbffffffffeg23/e",
  "fffefffffeg160/bg14/efffbg13/effafbg21/efbg17/bg168/eg11/efffeffbffffeg42/bg23/bg28/ef",
  "ffefefffafffffefefffbfeg11/efffafffffffefffag358/bg176/bg47/eg33/eg175/eg22/bffffffeff",
  "ffbfffffffbg40/effffbg15/bg17/bbfffffbg10/eg23/eg11/bg29/eg275/eafffffefeg33/bfffffffe",
  "g29/effeg14/bg18/bfeafffffag23/afffffffbfffbbg16/eg20/eg32/efbfffafffffefag71/eg17/"]

/-- Packed bitset 59 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask59 : Nat := sunMask% [
  "fffbfffbfbbffffffbg21/bbg11/bbg10/bbfffffffffbg33/bfbbg127/effffffffeffeffeffffffffeff",
  "effafffffaffafffffffbeffbffffffffbffeg11/afffffffbg27/ag131/beffffbbg10/eeffbffaffaffb",
  "ffffabffffbg17/efffffffffeffeg34/ag128/afffbfefffefafffefbfffbfffffbbeg10/bffffbbffffb",
  "bffffffafffbbg16/eg29/bg133/eefaffaffefbeffabfefffbbaeffffaffabbffffffeffebbg18/effafb",
  "g33/ag129/bffbffbffbfefffefefffefeffffbfbffbffffffffbffbbffffaffffffffbffafffffffefffe",
  "ffbffebg36/affbafeffbafbfffffeffbafefffbfafffffaffbbffffbffefffeg19/efffefffffeg37/bff",
  "fbfffffffbffffbfffffffbfffbbaffbffffffffbffbffffffbg23/bfag40/effbbfeffbffffffffefffbg",
  "11/bfeffbbbfffffbg12/effffbg17/bg168/effeefffffffebfeefebffffeffeg39/bg44/afffffffefff",
  "efefffafffffafefffbfefffffffffbfefffafffffffefffag47/bg254/bg17/bg19/bfffffbg11/bg11/b",
  "g33/bg130/afffafeffafffffffffbfeafffffefbbg13/bbbeffag11/eeg14/bffeg28/eg128/bfffbffff",
  "fffaffffbag22/bffffbbfffffbffffffabfffbg57/bbffffabffffefbfffabfffffbg10/afbfffbfbfffa",
  "bbfffffffffeg11/bfbg33/bbg251/efffffeg10/aaffffeafefffffffffbffffbbffffeeg10/bbfffffff",
  "effbebffffeg28/abfffffffbfffbffafebfbfffebfbfeaffbfeabbeffbfbffbfbfffbffffffabfffffffb",
  "ffabg16/ebg36/effbafffffffbfffefbfffafffffefag14/bbbfffffbffffffefffeg18/bg36/"]

/-- Packed bitset 60 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask60 : Nat := sunMask% [
  "g39/bg12/bg11/bbfffffffffbg33/bfbbg139/effeffffffffeffeffafffffaffaffffffffeg11/bg14/a",
  "g35/ag368/bfffffefffefefffefbfffbfffffffeg10/bg10/bbffffffafffbbg46/bg133/effaffeffeff",
  "effaffeffffbafffffaffafbffffffeffebbg18/effag35/ag129/bfffffbffbfffffffefffefeffffbfbf",
  "fbg17/affffffffbffafffffffeffffffbffebg36/bg17/effbffefffbfffffffaffbffffffffeg23/efff",
  "efffffeg160/bfffffbg12/bg13/eg28/bg17/bg168/eg11/ebfeefebffffeg42/bg52/efffefefffaffff",
  "fefefffbfeg11/efffafffffffefffag47/bg254/bg43/bg11/bg45/bg136/effafffffffffbffag28/eg1",
  "1/eg18/eg28/eg128/bg11/efffffag41/ag429/eg10/eafffffffeg20/eeg11/bg17/eg28/effffffffbf",
  "fffffefeffffffeffbfeaffbffafffffffbffbfbg10/abfffffffbffabg16/ebg52/efbfffafffffefag89",
  "/"]

/-- Packed bitset 61 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask61 : Nat := sunMask% [
  "g17/bg21/bg13/bg11/bfffffffffbg33/bfbg128/effffffffeffeg23/bffag35/ag35/ag138/bg11/eff",
  "fffaffaffbg41/eg163/afffffffffefafffeg24/bffffbfffffbbg58/bg134/efaffaffffbefffffeffff",
  "bffffffaffbfbffffffefffbbg18/effafbg33/ag129/bfffffbffbg11/effffffbfbffbffffffffbffbff",
  "fffaffffffffbffag11/effbffebg276/effbfffffbg12/bg11/bg30/bg17/bg168/efffefffffffebfeef",
  "fbffffeg42/bg44/efffffffefffefefffefffffefffffbfefffffffffbfefffag11/ag47/bg254/bg43/b",
  "g11/bg45/bg139/bg12/afffffeffbg14/bg35/eg157/bg11/affffbag22/bffffbffffffbfffffffbfffb",
  "g418/efffffeg11/efffffbg17/bffffeeg10/bbg17/eg28/bbfffffffbffffffefeffbfffebg10/effeff",
  "bfbffbfbg10/abg10/abg16/ebg156/"]

/-- Packed bitset 62 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask62 : Nat := sunMask% [
  "fffffffbffbffffffbg34/bbg10/bg44/bffbg139/eg11/efffffefffffbffaffffffffeg11/bg14/ag35/",
  "ag131/bfffffbbg10/eefffffaffbffbffffag200/bfffffffffefafffefffffbfffffffeg10/bffffbbff",
  "ffbbffffffeg21/eg29/bg136/effafffffeffebfffffffbfffffaffaffffffffeg23/effag35/ag129/bf",
  "ffffbffbfffffffefffefeffffbfbffbffffffffbffbfffffaffffffffbffafffffffefffeg43/bfffffff",
  "fbafffffffeffbffefffffafffffaffbfffffbffefffeg19/efffefffffeg160/bfffffbffffffffefffbg",
  "13/effbfbfffffbg17/bg17/bg168/eg11/efffefebffffeg42/bg52/efffefefffefffffefffffbfeffff",
  "fffffbfefffafffffffefffag47/bg254/bg43/bg11/bg11/bg33/bg130/bffffffffbfffffffffbffafff",
  "ffffbbg13/bbbeg33/eg169/effffbeg22/bffffbbfffffbfffffffbg61/bfffffabg10/bbfffffbg10/ef",
  "ffffffbg15/eg11/bg35/bbg257/eg10/eafffffafeg15/bffffeeg11/bfffffffeg38/eg131/bg12/efff",
  "ffafffffefeg89/"]

/-- Packed bitset 63 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask63 : Nat := sunMask% [
  "g109/bg139/effeg23/bffag11/bg23/ag35/ag131/bfffffbg12/efffffeffaffbffffag23/eg12/eg163",
  "/bfffbfffffffafffefffffbg23/bfffffbg59/bg136/affafffffeffeffeg11/affaffffffffefffbg19/",
  "effag35/ag129/bffbffbffffffffefffffeffffffffbffbffffffffbffbfffffaffffffffbffag11/eg28",
  "6/bbffffbg12/bg11/bg217/eg11/effeefffffffeffeg84/bfffffffefffefefffefffffefffffbfeffff",
  "fffffbfefffag11/ag47/bg254/bg37/bfffffbg11/bg11/bg33/bg149/bffafffffeffbg16/eg33/eg161",
  "/bfffffffefffffeg27/bg14/bg439/eaffffeeg17/bffffeeg11/bg11/efffffeg28/ebg247/"]

/-- Packed bitset 64 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask64 : Nat := sunMask% [
  "f37333ffffffb3f773f7f333fffffff37333b3fbbfb37b77b3ff3bb37333ff73b3fffffff37373g12/b3fb",
  "fbg12/b37333bf73f3ffffffeffaaffff37f6fe2a76f7227ffeabf6fe22ffffaffffeaafff6227ff62afff",
  "ffff6ffe67g12/6feff7g12/6ff2276f63f7e263e3326263a2f2f3777777fffffffaeafb23e2632272e7ff",
  "ffff63e267f362ebffffff636263g12/26e2f3g12/226267fffffff3f333bbfbbbb3f37373f373737333f3",
  "7333b3f33333f337ffffffbbfbbff373b3ffffff7f77f7g12/33fff3g12/37f333fffbbbf26f273f6f27a2",
  "ff6767ef67f27fa7faffbfaaefbf627f27226f2f22ff27f76fefffffff636f67g12/22eff7g12/666fefae",
  "ffbg121/eff3232ffa23aff263fff22bfffeabfff2332ff2232ff2272ffa2b2ff223fffeffffffff7ff273",
  "g12/affff3g12/2fff232ff333g120/e2632ba272fbaafaebebeafb62732bf2f27b66e32b22723f266a2b2",
  "2623bf366fbffffff63626bg12/22e2fbg12/22726b26633bf3733322622fa2f2ff6362af6272fff262b32",
  "2e22322722f33fb3b3773fbg12/6767f7g12/2fe3f3g12/23622f7f7b73ffe32bf363abf3f36bf3632bf77",
  "32bf36f3ff7f77ff3732ff36f2bf36b2bf363abfffffff3f36bg13/3f3fbg13/3632bff6b3g241/e263332",
  "26333a2f373f373b3fffffffaebbbffffff767777ffffff676333f363b3g24/aaebfbg12/23633327637fe",
  "263f3ffffffa2f263677263f677e7f2627322e273affeefa26a6b226263f362effffffff76263g12/26e2f",
  "3g12/266263266377f2632ff26227f2f26ff36327f27227faf237f2e237f27227f26b3ff26227g13/37377",
  "g13/2e2f7g13/77337f66f37f26fff22662fa3fe6f63662f66776ff2663f67ef6fa2772faaffaf226f2fff",
  "7faffffffff3766g13/23e7g14/a2662f266f3fe2f3af22f2efa2ffff63f2afeafaaffef6ffa2f2af22f2a",
  "f22faef26f2aff3f2afffffff67f6eg13/36f2g14/22ffaf26f3bfff732fff622bfff26bff622bfffeabff",
  "623bffe26bff72affffb3fff622bff62abffffffff626bg14/e2fbg14/622bff733bg126/2276f7a2f6f77",
  "377ff6276f7fefeffffffff2276f7227eff2276f7f376fffffffff37ef7g12/22fef7g12/2276f737f7f7f",
  "fffffa262ffa2f2ff63622f627feff26f3f22e22feafaaf2a6aff2262aff362bfffffff6363eg13/aae2g1",
  "4/66f66fff73g122/e66f23ffffffa6f2f36f62236a7f23ffffffaaeafbaffaaf3f7b3b2af223f36af3fff",
  "fff7373f3g12/22e2f3g12/226f2f266333g120/e2f373626273faf273636273fbfbfbf2627362eaf37377",
  "77e26a7bfaeafbf362f3ffffff6f6a73g12/eaeffbg12/6f62f366637bfeebbbaaffaba2f2f3636623f2f2",
  "2bf6723322e2f326732f337b3b337333f76fffffffff636363g12/22e2f3g12/226223666f77fbebabfbfa",
  "abfbfbfbfbeaebfbfaabfffeffffffbbfffaaffbfaabfffffffbeabffffffffbeaebg13/bfbfbg13/beaab",
  "fffbbbe66323266223befbebf77623767667f6623326e363affbaf266e2bf6ef2bf76fabg24/a6e6fbg18/",
  "266333g120/"]

/-- Packed bitset 65 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask65 : Nat := sunMask% [
  "f37333ffffffb3f773f77333fffffff37333b3f3bfb37377b37f3bb37333ff73b3fffffff37373g12/b3f3",
  "fbg12/b37333bf73f3ffffffeffaaffff37f6f62276f7227ffeabf6fe22ffffaffffeaafff6227ff62afff",
  "ffff6ff667g12/6feff7g12/6ff2276f63f7e26363326263a2f2f3777777fffffffaeafb23e2632272e7ff",
  "ffff636267f362ebffffff636263g12/26e2f3g12/226267fffffff37333bbfbbbb3f37373f373737333f3",
  "733333f333337337ffffffbbfbbff373b3ffffff7f77f7g12/33fff3g12/377333fffbbbf26f273f6f27a2",
  "ff67676f67f27fa7faffbfaaefbf627f27226f2f22ff27f76fefffffff636f67g12/22eff7g12/666fefae",
  "ffbg121/eff3232ff223aff263fff22bfffeabfff2332ff2232ff2272ffa2b2ff223fffeffffffff7ff273",
  "g12/2ffff3g12/2fff232ff333g120/e2632b2272fbaafaebebeafb62732bf2f27b66e32b22723f266a2b2",
  "2623bf366fbffffff63626bg12/22e2fbg12/22726b26633bf3733322622fa2f2ff63622f6272fff262b32",
  "2e22322722f33fb3b3773fbg12/6767f7g12/2fe3f3g12/23622f7f7373ff632bf3632bf3f36bf3632bf77",
  "32bf36f3ff7f77ff3732ff36f2bf3632bf363abfffffff3f36bg13/3f3fbg13/3632bf7633g241/e263332",
  "26333a2f373f37333fffffffaebbbffffff767777ffffff676333f363b3g24/aaebfbg12/23633327637fe",
  "263f3ffffffa2f263677263f677e7f2627322e273affeef226a6b226263f362effffffff76263g12/26e2f",
  "3g12/266263266377f2632ff26227f2f26ff36327f27227f2f237f2e237f27227f26b3ff26227g13/37377",
  "g13/2e2f7g13/77337f66f37f26fff22662fa3f66f63662f66776ff2663f67ef6f22772faaffaf226f2fff",
  "7faffffffff3766g13/23e7g14/22662f26673fe2f3af22f2efa2ffff63f2afeafaaff6f6ff22f2af22f2a",
  "f22faef26f2aff3f2afffffff67f6eg13/36f2g14/22ffaf26f3bfff732fff622bfff26bff622bfffeabff",
  "623bffe26bff72affffb3fff622bff62abffffffff626bg14/e2fbg14/622bff733bg126/2276f7a2f6f77",
  "377ff6276f7fefeffffffff2276f7227eff2276f7f376fffffffff376f7g12/22f6f7g12/2276f73777f7f",
  "fffff2262ffa2f2ff63622f627feff26f3f22e22feafaaf226aff2262aff362bfffffff6363eg13/22e2g1",
  "4/66f66ff773g122/e66f23ffffffa6f2f36f6223627f23ffffffaaeafbaffaaf3f7b3b22f223f362f3fff",
  "fff7373f3g12/22e2f3g12/226f2f266333g120/e2f373626273f2f273636273fbfbfbf2627362e2f37377",
  "77626a7bfaeafbf362f3ffffff6f6273g12/eaeffbg12/6f62f366637bfeebbbaaffaba2f2f3636623f272",
  "2bf6723322e2f326732f337b3b337333f76fffffffff636363g12/22e2f3g12/226223666777fbebabfbfa",
  "abfbfbfbfbeaebfbfaabfffeffffffbbfffaaffbfaabfffffffbeabffffffffbeaebg13/bfbfbg13/beaab",
  "fffbbbe66323266223befbebf77623767667f6623326e363affbaf266e2bf66f2bf76fabg24/26e6fbg18/",
  "266333g120/"]

/-- Packed bitset 66 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask66 : Nat := sunMask% [
  "fbfbffffffffbbfffbg13/bffffbbfbfffffffffbfffbfffffffffbfffffffffbfbfbg31/bfbffbffbfbff",
  "ffffeffaaffffbffffffffeffabfffeabg15/ebafffffffffebag43/effaaffffffffbeffffaefffeafag1",
  "5/aeaffebeafffag17/beaefffffffebeafbg30/ebfaeg19/bffffbfffffffffbbbfffbfffffbbbffffbg7",
  "0/bbbffffffffefaffbg11/affbffaffbffaffbffafffffbefafffffffffefeffffffffbffeg35/eg370/b",
  "fffffafffffaebfffffffffbbbfffaffffeffbffffffffebabg20/eaebg33/aebffebbbffffffefeeefeef",
  "effffffffeefeg44/efeg36/eeg14/bffbffbfbebfffffffffbbbfbffbffffffffbffaffbffabfffffffbf",
  "faffffffffbffebg33/bfbg246/efebffafffffaffbfbg14/ebbg27/ebbg43/efffffafebfffbfbfffffff",
  "ffafeeffffffffefffffafafffbfffbffffeffafaebfffffffbfaeg10/aebg33/eeffeg11/bffbffafeeff",
  "ffffffafefffafebffeeeffffffaffaefbg59/bffeefbffbefffffffffabfeefffffffeefffffeeeffefef",
  "effbffbffaffag11/affffffffbfeg32/abfeffaeefbffbfbfffafag15/afafffefefffffffffafffffbfb",
  "fffffffffbg13/eg33/bfffffefbg369/afffffag11/efffffaffbffffffffaffaffag11/bffbg47/eg139",
  "/aefaffffffffeafffbffffffaafafbffffaffffbfbfffffffffbg11/bg38/affbbbg126/eefefffefeg15",
  "/efeffeeg11/efeg11/effffffffeffeg50/aaffafaag11/affbffeg11/effaffbffbbg18/efffebg30/af",
  "ffaffeffffffefefffffeffffbg11/bbbfffeffffffbfffffbffffeefffffffffeabfffffffffeeeg40/bb",
  "feffbefaeeaafbffbfbfffffffefefffeefbfbffbfbffffafffeeabffffffffefag49/aeebbg121/"]

/-- Packed bitset 67 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask67 : Nat := sunMask% [
  "g17/bg19/bfbg13/bfffffffffbfffffffffbfffbg48/efffag41/ag11/eg47/affffffffbffffffefffff",
  "fag21/bfag21/beaeffffffffbeeg35/eeg19/bffffbg21/bbbg76/bg490/afffffafbg23/bffffffffebb",
  "bg20/eefbg33/afbffeg12/eeffffeg119/bfbg34/affffffffbffaffffffffbfffbg33/bg254/bfffffaf",
  "fbfbg44/ebbg49/ag140/eeffffffffefefffffffffeg14/bg62/eefbfffeg13/eg23/eg11/ag11/ag10/e",
  "g35/effffefbg506/eg86/eg164/efag11/bg11/bg50/bg257/bg39/bbg18/effffbg30/efffbffeg14/ef",
  "fffbg24/bg10/eefffffffffeabg53/bffffbeffffefffffffbfffffffeg13/bg10/efabffffffffefag17",
  "5/"]

/-- Packed bitset 68 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask68 : Nat := sunMask% [
  "g39/bg13/bg118/eg11/eg47/effffffffbffffffeffffafbg21/bebfffag17/befeg44/bffeg46/bbbg86",
  "/eg34/effffffeg555/eg105/eg20/bfbg27/bffbfffffaffffffffbffag48/bg252/effffffffbg46/eg5",
  "1/efebfffbg11/affeg20/bfffbfffffffffbfbfffffffbffeg47/eg17/bg14/eg20/afffffbg62/effbff",
  "beg13/eg23/efffffbfffffag11/ag44/bffffffefbffbfffffffbg33/bfffffffbfffffffffbg47/bffff",
  "fffbg375/ag11/eg17/ag17/bffbg47/eg151/eeg13/bg11/bg62/affbg248/bfffbffag29/effbg68/eg1",
  "9/bg24/bg11/eg11/bg53/bffffbeffffbbg14/eg13/bffffffafffefabffffffffefbg175/"]

/-- Packed bitset 69 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask69 : Nat := sunMask% [
  "g17/bg19/bfbg13/bg19/bfbg33/bfbg17/eg22/eg17/eg11/eg45/effefffffffffbffffffeffffffbg15",
  "/aebfffbeafffbg17/befeffffffffbfag35/ag136/efbg17/bffaffbffbffbg21/efeffffffffbffeg412",
  "/afffffbfbg15/bffffeffbfffffffffbfbg21/afbg33/affffeffbg130/bffffffbg10/bbfbffbfffffff",
  "fbffafffffabfffffffbffaffffffffbffebg282/effbffefffffeffbfbg15/bbg79/eg141/effffffffbf",
  "eg10/efffffffefffeg65/efffffefffffffffefffefffffffeg11/efefefffffbfffffag11/ag43/effff",
  "fefeg508/efffffag11/ag208/ag26/affffffeffffbg11/bg11/bg38/bg369/efffffeffffbg12/bg11/b",
  "fffffbffffeeg10/bbg53/bfffffffefeeffbffffbfffffffefffffeefbfbffbfbffffafffefabffffffff",
  "efag175/"]

/-- Packed bitset 70 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask70 : Nat := sunMask% [
  "g172/eg11/eg56/beffffeeffffafag15/bfbfffbfafffag17/befeg10/afbg31/bfag136/effffbg17/bf",
  "fbffbffbffefffffbefeg11/eg11/eg406/bfffffbfffffag17/bfffffffbffffffffebfbg21/afbg33/ag",
  "141/bfbeg14/bffbffffffffbffaffbffabfffffffbffag11/ebg282/effbffffffffeffbg98/effffffbf",
  "bfffffffffafeeg14/bfbfffbg13/afffffffffbffeg46/eg33/efeffffffbffffeffffffaffbeg65/efbf",
  "fbeg13/eg23/effbffbfffffag11/ag44/bffffffefbffbfffffeg17/efeg15/ag17/bg47/bg395/efffff",
  "bffbffffffffafffffag229/afbfffffffffbfbg21/bg38/affffbg253/ag29/effag30/bg30/bg26/bg24",
  "/bfffffbfffffefffffffffefbg53/bfeffbeffeeffffffbfffffffffeffffffffbffffbfbffffafffefab",
  "ffffffffefag175/"]

/-- Packed bitset 71 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask71 : Nat := sunMask% [
  "fbg11/bg19/bffbbfbffbbfbfffbfffbg36/bffbfbg12/bbfbg24/7fffffff6ffff7ffffff6fff6g11/eff",
  "fffffff7feg47/67fffffff2ebfffe6ffff2f3g15/bfbfbf3e37ff273eg14/befeg28/3fbg33/bbg13/7ff",
  "777ff7333bff333fff777g42/3ffff3g32/6f3fffff7g14/bffbffbffbfeeff67fa6f6g11/eg25/7bg16/6",
  "effeffeffbg482/bfb3f3ef37ffaf3g17/3b3bff3b3aaf3affbfb3bg39/7g15/bf32f7fff7bffebbfff67f",
  "ff3f3effffffff777fff3ffbffffffff37faff36fabfffffff3ffag26/3f7g15/3f7g254/6fff3ffff37g1",
  "8/bffffffff7777g14/6ff7g27/bfbg12/6ff3376ff37ffafbfffffffffaffeg10/7fff3f373f3ff73ffff",
  "fffffbfbfffffff3ffeg44/6ff67g15/73g14/6fffffff73ffff7ffffff2ff7ff3g62/6ffbff26g10/3ffe",
  "ffffffff67fffff7ffff7ffeff37faffeffafffffffff7fag26/3g17/2fffff6ffbfeaffefeefbg14/eeg1",
  "4/effaffbg14/bffeg25/bg17/aaffafaffbbfffff6fff7g37/eg48/bg16/6fffff7bg248/7g16/6fffff3",
  "7f3ff3fffffafffffa7g10/37fbg26/ag17/6ff6g128/6eg10/7g11/eg12/ebfbfffffffffbfbfffffff7f",
  "ff7g25/7fff3g13/6fffffffbfbg121/7g13/7g15/777ff67eff7f777f7f66g39/eeg29/effbfbfffbffag",
  "11/7ff7ff7fff3f3fff3b6ff2g14/7g28/b2fff3g12/32ff67fffffffffbbffffbbffffbg24/bbfffbafff",
  "ffeg11/bg52/bbbe67baf6e633ffffbfffffffffeffffff7f3377fb73efffaff66f2bffffffff6fbg30/bg",
  "18/76fb7bg120/"]

/-- Packed bitset 72 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask72 : Nat := sunMask% [
  "g136/7fffffff7ffff7g10/eg11/eg59/67fffffff2fbfffe6ffff2f3g15/bfbfff3e37ff27g16/befeg28",
  "/3g50/7ff777fff3fffff7f7ffff77g47/7g32/6f7fffff7g26/eff77ffefeg11/eg43/6fffeg490/bff3e",
  "f3fffef3g19/3bff3g13/bg39/7g17/3ef7g18/bfbg15/bffbffffffffbffbffbffag11/ag26/bg274/7ff",
  "f7ffff37g18/bg10/77g14/eg45/6ff3376ff37ffag11/affeg14/3f373f3ff73g11/bfffffff3ffeg47/6",
  "7g15/77g14/6fffffff73ffff7ffffff2fffffbg62/6ffbff36g10/3g11/7ffffff7ffff7ffeff77fbffff",
  "fafffffffff7fag26/3g17/bffffffffbfffffeg38/bg17/bffeg44/bffbfbffbbfffffffff7g37/eg65/6",
  "fffff7bg265/6fffff3ffbff3fffffafffffag11/3ffbg26/ag20/6g368/7g13/7g15/777ff77fffff77g4",
  "6/eg200/eg68/77beffef37ffffbfffffffffeffffff7f33f7fb7fffffafffefabffffffff6fbg50/6ff7g",
  "121/"]

/-- Packed bitset 73 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask73 : Nat := sunMask% [
  "g136/7fffffff7ffff7ffffff7fff6g11/eg59/67fffffff2ebfffffffff2f7g15/bfbfbf7f77ff27g16/b",
  "eg30/3fbg48/7ff777fffbbffff7f7ffff77g47/3g32/eg22/bg11/efff7faeg40/bg17/efffffeg487/bf",
  "ffefbfffef3g19/3fff7fffeffeg46/7g17/3ef7ffffbffebffffeffffbfbeg14/bffbffffffffbffbffbe",
  "fag11/ag44/bg260/7ffffbg19/bg10/77g60/7ff3376ff37ffag11/affeg14/bfbfbf7ff77g22/eg44/ef",
  "f67g31/6fffffff73ffff7ffffffeff7ffbg62/6ffbff26g10/3g11/67fffff7ffff7ffeff7fffffeffag1",
  "1/ag26/3g17/afffffeffbfefffeg19/eg15/effbffbg14/bffeg43/bbffafaffbbfffffeg41/eg48/bg16",
  "/6ffffffbg481/eeg22/eg12/eg70/efffffffffbg121/7g29/77fff77fffff77g247/eg68/6fffffef3ff",
  "fffbfffffffffefffffffff7f7ffffffffaff6efbfffffffffefbg30/bg19/6fffbg120/"]

/-- Packed bitset 74 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask74 : Nat := sunMask% [
  "g136/7g12/7g22/eg11/eg47/67fffffff3ebfffe6ffff2f3g15/bfbfffffffff27g16/beg30/3g154/6f7",
  "fffff7g14/bffbffffffffeff6ffaefeg11/eg26/bg20/eg490/bfffffbfffff3g17/3f3g15/bg41/7g17/",
  "bff7fffffffffbffffffff3fbeffffffff7fffff3ffbffffffff3ffaffbffaffffffff3ffag26/3g278/7f",
  "fff37g18/bg10/77g17/7g45/bbf6ff37ffbfbfffffffffaffeg10/7fff3f377g15/bg12/eg44/7ff67g15",
  "/77g14/6fffffff73g11/2g68/6ffbff36g10/7ffeffffffff6ffffff7g10/3ffbfffffag11/ag26/3g17/",
  "3fffff6ffbffbffeffeg17/eg17/ag17/bffeg44/bffbfffffbfffff6fff7g37/eg65/7ffffffbg248/7g1",
  "6/6fffff37fbffffffffafffffag11/3ffbg26/ag17/7ff6g128/7g11/7g11/eg25/bfffffffff7fff7g53",
  "/bg135/7g16/77g10/7fffffeg40/eg32/bffffffffag17/7fff3fffffffeffag14/7g28/b2fff7g12/bff",
  "f6g22/bg30/afffffeg64/bffe77baffe637ffffbfffffffffeffffff7f77g10/afffefafffffffffefbg5",
  "0/6fb7g121/"]

/-- Packed bitset 75 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask75 : Nat := sunMask% [
  "g136/7g12/7g22/eg11/eg47/67fffffff2efffff7ffff2f3g15/bfbfffffffff273g15/beg30/3fbg154/",
  "7fffff7g14/bffbffffffffeff6ffaffeg11/eg25/7bg20/efffffbg482/bffbffffbfffbf3g17/3b3ffff",
  "ffbbfbbffbffbg40/7g15/bf3bf7fffffffffbffffffffbffeg14/bffbffffffffbffbffbffag11/ag305/",
  "7ffff37g76/bfbg15/bbf6ff37ffbg11/bg13/7fffbfffbg73/7ff77g31/6fffffff73g11/eff7g65/effb",
  "ff26g10/3g11/6ffffff7g10/3ffbfffffag11/ag26/3g17/3fffff6ffbffaffeffeg17/eg17/affbg14/b",
  "ffeg25/bg18/bffafbfffbfffff6fff7g37/eg48/bg16/7ffffffbg505/eg93/bg152/7g11/7ff7ffeg241",
  "/eg68/6ffaffee3fffffbfffffffffefffffffff7ffffffefffaff6efafffffffffefbg30/bg19/6g124/"]

/-- Packed bitset 76 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask76 : Nat := sunMask% [
  "g129/eeg16/effffefffeffeefffffffffefefffffffffefefffffffeffeeg34/efffffffffbefeffaeaef",
  "bag17/aebffbbfafffbfaeg14/bebeg10/ag33/beag130/efefffeffffbffffffefeffaffeffaffbffbffb",
  "ffeffeffaefefffffffffefeg11/eg41/bg121/efffaffffaefafffeffffefffffebg10/eeffffbbffffbg",
  "23/ag32/bfffbg128/bfbfffafafffaffffffeffffbfffffbfbfffffbfffffffffefbfffffffffbfeg11/a",
  "g35/affffeg127/affbfffffbffefffffefffffaffbffbffffffffbffaffbffaffffffffbffag11/eg283/",
  "ebfbbffbfbffebg17/bfbbg79/efffffefefffffffffaeffefefffeffeffeffeeg29/eg47/efffag12/bee",
  "efffffefffeffffbfeeffffffffbfefffbffeffbeg65/effffbefffffffffefffefefefefefffeffbffbfe",
  "fffeffbffbfefffag11/ag44/bffbfefefbffbffeffafeeffafffffffefffafeaffefffffbfeaffbfeag14",
  "/bffbg44/bffbfffffbfffffefffeag10/eefffffeefffebfffffaeffffaeffffbg10/eaeg10/eeg33/eeg",
  "256/eg11/efeffeffeffaeg10/affffeaeg11/eg181/bfffffffeeffffffeeeffaffaffffffffbfaffeffb",
  "affffbbffffffffbfag11/bg38/efffbg121/eg20/eg14/eg14/eg11/effffffffeg38/eg12/bffffffffa",
  "ffffffeeeffbfeaffeffbffffffffeffaffbffbfffffffffeg53/effffffbafffffeffbfffffffeefffffb",
  "g11/bffffaaffffeeg10/bbg10/aeg32/beebfffffbfefebaffeeeffbeffeffffefffeffeffeefbfaffbef",
  "effbafefefafffffffffefag51/efbg121/"]

/-- Packed bitset 77 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask77 : Nat := sunMask% [
  "g129/eg22/eg17/eg11/efffffffffeffeg35/efffffffffbeffffaeeg21/aefffbffafffbg17/befeg10/",
  "ag33/beag136/eg13/effafffffaffbfffffbg21/efeg11/eg167/afffffffafffeg23/efffffbg65/bg13",
  "4/efag15/bfffffbfffffffbg35/ag35/ag132/bffbffffffffefffffefffffbffbffbffffffffbffbffff",
  "faffffffffbffag11/eg283/ebfbbffbffffeg18/bffbg79/eg141/effffffffbfeg11/effffffefffeg65",
  "/efffffefffffffffefffefefffefeg11/efffefffffbfefffag11/ag47/bfefefbg489/eg13/effefffff",
  "aeg10/affffefeg11/eg181/bfffffffefffffffffeg16/effffffag71/bg157/eg14/eg11/effffffffeg",
  "171/eg17/efffffbg11/bfffffbffffeeg10/bbg10/eeg41/bfffffbffeeeffbfffeffffffffefffffeefb",
  "fbffbg10/efafffffffffefag51/efbg121/"]

/-- Packed bitset 78 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask78 : Nat := sunMask% [
  "g129/eg40/efeg11/efffffffeffeeg34/efffffffffbeffffaeafffag17/bfbfffbfafffbfag15/bebeg1",
  "0/ag33/bfag136/effffbg11/efffffbffbffbffbffeffeffaefefffffffffefeg11/eg404/bfbfffafaff",
  "fag17/bfbg15/eg11/bg13/ag35/ag132/bffbfffffbffeg14/bffbffffffffbffaffbffaffffffffbffag",
  "11/eg283/ebfbbffbffffebg17/bg82/eg132/bg19/eg11/effffffefffeg65/effffbefffffffffefffef",
  "ffffffeg11/efffeffbffbfefffag11/ag44/bffffefefbffbffeffafeg15/eg17/bfeg15/bg47/bffbfff",
  "ffbg386/efffffbg11/afffffag227/bfaffefffaffffbg11/bg11/bg42/bg157/eg14/eg11/effffffffe",
  "g51/bffffffffag20/bffffffffeffag86/bg26/bffffbafffffeg10/bbg10/bg42/bfefffaffeeeg15/ef",
  "fffffffbfbffbffeffbafefefafffffffffefag51/efbg121/"]

/-- Packed bitset 79 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask79 : Nat := sunMask% [
  "g192/eg48/bfffffafag21/afffffffafffbfbg15/bffeg10/ag33/bfag150/effeffeffaffbg11/eg17/e",
  "g11/eg167/bffffaffafffeg10/eg11/effffffbffffbg60/bg134/efag21/bfffffffbg23/eg11/ag35/a",
  "g132/bffbffffffffefffffefffffeffbffbffffffffbffbfffffaffffffffbffag11/eg284/bfbbffbfbg",
  "21/bg224/eg10/eeg10/effffffeg85/efffefefffefefffefffffbfefffffffffbfefffag11/ag47/bg50",
  "9/efffffeffbg11/bffffeg195/bfffffffeg29/efffag14/bg56/bg142/eg14/eg14/eg11/effffffffeg",
  "38/eg131/bbg17/eg22/bafffffeg10/bbg10/beg35/bfffffbg241/"]

/-- Packed bitset 80 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask80 : Nat := sunMask% [
  "g152/efffefffeg11/efffffffffefefffffffefffeg50/afafffeg17/afffffffbfffbfbeg14/bg13/ag3",
  "3/bfag136/effffbffffffefeffefffffaffbfffffbfffffeffbg12/efeg11/eg41/bg125/affffaffefff",
  "eg10/eg11/eeffffbbg194/bfffffefafffbg17/bg17/eg11/bg13/ag35/ag132/bffbffffffffefffffef",
  "fffffffbffbffffffffbffbffbffaffffffffbffag11/eg284/bffbffbffffebg17/bg82/eg132/beeg10/",
  "effffffeg11/efffbffefffeg65/effffbefffffffffefffefefffefeg11/efffeffbffbfefffag11/ag44",
  "/bffbffffffffbfffffafefffafffffffefffeg13/eaffbfeg15/bffbg44/bffbfffffbfffffeffffbg10/",
  "effffffeg11/aeffffeeffffbg23/eeg34/eg256/eg11/efeffffffffbeg10/bffffeg13/eg189/eefffff",
  "feeeffeg13/effefffag14/bg56/bg157/eg14/eg11/effffffffeg38/eg12/bffffffffbg13/effffffbg",
  "11/ag77/affffffffbffffffffeg17/bffffbafffffeg10/bbg10/bg33/bg250/"]

/-- Packed bitset 81 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask81 : Nat := sunMask% [
  "g129/eg19/7g22/efffff67ffffeg46/e67fffffffeeffffaeafffag17/bfbfffffffffafaeg11/effbeg2",
  "9/ebfbg152/6f7ffbff7ffffffffefffffbffbfffffff7e7f6f7aef6fffff7fffefeg25/7bg20/efffffbg",
  "362/2fffffa77fffafffbg13/3f7fbfffffffafffff66g10/3g29/7e7g17/7fff66ffbfbf7b7fffbfffbg1",
  "0/7ff7fffff3b3ffffff7bfbbf3bfbbfbffffbg33/7g15/bfbbf7ffbf3ffff3ffbfffff3ff6bfffffff7f7",
  "7ff3ff3ffffffff3ff2ff3ff2fffff3bf3ffag26/3f7g17/7fffffbg243/2f737faff7fe2ff7bg13/bfffb",
  "g18/eg10/7g24/eefbfbg18/67f77ff777f7g19/7f7f7f7f37g19/bfff77g49/7f377g13/ae2g15/6f6fff",
  "ff33ffffffffa7f2ff66bffffffag56/66fbff26g10/7ffeffffffff6f7ffff77fffffffff3ffbfffffaff",
  "fffbfffffag26/3e7g15/3f7aff66fbffaffeffafeg15/eg17/afeag14/bffeg25/bg18/bffbfffffbfff7",
  "76fff737ffffffbfffffffffefffffb7bfffffffffeeffffbfffffffbffffeg28/3fbg15/67fff73fbg127",
  "/ef6ffe6g11/6f7f7g12/eefeg15/7g29/6g36/eg16/6fffff37g10/affffea6fffbfffeff3eg28/aeg16/",
  "7ff6g128/7fff7fffffff7g11/eg25/bffffffb3f3fff7g26/ebf3g13/3ffffffffb3g121/eg30/77g15/e",
  "6eg10/eg28/eeg21/7ffffffeffbffffffffag17/7ff33ffffff76ff2g14/7g29/2fff3g12/bfff6ffefff",
  "ffbffbffbfffffbg31/bafffffeg38/bfbfbg13/bffeffffffff67727fe627ffffffbfffffffeg16/effba",
  "f766f2fffff2bffefag25/bfeffbg19/67333g120/"]

/-- Packed bitset 82 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask82 : Nat := sunMask% [
  "g172/eg11/eg57/effffaeffffag17/bfbfffffffffafbeg14/beg30/bg154/effffbg17/bffbffffffffe",
  "ffeffaefeg11/eg26/bg26/bg362/bfffffafffffag17/bg11/afffffeeg10/bg30/eg22/eeffffbffbfff",
  "fbfffbg19/bbffffffffbfbbffffbbg56/bfbbg11/bffbfffffbffeg14/bffbffffffffbffaffbffafffff",
  "fffbffag52/bg246/bfffffffeg101/eg132/bg17/eg17/affeffeeg64/eeffffbeg13/eg26/bffbfffffa",
  "g11/ag26/beg16/bffffffefbffbffeffag17/eg17/affag14/bffeg44/bffbfffffbfffffeg41/eg338/e",
  "fffffbg11/ag17/bg29/ag173/eg25/bg41/bg270/bffffffffag20/bffffffffeffag44/bg16/bffffffe",
  "ffffffffbg40/bafffffeg40/bg30/affeeg16/eg16/efffafffefafffffffffefag27/eg22/efbbg121/"]

/-- Packed bitset 83 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask83 : Nat := sunMask% [
  "g149/7g22/eg11/eg47/67ffffffffeffffbg23/bfbfffffffffafbeg14/beg30/bfbg154/7fffff7g14/b",
  "ffbffffffffeff6ffaffeg11/eg25/7bg20/efffffbg482/bffbffffbfffbg19/3bffffffffbfbbffbfbbg",
  "40/7g15/bfbbf7fffffffffbffffffff3ffebfffffff7f7ffffffbffffffff3ffaff3ffaffffffff3ffag4",
  "6/7fffffbg246/37ffff7fffff7bg96/6ff77g113/7g14/bg17/efffffff73ffffffffaffeg68/effbff36",
  "g10/7g11/6ffffff7g10/3ffbfffffag11/ag26/3eg16/3fffff6ffbffbffeffag17/eg17/affag14/bg28",
  "/bg18/bffbfffffbfffff6fff7f7ffffffbg16/7bg10/eg48/bg16/7ffffffbg265/6fffff37g10/ag17/3",
  "g29/ag149/7fff7fffffff7g11/eg25/bfffffffff7fff7g43/7fffffffffbg152/7g17/eg40/eeg21/7ff",
  "fffffffbffffffffag20/bbfffffffeffag44/afffbg12/bfffeg53/efffffeg68/7ffa7feeffffffffbff",
  "fffffeg16/efffaff6efafffffffffefbg27/effbg19/6g124/"]

/-- Packed bitset 84 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask84 : Nat := sunMask% [
  "g129/eg42/eg11/eg46/eg15/aeag21/bg11/afaeg14/beg30/bg159/bg11/efffffbffbffffffffeffeff",
  "affeg11/eg26/bg26/bg362/bfffffafffffbg17/bg11/afffffeg11/bg182/bffbfffffbffeg14/bffbff",
  "ffffffbffaffbffaffffffffbffag296/bffbffbffffeg18/bg58/eg23/eg132/beag17/eg15/bffefffeb",
  "g64/effffbeg13/eg26/bffbfffffag11/ag26/beg16/bffbfffefbffbfffffafeg15/eg17/bfeag14/bg4",
  "7/bffbfffffbfffffeffffbg17/eg17/eeffffbg41/bg17/eg256/eg34/bffffeg12/beg28/beg172/eg35",
  "/bg56/bg172/eg72/bffffffffag20/bffffffffeffag44/bg32/bffffffffbg31/bafffffeg38/bfbg15/",
  "bg14/ag20/eg16/effbaffeefeg11/ag25/bg27/bg121/"]

/-- Packed bitset 85 in the quad geo6r08pos z certificate. -/
noncomputable def certificateQuadGeo6R08PosZMask85 : Nat := sunMask% [
  "g149/7g22/efffffefffffeg48/7g259/bff7g14/bffbffffffffeff6f7affeg11/eg25/7bg26/bg362/bf",
  "ffffaf7fffbg17/bg11/afffff6g11/3g31/7g17/7fff6fffffbffbffffbfffbg19/3bffffffffbfbbf3bf",
  "bbg40/7g23/bffffff3ffbfffff3ff6g17/3ffffffff3ff2ff3ffafffffbff3ffag46/7fffffbg243/bff3",
  "7faff7feeff7g37/eg10/7g25/eg25/77g26/7fff7g97/beg18/7fffff37ffffffffbff6ffffbg69/b6g10",
  "/7g11/6ffffff7g10/3ffbfffffafffffbfffffag26/beg16/3fffff6ffbffbfffffag17/eg17/bffbg14/",
  "bg47/bffbfffffbfff7f6fff7f7g23/7g11/eg200/efffff7g11/6f7f7g12/eeg17/7g29/eg36/eg16/6ff",
  "ffff7g10/affffefffffffffeff3eg28/aeg152/7fffffff7g11/eg35/3fff7g52/b7g152/7g17/eg40/eg",
  "32/bffffffffag20/bffffffffeffag44/bg16/bg12/bffbffffffffbg31/bafffffeg40/bg30/27g19/eg",
  "16/efffaf76ffefffffafffffag25/bg24/6ff37g120/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R08PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R08PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R08PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R08PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R08PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R08PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R08PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R08PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R08PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo6R08PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo6R08PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo6R08PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo6R08PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo6R08PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo6R08PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo6R08PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo6R08PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo6R08PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo6R08PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo6R08PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo6R08PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo6R08PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo6R08PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo6R08PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo6R08PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo6R08PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo6R08PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo6R08PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo6R08PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo6R08PosZMask29
private noncomputable def m30 : Nat := (sunMask% ["g3600/"])
private noncomputable def m31 : Nat := certificateQuadGeo6R08PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo6R08PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo6R08PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo6R08PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo6R08PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo6R08PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo6R08PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo6R08PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo6R08PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo6R08PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo6R08PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo6R08PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo6R08PosZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo6R08PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo6R08PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo6R08PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo6R08PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo6R08PosZMask47
private noncomputable def m48 : Nat := certificateQuadGeo6R08PosZMask48
private noncomputable def m49 : Nat := certificateQuadGeo6R08PosZMask49
private noncomputable def m50 : Nat := certificateQuadGeo6R08PosZMask50
private noncomputable def m51 : Nat := certificateQuadGeo6R08PosZMask51
private noncomputable def m52 : Nat := certificateQuadGeo6R08PosZMask52
private noncomputable def m53 : Nat := certificateQuadGeo6R08PosZMask53
private noncomputable def m54 : Nat := certificateQuadGeo6R08PosZMask54
private noncomputable def m55 : Nat := certificateQuadGeo6R08PosZMask55
private noncomputable def m56 : Nat := certificateQuadGeo6R08PosZMask56
private noncomputable def m57 : Nat := certificateQuadGeo6R08PosZMask57
private noncomputable def m58 : Nat := certificateQuadGeo6R08PosZMask58
private noncomputable def m59 : Nat := certificateQuadGeo6R08PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo6R08PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo6R08PosZMask61
private noncomputable def m62 : Nat := certificateQuadGeo6R08PosZMask62
private noncomputable def m63 : Nat := certificateQuadGeo6R08PosZMask63
private noncomputable def m64 : Nat := certificateQuadGeo6R08PosZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo6R08PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo6R08PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo6R08PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo6R08PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo6R08PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo6R08PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo6R08PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo6R08PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo6R08PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo6R08PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo6R08PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo6R08PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo6R08PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo6R08PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo6R08PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo6R08PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo6R08PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo6R08PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo6R08PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo6R08PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo6R08PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [80192, 75404, 54794, 27443, 82029, 80209, 261389, 37273, 27486, 102354, 127019, 34181, 75477,
    248679, 9198, 40806, 50695, 83078, 22537, 27525, 22645, 202227, 54931, 163383, 82150, 9364,
    27931, 129403, 27561, 30015, 391, 53927, 34206, 50213, 91435, 172731, 86275, 83316, 88723,
    52554, 118880, 111534, 103429, 63346, 28017, 52543, 206048, 103388, 63450, 119701, 215053,
    134872, 55192, 91537, 34442, 51113, 80774, 82348, 164641, 10093, 22948, 82127, 164724, 56044,
    64496, 120242, 84054, 261778, 164699, 56199, 64192, 10050, 55150, 144439, 214971, 86832,
    290772, 80506, 170052, 83371, 100788, 51031, 211753, 191588, 23600, 88684, 49872, 64591,
    231722, 109764, 86326, 10254, 91693, 48336, 11009, 185150, 82309, 203216, 76630, 236606,
    64354, 249263, 215191, 252642, 263240, 23410, 104446, 28155, 213691, 86690, 55617, 206936,
    1547, 12255, 80903, 83660, 83503, 222523, 31899, 306088, 65979, 55723, 98789, 238286, 80646,
    154248, 87166, 247303, 152747, 288957, 211795, 236850, 144886, 1931, 1947, 25255, 50361,
    164968, 146471, 30407, 48427, 65920, 56494, 137797, 197795, 86987, 35891, 49665, 35719,
    155700, 83766, 28917, 28204, 85411, 131750, 41636, 262317, 260831, 49951, 87442, 316756,
    101063, 197878, 84176, 51908, 34581, 48745, 278695, 119191, 24593, 84246, 343981, 68021,
    86102, 211861, 93981, 154349, 43554, 101329, 200288, 106335, 48601, 68051, 14757, 313068,
    153948, 161793, 66274, 87591, 77610, 52112, 11126, 226292, 261616, 81260, 197937, 12363,
    87061, 11237, 282929, 173485, 131975, 183549, 348178, 152779, 242334, 88999, 67666, 77519,
    306194, 156189, 135186, 94172, 132017, 14435, 51945, 58244, 232997, 92370, 128320, 147962,
    235805, 191925, 15417, 102760, 67778, 226621, 154181, 83872, 276498, 114562, 13463, 203163,
    211343, 58440, 52044, 225028, 87554, 106291, 68646, 156257, 4658, 211877, 39557, 253324,
    144554, 68169, 144574, 118392, 68227, 243394, 85707, 114812, 317309, 115534, 89164, 43726,
    92491, 105810, 81577, 145599, 211964, 78793, 165957, 28688, 24240, 105895, 31828, 92595,
    28906, 162704, 286888, 109827, 98716, 11277, 81283, 129631, 104006, 309698, 39350, 267455,
    232813, 58040, 13172, 226843, 13224, 130069, 227003, 114442, 66710, 138096, 112462, 115185,
    186036, 122229, 101278, 215794, 90181, 67720, 93790, 67860, 257618, 177502, 93911, 87305,
    25724, 135291, 110231, 198288, 66975, 219861, 28617, 241374, 137881, 36422, 211948, 203450,
    156650, 153020, 132537, 43736, 224391, 132592, 87664, 162553, 160665, 110325, 136761, 68873,
    261432, 29396, 290424, 202629, 54676, 211852, 224482, 66457, 43085, 39306, 102685, 206437,
    37696, 81445, 300644, 14604, 78348, 184260, 105534, 127876, 134313, 147709, 170860, 263496,
    98762, 220381, 88582, 156904, 212015, 177852, 265466, 86483, 87744, 287393, 223815, 94501,
    99125, 201756, 253642, 110491, 139477, 212054, 111385, 207823, 101921, 139567, 116096, 84435,
    339214, 259051, 330425, 306349, 192712, 328375, 148649, 310896, 315268, 346798, 329243, 87827,
    307708, 212117, 212140, 16235, 167159, 69956, 139594, 212185, 119375, 212202, 273195, 16395,
    162855, 183984, 148960, 139667, 294076, 139684, 198636, 178248, 272603, 208090, 149062, 16592,
    208112, 332479, 212278, 82789, 94656, 110661, 201068, 332587, 90707, 216950, 281528, 346680,
    149440, 212326, 5865, 81765, 233441, 100179, 202860, 17147, 99260, 157310, 311545, 184014,
    360749, 258432, 59302, 95075, 212406, 212422, 309929, 6043, 208297, 350167, 204495, 140240,
    228148]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [341547, 187066, 359252, 266238, 87965, 280275, 17521, 157492, 328036, 271663, 206817, 222935,
    309133, 217333, 171997, 324497, 212623, 363565, 140419, 300471, 323720, 278792, 212678,
    268491, 81827, 212726, 232274, 152415, 45902, 212736, 315657, 84847, 268568, 145773, 212783,
    245154, 84868, 230286, 7640, 262479, 212809, 7838, 190875, 336586, 154847, 200494, 254632,
    360686, 136833, 18546, 286052, 33027, 254685, 212860, 292203, 330203, 293423, 18773, 315713,
    212917, 212934, 60774, 212956, 212975, 212985, 234101, 362945, 179522, 338877, 125019, 349274,
    125069, 179582, 345646, 294401, 8171, 295925, 337317, 61237, 323877, 137069, 194167, 19230,
    163264, 158487, 179741, 141276, 283843, 362414, 194254, 150731, 155014, 351209, 318352,
    125416, 213081, 53731, 332742, 135790, 34687, 172318, 88060, 323922, 84985, 8686, 266360,
    314604, 224699, 195896, 85003, 86620, 213100, 79723, 311339, 194328, 305665, 343457, 141532,
    323966, 255067, 33138, 230770, 292465, 213183, 290109, 264747, 158756, 234247, 311515, 354622,
    356119, 169220, 293762, 305163, 296051, 245970, 206666, 205845, 305887, 88114, 145341, 151047,
    256837, 47316, 175038, 313590, 27087, 306939, 61992, 213276, 337390, 348416, 151130, 264772,
    246133, 286487, 306978, 276056, 213283, 89199, 341652, 294638, 359172, 341614, 213321, 37811,
    202409, 208757, 260380, 288507, 313182, 20664, 321236, 210976, 260428, 36979, 210559, 62466,
    142121, 232321, 213388, 142175, 142179, 97758, 180619, 208829, 135876, 27098, 328520, 74510,
    208922, 213478, 294664, 307140, 263076, 250224, 21422, 86246, 323329, 324669, 362528, 199803,
    151683, 223522, 352059]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [9099, 257015, 90904, 40777, 34149, 75457, 75450, 27498, 67, 35268, 34173, 63126, 80230, 48203,
    75514, 50730, 80345, 155136, 40328, 63254, 219437, 63161, 52718, 232001, 201, 55070, 27708,
    52935, 63212, 203528, 49486, 85375, 9505, 75766, 86773, 206200, 83148, 214811, 99636, 102525,
    63408, 146719, 52759, 34248, 127560, 98588, 104414, 85427, 83221, 55224, 100228, 9892, 80758,
    76618, 219569, 170516, 317394, 164434, 83194, 321815, 203561, 146672, 265800, 28140, 63910,
    52962, 55028, 55204, 146369, 63766, 55787, 857, 83574, 64074, 145514, 64721, 34213, 100643,
    22548, 188631, 80300, 9877, 120010, 215149, 119728, 76447, 64175, 64399, 86038, 170129, 83644,
    56260, 84131, 77357, 27793, 31439, 146693, 77193, 81034, 101101, 37894, 171006, 120423, 84079,
    87103, 64038, 56190, 31812, 10742, 64448, 88945, 89618, 65273, 65328, 83706, 99698, 80812,
    64246, 35677, 235949, 76492, 155070, 64552, 83759, 64773, 93518, 145857, 24030, 114369,
    225045, 86437, 120532, 100922, 51143, 1163, 41323, 10045, 64527, 86858, 267341, 163434, 76288,
    82251, 154080, 80603, 92039, 65095, 321794, 165220, 65157, 66495, 192105, 144906, 92173,
    165383, 3476, 336457, 132261, 85606, 131512, 215330, 315186, 234994, 121609, 286871, 144925,
    51922, 195451, 43412, 57411, 67883, 66950, 68762, 66169, 121786, 138267, 53503, 145717,
    173597, 93309, 115566, 303860, 3119, 94067, 143431, 77075, 138349, 55742, 249227, 28416,
    56160, 76831, 64413, 86919, 80664, 29002, 104681, 173490, 121962, 87246, 28284, 205666,
    132310, 191707, 147827, 147526, 92317, 67708, 153791, 66694, 230056, 66747, 85475, 66844,
    13406, 39456, 352712, 112684, 192337, 176939, 66886, 195463, 87545, 85671, 89799, 146009,
    84277, 58538, 148112, 2980, 220234, 144757, 289156, 146018, 42793, 202706, 48850, 290974,
    88775, 85488, 81516, 177454, 171677, 43707, 84389, 83996, 113907, 84012, 12918, 57594, 25071,
    68899, 328544, 32668, 205752, 238530, 69502, 212079, 84460, 69757, 244283, 207945, 207985,
    212266, 227592, 214154, 211696, 253939, 81706, 91267, 361832, 333418, 70645, 94882, 309025,
    214522, 212510, 190765, 333620, 90794, 228374, 84764, 86553, 71804, 149951, 211276, 72009,
    87989, 84831, 124234, 235282, 217715, 153964, 72689, 363535, 337301, 344634, 72985, 61049,
    19704, 286414, 47220, 73705]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9058]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [20, 29835, 37833, 9149, 63091, 83102, 439, 50229, 75654, 318455, 38708, 63216, 34764, 164290,
    270114, 256239, 63142, 129867, 209095, 29954, 131664, 77168, 241170, 143186, 134807, 27647,
    75868, 131639, 51708, 28032, 48394, 64181, 89110, 37312, 9711, 1117, 87360, 89336, 112097,
    109666, 203572, 176347, 326491, 10482, 83679, 197827, 51847, 172891, 42810, 207338, 159281,
    257127, 268311, 157661, 301151, 125369, 361182, 61945]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [9082, 27471, 30943, 27429, 7, 22854, 232516, 86650, 9333, 54564, 54892, 99554, 85327, 27647,
    99604, 270114, 256239, 127409, 215156, 38458, 103983, 122451, 28326, 161720, 129867, 85525,
    31107, 9711, 10103, 241170, 76844, 85539, 89357, 326491, 86704, 303406, 262155, 23777, 250951,
    133759, 13670, 12729, 14927, 272494, 133835, 325970, 116727, 72515, 268920, 152540, 349864,
    330740, 298978, 361182]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [29835, 9082, 22378, 37833, 63091, 22854, 232516, 99554, 85327, 229979, 83102, 75654, 99604,
    63216, 63280, 164290, 38387, 131664, 49622, 63142, 27647, 129867, 270114, 63616, 256239,
    64181, 109666, 214371, 121213, 12700, 161720, 31107, 9711, 48394, 81046, 10482, 207173,
    197827, 172891, 122330, 13670, 122451, 42810, 14927, 207338, 133835, 4338, 295595, 179210,
    268920, 152540, 320440, 125369, 330740, 260159, 134549, 361182]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [9099, 29835, 257015, 63091, 37193, 34149, 75457, 75450, 37833, 9149, 67, 34173, 63126, 35268,
    82070, 75514, 75601, 63161, 52718, 63142, 50730, 63216, 127166, 40328, 63254, 55070, 83102,
    27708, 203528, 164290, 50229, 49486, 102525, 34764, 86773, 219437, 127092, 9505, 129867,
    75654, 214811, 114343, 34213, 31020, 251505, 318455, 83221, 80296, 77168, 112097, 37312,
    317394, 88396, 265800, 48394, 56190, 51652, 219569, 22548, 63462, 63535, 80758, 170516,
    214371, 75766, 63408, 131664, 127560, 120532, 63910, 87360, 77193, 119728, 857, 877, 109666,
    203572, 31812, 64074, 76492, 188631, 55224, 31439, 1117, 80415, 64399, 155070, 76288, 64448,
    89628, 65743, 192105, 77357, 100643, 64287, 64181, 87103, 82367, 33689, 83757, 88945, 65712,
    65226, 84135, 197827, 2121, 85606, 112162, 66844, 51922, 85861, 51708, 56007, 76447, 10045,
    80812, 64552, 82251, 102216, 64773, 80608, 92039, 243249, 66495, 249441, 236091, 207173,
    12268, 65328, 56839, 287112, 302591, 83706, 24030, 318888, 33978, 39458, 243585, 135236,
    98981, 57411, 67881, 78394, 12700, 225045, 173597, 211414, 207338, 67534, 76399, 103421,
    92570, 82585, 65797, 103541, 3476, 172891, 87246, 234994, 77462, 152996, 176824, 66608, 98731,
    67690, 66694, 66747, 14411, 115169, 104027, 94186, 138179, 176939, 102473, 195463, 87545,
    93867, 173869, 87290, 66950, 115321, 156292, 253235, 4051, 303412, 42810, 48850, 290974,
    88775, 81477, 85488, 211685, 89030, 177454, 51642, 133793, 83996, 25934, 67508, 68899, 212079,
    257127, 69757, 311823, 192779, 178268, 295339, 227592, 81733, 238839, 309025, 214522, 190765,
    86553, 72021, 87989, 335278, 268920, 363535, 18765, 124884, 60788, 344634, 61013, 347603,
    361182, 224996, 239871, 74464, 52385]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 82035, 22571, 40777, 127054, 48203, 80345, 75630, 209095, 439, 29954, 83574, 134807,
    326491, 65273, 80230, 63375, 164434, 41229, 3233, 159034, 85427, 55081, 99636, 86260, 63508,
    28032, 154080, 311112, 165473, 27793, 9877, 146369, 160589, 38708, 81034, 76831, 104414,
    86858, 41332, 64729, 203855, 83679, 92770, 89110, 36323, 66886, 148001, 3778, 68602, 177511,
    84277, 66169, 121786, 86378, 138349, 275928, 53575, 212266, 84602, 268311, 61945]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [37306, 22321, 82035, 81, 209095, 40777, 22571, 75630, 127054, 134807, 27686, 229979, 439,
    104414, 172804, 55679, 63375, 86260, 63618, 28765, 50297, 3233, 65273, 55081, 63508, 242942,
    137207, 38708, 28135, 101423, 92770, 50932, 28032, 109970, 82369, 35623, 83402, 41332, 41229,
    314631, 196383, 64729, 154080, 311112, 83679, 65376, 235789, 191707, 36323, 66886, 236327,
    68602, 121786, 293911, 86378, 200420, 87347, 77739, 185819, 220395, 275928, 306409, 268311,
    96535]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22378, 40777, 48203, 85327, 27498, 229979, 232001, 27939, 80393, 80230, 27647, 55028, 37894,
    48476, 219614, 232516, 63618, 134590, 101101, 176347, 65273, 2579, 99636, 48275, 146369,
    104414, 86858, 76145, 64246, 10742, 159034, 81034, 55742, 86919, 64721, 154080, 203855, 65095,
    170561, 132261, 303844, 121609, 191707, 13406, 177511, 220234, 121786, 138267, 133835, 138349,
    212518, 254452, 179210, 72985, 61945]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [37306, 22378, 22321, 82035, 81, 22571, 127054, 48203, 134807, 75630, 102201, 27686, 27939,
    172804, 229979, 63618, 119864, 86260, 50847, 3233, 2579, 56160, 28765, 104414, 41229, 92770,
    22812, 55081, 146369, 134590, 55742, 98543, 109970, 35623, 41332, 196383, 64729, 311112,
    132261, 242134, 36323, 121786, 86378, 87347, 77739, 185819, 133835, 220395, 306409, 212266,
    268311, 213968, 282323]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 257015, 9082, 90904, 27471, 30935, 37195, 34149, 75450, 164241, 22345, 22378, 48203, 80345,
    75514, 27498, 219437, 54564, 40328, 63126, 63254, 9226, 201, 232516, 22779, 55062, 203528,
    34747, 99636, 99554, 129867, 86773, 89221, 146719, 9711, 317394, 232001, 229979, 86822,
    203561, 75963, 34248, 22854, 27939, 63616, 164434, 83194, 55204, 146369, 52962, 31107, 27647,
    27840, 51143, 76618, 99604, 55028, 221778, 84079, 131383, 22548, 270114, 101101, 37894,
    127409, 120423, 81046, 76447, 82226, 31808, 64246, 104556, 87099, 64527, 80812, 315090, 76145,
    145514, 35387, 183022, 102618, 173394, 103563, 83706, 34230, 81034, 159018, 100922, 56160,
    64175, 48476, 163434, 65095, 65328, 144906, 262155, 226557, 243463, 132261, 286871, 230056,
    144925, 31780, 122956, 138149, 133759, 67265, 173601, 177454, 13995, 94071, 113003, 215156,
    99698, 818, 31465, 147225, 66495, 48525, 29002, 3476, 120873, 145813, 137788, 56520, 24030,
    13210, 147526, 67708, 114497, 13404, 3630, 242134, 143225, 14487, 143349, 110064, 138162,
    128352, 176939, 122330, 78368, 32419, 145987, 57463, 66169, 122451, 67024, 28326, 43628,
    202706, 14927, 32522, 13885, 122728, 171677, 211414, 68334, 77786, 32099, 84012, 133835,
    132196, 181857, 57594, 302504, 32664, 205754, 190417, 358832, 206652, 204132, 244283, 207985,
    139642, 94590, 253939, 333418, 190765, 304302, 90794, 95510, 193620, 26394, 153383, 303458,
    7191, 289685, 60132, 88028, 60381, 153964, 268920, 152540, 214285, 321048, 345252, 72985,
    125781, 269336, 286414, 323987, 292528, 281083, 298978, 352350, 361182, 351286, 79872, 73705,
    214357]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [9099, 67, 127055, 80230, 34173, 9440, 86650, 35349, 214926, 83221, 52759, 55224, 34213, 52935,
    38731, 321815, 31439, 109744, 89357, 86704, 120010, 98588, 76831, 170516, 31604, 857, 257213,
    64074, 64572, 170129, 192105, 252706, 66950, 214868, 77193, 23832, 41323, 10656, 267341,
    235949, 321794, 85947, 165383, 146976, 234920, 153791, 66747, 352712, 235101, 195451, 13609,
    105565, 81516, 143431, 14172, 138349, 69757, 320193, 272664, 361832, 70645, 225313, 349864,
    344634, 60941]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [9099, 29842, 37833, 67, 80230, 34173, 153143, 9440, 75457, 163396, 49622, 34213, 52935, 83221,
    55224, 98588, 56190, 84131, 31439, 170516, 34880, 48275, 9505, 37580, 77193, 857, 257213,
    64074, 64572, 170129, 192105, 252706, 103543, 85947, 85521, 63408, 188631, 120010, 63766,
    119728, 219569, 76831, 267341, 76288, 65157, 153791, 66747, 352712, 112684, 272890, 143431,
    68899, 69757, 178231, 272664, 214624, 70645, 94882, 214522, 212510, 344634, 60941, 72914]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [82034, 29852, 80230, 127055, 127128, 235485, 40864, 197258, 89201, 214926, 145497, 50752,
    113746, 34213, 9440, 9547, 55224, 120010, 52935, 31241, 34270, 776, 22720, 321815, 31258,
    54535, 202455, 31604, 857, 257213, 109744, 89357, 64445, 86704, 65157, 252706, 23101, 34880,
    31327, 27606, 35613, 120403, 64572, 41226, 170129, 165160, 146976, 32294, 122121, 153791,
    210638, 138528, 297644, 41798, 14940, 32604, 138844, 14172, 204012, 333051, 272686, 17050,
    225313, 239085, 356203, 60941]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [82034, 29852, 37833, 34173, 153143, 9440, 251505, 49622, 163396, 214926, 137212, 113746, 34213,
    83221, 55224, 145497, 37580, 143187, 31439, 109744, 10796, 34880, 170516, 857, 257213, 41498,
    252706, 81436, 31327, 85521, 31241, 77193, 34270, 173187, 202455, 219569, 10656, 64572, 776,
    165160, 32210, 154175, 65957, 41798, 106640, 114928, 14172, 204012, 225313, 71824, 239085,
    302850, 347491, 293497]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [257015, 37193, 75457, 29842, 22378, 27498, 37833, 34173, 35268, 48203, 131337, 40328, 75514,
    75615, 119864, 100622, 35346, 85327, 232516, 129867, 35301, 22812, 27698, 229979, 99554,
    33740, 34880, 86773, 9226, 251505, 48275, 27647, 9505, 63280, 100643, 27939, 22548, 153143,
    33632, 214888, 114079, 91619, 80812, 315090, 51652, 80393, 87103, 49622, 34213, 83221, 318455,
    31228, 76753, 56160, 82367, 214371, 146762, 38203, 55028, 55224, 31439, 37580, 34250, 206982,
    77193, 76447, 48476, 31528, 1117, 37894, 267341, 63618, 85861, 28765, 109666, 114099, 83757,
    84131, 170096, 10005, 37615, 120423, 170516, 54014, 55523, 192105, 137373, 215330, 109585,
    171006, 35613, 219569, 102216, 196383, 88945, 137973, 82585, 102618, 34397, 121323, 137478,
    92193, 163233, 85606, 315186, 88508, 51922, 31776, 110064, 81436, 357026, 85995, 55742, 37618,
    183853, 213721, 34346, 166002, 236091, 88893, 144906, 143280, 120674, 92173, 103543, 102897,
    132261, 92236, 197705, 230866, 24499, 111183, 92838, 98731, 13210, 101624, 33952, 33978,
    14411, 39458, 176939, 102473, 276396, 206454, 102265, 191713, 12673, 87571, 24729, 93243,
    173597, 15515, 207338, 132196, 203855, 90965, 35734, 197724, 87014, 100594, 57776, 173208,
    24030, 316995, 135098, 184225, 195330, 173490, 56590, 127505, 121196, 213788, 296631, 152996,
    144503, 109987, 147827, 106005, 293626, 222393, 286871, 92317, 144925, 184929, 101710, 112656,
    13406, 209280, 43364, 112705, 112736, 205680, 90276, 4051, 258866, 111347, 89855, 32522,
    171677, 114928, 84395, 83988, 84012, 123304, 253576, 330942, 204132, 192779, 273183, 208042,
    182070, 329150, 275398, 212260, 186520, 149183, 100501, 319433, 213871, 37785, 355435, 214624,
    70645, 94882, 95282, 340392, 291910, 212518, 333620, 209662, 295595, 154799, 26394, 157756,
    315601, 213925, 301057, 323745, 60132, 18331, 262855, 179210, 268920, 204838, 18765, 344634,
    345252, 72985, 204934, 39951, 96668, 363311, 278282, 275585, 347603, 152700, 151008, 47220,
    255166, 361182, 338400, 213968, 296183, 199434, 239831, 269635, 208851, 292840, 80014, 142440]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [9099, 9082, 90904, 75450, 67, 9149, 34149, 63254, 82070, 99636, 55070, 164290, 50229, 206200,
    80230, 232001, 22854, 28140, 76618, 219437, 80300, 63161, 203528, 857, 75654, 9743, 64074,
    52718, 317394, 219499, 203561, 101101, 98588, 56190, 77168, 252664, 82226, 818, 23453, 66844,
    201, 214811, 146693, 80758, 63910, 1144, 81034, 86858, 65157, 65328, 83706, 66694, 12700,
    121786, 63408, 37312, 164434, 188631, 146369, 9951, 120532, 48394, 51143, 119728, 10045,
    131782, 64399, 183022, 76288, 214086, 101127, 66495, 170561, 207173, 145857, 144240, 3476,
    2121, 64985, 28244, 147526, 66747, 242134, 352712, 115237, 243585, 67883, 225045, 28326,
    88775, 12918, 68899, 204069, 69757, 265500, 207945, 227592, 214522, 190765, 360568, 214063,
    84764, 153383, 289732, 297028, 363535, 281995, 60941, 72914, 348450, 330183]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [9099, 82034, 81, 9149, 67, 37306, 63126, 34149, 63216, 63254, 33536, 55070, 50229, 50730,
    102201, 63142, 164290, 172804, 27686, 203528, 76618, 82070, 75654, 214811, 80296, 857, 31020,
    203572, 40842, 114058, 317394, 109970, 56190, 35623, 219437, 49486, 63408, 265800, 56211,
    104956, 188689, 76399, 66836, 52718, 63161, 37312, 63578, 63910, 87360, 119728, 176347,
    249441, 98847, 54421, 197827, 318888, 163586, 114513, 243585, 135236, 94202, 12700, 188631,
    127560, 120532, 98543, 64181, 10045, 56069, 76492, 76288, 86919, 207173, 65797, 243317, 80673,
    331389, 121609, 67682, 242134, 36323, 352712, 115237, 32031, 43838, 57411, 207471, 67883,
    43541, 3966, 3970, 220247, 225045, 121786, 86378, 69757, 221876, 227592, 211246, 335278,
    330183]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [37183, 15, 9098, 34149, 27471, 30943, 9082, 90904, 82034, 22345, 317394, 214926, 9399, 127409,
    197632, 113746, 27686, 197350, 9440, 31241, 76618, 52962, 257213, 203625, 101101, 51174,
    85891, 41498, 28826, 145813, 242134, 22854, 22682, 27840, 159018, 100922, 1163, 202455, 82226,
    10656, 109744, 66495, 170561, 65957, 83706, 265384, 14246, 147526, 200270, 202693, 204069,
    17097, 245595, 187719, 269336, 281083, 294595, 311490]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [37183, 7, 9098, 27463, 30943, 37554, 9149, 37306, 22345, 82034, 75654, 9399, 114058, 113746,
    50229, 164290, 188689, 35619, 964, 75552, 22682, 37312, 137193, 24262, 27840, 10656, 41498,
    28826, 114367, 232046, 197827, 114513, 243585, 188631, 164427, 98543, 202463, 56069, 82226,
    184663, 65638, 112257, 170561, 65957, 14246, 2744, 352712, 115237, 32031, 93158, 112694,
    94202, 3966, 121734, 220247, 52053, 28326, 86378, 325515, 275963, 204069, 192664, 17097,
    124598, 152472, 273889, 245595, 53698]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [35268, 75394, 27453, 257015, 102201, 52901, 37193, 63126, 9149, 67, 37306, 81, 75457, 75615,
    75578, 100622, 91391, 144238, 22812, 119864, 83521, 27931, 30015, 214811, 49486, 63232,
    202227, 75594, 222157, 163383, 75919, 31135, 75795, 136145, 114058, 27939, 229979, 109568,
    9467, 164290, 75654, 55012, 80321, 33850, 50229, 375, 55332, 312, 63561, 31141, 131641, 63618,
    22948, 196946, 83221, 160589, 134590, 56044, 55760, 188689, 119701, 188631, 56069, 112097,
    10093, 48394, 10254, 63578, 56211, 101423, 98543, 82369, 83194, 206982, 91619, 28765, 34464,
    111506, 54384, 76399, 35677, 230640, 214371, 302528, 1485, 89581, 64354, 35623, 86896, 964,
    84054, 171006, 146841, 190020, 100358, 119061, 51652, 55601, 41323, 82367, 231722, 202442,
    225015, 196383, 10316, 197690, 50995, 63910, 83402, 153731, 85861, 31388, 64147, 93532, 64870,
    80646, 65226, 56622, 127505, 112162, 65615, 63939, 81087, 275325, 1761, 43093, 76895, 114367,
    119107, 65638, 294849, 287112, 65827, 31899, 181654, 302591, 92236, 48672, 64995, 49951,
    285186, 42358, 38019, 65598, 99968, 84131, 25154, 236850, 144351, 144240, 2574, 120674, 91980,
    65402, 262155, 197827, 279744, 232030, 184225, 236013, 112206, 42368, 57963, 119144, 163576,
    106005, 77519, 67682, 247540, 145002, 226561, 31776, 243585, 88719, 154181, 43838, 165576,
    224086, 106240, 260916, 94215, 93981, 191713, 210875, 165665, 165681, 3966, 115321, 48601,
    101818, 211877, 92515, 225720, 77973, 236193, 207173, 82585, 12216, 181417, 241262, 101567,
    51760, 120990, 80673, 147793, 58040, 93046, 111676, 163586, 156189, 192280, 43280, 114513,
    101710, 88508, 186017, 153331, 235101, 32031, 177325, 128353, 78348, 101306, 102473, 15426,
    105449, 276396, 106202, 112722, 197894, 24593, 67860, 94202, 49699, 181777, 112736, 53162,
    93221, 166382, 207482, 101329, 119259, 206470, 4051, 243686, 118339, 68169, 87591, 86378,
    311098, 211693, 89030, 339816, 89043, 165042, 336164, 221620, 86463, 122797, 156520, 123265,
    290920, 207315, 207338, 185819, 66412, 207350, 51372, 81193, 98555, 28002, 241549, 66530,
    176478, 147098, 271296, 57810, 131186, 112212, 131986, 176824, 37364, 336479, 164036, 144522,
    205711, 98878, 112637, 13388, 110064, 80721, 138163, 122255, 110102, 112705, 87516, 83872,
    119171, 207471, 115279, 66940, 173869, 322994, 290699, 112868, 207290, 14827, 67001, 253324,
    238224, 87571, 138972, 303412, 211926, 209214, 87632, 93996, 226676, 106584, 28632, 28653,
    81516, 203450, 166973, 101373, 123188, 106597, 81001, 316792, 226957, 171673, 263496, 100074,
    224391, 276440, 77815, 181857, 293933, 2338, 258713, 152996, 144976, 302601, 81428, 102760,
    143240, 148001, 98736, 198000, 66950, 67025, 89084, 177454, 66385, 211852, 59138, 207541,
    285252, 243931, 333390, 291057, 100438, 99811, 216254, 15645, 300429, 69112, 69123, 207590,
    207606, 357703, 100111, 184712, 356584, 119622, 227180, 241736, 207651, 207692, 207699,
    177832, 350974, 107054, 186417, 207760, 36518, 78951, 207776, 211639, 99125, 240493, 201756,
    202287, 361939, 99141, 207823, 276577, 327617, 233249, 271377, 216499, 259087, 204182, 118559,
    259124, 87817, 227353, 198497, 210318, 198515, 306409, 287494, 107317, 343927, 116486, 182048,
    16395, 208025, 208042, 304148, 208051, 334439, 87861, 329917, 333827, 272603, 113215, 87888,
    118995, 333018, 70355, 360342, 208112, 94591, 227679, 257472, 208159, 336865, 116778, 251953,
    212274, 82791, 247758, 110694, 85774, 167610, 353385, 94748, 99212, 220561]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [118659, 208236, 247779, 208262, 99843, 328426, 117001, 309866, 99260, 44791, 184014, 327301,
    328329, 360749, 247888, 17236, 252447, 190668, 327184, 59315, 264082, 241391, 354858, 208297,
    208309, 362961, 247923, 71217, 300936, 247971, 6240, 208358, 44925, 291803, 6285, 123527,
    95322, 146141, 208389, 340392, 309243, 208441, 45059, 294263, 274827, 193384, 208479, 140313,
    6539, 249856, 208518, 210430, 157618, 306625, 273584, 302399, 280387, 17811, 289607, 358653,
    225404, 210520, 144044, 161481, 362334, 334495, 323707, 292098, 292151, 309483, 179293,
    338292, 155155, 33027, 72703, 96165, 334930, 249905, 18765, 234037, 349624, 124917, 254754,
    281995, 282468, 146556, 46343, 324833, 217921, 234097, 362945, 256767, 179582, 198976, 204906,
    352391, 130696, 346356, 345252, 72967, 96535, 330697, 199037, 213020, 264367, 313108, 8205,
    279459, 61222, 348834, 221011, 282203, 234208, 46550, 352608, 204979, 150671, 223121, 279544,
    264529, 96940, 282686, 150939, 275585, 305686, 125694, 134509, 344284, 280948, 264691, 292465,
    275741, 150970, 269357, 20036, 88080, 287154, 158756, 296051, 97234, 255166, 261169, 61799,
    206670, 305873, 88132, 61921, 300060, 208716, 62190, 352911, 319095, 110793, 246204, 200812,
    363914, 99450, 20664, 188263, 142195, 348450, 20793, 188308, 356240, 102080, 196055, 208841,
    119456, 208851, 50101, 281307, 208879, 142325, 264857, 318644, 335140, 86246, 362528, 250734,
    129198, 130939, 265044, 321367, 88234, 248542, 362654, 265100, 208953, 208988, 98036, 321942,
    117597, 113622, 119507, 221303, 322834, 297259, 209014, 269918, 299518, 221354, 325700,
    117757, 102510, 209046]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [82035, 63091, 54794, 29835, 82029, 22321, 34181, 22338, 34173, 37273, 127019, 37833, 27486,
    80192, 52718, 9184, 219437, 134807, 82070, 127054, 22571, 127092, 27686, 27708, 75630, 55070,
    75766, 40328, 31020, 52554, 28017, 82150, 55081, 127112, 9505, 63161, 63216, 86773, 100643,
    111534, 54931, 80415, 251505, 203528, 34213, 91541, 31439, 100837, 28052, 64496, 22548, 55224,
    50847, 120242, 51708, 87103, 203216, 88924, 37312, 242942, 137207, 55950, 64181, 83371, 83102,
    86260, 1117, 104446, 120532, 50932, 104956, 87360, 10045, 85376, 76288, 144745, 41229, 146762,
    246978, 102216, 318455, 82127, 88396, 77193, 114343, 203572, 41332, 314631, 55542, 89628,
    77357, 153182, 251752, 129867, 28135, 170516, 56190, 236606, 33689, 83757, 86987, 265357,
    251531, 83503, 103541, 102897, 65979, 87446, 115177, 68511, 265800, 55617, 119728, 56161,
    31450, 109970, 76147, 76492, 10620, 93498, 98789, 211298, 92646, 247303, 76588, 66570, 23777,
    28996, 166199, 316995, 282929, 65493, 112369, 43229, 318888, 283032, 98731, 33978, 39458,
    267569, 34581, 68528, 87533, 93867, 225045, 243394, 211414, 81593, 67534, 51031, 64729, 88945,
    311112, 105001, 80662, 65763, 83679, 76711, 173485, 242334, 57221, 103570, 114490, 147871,
    66694, 138096, 290882, 92330, 32322, 66844, 36323, 251803, 211075, 226621, 57411, 324456,
    203439, 154349, 87305, 112786, 105534, 78394, 209373, 39579, 134313, 219861, 119779, 77610,
    290974, 82659, 13821, 87653, 77739, 114928, 43726, 81569, 113905, 29384, 88582, 48978, 69353,
    94482, 349364, 294076, 148992, 178268, 279143, 350118, 100501, 355435, 233493, 268311, 6477,
    268920, 354521, 295911, 154943, 61310, 283862, 339985, 97212, 335075, 81996, 262885, 99462,
    240706, 197193, 210726, 256072, 299368]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [102354, 34149, 9099, 75477, 91503, 9117, 50730, 63254, 63142, 75514, 127166, 63375, 86275,
    55679, 33536, 104414, 63408, 439, 63450, 86832, 206029, 243317, 114333, 102525, 63462, 63535,
    55264, 64287, 56199, 28032, 92026, 131664, 38708, 76447, 64192, 857, 215191, 103421, 64399,
    64591, 64448, 86690, 65376, 65797, 175684, 234994, 235789, 78247, 306194, 66735, 14411,
    133758, 3778, 261926, 106390, 68227, 87347, 325504, 220395, 68899, 253642, 254632, 96380,
    239871]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [54768, 9099, 50730, 9117, 63142, 40842, 80237, 63254, 91503, 63375, 99546, 247038, 75514,
    83555, 114333, 80350, 439, 55167, 857, 243771, 243317, 235931, 102525, 98432, 63408, 55264,
    38708, 207093, 65797, 175684, 37212, 252292, 91644, 224306, 28032, 51113, 241170, 55679,
    103421, 54594, 64448, 92026, 232606, 38967, 234994, 156564, 78247, 306194, 14411, 133758,
    81445, 3778, 101750, 68602, 105505, 211625, 363725, 96079, 96380, 252146, 151010, 239871]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [102354, 29842, 34149, 9099, 75477, 50730, 63142, 40842, 75514, 63254, 261389, 127166, 172731,
    33536, 86275, 63450, 22537, 63408, 317394, 137630, 243317, 86832, 55679, 80813, 857, 92026,
    27525, 102525, 37212, 24262, 80774, 76447, 10050, 215191, 103421, 64591, 64448, 112257, 65797,
    78247, 306194, 248974, 14411, 68227, 111347, 87347, 220395, 68899, 95202, 345156, 254632,
    151010, 239871]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [29842, 9117, 40842, 164311, 37554, 86275, 75840, 172731, 31309, 80350, 9399, 27952, 134926,
    201544, 31670, 75552, 63450, 136201, 80774, 28179, 137630, 114333, 80251, 98432, 37212, 55679,
    196366, 54594, 82245, 41166, 243771, 224306, 24262, 103413, 10927, 112257, 272905, 197910,
    175684, 38967, 65957, 78247, 189019, 114426, 163103, 101750, 106390, 165764, 111347, 211625,
    358621, 363725, 297511, 344759, 136569]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [82035, 54794, 50684, 9117, 22321, 34181, 22338, 37554, 127019, 80192, 37833, 27486, 80350,
    40842, 22571, 134807, 80237, 30948, 27708, 75630, 63161, 219437, 82070, 219421, 75840, 55070,
    40328, 54975, 82150, 146648, 31020, 33639, 86773, 83102, 9505, 209084, 232, 54931, 98432,
    55081, 86260, 37244, 183159, 63871, 1336, 104956, 55679, 235931, 22960, 91541, 88396, 100933,
    55950, 40450, 88924, 64181, 54356, 50847, 55167, 214971, 181293, 109594, 64280, 104446, 51708,
    100867, 27952, 37212, 50880, 77166, 99619, 103413, 247038, 41229, 246978, 262658, 251505,
    129867, 37312, 31191, 82127, 100837, 252292, 91897, 10045, 109970, 56094, 34910, 99605,
    314631, 89628, 161624, 101584, 87442, 318455, 214424, 91644, 1117, 224306, 136201, 134926,
    86326, 50287, 89563, 87103, 83538, 56190, 196366, 41332, 85376, 211298, 77347, 103541, 114333,
    112369, 100826, 56161, 33687, 102216, 10620, 55542, 41166, 211753, 64713, 92646, 57724,
    131947, 23777, 101212, 318888, 66097, 87360, 109715, 98607, 23858, 119728, 136914, 76630,
    203572, 76147, 54594, 223538, 146777, 65040, 170440, 51738, 105001, 112257, 101164, 251531,
    57695, 98847, 83679, 197910, 82431, 66570, 175684, 11187, 241569, 83685, 166199, 251752,
    87458, 156564, 78247, 195426, 114426, 77022, 12625, 68511, 101734, 92361, 87523, 93867,
    105534, 165764, 51574, 52073, 38091, 92421, 93262, 94006, 327538, 114822, 211625, 81593,
    34416, 24262, 55987, 248900, 241170, 80813, 10927, 55369, 80610, 80662, 134216, 211050,
    171106, 12189, 170634, 87244, 115045, 306177, 189019, 222372, 101253, 76995, 114490, 147871,
    66694, 12653, 115146, 163103, 33972, 115177, 145890, 115237, 14529, 279836, 133758, 211075,
    93807, 324456, 203439, 101802, 58957, 243650, 105505, 106390, 78491, 105543, 89819, 106460,
    119787, 24729, 156376, 290974, 24135, 77633, 175620, 85490, 13821, 93267, 317287, 177147,
    106631, 77739, 43736, 113905, 88582, 43081, 115797, 340241, 94482, 358621, 328781, 329384,
    162853, 279143, 118608, 167677, 94902, 189597, 18661, 310156, 79596, 269076, 60895, 354499,
    354521, 61310, 158445, 202358, 96908, 97022, 182657, 125714, 141683, 152699, 151010, 194418,
    97212, 134548, 354187, 189771, 180209, 81988, 180231, 250632, 126168, 188061, 262885, 240706,
    197193, 74358, 110921, 119666, 74979, 316098, 299368, 360071, 229931]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [54768, 63091, 34173, 37273, 29835, 75766, 63375, 28017, 111534, 31439, 28032, 127112, 127092,
    52554, 158903, 41011, 127054, 99546, 91503, 100643, 50932, 28052, 76831, 101242, 75514, 9399,
    230664, 55190, 120242, 265800, 38708, 170516, 232606, 22548, 236167, 120532, 77193, 75900,
    64496, 91706, 83555, 76288, 146762, 28179, 86987, 65663, 65763, 234994, 290882, 243394, 94016,
    183917, 350118, 363725, 154943, 102489, 239871, 136871]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [9066]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63091, 40258, 29842, 34173, 29835, 75552, 235655, 164311, 33626, 86275, 75766, 111534, 170128,
    127092, 80260, 52554, 270203, 50932, 263230, 127054, 9399, 100643, 158903, 63444, 41011,
    170516, 83371, 146762, 209184, 283032, 48924, 33595, 236167, 120242, 127707, 91706, 86987,
    65763, 282929, 290999, 106018, 290882, 247570, 111347, 243394, 110314, 200983, 183917, 110352,
    69234, 44348, 178268, 116680, 211697, 350118, 85146, 344759]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [40258, 30935, 27471, 22276, 37183, 75552, 235655, 89266, 28097, 29888, 30977, 33626, 164311,
    9399, 170128, 158903, 41011, 51285, 23840, 225906, 137822, 243534, 106018, 48924, 100643,
    104149, 33595, 236167, 102399, 136897, 76831, 83555, 50964, 303387, 91833, 197795, 64773,
    114259, 290999, 176557, 66887, 42710, 111347, 200983, 12899, 110352, 358700, 178268, 116680,
    210659, 350118, 60431, 297103, 169691]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54794, 82029, 34181, 22378, 29842, 37554, 34173, 37833, 80192, 40842, 127064, 27708, 134807,
    9198, 22537, 40806, 83162, 164311, 75552, 100643, 257, 27521, 40330, 86275, 33626, 261608,
    76196, 9505, 34213, 153143, 80251, 9399, 86773, 80260, 129867, 37312, 172731, 9226, 85364,
    75644, 55150, 134606, 56161, 10730, 203216, 31309, 56190, 263230, 251505, 91537, 86289, 31439,
    27733, 80813, 236606, 109666, 114099, 83371, 27952, 318455, 86797, 37234, 144439, 88396, 1117,
    109970, 64332, 201544, 134926, 77193, 146777, 63450, 55617, 86832, 33689, 146762, 38203,
    87442, 302004, 24289, 50287, 104423, 64181, 202463, 258523, 57695, 147769, 251752, 321820,
    86326, 23257, 88924, 215191, 76492, 87141, 65232, 251531, 98847, 103541, 144184, 173485,
    320530, 104688, 210038, 243358, 51908, 68511, 132017, 37704, 186036, 144794, 42902, 24262,
    56687, 27993, 88959, 65040, 35891, 112257, 154248, 65712, 80891, 53306, 144148, 86398, 215687,
    322027, 11693, 316995, 86410, 118048, 87458, 112052, 226843, 92317, 33978, 43364, 39458,
    36323, 211075, 226621, 58440, 43534, 43541, 309533, 14757, 78394, 210121, 258866, 78643,
    243394, 152265, 81593, 57539, 159053, 104981, 92646, 295082, 211050, 87014, 236091, 78066,
    28917, 83660, 163313, 57761, 249076, 65819, 38967, 147128, 56590, 57919, 242334, 13210,
    176865, 184929, 163103, 33952, 14435, 209280, 90181, 205680, 225028, 90276, 78506, 134313,
    32458, 91128, 133771, 51574, 42747, 89819, 161793, 52073, 24729, 77633, 175626, 13813, 170889,
    290487, 133835, 262727, 67508, 43085, 94482, 275963, 358621, 116096, 272311, 16189, 359086,
    207890, 319367, 294076, 178268, 149062, 118608, 212260, 253944, 287645, 350118, 201068,
    355435, 59158, 217045, 291548, 210342, 6130, 71295, 267090, 266238, 345156, 124599, 18546,
    351406, 60764, 204886, 61168, 283862, 19741, 146343, 347603, 144676, 182657, 141683, 141740,
    151008, 323582, 49279, 279095, 224996, 180168, 73932, 351736, 333356, 327832, 260428, 318042,
    103351, 297511, 110921, 208902, 250187, 85146, 358071, 199989, 252256, 208995, 333535, 344759]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [82035, 9098, 75477, 37273, 127019, 102354, 27486, 22321, 127092, 75630, 172804, 55070, 28017,
    22571, 261389, 127054, 52554, 33536, 127166, 31020, 40450, 52718, 111534, 54931, 100837,
    41229, 203528, 76288, 48203, 91435, 50847, 76447, 87103, 64591, 63161, 82150, 86260, 164699,
    127560, 51708, 82348, 51031, 115177, 82070, 219437, 22548, 261778, 104446, 120532, 10045,
    28179, 86987, 65493, 315186, 11377, 283032, 232997, 34581, 68528, 276498, 225045, 144554,
    82127, 104956, 87360, 119728, 164724, 10050, 170516, 203572, 10927, 102216, 3233, 311112,
    261616, 282929, 200330, 78247, 318888, 306194, 248974, 14411, 352712, 92370, 115237, 87523,
    93867, 84246, 177502, 86102, 210858, 12673, 68113, 165764, 77610, 212559, 354521, 19008,
    97212, 210975, 210726]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [82035, 40258, 50684, 22338, 127019, 37273, 22321, 75630, 52718, 98432, 55070, 52554, 28017,
    209084, 80350, 75840, 235655, 64280, 40450, 63161, 100837, 219437, 31020, 41229, 111534,
    257047, 246978, 82070, 50847, 275235, 181293, 136201, 1336, 87103, 57644, 28052, 85891, 83593,
    51050, 115177, 219421, 54931, 214424, 224306, 104446, 10188, 55950, 54594, 211298, 241569,
    112369, 78247, 283032, 290974, 86260, 22548, 82199, 37212, 55167, 82127, 120242, 87360, 98607,
    119728, 10045, 203572, 162702, 83614, 314631, 10534, 105001, 265357, 64912, 231197, 78138,
    65957, 166199, 282929, 101212, 316756, 318888, 243534, 147871, 248974, 352712, 115237, 34581,
    87523, 105543, 119779, 317287, 77739, 86483, 5018, 115968, 279143, 187066, 212559, 189597,
    269124, 354521, 205832, 97212, 180209, 199311, 240706, 197193, 250121, 208887, 47829, 88240]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 37183, 82034, 30943, 27463, 27498, 37273, 102354, 75453, 9098, 111534, 27647, 91435, 22682,
    28017, 52554, 82348, 49872, 64587, 232516, 113746, 22548, 63501, 83300, 55742, 35700, 86987,
    209999, 50450, 30407, 265371, 232997, 34581, 9683, 82127, 164724, 85891, 10050, 54014, 170561,
    130447, 65957, 132261, 56494, 200330, 15271, 243534, 202596, 306194, 52585, 352712, 92370,
    115237, 43454, 43822, 276498, 86102, 134279, 200419, 110451, 209459, 273182, 167269, 198640,
    269124, 204934, 241449, 218344]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 37175, 82034, 22321, 30935, 27471, 40258, 50684, 9098, 75453, 200163, 50847, 27647, 51285,
    91076, 22682, 127166, 48366, 246948, 151949, 40450, 100867, 250461, 31353, 136201, 145527,
    82226, 165284, 50450, 265371, 248974, 235655, 113746, 83300, 88866, 109715, 23858, 85891,
    54006, 35700, 64644, 211298, 51420, 170561, 65957, 166199, 39491, 42545, 134279, 105543,
    110451, 238659, 107578, 363931, 17162, 331061, 269124, 218344]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [37175, 54794, 40258, 50684, 30935, 27471, 82019, 22321, 22338, 91372, 75453, 29842, 40842,
    80237, 134807, 37554, 63161, 27708, 29888, 27486, 75630, 153143, 75552, 219421, 30963, 55070,
    31020, 9539, 98432, 33626, 100643, 75745, 9505, 183159, 236167, 50847, 75840, 86275, 50243,
    37244, 181293, 37863, 235655, 172731, 63444, 37212, 55167, 214971, 50880, 100867, 9399, 33595,
    83300, 40450, 98607, 170128, 27952, 1434, 83538, 43215, 37312, 41011, 136201, 134926, 51285,
    50287, 85891, 127707, 109970, 85380, 41166, 136914, 56161, 56186, 76653, 10730, 82245, 262658,
    50323, 10534, 211298, 50339, 320530, 112191, 242830, 224306, 88866, 23858, 80813, 56094,
    201544, 223538, 197795, 209225, 53046, 112257, 197910, 112369, 87458, 51904, 122216, 135201,
    66887, 51574, 106460, 52073, 38095, 29274, 201590, 34032, 155984, 88582, 23840, 100826, 51050,
    252461, 80610, 226233, 105001, 164888, 88988, 92646, 206221, 165284, 57005, 166199, 156564,
    206436, 243534, 25560, 106018, 115146, 163101, 81414, 248974, 252909, 186036, 161681, 101279,
    114543, 243604, 247570, 191924, 211075, 175739, 166798, 115290, 105543, 258866, 68181, 156376,
    77633, 111347, 173295, 222059, 67218, 152265, 153020, 177147, 200983, 262727, 100088, 67534,
    115020, 43081, 209429, 358621, 116096, 329384, 107353, 349420, 178268, 116680, 238659, 210659,
    79026, 333857, 247725, 113958, 350118, 202846, 186545, 167677, 331061, 228024, 94902, 60439,
    18661, 96236, 310156, 79586, 60909, 198917, 61168, 154961, 202358, 125714, 234246, 152699,
    353610, 110783, 199311, 197193, 251471, 328987, 119666, 199664, 250187, 252256, 246760,
    182977]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [82035, 22378, 34173, 127019, 80350, 37833, 9226, 246948, 34181, 155097, 263230, 251505, 54975,
    91541, 88396, 1336, 87103, 87442, 318455, 64181, 80251, 86773, 76196, 86797, 1117, 99605,
    41229, 31353, 246978, 10652, 88959, 114214, 251752, 121999, 104149, 86260, 31191, 82127,
    77166, 88924, 241170, 10045, 203572, 146777, 241569, 115237, 14529, 119779, 24135, 177419,
    114822, 77739, 5018, 94482, 115968, 96090, 354521, 150924, 144676, 182657, 141683, 240706,
    74358]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [82035, 127019, 63143, 80350, 37833, 246948, 89266, 83153, 200163, 91537, 63871, 88396, 251505,
    54975, 10835, 318455, 109594, 50964, 64644, 91833, 31191, 1336, 241170, 64181, 99605, 10928,
    41229, 31353, 246978, 10648, 251752, 121999, 105534, 169984, 1117, 104396, 76630, 35700,
    146777, 64713, 114214, 51738, 93556, 82431, 89677, 67660, 101734, 115237, 128320, 67068,
    119779, 24135, 114822, 243736, 211625, 43736, 94482, 358700, 115968, 234085, 354521, 96908,
    150924, 182657, 108629]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9098, 22376, 34173, 37833, 9226, 246948, 34213, 263230, 63469, 155097, 200163, 22682, 251505,
    225901, 86797, 91537, 88396, 101243, 318455, 309304, 64644, 76196, 64181, 41229, 31353,
    265371, 121999, 37704, 109559, 104149, 151949, 1117, 1014, 88924, 1294, 54006, 23948, 35700,
    10652, 170561, 12348, 3507, 66590, 224107, 243736, 67508, 163668, 300670, 263892, 223048,
    344173, 196521, 108629, 263146]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [9098, 22376, 80350, 63143, 63189, 31033, 104161, 262242, 109525, 200163, 225901, 129380, 22682,
    251505, 246948, 34739, 31191, 88396, 54975, 151949, 1014, 23948, 38324, 276146, 109594, 51311,
    54006, 10681, 50964, 10928, 41229, 31353, 64644, 91833, 241569, 121999, 98462, 109559, 297,
    76196, 23371, 23257, 850, 99605, 10652, 93556, 12348, 105331, 138564, 38045, 224107, 119767,
    147400, 24135, 32541, 243736, 93384, 165896, 115968, 223048, 337330, 282707, 301366, 196521,
    108629, 230618]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7, 82029, 37195, 9082, 27471, 80192, 30943, 9098, 22345, 27498, 9149, 34173, 102354, 127019,
    29852, 22376, 129867, 40330, 202227, 129403, 9226, 9238, 34230, 33850, 34799, 27631, 75919,
    230849, 9547, 28031, 229979, 214888, 63280, 27647, 34880, 34847, 27939, 31184, 196946, 203561,
    31141, 197601, 31241, 33609, 55224, 31439, 34442, 241997, 164427, 86797, 111847, 270114,
    22932, 22960, 275265, 170096, 103782, 145497, 82127, 34248, 63661, 203230, 56679, 173187,
    10050, 111912, 114099, 170300, 35613, 82226, 88684, 144452, 203583, 89311, 137333, 206936,
    175575, 173079, 51654, 80393, 37894, 89122, 38203, 127470, 818, 109744, 120220, 203625,
    206029, 776, 1163, 86832, 51174, 315090, 131768, 54006, 109715, 202455, 127707, 10656, 48336,
    203609, 23410, 964, 41226, 120433, 100868, 144148, 12255, 211795, 171161, 288943, 76913,
    258193, 203637, 144240, 288957, 196621, 144906, 247119, 36163, 36183, 1931, 41651, 57758,
    173208, 31903, 147128, 130447, 25274, 34346, 35717, 28826, 203658, 215281, 3341, 24367,
    170584, 170635, 153312, 101531, 25215, 28480, 173394, 2574, 65400, 186135, 153760, 145843,
    170414, 238286, 23955, 164877, 11539, 170561, 340404, 146896, 101518, 42105, 144351, 137478,
    190120, 121380, 29002, 146976, 144297, 152920, 265384, 200270, 357026, 43822, 14620, 93790,
    215986, 25640, 54475, 307490, 128429, 25659, 224107, 225028, 206637, 122372, 283092, 265318,
    42902, 32099, 29396, 127952, 203855, 118924, 238020, 262260, 57741, 203868, 56920, 34544,
    144499, 39350, 250315, 103577, 66667, 13178, 90163, 85463, 36273, 33978, 43353, 13404, 209280,
    203418, 39491, 122255, 144026, 240407, 14588, 93140, 148288, 110120, 67720, 57346, 144794,
    32047, 203161, 67862, 67944, 25675, 90276, 210213, 15456, 3951, 202693, 12673, 66167, 287287,
    4051, 118356, 13727, 136313, 200796, 24729, 122562, 170811, 203708, 48892, 42892, 13885,
    101389, 42916, 111630, 190359, 105780, 24146, 29337, 202732, 24970, 77842, 100007, 39754,
    224482, 153641, 25968, 28858, 262155, 14246, 25560, 13210, 13224, 101661, 36260, 14383,
    210688, 58244, 93768, 184260, 101329, 131448, 28619, 28326, 127892, 3067, 78561, 198331,
    32050, 36422, 89855, 32522, 34406, 67348, 285229, 189954, 25935, 12892, 52633, 204012, 330927,
    202752, 190417, 139338, 273086, 116025, 330404, 15942, 204069, 204089, 233205, 244200, 148621,
    357943, 204163, 204182, 167134, 44139, 204207, 207868, 253735, 69947, 209492, 259232, 148845,
    154617, 204252, 363939, 204266, 207985, 94590, 287645, 36604, 332402, 320833, 16923, 272631,
    157169, 204342, 161180, 37785, 281520, 363064, 162054, 212312, 162078, 29455, 94845, 315469,
    312203, 17097, 323473, 331327, 5889, 202860, 256555, 32841, 352221, 204394, 319985, 140074,
    204409, 355733, 32898, 183395, 34622, 162948, 155413, 307809, 299754, 266477, 204479, 204495,
    71352, 270577, 59707, 254304, 45116, 149686, 149700, 240631, 193384, 187066, 360568, 304302,
    140265, 140303, 17521, 143605, 26327, 45244, 26354, 261678, 36727, 323645, 204592, 270176,
    307908, 328462, 289562, 193620, 276905, 172008, 45561, 7057, 153383, 363565, 71853, 239085,
    231520, 71902, 7191, 86572, 172044, 124056, 346026, 204659, 45706, 343217, 204700, 331585,
    333096, 337607, 144640, 343003, 72247, 145424, 158003, 351087, 204741, 26614, 304381, 18280,
    204768, 236418, 204794, 46266, 174664, 124598, 268803, 145443, 248190, 152472, 33027, 124801,
    204819, 283635, 198892, 273889, 141020, 124837, 268937, 150492, 293423, 204838]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [204876, 204886, 347400, 205816, 245595, 201895, 39905, 204906, 269191, 204918, 204934, 260059,
    345646, 73043, 19008, 333367, 39951, 306758, 19146, 310801, 363311, 35189, 199170, 204979,
    37488, 46640, 19331, 213050, 125313, 362414, 315055, 283862, 205104, 79751, 205125, 97076,
    125781, 180030, 134512, 19961, 150985, 205193, 141683, 33158, 155049, 97244, 141751, 298978,
    73624, 361182, 145348, 205269, 175038]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [82034, 75404, 90904, 75477, 34149, 34181, 37273, 48203, 203528, 27686, 22854, 91435, 85298,
    232001, 91476, 54564, 201, 113746, 145404, 83316, 86275, 111534, 55028, 38304, 33740, 118880,
    52542, 34206, 232516, 27935, 55048, 63616, 206048, 137212, 31258, 85891, 103429, 83194, 64324,
    183022, 9711, 214926, 9836, 127409, 84079, 104556, 31604, 49872, 143101, 33632, 86773, 9440,
    159018, 31465, 31327, 31107, 172731, 261778, 164395, 55204, 63875, 31334, 64192, 257213,
    10774, 143187, 88723, 51113, 27840, 10017, 64378, 64297, 249213, 80749, 98518, 171006, 31308,
    23041, 56160, 64527, 10093, 83389, 243052, 64063, 265268, 215191, 206079, 87166, 75880,
    101101, 30150, 55742, 120423, 28739, 56044, 23600, 164641, 164482, 197632, 64591, 165160,
    32210, 117970, 24395, 271121, 132261, 15417, 32067, 113003, 48960, 34270, 215102, 1508, 80812,
    31828, 35891, 65663, 332942, 2316, 160635, 83784, 120949, 48525, 219812, 28528, 145813, 65979,
    137797, 92236, 32294, 122121, 67666, 306194, 31780, 232999, 192331, 4567, 311076, 34581,
    223680, 86110, 106291, 152160, 36089, 42611, 156257, 32505, 170850, 138793, 112946, 13995,
    39683, 14172, 105895, 30063, 35734, 114366, 161064, 144175, 65840, 286888, 30407, 65943,
    103563, 92193, 279744, 232793, 147526, 286871, 67708, 152938, 230056, 115140, 15369, 101278,
    147962, 235805, 4544, 176939, 122310, 122330, 138192, 94215, 43554, 202542, 148092, 36407,
    122387, 13609, 29192, 81465, 118392, 118938, 14940, 122728, 68334, 160690, 28688, 14154,
    25057, 302504, 207736, 111221, 358832, 244129, 339851, 206652, 339214, 261001, 336832, 278753,
    259225, 334790, 110661, 247758, 167742, 32800, 272686, 17147, 232217, 26274, 95182, 348491,
    140136, 90758, 289125, 241613, 268295, 210407, 149757, 153024, 45393, 225313, 26394, 210473,
    18004, 278792, 189528, 356203, 289685, 7631, 217790, 212809, 7838, 96125, 268920, 7947,
    256767, 345252, 96481, 363247, 206278, 46989, 269336, 191012, 125955, 141803, 20211, 27087]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [75450, 63126, 80345, 82150, 27590, 214701, 89221, 91470, 40919, 85351, 30997, 50213, 91683,
    100788, 64246, 89357, 120470, 80506, 91454, 317394, 51143, 176792, 83795, 246948, 52554,
    146719, 321815, 146369, 85521, 63450, 9978, 91555, 214963, 1547, 145514, 105019, 135079,
    137721, 51992, 106335, 32604, 222173, 261773, 55150, 160491, 54535, 99698, 76447, 86704,
    66495, 103837, 152902, 147189, 83706, 132281, 87428, 77519, 210638, 138528, 32356, 242370,
    119199, 326530, 89808, 177070, 87591, 52112, 24799, 139417, 279991, 244283, 148757, 44174,
    212140, 333418, 311854, 193278, 44895, 341547, 348415, 217333, 245154, 60834, 72934]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [75450, 27486, 27590, 82150, 214701, 40806, 22779, 91470, 52554, 91683, 50213, 163396, 37580,
    100790, 38547, 317394, 120470, 80506, 49622, 118033, 91454, 103388, 9399, 91555, 48275, 63450,
    146719, 214971, 99698, 85919, 252706, 304932, 37920, 77519, 300644, 110156, 106335, 177070,
    87591, 52112, 22682, 1547, 76447, 219569, 66495, 131526, 152902, 147189, 36204, 83706, 87428,
    66710, 32358, 203806, 242370, 119199, 191713, 68113, 154377, 89808, 14040, 244283, 212140,
    192877, 211560, 36585, 333418, 311854, 315521, 45183, 341547, 217333, 245154, 347491, 201365,
    292465, 130824, 205845, 34093, 294595]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [230802, 75450, 63126, 22394, 82150, 27590, 214701, 40919, 85351, 35298, 63265, 143033, 30997,
    64246, 120470, 22999, 317394, 37580, 91931, 89357, 120193, 38547, 170607, 176792, 9399, 85521,
    146719, 9978, 261773, 146369, 219671, 86704, 105019, 137721, 152007, 138825, 32604, 22682,
    143017, 246948, 222173, 131587, 160491, 54535, 28779, 131618, 103827, 152902, 147189, 36204,
    13409, 210638, 138528, 32358, 119199, 326530, 68113, 89808, 93266, 14040, 139417, 279991,
    259189, 184754, 192877, 350376, 211560, 36585, 333418, 193278, 44895, 348415, 270698, 60078,
    206262, 61086, 190971, 130824, 33205]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [230802, 22394, 27590, 40806, 40919, 91456, 37580, 215024, 63265, 9399, 317394, 163396, 30997,
    9978, 91683, 100790, 27993, 91454, 120470, 38547, 170607, 63399, 64210, 120193, 246948,
    160491, 219671, 92646, 105019, 38169, 11616, 138825, 325515, 14040, 32604, 22682, 75644,
    48275, 131587, 146369, 1547, 24289, 32192, 28779, 226244, 164888, 258097, 11200, 36204, 52578,
    51945, 13409, 210638, 203806, 242370, 191713, 13653, 68113, 220247, 93266, 105828, 279991,
    192877, 211560, 26236, 193278, 44895, 45183, 348415, 206262, 347491, 190971, 205845, 33205]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [37183, 82034, 35268, 75404, 34181, 37833, 27698, 37273, 27686, 91456, 91440, 375, 91435, 35346,
    33740, 55048, 31103, 63618, 113746, 86275, 63450, 137193, 215024, 206048, 118880, 63399,
    49872, 232516, 22485, 172731, 55028, 214926, 37580, 56160, 38547, 214371, 206083, 103388,
    9399, 188689, 28765, 55742, 24289, 219569, 257213, 92236, 33632, 75644, 159018, 37626, 64210,
    50421, 98773, 92197, 132261, 85861, 34270, 85891, 104556, 32210, 154248, 137761, 10005, 51113,
    171006, 120423, 23257, 215102, 11126, 35891, 35734, 164888, 2316, 134238, 219812, 28536,
    152007, 36204, 37920, 56520, 31776, 232999, 105449, 88759, 106291, 42611, 48960, 56044,
    137663, 92646, 173364, 98823, 237286, 11200, 65957, 65979, 24030, 306194, 137842, 51908,
    51945, 235805, 176939, 243383, 242370, 311076, 110156, 34581, 112694, 143240, 122330, 12663,
    93911, 42545, 43541, 86102, 94215, 191713, 41845, 119259, 13653, 220247, 290699, 24704,
    170465, 303821, 106533, 118392, 32065, 290990, 118408, 93404, 39683, 325515, 14040, 105852,
    198399, 307654, 204033, 278753, 192779, 167159, 69991, 167184, 192877, 32736, 198640, 227496,
    216916, 139795, 94779, 99260, 200494, 268920, 245499, 349252, 345252, 201429, 201365, 33061,
    96685, 133028, 234239, 275585, 288462, 205845, 34093]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [34149, 257015, 90904, 48203, 75477, 153143, 91472, 251505, 27935, 34213, 201, 22779, 137212,
    77193, 145404, 111534, 31258, 117831, 312, 52554, 101101, 30150, 31334, 64192, 197632, 131139,
    80506, 9281, 10017, 1508, 10093, 83389, 64591, 231722, 10774, 49622, 145813, 4567, 86773,
    52543, 27840, 55617, 82367, 164641, 236606, 64378, 64063, 114366, 65663, 11521, 42043, 117970,
    232793, 131526, 147189, 147006, 147526, 67666, 77519, 66710, 230056, 242134, 192331, 24593,
    93930, 43554, 154377, 87591, 146033, 170860, 122728, 105895, 207736, 336832, 148649, 212140,
    186520, 26236, 311854, 7947, 260193, 27087]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [257015, 27453, 67, 48203, 75457, 37306, 224846, 37554, 153143, 251505, 88723, 111534, 119912,
    52554, 50229, 75552, 34213, 27952, 119701, 83221, 55816, 35700, 52543, 24262, 77193, 64192,
    86773, 312, 242679, 55617, 82367, 145527, 10093, 64587, 231722, 184663, 112257, 11521, 232793,
    145813, 31309, 98543, 89581, 236606, 64378, 64063, 209999, 207036, 65663, 51447, 30407,
    131528, 77519, 66710, 114527, 181748, 112736, 93930, 165655, 3966, 68111, 87591, 146033,
    170860, 148649, 273182, 16395, 186520, 259325, 293676, 269124, 205961, 96850, 292465, 333126,
    27087]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [85298, 48203, 27590, 63265, 9281, 27935, 22394, 201, 111534, 40919, 120013, 119912, 50900,
    83194, 31075, 317394, 137212, 75553, 145404, 100782, 52542, 23013, 134844, 31802, 31334,
    109543, 31262, 10017, 219671, 76295, 155517, 10774, 232793, 88723, 9711, 64693, 28739, 1508,
    145527, 32192, 64297, 64587, 38536, 49620, 184663, 145813, 4567, 200444, 113003, 10245, 31309,
    23041, 55816, 30063, 164641, 64378, 83389, 64063, 114366, 112257, 11521, 332942, 91979, 67666,
    13409, 192331, 122310, 122983, 112736, 122387, 170850, 138825, 235848, 28688, 105895, 302504,
    207736, 111221, 336832, 272686, 26236, 158200, 60639, 96850, 46989, 206672, 27087]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [67, 75453, 37306, 54802, 9281, 22394, 27935, 224846, 153143, 251505, 31075, 50231, 119912,
    23113, 850, 162339, 77193, 312, 120013, 76295, 64657, 10505, 109543, 242679, 9683, 145527,
    83389, 23948, 31353, 112257, 9711, 31258, 24262, 82367, 236606, 64378, 809, 155517, 184663,
    114366, 30107, 3507, 197957, 4567, 200444, 30310, 113061, 30150, 10245, 89581, 64063, 36157,
    51447, 131526, 337515, 114481, 66710, 2757, 106144, 112736, 93931, 152160, 3966, 68111,
    253240, 48853, 209214, 122728, 28688, 111221, 353028, 201788, 44175, 259325, 283693, 269124,
    338903, 46567, 96850, 151095]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [75404, 230802, 90904, 34181, 22394, 27590, 9212, 85298, 185, 48203, 104161, 35298, 9363, 201,
    40919, 22854, 27686, 129380, 31103, 54564, 38304, 63265, 31075, 232516, 254, 33740, 55048,
    9978, 22682, 27935, 63616, 164435, 137212, 10245, 9399, 52542, 317394, 225901, 55204, 246948,
    23013, 9845, 37580, 85891, 104556, 30997, 33632, 131587, 10096, 23339, 146369, 27840, 63828,
    31604, 143101, 31327, 9440, 214926, 214999, 63875, 23041, 91068, 31465, 183022, 131682, 9711,
    197616, 80749, 34270, 10017, 23840, 113800, 56160, 249213, 120470, 120193, 38547, 131618,
    31308, 23235, 84079, 31334, 91931, 23948, 34499, 38536, 143187, 75880, 127409, 28739, 1508,
    10889, 219671, 243052, 10572, 28779, 164568, 10774, 284397, 11589, 25196, 143017, 171006,
    1420, 11109, 32192, 265268, 28168, 165160, 32210, 93604, 65918, 152007, 31780, 93266, 68861,
    23091, 55816, 215102, 83389, 83353, 23168, 64587, 28804, 226244, 114366, 332942, 2316, 160635,
    271121, 1874, 162671, 11616, 43132, 48525, 103563, 219812, 28536, 36204, 137842, 145890,
    15369, 215789, 186036, 13409, 43543, 86110, 36407, 13670, 13766, 32485, 123066, 92468, 138825,
    39683, 325515, 14040, 235848, 31135, 28159, 10217, 236609, 155517, 12054, 155223, 11521,
    247283, 258097, 13013, 24395, 120646, 267422, 286888, 11200, 144179, 3476, 232793, 145813,
    102951, 15244, 144522, 32294, 205711, 35407, 52578, 101278, 210638, 4544, 176939, 4567,
    122310, 122330, 138192, 132429, 112736, 42559, 191713, 13574, 36089, 122387, 13609, 13653,
    220247, 14827, 24712, 106539, 81465, 12762, 32505, 32067, 186065, 24837, 238258, 123291,
    68334, 13995, 67495, 32604, 105852, 160690, 28688, 14154, 207736, 34057, 198399, 111221,
    358832, 339851, 206652, 16064, 279991, 278052, 336832, 116315, 32736, 211560, 154674, 336856,
    36585, 355029, 299435, 298062, 17001, 32804, 272686, 26236, 32890, 299676, 26278, 193278,
    294178, 44895, 90758, 45036, 289125, 45183, 71530, 153024, 287837, 45357, 348415, 143649,
    230221, 210473, 45602, 259762, 7631, 217790, 158142, 7838, 158204, 96125, 268920, 206262,
    347491, 249938, 324704, 286164, 345252, 282151, 96685, 96850, 285073, 343453, 296014, 206278,
    190971, 50059, 144676, 234270, 125955, 33205, 27087, 73802]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [75477, 82034, 37273, 34149, 86275, 214701, 33536, 83316, 232001, 403, 225995, 215024, 64324,
    91435, 22999, 22728, 31107, 222173, 160491, 89357, 206079, 54535, 1036, 49872, 40350, 144175,
    143033, 261778, 164395, 63847, 10093, 64063, 197632, 271270, 103827, 137721, 232999, 14076,
    114986, 24228, 91476, 85521, 261773, 98516, 55742, 76349, 164641, 64378, 64297, 65663, 161064,
    91029, 81276, 30407, 286871, 198216, 67708, 176917, 32358, 326530, 106291, 89808, 105828,
    105895, 302504, 139417, 261001, 192877, 350376, 26394, 236705, 278792, 254573, 7947, 353948,
    351559]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37183, 75412, 34149, 82034, 86275, 37273, 215024, 120013, 83316, 172731, 206079, 111876, 850,
    49872, 91435, 51085, 64063, 49620, 92193, 14076, 54535, 164641, 64378, 64297, 64210, 271270,
    35734, 112259, 261714, 65840, 81276, 67666, 232999, 106291, 148092, 49752, 261001, 184754,
    256767, 353948, 205845]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [75412, 80, 34149, 33536, 83316, 127064, 232001, 54991, 215024, 403, 225995, 9915, 120013,
    22999, 10505, 63378, 31107, 285117, 9865, 850, 22728, 154016, 222173, 261773, 263182, 160491,
    23598, 40350, 10742, 2545, 143033, 164395, 54535, 24289, 41388, 63847, 10093, 83457, 144175,
    270280, 121052, 326530, 14076, 53520, 24228, 246926, 85521, 98516, 1036, 51121, 37614, 76349,
    38604, 164641, 10995, 64210, 271270, 49665, 221534, 164888, 206418, 131904, 261714, 32275,
    286871, 232999, 32358, 42566, 306231, 105828, 236705, 254573, 359546, 271900, 353948, 245816,
    358868, 187867]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [37183, 75412, 54802, 82034, 37273, 215024, 120013, 50900, 52728, 41388, 10970, 10505, 119912,
    111876, 22999, 63378, 850, 89141, 51085, 10995, 114986, 225995, 54535, 197357, 24289, 76349,
    10236, 64210, 49620, 271270, 221534, 164888, 206418, 261714, 42169, 65840, 81276, 58798,
    14076, 53520, 356446, 359546, 293374, 213003, 358868, 187867]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [37183, 75412, 82034, 35268, 54802, 9157, 37273, 22394, 27590, 9212, 40921, 27686, 27935,
    225995, 31103, 55048, 120013, 75553, 31075, 63399, 23113, 215024, 146369, 100782, 50900,
    317394, 31262, 109543, 119912, 37580, 49872, 38547, 9399, 37244, 197616, 31604, 850, 48320,
    111876, 809, 219671, 246948, 10572, 10774, 10505, 197357, 37626, 64657, 49620, 51085, 24289,
    10245, 113800, 23041, 28739, 64210, 155517, 89141, 29039, 55816, 85891, 188689, 64306, 23948,
    32210, 114366, 154296, 152007, 30240, 9683, 10005, 28714, 34270, 30063, 83389, 81101, 184663,
    164888, 332942, 173364, 11564, 197849, 28536, 36204, 197865, 24030, 4567, 93266, 35029,
    106740, 235848, 31802, 51113, 84079, 236609, 92514, 35891, 35734, 272820, 237286, 65957,
    102897, 15244, 25533, 337515, 147528, 205711, 114481, 137842, 51908, 31776, 58273, 122258,
    106144, 112696, 138192, 36380, 112736, 88759, 135278, 198000, 42545, 51554, 36407, 42611,
    41845, 326558, 24837, 257389, 32556, 238258, 200444, 25898, 138825, 14040, 153972, 207370,
    28688, 48988, 111221, 339851, 237381, 203270, 275172, 210955, 278052, 346823, 44186, 192779,
    111403, 17001, 272686, 94865, 26236, 356446, 310097, 245416, 96125, 194081, 283693, 60639,
    349252, 214403, 213003, 249980, 361569, 7998, 202949, 269124, 304545, 338903, 286164, 284945,
    33061, 96685, 205833, 46567, 33102, 289987, 96850, 264638, 303102, 312535, 229200, 205845,
    187867, 151095, 73754, 27087, 73802]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [75404, 37833, 34181, 85298, 48203, 35298, 63616, 137212, 55742, 219569, 23013, 28765, 206079,
    38536, 33632, 10021, 215102, 104556, 92646, 2316, 92193, 219812, 232793, 132261, 203806,
    22854, 63378, 33740, 206048, 118880, 52542, 171006, 31334, 145527, 91979, 145813, 65979,
    51945, 232999, 4544, 176939, 242370, 122310, 215870, 86110, 335488, 122387, 119259, 14172,
    198399, 358832, 5231, 44175, 32804, 94779, 268074, 140966, 268920, 345252, 133028, 343455,
    296014, 162464]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [37306, 37833, 75453, 67, 224846, 242830, 153143, 63618, 91456, 152848, 63182, 100724, 29917,
    50231, 55742, 10995, 31353, 52728, 98541, 145527, 197957, 91440, 23257, 104556, 89581, 28765,
    92646, 30107, 132261, 106138, 63378, 188631, 171006, 76653, 11126, 2316, 51447, 65979, 235685,
    147186, 51945, 176939, 242370, 171649, 30310, 198399, 5231, 353028, 312096, 85756, 44175,
    149234, 94779, 363630, 268074, 201429, 201365, 133028, 296014, 144676]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [9129, 35298, 48203, 63618, 63182, 29917, 75734, 10995, 38536, 23531, 52728, 76349, 10970,
    143017, 33632, 164435, 23013, 55969, 28179, 30107, 22854, 63378, 10021, 175469, 10236, 104556,
    219982, 2316, 103563, 203806, 258792, 52542, 27840, 10204, 10851, 31334, 91979, 183569,
    147186, 137758, 132281, 13193, 13247, 35407, 52578, 210638, 4544, 58798, 122310, 215870, 3893,
    86110, 119259, 14076, 300269, 30310, 34057, 198399, 5231, 353028, 116315, 32804, 363630,
    36695, 293390, 345252, 133028, 36848, 343453, 162464, 358868]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [22304, 9129, 37306, 37833, 75453, 67, 224846, 48203, 40842, 22924, 153143, 63182, 33558, 38536,
    23531, 29917, 50231, 52728, 31353, 10970, 52542, 55969, 98541, 89581, 145527, 258792, 172731,
    188631, 28765, 51447, 30111, 42182, 147186, 51945, 106103, 119135, 242370, 122310, 211826,
    221620, 121899, 30310, 5231, 353028, 279360, 363630, 268074, 36848]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [37183, 82019, 37193, 35268, 27471, 30935, 40258, 82034, 75453, 37833, 37273, 37554, 67, 37306,
    29852, 22376, 100643, 27698, 27931, 75594, 153143, 224846, 242830, 63346, 63399, 242679, 391,
    22485, 34747, 86275, 50231, 75644, 80260, 9399, 76196, 37255, 172731, 120013, 34442, 181293,
    134872, 318455, 196946, 50876, 9683, 152848, 151949, 63693, 88396, 137182, 225901, 37580,
    215024, 48298, 41011, 100228, 37884, 302004, 188631, 37244, 197616, 51654, 37626, 1294, 98543,
    127484, 38203, 131768, 23257, 85891, 89581, 206304, 76295, 191335, 258177, 31388, 35695,
    64607, 134926, 203230, 31309, 114099, 104298, 28739, 250461, 89432, 50297, 23948, 51050,
    64644, 109715, 28765, 145527, 10730, 170300, 202455, 1163, 81046, 54006, 49872, 35700, 190020,
    184861, 197690, 850, 51317, 52965, 197705, 56622, 285186, 42341, 48565, 252721, 316756,
    183885, 222295, 104981, 80642, 197724, 184663, 2258, 48672, 25355, 314815, 197747, 38019,
    143307, 51900, 87458, 307479, 88975, 35717, 173364, 314642, 322027, 65400, 50450, 49930,
    197849, 40437, 147330, 197765, 205667, 112191, 109811, 36215, 122004, 197878, 214036, 197776,
    80610, 98773, 93556, 51212, 51420, 36157, 65827, 197814, 30107, 65957, 151995, 197957, 223409,
    197865, 53382, 101063, 243358, 132301, 39491, 110102, 87498, 144794, 112694, 118280, 144531,
    57436, 48730, 52613, 106214, 112736, 41798, 152160, 166862, 15456, 57513, 87636, 67218,
    106740, 85995, 156552, 272820, 185484, 38967, 154296, 235685, 30240, 114240, 156570, 203738,
    242334, 14288, 92317, 81402, 200231, 250920, 241341, 286904, 184929, 163101, 39458, 200270,
    215794, 155330, 210090, 357026, 242370, 67759, 106144, 185752, 110156, 226596, 87516, 83886,
    200274, 197892, 50467, 205680, 106261, 42545, 43541, 165655, 319953, 283092, 39546, 253240,
    32462, 290699, 198019, 238226, 41903, 106533, 231835, 156420, 32065, 30275, 34406, 123207,
    257389, 66340, 238258, 100074, 3096, 53251, 14040, 148232, 100080, 315151, 210144, 115610,
    52633, 48960, 30310, 197795, 151970, 198165, 37366, 243534, 101651, 98878, 198202, 289248,
    85635, 13349, 43280, 42487, 181748, 66140, 198000, 211877, 134279, 43628, 258866, 138972,
    24704, 198329, 82658, 171553, 101389, 290487, 262727, 100007, 207370, 48992, 14185, 323432,
    110451, 198380, 198399, 111221, 330942, 346725, 177927, 275963, 307654, 361939, 342830,
    110491, 359727, 220414, 339218, 221876, 116143, 272311, 359086, 212096, 204193, 269969,
    224114, 346823, 85756, 257698, 198515, 192779, 330440, 198538, 16235, 309778, 198582, 331838,
    273182, 16395, 167269, 319367, 159992, 334439, 334736, 244418, 334642, 198640, 110637, 107485,
    257172, 70301, 319421, 208088, 225958, 210659, 174231, 198716, 350118, 291393, 110694, 348000,
    313432, 363706, 149380, 139949, 315469, 94882, 190591, 52881, 228024, 32841, 352221, 304429,
    150360, 206041, 195867, 350882, 18661, 223048, 282439, 349252, 198917, 198944, 269124, 269160,
    344327, 347297, 201435, 199007, 35172, 199050, 205961, 172204, 168655, 314219, 19230, 19242,
    199158, 199184, 221028, 46654, 267146, 19352, 19741, 96932, 19756, 272062, 30741, 49192,
    47034, 305865, 190983, 324767, 145311, 187701, 49215, 351254, 97076, 275741, 19961, 36889,
    205193, 239603, 218344, 229200, 234246, 338400, 304609, 221199, 315932, 47334, 199221, 199260,
    229357, 196521, 199289, 107892, 110783, 239654, 62216, 199311, 110793, 326923, 107954, 188088,
    230953, 108091, 180407, 199452, 188263, 200667, 358921, 213388, 348450, 108314, 250121,
    251471, 342072]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [199516, 199525, 199539, 74372, 274737, 199562, 287055, 199574, 199593, 62575, 289112, 50101,
    47495, 196065, 206148, 88164, 301890, 199664, 142349, 113999, 50117, 318146, 52405, 234722,
    142461, 344724, 199820, 117527, 199882, 199894, 234747, 109029, 113540, 361710, 199913,
    316081, 200028, 246733, 29714, 327106, 200037, 88303, 29756, 151781, 200092, 117621, 200118,
    80145, 142945, 80171, 88351, 200138, 102182]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 9098, 80192, 27453, 75457, 34173, 40330, 9149, 127166, 100724, 100676, 52543, 114058, 83162,
    261608, 22924, 111543, 63450, 22682, 229979, 63501, 63618, 22932, 55332, 55012, 34799, 964,
    230849, 75552, 27939, 27952, 86797, 200163, 80813, 747, 83371, 219691, 312, 27647, 82348,
    86832, 24262, 10005, 88924, 31353, 154248, 85364, 214888, 88866, 56679, 31482, 164513, 112257,
    87141, 190120, 1014, 55617, 82226, 76653, 118028, 3507, 92236, 160589, 86326, 24289, 35613,
    50287, 88931, 42022, 232664, 188868, 88988, 105008, 11564, 237286, 120674, 65819, 120990,
    131528, 137788, 114527, 51908, 235805, 29167, 93931, 119259, 42916, 10093, 65028, 92646,
    170561, 65226, 2014, 153760, 29039, 152007, 24030, 251768, 200330, 39350, 111676, 36260,
    138085, 34921, 36273, 192280, 31776, 144026, 243585, 43822, 202656, 110120, 14604, 247570,
    105449, 177343, 211075, 38054, 115279, 253201, 106291, 106335, 202693, 3966, 12673, 14757,
    86378, 122538, 282510, 200419, 48892, 146033, 118408, 202732, 78755, 105852, 202752, 139332,
    148564, 116096, 346208, 181991, 353028, 201788, 116486, 116570, 178268, 251953, 202297,
    201068, 117062, 315689, 334500, 273889, 141036, 228788, 201895, 202949, 260059, 254895,
    150671, 201973, 283862, 269289, 336334, 162307, 292465]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [54794, 75404, 127019, 40842, 34181, 102354, 9238, 27498, 9226, 34213, 9467, 75654, 48172,
    164290, 28017, 232516, 251505, 55028, 91537, 22948, 1189, 10656, 375, 1117, 55742, 82369,
    103388, 9505, 27631, 85861, 51174, 56044, 236606, 64354, 35619, 53069, 165284, 130447, 197980,
    132261, 80393, 82367, 10050, 88684, 120498, 120231, 146879, 114367, 2316, 232046, 25288,
    51847, 203246, 77519, 210688, 232999, 225028, 86102, 42610, 3951, 87591, 209214, 93404, 66385,
    204069, 244200, 44175, 244333, 85774, 300903, 99260, 124598, 33027, 8205, 141481, 141740]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22321, 54794, 50684, 40842, 81, 9226, 82100, 34213, 202231, 251505, 219421, 30963, 63469, 1117,
    119848, 75654, 276146, 82191, 103388, 164290, 136201, 252686, 38603, 82369, 907, 91076,
    111506, 137141, 76229, 10437, 56044, 64354, 35623, 263230, 734, 10505, 165284, 119135, 9505,
    375, 83300, 85861, 55760, 82367, 236606, 120498, 120231, 101462, 215393, 53069, 2318, 30406,
    34963, 200826, 197980, 51847, 89688, 77519, 248974, 201670, 154181, 42610, 101818, 105543,
    118339, 106460, 87591, 209214, 86463, 93404, 66385, 115020, 107107, 85774, 196309, 79580,
    359316, 8205, 264529, 73462, 125848, 141740]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [127019, 22345, 102354, 22394, 137141, 54802, 202231, 9238, 9226, 34213, 130027, 28031, 48172,
    117805, 41226, 63435, 1117, 103388, 31184, 203583, 83389, 89285, 48250, 27631, 164427, 51174,
    257213, 776, 10505, 132261, 276146, 236167, 55742, 82367, 236606, 809, 120498, 155517, 32210,
    23955, 340404, 130447, 30406, 119135, 111630, 171649, 235848, 252686, 84049, 88684, 120231,
    146879, 2318, 144297, 203246, 103577, 114481, 66710, 159460, 93140, 225028, 86102, 42611,
    122372, 279859, 48853, 209214, 221620, 115020, 204069, 203270, 5231, 44175, 26089, 309834,
    39905, 33061, 96685, 96850, 141481]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [50719, 40842, 214798, 9317, 137141, 202231, 54802, 219421, 75654, 29919, 31184, 48172, 48185,
    214971, 130027, 63469, 50847, 119848, 232517, 48211, 374, 183240, 257825, 251602, 38603,
    48250, 276150, 76229, 809, 203583, 734, 151967, 53069, 9467, 236167, 76545, 10437, 51174,
    127470, 41276, 35619, 263216, 257540, 133981, 165284, 130447, 119135, 201590, 235848, 80393,
    84049, 23381, 34302, 55760, 1189, 120498, 120231, 10505, 49670, 30406, 42182, 197980, 132261,
    14556, 201670, 42510, 33766, 225028, 93947, 118339, 221620, 86463, 200444, 66399, 271261,
    285463, 44175, 363961, 335588, 85774, 330272, 96236, 79580, 39905, 359316, 301366, 125848]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [9098, 27453, 50684, 81, 22321, 75457, 9149, 40842, 31020, 127166, 235655, 114058, 50719, 75840,
    82100, 29888, 219421, 22682, 119848, 109568, 229979, 27952, 75654, 103396, 261608, 55012, 374,
    75552, 75795, 202231, 22924, 63444, 55332, 63469, 276146, 82226, 80321, 214971, 31520, 10534,
    236167, 200163, 271064, 51285, 83538, 76653, 10928, 964, 234857, 246948, 85364, 9505, 88866,
    252461, 109559, 33595, 27939, 63578, 50880, 52778, 164667, 38603, 82369, 734, 31353, 101243,
    9467, 160589, 83300, 76229, 120498, 133981, 104281, 184590, 86326, 80392, 104521, 23381,
    136914, 56044, 80813, 112119, 120231, 10505, 38152, 50304, 196383, 181654, 136201, 252686,
    24262, 1596, 50287, 1485, 55760, 127470, 10093, 91076, 35623, 109658, 112257, 12348, 3507,
    200826, 50390, 53397, 177325, 201590, 42916, 202734, 1014, 10437, 56161, 88931, 226233,
    154248, 294849, 105008, 11556, 165284, 65226, 120674, 271296, 42182, 131528, 51847, 42262,
    28293, 87249, 114527, 51908, 201670, 119135, 243585, 202656, 184253, 106285, 93221, 93931,
    122372, 3966, 119259, 119767, 147400, 118339, 86378, 282510, 29274, 243736, 86463, 66399,
    122813, 129709, 81626, 34302, 114180, 51372, 114367, 53069, 155700, 111119, 50339, 87141,
    65819, 30406, 201621, 166295, 89677, 25484, 111676, 105213, 230077, 138163, 42510, 247570,
    185732, 15426, 105449, 131412, 211075, 58504, 14687, 93947, 106335, 101818, 2966, 105543,
    51574, 138274, 106460, 202704, 156376, 173295, 106629, 221620, 123250, 106714, 165896, 310530,
    115020, 107107, 223815, 339152, 363746, 116096, 233321, 178268, 149051, 44510, 85774, 16870,
    330272, 190555, 81749, 331061, 295867, 96236, 79580, 60909, 39905, 201916, 362723, 158413,
    359316, 279459, 154961, 280820, 201973, 326182, 301366, 218292, 150970, 61921, 313590, 110749,
    107968, 200812, 246270, 108234, 327503, 102305, 271008, 85817, 213412, 202053, 108629, 250187,
    111471, 355254, 52438, 47733, 109048, 255863, 117597, 113622, 52691, 49388, 182977, 230618]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [22338, 63126, 214798, 49486, 200153, 100622, 30963, 100726, 164290, 146843, 136145, 86797,
    155097, 747, 302542, 50847, 111506, 263230, 40494, 166757, 100678, 312, 27647, 63755, 80251,
    83194, 63618, 183159, 100826, 76519, 210608, 188868, 121999, 77519, 247540, 110022, 110120,
    98736, 94215, 87591, 113746, 64147, 88924, 109970, 51406, 232664, 215393, 211298, 336800,
    2318, 166199, 331388, 147828, 89688, 51510, 144026, 57374, 88711, 14757, 209214, 48892,
    300670, 148564, 198668, 251953, 202297, 363931, 99260, 315689, 202309, 202358, 264529, 125714,
    73462, 218445, 142195, 360002, 318644, 321349, 88234]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [22338, 27486, 80237, 49486, 214798, 200153, 75745, 100726, 29919, 49519, 222132, 136145,
    111506, 146843, 302528, 91833, 40494, 41166, 100678, 50847, 98607, 104876, 241211, 9440,
    164290, 37212, 183159, 109594, 104149, 83186, 63618, 267250, 63755, 64147, 262658, 196269,
    219811, 109871, 93756, 94215, 32541, 188617, 91619, 63724, 1571, 51311, 100826, 109970, 50964,
    51406, 215393, 211298, 271165, 336800, 166199, 112393, 147828, 77519, 247540, 110022, 105331,
    144026, 57360, 138564, 88719, 105498, 87591, 57522, 242415, 113118, 363453, 298607, 344641,
    202358, 96851, 264529, 125714, 73462, 269591, 142195, 318644, 74654, 108915, 88234]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63, 54802, 214798, 100622, 29919, 100724, 86797, 22932, 9317, 27647, 155097, 50847, 222132,
    267250, 146843, 302542, 183853, 100678, 747, 40494, 30446, 34799, 31482, 41173, 9440, 1571,
    151967, 219811, 24030, 258573, 235700, 200419, 48892, 32541, 271261, 113746, 80251, 214888,
    37212, 83275, 10005, 64147, 257540, 35651, 65028, 232664, 2640, 137788, 200192, 251768,
    331388, 200330, 2739, 192280, 105331, 14556, 51510, 144026, 14757, 77705, 43706, 267003,
    300670, 251953, 335569, 273382, 315689, 202309, 298607, 125848, 269591, 360002, 74654, 108915]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [63, 22338, 27486, 54802, 49486, 214798, 200153, 29919, 49519, 266, 9317, 222132, 119885, 40494,
    41166, 351, 86797, 50847, 1450, 747, 91833, 41173, 30446, 104876, 104149, 27647, 183159,
    267250, 37212, 188617, 50964, 151967, 196269, 237286, 219811, 32541, 271261, 113746, 258493,
    9440, 63724, 83275, 1571, 51311, 30074, 35651, 51406, 232664, 215393, 112395, 331388, 147828,
    105331, 14556, 57374, 138564, 88719, 105498, 48892, 43706, 267003, 279935, 198668, 335569,
    273382, 315689, 346309, 202309, 363453, 298607, 96794, 308225, 125714, 218445, 269591, 151362,
    74654, 108915, 322742]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 22304, 9098, 80192, 22394, 126993, 9149, 54802, 214798, 52728, 29917, 127166, 202231, 22787,
    111543, 22924, 31184, 232517, 130027, 34799, 117805, 22932, 37212, 48185, 48211, 276150,
    50847, 48172, 48250, 86797, 747, 964, 27647, 34248, 63661, 10928, 41226, 932, 22656, 151967,
    155517, 9440, 83389, 734, 35320, 48361, 56679, 263216, 89285, 9481, 10005, 84049, 23381,
    41196, 127470, 809, 190033, 31482, 98823, 82348, 1189, 82226, 10970, 776, 118924, 238020,
    237286, 30406, 3507, 164427, 1014, 24289, 236690, 34302, 10505, 232664, 164877, 92646, 11564,
    3341, 146604, 130447, 153760, 42182, 28536, 137788, 119135, 200444, 43706, 210901, 127952,
    160589, 251602, 30160, 83538, 170561, 65712, 120674, 65819, 12362, 152007, 34544, 51908,
    31776, 32012, 43820, 93140, 185732, 106138, 260845, 29167, 28310, 184260, 225028, 14687,
    253201, 93931, 202693, 48810, 4013, 48620, 105545, 241374, 279859, 48853, 122538, 48892,
    105669, 221620, 51640, 189954, 200995, 297524, 39754, 235848, 15138, 271261, 153641, 163656,
    285463, 202752, 36563, 222731, 237381, 308920, 43990, 139397, 204033, 99157, 204069, 201024,
    203270, 265501, 5231, 353028, 201788, 198482, 44175, 116339, 16261, 16300, 233321, 26089,
    261984, 251953, 52278, 309834, 149234, 85774, 84571, 149315, 323473, 44767, 5910, 39905,
    338903, 154880, 362723, 284945, 302979, 179664, 264451, 213050, 96871, 283862, 336733, 301366,
    125848, 308325, 356959]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [102354, 34173, 22345, 127019, 9238, 34230, 9226, 63450, 100724, 197601, 33558, 91456, 40921,
    28031, 24262, 257213, 219563, 9212, 51174, 10048, 340404, 100676, 35613, 86832, 88684, 76653,
    23955, 112257, 24030, 122258, 35514, 82127, 86326, 104556, 146879, 215402, 65226, 262260,
    120990, 131528, 192280, 144026, 211075, 111630, 113061, 139332, 148564, 346208, 257715,
    214624, 201895, 33061, 46567, 310253, 125313, 96850, 162307, 19922, 20063, 73754]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [27453, 34173, 75457, 50719, 40842, 266, 63444, 63469, 24262, 88924, 257825, 86832, 41276,
    112119, 85364, 76229, 88931, 76653, 112257, 105008, 53069, 87141, 131528, 24030, 51510,
    235655, 261608, 35514, 55332, 55012, 374, 86326, 51174, 38603, 49670, 165284, 65226, 192280,
    114527, 144026, 42510, 131412, 211075, 201382, 48772, 106291, 93947, 3958, 243736, 116096,
    346208, 69906, 257715, 16414, 178268, 352493, 60909, 201895, 46567, 96850, 162307, 218288,
    19922]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [75412, 9133, 102354, 34173, 22345, 127019, 9238, 48203, 40842, 55048, 9226, 63182, 33558,
    41276, 52563, 40921, 28031, 9212, 257213, 64306, 374, 48437, 51174, 10048, 88684, 13561,
    27939, 82127, 86832, 146879, 23959, 215402, 332942, 192280, 2810, 144026, 42510, 4567, 173962,
    111630, 132586, 28688, 242017, 33061, 46567, 310829, 19922, 20063]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [9133, 266, 40842, 63450, 33558, 40921, 89246, 41276, 52563, 219563, 9212, 22841, 64306, 258493,
    85364, 55166, 257825, 48437, 176347, 23955, 235655, 35514, 76229, 1500, 76653, 1533, 50339,
    164931, 131528, 51510, 13561, 374, 83300, 247064, 117874, 38603, 49670, 215402, 271165, 12067,
    1781, 2739, 105331, 42510, 131412, 216182, 201382, 106291, 152209, 3958, 211997, 213815,
    105591, 166513, 111630, 48905, 116096, 346208, 242017, 69904, 253903, 44560, 352493, 141085,
    201895, 33061, 46567, 351702, 218288, 347391, 20063]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [27453, 63, 50684, 75457, 54802, 214798, 52728, 50719, 83108, 40842, 40864, 266, 63243, 219421,
    29919, 235655, 127166, 50752, 111543, 29888, 103396, 9317, 130027, 75552, 103766, 261608,
    22924, 267250, 113746, 202231, 63444, 63469, 55166, 84049, 27647, 374, 145497, 50847, 50880,
    9440, 86797, 257825, 9569, 82226, 76653, 222132, 85364, 41043, 37212, 83275, 102388, 83300,
    111129, 10928, 234857, 246948, 109559, 200163, 9638, 164667, 23381, 54026, 134648, 10534,
    252461, 236167, 63661, 1014, 104521, 76229, 215156, 41196, 80813, 747, 30074, 104281, 40494,
    41173, 80392, 63787, 1450, 38603, 83538, 41276, 776, 86363, 101243, 51285, 1596, 10437,
    127470, 50412, 734, 144013, 151967, 35320, 38152, 35651, 42224, 87048, 53144, 258493, 86326,
    222232, 1060, 257540, 50304, 154012, 41414, 237286, 12348, 3507, 41701, 51908, 226668, 43706,
    299, 88931, 1189, 35619, 10505, 231053, 23076, 226233, 232664, 105008, 11564, 50339, 48400,
    2640, 30406, 42182, 131528, 42262, 311895, 235700, 43272, 53397, 42426, 290999, 85475, 230077,
    43401, 110064, 14556, 14687, 3966, 12687, 122538, 282510, 200419, 48892, 200444, 173310,
    39649, 248802, 192224, 271261, 53927, 50999, 30160, 252580, 809, 65028, 51372, 137982, 105001,
    53069, 165284, 92135, 41679, 197980, 284411, 200192, 50390, 136932, 41766, 81358, 251768,
    200330, 89677, 114442, 105213, 34994, 36268, 36275, 2739, 105331, 138163, 119135, 42510,
    247570, 185732, 131412, 211075, 106172, 225028, 106285, 93947, 202695, 14757, 59054, 135291,
    4013, 43594, 119767, 241374, 105591, 173295, 29274, 32541, 38134, 221620, 123250, 106714,
    118408, 202734, 122813, 67468, 297524, 39754, 93443, 267003, 300670, 198410, 156980, 99157,
    116096, 44054, 201788, 44175, 192764, 69904, 257715, 363965, 233321, 178268, 149051, 44431,
    335569, 85774, 84571, 190555, 273382, 200467, 214624, 202309, 228788, 141085, 79580, 60909,
    201895, 39905, 362723, 312452, 298607, 179664, 359316, 154961, 351702, 336733, 301302, 301366,
    218292, 125848, 306074, 218445, 8812, 141761, 47283, 229321, 110749, 260282, 269591, 246270,
    360002, 102305, 197512, 47417, 213412, 108505, 21122, 200700, 74654, 21579, 111471, 108915,
    332298, 153889, 47802, 255863, 219263, 113622, 52691]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [7, 22304, 22321, 9098, 229979, 9149, 22932, 31184, 109568, 27939, 112119, 22656, 41226, 964,
    114058, 9481, 263216, 120231, 87141, 166513, 51311, 55760, 120498, 133981, 31482, 332922,
    114180, 197000, 65819, 185918, 132267, 114527, 58504, 119259, 118339, 315173, 223815, 251953,
    157185, 158413, 96794]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [81, 9098, 9149, 22321, 229979, 200153, 172804, 109568, 75840, 411, 22787, 22932, 31520, 114058,
    38332, 351, 33595, 63724, 1571, 112119, 91833, 234872, 51311, 964, 164534, 166295, 119885,
    63578, 52778, 48378, 56044, 91076, 120231, 196269, 185918, 112395, 114527, 166513, 320256,
    112930, 82096, 104149, 188617, 184576, 24262, 22841, 55760, 120498, 133981, 197000, 114367,
    201621, 51847, 243201, 147828, 163608, 57374, 105498, 119259, 51574, 87628, 156376, 77705,
    86463, 107107, 119018, 157185, 315689, 346309, 96236, 363453, 158413, 229301, 200812, 250187,
    47785]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [7, 22304, 22394, 9098, 9149, 22932, 31184, 48185, 9212, 41249, 64306, 83389, 48172, 22656,
    35514, 351, 190033, 41226, 9481, 219563, 112930, 22787, 48361, 10005, 51311, 22841, 1533,
    263216, 31482, 219741, 332922, 114180, 197000, 185918, 41487, 3567, 137788, 216182, 166513,
    156468, 36563, 44310, 157079, 52278, 44560, 356959]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [22304, 75476, 22321, 172804, 109568, 131337, 75840, 76087, 22932, 411, 22787, 31184, 206998,
    351, 83389, 33595, 35514, 109609, 30029, 41226, 38332, 90957, 188617, 63724, 40982, 11046,
    1571, 196366, 164534, 42389, 119885, 52778, 10005, 51311, 48378, 56044, 41249, 104309, 53080,
    104892, 166295, 105498, 166513, 156468, 320256, 40854, 104149, 184576, 234872, 22841, 51061,
    104422, 31329, 55760, 219563, 31482, 332922, 91980, 185918, 41487, 3567, 137788, 32260,
    114527, 57374, 110222, 42702, 51574, 41926, 77705, 157079, 16449, 52278, 44560, 44581, 157185,
    229301, 47785]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 0, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,0,4) (7,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,0,4) (7,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,0,4) (5,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,0,4) (5,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,0,4) (7,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,0,4) (7,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,0,4) (5,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,0,4) (5,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,0,4) (7,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,0,4) (7,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,0,4) (5,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,0,4) (5,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,0,4) (7,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,0,4) (7,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,0,4) (5,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,0,4) (5,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,0,4) (3,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,0,4) (1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (4,0,4) (-5,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (4,0,4) (-7,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (4,0,4) (-3,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (4,0,4) (-1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo6.R08.PosZ
