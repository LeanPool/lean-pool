/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R06Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R06.NegZ
/-- Packed bitset 0 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask0 : Nat := sunMask% [
  "33a2ffffffff7fa2f6fffffff2fffe3a26f2bbbffbf333f33f22f2ffffff3a62f2ffffffbaaefa3222faf2",
  "22f632fff23222g20/3227f33266f2f6f2fffe66f677f22fffffff7fbf26ffaafefaafae7f2626fbbfbf7f",
  "2f267f22fe72222f726226fffffffabaae72f22f72223f7aff2672222fffffff76f66672af2e76676f7337",
  "7ffef3f6ffffff7fa22fffffff77b337ffaabafeff227e2622ffbfbb7632227f22f27e22227e6222ffffff",
  "feaaba7f666e76a23276ff22g12/76f262f62af2762f23762632f6f2f3feaaae3fa22fffffff73f33fbaaa",
  "fef2af2ebbaebebbbfbf36222e3f22fe322afe32622effffffbaaaaf76666e322abe32ff2e32f23g13/362",
  "a2effffff32266efff2fffeafae33a22fffffff72aa26fefefef6ef66bfaeeafbbfbf322223bfaafabaaaa",
  "e326226ffffffbaaaaa32222affffff33ff2233333fffffff3ff222333b3f32232b322622fbf3faf662a23",
  "3ea6fffffff72fff7baaaabfaaf233a2623bfbfbb3222333fb3f33a2223baefabffffffbfaaaf32222b322",
  "23332ff2b322f2fffffff32fa23322a233323a33227a3fffffff6f2a33faa2fffffff72b62efeaaabfaafa",
  "a3b2f2afbffbf32262ebff2fafaaaaa32722bffffffbabfaf32222a32ef3a3fff2a32222fffffff32f22a3",
  "22a2a3223fb33262af2f2fbf622aa7ff77fffffff7fe226bfeaaaffef663f6762bfffbb3f62373f62f23f6",
  "2f23f62f2ffffffbfeaaf7f666ebf62b27fff22g12/3ff222ffffff3f73273f6622fff2f2ff62a2g12/73b",
  "337bbbbbbf3bf333b3733bbbfbb7333337f77f7333333g18/33333b33333333ff3f3333fffffffff3f3733",
  "33b3333333f3337b3fbfbfbf7f3b333aaffffffff72aaf6fffffff3bff3ff2ef2bbbffbffffffff2af2362",
  "af2f26bf2ffffffbeaafaff2afa322bf6ffffff322fffffffff32fafa762af3766ff732aef2f2fff2f66af",
  "233f22fffffff72ef26faeabaf3efa3ba6722fffffff26f223f62f23373f732632affffffbaeaaaf67f2ff",
  "fffff33ff2a32732fffffff32f222326a2232e3233b6f22f2f2f2f662a3f3f23ffffffffaeabfffbfbbf2a",
  "f32g13/66676ff2af2fff232f26333g13/22f3af3b333ffff76f3f23ffffffff2f2f2f23a32f62333f22e3",
  "6f3f3f3f622b23ff2ffffffff72b2f6babafefabffeba36f6bbbfffffffffbffafe32f6f63377f7ffffffb",
  "abafe3232fe7676f6fffff63232g14/babfff72f3ff7676fefef7f6fffffffbafafffffff72bff6babfaaf",
  "fffff7e6fe7bbbffb332f263f2ff232af2272effag10/ee322ffab6af323afff2322f6fffffff36ff62322",
  "f22322f23322f22f2fff2fe2fa23bbfag17/eeffffffbabfaabbbfbf3b3f33bfbffa3e3fe2g12/bebffa3a",
  "3f2a3a3f323aff22babfafffffff3bff223f3ff23a3f23fabf22fafffaffffa2bfeb2fffffffffa726ffab",
  "aaffaf22bf6722bfbfbbffffffbf33f6bf2f22bffb22g12/bfabaaff23f6bffff2bf2f2fffffffbffbaabf",
  "abefff2333bfafaaffffffff23a277e66fffffff76e666feeeeef6ef6e7e6676ffffff76e666g13/e6666f",
  "ffffffeeefe76666e76e67676fff6f666ffffffff77f6f676ef76f66767766666f6f6f6f666e6bbbaaffff",
  "fff72a226bafafafaaffafffffffbbfbb322a223fa2f6f22f223262f2g12/32222ab222b632ff2f322f2g1",
  "3/3f2a22ffffff322e22f6f6f6f622aa33b6fffffffff6be36babefaf6ff763a3f3fbbffbb3236323f36ff",
  "3236b63377f3g12/3f363bb23632f6ff3fb2363fffffff32f632f23e3f32f737f33737f2f6f6f636b277e6",
  "6ffffffff6e66efeeeeef6ef6f7e6f66g12/7f66f67666667f6666fffffffeeeeeffffff76667676ff66f6",
  "666g13/776ef67667f776e666fef6f6fefeee33a23fffffff72b23fffeeffffafbf3a263fbbbfbf32223f3",
  "f2fff32263f7666ffffffffbbbbbf32223f32f33f32ff3g13/3af23f76ee7ffaabbf32263ff2f2fff622bf",
  "33a2ffffffff76e6f6baaafaffaff27e66f6bbbffb3a2af23f2af232f2ff3262faffffffbafafa3222fa32",
  "22f23ffff2g12/32faf2326af6ffffff3337f3f2f2f2f622f233faafffffff73f3b7bffaaaf2ffa67fffe6",
  "bbfffb3ff3b33ff2f232f6a2f2f2a2ffffffbafaaf36f2af32f2b333fff232f2afffffff33f3b332fea233",
  "f7bf3ff6a2f3f3fbf6f2b27fef7fffffff7fbf37beafbafeef763e2fffbfbfbb3f2f3f3f7ff2ffffff7e6f",
  "77g12/beafba3e2fb2feff323e6f3g19/3f2f7f3f6f32fefff3feffb2bba22ffffffff2a326baaabaf6ef6",
  "7ba262abbbfbfb33333bf62f2ffffffb26222fffffffebaafb2222ebafabaf6fff6b3333fffffffb2f26ab",
  "22a22ffffffb337fbfafafaf6f2af77e66ffffffff6e666fffffff6ef66feeeeeffffff76f7777f66f6f67",
  "66676666ffffffffeeeef76666f7666f6ffffff7e667g13/77fe667f6767776666fefefef666f677g10/72",
  "faf6babffaf2bff2g13/23ff33f32f6323bf2bafefaffffffbabefa3232fb3f32ffffffff3333ffffffff3",
  "2f2f2323af2f273f33676fafff2f2f632f27fff7fffffff76a2fefeeeeef6af2ffe6e2abfbffb3e222a3f2",
  "afa36f2fa36f22afffffffeaaaf36322b36223abeffaa37232fffffff36f22a766e6e3fa32b36262af6f2f",
  "af733bb7ff66fffffff72b2a6bbbabaf6bff23a3622bbbfbf3232223f32f233322a327232ffffffbabfaa3",
  "2322b32323232ff2232322ffffffff2f223fabaaf32333f3236faf2f2f2f636a27fe66g14/eefeef6ef6f7",
  "eeffeffffff76666e7f66ff7666ee76666efffffffeeefe76f66e7666fe76ff6e77666g13/766e6e76ff6f",
  "feeeeefffffff766fe"]

/-- Packed bitset 1 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask1 : Nat := sunMask% [
  "33a2ffffffff7fa2f6fffffff2fff23a26f2bbbffbf333f33f22f2ffffff3262f2ffffffbaaafa3222faf2",
  "22f232fff23222g20/3223f33226f2f2f2fff666f673f22fffffff7faf26ffaafefaafae7f2626fbbfbf7f",
  "2f267f22f672222f726226fffffffaaaae72f22e72223f72ff2672222fffffff76f666722f267667677337",
  "3ff2f2f6ffffff77a22fffffff77b337feaaaaf6ff227e2622ffbfbb7622227f22f2762222766222ffffff",
  "feaaaa7f666e76223276ff22g12/76f222762af2762f23762622f6f2f2feaaaa3fa22fffffff73b33fbaaa",
  "fef2af2ebaaeaebbbfbf32222e3f22fe3222fe32622effffffbaaaaf76666e32223e32ff2e32f22g13/322",
  "a2effffff32262efff2fffeafae33a22fffffff72a226feeeeef6ef66bfaeaabbbfbf322222bfaafabaaaa",
  "a326222ffffffbaaaaa32222affffff32ff2233333fffffff3ff222333b3f322323322622f2f2f2f622a23",
  "3a22fffffff72fff7baaaabf2af233a2623bbbfbb3222233f33f3322223baefabffffffbfaaab32222b322",
  "23332ff23322f2fffffff32f223322a23322323322623fffffff6f2a33fa22fffffff72a22ebaaaaafaafa",
  "a3a2f2abbbfbf32222a3ff2fabaaaaa32622affffffbaafaf32222a322f3a3fff2a32222fffffff32f22a3",
  "22a2a3223fb32262af2f2faf622aa7ff77fffffff7fe226bfeaaaffef663f6622bfffbb3f62223f62f23f6",
  "2f23f62f2ffffffbfeaaf7f666e3f62323fff22g12/3ff222ffffff3f63233f6622fff2f2ff62a2g12/73b",
  "337bbbbbbf3bf333b3733bbbfbb3333337f77f7333333g18/33333b33333333ff3f3333fffffffff3f3333",
  "33b3333333f333733fbfbfbf7f3b333aaffffffff72aaf6fffffff3bff3ff2ef2bbbffbffffffff2af2322",
  "af2f26af2ffffffbaaafaff2afa322af2ffffff322fffffffff32faf2322af2766ff7322ef2f2fff2f62af",
  "233e22fffffff72ef26baeaaaf2ef223a6622fffffff26f223f62f23373f3326222ffffffbaeaaaf26f2ff",
  "fffff32ff2232622fffffff32f222326a22326323326f22f2f2f2f662a2f3f23ffffffffaaabffbbbbbf2a",
  "f32g13/66676ff22f2fff232f26232g13/22f3af33333ffff76f2f23ffffffff2f2f2f22a32f22333f2263",
  "2f3f3f3f622b23fb2ffffffff72b2f6babafefabffe3a36f6bbbfffffffffbfbafe32f2f63373f7ffffffb",
  "abafe3232fe7676f6fffff63232g14/babfff32f3f77676f6f6f6f6ffffffbbafafffffff72aff6baafaaf",
  "fffff7e6f66bbbfbb322f223f2ff2322f22326ff2fffffffeefee322ffa322f3232fff2322f2fffffff32f",
  "f22322f22322f23322f22f2fff2f62fa23bbf2g14/effeeffffffbabfaabbbfbb3a3f22bfbffa3a3f22g12",
  "/babffa3a3f2a3a3f323aff22babfafffffff3aff223f3ff23a3f23fa3f22fafffafeffa2bfa32ffffffff",
  "fa326bfabaaffaf22bf2722bfbfbbffffffbf23f2bf2f22bff322g12/bfabaabf23f2bffff2bf2f2ffffff",
  "fbffbaabfabafbf2323bfafaaffffffff23a277e66fffffff76e666feeeeef6ef667e6666ffffff766666g",
  "12/766666fffffffeeefe76666e76667676fff67666ffffffff76f6f6766e66766767766666f6f6f6f666e",
  "6bbaaafffffff72a226bafafafaaffaffffffbbbfbb3222223f22f2f22f223262f2g12/32222a32223232f",
  "f2f322f2g13/3f2a22ffffff322622f6f6f6f622a233b6ffffffff72b636babebaf6ff763a3f3fbbbfbb32",
  "36323f36ff3236323377f3g12/3f363a323632f2ff3f32363fffffff32f632f23e3f32f733f33733f2f6f2",
  "f636b277e66fffffff76e666feeeeef6ef6f7e6f66g12/7f66f67666667f6666fffffffeeeeeffffff7666",
  "7676ff6676666g13/766ef67667f7766666f6f6f6feeeee33a23fffffff72a23ffeeeffffafbf3a263fbbb",
  "fbf32223f3f2fff32223f76667fffffffbbbbbf32223f32f23f32ff3g13/32f23f766e7fbaabbf32263ff2",
  "f2fff622bf33a2ffffffff76e6f6baaafaffaff27e66f6bbbffb3222f23f22f232f2ff3262f2ffffffbafa",
  "fa3222fa3222f23ffff2g12/32f2f2322af2ffffff3337f3f2f2f2f622f233f2afffffff73f3b7bffaaaf2",
  "ffa27effe6bbffbb3ff3b33ff2f232f2a2f2f2a2ffffffbafaaf32f2af32f2b232fff232f2afffffff33f3",
  "b332faa233f3bf3ff6a2f3f3f3f6f2a27fef7fffffff7fbf37beafbafeef763e2fffbfbfbb3e2f3f3f2ff2",
  "ffffff7e6f76g12/beafba3e2f323eff323e2f3g19/3e2f333e2f32fefff2feffb2b3a22ffffffff2a226b",
  "aaaaaf6ef66ba2622bbbfbbb33333bf22f2ffffffb26222ffffffbaaaafb2222abafabaf6fff6b3333ffff",
  "fffb2f222b22a22ffffffb337f3fafafaf6f2af77e66fffffff76e666fffffff6ef66feeeeeffffff76f66",
  "67f66f676666676666ffffffffeeeee76666e766676ffffff76666g13/76fe667f6767766666fefefef666",
  "e677g10/72b2f6babffaf2bff2g13/23ff23f32f23232f2bafafaffffffbabafa3232fa3f32ffffffff333",
  "3ffffffff32f2f2323af2f233f33236f2fff2f2f632f277f77fffffff76a2fefeeeeef6af2ffe262abfbfb",
  "b36222a3f22fa36f2fa36f22affffffbeaaaf36222a36223abeffaa36222fffffff36f22a766e6e3f232b3",
  "6262af6f2faf733bb77f66fffffff72b226babaaaf2bff23a3622bbbfbb3232223f32f2323222327222fff",
  "fffbabfaa32322a32323232ff2232322ffffffff2f222babaaf32332f3236f2f2f2f2f632a277e66g14/ee",
  "eeef6ef6e7e6ffeffffff76666e7f66fe76666e76666efffffffeeefe76f66e76667e76ff6e76666g13/76",
  "6e6e76f76ffeeeeefffffff666ee"]

/-- Packed bitset 2 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask2 : Nat := sunMask% [
  "ffabffffffff7feg15/bfbeffbffffffffbg14/bfeaffffffffbfag15/bfffff3f7ag20/3ff7g32/7g17/7",
  "f7g21/7ff7ff7f7ff7g24/7ffff7g18/7fffff7ff7ff7g176/7ffffefffffafefffbg13/efffffffffbfff",
  "ff67efffffffffafeg17/effffeg29/6eg11/eg147/ebg16/bffbffefefffffffbfbffbfffbg14/bfffebf",
  "fffffbfag15/bfffebbg11/bffffffffefbffffffbfffeg10/aefffabffffffff7ff7feffafeg23/eeg12/",
  "7f737bg42/7ffb7ffffb7b7ff3fffff77g33/efebffef6eff67g11/ag11/3f3ffeeg47/bg12/6ffff67g25",
  "/7ffff7g12/7ff7ffbfbffbfffbfbffffff3ff3g32/7fffffff3bg11/bff3ffff33ff3ff3ff7g28/effeg1",
  "8/bfbffbg14/bbfbffeffag11/eg18/bfag42/bg14/7ffffeffeffaffefefff6f7g11/eafffffffff3ff7f",
  "63fag11/bg12/7fff6a7ffb6g10/ag11/36fffffeg33/bffffffffeg33/3g35/eg11/afffffafffffbg20/",
  "bffbg16/bfffffffffbf3fffbfbg33/bg23/3f3bg14/bffffffff3ff7ff7g158/bfbg33/bg19/bg39/bfbf",
  "ffffffffbg11/3fffffffff7g13/bffbg19/affefffff77ffbg17/bffffbfffff6g42/bffbffbffbfffffb",
  "ffbg31/efefffefefffeffffffeg40/eg49/effffeeg10/eeg16/eeefffffeffeg18/eeeg15/efeg34/eg1",
  "6/eeg10/eg14/bfbg20/bffff7f3f3f7fbffffbfffffbffffff3ff7f7g36/bf3f7fffffff3fff7fffffff7",
  "ff7ffffff7g187/3f7f7fbffffffffbffffffffbfffff7f77ffffffffbg17/bfff7g16/b7f7g31/bbg11/6",
  "f6ffbg11/7effffbffbfffefefffffffff3fffff2fag11/eg17/ag15/bg17/7g220/7f7g29/7f3f7g21/7f",
  "ff7fffff7g159/eg11/eef6g11/effeeg40/eg23/6eg17/eg23/eg17/ef7ffbffbfffffbg17/bffffffbfb",
  "bg38/3fbbffffffff3ffffffffaf3fff3fffff6g10/bag30/7fff7f7g19/3ff3fb3ff3fag24/bfffffff7b",
  "g11/bff7fff7f3fff7fbfff7g29/eeg12/bffeg12/eeffffff3fb37f3f7676ffffffffbfeeg12/bffffebf",
  "faeg10/affffffffbffbff3g13/beg22/effeffefffffeg13/eg13/7f666eg24/7fff6eff6f6g13/7ffe6f",
  "7fff6fffffeg10/eff"]

/-- Packed bitset 3 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask3 : Nat := sunMask% [
  "ffbg11/eg15/bg41/bfag21/bffeg74/7g34/7g48/7g11/7g187/afeg33/efefffffffffafeg17/eg47/eg",
  "171/efeg36/bffffffffag19/eg22/eg24/eg48/eg155/3fffeg60/6fffff7g43/7g16/bg42/7fffffffbg",
  "27/bg73/bffbg17/eg92/efffffff7g12/ag14/eg14/bg12/7ffffeg15/eg12/7g118/eg11/efffffeg26/",
  "bg29/bg257/bg95/bfbg31/7g13/bg25/eg38/6g48/bg11/bg43/eg47/eg49/eg16/eeg173/7f7fff7g12/",
  "bffffff7ffff7g38/bg31/7g229/bg21/7g17/7f7g44/eg29/eg17/eg13/eg17/eg256/7g29/7g29/7g177",
  "/eeg13/eg68/eeg17/eg23/eg56/bfbg62/3g21/eg30/7fffff7g19/3g10/ag48/7fff7fffff7fbg33/eg1",
  "3/bg15/eeffffff3fbf7ffffe77ffffffffbfeeg18/bffeeg10/eg78/eg17/6eg24/7fff6fffffeg17/eff",
  "fff6g19/"]

/-- Packed bitset 4 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask4 : Nat := sunMask% [
  "g30/bffeffbg35/bfbg21/bffeg20/bg88/7g57/7g179/7g10/afeg27/bfffffefefffffffffafeg17/eff",
  "ffeg42/eg171/efefffffffbg23/bffffbffffffbfag21/bg11/bffffffffeffffffffbg14/eeg48/eg122",
  "/efeefff7g11/eg11/7f3ffeeg60/eg52/7ffbffffbg15/7g40/bg15/bffff3bff7ffbg53/bffffbg17/bg",
  "17/eg20/ag73/efffff7g11/eefffffffff7fffff7fag28/eeg15/eg11/76g82/7g35/eg11/efffffeg56/",
  "bg83/bg269/bfbfffffffffbg11/bfffffffff7g39/effffff7ffbg28/6g48/bg11/bg31/efefffffffffe",
  "g47/eg49/eg16/eeg16/eeg48/eg51/eeg53/7fbfff7fbffffbg12/bff7f7g36/bfbg24/7ffffff7g193/b",
  "g35/bg21/7g17/7g64/efffffffbfffefeg15/eg13/eg17/eg256/7g29/7fbg350/eg13/bg24/bfbg39/bf",
  "bfffffffffbg32/eg30/7fffff7g19/bff7fbbff7fag54/bfff7fbg47/bffeg20/bfbfffbffeg12/eeg18/",
  "bffeg11/effffffffbg20/eg48/eg17/7g29/6eg22/efffff6g19/"]

/-- Packed bitset 5 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask5 : Nat := sunMask% [
  "ffabg26/bg31/eaffffffffbfag81/7g52/7g24/7ffff7g18/7g11/7g187/ag19/eg15/eg11/afeg22/eg4",
  "2/eg147/eg23/efeg16/bg19/bffffffffag19/eg22/eg23/aefffebffffffff7fffffffafeg23/eeg15/b",
  "7g46/bffffff7g11/7g35/ebffef6eg15/bg11/bf3ffeg48/bg12/6fffff7g25/7ffff7g12/7g14/bfbfff",
  "ffffffbg40/bbg11/bffbffffbffffffbg74/bfbg17/eg20/bg42/bg19/effeffaffefffffff7g12/affff",
  "fffffbffffeffeg11/bg17/effff7g10/ag11/b7g39/bg42/bg35/eg11/efffffafffffbg20/bffbg92/bf",
  "fbg23/bg164/bfbg93/bfbfffffffffbg21/7g13/bffbg22/eg27/bffffbfffff6g48/bffbfffffbffbg39",
  "/efffeg47/eg49/eg16/eeg168/bffffff7fff7g12/bffffff7ffff7g38/bf7g29/7g187/3fff7g10/bfff",
  "fffffbg39/7g16/b7f7g44/efeffbg24/eg17/ag13/eg17/eg15/bg240/7g29/7g29/7g165/eg12/ef7g11",
  "/eg68/eg18/eg23/eg19/7g36/bfbbg50/bffffffffaf3fffbg16/bag30/7fffff7g19/3ffbfbfffbfag33",
  "/bg11/bff7fff7fffffffbfff7g29/eeg12/bg16/effffff3fbb7ffffe76ffffffffbfeeg18/bffeeg10/a",
  "g11/bff7g13/bg93/7g53/"]

/-- Packed bitset 6 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask6 : Nat := sunMask% [
  "g30/bg31/ebffffffffbfag15/bfffffbf7ag20/bg85/7ff7g29/7g27/7g179/7g10/afeg17/eg15/67eff",
  "fffffffafeg17/effffeg29/eeg11/eg171/efeg16/bg19/bffffffbfag15/bfffebbg11/bffffffffefbf",
  "fffffbg14/eeg21/eg26/eg118/ebffefeefff7g11/bg11/3f3ffeg48/bg12/effff7g47/7g11/bfbfffff",
  "ffffbg40/3bg11/bffbffffbffffffbg74/bfbfffffag11/eg20/bg68/ag10/7g12/afffffffff3fffff3f",
  "ag11/bg17/afffb7g10/ag11/37g48/eg33/3g35/eg11/efffffafffffbg116/bfbbg23/bg220/bg39/bfb",
  "fffffffffbg11/bfffffffff7g39/effffff7g20/bffffbfffff6g42/bffbffbffbfffffbffbg328/bffff",
  "ffbfff7g12/bffffffbff7f7g36/bf3f7fffffffbfff7g10/7ffffff7g202/bg16/77g26/bfff7g16/b7g9",
  "6/ag11/eg17/ag256/7g29/7fff7g25/7g336/bg24/bfbbg50/bffffffffaf3fffbfffff6g11/eg30/7fff",
  "ff7g19/bff3fbfff3fag24/bfffffff7bg11/bffffff7fbfff7fbfff7g29/eg13/bg16/effffffbfbbffff",
  "fefeffffffffbfeeg12/bffffebffeeg10/affffffffbffbg17/eg22/effeffeg35/77g31/eff7g18/eg23",
  "/eff"]

/-- Packed bitset 7 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask7 : Nat := sunMask% [
  "g30/bfffffbffffbffffffff7ff7ffffffbffbffffffffbfbefbff3fffffffffbffff3bffag20/bf3fffbf",
  "fff7g33/bffffffbfffff77g21/33g16/bg42/bffff77fffff7g172/7fffffffeffag23/7fffffbfffbfef",
  "ffffffffbfaeffff7fffffffffbfffffbffeg14/bffefeffffffffeefeffffffffeg17/effffffffeffeff",
  "fbffffeg18/bfffffffeg14/eg12/bg17/bg13/afffbfaffeg33/bbbffaf27bff737bg20/77fbfefafffff",
  "ffbfaag14/bffffbbfafafffffffbfff2fbffa23ff27ffbfbfb7fffffffffeeg24/bffbffafffffeg38/bg",
  "20/bg23/aff2fffffbffbg33/baaffefe6bffff6bg17/bff3f3ffeaffffffffbffbffff7g13/a3g12/bffe",
  "ag10/7efbfefa2ffffffffeeeg16/7g14/bfffffbffffbg12/bfb3g38/bfbbg11/7ffbffbfbbf33ffbfbff",
  "bg38/bfffffffffbffffbffffffff7ff7bffbf3g12/bfbbfaff3g17/bfffffffffbg13/7fffbfbffag28/e",
  "fffffbbffffa3bfff3g18/7bff3f7bg29/bfffabbffbbg10/eefffffffbff32fbfff23g26/effffffffbff",
  "fff2g20/7ff7fffffffff3g16/3g18/bg11/6fffffafaffffffffaff6g38/bfffbffff7g44/3g15/bfbg21",
  "1/eeg12/bg19/bff7g20/3g15/bfbfafffffffbg11/bf7fffffff26g33/bfaffaf2ffff726bg16/7ffff7f",
  "bffbg16/bfffffffffbg17/bfffafbffbeffffb3g33/eeefffffefffefeffffeg28/eeefffffffffeeg48/",
  "efffeeefffffffffeeeg16/eeffffbfaffbg23/efffffbffbfffag16/bg15/bfafeg16/eeaffffffbfeeeg",
  "36/bfffff7bfff3fbffffbg12/bfb7b7bff7g16/3g15/bfbfbfffffffbfff3g10/7ffffff37g182/bfbfff",
  "ffffbg35/bfbbg14/bfff3g16/73g52/bg11/ef6fffffbg20/eag11/afeg17/bg21/ef6ffffffffbff3g17",
  "9/effff76ffffffbg16/7g26/bg13/3bbfffbg19/bf3g37/effffffeffefeffffeeeg14/eg24/eeg34/eef",
  "fffefeg21/eeg160/efffffffafffffag20/7fffbfbbffbffeffffffffbfbefaff3g15/bfbbffffffffbff",
  "ffffffefeff7fffbffefafffffffffeg17/7g10/ef7fffff7g15/7fffbff7fbbff7g10/eg15/bg17/bff77",
  "ffffffebfb77fbfff7bg27/eeffffbbeffffffbffefeg18/bfbfbfbffebfffffffffbfeeg12/bfffffbffb",
  "bg10/eefffffffbfbbg17/eeg23/eeffeg23/6ffffff7g16/eefeg16/6fffffeg16/e6fffffffffeeeeg12",
  "/"]

/-- Packed bitset 8 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask8 : Nat := sunMask% [
  "g30/bfffffbg23/bg11/bg23/bffeg20/bfffffbg51/7g23/7g64/77fffff7g172/7g10/ag29/bfffbfeff",
  "fffffffbfag21/bffeg14/bg14/eg10/eg173/ef7fffffffbg21/7fbg11/bfag21/bg11/bfff7ffffe73ff",
  "ffffbfbff7fffffffffeg28/bffag89/bffffffffbffbg38/effeg29/3ffeeg31/7g27/7fffffff6g48/bf",
  "fffbg12/bg43/bg15/bffffbbff7ffbfbffbg38/bfffffffffbffffbg17/bg17/eg20/bg27/bffffag46/7",
  "g88/77ffffffbg123/efffffeg13/6g356/bg39/bfbfffffffffbg11/bfffffffff7eg35/effeffffff7ff",
  "bg77/bg43/eg11/eg47/eg53/eeg10/eeg17/efffffffeg39/eg53/eg10/eeg44/bfff7fbffffbg12/bfff",
  "f7g36/bfbfffffffffbg14/7ffffff77g182/bfffffffffbg35/bfbg19/7g17/7g64/efffffffbg21/eg13",
  "/eg41/7ffffffffbff3g179/eg12/bg57/7fbg70/effeg276/efffffffefffffag24/bfbg39/bfbfffffff",
  "ffbg20/efag27/7g12/7fffff7g19/bffffbbff7g10/eg33/bg11/bfff7fbffffbg42/bffeg20/bfbfffbf",
  "feg13/eg18/bg14/effffffffbg46/eg70/7g22/eg13/eg12/"]

/-- Packed bitset 9 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask9 : Nat := sunMask% [
  "g95/3g26/bffffffff7g47/7g562/bfffaf37fff737g26/eg11/eg20/bg16/3ffffe33ffffffffbfb7ffff",
  "fffffeg28/bffefffffeg59/bg23/bffbg43/bfffeff6fffffeg23/3ffeeg31/3g15/eg19/6g182/bg14/b",
  "g17/bg17/eg53/ag40/bfffff3g95/33g41/3g81/6fffffeg13/6g38/bffffffff7g383/eg182/eg47/eg5",
  "3/eg30/eg10/bg92/bffffffffeg44/7ffff3g23/b7g70/37g182/bg67/3g17/bg66/6g83/7ffffffffbff",
  "7g278/bg47/effffffefeg75/efffffeg23/eg175/bg26/bg74/bg27/7g10/ef7fffff7g24/bfff7g10/eg",
  "47/bfffffff7bg34/bg10/efeg20/bfbg18/eg33/eg10/bg47/eg50/eg39/eg10/effeg12/"]

/-- Packed bitset 10 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask10 : Nat := sunMask% [
  "g30/bg29/bffbffffffffbfbg15/bffffffffeg20/bfbfffbg74/7g65/7g179/7g10/ag33/bg11/bfag15/",
  "bffffffffeg14/bg13/eeg10/eg169/bbffefefffffffbg23/bfffafffffffffag15/bg17/bfffbffffefb",
  "ffefffbfbfbg10/eeg24/bg98/afffffbg37/afffefeeg27/7f7fffeg59/7efffefe6g48/bffffbg72/bff",
  "bfbbfb7ffbfbg41/bfffffffffbffffbg35/eg30/bg17/bffffeg34/bbffffafffff3g22/7g36/eg16/eg1",
  "1/32fffffag42/eg33/3g47/efffffag10/affeg42/bg293/bg22/7g40/efffffffbg11/bfffffffff76g3",
  "5/affefaffff77g23/7g53/bffffbeffffb3g178/efffffffeg93/eg10/eeg37/bffffffbfff3fbffffbg1",
  "5/7f7g48/bfff3g10/7ffffff37g184/bfffffffbg53/bfff3g17/3g72/bg35/eg41/7ffffffffbff7g192",
  "/bg57/7g72/effefffffffeg41/eg65/eg174/bg78/bg17/bg45/7fffff7g22/7ffbff7g26/bg17/bg11/b",
  "fbf7fbfff7g28/eeg13/bffeg26/bffeg10/bfeeg12/bg20/effffffffbffbg17/eg25/effeg90/eg10/ef",
  "feg12/"]

/-- Packed bitset 11 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask11 : Nat := sunMask% [
  "g30/bg29/bg19/bg41/3fffbffff7g33/bg13/7g21/7g65/7g179/7g10/ag23/7g29/7g33/bg16/effffff",
  "ffeg17/eg11/efffbffffeg72/bg13/bfffbfag36/bbfffaf27fff777bg20/77fbfffag43/bfff2fbffa63",
  "ff37ffbfbfb7g10/eg30/afffffeg83/aff3fffffbg37/afffefe6fffff6bg20/7f7fffeg16/7g13/ag16/",
  "eeg10/7efbfffa6g10/eg171/bfffffffffbffffbffffffff7ff7fffff7g20/3g27/bg13/7fffffbffeg40",
  "/b3bfffbg22/7f7bg33/bg28/7ffbfffb7g41/3g23/7g26/3g30/7fffffbg13/7g38/bffffffff7g44/3g2",
  "43/bg22/7g20/3g39/bf7ffffffff6g38/ef6fffff66g17/7ffff7g21/bg31/eg11/7g45/efeffffeg29/e",
  "eg59/efffefeg28/eg112/eg44/7bfff3fbg20/7f7g20/3g27/bg14/7ffffff37g184/bfffffffbg57/3g1",
  "6/73g66/6fffffbg77/6ffffffffbff7g192/bg83/bf3g37/efffffffffefeffffffeg83/eg22/eg174/bg",
  "20/7fffffffffbg19/7g27/bg17/bg32/7g12/7fffff7g22/7ffbff7g44/bg10/ebfbf7fbfff7g28/eefff",
  "fbbfffffffbffeg26/bg50/eefffffffbffbg46/eg23/7ffffff7g59/eg10/effeg12/"]

/-- Packed bitset 12 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask12 : Nat := sunMask% [
  "ffabg11/efffffffff7ffffbg32/affffffffbfaffff6fffffef6ffbfffffbf33g20/bfafffbff7fff7fbg",
  "20/7ffff7g45/7f7g13/7fffffff7ff7ffff7g12/77fff77fffff77f7ff7ff7g16/eg17/afbfffff3f7fff",
  "3g10/33fffffff7f233ffff3g10/abbfff7fff7ff7bg19/7ff3ffff2bffffefff7fff3ffffbffffbbbfffe",
  "bffffffff7ffffffaaffffbbfffffffbffffffff6f32fffffffffeafefff62efffffffbafeffffffffafeb",
  "f76fffe7ff67g15/bbfffffffffbfffffffbffffffaebbbbg26/bg11/b3f33fffffffbbbbfffff337fffff",
  "fbbbbbg13/bfff73bf37ffffffff3ff3b7ffffff3fb33f3bff3ffffffbfffbbbfbeafffffffffeg12/efeg",
  "14/afbbffffffffbbfbfffffbbffffffffabaffffffffafebbfffffbffffbffffffffaffbffaaefbffabff",
  "fbffbg10/aebffeg16/effeg22/7effffffffaebeffff37g17/7ffaff7fffff7g14/afbfff66f6fffa3fff",
  "ff77ffbffffffffeg23/bbfffffffff7g11/bbfffffffff73f3g15/bbfff7ffffff7fffffff3g15/bb3fff",
  "ffffffbbffff7bffffbf3fffbbbg12/7g12/bfffb7ff7bffffffffbfbbbfffffff37b3g20/3bf3b7bf77f7",
  "7ff7f3f33fffffffff3f3fbbbbbfb77ff7fbbffbffbfbfbffffffbfbg10/efefefffffffbg29/efafaffff",
  "fag18/bag10/bfbg10/efefefefafbfeg11/bfffbfffafag17/effefbaffefbfffff3g11/7affffffff73f",
  "ffff33ag10/bbff7f3g12/afff33g10/abafffffffff33fffffbffffbfbffffbbg20/bfbffbaf3ag13/ef6",
  "7g10/63efff33bg13/affbafbf73bfffffffff6bffffffffef6fefabafbfea33ffffffffbfbfbffbfbabff",
  "bg29/7g20/33fffffff7ffffffffbbbbfff3ffff7ff7ffffffffbfbbg20/73f3fffff7g16/bg20/bg30/7f",
  "bff3g19/73ffbfffffbffffff7f3g10/7ffffffbfffffffff7ffffff7fff3ffbffbbfbg27/bfffbg11/3ff",
  "fffff3f3ff3g17/eff7f7e3fffbf3ffff2bfbfffffffffbfffbabffffb3fbfffffff3ffffffbffffbbbffb",
  "g10/efe6ffffafffefafbff7g20/bfff33ffff66g42/bffbbabfebefffe33fbfffbg10/bbbg306/bbfffbf",
  "fffff3fff3fffffffbbf73bffffff33f7b7fff7f3g14/3f3bbbf737f7ff7fbf3f3fffffff3bf73bffffff3",
  "3f7fffbff3ff3fff7ffffffffeefffffffffeeffffeeffff7eg28/e6e7ffff67fffffffffeg16/7ff7fff6",
  "67g14/76efff6f7fffff77g25/7g15/bf3fff3fffffffb3f3ffffffffb377fffff7g15/3ff3f3bf73fbfff",
  "7g13/3ff33f77ff7fffffbffffffffbfbfffffffffbg10/7efef6fabffaffbffa7ff7fffffffffefeg17/6",
  "fag11/eg17/ag13/afef272g11/bf7fffffff7ffbffbg208/7g17/bg11/7fff7g25/7g17/bfbbeg10/eefe",
  "fbfeffff7efffbg11/b3ff7g17/eg11/eff27f7fbafffff6ffffbf7f7fffffffb3ffffff7f6fffffffbfff",
  "fffbffffffffefffeefffffffffefee7fffffff7ef6eg25/6ff6effff7fffffffffefeg10/ef7ffffffff6",
  "f7g16/eeg11/7g10/efeg15/effbbfffff3g17/7g10/bbfbg22/7fffbff6g20/73fffbf3fafbf3f3ff7ff7",
  "fffffbfbffbbfbg20/efeeffffafffff7fffffffbfffbaffffff3ff3fbfff2fag14/3f3bfff63bbffffaff",
  "23g11/23e7f6e6f3faf2f3ff73ffffbfbfffffffffeffffffff7efee6bffffff7bffe3ff77fffffffbfff7",
  "effffff33326ffff676fffffffbbfeef63fff3bf7f7ffffffbfbfeffffffff2ff77ffffffbafbff3bfffff",
  "7fff7ffbeeeg25/7g37/7g15/7fffffff7fff7ffffff77g15/77g27/"]

/-- Packed bitset 13 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask13 : Nat := sunMask% [
  "bfabg11/efffffffff7ffffbg32/affffffffbfaffff6fffffef6ffbfffffbf33g20/bfafffbff7fff7fbg",
  "20/7ffff7g12/7ff7g29/7f7g13/7fffffff7ff7ffff7g12/77f7f77fffff77f7ff7ff7g16/ag17/afbfff",
  "ff3f7ff73g10/33fffffff7f233ffff3g10/abbfff7fff7ff73g19/7ff3ffff2bffffefff7ff73ffffbfff",
  "fbbbfffabffffffff7ffffffaaffffbbfffffffbffffffff6f32fffffffffaafefff62efffffffbafeffff",
  "ffffafebf76fffe7ff67g15/bbfffffffffbf77ffffbffffffaebbbbg26/bg11/b3f33fffffffbbbbfffff",
  "337ffffffbbbbbg13/37ff733f37ffffffff3ff337ffffff3fb33f3bf73ffffffbfffbbbfbeafffffffffe",
  "g12/efeg14/afbbffffffffbbfbfffffbbffffffffabaffffffffafebbfffffbffffbffffffffaffbffaae",
  "fbffabfffbffbg10/aebffeg16/effeg22/76ffffffffaabeffff37g17/7ffaff7fffff7g14/afbfff66f6",
  "fffa3fffbf77ffbffffffffeg23/bbfffffffff7g11/3bfffffffff73f3g15/bbfff7ffffff7fffffff3g1",
  "5/3b3fffffffff3bffff7bffffbf3fffbbbg12/7g12/bfffb3ff73ffffffffbfbbbfffffff3733g20/33f3",
  "b3bf77f37ff7f3f33fffffffff3f37bbbbbfb77f77fbbffbffbfbfbffffffbbbg10/efefefffffffbg29/e",
  "fafafffffag18/bag10/bfbg10/efefefefafbfeg11/bfffbfffafag17/effefbaffefbfffff3g11/7afff",
  "fffff73fffff33ag10/bbff7f3g12/afff33g10/abafffffffff33fffffbffffbfbffffbbfbg18/bfbffba",
  "f3ag13/ef67g10/63efff33bg13/affbafbf73bfffffffff63ffffffffef6fefabafbfea33ffffffffbfbf",
  "bffbfbabffbg29/7g20/33fffffff7ffffffffbbbbfff3ffff7ff7ffffffffbfbbg20/73f3ff7ff7g16/bg",
  "20/bg30/7fbff3g19/73ffbfffff37fffff7f3g10/7ffffffbfffffffff7ffffff7fff3ffbffbbfbg27/bf",
  "ffbg11/3fffffff3f3ff3g17/eff7f7e3fff3f3ffff2bfbfffffffffbfffbabffffb3fbfffffff3ffffffb",
  "ffffbbbffbg10/efe6ffffafffefafbff7g20/bfff33ffff66g42/bffbbabfebefffe33fbfffbg10/bbbg3",
  "06/bbfffbffffff3fff3fffffffb3f73bffffff33f7b7fff7f3g14/3f3bbbf737f7ff7fbf373fffffff33f",
  "733ffffff33f7fffbff3ff3fff7ffffffffeefffffffffeeffffeeffff7eg28/6667ffff67fffffffffeg1",
  "6/7ff7fff667g14/76efff6f7fffff77g25/7g15/bf3fff3fffffffb3f3ffffffff3377fffff7g15/37f3f",
  "3bf73f3fff7g13/3bf33f77ff7ffbffbffffffffbfbfffffffffbbfffffffff7efef6fabffaffbffa7ff7f",
  "ffffffffefeg17/6fag11/eg17/ag13/2fef2727fffffffff7bf7fffffff7ffbffbg208/7g17/bg11/7fff",
  "7f7g23/7g17/bfbbeg10/eefefbfeffff7efffbg11/b3ff7g17/eg11/eff27f7fbafffff6ffffbf7f7ffff",
  "fffb3ffffff7f6fffffffbffffffbffffffffefffeefffffffffefee7fffffff7ef6eg25/6ff66ffff7fff",
  "ffffffefeg10/ef7ffffffff6f7g16/eefffff7fffff7g10/efeg15/effbbfffff3g17/7g10/bbfbg21/77",
  "fff3ff6g20/33fffb33fafbf3f3ff3ff7fffffbfbffbbfbg20/efeeffff2fffff7fffffffbfff3affffff3",
  "ff3fbfff2fag14/3f3bfff63bbffffaff23g11/23e7f6e6f3faf2f3ff73ffffbfbfffffffffeffffffff7e",
  "fee6bfbffff7bffe3ff77fffffffbfff7effffff33326ffff676ffffffbbbfeef23f7f3bf777ffffffbfbf",
  "effffffff2ff77ffffffbafbff3bfffff7fff7ffbeeeg25/7g37/7g15/7fffffff7fff7ffffff77g15/77g",
  "27/"]

/-- Packed bitset 14 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask14 : Nat := sunMask% [
  "ffabg11/eg14/bg41/bg17/bg31/ag33/7g52/7g24/7ffff7g18/7ffffff7ffff7g163/ebg21/bbg16/7g2",
  "9/bag16/7fffffffeg17/bg56/bg14/bg19/7ffffffbbfbg14/bffff3ffbfffffffff7g17/3bg13/bfbfbe",
  "g23/eg18/bg19/bffffffffabg19/bg13/bfffffffefbg21/afbffeg106/bfbg55/bg21/bg29/bg35/bg11",
  "/bg32/7g17/7g14/bfbg43/7ffffffbbfffffffffbfbfffffffbf7ffffbbg41/bg39/ag30/bfbg42/bfbg1",
  "7/effeffeffeg20/eg17/eg29/eg15/eg52/bfffffeffeg15/eg53/eg11/eg10/abg20/bffbg68/bffbg20",
  "/bffbg21/7fbg164/bg76/eg12/3ffff3bg11/bg34/bbffbg10/effeg47/eg42/bffbffbffbffffebffbg3",
  "28/bffffff3g16/bg43/7ffffbfbfffffffffbg12/7g196/7g12/7fbg44/bg17/3ffbff7g30/bg10/7ffef",
  "6ffbffbffbffa7g14/eg31/eg17/ag18/7g12/bg450/eg12/ef7fffffff7fffeg68/eg18/eg23/eg21/bff",
  "fff3g17/7g65/bfffffffafbf3fbg16/bbfbg20/eg26/bg17/ag24/bffffafffbg11/bff7fffffffafffbg",
  "32/efefffffff7bffebg16/eg17/6g30/bg12/bg11/bfbff7g13/bg94/7g52/"]

/-- Packed bitset 15 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask15 : Nat := sunMask% [
  "g15/eg14/bg32/affffffffbfag15/bfffffbf33g20/bfag33/7g50/7g26/7ffff7g24/77f7ff7g180/baf",
  "fffbbfffffffbffffffff7ffag16/7bffffffffbafeg22/6g17/bg24/ag31/bg12/7f37g16/37fffffffbb",
  "fbg14/bg17/7g11/7fbf7f3bg13/bg30/eg16/bbg17/bfffffffffabg19/bffffbg11/bffffefbffabfffb",
  "ffbg10/aeg64/b7g46/bfff7ff7fffabffffff7g35/bbfffffffff7g11/bbfffffffff77f7g15/bbg18/3g",
  "15/bg11/bbffff7g26/7g17/7ff7g11/bfbfffffff77g34/7ffffbf33g11/bffbffbfb77ffffbbg41/bg70",
  "/bfbg42/bg22/efbaffffbfffff3g11/7affffffff77fffff3g13/bg17/afff33g10/abg10/33fffffbg58",
  "/7g17/3g58/bbg74/7g17/bffbg20/bfbbg21/bfbg210/3fffffffff7ff7g36/bfbfffffffffbfffbfffff",
  "ff3fffffffff3g11/bg23/efffffeffff7g24/7fffff7g43/bffbbfbffbeffff33fbfffbg324/bffffff3f",
  "ff3g10/77fffffff7ff7f7g31/7ffffbf3fffffffff3fff3ffffffff7f7ffffff3g185/bf3fff3ffffffff",
  "7f3fffffffff77ffffff7g26/bg17/3ffb3f77g40/7ffffffbbffaffffff7g46/eg17/ag18/7bg11/bg224",
  "/7g33/7g25/7g17/bg170/7fffeg25/7g18/eg23/6g18/eg51/3g17/7g71/3fbfff7fbfffff7g10/bbg22/",
  "effeg10/7g12/affffff7ff7fffff3g26/bfffffff73g11/b7f7fff7f3faf7fbfff7g28/eeg13/bg15/7ef",
  "fffff777f7ffff77ffffffffbbfeeg18/bfffeg11/7fffffffbbfbg16/beeg64/7g27/7ffffff77g15/7g2",
  "8/"]

/-- Packed bitset 16 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask16 : Nat := sunMask% [
  "g15/eg69/efeg68/7ffff7g47/7g24/7ffff7g24/77g169/bg21/bg17/7g29/bg11/bfeg98/bbfbg19/7ff",
  "ffffbbfbg14/bfffffbg23/3g22/bfbfbg39/bfbg43/bfffffbg13/bfffffffffbg23/bg19/eg65/ag23/a",
  "fbg77/bg29/bg35/bf3g29/bg12/7g17/7g12/bfbfbg36/7bffff7fffff7g12/3fbfffffbfb77g22/bg24/",
  "bg58/bag10/bg20/afbfeg21/bg17/efffffeg23/eg17/eg29/eg15/efeg174/bffbg68/bffbg20/bffbg2",
  "0/77g166/bg76/eg12/3ffff2bg11/bffffaffffff7g22/bbffbg61/eg42/bffbfabffbg25/bg306/bbfff",
  "bg60/bbg22/bbfffbfffffff3g35/eg11/7g95/7g64/b3g40/3fffffbg17/3ffbff7g41/7efef6fafffeff",
  "fffe7g12/eg33/eg17/eg13/efef67g317/bg12/eg11/7ffffbg11/b3g40/bag23/7g59/7fffeg113/eg43",
  "/7g65/3fffffffbfff3g21/bg47/eg17/eg29/eg18/7fffff7g26/efffffffffefffefffffff7fffeg12/b",
  "ffffeg17/6g18/3g11/bg12/2g10/bag47/7g118/"]

/-- Packed bitset 17 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask17 : Nat := sunMask% [
  "g25/7g72/77g29/7fff7g75/7g13/7g10/7ffff7g24/77f7ff7ff7g16/eg71/afffff7g35/2fffffeg17/b",
  "fffffebffffffff7ffffffaaffffbbg16/6f32fffffffffeefeffff3ffffffffbafeg11/bf7ffffe7fff7g",
  "15/bg10/bg14/aebffbg41/bg18/77ffffffbbfbg14/bfffffbff7ffffffff3ff3f7ffffff3ff37f3bg15/",
  "bfbfafffffffffeg14/eg14/efbg18/bfffffffffafag11/bbfffffbffffbffffffffaffbfffaefbffabff",
  "fbffbg10/eebffeg16/eg62/7g26/afbffff6f6fffafffffff7ffbg32/bbfffffffff7g12/bfffffffff77",
  "f7g15/bbfff7g14/3g15/bb3fffffffffbbffff7bffffbf3ffffbg13/7g17/7ff7g11/bfffffffff7g23/3",
  "bffb7fffff7ffffffff7fffffffff3f3ffbffbfb77ffffbbfffffbfbfbg19/efefffffffffbg58/bg13/bg",
  "18/ag15/bfffbfffffbg17/effeffeg22/7eg16/7eg29/efff77g12/eg56/bffbg15/7g11/7g25/bfffffb",
  "g21/7g10/b3g16/bffbbffbg50/77g16/bfbbfffbg16/bffbg20/73fffffff7g16/bg20/bg56/3ffbfffff",
  "bffffff7f3g27/7g10/3ffbg33/bfffbg24/7g22/7f3fffbf3ffff2bg11/bfffbafffffbg17/bffffbbfff",
  "bg29/7g24/7fffff7eg45/bbeffebfffff33fffffbg324/bg21/77fffffff77f7f7fffff7g14/3f3bbfffb",
  "fffffffff3fffffffff3ff73bfffffff7f7ffffff3ff7fff7g162/7g15/bf3fff3ffffffff7f3fffffffff",
  "777g21/3ff3f3fff3fbg23/7fff7g14/bfbg20/7efef6fabffaffbffa7g12/eg21/eg11/eg17/ag13/efff",
  "67g12/bf7g10/bffbg208/7g33/7g25/7g19/bfeg10/effefffeffff7ffffbg12/7ff7g29/eff37f7fbg11",
  "/bf7f7ffffffff7ffffff7f6fffffffbffffffbffffffffefffeeg21/7ff6eg25/6ff6effff7fffffffffe",
  "feg21/6f7g16/eeg11/7g12/eg43/7g65/3fffffffbfff7fbfffff7fffffbfbffbffbg23/eg10/7g12/eff",
  "ffff7ff7fffffffeg14/7f7g12/eg15/77f7fff7f7fff7g32/efeeg16/77g19/777e6fffff77fffffffbbf",
  "eff73fff3g11/bfffeffffffff2ff77ffffffbafbfffffffff7fff7ffbeeg26/7g53/7g18/77g16/7g27/"]

/-- Packed bitset 18 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask18 : Nat := sunMask% [
  "g12/7fb2fffffffff3fffebbaefafffffff733ff3f6ef2ffffffbbfaffffffffbbaffag12/bffffff766g2",
  "0/33affb3b67fef7ffffff66f6g30/7ffff7ffffff7g11/77f7fff7f7g15/7g10/7ffffff7g17/7ffff77f",
  "7ff7ff7fffff7f7g26/aafafefffe7e66f2ffbfff7733ff7f2ef2feeefe7ff2fffffffffeafffff7ffeg24",
  "/7ff2faf6fbf276effb7ea6f6f6f2f7feaafeg12/7bf3fffaabfefbbffefbaefeffffff766g11/eefe33f3",
  "ffffffffbaabg14/3fffff76f6g14/befafeffffff7e66fefff6fffeeffeg12/7bbf7ffffffff7ff7fbfbf",
  "fbfbbfffffbbffbfbffbffffff33f37fffffffbbfbffff7f7bffffffbbff7g13/3ff373ffffff77bf7b3b3",
  "7fffffffff7f3f3g12/7afffffaaaabfabf2b7ee667bfbffbfeaabfbfbffb7ff77fbbffefffffffffabaff",
  "7ff7fffffff33ff3g13/3fff2fb2fe6333a3a33b37b7fffffff7f2e3g14/bffffeaabffabfbfbb2f3ffbff",
  "fffffe3ffffefffeeeffb2fa7g17/3fffffffbfff3fff7e7fffffffbffa3ff6fe7ff6abffbb3f3ffafafff",
  "f2abg16/3bffffbbbffffffff77f3bfffffffffbg10/7f7g12/bffbbfff7g13/bg13/bff3b3ffffffbff3b",
  "7bf77b7fff3f3ff73bg13/7ff7fffffffff3fffb7b3ffffbbfff7733ff7f7ffff7g23/33ffbffffff73fff",
  "ff777g11/3fbbbfbfb37b7ff3b37fffffffff7f3fbg12/7abafffffffffbbfffff7ef6bbbffbg13/efef6f",
  "ag11/ebbfag19/eg10/3ffafa7efeff7ffff77bbef6fafff3g18/7effaffeefbaf7ffaffe67a2ffffffffe",
  "faf7f6efaf7f7f776f3fffffffffeefaag16/bf7777ffffffff7ff2a276faff76f7e77f6fa7f6faf2f76fa",
  "3g25/bfffbg13/7777fff3ff3fffffff3f37g14/37f7bg13/7ff7g10/3fff3fb7bfff7f7fb3ff7f7f7fff7",
  "3ff3g13/bbbfffbbbfffbbfffff3ff7fbbfffffffffbfffff77ffff33g10/bfbbfffb3g15/777g21/73fbf",
  "f7f7ffffffff7g18/7fbffffffffbffffff7fefffbfbffb7f2fff3f2ff2ffffff7g16/eff3ffaffffffbff",
  "fff7f6fffffffff3ffff2ffffffbfaffb3f7ff7fffff2g36/baffaebbbfffffbf7fbfbffefefff6g12/beb",
  "ffffa3f3g14/effefffffffbfffae7ffff63aff27fabf37fafffeffffa6g20/ebafffff6eff7773g14/3ff",
  "7ffff77ffff6g15/bfbag14/7g12/baefffbfffff333g15/7f6g12/7fff7ffffffff7ffff7fff7fffffff7",
  "7ff7g17/7g14/7ff7fffffff77g16/7fffff7fff7ff7ff7f7f7f7ff7g22/7ee67ffefefefefffeg18/7fef",
  "f6f7fff776f7g16/7f7fffffff76ff7f76ff7g16/e76fffffffe6e7ff6f6f6g20/bf3ffbfffbffffff3bbf",
  "3fbbfffb7f777fffffff77f7f733f7g16/3f3bfffffff7ff7ff77fffffffff3ff733fffffff3f7fffb7737",
  "f3f7f7f73fb3g156/7eb23fffeeffffffbf3a273fbbbfff76223f3f2fff77f7ff76f6g15/2bf3fffffffbf",
  "ff3g13/3ff23f76fe7g14/2f2fff762bg20/abffaffffff7e7ff6bbbffb7e7fff7ffff2ffffff32g10/bff",
  "ffag12/3g17/3ffffb32fff6ffffff3bbff7fafffaf73ff2g156/7fff3ffeefbfffff7g21/7fffffffff7e",
  "ff7g17/bg11/3f7e6g21/3fef7ffffffffefffffeffbg20/eeffef6ffefffefeeg14/6ffefffffff6ff7g1",
  "1/eff67f7efffffff6fffff77f7g12/effff6effffffff7g10/6ffeg26/6fffefeeeg21/6f6f6f7f6fffff",
  "ffffeeg22/e6eg17/efefffff7ffe6f6fefefef6fff6g13/bfbfffffffff3fffbg18/3fbfffffffffbbg10",
  "/bbbffbff7g15/77f7ffffffff7ff3fb73fbfff7fbfb3ff7fffff3fbf733fbg12/7fb3fffeeefef6fffffe",
  "6e7affbffbfeafffff7fff77f6fe36f27g15/3f7bffffffbeffff77677fffffff3ff37b76fe7e3fa37b3e6",
  "67efefafaf733fbg15/aaffffbbfffffffbabeafffffffffbfbfbffefefffeeebafbffffffffbabfaefabf",
  "bfffffffbaffbg16/aaffafbefbafbbffffffffefefefebeaeg20/effeffffff7eeffefffffffef6ff7f6e",
  "ff7ee7fe7ff7fffffffffefffefeg10/7effff7f66g17/efefffffffeeg11/77ff"]

/-- Packed bitset 19 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask19 : Nat := sunMask% [
  "g12/7fb2fffffffff3fffebbaefafffffff733ff3f6ef2ffffffbbfaffffffffbbaffag12/bfffff7766g2",
  "0/33affb3b67fef7ffffff66f6g30/7ffff7ffffff7fffff7fffff77f7fff7f7g15/7g10/7ffffff7g17/7",
  "ffff77f7ff7ff7fffff7f7g26/aafafefffe7e66f2ffbfff7733ff7f2ef2feeefe7ff2fffffffffeafffff",
  "7ffeg24/7ff2faf6fbf276effb7e26f6f6f2f7feaafeg12/7bf3fffaabfefbbffefbaefeffffff766fffff",
  "ffff7feefe33f3ffffffffbaabg14/3fffff76f6g14/befafeffffff7e66fefff6fffeeffeg12/7bbf7fff",
  "fffff7ff7fbfbffbfbbfffffbbffbfbffbffffff33f37fffffffbbfbffff7f7bffffff33ff7g13/3ff373f",
  "fffff77bf7b3b37fffffffff7f3f3g12/7afffffaaaabfabf2b7e6667bfbffbfeaabfbfbffb7ff77fbbffe",
  "fffffffffabaff7ff7fffffff33ff3g13/3fff2f32fe6333a3a33b37b7fffffff7f2e3g14/bffffeaabffa",
  "bfbfbb2f3ffbfffffffe3ffffefffeeeffb2fa7g17/3fffffffbfff3fff7e7fffffffbffa3ff6fe7ff6abf",
  "fbb3f3ff2faffff2abg16/3bffffbbbffffffff77f3bfffffffffbg10/7f7g12/bffbbfff7g13/bg13/bff",
  "3b3ffffffbff3b7bf77b7fff3f3ff73bg13/7ff7fffffffff3fffb7b3ffffbbfff7733ff7f7ffff7f7g21/",
  "33ffbffffff73ffff7777g11/3fbbbfbfb37b7ff3b37fffffffff7f3fbg12/7abafffffffffbbfffff7ef6",
  "bbbffbg13/efef6fag11/ebbfag19/eg10/3ffafa7efeff7ffff77bbef6fafff3g18/7effaffeefbaf7ffa",
  "ffe67a2ffffffff6faf7f6ef277f7f776f3fffffffffeefaag16/bf7777ffffffff7ff2a276faff76f7e77",
  "f6fa7f6f2f2f76fa3g25/bfffbg13/7777fff3ff3fffffff3f37g14/37f7bg13/7ff7g10/3fff3fb7bfff7",
  "77fb3ff7f7f7fff73ff3g13/bbbfffbbbfffbbfffff3ff7fbbfffffffffbfffff77ffff33g10/bfbbfff33",
  "g15/777g21/73fbff7f7ffffffff7g18/7fbffffffffbffffff7f6fffbfbffb7f2fff3f2ff2ffffff7g16/",
  "eff3ffaffffff3fffff7f6fffffffff3ffff2ffffffbfaffb3f7ff7fffff2g36/baffaebbbfffff3f7fbfb",
  "ffefefff6g12/bebffffa3f3g14/effefffffffbfffae7ffff63aff27fabf37fafffeffffa6g20/ebaffff",
  "f6eff7773g14/3ff7ffff77ffff6g15/bfbag14/7g12/baefffbfffff333g14/77f6g12/7fff7ffffffff7",
  "ff7f7fff7fffffff77ff7g17/7g14/7ff7fffffff77g16/7fffff77ff7ff7ff7f7f7f7ff7g22/7ee67ffef",
  "efefefffeg18/7feff6f7fff776f7g16/7f7fffffff76ff7f76ff7g16/e76ffffff7e6e7ff6f6f6g20/bf3",
  "ffbfffbf7ffff3b3f3fbbfffb77777fffffff77f7f733f7g16/3f3bfffffff7ff7ff777ffffffff3ff733f",
  "ffffff3f7fffb7737f3f7f7f73fb3g156/7eb23fffeeffffffbf3a273fbbbfff76223f3f2fff77f7ff76f6",
  "g15/23f3fffffff3fff3g13/3ff23f76fe7g14/2f2fff762bg20/abffaffffff7e7ff6bbbffb7e7fff7fff",
  "f2ffffff32g10/bffffag12/3g17/3ffffb32fff6ffffff3b3ff7fafffaf73ff2g156/7fff3ffeefbfffff",
  "7g21/7fffffffff7eff7g17/bg11/3f7e6f7g19/3fef7ffffffffefffffeffbg20/eeffef6ff6fffefeeg1",
  "4/6ffefffffff6ff7g11/eff67f7efffffff6fffff77f7g12/effff6effffffff7g10/6ffeg26/6fffefee",
  "eg19/7f6f6f6f7f6fffffffffeeg22/e66g17/efefff7f7ff66f6fefefef6fff6g13/bfbfffffffff3fffb",
  "g18/3f3fffffffffbbg10/bbbffbf77g15/7777ffffffff7ff3fb73fbfff7f3fb3ff7fffff3fbf733fbg12",
  "/7fb3fffeeefef6ff7ffe6e7affbffbfeafffff7fff77f6fe36f27g15/3f7bffffffbeffff77677fffffff",
  "3ff37b76fe7e3fa37b3e667ef6f2faf733fbg15/aaffffbbfffffffbabeafffffffffbfbfbffefefffeeeb",
  "afbffffffffbabfaefabfbfffffffbaffbg16/aaffafbefbafbbffffffffefefefebeaeg20/effeffffff7",
  "eeffefffffffef6ff7f6eff7ee7fe7ff7fffffffffefffefeg10/7effff7f66g14/7ffefefffffffeeg11/",
  "77ff"]

/-- Packed bitset 20 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask20 : Nat := sunMask% [
  "g12/7g12/3ffffbfbg15/7f7fffffffffbffaffffffffbbag15/bffffff766g20/33afff3f67g10/6g33/7",
  "g32/7g15/7g10/7g29/77f7ff7ff7g173/7fffbfffffbbffffbbg27/bg11/bbag15/3ffffffff6g14/bffb",
  "ffffffff7fe6feffffffffeg33/bfbg12/bg14/3ff37fffffffbbfbg14/bbg16/3fff7fffffff7fbf7f3f3",
  "g12/3g30/eg16/bbg13/bg13/abg14/bbg16/bfffbffffefbbfafffbfbfbg10/aeg23/bffffffffbffbg28",
  "/b7g50/7fe7fffabffff3f3g35/bbffffffff77g12/bg10/7f7g12/bffbbfff7g27/bfffbfffffffbffbbf",
  "bf77b7ffffffff73bg13/7g17/7bg13/bfffffffff7g23/7g11/3fffff777g14/bffbfb37b7ffbfbg12/bg",
  "17/efffffffffbbg47/bffag30/bffefffffeg10/befeg24/7fffffffffbaffffbfffffbg11/bf7fffffff",
  "f7ff7ff3g32/7ff7g11/ebg10/7ffffffbg11/bg30/bg20/7g12/3g16/7g36/bfbffffffffbg47/3g21/7g",
  "17/bfbbfffb3g39/7bfbg32/7g10/bg26/7ff7ffffff7g19/3g15/7f7g27/7f7ff7g71/7g20/7g27/bg11/",
  "3fff7fffbf77g40/efff777g18/7ffff77ffff7g47/bffffbfffff33g16/7g161/efffffffeg26/eg66/eg",
  "10/eeg37/bffffff3fbf3g19/7ff7f73ff7g16/3g10/7fffff77fffffffff3fff3ffffffff7f7ffff7f37g",
  "171/7g12/bf3f3f3g10/bff7f7fff77ffff7ff7g15/3bfffffffffbg17/3fff3f77g24/73bg20/bfffafff",
  "fff7f7g15/7g11/7g16/eg36/77g12/bff7g220/7g31/7f7g21/7fff7g17/bg24/eg26/6g25/eff7fffeff",
  "fffff7fffff77f7g17/6g23/eg170/3fffbg18/7g31/7g15/77f7ffffffff7g12/7ffff3ff7g10/77g25/e",
  "ffffffff7f7g19/7ff7ff3ff3g16/3fffffffffbfffffff6fffffffff7fff7f7fffff3fbf7fbfff7g28/ee",
  "fffffbfffffffbbg14/bg13/bg12/bbfafffbfffffffffbbg19/effffffffbbfbg17/eag24/effffff7g17",
  "/7f6g39/7fffffff76g17/eg10/eg12/7ff"]

/-- Packed bitset 21 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask21 : Nat := sunMask% [
  "g14/bg15/bfbg27/bg11/bbg16/bg30/bbfffbg186/efffefefffeg14/effefffffffffeg19/eg37/eefff",
  "ffeffefffffffeeg16/bfbfffafbfffbfffffbg24/effeg12/bg17/bg23/bffafeffffffffeffefffffffe",
  "eg17/bg17/bffbg36/bbfbg14/bbg16/bg13/bfffbfbg34/bfbbffabfafffffffbffffbg18/bfffeffffff",
  "fffbbg14/bbg16/bfffafbffeebffafffbfbfbg32/efbbffafffffbffbffbg56/bg17/bffffffffeabffff",
  "bfbg35/bg12/bbg35/bffbbg17/bg13/bfffbfffffffbffbbfbfffbg38/bfffbfbfffffbg53/bg22/bbfff",
  "bbfbfffbfbg28/abafffffffffbbfffffffffbbfffbg13/efefeg14/bbfbg30/bffefffffeg10/bffeg40/",
  "bfffffbbg58/bg17/bg17/bg38/bfffbg49/bfffbg31/bfbfbffffffffbg34/bffffffbfffffbffffbg34/",
  "bfbffffbbg40/bg54/eg17/effeg126/bg16/efffffeg19/abg38/efbffffffbg43/effffffbg44/bffag2",
  "8/eg190/eg13/eg20/effeg63/eg10/eg29/bfbg19/bg23/bg19/bffbg24/bg21/bg171/bfbg11/bffffff",
  "fbbg41/bbfffffffffbfffbg13/bfffbg62/efffffbg370/bg42/effffffffeffffffeg14/effeg25/efff",
  "efffffffeg26/eeg19/eg161/bfbfffffffffbfffbg30/bg11/bfbffbg48/bg36/efffffefffffeg28/bg2",
  "2/bffffffbeg16/bg10/ebfbfffbg32/abffffbbfffffffbafeeg18/effffeebg12/bbfbffabfffffffffb",
  "ag19/eeffbfbefbafbbg14/eg35/eeg22/eeffeg19/eg11/eg25/eg10/eg15/"]

/-- Packed bitset 22 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask22 : Nat := sunMask% [
  "g25/3ffffbbg11/7b3ffff7g12/bffffffffbbbg15/bffffff777g20/bfbfffbf7ffff7ffffff77g37/7g4",
  "3/7g10/7g29/77f7ff7g46/eg13/7f7ffffeffefeg24/7ffeg37/eeffffeeffef7g29/aeffffbfffffbg11",
  "/6eg11/eefefffbfffffffffbg16/7fffff76g29/eeffeg47/bfffffffffbfffffffbfffffffffb7ffffff",
  "fbbfbg14/bbg16/3ffbffffffff7fff7f3g14/7g30/eg15/eeg18/eg52/eefffeg18/eeg20/eafbfffffff",
  "fbg13/e7ffffefffefefffffa7g17/3g28/affffff7fffafffff7f7ffbg32/bg10/7g12/bg10/7f7g15/bb",
  "fff7g13/bg16/bbg10/bbfff7fb7fffbfbff77bg31/7g13/bbff7f7g29/bffbffffff7g20/bffbffbfb7ff",
  "fffbg30/efefffffffffbbg28/efeg16/bffbg19/eg10/bffffffffeg10/bffffbfffbg19/efffffeeffff",
  "7ffbfffffb3ffffffffeg10/7fff7g16/bbg20/7g13/bg15/effffffff7ff7fbg26/bfffbg15/77fff3ffb",
  "fffffffffb7g14/b7f7bg27/bffffff7ffff7g16/bg57/77g16/bfbbfffb7g39/73ffffff7g59/bfffff3f",
  "fbg26/7fffffffffbfffff7f7fffffffff7g17/3f7ff7fffff3g36/bfffbg11/7g12/7g22/7g25/bfffbg1",
  "1/2ffffff7g10/bg23/bfffff7ffff7f3g22/77ffff7g46/bbffffbfffff33g16/7g159/eeeg13/eg18/7f",
  "effff7fff7g30/76fffff6ff7g16/e7ffffffffeef7ff7fff7g25/bg25/77fffffff77f7f7g20/3f3bffff",
  "fff7fffff77fffffffff3fff3ffffffff3f7ffff7f37f7fff7ff3fbg158/efeffffefffffffbf3ff73ffff",
  "ffff6f3ff7f6fff77fffffffeg15/2ff3fffffffbfffbg13/bffabf7fff7g14/3fbffff76g21/ag10/7g12",
  "/effff7g65/7g193/eg29/7g13/7g17/bg11/bfff6g23/ef7g17/bg20/eeffff7g24/6g13/7g14/67f7g14",
  "/77f7g17/6g23/eg193/7fbg29/7g27/7ffffffffbfffffbff7ffffffffbfbg26/eg13/7fffffffffeg18/",
  "a7g15/3f7bffffffbfffffffff7g10/b7f7ffe7f3faf7fbfeffefffbfbg21/eefffffbfffffffbbg25/eeg",
  "13/bbbfbffebfbfffffffbag20/bfffffffbafbg17/eeg21/eg24/6ff7f6eg38/7fffffff66g17/eg10/eg",
  "12/7ff"]

/-- Packed bitset 23 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask23 : Nat := sunMask% [
  "g14/bbg15/bbffbffffffffbg16/bg11/bfffbg44/bg186/efffefffeg20/effefffffffffeg19/eg27/ef",
  "ffffffffefffffffffefffeg21/bfbfffafbfffbfffefbg12/eg11/eefeg12/bffbg14/bg23/bffafeg11/",
  "efffffffeeg38/bfbfffffffbg14/bbg10/bbfbfffffffbffffffbbg16/bffbg13/bbg14/bg30/eg15/eeg",
  "18/eg47/effffeefffeg40/efabffffffffbbffffbfffffffefffffffffefefffefeg30/bg16/bg10/ag10",
  "/afafffffbg23/bbg52/bbg17/bg28/bbfffffbffffbfbfffbg34/bg12/bg34/bffbg27/bffbffffbbfbff",
  "fbfbg28/abafffffffffbbfffffffffbbfffbg13/efefffag12/bbfbg30/bffefffffeg10/bffffafffbg1",
  "9/efffffeg24/eg16/eg50/eg15/efeffeffffffeg28/bfffbg20/bg10/bg17/bfffbg27/bfffffffbffff",
  "ffffbg28/bbg11/bfffffbg39/bfbffffbbg40/bg63/bffbfffffaffeg29/eg38/affbg48/bfffffbfffff",
  "ffbg14/eg12/bfbg37/effffffeffffefffbg50/bg14/bg258/efffffffeg20/eg77/eg29/bfbffbg16/bb",
  "g23/bg18/bffbg24/bg12/bffffffffbg170/ebabg11/bfbfbg10/eeeffbg12/efeg15/eg10/bfffbg13/b",
  "ffabffffeg15/effffffeg22/bg16/bbg22/bag28/bg17/bg198/eg41/eg60/eg10/efffffeg23/effffff",
  "ffeg21/effefffffffeg56/eeg19/eg161/bfbfffffffffbfffbg18/bfbfffffffffbbg10/bfbffbg33/bg",
  "13/bbffffffffbg29/eg13/bffffffffag15/bffeg16/bffbffffffbg17/bffbfffffefebfabfbbg10/aff",
  "fbg17/abfffffbfffffffbbg16/bfffffffffefbag10/bbbfbffebfffffffffbaffbg17/affffbefbafbbg",
  "14/eg47/efeg10/effeg19/eg11/eg25/eg10/eg15/"]

/-- Packed bitset 24 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask24 : Nat := sunMask% [
  "ffffff8df8888dbf8a9d999fcdfddc9dfd99ffffffbf9cff8df88fafbaaead9f8f8df8c88df888fdb8f8ff",
  "ffff8d9889ffffffddf88fffbafafd9f8efd9988afbfaafd9f88efffeeffffff8cf8f8g12/8c89f98ccdf8",
  "bf99f99ff8ff8ca8f8aeabfa8c8fff8f98f8fffffffc88f8ffffffac88f9ffffffccf8fafffffffd98faac",
  "89f88fbfffcfccfceeeffeffffffccfcfccccecccfccdfcccdecccfcccdfccefefeeffccecccffffffccff",
  "cfccccccccccccfdddfdg24/eeeeeecddcceeccdcccfcfcecdcccceeefeeffffff8cfff89dcaf88caaff8c",
  "8bfa9ddff99f8af98f8fffffaaf8beaafaffffff8c9ef89c8af8ff8af8ffffff8f8ef9ffffffccfafaffff",
  "ff8d9afaff8bf8cfcffeffffffeeeffeffffff8cf8888caa888ca88fcca9888cecf89fa8a88fe8ff8ca888",
  "aeffaefcaf8f8cafcbafaaaafea8ffffffff8ce88dfffffffcfa8abfeaaa8db98eecaf88afafaa8cb988ef",
  "ffeg20/c888ffc8989fcdc8dff88a9ff88fffdb999fefaabfd8f8ffe88e9fc88f9fc88f9fffffffc88f9ff",
  "fffffdfddffeaaabfd988bfc8d99ff9f9bfcd8c9feefefffffffccfcccccfeccfc888f8c89888cec889f88",
  "a9efacff8ca888aeaaaacc8f8fffffffaebaaafeaafaffffff8c9889ffffffccf88abfbbff8d9a8afeabba",
  "9f9f9b8cc888efffeeffffff8cff888cca888cca8f8ccda8cccca89fc8afffffff8ce888fefaaa8cef8f8c",
  "c8c8acc888fcccfeffffffaeefabffffffccfa9baeeaaa8ddfffacc988afcf8a8cc8c8feefeeg12/9f8af8",
  "9d889f9d89c89dcf88bfbaaa9fc8fffdb999bfaaea9d8f8f9d88cabd8888fd88f8ffffffbd8889fffffffd",
  "f88affaaeadddccebd8988bf8f8f9d888cffefeeffffff8cf8cf9cba88ffffff8cb998ffffffbfbfaafff8",
  "ff9db999aefaaa8cbf8f8cbae88cbaf8fcb8f8ffffff8cb889fffffffcf88aaebafacdfccfeebbea8fbf8a",
  "9cb888eeffeeffffff9ff9f99d9fdbdd99ff9d99999fdd999f99b99f99ff9db999bfbbfb9d9fff9d99dbg1",
  "8/bf9999ffffffddf99bbfbbbb9d999bbd99d99fbf9b9d999bg12/8cff88fc8a88ffffff8c8b88ffffff9f",
  "a8a89f99ff8ca888ffffff8cff8f8e98e88f8f88fc98faffffff8c88f9ffffffeefaaeaeaaff8d988affff",
  "ffafaffa8c8a88efefeeffffffaeffaefc8ffcec8f8faf8f8eaccf8cff8fafafafffacaf8cbeaffeac8f8f",
  "ac8fccbc8fbcfeaffeg18/ecffaeffbfbfffffffaeafaeffffffeccfcceeffeefffffffeff88fefebafeae",
  "affeafaaffccc8ff8ca8fffffffeaeaafffffffe8fffff9cf8fe8f88fe9cfcfffffffe8e8ffffffffefe8b",
  "ffaeaaff9d8afe8d89ff8f8afffffffeefeeffffff8cf8fcaefffeffffff9db9fd8dfcffffffffbf9dff8c",
  "b8fcaebafeff9fff9d99fd8c99fffebaffffffffccddfdfffffffcf8ffaebafe8d98feae99fcafbffeffff",
  "ffeefffeffffff8cff988c8f889c8f9f8c8f888ccf88bf8fa88f8fff8caff8ffbfbfac8fff9e8fca8c8f8a",
  "fc8ff8ffffff8daffbffffffefffaaaeafae8d9ffebddfb9ffffffcc9f88eeeffeffffff8cfc8d8c8a898c",
  "888fec8f898ccc8b9fc8a98f88ff9fff8daeaaabccaf8fffffffccdcfdfc88f9ffffff8cac89ffffffccf8",
  "8fafaaeb8d9f8bae8d89cfcfab8f8f89g12/cff8cf8f8acc8f88ff8f9bc89fccc89f88e8cfccff8fafc8ff",
  "ffffff9fdfcfccceff88cfff8af8ffffff8fccc9ffffffcff8cfffefeeaffaebffffff8f8fca9f99d9g12/",
  "cefccc8e8a888ea89fceedfcffffff9ff8afafaaff8eb888bffaae9f9fffaeaaeffffffffe88f9ffffff8e",
  "8889ffffffeef88aaeaaea8f9c8aaea9889fdf9bcecccceeffeeffffffbdf9d9dd9b9fffffffdd9999fddd",
  "999f99f9bfbbff9df999bffbbbffffff9d99f99f999dfd99f9ffffff9df999ffffffddf99bffffff9f999b",
  "bfbbbb9f9f9b9ddddg13/8cf8af8c8bafcccceffc89afccfdef9f88efcfecff9cf8afaefaafcc8fff8cc8e",
  "f8c89affc88ffffffff8f88afffffffccfaaffeaaafcddceffd9fbf8f9faffcccefeeefffffffffbcffc9g",
  "13/c8fc9fcffd8bf8fefbfcfffbeafeaffffffbf8fcfbc8fe8fffffffc8ffdffffffbddfd9fffffffdffdb",
  "beafeafddfcebcfff8bf9fdbfcffc8feefeeg12/9dfbdbacf8cf8cf9c8affeea9ff8e88ff8ff8cf8c8eefe",
  "ee8cffcf8cfccf8cf9c8fcfff8ffffff9df9f9ffffffccf8cafffbfb8df8ceacf9c8ffffea8cf8c8eeffee",
  "g12/8c9af98c8affcccdfcffffff9f88f88f88ff8ca8f8aeaafffc8fff8c88f88cf8fffc8af8ffffff8ca8",
  "f9ffffffccf8faaeaafa9d99fbbd99f9ff8ffaac8af8eeeffeffffff8ef9cc8ffbcc8c89cfcfddcc8cddcf",
  "9f89ec8f99fffce9ccffffff9fffcf8e89cc8c99ecfcf9fcffffffcccdfdffffffccf9feaeabfe9f9bceac",
  "ffcc9f9fdf8c89cceeefefffffff9ff999dd9bf9ffffff9d999b9dddf9bfbbbfbf99ffffffffbfbbbb9d9f",
  "9f9d99d99d9999fd99f9fffffffd9999ffffffddf99bbfbbbb9fb99bbd9f999fff9bg18/ddf9999dbb99ff",
  "ffffbfbbbb9dff9fdfb9f9ffffff9db99fbfbbfb9dbf9f9db9f99db9b9fdf9f9ffffff9db999fffffffdf9",
  "9bbfbfbbffffffbdbffb9fff9b9db999g12/dcfc889dbb999ca88f9ca988fcec8adfecec9fa8ff9ce88cbf",
  "faaabeafaf9ca8c89ca8fffcaaf8ffffff9ca88ffffffffdffdfbfbbbb9db8fabfab899fff8abca888feef",
  "feffffff8cf88caffaae8fc88f8ca9fc8cfccc9f89ac8f88ff8ce88caeafae8c8f8f8c88cccca88cfc88fc",
  "ffffff8c88cdfffffffdf99feeaaee8d98aeac898c9f8ffe8c888ceeffeeffffffccfcfc8c8afc8c88ff9c",
  "a9fd8fccfd9f88fcff88ff8ce8fcaeabfefffffffcf8fc8c8efcfc98fcffffffaeabffffffffddffffaeaf",
  "fe8d9affffffff8f8ffe8fcffcffffff"]

/-- Packed bitset 25 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask25 : Nat := sunMask% [
  "ffffff8df8888d9f889d999fcdddcc9ddd99ffffff8f98ff8db88fafbaaa8d9f8f8df8c88df888fd98f8ff",
  "ffff8d9889ffffffcdf88fffbafafd9f8afd9988afbfaafd9f88efffeeffffff8cf8f8g12/8c89f88cccf8",
  "9f99f98ff8ff8ca8f8aeaafa8c8fff8f88f8fffffffc88f8ffffff8c88f9ffffffccf8fafffffffd98faac",
  "89f88f8fffcfccfceeeffeffffffccfcfccccecccfcccfcccdccccfcccdfccefefeeffccecccffffffccff",
  "cfccccccccccccfdddfdg24/eeeeeecddcceeccdcccfcfcecccccceeefeeffffff8cfff88c8af88c8aff8c",
  "8bf89ddff99f8af88f8fffffaaf8aeaafaffffff8c8af88c8af8ff8af8ffffff8f8af9ffffffccfafaffff",
  "ff8d9afaff8bf8cfcffeffffffeeeffeffffff8cf8888caa888ca88f8ca9888cecf89fa8a88fa8ff8ca888",
  "aeffaafcaf8f8cafc8aeaaaafca8ffffffff8ca889fffffffcf88aaeaaaa8db88aacaf88afafaa8ca888ee",
  "efeg20/c888ffc8989fccc89ff88a9ff88fffdb999fefaabfc8f8ffc88c9fc88f9fc88f9fffffffc88f9ff",
  "fffffdfddffeaaabfd988bfc8989ff9f9bfc8889feefefffffffccfcccccfeccfc888f8c89888ccc889f88",
  "a88f88ff8ca888aeaaaa8c8f8fffffffaeaaaafeaafaffffff8c8889ffffffccf88abfbbbf8d988afeabaa",
  "9f9f9b8c8888eeefeeffffff8cff888cca888cc88f8cc9888ccc889fc8afffffff8ce888feeaaa8ccf8f8c",
  "c8c88cc888fcccfcffffffaeefabffffffccf88aaeeaaa8ddfffacc9888fcf8a8cc888eeefeeg12/9d8af8",
  "9d888f9d89889dcf88bfaaaa9f88fffdb999bfaaaa9d8f8f9d88c89d8888fd88f8ffffff9d8889ffffffdd",
  "f88abfaaaadddccebd89889f8f8f9d8888ffefeeffffff8cf88f8cba88ffffff8cb988ffffffbfbfaaffb8",
  "ff9db999aebaaa8cbf8f8cb8c88cb8f8fcb8f8ffffff8cb889fffffffcf88aaebafacdfccfaebbaa8fbf8a",
  "8cb888eeffeeffffff9df9f99d9b999d99ff9d99999ddd999f99b99f99ff9db999bfbbbb9d9fff9d99d9g1",
  "8/9d9999ffffffddf99bbfbbbb9d999bbd99999f9f9b9d9999g12/8cff88fc8a88ffffff8c8988ffffff9f",
  "88a89f99ff8ca888ffffff8cff8f8c88c88f8f88fc88f8ffffff8c88f9ffffffeefaaaaeaaff8d988affff",
  "ffafaffa8c8888eeefeeffffffaeffaefc8ffcac8f8faf8f8caccf8cbf8fafafafffacaf8caeaffeac8f8f",
  "ac8fccac8f8cfeaffeg18/ecff8ebfbfbfffffffaeafaeffffffac8f8ceeefeefffffffeff88fefeaafeae",
  "affeafaafecc88ff8ca8fffffffeaeaafffffffe8ffffe8cf8fe8f88fe8cf8fffffffe8c8ffffffffefc8a",
  "feaeaaff9c8afe8d88ff8f8afffffffeefeeffffff8cf8fcaebffeffffff9d99fd8cdcffffffff9f99ff8c",
  "b8fcaebafeff9fff9d99fd8c98fffebaffffffffccdcfdfffffffcf8feaebafe8d98feac99fcafbffeffff",
  "ffeefffeffffff8cff888c8f888c8f8f8c8f888ccf889f8fa88f8fff8caff8bfbfbb8c8fff8c8fc88c8f88",
  "fc8ff8ffffff8c8ff9ffffffeeffaaaeafaa8d9ffabd9f99ffffff8c8f88eeefeeffffff8cf8898c8a898c",
  "888f8c8f898ccc899f88a98f88ff8fff89aeaaab8c8f8fffffffccccfdfc88f9ffffff8c8889ffffffccf8",
  "8faeaaab8d9f8bac89898f8f8b8f8f89g12/8ff8cf8f8ac88f88ff8f89c88fccc89f88e8cfccff8fafc8ff",
  "ffffff9fdfcfccccff88cfff88f8ffffff8f88c9ffffffcff8cfefeeeeafbaeaffffff8f8fca9f99d9g12/",
  "cefccc8e8a888e888fcecdfcffffff9ff8afafaaff8ea888aefaaa9f9fffaeaaeffffffffe88f8ffffff8e",
  "8889ffffffcef88aaeaaaa8f988aae89889f9f9bcecccceeefeeffffff9df9999d9b9fffffff9d9999fddd",
  "999f99b9bfbbff9db999bfbbbbffffff9d99d99d9999fd99f9ffffff9df999ffffffddf99bffffff9d999b",
  "bfbbbb9f9f9b9d999g13/8cf8af8c8aafcccceffc89afccfcef9f88afcfccff8cf8afaefaaf8c8fff8c88e",
  "f8c88affc88ffffffff8f88afffffffccf8affeaaafcddcefbd9fbf8f8faffcccefeeefefffffffbcffc8g",
  "12/bc8fc8bccfc8bf8fefbf8fffbeafeaffffffbc8fcfbc8fc8fffffffc8ff8ffffffbd9fd9fffffffdffd",
  "bbeafeafddfcebcfff8bf9fdbbcffc8feefeeg12/9dfbd98cf8cf8cf9c8aefeea9ff8e88ff8ff8cf8c8eef",
  "eee8cffcf8cf8cf8cf8c8fcfff8ffffff9df9f9ffffffccf8cabffbfb8df8caacf9c8ffffea8cf8c8eeffe",
  "eg12/8c8af88c88ffcccdfcffffff9f88f88f88ff8ca8f8aeaafffc8fff8c88f88cf8fffc88f8ffffff8c8",
  "8f9ffffffccf8faaeaafa9d99fbbd99f9ff8ffa8c88f8eeeffeffffff8cf9cc8ffbcc8c89cfcfcdcc8ccdc",
  "f9f89ec8f89fffca9ccffffff8fffcf8c89cc8c89ccfcf9fcffffffcccdfdffffffccf9feaeabfe8d99cea",
  "cffcc9f9fdf8c89cceeefeeffffff9df9999d9bf9ffffff9d99999dddf9bfbbbf9f99ffffffffbfbbbb9d9",
  "f9f9d99d99d9999fd99f9fffffffd9999ffffffddf99bbfbbbb9d999bbd9f999fff9bg18/9df9999dbb99f",
  "fffffbfbbbb9dfd9f9fb9b9ffffff9db99fbfbbfb9dbf9f9db9d99db999fdb9f9ffffff9db999ffffffddf",
  "99bbfbbbbffffffbdbff99fbf9b9db999g12/9cf8889dbb999ca88f9ca988fcec88dfecec9fa8ff9ca888b",
  "efaaabeafaf9ca8c89ca8fffca8f8ffffff9ca88fffffffddfddfbfbbbb9db8fabfa9889fff8a9ca888fee",
  "feeffffff8cf88caefaae8f888f8c89fc8cfc8c9f88ac8f88ff8ca88caeafae8c8f8f8c88cc8c888cfc88f",
  "cffffff8c888dffffffddf99faeaaae8d988eac898c8f8ffe8c888ceeefeeffffffccfcfc8c8afc8c88ff8",
  "c89fc8fccfc9f88fcff88ff8ca8fcaeaafefffffffcf8fc8c88fcfc88fcffffffaeaaffffffffddffffaea",
  "ffe8d98feffffff8f8ffe8f8ffcffffff"]

/-- Packed bitset 26 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask26 : Nat := sunMask% [
  "g16/eg11/dffffddg22/eg17/ccg34/eg10/dfdfffffeg20/efag15/edffffefffcg17/cfeebfefecg17/d",
  "ffdfffffffefeg27/eg17/eeg10/efefefeeefffffdfffeeffefefcfcg37/efcfeg39/dfffeg17/eeg14/e",
  "fffffffefffffeaffefffffdg17/cfeaefeg13/eceffffdffdg47/efffffffeeg17/ag11/effefffff8g23",
  "/effeg47/eg11/bfffffaffeg31/efbaffe8fabfffdbffffbbbg11/dfefeffffcfaffffffffeccg17/afbg",
  "14/aeaffffffffe9fffff9fbbfffffffeg23/efffffebffafffffag20/bffffeg11/eg21/bg14/bfffffff",
  "fbfebffffffffbg19/effaafeca8ffeff8ffedfeefffdf8fffbbg14/efafafeeg12/ddg14/effabg14/eee",
  "ffffffffeddcfffdf8afffffffeg155/efbfffebbg10/bbfbg11/bg11/dfefbfafeg15/efffffdfffffffe",
  "fffbg14/bffffffdg13/ag39/bbbffffbffffbbbg15/bfbg33/bbbg16/bffffbbbfffbffffffbbg19/effb",
  "affabbffffffffefbbbg23/eg20/effefffffbfffffffffag16/aefffffbbg12/eg19/effaefffffffefff",
  "fff9f8ffefffdg17/cg20/dffeg32/bfbg26/eg17/efebffeffag10/ecg18/efffffffeg14/dfffdg10/ef",
  "eg16/aeg10/9d8fffff8afffffffeg11/efffeg41/cg67/edffffffffeg163/efeeg10/bbffecf8ffefc8g",
  "26/eefaffffffffedcffffdg10/eg18/efefffffbffeffcfffcfag22/effffaafffff9ffff9ffag23/cg26",
  "/dffdfffffffffcg16/effffffffbffffffff8g29/bbfffffbbg16/bbg16/bbg24/bg26/bfffffffbfffbb",
  "bfffffbbg307/effeg20/efffcg17/effffffffefcg15/dg29/bg17/9fdffffffffeg25/dcg32/efefefef",
  "fcg65/eefffffffeg18/9bg10/cffeg26/baffffeg30/afbg15/eg10/9bg16/eg10/effeefffffffeffcff",
  "fdfcffffdg19/cg19/eddeeg13/efdg16/eg10/effcfffdg10/eeg157/bffffb9fffffffffbbbbg26/bbfb",
  "ffff9g10/dfffffff9g26/bfbg18/bg26/bffffefddffeefdffefddeg23/bfeg11/eedfffffffdfffffffe",
  "fdg23/dffffffdfffffdbg19/efeeg10/bbffffffffefefefffbbg15/bfbefeg11/effeeg13/efbeg15/be",
  "effffbbffebbg27/efefeffbbfffefffffeabfffffffdfffbg13/cfeabfeg13/efefefffffdfffffffefbg",
  "16/affffffbg10/ag15/"]

/-- Packed bitset 27 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask27 : Nat := sunMask% [
  "g122/dg47/dffffffffeg26/cg251/ag29/bg17/eg56/effffffffeg17/eg20/eg26/eg59/bfffffbffeg3",
  "3/bffff9g35/cg11/cg18/bfbg16/efffffffffbfffff9ffbg170/cbcfffffcfffdfeefffffffffbg19/bf",
  "feg32/bg16/efffffffffddcfffdfcag329/bg29/bg71/bg26/eg14/bg87/bg13/eg38/bg383/dffffffff",
  "eg182/cfcg95/cfffffeg28/bfffff9ffff9g101/cg30/bfffffbg17/bg82/bbfffffffbg335/eg130/eg4",
  "1/cg66/eg26/dg11/dffeg92/9g47/dfcg45/dfeg47/cfffdg174/bg10/bffbg26/bg74/bg38/efdffffff",
  "eg23/bg14/eg18/dg23/dffffffdfffffdbg33/bg13/eg20/bg19/eeg34/efffffffffbbg46/eg50/eg50/",
  "eg15/"]

/-- Packed bitset 28 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask28 : Nat := sunMask% [
  "g28/dffffddg41/dg47/dg26/efbg15/efffffeg23/eg35/eg29/eg17/eg15/efeeg10/eeffefefdg39/eg",
  "65/eeg14/eg13/eag29/bg17/eg56/efffffffeeg17/eg11/effeg98/affeg38/9ffffffdg28/dg11/cg18",
  "/bfbg32/bffbg163/effffffcbdffeffdffedffefffffffffbg15/efffag16/dg14/eg38/dbfffffffeg15",
  "5/efbfffeg13/bg13/bg13/efffag17/eg13/efffbg21/dg13/ag39/bfbfffffffffbfbg17/bg59/bg11/b",
  "g27/bg11/bfbg63/bg16/bffffffbg33/efffefffffffeffffffbfdffeg45/eg79/eg96/bg12/dfffffffb",
  "fffffffeg318/effffffddg89/dg34/bfffffbffff9g227/bg20/bg307/eg56/dg45/bg28/eg26/dg32/ef",
  "ffeffffdg66/efffffffeg18/dg11/cffeg26/bg36/bg29/bg16/eg10/efffefffffffeffffffdfdffffdg",
  "39/edg46/effdg14/eeg162/bg10/bg37/dg45/bg52/efffffeeffffeffdg24/bg13/eeg16/efdg23/dfff",
  "fffdfffffdg20/eg13/bfffffffffeg24/bg16/efffeg13/efbg27/efbg27/efffefffffffeffffffabg45",
  "/efffeg32/bffffffbg10/ag15/"]

/-- Packed bitset 29 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask29 : Nat := sunMask% [
  "g33/dg41/dg35/eg10/dg46/edffffffffcg17/eg37/eg29/eg185/effffffbffefffffdg17/cg20/dffff",
  "fdffdg47/efffffffeeg17/ag14/efffffcg86/bfffffag36/bbffe9faffffdbfffffbg12/dg10/affffff",
  "fffddg17/bg18/afffffffff9fffff9fbbfffffffeg23/efffffefffafffffeg83/bfebffffffffbg25/ec",
  "a9ffeff8ffedfeefffdfcffffbg34/ddg14/effag16/eefffffffffdddfffdf8afffffffeg161/eg12/bg1",
  "4/bg11/dg29/dg33/dg13/ag40/bbffffbg58/bbg28/bffffffbbg41/bg87/bg52/9ffffefffdg17/cg20/",
  "dg64/eg26/bg11/dg18/eg22/dfffdg41/9f9fffff9bg65/cg68/dffffffffeg181/edfeffffdg30/effff",
  "fffffddg15/eg29/effefffcfeg28/efffffdffffdg26/cg26/dg47/cg29/bg25/bg77/bfffbfffffffbbg",
  "331/efffcg103/eg25/dcg41/cg65/effffffffeg18/9g11/dffeg92/9g17/eg22/effffffdfcffffdg19/",
  "cg20/ddg45/effcfffdg10/eg163/bg10/bffbg45/dfffffffdg47/bg26/bffffefffffeffdffeffdeg39/",
  "dg15/efdg23/dffffffdfffffdg34/bbffffffffefeg57/eg19/eeffffbbffefbg39/efffffeg27/dg29/d",
  "fffffffeg36/eg15/"]

/-- Packed bitset 30 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask30 : Nat := sunMask% [
  "g33/dg41/dg77/bg15/efffffefffeg19/efffefeg29/efeg27/eg35/eeefffffffffefffefefdfeg103/e",
  "eg22/efffffebg29/bg74/efffffffeeg32/efffffag74/eg59/9fbbfffdbg39/ddg17/bg18/ag15/bfbbg",
  "170/ebfffeffeffeffeefffffbfffbbg18/afeg29/effag15/efeg17/bbfffffffeg157/bfffeg13/bfbg1",
  "1/bg13/efffafeg29/eg25/dg13/ag171/bg11/bfbg80/bffffffbg36/bffffffffeffffff9fdffeg42/dg",
  "64/eg19/ebfffffeg10/ecg41/dg33/ag12/ddfffffabg133/eg187/bffffffaffffc8g29/bg10/dg34/ef",
  "eg11/cfffffag28/afffffbffffbffag63/cg34/bg55/bg17/bg51/bg13/bffffffbg364/dg74/eg26/cg3",
  "8/effcg65/effffffffeg18/dg11/dffeg26/bg83/eg22/effcfffdfcffffdg40/ddg34/eg10/effcg14/e",
  "eg162/bg10/bffbg80/bg20/bg31/efffffeffdffeffdeg25/eg13/dg15/efdg30/dfffffdg34/bfffffff",
  "ffefefffffbg16/bfbefeg29/efbg23/bbffefbg39/efffffeg102/eg15/"]

/-- Packed bitset 31 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask31 : Nat := sunMask% [
  "g13/dg11/dfffffdfdg27/ddg10/dfdg15/ddffdg19/dfffffdfffdg25/cfafdg19/cfdg21/efffafeg29/",
  "efafbfffffffffefafffffffdfffbfefbfefffffffffefffeg13/efcfccffffffefffcfdfffcfcg27/dg11",
  "/cfcg39/ddffffdfdg10/eefffeeffefffffffefffag27/eg16/bg17/eefeg14/affbg20/bffbg19/eeffe",
  "g14/eedffdfedffffddffdfcg57/decddfffffffffefaffffbafdbdg16/bfbg28/efffff9dfffff9g39/cc",
  "g17/bfbg14/efbbfffffffffdf9ffbf9bfffag159/effffffebfffefffffeffbg10/abg14/efffafeefbg2",
  "6/eefbg10/efbffeffeg16/bbfffefffeeffeg153/bg17/9bg11/bg17/baffffbg12/eg15/db9g17/bfffd",
  "fffffffeffffbaffffbg34/bbfffffbffffbbg18/bg52/bbffffbbfffbfffffffbg22/bffffbbg10/bg64/",
  "bbg16/bfffffbbbg12/bffbbbg14/efffefffffffeffffffffdffcg45/eg25/efffeg31/eg17/efefffefe",
  "fffefffffffeg39/eeg17/9g10/efeffffag12/dfdfffffbfffffffeg11/cfefcfeg11/dfdfffffcg21/eg",
  "47/efefffffffefffffffefffcg13/efffeg151/dfe9g10/affffffbffffc9g21/effffdaf9g10/cg15/da",
  "cf9g14/affbfdbfffffffd9ffffbbffafbg16/bfffffafffffag11/eg59/cg19/eg14/bg168/bf9fffbg23",
  "/bg19/bg47/bffffffff9bfbfffbfbffbg166/cfffdg16/dffdffdg29/dg29/ddg61/dfffffffedg32/eff",
  "fffeffdffffffffeg17/dfdfdg25/cffddfffffffffefffeg25/efffffdg28/bfffffag12/cg16/a8g11/e",
  "fefffffeff99fffffbfdffffffffbbffffeffefffffffeffdcfffffffcffdfffffdffdfdg39/cddg27/eff",
  "feffeg10/cffdcffffdfffeffffeeg157/99fdfb9g11/bffdff9ffffbg21/dbf9g26/db999g14/bffbg11/",
  "bfffffbffffbg16/efdfdffdffffefffeffdffcffdg26/eg11/cecg15/cacg30/ddffffdg20/efabg10/af",
  "ffcfffffefefffffbfeg14/bfbefebg10/cfcdeg13/c99ddg20/bfbffefbg10/bfbg14/cfefeffcafffcff",
  "fffff9fffffcfffffafeg31/efefeg32/effeffdbg10/efffffefffffffff"]

/-- Packed bitset 32 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask32 : Nat := sunMask% [
  "g33/dg58/dg58/efbg21/eg23/efffeg61/efbg15/eg15/efecg10/efffffefdg41/dg47/dg15/eeg14/ag",
  "44/bg17/eg64/eeg137/bg43/bg39/cdg17/bfbg27/dffffbfbbfffbg159/efffffffbfffefffffeg13/bb",
  "g14/efffag31/eeg37/bbfffffffeg157/bg30/bg17/baffffbg12/eg16/bbg21/dg12/bag46/bffffbbg1",
  "8/bg58/bbg11/bg27/bbg75/bg24/bbg32/efffefffffffeffffffffdffeg125/eg11/eg66/9g30/dfffff",
  "ffbfffffffeg17/eg107/eg187/bg11/d9g27/bfbg10/dg16/adg30/dfffffbfffbfbg16/bfffffbfffffb",
  "g71/dg489/eg56/dg29/dg71/dg32/effffffffdg74/eg60/bfffffbg30/bg29/bg10/bbffffeg10/efffe",
  "g16/dffffdg39/eddg45/effdfffffdffffffffeeg163/bg17/9g27/bf9g29/dg41/bg32/efffffeffdg38",
  "/eedg15/eadg30/dfffffdg20/efbg11/bfffffffffefffffffbg16/bfbg14/efffeg13/efbg27/efbg27/",
  "efffefffffffeg19/bg33/efffeg39/bg10/eg15/"]

/-- Packed bitset 33 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask33 : Nat := sunMask% [
  "g13/dg11/dg66/dg28/dg29/efbg45/efffag47/eg11/bfeg33/eg13/eg35/dg59/dg12/eg65/bg17/effe",
  "g200/bg37/dfffff9g39/cg18/bg209/bg24/bg18/affffbg27/eg37/bbg196/bg17/baffffbg29/bbg34/",
  "bag46/bffffbbg18/bg71/bg163/efffeg16/dg74/eg53/eg11/eg66/9g10/eg27/bg115/eg17/eg187/bg",
  "12/dg21/effffdbg32/bg28/dffffffbffag18/bfffffbfffffbg275/bfbfffbg23/bg77/bfbffffffffbg",
  "193/dg29/dg29/dg62/dffffffffdg32/effffffffdg135/bfffffbg30/bg23/bg17/bg19/eg16/dg44/dd",
  "g46/dffdfffffdfffeg163/bfffffbg17/9g26/dff9g27/bf9g41/bg20/dffdffffffffeffffffffdg38/c",
  "g18/ag31/dfffffdg20/efbbg10/bg34/bfbeg13/cffdeg14/dbdg23/bffeg12/bfbg21/cg24/bg33/efff",
  "eg66/"]

/-- Packed bitset 34 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask34 : Nat := sunMask% [
  "g33/dg28/dg29/dffdg55/efafdg19/eg23/efffafeg31/efbg25/eg31/efcfeeffffffefffeg49/eg47/d",
  "g10/eeg19/eg44/bg17/eeg16/ag164/bg20/bg30/efffffdffffffbg39/ccg19/bg14/efbg10/dffffbfb",
  "bfffeg159/effffffebfffefffffeg13/bbg14/efffafeefbg27/eg37/bbfffeg161/bg17/bbg11/bg17/b",
  "affffbg28/db9g21/dg12/baffffbg302/efffefffffffeffffffffdffeg45/eg79/efefffefefffefffff",
  "ffeg39/eeg17/9g30/dfffffffbg19/efefeg21/eg263/edg10/ag11/cdg21/efffffag12/cg16/acg16/a",
  "g13/dfffffffffag18/bfffffafffffbg11/eg59/cg34/bg458/dg22/dg29/dg29/dg70/edg38/effdg28/",
  "dfdg39/eg64/bfffffag29/ag58/effdcfffffffeffdfffffdffffdg39/eddg34/eg10/effdfffffffffeg",
  "164/dfffbg23/bg22/bg30/dfdg14/bffbg17/bg21/efdffffdffffefffeffdffeffdg26/eg11/eecg16/a",
  "cg30/dfffffdg20/efbbg10/afffffffffefefffffbg16/bfbefebg10/efefeg14/bbg24/bffeg12/bg23/",
  "cafffefffffff9fffffefffffbg33/efefeg50/eg15/"]

/-- Packed bitset 35 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask35 : Nat := sunMask% [
  "g13/dg11/dg35/ddg29/dg22/dg83/efffag33/afbfffffffffefag13/eg31/efefeeffffffefffeg49/eg",
  "39/ddffffdg12/eeg19/eg27/eg16/bg17/eeg84/dffffeffffffdg64/edg10/efbffffbafdg18/bfbg28/",
  "effffffdfffff9g39/ceg19/bg14/efbg15/bf9bfffeg167/bg23/abg18/affffbg27/eg14/bg22/bbfffe",
  "g161/bg30/bg17/bag35/bg35/affffbg41/bffffbbg18/bg52/bg18/bg163/efffefffffffeffffffffdg",
  "74/efffeg49/efefffffffffefffffffeg39/eeg17/9g10/efeg25/bg19/efeg23/eg69/efeg192/dg10/a",
  "g11/edg21/efffffbg12/eg16/bffbg14/affbffbfffffffdffffffbffag18/bfffffafffffbg11/eg59/e",
  "g19/eg185/bfffbg23/bg67/bffffffffdbg10/bg193/dg29/dg29/dg62/dfffffffedg41/dffffffffeg4",
  "7/cffdg10/eg29/eg34/bfffffbg30/ag19/effbbg17/bg18/deg16/dg44/ddg35/eg10/dffdfffffffffe",
  "g214/dg91/efffdffdffffefffeffdg44/ceeg16/aeg30/dfffffdg20/efbbg10/afffdfffffffefffffff",
  "eg14/bfbeg13/cfedeg14/9bdg21/bfbffeg12/bg23/cafffeg13/efffffafeg31/efefeg38/dg27/"]

/-- Packed bitset 36 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask36 : Nat := sunMask% [
  "ffffffdfffffdg12/dfdffddfdg10/ddffdg12/dg10/ddfdg14/dffdg27/ddg10/dg16/dff9f9g12/ecbdf",
  "9cceffaff99f9dg11/eeaffafeg17/c8bf9ffffffeefag21/df8feeeabfacfbfffdffcfcg12/dffdfdeeee",
  "ffffecffecfdfcdcfdfedfecffffffffcfeffcffffffcdg10/dffffffdfffdg31/dfdffedfffccfefffddf",
  "cfceffffeffffffbfffffbdfbfffcaaffed9bfefddfffffffffafcfffffffffbfaefeg12/bf9bg14/ag23/",
  "adfafeff9bfdeffffeffffffeeeffefffffffffbdd9ffbdffefacfeeffcc9ffefafffae8affaffffffcfff",
  "fffffeffcfffffffbffbfbfffbffffffff8efadg13/bffaeafffffeeeffc8afffeefffbcfeg24/ecceffed",
  "dedfedceffffcedffccfffffffdfefeefffffefffffffffddg34/eeeffffcefffcdfdg10/effeg23/cccdf",
  "ecfdfcddefdedfccg10/efddeefeffeeffdg14/eeffeffffffccfcdg19/edffdefeeffedfffdffffefeeff",
  "ffeg12/8ecb9ffcff8fecddecccccaadfc8bfffffffdfffdffffeaaccffcffffffffdfddffeeffeffffffe",
  "effbg13/afeaaaadffffbdd99bafef8ebffaeafeeffeg12/9f8efffda8ffbd99fa9deffbbfbafa9fd8ffff",
  "bffdbffffag12/bfbbfbfd8bf8fffffffdf8g16/aafaffffffbd89f9bfbfffddfcfcfffffeffffff9df9ff",
  "bebaffffffffbdb9f9ffffffbfbffbfff9ffffffffaefefafcg12/bbfbg12/ccfcg14/afbefaedfcffefbb",
  "faefbffe9dfff9g19/dffdffdfffffdffdddfffdfffffffdfffffdfffdfffffffddg32/dg20/dffdffdffd",
  "fdfffffddffdg13/9dffdfff9bdfffffffbffbd9g12/9f99ffffffddffffff9dffdfffffffdfdffffd9ffb",
  "ffffff9dfdg14/bfbbffbdf9dbffffffbfbg21/bfffbffd9ffffebfafafdfceacdf8fff9fafafbfffafffc",
  "cbefffeg12/bf9ffffebffeg36/aebfag11/deeefffeg11/dfffeffffbeafffffffffcccfff9dg10/afeeg",
  "20/dfdfffdffcg10/9g16/eabffffffffcdddffbf9g19/ddfffdg13/dfffdcdfeg10/dfffeffffcfefefeg",
  "12/ddfffffeg10/ccg16/effefeeffefeffdffceffffeffffffeffffefffffffdfff9fffffffc8ffffcdff",
  "dfeeffaffffffff8fffffaffcffbffffeg17/c8ff8fffffffdg18/effffdfffefdfffbfffffffdfff8feef",
  "feffffffddfdfd9dfafffd88affddfa99dddbfdfcfa99f8affffffffbfafabffffefffffffdfddfffdabf9",
  "ffffff9dfcg14/bfafebbdffafbf8da9dfffafffffabg12/dfffdfcfeedffffcffefdffcffddffdfcffcdf",
  "fdffcfefddg26/cffcffffffcffcdg31/efefffdffdddg12/dfffddffbf9fffbffffffffdffffff9fffbff",
  "fffff9fbfddffffbf9g19/bff9ffffff9fffdg13/bfbffbffffffffbfbb9fffbg19/bffbf9ffbbg10/99fb",
  "ffdfff9f9fffbfbbffffffffbffffbg12/9f99g14/dff9g26/bffbfb9fbg165/bdfff9g19/cffdbbfffefb",
  "fffffffffeg11/cg18/dffffffbdffdg13/bfffebfdffcg11/dg25/9dfbdffcf8cg13/dff8e98ff8ff8fff",
  "cefffffffeffcfffffffddfdfffcfff8ffffff9df9g17/bfbbdf8ceacfdc8ffffef9df8c8eefffeg12/8c9",
  "ffffcefffecdffeffffffdf8ffcafag10/eaffffcg17/d8fffffffff8cg16/afaffeffffffbd9ffdffffff",
  "bdfffdeeeffeffffffdffffdfffffffccdcfefddcdcffdffdfcfeccfddffffefccffffffdfffdfffffffdd",
  "ddg14/ccfdg14/efefffffffceecffcefffffffdfdddeeeg154/df9f9ffbbffffffffbffffbfffffffffdf",
  "dffffffbfffffbfbfffbdg10/bdbdfbfdfbf9fffffffdfdg16/bffbffffffbdbffbffffffbff9g14/ddfdd",
  "99dbbdffcecdfbcb9d9fcecdadfecfcbfaaffffefdcffffffbeg10/ddb9fffffffdffffff9cf8dg13/bfbb",
  "fbfdfcfebfabd99fffffbffffaffeffeg12/affebffffaafffffffaefeefbfbbaebfbbffafffeeaebfaeae",
  "ffefffffffffbbbffebbffffffffaefeg17/eeffffaafaefbaeg10/eeg12/ddfdffcdfefffdecfffcfdffd",
  "feeffdfecfcffecfffffffdeeeffeg19/cfffeffffffeeg22/effeffffffffcfeg15/"]

/-- Packed bitset 37 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask37 : Nat := sunMask% [
  "ffffffdfffffdg12/dfdffddfdg10/ddffdg12/dg10/ddfdg14/dffdg27/ddg10/dg16/dff9f9g12/ecb9f",
  "9cceffaff99f9dg11/eeaffafeg17/c8bf9ffffffeefag21/df8faeeabfacfbfffdffcfcg12/dffdfdeeee",
  "ffffecffecfdfcdcfdfedfecffffffffcfeffcffffffcdg10/dffffffdfffdg31/dfdffedfffccfefffddf",
  "cfceffffeffffffbfffffbdfbfffcaaffad9bfebddfffffffffaf8fffffffffbfaefeg12/bf9bg14/ag23/",
  "adfafeff9bfdeffffeffffffeeeffefffffffffbd99ffbdffefacfeeffcc9ffefafffae88ffaffffffcfff",
  "fffffeffcfffffffbffbfbfffbffffffff8efadg13/bffaeafffffeeeffc8afffeefffbcfeg24/ecceffed",
  "dedfedceffffcedffccfffffffdfefeefffffefffffffffddg34/eeeffffcefffcdfdg10/effeg23/cccdf",
  "ecfdfcddefdedfccg10/efddeefeffceffdg14/eeffeffffffccfcdg19/edffdefeeffedfffdffffefeeff",
  "ffeg12/8ecb9ffcff8fecddecccccaa9fc8bfffffff9fffdffffeaa8cffcffffffffdfddffeeffeffffffa",
  "effbg13/afeaaaadffffbdd99bafef8ebffaeafeeffeg12/9f8afffda8ffbd99fa9deffbbfbafa9fd8ffff",
  "bffdbffffag12/bfbbfbfd8bf8fffffffdf8g16/aafaffffffbd89f9bfbfffddfcfcfffffeffffff9df9ff",
  "bebaffffffffbdb9f9ffffffbfbffbfff9ffffffffaefefafcg12/bbfbg12/ccfcg14/afbafaedfcffefbb",
  "faafbffe9dfff9g18/ddffdffdfffffdffdddfffdfffffffdfffffdfffdfffffffddg32/dg20/dffdffdff",
  "dfdfffffddffdg13/9dffdfff9bdfffffffbffbd9g12/9f99ffffffddffffff9dffdfffffffdfdffffd9ff",
  "bffffff9df9g14/bfbbffbdf9dbffffffbfbg21/bfffbffd9ffffebfafaf9f8eacdf8fff9fafafbfffafff",
  "ccbefffeg12/bf9ffffebffeg36/aebfag11/deeefffeg11/dfffeffffbeafffffffffcccfff9dbbffffff",
  "ffafeeg20/dfdfffdffcg10/9g16/eabffffffffcdddffbf9g19/ddfffdg13/dfffdcdfeg10/dfffcffffc",
  "fefefeg12/ddfffffeg10/ccg16/effefeeffefeffdffceffffeffffffeffffefffffffdfff9fffffffc8f",
  "fffcdffdfeeffaffffffff8fffffaffcffbffffeg17/c8ff8fffffffdg18/affffdfffefdfffbfffffffdf",
  "ff8feeffeffffffddfdfd9dfabffd88affd9fa99dddbf9fcfa99f8affffffffbfafabffffefffffffdfddf",
  "ffdabf9ffffff9dfcg14/bfafebbdffafbf8da9dfffafffffabg12/dfffdfcfeedffffcffefdffcffddffd",
  "fcffcdffdffcfefddg26/cffcffffffcffcdg31/efefffdffdddg12/dfffddffbf9fffbffffffffdffffff",
  "9fffbfffffff9fbfddbfffbf9g19/bff9ffffff9fff9g13/bfbffbffffffffbfbb9fffbg19/bffbf9ffbbg",
  "10/99fbffdfff9f9fffbfbbffffffffbffffbg12/9f99g14/9ff9g26/bfbbfb9fbg165/bdfff9g19/cffdb",
  "bfffefbfffffbfffeg11/cg18/dffffffbdffdg13/bfffebfdffcg11/dg25/9dfbdffcf8cg13/9ff8e98ff",
  "8ff8fffcefffffffeffcfffffffddfdfffcfff8ffffff9df9g17/bfbbdf8ceacf9c8ffffef9df8c8eefffe",
  "g12/8c9ffffcefffecdffeffffff9f8ffcafag10/eaffffcg17/d8fffffffff8cg16/afaffeffffffbd9ff",
  "dffffffbdfffdeeeffeffffffdffffdfffffffccdcfefddcdcffdffdfcfeccfddffffefccffffffdfffdff",
  "fffffddddg14/ccfdg14/efefffffffceecffcedfffffddfdddeeeg154/df9f9ffbbffffffffbffffbffff",
  "fffffdfdffffffbfffffbfbffbbdg10/bdb9fbfdfbf9fffffffdfdg14/bfbffbffffffbdbffbbfffffbff9",
  "g14/ddfdd99dbbdffcecdfbcb9d9fcecdadfecfc9faaffffefdcffffffbeg10/9db9fffffffdffffff9cf8",
  "dg13/bfbbfbfdfcfebfabd99fffffbffffaffeffeg12/affabffffaafffffffaefeefbfbbaebfbbffafffe",
  "eaebfaeaeffefffffffffbbbffebbffffffffaefag17/eeffffaafaefbaeg10/eeg12/ddfdffcdfefffdec",
  "fffcfdffdfeeffdfecfcffecffdffffdeeeffeg19/cfffeffffffeeg22/effeffffffffcfeg15/"]

/-- Packed bitset 38 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask38 : Nat := sunMask% [
  "g169/effffeffffeg18/eefffffeg29/eg27/efefffeg30/eeeg10/efffefefffeg24/eg59/efffffefeff",
  "fffffffeg20/bfffefbffffbffeg26/eefeg12/bfbbg38/affafeffffffeffffeffffffeeeg25/efffffee",
  "bffefag28/eg43/bffeefffffffefffefag11/eg24/effeffeffeffefeeg20/efeefffffeg47/effffffff",
  "feg16/eg23/efffffefffefffffeg18/eefeffeeg57/effeffeg31/eebbffeffaffeffeefffffag21/efee",
  "eg29/effbg13/effeeg13/afffaefffffffeeg29/bffbbffffbbffffbffffffffbg29/bffbfffffffffbg2",
  "6/bfbfffbfbg28/ebag10/bffbffffffbffffbg13/efffffeg12/bffbg30/affeffeffeffefffffeg176/b",
  "g13/bg50/bffbg33/bg10/bg29/bg14/eeg17/affffeg20/bfffffbg58/eg26/bg27/affeg68/efffffffb",
  "g43/eg17/effffefefffeg48/eg16/efffffeffffffeg85/bffbg41/bg40/efffffeg35/eg57/efefffffe",
  "g25/efeeg13/eg18/efeg75/efeg29/bfbg19/bg11/bfbfffffffffbg19/bffbg24/bg13/bfffffffbg332",
  "/eg131/effeg25/effffefffffffeffeg53/eeg10/efffffffeeg124/bg17/eg24/effffffffeg21/effeg",
  "37/eg26/eeg19/eg163/bg13/bg18/bg11/bg11/bfbffbg42/bffffbg32/bffffefffffefffffefffeg14/",
  "efffffffffbeg29/eg16/bg11/bfffffbg29/effebffffbbfffffffaefeefbg11/affffeefffeeaeg12/bf",
  "bfffbg10/eg19/eeffffaefaefbbg44/eg29/eeffeg31/eg22/effeffffffffefeg15/"]

/-- Packed bitset 39 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask39 : Nat := sunMask% [
  "g25/dfdffddfdg14/dg12/dg31/dg27/dg28/dff9f9g13/cfdf9ccfffafffff9g12/eefffafeg17/dfffdf",
  "ffffffefag21/dfffffefffecg23/dffdfdfeeefffffffffefffedcfdfefffeffffffffdg11/cg11/dg42/",
  "dffffedg13/eg23/bfffefbffffbbfeg26/affeg57/bffffffffeffffeg24/dffbdg11/ccfffefag57/edg",
  "17/efffffffefffeg38/effeffeddedfefeeffffcedg11/dfefeeg15/ddg34/efeg10/dfdg10/eg26/cffd",
  "ffcfffcfdffdefffcg14/eefeffeeg29/cfcdg26/efffefffffffffeg22/ebfffeffeffeffeefefffafffa",
  "bg16/efaeeg29/eg38/bffffeeg160/9fffefefffffffffdb9fbg11/bg12/eefffafcg29/eg16/efffffff",
  "fdffeffffeeffffeg171/bg11/bfbg53/bg26/bffffffbg45/effffffdfdefcffdg18/dg20/dg84/efffff",
  "feg10/ccffffdg34/dfdfffdg13/dg28/dddffffbg43/edfeg14/effffcfefefeg13/dg51/cg25/dfffdg1",
  "3/ddffdg23/cg26/dffdfffffffdg18/effffdg35/dfdg11/befffffeffffdffffffeg34/dfffdg11/dfcg",
  "16/afeffdffffffffefffffefffffeg21/eeg13/eg23/dg29/dfffffffffcg34/eg21/dfffddffff9g23/b",
  "fffffffdfbfffffffbfdg22/9g26/bg328/dfffdg19/dffdfffffeg53/dg61/ddfffffcffcg16/cedfffff",
  "fcffffefffffffeg10/ddfffffdfffdfffffffdfdg23/dfffcffccffffeffffeg20/ddg12/dffeg26/bg22",
  "/dg11/dg16/efag10/dfffdg24/dffffdfffffffcffcfffdfcddffdg19/cffffffdg12/dddg15/cfdg16/e",
  "g10/cffceg171/9fdfffbg13/bfffffffffdg21/dg17/dfff9g26/bg10/dg33/9fdfffffdffdffeffdffcf",
  "fdeg17/cfffffffeg11/dfdg15/cfcg16/bg13/ddg39/bffffffffeefefffffbag12/eefffaeeeg29/eg20",
  "/effffbbfeeg14/eg13/ddfdfffffffffdfffffcfdffdffffffffdfdg11/dg25/dg46/cfeg15/"]

/-- Packed bitset 40 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask40 : Nat := sunMask% [
  "g179/eg18/efeg33/eg26/efeefeffeg11/eg19/eeffffffefffefffefefffeg14/effeg71/efffffffffe",
  "g23/bfffefbfffffffeg12/afeg11/eefeg12/bffbg14/ag23/affafeffffffeffffeffffffeeeg24/eg13",
  "/afffeffaffag18/efffffffbffbg14/bffbg14/bffaefffffffeffffefffffffffbffeg33/effffeeffff",
  "effffeeg11/eefffffeg46/eeg50/efefffeffffffeffffffeg10/efffeefeffeeg28/eeg30/eg12/effeg",
  "20/bbfffffbg12/bg58/bg35/bffffbfbg27/bffffbfffbg14/bffffbg29/bffbfffffffffbg17/bg14/bf",
  "bg28/ebag10/bfffffffffbffffbg13/efefffeg12/bbfbg30/affeffeffeffefffffefbffffffffbg179/",
  "bg53/bg27/bg16/bg29/bfffffffbffffffeffffbg20/efffeg14/bg46/eg15/efeg87/eg38/eg51/eg17/",
  "effffefefffeg54/effffefffffefffffeg44/effag14/bg29/bffag53/effeg25/bfffffbbg11/bbg47/b",
  "g17/bfffffbg22/bg20/effffffefffffffeg18/efeg32/effffffeg35/efeg29/bfbg19/bg43/bffbffff",
  "ffbg17/bg21/bg336/bbfffffbg47/bg17/bg50/bfffefaeg18/bbfffffbg12/effeg14/eg10/bffbg20/b",
  "ffaeefefffeffffefbffbfbg25/eg41/eg28/aeg16/eg29/eeg23/effffffffefeg19/effeg36/eg17/eff",
  "fffffffeeg18/eeg163/bg13/bg18/bg11/bg13/bffbg54/bffbg22/bbfffefefffefffffeeefafffeffff",
  "afffffeffefffffffeg29/efbg17/bg10/eg14/ag21/ebfffffafffffffaefeefbg11/bffffeeeffeeaeff",
  "eg11/bffeg10/aeg20/effffaefeeg43/efffeffffffeg12/efffffffffeeffeg19/efffeffffffeeg22/e",
  "ffeffffffffefeg15/"]

/-- Packed bitset 41 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask41 : Nat := sunMask% [
  "g25/dffffddfdg14/dg12/dg60/dg27/dffdfdg13/efffdfefffefffdfddg11/eefffefeg21/dfffffffff",
  "eg26/eeffffcfffffdffcfeg19/eeefffffefffefffffdg18/effefffffffdg17/dfffdg37/dg13/efeg12",
  "/bffffffffbfffefffffffffeg12/efeg11/effeg12/bffbg38/bffbffffffffeffffeg28/dffffaffffff",
  "ddfffffaffffffefffffffffcg19/bffbfffffbg11/adg13/bfffeaffffffeg14/bdg28/eefffdfedfffee",
  "ffffdedffeefffffffdfffeefffffefffffffffddg36/eg10/dg12/eg26/cfefffcfffffdffdffffdg14/e",
  "efeffeeg18/eg12/edg27/eg12/eg23/bbg18/bfffbbg53/bg35/bffffbfbg30/bfbffbbffffbffffffdff",
  "fffffbffdg18/bfffffffbffbg44/bfffdffdg14/9dg16/bfbffbg24/effffffdg12/bbfbg15/eg14/afff",
  "fbffffffefffffefffff9ffffbg156/9fffdffffbdfffffffbfffdbg12/dfdg15/9dg10/dfdffffdfffbg3",
  "0/bffbfbffffffffbg34/effefffdfffffff8fffffeg11/dg21/dg46/effeg11/dg22/efffffeeg10/ccff",
  "ffdg34/dfdg17/dg17/efffffffffcdffffffdg42/dcdg16/effffdfefefeg12/ddg77/dfffdfffffffdff",
  "fffcdffdg14/cffffffffdfffffffeg18/effcg53/eg17/dg10/effffffbg10/edffdg11/efeg13/dfdg33",
  "/bffffbbfffffffcfefdfffeffffffbg22/dffffeg11/dfffffffeffffffefefddg26/effcfffffffffedg",
  "31/efeffffffddg13/dfffddffff9g23/bfffffff9fffddg29/9g10/dg13/bffffbg12/dg316/9g22/dbff",
  "ffeg11/eg11/eg18/dg10/dg18/bg43/dffdffefaeg16/9fdcffeff8fffcffffffffeffefffffffddfffff",
  "dfff9fffffffffbg19/bbffbfffcfdcfffffef9ffcg21/dg65/dg28/ag12/dg10/bg17/dffffdfffffffcf",
  "fcfffdfcdcffdffffffecdfdfffffefccffffffdg11/ddddg32/eg26/ddg160/9f9fffbg13/bfffffffffd",
  "g21/dg17/dfbf9g29/bg21/9g18/dffdfbdffffedffebffbfcffdaffffffffeeffffefdcfffffffeg31/ad",
  "g18/bg10/dg12/bg28/efffffffaefefffffbbfffffffbfffeeeeffeeaeg13/bbg35/effffbbfeeg37/eff",
  "fdfffffdfffffffeg10/eefffffffdg25/dfffeg60/"]

/-- Packed bitset 42 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask42 : Nat := sunMask% [
  "g13/dffffdddffffdfdffddfdg14/dg12/ddffffffdg22/ddg21/ddg34/efcfcg13/efdfffefffaffffffd",
  "ffeff9ffffffefffafeffffbff9g23/ag11/efafffffffffbfffeffffdg24/cfcfceeeefecfecffeeffefd",
  "dffdfffffffefeeffcfefceffffffddffdfedfddfcffecdg37/dfffffdfdefefefffefeeeg14/efffebfea",
  "ffbfbbffffffffbfffffffaaffefeg21/aeffffbfaag16/ag10/efffeffffffbfbbffffffffeg29/9fff99",
  "affefffffddffffcfaffffbfefffffffffdg11/dfafffdfaffebbg15/cdg12/bbfffbg22/dbg27/ceeffff",
  "deffffeefffeeefffcefffffffdfffeefffcffffffdffffccfdg32/efeg10/dg11/eeg14/efdfcfffffffc",
  "dcefecffcffcfcceffeeefffefffffffffeefeeefecfdfffffffeefefeg14/dccfffffffeefefeg13/eg10",
  "/cefccg17/efafebfaafffefefffeffffefaffeabg16/eaaffefffafebefefffeeg14/efefffffffeffafb",
  "ffffffbg15/bbaffeeg22/ef8fdfcfffdffcffffffbfffeeefffefffffffdfffeeafffffffdfdeffdfcc8g",
  "15/cg13/bffffeafffffffdffcfffffcffffccg14/df9dffffefeffffffeg13/bfaffffeffffffffefffba",
  "9dbfffaffbefffbafbg14/b98g10/efbaffffafdffffffffefeffffe9ffc8g302/efffefeeffffeafeffff",
  "fcffcfffeffefefffefffffbfddffbffffc8ffffcffeffccffcg25/efffeg13/effeg11/cg20/efebbfeae",
  "effeffeffffccbffeeeg32/ecfcg15/9f9ffffffffefeffffffafff9fbbfefdffffffabg19/efefeg15/df",
  "fcdfcg14/cfffffeefefefffffffdfdffccg19/dfffffffffefeg17/dg27/dfffcfffffedffffffdg12/ef",
  "fedfcfffdfeffcg14/effffdcffeg29/effeg42/ccfffffffffaaefffffeffffccfffefefffeeffffffcdf",
  "fefefffag12/cfdg14/accg15/afebffbfffffffcfffffebffafdg16/9efafeafebfb9ffffffffbffccaff",
  "afeeefeeffafafeg13/efedcfffb9cg15/eccg17/eeg12/efafcabff9dg14/effddffff9dcefffffeg14/b",
  "fefffff8fffddffffbf9fffffaeg26/bfffffffeefffbfefffbbfffbbfeffffdffffbceffdg17/d9fffbbg",
  "11/dfffffffffbbg18/bbffffffffdbff9fbf9g17/dg10/bfbffffffbfdbbfffffffdfbf9bg167/dg22/df",
  "ffffeg11/eg11/dg29/dg61/ddffdffcfccg11/efffffffeffeffcfffcffffffffeffdfecfdcfcefdfdg15",
  "/dg21/dfffffcffcfffffefcefcg20/8dffffaf8bffeffdg10/effeffdg11/bfffffag29/a9ffffffffeff",
  "fffafaffebd9bfffdfdffffaffebffbg15/effccffffffecedcfefffcfccfdffffffffcfdfffffefccffff",
  "ffdfffdfeeddcfccddeg15/cdg14/eeeg10/cffcfffffffeeedcg16/9d9dffbf9fffffffffddf9ffdg25/b",
  "dfffdfffffffbffbd9g15/9dg10/bfbbffffbbffffbffffffdffffbg21/dfddffffdg30/dg11/dffffffff",
  "dg23/dg32/dg26/cf8fdfb99ffb8cffcfdcffcff8affffffffeeffffefccfffffffeafffffe9cffcecg16/",
  "a8g16/bfbbg10/dfffffaffeafeg14/effbeffffff8fdfdfecffffaefeffffbbbedfdfff9ffffcefbfbeff",
  "ffffecddffccf89cg14/99dg10/bfffeffffbd9bbffcfddfdfbffefebfdg19/cfeaffcdeffffdfdffcffcf",
  "fffeefeffeefffffffdg13/ef9ffeefeg32/eefffffffbffffffffcfffffdg11/"]

/-- Packed bitset 43 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask43 : Nat := sunMask% [
  "g13/dffffddddfffdfdffddfdg14/dg12/ddffffffdg22/ddg21/ddffffdfdg27/efcfcg13/efdfffefffa",
  "ffffffdffeff9ffffffefffafeffffbff9g23/ag11/afafffffffffbfbfeffffdg24/cfcfceeeefecfecdf",
  "eeffefddfddfffffffefeeffcfefccffffffddffdfedfddfcffccdg37/dfffffdfdcfefefffefeeeg14/ef",
  "ffebfeaffbfbbffffffffbfffffffaaffefeg21/aeffffbfaag16/ag10/efffeffffffbfbbffffffffeg29",
  "/9fff99affeffeffddffffcfaffffbfefffffffffdg11/dfafffdfaffebbg15/cdg12/bbfffbg22/d9g27/",
  "cceffffdeffffcefffeeefffcefffffffdfffeefffcffffffdffffccfdg32/efeg10/dg11/ceg14/cfdfcf",
  "ffffffcdccfecfdcffcfcceffeeefffefffffffffeefeeedccfdfffffffeefefeg14/dccfffffffeefefeg",
  "13/eg10/cefccg17/efafebfaafffefefffeffffefaffeabfffffffbffffffffeaabfefffafebefefffeeg",
  "14/efefffffffeffafbffffffbg15/bbaffaeg22/ef8fdfcfffdfdcffffffbfffeeefffefffffffdfffeea",
  "fffffffdfdcffdfcc8g15/cg13/bffffeafffffffdfdcfffffcffffccg14/df9dffffefeffffffeffddfff",
  "ffffffbfaffffeffffffffefffba9dbfffaffbefffbafbg14/b98g10/afbaffffafdffffffffefeffffe9f",
  "f88g302/efffefeeffffeafefffffcffcfffeffefefffefffffbfddffbffffc8ffffcffcffccffcg25/eff",
  "feg13/effeg11/cg20/efebbfeaeeffeffeffffccbffeeeg32/ecfcg15/9f9ffffffffefeffffffafff9fb",
  "bfefdffffffabg19/efefeg13/dfdffcdfcg14/cfffffeefefefffffffdfdffccg19/dfffffffffefeg17/",
  "dg27/dfffcfffffedffffffdg12/effedfcfffdfeffcfffffffdffffffcffffdcffeg29/effeg42/ccffff",
  "fffffaaefffffeffffccfffefefffeeffffffcdffefefffag12/cfdg14/accg15/afebffbfffffffcfffff",
  "ebffafdg16/9cfafeafebfb9ffffffffbffccaffafeeefeeffafafeg13/efedcfffb9cg15/eccg17/eeg12",
  "/efafcabff9dg14/effddffff99cefffffeg14/bfefffff8fffddffffbf9fffffaeg26/bfffffffeefffbf",
  "efffbbfffbbfeffffdffffbceffdg17/d9fffbbg11/dfffffdfffbbg18/bbffffffffdbff9f9f9g17/dg10",
  "/bfbffffffbf9bbfffffffdfbf9bg166/ddg22/dfffffeg11/eg11/dg29/dg61/ddffdfecfccfffffffeff",
  "fefffffffeffeffcfffcdfffffffcffdfecfdcfccfdfdg15/dg21/dfffffcffcfffffefcefcg20/8dfffd8",
  "f8bffedfdg10/effeffdg11/bfffffag29/a9ffffffffefffffafaffebd9bfffdfdffffaffebffbg15/efd",
  "ccffffffcccdcfefffcfccfdffffffffcfdfffffefccffffffdfffdfeeddcfccddeg15/cdg14/eeeg10/cf",
  "fcfffffffceedcg16/9d9dffbf9fffffffffddf9ffdfbg23/b9fffdfffffff9ff9d9g15/9dg10/bfbbffff",
  "bbffbfbffffffdffffbg21/dfddffffdg30/dg11/dffffffffdg23/dg32/dg26/cf8fdfb99ffb8cffcfdcf",
  "fcff8affffffffeeffffefccfffffffeafffffe9cffcecg16/a8g16/bfbbg10/dfffff8ffeaf8g14/effbe",
  "ffffff8fdfdfecffffaefeffffbbbedfdfff8fffdcefbfbeffffffecdddfccb89cg14/99dg10/bfffeffff",
  "bd9bbffcfddfdfbffefebf9g19/cdeaffcdeffffdfdffcffcffffeafeffeeffdffffdg13/cf9ffeefeg32/",
  "eefffffffbffffffffcfffffdg11/"]

/-- Packed bitset 44 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask44 : Nat := sunMask% [
  "g25/dffffddfdg27/ddg30/dg21/dg35/efcfcg19/efffag19/efffafeg31/ag23/bfffeg29/efcfcfeeef",
  "ffffeffeeffffddg28/dg11/dffffdg37/dfffffdfdg10/eeg15/efffeg27/eg86/eg29/dfffdffffeffff",
  "ffdffffefag57/edg70/efffffdfffffeeg22/eefffcg11/ddfdg32/efeg10/dg11/eeg26/dffffecfffff",
  "dffdefffeg14/eefefffeg31/cdg26/eg10/dffcdg17/efffebffffffefefffeffffefafffabg16/efaffe",
  "g31/eg35/bffffeeg160/9fffffeg24/ag13/efffbag33/deg13/effffag10/efeffffedfffag302/efffe",
  "fffffffeffefffffcffcffffffffeg33/dffdg58/cg20/efebffefeeffeffeffffccg41/dg17/dg17/bg10",
  "/dffffffbg20/efefeg18/effeg21/efeg15/dg223/ccg10/aefffffeffffccg21/efffffag12/dfdg15/c",
  "g16/afebg10/cfffffefffafdg40/efeg57/cg41/dg163/9fffbg43/bg12/dg53/dfbg170/dg22/dfffffe",
  "g53/dg61/ddfffffcfecg38/eg10/dffffdg15/dg27/cffcfffffefdffcg20/edg10/eg31/bfffffag45/e",
  "faffefdfffffdg29/efffcfffffffcffcfffffcfdffdg26/dg12/dddg34/eg10/cffcg10/ddg160/dfddg4",
  "7/dg32/dg59/cfdfdffdffffedffeffdffcffdag25/eg11/dfdg17/cg16/bffbg10/dfffffffffag16/eff",
  "bg11/dfffffffeefefffffbbeg12/efbfbeg12/ddffddg15/ddg22/bbffeg12/bfdg19/cffeg11/dffdffe",
  "fffffefeg84/cfffffdg11/"]

/-- Packed bitset 45 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask45 : Nat := sunMask% [
  "g13/dg11/dffffdg30/ddg29/dg22/dg63/ag19/efffffeg43/efafffffffffbfffeg31/efeffefffeffef",
  "feeffffdg29/dg54/dfffffdg12/eeg15/efffeg26/eeg52/ag33/eg35/effeg85/bg57/eg11/eg23/eg52",
  "/eg24/eg19/efffffffdffffecg12/eeg14/eefefffecg29/dg28/eg13/eg22/ebffeg19/eag17/efaffeg",
  "29/efffffffffeffffbg23/bfffeg161/bfffffeg38/effffadg44/efbg18/effffedg306/eg11/eg18/eg",
  "17/bffffccg40/eg53/efefffefefffefffffffefbg56/bg10/efeg10/bffbg31/efeg20/dffeg21/efeg4",
  "5/efeg203/bg40/bg29/bg17/bffbffbg14/bffbg18/bg11/bg11/efag77/eg14/bffbfffbg163/bfffbg2",
  "3/bg67/bffffffffdbffffffffdfbg316/dfffffcfeg39/eg59/dg10/dffeg21/dg10/eg31/bfffffag39/",
  "efffffffeffefd9bfffdffffffaffefffbg15/efffefffffffeg10/dg29/dg49/eg10/cg12/eg213/dg92/",
  "efffdfffffffefffefffffffffag25/eag29/ag20/bg20/eg16/eg10/effffffdffffeffefffffffeg50/9",
  "g23/bbfffeffffdfbffeffbg23/eaffeg11/cffeffffeefeg66/eg17/cfffffdg11/"]

/-- Packed bitset 46 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask46 : Nat := sunMask% [
  "g25/dfdffddfdg14/dg12/ddg29/dg60/dfdg15/dg14/dg83/dg26/dfffeeeffcffcffeeffffddg10/efee",
  "ffcfeffefffffffdfffffdffffdg42/dfffffdfdg11/eg19/efffag22/efffefeg22/eg46/bffbffffffff",
  "eg33/99affeffffffdffffffaffffffefffffffffdg54/bbg55/ceeffffdeffffeefffffefffcefffffffd",
  "fffeefffcg11/ddfdg32/efeg10/dg12/eg14/efdfffffffffcdcffecfffffcfcdfffeg15/eefefffeg30/",
  "dfdffffffffefeg29/eg18/efffebfaafffefefffeffffefaffebbg17/aaffefffffefeg23/efffffffeff",
  "affffffffbg15/bfbffeg25/8g17/bfffffeg11/dfffffag47/bg43/dffdffffffeffffffeg13/bfag13/e",
  "fffbafdbfffffffefffbbfbg16/cg10/efbaffffafdg10/effffe9ffc8g302/effffffeffffeafeg15/efe",
  "fffefffffffdffffffffc8ffffcffefffdg46/effeg34/efbffbeefffffeffffccg41/dg15/bfdg10/eg17",
  "/dg27/efeg17/dffcdg16/effffffefefeg12/ddg29/efeg45/dfffcg13/dg15/effcfffffeffcg14/eg38",
  "/effeg42/ddfffffffffbg41/bg29/bfdg15/bffbffbg17/bfdg28/dg11/cfeffeffeffffffffeg17/efff",
  "fffdg52/effefffdg15/effddffff9ddffffffeg14/bfefffffcfffddffffbffffffffeg35/efffbfffffb",
  "bfffbffeffffdfffffdfffdg17/d9fffbbg11/dfffffffffbg19/bbg12/9fbf9g17/dg10/bfbg18/dfbf9g",
  "168/dg22/dg59/dg62/dffdg25/effeffcfffcffffffffefffffcffcfdffdfdg37/dfffffcffcfffffefdf",
  "fcg21/dffffbf9fffeffdg10/effeg14/bfffffag29/bg15/afaffebd9bfffdffffffaffebg22/cfffffff",
  "cedcfffffcfdffdffffffffdfdfffffefccg13/effefddddg16/dg17/eg24/ddg160/dfdfffffdg30/dg77",
  "/dg30/dffdffffddffffffffdffdg17/ddffffffffbg10/dfdg16/bg17/bg13/dfffffffffbg16/effbfff",
  "ffff8fdfdfffffffaefefffffbbedfdfffdffffcefffbefffffffcffffddfb9dg14/dfdg19/bffbbffffdd",
  "g34/effcffffffffdffdffeffffeffeffeeg86/dg11/"]

/-- Packed bitset 47 in the quad geo8r06neg z certificate. -/
noncomputable def certificateQuadGeo8R06NegZMask47 : Nat := sunMask% [
  "g30/ddg29/ddg29/dg22/ddg93/bffbg47/bg33/dffffffeeffcffeffffffffddg29/dffffedg47/dfffff",
  "dg10/efeeg15/effffffeag14/bfffffffeg27/aeg35/eg22/eg35/affeg44/ag41/bg55/ceg16/eg18/eg",
  "77/eg15/eg23/cffffffeg15/eefefffeg30/dg39/eefeg22/efffeg19/eg23/efffffeg33/effeg26/eff",
  "eg206/eg11/effbg35/eg20/efffffdg306/eg11/eag10/dffffffeg17/bffffc8g40/eg53/efefffeaeg1",
  "6/eg53/bg10/efeg45/efeg20/ddg23/efeg45/efeg202/bbg40/bg29/bg17/bfffffbg17/bg171/dg47/a",
  "eg35/eg10/bffffffeffffdfffffceg48/bg87/dfbg316/dfffffcfeg39/efffffcg64/ceg23/dffffbf9b",
  "g34/bfffffbg45/afbfffbd9bfffdffffffbfffbg29/eeefffffffffcg35/eeg40/eeeg63/dg83/bg11/dg",
  "143/dg30/dg17/dg30/bg29/bg41/bg16/eg10/8g11/aeg35/cg24/9g12/bffffffffbfbfffffffffdfbff",
  "ffebg24/effcg11/cfffffffeg93/dg11/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R06NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R06NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R06NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R06NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R06NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R06NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R06NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R06NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R06NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R06NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R06NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R06NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R06NegZMask12
private noncomputable def m12c0 : Nat := certificateQuadGeo8R06NegZMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R06NegZMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R06NegZMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R06NegZMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R06NegZMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R06NegZMask18
private noncomputable def m17c0 : Nat := certificateQuadGeo8R06NegZMask19
private noncomputable def m18 : Nat := certificateQuadGeo8R06NegZMask20
private noncomputable def m19 : Nat := certificateQuadGeo8R06NegZMask21
private noncomputable def m20 : Nat := certificateQuadGeo8R06NegZMask22
private noncomputable def m21 : Nat := certificateQuadGeo8R06NegZMask23
private noncomputable def m22 : Nat := certificateQuadGeo8R06NegZMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo8R06NegZMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R06NegZMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R06NegZMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R06NegZMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R06NegZMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R06NegZMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R06NegZMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R06NegZMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R06NegZMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R06NegZMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R06NegZMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R06NegZMask36
private noncomputable def m33c0 : Nat := certificateQuadGeo8R06NegZMask37
private noncomputable def m34 : Nat := certificateQuadGeo8R06NegZMask38
private noncomputable def m35 : Nat := certificateQuadGeo8R06NegZMask39
private noncomputable def m36 : Nat := certificateQuadGeo8R06NegZMask40
private noncomputable def m37 : Nat := certificateQuadGeo8R06NegZMask41
private noncomputable def m38 : Nat := certificateQuadGeo8R06NegZMask42
private noncomputable def m38c0 : Nat := certificateQuadGeo8R06NegZMask43
private noncomputable def m39 : Nat := certificateQuadGeo8R06NegZMask44
private noncomputable def m40 : Nat := certificateQuadGeo8R06NegZMask45
private noncomputable def m41 : Nat := certificateQuadGeo8R06NegZMask46
private noncomputable def m42 : Nat := certificateQuadGeo8R06NegZMask47
private noncomputable def m43 : Nat := (sunMask% ["g4320/"])
private noncomputable def m44 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [48108, 285613, 157743, 38766, 108710, 49511, 69721, 10101, 94232, 241178, 157813, 10226, 26923,
    266364, 303692, 94093, 10484, 53418, 79079, 115403, 52608, 260696, 34479, 61592, 100664,
    100720, 142058, 79033, 285990, 107090, 150288, 53451, 123068, 48519, 69889, 27296, 107843,
    26734, 26738, 150329, 94704, 28172, 64639, 79329, 45906, 247665, 331047, 37695, 180207, 10891,
    317031, 248831, 370654, 373912, 42695, 188214, 266418, 45852, 115461, 205536, 150546, 299150,
    247970, 222586, 312114, 101009, 302153, 11841, 94797, 42975, 1018, 208722, 270560, 111530,
    287446, 266536, 39449, 300292, 150501, 199566, 222302, 70872, 11757, 205514, 208745, 35867,
    35063, 43689, 39139, 48495, 302307, 317567, 42808, 79678, 11406, 79887, 107063, 43758, 11151,
    158208, 129974, 1195, 147196, 80336, 158204, 112276, 300359, 35087, 272350, 193467, 158303,
    49901, 45246, 28540, 12330, 43925, 46700, 48907, 11489, 158279, 108373, 71038, 11693, 136934,
    1510, 64779, 53789, 80556, 196114, 101628, 150639, 28586, 44770, 44810, 95432, 49866, 64878,
    68370, 95332, 321881, 28369, 101078, 95352, 115878, 2296, 70525, 112470, 50596, 303184, 35014,
    267657, 158936, 149928, 189597, 46714, 205900, 80719, 54192, 62180, 327244, 355310, 13936,
    67164, 2166, 255633, 166333, 163608, 38295, 222055, 163951, 115988, 151478, 72014, 101841,
    46391, 270811, 254979, 301614, 136599, 195279, 97359, 223127, 5317, 109636, 308910, 101278,
    36163, 261096, 29659, 384888, 13047, 163129, 378806, 96467, 242325, 109532, 194067, 64191,
    151223, 321368, 243755, 351865, 29749, 71910, 116726, 201152, 300608, 142954, 49777, 350450,
    97646, 44862, 110091, 312899, 126095, 149118, 46138, 312867, 170660, 270770, 198300, 180560,
    116155, 2551, 97461, 211711, 3975, 112440, 14867, 29687, 164076, 39751, 158569, 268547, 82295,
    54888, 312880, 294071, 223621, 327302, 109737, 40732, 360294, 303181, 299473, 181305, 338004,
    217703, 151615, 130560, 15005, 53036, 304399, 261908, 83092, 282573, 152292, 282459, 117647,
    277984, 83348, 55743, 262038, 73429, 4136, 16731, 65094, 248228, 179500, 165873, 15218,
    392842, 118054, 294576, 229696, 41007, 130826, 179534, 149958, 250376, 30095, 61962, 200417,
    400140, 67277, 126025, 3272, 311457, 83645, 194270, 268433, 170462, 209276, 3375, 131084,
    158811, 200572, 151947, 300552, 132248, 304898, 85162, 218136, 85184, 29132, 361438, 147829,
    131250, 312757, 209353, 171061, 351010, 47112, 84033, 97090, 267167, 327339, 236968, 200777,
    127023, 136557, 294446, 210982, 326522, 315604, 226611, 304718, 248270, 304317, 50631, 291022,
    16500, 222891, 171142, 127075, 178131, 168621, 186719, 95983, 402374, 136800, 229689, 15127,
    167166, 147724, 407623, 128900, 243856, 211968, 143347, 128927, 84632, 16715, 40886, 110149,
    112491, 83484, 262374, 39800, 300490, 40289, 98004, 337611, 212056, 4311, 68696, 190148,
    369144, 236871, 14453, 84806, 130913, 137359, 125961, 359354, 197681, 244093, 159402, 72630,
    5505, 368569, 143437, 194208, 5567, 280526, 137452, 40354, 29047, 46532, 4777, 152642, 15611,
    159473, 164362, 153344, 144201, 288229, 266826, 85104, 159530, 187519, 270612, 5608, 62384,
    153408, 40431, 271591, 152902, 282262, 320680, 206094, 209684, 330364, 331542, 30369, 212080,
    64408, 36801, 85391, 85842, 248063, 105176, 29200, 105222, 178805, 387151, 357850, 38547,
    47160, 338203, 17681, 17742, 72725, 102339, 5640, 30621, 16290, 159578, 5208, 300095, 211894,
    303237, 84420, 375277, 242354, 180907, 82518, 143270, 273397, 83454]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [131949, 73597, 41063, 286245, 194225, 117078, 68736, 82738, 310259, 348534, 152824, 333765,
    116543, 212435, 392927, 17503, 206821, 206145, 61991, 210792, 84107, 113511, 181623, 228317,
    30477, 235516, 17664, 16263, 30643, 350942, 3670, 153596, 334621, 170621, 421507, 295103,
    149431, 405743, 218589, 355406, 290958, 171363, 144669, 125298, 137745, 356857, 250856, 98472,
    41402, 43366, 391557, 371976, 311200, 397901, 288425, 123952, 86105, 262554, 380095, 362416,
    262583, 290970, 239950, 144786, 268807, 137881, 419859, 230182, 394457, 213073, 223673,
    300826, 237374, 406982, 274101, 295445, 227014, 309357, 223836, 5811, 230263, 251044, 392587,
    218704, 145163, 334987, 357934, 344353, 230404, 213327, 295534, 220198, 262790, 390549,
    400678, 86588, 410840, 63838, 6191, 341546, 415946, 19322, 36932, 426051, 263025, 110497,
    145537, 145562, 333789, 148161, 391664, 234199, 230574, 344532, 381351, 263061, 263074,
    253087, 195570, 241091, 362718, 390402, 382716, 374476, 87184, 145759, 271751, 351722, 393832,
    182525, 19828, 402774, 263121, 293150, 394353, 344727, 227064, 422076, 133700, 223962, 299603,
    118711, 124087, 224118, 133813, 382732, 390852, 296001, 237871, 366087, 192530, 400732,
    351252, 428534, 195639, 420089, 99327, 219416, 129008, 375331, 89798, 76239, 155301, 242229,
    406783, 240057, 335052, 89964, 420943, 309935, 380738, 178586, 339172, 129049, 347329, 227461,
    215296, 59367, 47538, 8509, 358598, 372440, 120712, 324340, 369941, 51625, 351311, 245946,
    51690, 326809, 360881, 302236, 329872, 120886, 336488, 404532, 33439, 174023, 246088, 354256,
    47649, 155814, 373102, 45033, 356371, 405570, 37239, 270710, 264620, 99671, 68020, 366334,
    68973, 203641, 395851, 370201, 99741, 349568, 207645, 260413, 90913, 68070, 395913, 99753,
    203909, 207700, 276541, 187463, 23871, 345589, 23930, 337277, 384093, 232306, 23987, 321552,
    184693, 409229, 24023, 423420, 312670, 299787, 186854, 378255, 307571, 297617, 312607, 197255,
    397275, 378548, 24239, 204228, 174599, 248488, 174618, 204349, 121705, 259537, 216266, 9854,
    420174, 297796, 408196, 216371, 259357, 281939, 392479, 300201, 216389, 42117, 91732, 125085,
    161141, 222225, 246533, 331254, 354353, 411702, 350734, 124272, 279710, 51922, 290628, 388740,
    260483, 421474, 51958, 174948, 277118, 325438, 52015, 227584, 286577, 404704, 241840, 238773,
    240669, 241990, 325517, 78238, 25267, 252424, 169108, 148465, 148483, 62853, 423852, 204603,
    254450, 232931, 389355, 249403, 385960, 252535, 314616, 400103, 246848, 42426, 126836, 61062,
    207885, 321630, 364351, 364287, 350368, 401781, 239046, 168851, 333439, 157156, 373886,
    426888, 424978, 420845, 430786, 414907, 364290, 388130, 265903, 366908, 25855, 254294, 431988,
    334318, 62948, 239217, 404784, 330733, 417365, 292144, 52418, 204791, 135807, 210859, 403175,
    432006, 204967, 208441, 100394, 226267, 326627, 141878, 298698, 353667, 26326, 249540, 217382,
    48082, 422841, 45148, 298826, 136098, 325613, 42511, 377291, 411208]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 114806, 34353, 100646, 34325, 43579, 93983, 48810, 157753, 48218, 166770, 64511, 48449,
    235255, 300212, 63108, 314908, 293757, 111542, 268022, 27089, 42549, 27231, 169403, 150264,
    103049, 94415, 26861, 269590, 220097, 37605, 48509, 142067, 303756, 10337, 66376, 124491,
    270369, 250102, 39245, 161262, 104194, 10641, 242104, 43866, 369525, 189474, 107243, 150049,
    303901, 63219, 330148, 193340, 79007, 10724, 26819, 125496, 128499, 45347, 161312, 39850,
    45297, 28147, 34537, 10352, 695, 284608, 43904, 53711, 136348, 287366, 314933, 101553, 11031,
    284656, 124617, 109440, 351630, 140046, 69380, 150488, 125159, 109199, 108273, 129749, 97341,
    44050, 140101, 12164, 208244, 199213, 217634, 107250, 128633, 108755, 2274, 49913, 70842,
    115762, 10956, 151044, 150922, 52723, 54960, 53945, 142822, 70884, 100909, 272040, 12130,
    150814, 125698, 129950, 266478, 28387, 151021, 105256, 311096, 200057, 209013, 200195, 343377,
    43068, 236604, 351892, 139103, 110058, 13299, 169654, 12584, 272088, 103499, 129932, 11983,
    39397, 28188, 286833, 44082, 124522, 48927, 269915, 123223, 71018, 1694, 104097, 79804,
    128747, 311069, 46052, 13478, 180788, 288086, 147303, 112604, 116685, 200902, 285488, 2784,
    116301, 101816, 97594, 109720, 62298, 140241, 247689, 147385, 335572, 244299, 178962, 105422,
    378836, 151679, 112763, 222988, 101464, 194196, 186011, 153294, 117790, 111592, 190186,
    243954, 273198, 47008, 139127, 161467, 365474, 262174, 97142, 41274, 105813, 62531, 335688,
    70585, 53962, 95005, 269623, 12221, 112504, 30706, 1404, 95123, 35205, 35960, 79617, 115830,
    42874, 1705, 158425, 28422, 335519, 255610, 369329, 200000, 130298, 81661, 211611, 240483,
    272579, 303664, 130445, 205738, 101175, 48279, 308968, 242146, 185905, 95899, 223291, 128876,
    96532, 378065, 266772, 217808, 236785, 101999, 117616, 249588, 405416, 187155, 178273, 256065,
    356847, 189779, 42820, 5363, 73413, 111644, 348515, 96826, 279634, 131923, 170332, 102187,
    40969, 149219, 73651, 143990, 72519, 313073, 255775, 85681, 187793, 229528, 229725, 16966,
    110183, 294610, 200450, 389169, 117826, 243950, 111613, 53136, 84957, 212755, 82689, 82708,
    262159, 15631, 29098, 268459, 131173, 15690, 320104, 256103, 309199, 254994, 56080, 412516,
    38522, 47140, 188569, 261486, 43313, 97186, 200736, 18372, 389167, 171505, 431331, 108495,
    237447, 118534, 242944, 417769, 234073, 320845, 402008, 202053, 288665, 148148, 425289,
    333806, 171858, 370765, 198018, 186219, 90062, 417990, 423320, 215625, 289457, 307324, 60087,
    366355, 392408, 420753, 419698, 422704, 345525, 264758, 156494, 9568, 186879, 265032, 246393,
    372187, 184941, 340397, 77491, 60739, 188015, 426512, 129439, 247596, 358933, 238684, 301392,
    260541, 432018, 141621, 78454, 243443, 138449, 61128, 162988, 168291, 420877, 26275, 359548,
    234961, 401959, 148626, 37488, 78725, 428497]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [43539, 266316, 37518, 45165, 127252, 26976, 43847, 44726, 108726, 157950, 37555, 42615, 208486,
    26955, 112105, 10750, 49336, 94670, 161223, 260770, 79705, 71076, 160868, 42760, 312788, 559,
    1161, 158132, 66908, 70674, 268249, 1386, 38961, 148690, 364365, 80748, 338088, 136767,
    325784, 383037, 34696, 112514, 115860, 104432, 124925, 150897, 28402, 272702, 239758, 139075,
    117379, 279604, 180368, 82202, 82997, 269615, 236184, 151494, 151523, 178267, 226890, 83216,
    273098, 339686, 273215, 40509, 311693, 43306, 222416, 380137, 418686, 198398, 256219, 213361,
    383676, 306837, 370186, 9320, 311921, 381146, 203895, 186292, 420820, 66259, 146964]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 7, -8) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43539, 315678, 161225, 38775, 43847, 34373, 44726, 37555, 26955, 157950, 208486, 48201, 142720,
    248199, 34451, 112105, 10049, 42760, 576, 43717, 312788, 1161, 169562, 52661, 12704, 66908,
    34580, 268249, 38961, 158132, 208841, 322515, 101681, 338088, 325784, 272228, 70674, 129532,
    53840, 104432, 28101, 101614, 124925, 150897, 28402, 293891, 95558, 199731, 236169, 13007,
    68436, 2262, 269615, 248915, 136767, 222645, 38379, 341112, 190063, 153220, 164564, 354421,
    170402, 69246, 4584, 148794, 311693, 43306, 383037, 380137, 198398, 295405, 105949, 113940,
    213361, 19624, 306837, 425196, 9320, 378584, 420820, 146652]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 5, -8) (1, 1, 0) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [266316, 37518, 45165, 199424, 127252, 26976, 108726, 37565, 42615, 208486, 286010, 94670,
    160868, 161223, 559, 1386, 27944, 64146, 1161, 128571, 268249, 53840, 227851, 199731, 293925,
    364365, 80748, 180368, 376114, 151523, 325784, 151696, 383037, 129532, 1367, 112514, 104432,
    70497, 101614, 150897, 160809, 148690, 187743, 236365, 239758, 117379, 109690, 169671, 68436,
    196452, 82202, 200267, 82997, 151494, 72063, 226890, 83216, 273098, 40247, 217886, 40936,
    339686, 180687, 118127, 85733, 31551, 273215, 148794, 237182, 31593, 309051, 40509, 311693,
    16193, 43306, 198398, 393649, 190841, 305243, 256198, 274439, 57190, 182455, 306837, 392306,
    210300, 375009, 121080, 9320, 311921, 381146, 186292, 42219, 66259, 146964, 415244]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [315678, 45165, 38775, 161223, 127252, 34373, 48886, 286010, 27173, 157950, 43717, 248199,
    112107, 27905, 94670, 66908, 108726, 34580, 1386, 293925, 148690, 52661, 322515, 42615,
    158132, 364365, 70443, 169671, 151696, 70674, 129532, 112514, 70497, 150897, 227851, 80060,
    189600, 239758, 117379, 196452, 279604, 82202, 151494, 72063, 248915, 226890, 40936, 69246,
    148794, 311693, 43306, 383037, 72751, 305243, 213361, 268982, 19693, 57190, 182455, 392306,
    210300, 121080, 311921, 99969, 232851, 326404, 210522, 255552, 356590, 146772]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 315678, 34394, 100646, 38775, 93983, 166770, 157753, 48218, 34373, 48449, 186, 114, 66908,
    235255, 63108, 26955, 161225, 111542, 94119, 269590, 268022, 157950, 69799, 46034, 139071,
    10200, 112107, 27231, 94259, 94286, 248199, 103049, 124456, 48509, 43719, 37638, 293791,
    285632, 52637, 169403, 161312, 27503, 34451, 27004, 272228, 320568, 48201, 45347, 124491,
    10641, 37605, 104302, 27873, 34537, 369525, 142720, 189474, 64492, 34580, 43904, 369466,
    330148, 148690, 169562, 303901, 193340, 284608, 129532, 80086, 28101, 53711, 109440, 10352,
    123157, 101553, 287364, 69380, 80060, 52661, 26819, 205444, 169485, 72779, 125698, 105256,
    177922, 49463, 310166, 240431, 70674, 128633, 150814, 2284, 70842, 28240, 44082, 158132,
    269915, 124617, 211534, 351630, 236169, 338088, 103499, 112504, 80232, 208841, 150922, 11265,
    147303, 308968, 13007, 17764, 151679, 73413, 125840, 354421, 378148, 53945, 142822, 35041,
    30706, 129932, 34851, 11983, 1404, 95123, 129994, 101614, 115762, 28387, 123223, 71018,
    104097, 311069, 351554, 1848, 2304, 66421, 136516, 369329, 189614, 116085, 101724, 200902,
    236500, 2784, 46357, 43068, 97594, 338098, 160848, 12584, 73178, 14379, 187155, 256065,
    112763, 5363, 176124, 218295, 96826, 65081, 222988, 170332, 170402, 117790, 31420, 273198,
    206056, 143528, 206676, 221116, 365474, 272040, 112514, 189302, 29269, 140101, 70570, 61802,
    28114, 10956, 1694, 107286, 130298, 211611, 200844, 54188, 116661, 348722, 28778, 253939,
    285488, 46756, 371379, 112065, 161883, 360463, 303143, 82239, 242146, 30912, 29798, 96532,
    248915, 222645, 13299, 38379, 169654, 14261, 266772, 273330, 346738, 178962, 341095, 236785,
    378836, 101999, 262342, 212263, 131749, 249588, 405416, 190063, 15106, 239858, 97790, 153220,
    164564, 84606, 279634, 101464, 40936, 74514, 255767, 69246, 273427, 229528, 111592, 229725,
    16966, 132045, 294610, 407839, 321302, 105068, 268423, 239731, 143455, 149274, 105098, 131114,
    82691, 335408, 262159, 108455, 148794, 41198, 30240, 82727, 15690, 17256, 254994, 223464,
    105195, 105813, 102325, 294387, 311693, 16193, 273279, 181633, 335688, 126413, 212972, 365578,
    315801, 237413, 108495, 237447, 432044, 148068, 110456, 370739, 242944, 213361, 404189,
    242509, 268982, 322077, 19624, 19657, 329789, 401453, 419506, 387844, 198018, 375358, 337825,
    283931, 238129, 99522, 99579, 243272, 276082, 285191, 120985, 215625, 358772, 44502, 384700,
    307324, 60087, 392408, 385114, 394321, 372187, 276776, 106687, 99969, 378584, 184933, 24483,
    242645, 409282, 350678, 419264, 141461, 188015, 129439, 225887, 290651, 260541, 308207,
    146652, 238901, 141621, 78454, 315531, 363625, 290741, 234821, 234838, 265868]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 1, -4) (1, 1, 0) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [298902, 114806, 43539, 34353, 42549, 34325, 208486, 43579, 27089, 44726, 220097, 310421, 43866,
    150264, 10337, 107243, 63219, 161262, 303756, 150049, 129950, 199593, 312788, 12164, 200195,
    109199, 100909, 38961, 266478, 11031, 107978, 115830, 217634, 255610, 46052, 278025, 103059,
    270369, 12138, 53840, 28188, 79947, 293891, 42874, 95558, 79804, 140046, 243687, 13478, 81661,
    180788, 288086, 303664, 54216, 360424, 48279, 343377, 12449, 109720, 269615, 62298, 140245,
    178273, 309023, 300655, 186011, 153294, 4584, 193781, 105757, 15631, 161467, 97142, 152964,
    62531, 97186, 198398, 389167, 295477, 105949, 402008, 310646, 202053, 195042, 366355, 425196,
    420753, 419698, 215845, 211364, 340397, 420820, 204680]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 3, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [267839, 298902, 43539, 69746, 34353, 128469, 52558, 34325, 69657, 26637, 43579, 48464, 53394,
    103, 310421, 220097, 79007, 43866, 34659, 163748, 27173, 168422, 196411, 286010, 199478,
    100909, 1254, 10930, 107978, 45386, 115830, 167012, 255610, 105287, 360424, 107362, 178273,
    309023, 278025, 103059, 270369, 43699, 12138, 196099, 11031, 79947, 151028, 95558, 79804,
    243687, 30799, 294244, 384873, 255323, 139429, 40186, 83157, 105481, 96914, 236701, 176164,
    83611, 4584, 164310, 82716, 147513, 198398, 211204, 310646, 213536, 377709, 401485, 328617,
    264453, 195042, 77735]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, 1, -8) (1, 1, 0) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [48820, 100705, 34353, 48886, 34325, 43579, 94415, 220097, 27089, 53394, 78991, 100927, 286010,
    43866, 10724, 34733, 79007, 129749, 150264, 107814, 10337, 107243, 63219, 64519, 27173,
    150049, 235125, 199593, 161262, 100909, 129950, 208244, 217634, 200195, 128499, 109199,
    260877, 70497, 11031, 1705, 64749, 46052, 288086, 48279, 117444, 109720, 111644, 105481,
    270369, 39397, 28188, 266478, 286833, 151028, 115830, 42874, 151044, 44793, 79804, 11897,
    150488, 52723, 13478, 81661, 272579, 303664, 360424, 159100, 68436, 294244, 384873, 343377,
    62298, 140241, 178273, 244051, 149219, 72519, 186011, 111613, 110236, 218371, 161467, 85076,
    237008, 389167, 171505, 149530, 113940, 392306, 371715, 155510, 8672, 353172, 417990, 289457,
    195042, 211364, 340397, 368194, 255552]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [52558, 100705, 48464, 100821, 69746, 103, 78991, 26802, 53394, 37596, 103059, 100927, 150264,
    64519, 286010, 79007, 27173, 115419, 311416, 34659, 43699, 107814, 54001, 128499, 163748,
    199478, 27868, 167012, 235125, 199593, 39259, 338072, 11031, 79947, 151028, 105287, 13478,
    294244, 117444, 140245, 309023, 53537, 80381, 243687, 30799, 199869, 291342, 12449, 255720,
    376078, 12502, 162081, 40186, 124712, 83157, 268648, 109575, 127321, 96914, 46955, 176164,
    186011, 83611, 170907, 151836, 149079, 278027, 193781, 110236, 304874, 218427, 161467, 85076,
    261717, 73998, 112857, 250797, 282933, 211204, 310646, 289457, 424476, 423937, 269508, 34045]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [34325, 127248, 48218, 42615, 37565, 45165, 314908, 235255, 48886, 269588, 103049, 94415,
    199424, 38823, 27231, 26861, 37674, 69799, 42937, 142044, 63101, 129679, 300214, 79161,
    199453, 27004, 242104, 270369, 108726, 161223, 64519, 139340, 293747, 193340, 124491, 104332,
    26819, 27089, 48509, 125496, 123095, 27787, 70000, 34922, 38949, 128499, 161262, 64146, 10337,
    70071, 322432, 94451, 272009, 34733, 139851, 284608, 139864, 408041, 163065, 46090, 48187,
    210882, 64749, 139831, 128571, 559, 293836, 79007, 357728, 260809, 94670, 287366, 104127,
    115513, 10724, 107243, 45398, 293185, 104194, 287963, 402501, 136348, 871, 27985, 303901,
    11792, 43904, 189302, 104432, 199213, 969, 114824, 291472, 103142, 286010, 330329, 129749,
    227851, 211512, 150488, 52661, 37580, 64686, 39850, 294038, 1616, 29269, 1057, 148690, 314933,
    52723, 107250, 288014, 128542, 43866, 369525, 128633, 150814, 377871, 1386, 125698, 101614,
    220131, 236365, 108273, 95309, 63984, 80360, 39397, 104097, 351630, 140046, 236169, 80060,
    169671, 247948, 53537, 272088, 49913, 28238, 290022, 129950, 70497, 150897, 208244, 151044,
    46052, 13478, 236720, 116301, 167082, 200195, 109720, 351892, 28977, 376114, 14190, 139103,
    53962, 53972, 71510, 112514, 11983, 140017, 1453, 28188, 286833, 95651, 79804, 335519, 112421,
    196507, 68436, 196452, 199869, 186689, 50511, 343377, 200267, 226823, 82997, 223291, 35361,
    247689, 151523, 72063, 335572, 243309, 381185, 73413, 348515, 131923, 115119, 117790, 190186,
    117038, 181524, 362007, 416293, 123438, 140980, 129532, 12221, 35960, 28665, 124577, 266478,
    68534, 42874, 39556, 1705, 28422, 136453, 2304, 107286, 68549, 180788, 242387, 97368, 200057,
    112604, 209039, 304163, 211688, 211544, 212165, 13906, 201663, 12440, 82202, 101816, 82310,
    151494, 29781, 163179, 206521, 147385, 96532, 108962, 13299, 404892, 130044, 164477, 236441,
    137066, 31172, 176095, 84469, 151679, 151696, 5363, 176120, 301908, 46192, 130794, 170332,
    341010, 109014, 244051, 130872, 262124, 186011, 111592, 137343, 53136, 73907, 304882, 152662,
    17186, 364413, 147513, 161467, 85793, 153392, 171003, 102277, 294676, 250751, 63477, 294386,
    48588, 383037, 95005, 35041, 48957, 12160, 115830, 124617, 61770, 80990, 292462, 240483,
    239758, 303664, 285513, 279604, 117431, 123340, 13156, 73027, 62298, 248915, 66506, 39789,
    169652, 291592, 49701, 12584, 160931, 304084, 143770, 217808, 243808, 158733, 290829, 131739,
    105422, 236785, 378836, 226890, 117616, 280111, 311600, 83216, 178273, 256065, 261998, 212483,
    356847, 124729, 31247, 111644, 127319, 241342, 97867, 40247, 137241, 189825, 5401, 15242,
    105517, 40936, 250449, 73651, 310235, 317800, 144039, 194196, 313073, 117742, 153294, 180687,
    46481, 15443, 200445, 117826, 65602, 118127, 369559, 84957, 110236, 96937, 83673, 212755,
    300699, 108084, 148794, 15690, 256103, 221432, 237182, 309199, 152805, 3522, 309051, 271639,
    412516, 341033, 187130, 304925, 15887, 282135, 312229, 181562, 17408, 51149, 98298, 208557,
    55470, 30429, 186732, 104727, 249750, 55546, 97186, 181218, 72751, 74155, 153629, 50411,
    432054, 393649, 305237, 56708, 312279, 320845, 413072, 86764, 148125, 375489, 432078, 57050,
    182455, 334939, 330415, 330429, 173397, 348486, 416594, 404483, 198018, 328469, 297050,
    240045, 403458, 186217, 392306, 128224, 120762, 159999, 120793, 389672, 372320, 349469,
    417990, 423320, 401538, 33483, 215625, 356343, 289457, 249185, 384043, 286472, 121080, 37285,
    366355, 162751, 335056, 419698]
private theorem eq12c0 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 3, -4) (1, 1, 0)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [393616, 311921, 264758, 381146, 376838, 276489, 49055, 393325, 339389, 66017, 264939, 208418,
    62777, 9568, 9603, 246397, 197448, 372187, 340397, 60739, 281959, 411681, 121898, 371791,
    349961, 397680, 141527, 238684, 134601, 354314, 219794, 429517, 238716, 227618, 149724,
    280683, 249391, 396327, 232851, 271244, 210522, 432018, 286604, 428492, 134877, 122359,
    255552, 366676, 216853, 243443, 161174, 234821, 234838, 291458, 25987, 139785, 325578, 233305,
    239289, 146945, 66259, 420877, 148609, 234961, 324932, 217405, 66297, 401959, 415244]
private theorem eq12c450 : m12c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 3, -4) (1, 1,
  0) c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 3, -4) (1, 1, 0)
  (c12c0 ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [26587, 37530, 266316, 100646, 34353, 166770, 34312, 48810, 268022, 93983, 48449, 26976, 37518,
    129704, 199384, 157753, 161246, 111542, 139976, 64546, 695, 109202, 28442, 109440, 217634,
    27689, 34537, 100840, 142067, 250102, 1367, 12130, 27944, 108808, 109199, 53945, 100909, 2274,
    97341, 11031, 103383, 53711, 104496, 101175, 109690, 2784, 2804, 292447, 185905, 236604,
    325784, 273112, 105750, 142822, 108755, 30706, 269915, 80453, 199731, 130298, 211611, 288066,
    2466, 117379, 163385, 236500, 197475, 158633, 54960, 266772, 244299, 189779, 339686, 29033,
    187793, 389169, 85733, 31551, 273215, 82689, 335409, 320104, 40445, 97142, 3598, 16193,
    389469, 196770, 57186, 169067, 307324, 60087, 312567, 204167, 174528, 220310, 77359, 184941,
    426512, 141833, 122737, 162988, 146964, 387100, 78725]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 7, -8) (1, 1, 0) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [100646, 34353, 100705, 93983, 34312, 166770, 38775, 48449, 48810, 268022, 94119, 169403, 63108,
    111542, 49245, 45347, 157950, 66376, 157753, 37596, 27173, 70495, 161312, 150049, 64546, 695,
    39020, 101553, 369466, 221959, 34851, 189474, 211479, 109440, 70443, 39438, 34537, 142067,
    70674, 71018, 105256, 53711, 27689, 125159, 255699, 292447, 54960, 53394, 100909, 108755,
    2274, 269915, 150922, 39478, 12696, 101175, 2784, 2806, 84389, 97594, 178962, 46900, 116509,
    279634, 222988, 29033, 389169, 223464, 109199, 53945, 142822, 70884, 112504, 30706, 70842,
    11031, 44082, 79974, 208191, 54020, 211611, 360424, 236500, 255720, 95899, 266772, 244299,
    104965, 152381, 50752, 185969, 54622, 85681, 43245, 294610, 378148, 82689, 335408, 188374,
    164390, 40445, 190532, 97142, 47140, 4988, 16193, 335688, 315801, 268955, 276082, 384700,
    307324, 60087, 430768, 337256, 394321, 184941, 188015, 129439, 301392, 326404, 391358, 353577,
    122737, 162988, 146964, 387100, 78725]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 5, -8) (1, 1, 0) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26587, 69607, 266316, 37530, 166770, 34353, 62, 199384, 129704, 37596, 161246, 239544, 69974,
    10139, 208654, 280288, 242113, 168417, 157753, 66795, 217634, 61576, 289968, 53394, 109199,
    107183, 103035, 142067, 186894, 351827, 28442, 53711, 344031, 84389, 110033, 79689, 2274,
    97341, 320581, 108808, 48611, 103383, 199731, 49482, 104496, 254894, 104895, 2804, 169724,
    46900, 239908, 223464, 286996, 163654, 80096, 12151, 147218, 269915, 79974, 299125, 49981,
    64695, 12609, 268481, 130404, 314962, 35572, 197475, 185905, 195301, 304050, 158633, 244299,
    104965, 16450, 159198, 36437, 317106, 118075, 239887, 367391, 389169, 243954, 273559, 132440,
    40445, 261859, 31878, 337911, 107570, 388315, 389469, 213383, 334056, 215593, 312567, 326574,
    174528, 412344, 184941, 315426, 280832, 219714, 426512, 141833, 122737, 372158, 284506, 78725]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 7, -8) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [100705, 48449, 129704, 239544, 161246, 38905, 37596, 63959, 199384, 45347, 280288, 38868,
    161312, 61576, 208654, 70495, 242113, 64546, 69451, 243513, 34748, 100840, 483, 107814, 382,
    221959, 186894, 695, 39020, 289968, 990, 27689, 34537, 48619, 54020, 189474, 42750, 115,
    277822, 103035, 351827, 70674, 80096, 30706, 28387, 150922, 49482, 39438, 169724, 269604,
    31046, 53394, 294027, 299116, 80602, 71018, 103383, 29300, 150601, 104496, 268481, 254894,
    12696, 210972, 101175, 341060, 104895, 197475, 84389, 236604, 124972, 97621, 46900, 43152,
    116509, 46210, 239887, 244278, 239908, 223464, 302674, 286996, 272040, 112504, 35922, 1611,
    147218, 112297, 160809, 36027, 80453, 79974, 208191, 142776, 48333, 335542, 404016, 195301,
    71941, 160920, 304050, 116025, 250407, 143753, 286673, 104965, 346738, 188461, 152381, 164582,
    54622, 118075, 180669, 286263, 240752, 43245, 164643, 378148, 206040, 31551, 140469, 17274,
    109041, 40445, 261859, 327356, 311690, 335688, 56676, 292581, 392808, 213383, 392996, 213723,
    235613, 199085, 398321, 215149, 339942, 99561, 276082, 370023, 334056, 215593, 314268, 307324,
    430768, 411616, 412344, 315426, 426512, 279504, 326404, 391358, 141621, 135342, 287190,
    260044, 176704, 141814, 387096, 78725]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 5, -8) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [100646, 38775, 48218, 48449, 100705, 48820, 248199, 48886, 38823, 10200, 27231, 69799, 150264,
    111542, 199453, 78991, 94119, 128484, 49245, 27004, 37596, 157950, 64519, 277822, 38868,
    242104, 53394, 26819, 193340, 124456, 27173, 94451, 161312, 27787, 66376, 322432, 286010,
    128499, 210882, 34733, 115588, 10641, 100927, 161392, 211479, 357728, 107243, 221959, 695,
    189474, 79007, 64546, 70495, 34537, 128633, 243526, 369466, 163720, 39259, 42634, 104127,
    211489, 103330, 37990, 64492, 100980, 235125, 287364, 311069, 11905, 63219, 52661, 39438,
    107814, 199593, 148690, 70386, 70443, 10352, 108273, 103499, 260877, 101553, 1616, 268473,
    335519, 236169, 80060, 11465, 293185, 70674, 129532, 112504, 189302, 158898, 169596, 150922,
    140046, 53537, 291001, 80086, 35922, 34851, 70497, 28188, 68534, 10952, 351554, 117444, 82455,
    31046, 299116, 1453, 80360, 39397, 44078, 27522, 151028, 54020, 44791, 61770, 236720, 101175,
    167082, 96491, 322579, 130200, 12584, 95309, 377871, 30706, 28664, 290022, 101614, 44082,
    70606, 95651, 124522, 205680, 71018, 105256, 79974, 1848, 189600, 116085, 111568, 228320,
    112421, 116661, 69021, 101681, 12704, 272579, 46756, 341060, 82903, 236500, 322232, 338072,
    68436, 199869, 290870, 255720, 247689, 228106, 31038, 143753, 286963, 262124, 167500, 389168,
    3296, 159509, 312229, 164390, 416293, 35041, 112514, 1705, 208191, 208841, 79804, 316016,
    36049, 260172, 369329, 268481, 357773, 200844, 322515, 12696, 272575, 303664, 212165, 2784,
    84389, 2961, 304022, 160920, 40102, 223291, 376114, 14190, 286866, 125823, 248915, 378065,
    169654, 335572, 160848, 14261, 291592, 101946, 73178, 167410, 158733, 151646, 151696, 5363,
    127319, 73651, 54622, 130872, 144039, 29033, 111592, 117038, 164641, 105068, 206662, 378148,
    218371, 17186, 221116, 56446, 395579, 362007, 346069, 304930, 304951, 327318, 17408, 294676,
    123870, 140980, 322665, 30429, 223464, 149379, 35960, 48927, 29300, 68549, 130298, 311454,
    169833, 404024, 343377, 101816, 13299, 236441, 286673, 127826, 162081, 104965, 346748, 180875,
    300099, 302330, 188461, 190349, 101999, 166832, 249588, 83173, 405416, 150088, 268648, 97760,
    190065, 178273, 256065, 211957, 152381, 109575, 116509, 116925, 222988, 170332, 97925, 180977,
    40936, 83579, 72519, 69246, 43245, 239888, 113271, 190186, 407839, 321302, 159428, 35729,
    239731, 63437, 110236, 96937, 46998, 206676, 335408, 102225, 304596, 322365, 131173, 63466,
    161467, 15690, 85076, 365474, 221432, 309199, 3522, 261433, 271639, 341033, 325750, 326691,
    102277, 40444, 62437, 288268, 380300, 55470, 84089, 105195, 4988, 126396, 237008, 338209,
    335688, 97186, 383037, 5624, 141086, 50338, 181218, 201520, 72751, 74155, 140581, 334627,
    190606, 199277, 369360, 341236, 337437, 149530, 374656, 56676, 110456, 105922, 355479, 268955,
    113940, 408735, 251180, 249079, 313347, 145446, 213537, 182455, 394515, 254034, 394952,
    218957, 182483, 213723, 330407, 65928, 330429, 223945, 57407, 408799, 224028, 263286, 422280,
    242037, 235613, 243250, 398321, 328469, 41880, 128224, 184112, 314132, 8672, 353172, 417990,
    238455, 37230, 356343, 289457, 59935, 232083, 210367, 163548, 358772, 232096, 384700, 37269,
    162751, 318665, 365403, 430460, 203819, 386117, 264758, 339306, 264800, 430768, 215953,
    425491, 373208, 247545, 419549, 424476, 373244, 394321, 9568, 411616, 9601, 246397, 232508,
    106687, 397676, 100009, 42054, 378584, 340397, 336844, 24483, 225689, 299801, 284201, 423544,
    297866, 246502, 409282, 169312, 363470]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, -4) (1, 1, 0)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [24850, 77771, 42246, 238684, 249391, 265492, 399429, 52115, 395663, 326404, 371967, 25439,
    134877, 255552, 366777, 278988, 216995, 135269, 138449, 234823, 265850, 329314, 139241,
    425944, 287424, 157324, 64337, 428895, 418572, 139785, 325578, 141814, 239289, 427000, 221937,
    34253, 210658, 387096, 208044, 234961, 324932, 217405, 148626, 157546, 412722]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, -4) (1, 1,
  0) c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, -4) (1, 1, 0)
  (c17c0 ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [34312, 93983, 166770, 64511, 45165, 42615, 269590, 94415, 37674, 169403, 186, 34373, 37605,
    268022, 103049, 63108, 46034, 26861, 94286, 48509, 27089, 27873, 139831, 312135, 124491,
    34580, 150049, 270369, 285632, 94670, 43866, 320568, 260809, 10724, 186587, 303901, 129679,
    139071, 161262, 139340, 39020, 272040, 227851, 11897, 330148, 34922, 129749, 284608, 101002,
    129950, 53711, 11792, 109720, 45347, 272009, 272088, 150814, 43904, 39850, 28101, 150897,
    208244, 27689, 49482, 39478, 288014, 151494, 369525, 53962, 115784, 2274, 140017, 70842,
    28240, 140101, 286833, 61802, 42874, 39556, 151044, 351630, 52723, 46052, 136516, 360463,
    97594, 72063, 38379, 151574, 176120, 279634, 74514, 186011, 273198, 139127, 53945, 142822,
    71510, 72779, 125698, 11983, 29269, 266478, 80232, 269915, 48957, 115830, 158425, 124617,
    243513, 107286, 29333, 13478, 337182, 288086, 240483, 239758, 200866, 196507, 48279, 371379,
    186689, 113072, 200267, 73027, 62298, 151523, 96532, 217808, 262342, 187155, 151679, 212483,
    164564, 111644, 348515, 301908, 131923, 341010, 244051, 313073, 170402, 240753, 201286,
    294610, 113294, 117826, 65602, 111613, 218063, 143455, 218080, 30240, 82727, 268459, 36682,
    254994, 181524, 304925, 171003, 188374, 282135, 177463, 190532, 186439, 226970, 261486,
    104727, 102325, 294387, 16193, 43313, 364113, 50411, 153635, 315801, 432044, 417769, 320845,
    242509, 268982, 198018, 337825, 283931, 66743, 99583, 349469, 276082, 59632, 285191, 33483,
    215625, 249185, 121078, 337256, 66017, 24145, 186879, 372187, 129439, 368194, 204420, 301392,
    396327, 432018, 282032, 135263, 234838, 269508, 419564, 162988, 146945, 168291, 106873, 26275,
    387105, 298874]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 3, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8, 166770, 34394, 66908, 103059, 186, 34373, 37674, 100821, 34748, 268022, 94286, 34548, 69746,
    52558, 124491, 27873, 34451, 43699, 189104, 48509, 103126, 70216, 157784, 169403, 46034,
    53711, 354, 330148, 34659, 139071, 272228, 311416, 369525, 70553, 158132, 48619, 269915,
    139365, 101724, 226456, 163748, 115419, 28387, 169543, 54001, 195812, 27689, 200902, 360463,
    161262, 247948, 71510, 101002, 70842, 28101, 123223, 74276, 151044, 311096, 124617, 271376,
    136516, 285488, 408605, 176124, 36676, 38882, 459, 95093, 272040, 29269, 196099, 140101,
    80381, 44110, 44124, 29333, 337182, 211587, 240483, 209039, 218201, 371383, 43068, 54438,
    117431, 194082, 273330, 115062, 83157, 15106, 151679, 96826, 354421, 279634, 222963, 46955,
    16793, 176164, 186011, 170402, 188501, 132045, 151836, 268423, 273198, 143528, 105757, 268459,
    271625, 139127, 31582, 261717, 254994, 164703, 304925, 149325, 179946, 240436, 226970, 326375,
    144477, 302674, 73998, 181633, 250797, 32036, 197730, 212972, 365578, 432044, 244684, 427252,
    242509, 425289, 124060, 299733, 375358, 283931, 326159, 99579, 393949, 285191, 410352, 33483,
    337256, 24145, 385114, 423939, 372187, 315426]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, 1, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [42615, 293769, 37674, 34373, 45165, 94415, 269588, 63101, 199384, 100821, 169403, 268022,
    108726, 63134, 161223, 157776, 34659, 139831, 34748, 69746, 38882, 48509, 66324, 26796,
    272009, 104354, 93991, 70071, 150051, 53630, 270369, 34922, 272324, 408041, 43866, 242113,
    312135, 48187, 94670, 129679, 100840, 483, 64146, 369525, 10724, 127391, 39020, 382, 104194,
    115513, 284608, 286833, 48619, 114824, 303901, 459, 10337, 70000, 129749, 272040, 140017,
    129950, 210945, 64902, 46004, 136363, 53867, 288014, 161262, 10453, 272088, 199719, 1386,
    39850, 150897, 208244, 990, 314939, 195812, 45398, 236365, 269604, 72063, 123095, 128542,
    247948, 71510, 294027, 150814, 29269, 112297, 42874, 39556, 227851, 243513, 289968, 48269,
    360404, 197401, 169671, 255699, 408605, 200267, 73027, 62298, 151494, 35361, 107362, 261600,
    43152, 341010, 15242, 186011, 115119, 239887, 304521, 82727, 181524, 15887, 226957, 239908,
    302674, 63477, 68494, 125698, 11983, 112309, 48957, 115830, 79760, 107286, 104584, 13478,
    254894, 304163, 196507, 211688, 331620, 13906, 12969, 48279, 61899, 39732, 186689, 113072,
    117431, 82344, 136987, 29781, 151523, 96532, 261310, 143770, 229894, 83216, 151679, 176120,
    301908, 96826, 273096, 250667, 109014, 176160, 317800, 46210, 188501, 240753, 201286, 294610,
    261416, 218063, 140469, 190447, 152805, 244278, 322624, 171003, 186439, 186732, 104727,
    294386, 364113, 5188, 32071, 408693, 309432, 413137, 426797, 254104, 350580, 347362, 337825,
    66739, 389672, 99583, 349469, 370023, 334056, 332963, 264543, 33483, 215625, 90671, 184484,
    264705, 66017, 62777, 24436, 315426, 252226, 141527, 134601, 432018, 216853, 282032, 387471,
    25738, 234838, 269508, 406400, 126874, 146945, 66259, 420877, 26275, 220024, 415244]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 3, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [8, 42615, 293769, 100821, 161246, 157784, 34373, 268022, 52558, 94286, 34548, 199384, 169403,
    69746, 226456, 34748, 34451, 272009, 46034, 93991, 189104, 186587, 11821, 483, 34922, 354,
    139365, 103072, 34659, 139071, 66326, 10337, 70000, 311416, 115419, 272228, 10453, 310708,
    70553, 48619, 208244, 990, 11897, 94870, 163748, 38882, 108365, 140017, 112309, 54001, 195812,
    95093, 68494, 38086, 294027, 261032, 52851, 95226, 140101, 80381, 210945, 64902, 227851,
    151044, 124615, 243513, 289968, 35465, 136516, 66409, 197401, 408605, 164454, 41030, 115119,
    140942, 459, 199719, 53972, 12285, 160787, 49881, 101002, 196099, 28114, 112297, 44110, 11265,
    337182, 218201, 241207, 3869, 211688, 167062, 331620, 48279, 371379, 186689, 43068, 194082,
    200267, 83157, 261600, 151679, 170402, 273112, 187798, 188501, 132045, 84903, 193781, 338165,
    331671, 105757, 268459, 164703, 319348, 15887, 226957, 149325, 179946, 220863, 85329, 226970,
    326375, 144477, 85832, 302674, 261897, 128965, 431134, 32036, 32071, 98581, 313242, 432092,
    287541, 133489, 397739, 222442, 413137, 332013, 373962, 145926, 120314, 44984, 347362, 326159,
    66739, 99579, 264439, 90515, 370023, 264543, 121078, 410455, 66017, 321137, 361142, 423939,
    216235, 315426]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, 1, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [8, 66313, 52558, 100646, 38775, 111821, 301745, 94255, 66908, 53394, 169434, 34641, 103059,
    157784, 94119, 128484, 69756, 46034, 103072, 34659, 129711, 10265, 94296, 27004, 34548, 26972,
    354, 557, 286010, 163748, 43699, 124456, 79007, 27173, 115419, 272228, 26734, 285990, 140010,
    211444, 157960, 70167, 375997, 125573, 42773, 271466, 277831, 94575, 115463, 27503, 303779,
    103126, 210871, 298956, 27646, 70143, 311416, 180193, 303770, 147156, 80010, 80022, 266538,
    148690, 169562, 28373, 94624, 302145, 64118, 243526, 11714, 287364, 187502, 311069, 247980,
    871, 39065, 176837, 177922, 233578, 150509, 28684, 199593, 285474, 49117, 72779, 150877,
    48611, 158303, 299046, 80150, 317051, 80167, 361404, 27671, 108775, 95366, 208191, 160787,
    123223, 29300, 3726, 34904, 12275, 38086, 35063, 151028, 10952, 150639, 271376, 222183, 61759,
    80086, 35041, 35205, 28664, 196099, 28101, 44082, 1318, 208841, 127400, 268110, 1705, 3742,
    115784, 101002, 112514, 300359, 30706, 293916, 45386, 293891, 158936, 95545, 28240, 80381,
    101013, 44078, 95410, 79974, 74282, 299116, 35116, 101614, 70553, 337182, 50416, 113012,
    80556, 70606, 293885, 35465, 112396, 268495, 97359, 130103, 299152, 112421, 282398, 200902,
    46756, 261096, 282486, 36223, 12819, 81899, 304687, 186902, 97534, 55605, 331620, 2784, 13016,
    115031, 43068, 351865, 194082, 241000, 1848, 105275, 105287, 189597, 312867, 369329, 44124,
    101263, 116062, 3790, 189963, 54753, 29455, 270780, 127070, 136557, 253939, 116166, 101731,
    344043, 303927, 103610, 200150, 194052, 187076, 177250, 198213, 167062, 164038, 67164, 299435,
    201072, 39751, 222055, 167311, 346177, 195279, 2349, 84347, 81007, 195372, 30799, 222719,
    414023, 117964, 248907, 29520, 354415, 261527, 299373, 71662, 186361, 261541, 115972, 220159,
    250257, 50460, 113053, 28894, 311544, 236500, 371379, 178959, 198673, 384890, 82968, 290128,
    164454, 381618, 243755, 16522, 178131, 218284, 176108, 212243, 124712, 115062, 83157, 405416,
    217863, 162168, 83348, 164564, 109575, 96002, 4136, 317680, 354421, 190122, 112798, 279634,
    222963, 179500, 97982, 165991, 294576, 140430, 82641, 367353, 84765, 167500, 286245, 346761,
    281046, 136856, 105621, 55148, 113271, 268194, 55878, 158798, 98067, 346548, 369575, 218080,
    212377, 65616, 218407, 47008, 137497, 85028, 17256, 311669, 41274, 39815, 4988, 4995, 385436,
    123469, 43313, 105242, 181633, 143713, 131546, 50338, 241452, 355348, 3670, 165896, 189614,
    189686, 123298, 261136, 163129, 167101, 14095, 211921, 170754, 84420, 111383, 167410, 152240,
    273372, 178962, 31172, 188461, 36458, 44709, 126107, 73334, 150088, 82538, 292527, 152304,
    303277, 211957, 229932, 53082, 211968, 195411, 279916, 131855, 84632, 83454, 299281, 131939,
    83484, 222990, 50803, 83535, 40936, 98004, 176164, 376080, 147755, 285735, 170402, 222277,
    68717, 117742, 29033, 16900, 270215, 322789, 31353, 132045, 197490, 389168, 315740, 407839,
    244108, 341137, 273198, 18021, 85719, 143455, 365462, 169284, 105757, 63443, 83712, 151947,
    108455, 147513, 344263, 41198, 140942, 98139, 268459, 143574, 31582, 261433, 164703, 132342,
    46588, 55321, 15834, 62386, 175980, 312229, 164390, 212683, 346289, 229867, 186039, 41234,
    17468, 205795, 337404, 226970, 326375, 55470, 206817, 341044, 3558, 294376, 55504, 73998,
    105813, 30500, 98380, 85455, 72693, 14684, 273279, 153038, 103486, 159572, 284788, 140583,
    165854, 303991, 237099, 346748, 179086, 365489, 302330, 278100, 127321, 16713, 198613]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [262374, 40341, 309086, 66591, 311457, 178318, 239731, 28638, 148794, 209665, 85104, 31609,
    395579, 98233, 249784, 17318, 361438, 109945, 187535, 170552, 190532, 212435, 14671, 97071,
    322665, 84089, 84107, 18151, 304999, 178801, 84149, 267199, 54732, 350919, 244361, 244393,
    31989, 431134, 250797, 420449, 288381, 293280, 352004, 356857, 144685, 352104, 405774, 425017,
    380095, 18416, 236054, 355437, 86179, 133058, 335698, 337437, 86296, 98581, 254004, 405687,
    341401, 171695, 118554, 320796, 432044, 290353, 218704, 427086, 133277, 334987, 325850, 86511,
    67636, 56869, 309398, 404158, 201805, 408735, 365708, 209806, 251180, 249056, 254743, 288624,
    271037, 220213, 351159, 237578, 189378, 425473, 369476, 376289, 244856, 86951, 369720, 145537,
    295719, 333789, 319692, 383655, 258676, 310683, 413511, 305518, 253071, 427095, 248318,
    427392, 241519, 380186, 19624, 313437, 138053, 368642, 332013, 402774, 408770, 327657, 394576,
    408799, 224028, 111968, 202551, 141367, 221742, 365803, 408095, 195909, 263383, 103891,
    302710, 248723, 133979, 57722, 32505, 408863, 6776, 391460, 230817, 372751, 172073, 87665,
    242551, 57785, 107625, 20482, 186616, 119015, 221267, 325962, 230919, 376442, 20746, 403260,
    330838, 429994, 296265, 20881, 415278, 227223, 346887, 356980, 228539, 263671, 426624, 355033,
    119134, 258710, 374843, 402228, 327889, 405929, 365350, 403287, 256710, 258724, 119188,
    119205, 374176, 427118, 255178, 249820, 88303, 323724, 75311, 183156, 432098, 414224, 323774,
    197414, 269177, 336088, 347883, 32755, 21123, 88451, 21162, 427121, 32864, 365948, 296613,
    416507, 176368, 289088, 210090, 418187, 408965, 58470, 306430, 394694, 283572, 263921, 255230,
    417200, 187248, 430422, 386765, 58689, 385617, 166544, 416553, 328091, 328107, 267479, 291121,
    338773, 289145, 192179, 257031, 192204, 289225, 37130, 400490, 374344, 228669, 296722, 203054,
    89259, 326958, 412048, 356173, 75666, 173211, 354707, 403374, 372962, 411495, 219347, 426831,
    415487, 359454, 338970, 59215, 324086, 302800, 8117, 120212, 225134, 278480, 89577, 22561,
    427156, 257263, 371322, 316471, 173466, 354539, 398321, 257286, 387844, 186198, 424688,
    299711, 242229, 249122, 240057, 429621, 412181, 76261, 167986, 242240, 402891, 155454, 281217,
    301150, 328593, 328617, 22936, 283931, 326159, 424400, 324340, 66739, 176454, 90402, 76662,
    326175, 337802, 99579, 120862, 264477, 393949, 110965, 363373, 280604, 285862, 285191, 429122,
    332962, 360942, 386545, 23470, 380856, 370054, 342270, 336563, 356371, 121078, 184373, 121088,
    232071, 365012, 107689, 427197, 114605, 366308, 99671, 358772, 47679, 360066, 174178, 203666,
    361054, 51745, 319836, 9270, 9308, 276442, 365403, 381449, 99741, 349589, 430460, 234487,
    410455, 398399, 184555, 264758, 394937, 264991, 307678, 366431, 339488, 24200, 394321, 99909,
    372187, 246412, 121660, 9760, 316082, 371016, 349866, 378584, 176994, 336844, 385284, 384247,
    77391, 184997, 9854, 429792, 174681, 156661, 69590, 9919]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [267839, 126918, 166770, 38766, 157743, 103, 34394, 26637, 10002, 34373, 48449, 114, 186, 94232,
    205423, 107763, 48464, 48509, 157950, 34479, 68222, 94286, 139071, 111542, 53418, 69799,
    193340, 94259, 280295, 112107, 268022, 252735, 150253, 123068, 161225, 293791, 198430, 43719,
    94937, 315700, 34451, 38868, 317031, 169403, 61592, 27296, 27868, 222461, 104091, 42531,
    222021, 69361, 369525, 199478, 49245, 43636, 27873, 369466, 226456, 10352, 167012, 189474,
    188224, 353849, 222586, 312114, 10200, 272292, 11489, 105256, 71038, 49463, 69380, 34580,
    53473, 140101, 109440, 270560, 289985, 208792, 260704, 196411, 39289, 129532, 39139, 260890,
    211534, 1018, 53711, 147303, 35872, 28499, 70781, 95332, 12330, 115762, 71018, 5309, 95558,
    311096, 208781, 168422, 310166, 80652, 49901, 35922, 1404, 281635, 208764, 107909, 112928,
    101724, 253879, 240431, 97760, 165873, 40273, 73620, 170967, 70674, 11151, 80565, 115878,
    70842, 30731, 80232, 79947, 28114, 48925, 1662, 108373, 28586, 28136, 71051, 189559, 39449,
    44698, 149928, 148978, 130298, 85601, 180560, 62180, 103436, 13716, 355310, 308968, 109532,
    208897, 116372, 30912, 210982, 29749, 319441, 73178, 195848, 137132, 166832, 72396, 40888,
    346056, 96914, 126189, 46955, 101468, 74511, 84806, 282200, 159402, 41126, 278027, 193781,
    248643, 181091, 365474, 158200, 1254, 101553, 261042, 129994, 63282, 161329, 272428, 44810,
    44110, 243687, 170650, 136516, 209039, 200853, 112947, 170135, 116155, 258432, 348497, 310179,
    222795, 209470, 193553, 272112, 354747, 163118, 29659, 13936, 294244, 36296, 187681, 222850,
    167082, 228206, 338098, 4083, 163624, 127826, 53036, 40186, 341095, 160964, 101967, 186719,
    402374, 242354, 170267, 83124, 239682, 180907, 239858, 15127, 190082, 147724, 176124, 392842,
    50912, 229696, 278166, 236871, 69246, 115103, 229528, 30046, 125961, 72554, 55162, 321302,
    188527, 41147, 105068, 151836, 62329, 113391, 3296, 187201, 149079, 209276, 164310, 304874,
    105098, 4878, 152677, 110247, 167568, 164362, 262159, 83818, 152826, 271591, 312757, 40444,
    83961, 62437, 288268, 30369, 30385, 212691, 140539, 50297, 86136, 362416, 198398, 351752,
    320223, 86204, 419859, 375388, 86330, 237290, 237413, 5811, 282933, 293101, 6191, 404189,
    310646, 391664, 385210, 191257, 19657, 359594, 382716, 401105, 213723, 330407, 367509, 299603,
    124060, 336002, 133813, 291736, 74817, 214257, 420302, 287293, 7219, 194791, 183143, 248625,
    315886, 187235, 256808, 358385, 296585, 352839, 365991, 21726, 364676, 378305, 378081, 172826,
    400732, 401453, 314041, 184041, 379214, 430735, 337825, 391895, 120712, 238189, 120985,
    194932, 322405, 412592, 322140, 210347, 195042, 203624]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [39, 114814, 26603, 260698, 34325, 301585, 108710, 34353, 26685, 157753, 93955, 63108, 241178,
    93983, 220097, 310421, 48519, 112130, 115403, 150288, 69889, 351630, 26819, 107090, 104302,
    268222, 43904, 10930, 196114, 107978, 1673, 1694, 27538, 3836, 294298, 64191, 187165, 97991,
    167525, 205589, 26923, 53451, 80336, 150814, 261032, 279599, 95123, 48907, 150610, 12669,
    285488, 128641, 163907, 29687, 82239, 168936, 168621, 97790, 243856, 96826, 105481, 236701,
    36508, 152515, 268433, 254994, 365578, 139617, 309357, 149593, 267353, 379135, 353012, 375358,
    318640, 44502]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [114814, 298910, 26603, 34325, 27089, 34353, 94430, 93955, 42549, 10030, 220097, 310421, 112130,
    37596, 10453, 10867, 317547, 94456, 79062, 43653, 286838, 11757, 282288, 150704, 236747,
    10471, 268222, 142166, 279599, 10930, 1673, 1733, 109466, 210896, 27538, 187165, 205589,
    26923, 64779, 45218, 150814, 261032, 95123, 198152, 150618, 36036, 247958, 130092, 29333,
    12629, 64991, 3836, 261559, 2722, 223237, 247092, 62220, 71358, 82239, 16425, 50558, 3008,
    142323, 322599, 229689, 256065, 97991, 36508, 147783, 255811, 63398, 167525, 179946, 200638,
    273248, 30443, 305073, 113653, 398634, 432056, 365578, 98571, 64425, 224160, 75232, 88380,
    375358, 394961, 353212, 269265, 430745, 44502, 90759]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [108710, 100821, 63108, 100705, 260698, 93983, 64519, 37674, 241178, 150264, 26923, 221959,
    37596, 78991, 107090, 48519, 69889, 107843, 45852, 115403, 53451, 277822, 997, 150288, 459,
    320568, 104302, 43904, 80131, 11905, 11757, 282428, 80336, 279599, 95123, 325680, 285488,
    223233, 64191, 50558, 97991, 95093, 321881, 260172, 29333, 218201, 193974, 71614, 222630,
    29687, 82239, 142323, 84400, 162081, 300099, 190063, 15106, 268648, 187155, 256065, 5363,
    243856, 96826, 73597, 41007, 111592, 152515, 273155, 255811, 268433, 110236, 200572, 261717,
    254994, 304925, 331542, 6037, 422280, 354853, 401184, 286297, 375358, 238129, 318640, 395913]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [128, 100821, 34325, 161246, 34353, 93955, 104055, 310421, 42549, 241178, 64519, 221959, 107090,
    236384, 49353, 112130, 48519, 10673, 37596, 277822, 10453, 10867, 317547, 78991, 69889, 43653,
    11905, 11757, 79062, 35024, 286838, 1673, 109466, 236747, 459, 10471, 11693, 279599, 96133,
    286169, 94649, 210896, 130092, 325680, 64991, 71358, 236701, 113192, 205589, 80336, 268222,
    45218, 70928, 377869, 261032, 142166, 129941, 210945, 198152, 369116, 376029, 891, 12629,
    12669, 130376, 3836, 285488, 139392, 2722, 223237, 39995, 247092, 16425, 50558, 142323, 84400,
    268648, 143931, 325291, 115083, 30009, 255811, 105679, 167525, 250708, 365578, 367444, 274078,
    6037, 427248, 108510, 248714, 300939, 64425, 224160, 153898, 114340, 292725, 412866, 155664,
    90759]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [267839, 298910, 34325, 38766, 34353, 93955, 103, 43554, 26637, 10002, 34394, 217463, 34373,
    205423, 27136, 78824, 48464, 265, 157950, 27089, 42549, 94286, 280295, 34451, 37596, 150253,
    104055, 78969, 68222, 310421, 69361, 161225, 49307, 94456, 10453, 39276, 205589, 42531, 10718,
    270745, 79062, 222021, 104250, 34748, 27873, 112130, 369466, 43653, 10867, 353849, 317547,
    188224, 10200, 48519, 236384, 196411, 199196, 459, 104091, 38868, 205874, 27851, 39573, 49245,
    34580, 254335, 272292, 167012, 129777, 270574, 49463, 45944, 49572, 70781, 279599, 140101,
    369116, 109440, 222543, 247958, 168422, 69380, 10471, 79125, 10673, 35024, 150708, 101553,
    95385, 101098, 109466, 70266, 953, 158200, 70928, 35922, 70842, 35133, 115762, 5309, 70747,
    311098, 891, 81812, 293945, 129532, 2284, 142166, 30731, 286838, 48925, 1662, 1776, 1673,
    272428, 150618, 95558, 260890, 149928, 201560, 12629, 236747, 103436, 222795, 209470, 111410,
    272736, 107319, 187745, 291549, 79682, 53943, 70674, 28499, 11151, 261032, 1254, 80565,
    128707, 129941, 12330, 210945, 198152, 188396, 281635, 28136, 189559, 39449, 210896, 317756,
    130092, 148978, 196585, 62180, 198179, 226752, 2722, 223237, 321405, 243741, 107337, 355310,
    294244, 322712, 71358, 240431, 50558, 3008, 142323, 73178, 15023, 239670, 261908, 176124,
    40888, 236706, 365434, 84806, 255811, 105648, 41126, 151836, 63398, 170967, 248643, 429398,
    167568, 164362, 40444, 200638, 97090, 30369, 30443, 268222, 45218, 52813, 11693, 44686,
    310437, 80232, 64892, 43921, 79947, 142802, 80429, 63305, 208764, 266655, 38985, 28586,
    169543, 27538, 170650, 254885, 38191, 64991, 101724, 258432, 272112, 272613, 72899, 3960,
    178931, 39995, 247092, 198553, 272466, 151147, 29749, 338098, 16425, 163396, 4083, 235490,
    127826, 272908, 130607, 226611, 95585, 40186, 322743, 330176, 131636, 168928, 341095, 322599,
    170261, 236809, 178987, 170035, 115083, 83371, 3069, 65051, 346056, 96914, 392842, 46955,
    40273, 18000, 113192, 131979, 190149, 5450, 310470, 30009, 31300, 30046, 30063, 72554, 15402,
    149262, 105679, 167173, 188527, 41109, 105068, 243173, 62329, 3296, 209276, 144100, 167525,
    278027, 193781, 30183, 288363, 152677, 110247, 50260, 147829, 29172, 179946, 55424, 226706,
    325302, 144477, 365521, 355406, 113653, 305140, 398634, 351752, 320223, 98571, 86204, 293101,
    6037, 108510, 133436, 106115, 237606, 385210, 401113, 64425, 251339, 407067, 19997, 299603,
    263270, 418215, 331556, 148284, 230892, 74917, 251672, 154225, 194791, 340424, 248625, 315886,
    420699, 296585, 253354, 32836, 428436, 365991, 275428, 415685, 89041, 421727, 154730, 382101,
    220955, 192296, 214825, 119960, 264171, 404477, 418134, 155209, 317322, 44992, 394961, 413277,
    430735, 367870, 391895, 292725, 8699, 192685, 120925, 76761, 353212, 194932, 430752, 90759]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [26603, 126918, 48509, 157743, 34639, 48449, 10030, 107763, 266331, 111542, 94430, 222461,
    43636, 252735, 169403, 94269, 63093, 315980, 42708, 282288, 293777, 1117, 289985, 312114,
    341060, 94232, 10352, 35872, 49901, 299133, 1733, 80652, 212165, 206507, 55932, 27296, 64779,
    260922, 150814, 1579, 115878, 95241, 70533, 229060, 11489, 71018, 105256, 36036, 208781,
    243150, 253879, 139392, 348497, 310179, 354747, 101751, 261559, 242354, 165873, 50912, 229696,
    36508, 159402, 321302, 149079, 29084, 30361, 126034, 50297, 375324, 432056, 290433, 382716,
    75232, 256808, 400732, 173801, 155664, 322405, 430745, 44502, 267549]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26603, 52536, 111286, 9961, 48160, 26836, 10030, 34639, 208654, 111542, 69679, 266331, 94430,
    107763, 94269, 208166, 11244, 260998, 48511, 103274, 195824, 61773, 199632, 282288, 315980,
    79031, 35872, 1117, 94232, 71018, 299133, 28274, 1733, 196425, 222586, 80652, 101751, 311496,
    55932, 30361, 111324, 260922, 95241, 70533, 229060, 44810, 266480, 38130, 330337, 290804,
    242016, 261559, 236108, 294222, 209083, 185867, 68667, 13974, 81398, 233895, 72450, 130990,
    301954, 84964, 259747, 126034, 325241, 50297, 47186, 48719, 137728, 375324, 295189, 291394,
    290433, 75232, 341883, 89152, 332840, 322405, 416995, 44502, 267549, 156070, 314276]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [126918, 9961, 157743, 48511, 48160, 48449, 161246, 107090, 69889, 111542, 293777, 252735,
    94259, 114853, 260998, 94232, 208654, 10352, 28274, 289985, 222586, 205649, 206507, 69679,
    35872, 196425, 312835, 55599, 105716, 52851, 70533, 96133, 71018, 105256, 44810, 208792,
    38130, 220464, 242016, 354747, 294222, 54343, 68667, 13974, 210980, 242354, 147724, 321302,
    301954, 109895, 30361, 126034, 50297, 295189, 357932, 283064, 248714, 367509, 172198, 429568,
    114340, 119616, 88578, 7515, 410319, 297006, 403449, 379214, 155411, 322405]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [52536, 111286, 9961, 107012, 48164, 26836, 208654, 94430, 69679, 266329, 107090, 199632,
    260998, 48511, 79031, 28274, 68396, 34954, 1117, 49315, 1579, 52851, 299133, 36036, 196425,
    205649, 290804, 209083, 71738, 311496, 105716, 55932, 30361, 39133, 115878, 70533, 229060,
    96133, 63327, 105256, 44810, 258391, 27465, 222586, 38130, 250131, 330337, 55599, 195666,
    220464, 139392, 294222, 54343, 68667, 13974, 343331, 124678, 158733, 242354, 233895, 72375,
    147724, 162182, 72450, 229087, 36535, 130897, 130990, 5527, 301954, 84964, 62437, 126034,
    325241, 50297, 47186, 137728, 375324, 295189, 357932, 283064, 133445, 248714, 290433, 119347,
    323912, 341883, 89152, 410319, 197071, 297006, 155411, 388590, 44502, 361013, 350317]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33c0 : List Nat :=
  [38766, 157743, 10002, 34373, 100821, 128, 252735, 161246, 69823, 193340, 280295, 139071, 37596,
    157950, 293769, 64519, 34479, 52608, 34537, 61592, 150264, 111542, 78991, 107814, 161312,
    34748, 241178, 196411, 10200, 123068, 69889, 303755, 38868, 39276, 483, 260788, 107090, 459,
    303802, 49353, 222021, 37808, 311044, 221959, 70495, 10867, 310708, 254335, 100927, 369466,
    48519, 64058, 211479, 49245, 5309, 189474, 68332, 80131, 222302, 38882, 331591, 150586,
    189230, 101221, 226456, 205680, 235125, 270560, 39449, 317547, 289985, 368294, 11905, 277822,
    125674, 312835, 222586, 11757, 34580, 79125, 1453, 140101, 136612, 281635, 286169, 169543,
    208781, 208792, 220125, 157893, 35922, 80360, 205834, 208764, 71018, 105256, 44110, 247958,
    95309, 95093, 68494, 158204, 96133, 198152, 71038, 150922, 71051, 44698, 325680, 259743,
    158974, 80336, 101536, 377871, 79698, 95226, 101078, 210945, 2296, 169596, 268473, 211587,
    348722, 38191, 50011, 72812, 103436, 96452, 291001, 79682, 100980, 35014, 161499, 70674,
    129532, 64878, 115878, 12330, 46700, 80398, 28586, 44791, 260172, 64830, 218201, 12704,
    272575, 211068, 282428, 180560, 139392, 357334, 303938, 243741, 212165, 341060, 39995, 13936,
    187681, 209161, 52836, 255633, 50516, 109532, 210980, 319441, 286673, 249588, 190148, 3272,
    249528, 322365, 15755, 17681, 17742, 261489, 49901, 261032, 107063, 11693, 108373, 44810,
    80276, 36049, 369125, 101681, 62180, 13586, 180812, 209470, 193553, 13716, 226752, 354747,
    272613, 206428, 39966, 223230, 178931, 13846, 71738, 101338, 293607, 82903, 247092, 206507,
    270908, 84389, 255720, 29749, 38293, 163624, 14105, 170214, 195848, 290890, 187790, 97760,
    143931, 83371, 46955, 73599, 41030, 111653, 229528, 113295, 241382, 139500, 143437, 151836,
    105716, 321414, 365474, 159530, 31593, 293531, 288268, 67318, 143632, 228317, 16185, 132720,
    241428, 5626, 220879, 141086, 30643, 117343, 348705, 53943, 158208, 64892, 317756, 12629,
    114940, 176861, 222795, 408605, 371542, 72993, 338098, 143753, 72240, 127826, 142323, 84400,
    73178, 72268, 127842, 95585, 304317, 217839, 322743, 97690, 162149, 83124, 143918, 166832,
    180907, 268648, 97757, 242441, 147724, 40888, 346056, 73493, 312689, 40289, 16793, 41007,
    243913, 137273, 236706, 236871, 69246, 188501, 158736, 30095, 243923, 321302, 105679, 168633,
    4708, 3296, 137452, 209276, 201329, 167525, 193781, 110236, 378148, 338165, 206676, 98105,
    110247, 144201, 229763, 82738, 218427, 159509, 15690, 261717, 14561, 152824, 319348, 85162,
    46618, 109895, 326691, 40417, 102277, 304940, 327318, 40444, 179946, 30361, 250708, 212691,
    236968, 132664, 85832, 223464, 30477, 105222, 16193, 338209, 335688, 31933, 36862, 74155,
    334627, 327393, 32036, 355406, 364130, 171363, 250856, 32071, 181949, 414059, 390391, 86136,
    330017, 410936, 362416, 316212, 118272, 367444, 56676, 362580, 355479, 6037, 424095, 413055,
    106070, 427252, 108510, 137932, 413137, 19562, 295785, 263061, 57230, 382716, 213723, 393832,
    64425, 330407, 65928, 330429, 19993, 87336, 133813, 138104, 422280, 242037, 331556, 133828,
    424317, 305881, 420644, 202716, 421323, 399749, 323421, 20522, 364476, 429252, 357288, 380434,
    214271, 405885, 312427, 296360, 339713, 74917, 372823, 255456, 57825, 224750, 340424, 114340,
    176347, 67847, 119616, 281511, 325721, 365959, 401370, 172739, 252109, 187661, 291884, 245570,
    7838, 376557, 360004, 426646, 172826, 102682, 154730, 395330, 382101, 383968, 432121, 397061,
    394729, 264154, 323996, 119976]
private theorem eq33c0 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, -4) (1, 1, 0)
  c33c0 = m33c0 := by decide +kernel
private noncomputable def c33c450 : List Nat :=
  [416573, 214876, 59197, 33362, 347262, 33381, 155063, 330536, 410319, 353013, 299739, 168046,
    184112, 326809, 412866, 23268, 336488, 264543, 397171, 155664, 174023, 322140, 59882, 59935,
    375364, 215712, 203819, 281881, 328870, 62782, 424476, 9601, 397303, 174599, 248488, 106687,
    307773, 397676, 100009, 121755, 386378, 216252, 350665, 24483, 359499]
private theorem eq33c450 : m33c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, -4) (1, 1,
  0) c33c450 = m33 := by decide +kernel
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, -4) (1, 1, 0)
  (c33c0 ++ c33c450) = m33 := (fastChain eq33c0 eq33c450)
private noncomputable def c34 : List Nat :=
  [48108, 34394, 166770, 94232, 26923, 114, 48449, 26802, 100705, 242104, 94286, 268022, 100720,
    260698, 108710, 42531, 369525, 169403, 53451, 235668, 161225, 370654, 247948, 266364, 53418,
    34451, 49463, 142058, 188224, 69799, 115403, 27296, 27873, 45852, 35859, 35872, 28499, 70525,
    101105, 308968, 64492, 150288, 107843, 30731, 289968, 997, 35293, 335519, 170135, 355310,
    79062, 70216, 11151, 70928, 2284, 112276, 70781, 68368, 11489, 115762, 280398, 44770, 169833,
    294244, 30912, 31104, 101468, 128499, 42634, 53537, 189302, 101553, 321881, 48907, 161329,
    272428, 149928, 1870, 46714, 36079, 116159, 151147, 199869, 303143, 321368, 12449, 96491,
    112470, 162081, 226611, 73213, 248270, 15023, 50631, 40186, 229689, 137132, 152381, 5363,
    243860, 16731, 96914, 165873, 392842, 115103, 84806, 111592, 125961, 159402, 255811, 35729,
    268433, 170462, 170967, 304874, 83818, 312757, 65722, 331542, 113488, 85842, 248063, 188569,
    200729, 97186, 112857, 419859, 394457, 5811, 230263, 283027, 6191, 237524, 313345, 310646,
    373962, 299603, 336002, 354859, 62597, 311788, 404477, 184041, 120712, 353172, 221800, 195042,
    203624, 420138, 395913, 264800, 276776]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [63948, 103, 34394, 217463, 9961, 69679, 68222, 104055, 26802, 34451, 114, 48449, 69361, 94286,
    150253, 48464, 78969, 268022, 53418, 42549, 161225, 369525, 107791, 115535, 42531, 10352,
    43653, 205589, 315700, 260998, 45811, 79213, 236384, 27868, 112130, 353849, 49223, 69799,
    79062, 94012, 327112, 52851, 272428, 376029, 188224, 208114, 272292, 10673, 286838, 44770,
    104484, 49463, 130092, 104091, 43677, 35024, 70533, 11489, 188396, 95558, 167012, 205874,
    35293, 802, 124542, 80206, 294222, 27873, 45218, 35184, 70928, 95332, 101553, 63282, 129941,
    115762, 63701, 142802, 101628, 311098, 891, 210896, 168422, 148978, 170135, 196062, 310179,
    54343, 30912, 15023, 392842, 101468, 84806, 55162, 255811, 268222, 49881, 28499, 52813, 70781,
    142166, 1404, 161329, 48925, 1662, 39139, 280398, 260890, 189559, 109405, 267684, 250131,
    148757, 64991, 116155, 272112, 222827, 2722, 209083, 313155, 13974, 151147, 2186, 71358,
    228206, 12449, 112470, 50558, 226611, 31106, 40186, 160964, 101967, 152292, 111911, 15127,
    262026, 325291, 65051, 229696, 113192, 131979, 130832, 144038, 5450, 305034, 30009, 72554,
    53134, 159402, 167173, 151845, 170967, 278027, 3323, 4878, 50260, 405083, 273539, 147829,
    17397, 62437, 299599, 30385, 325302, 140539, 85842, 39839, 17664, 112857, 5219, 5232, 74206,
    166079, 97247, 419863, 282873, 86330, 237413, 5811, 392591, 357934, 293101, 368373, 283027,
    56916, 6191, 385210, 299603, 418215, 62597, 102517, 311788, 401184, 420302, 432132, 300967,
    153898, 194791, 365920, 253354, 32836, 296607, 119746, 220955, 192296, 22213, 390109, 264171,
    125381, 154984, 184041, 379214, 120712, 238189, 192685, 76761]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [48108, 69679, 199453, 100705, 48886, 266364, 48449, 94286, 108710, 268022, 100720, 26796,
    34451, 64492, 260698, 242104, 169403, 43677, 53418, 260735, 45811, 235668, 369017, 27787,
    142058, 208114, 101105, 10484, 69799, 115403, 10453, 10324, 382, 45852, 27296, 107843, 10337,
    357728, 35024, 35859, 70525, 376029, 95166, 282358, 150288, 42634, 63265, 63701, 112297,
    289968, 997, 53537, 70928, 70783, 52851, 101553, 321881, 1774, 39397, 27522, 68534, 272350,
    11251, 227851, 79804, 109405, 195812, 149118, 169833, 3853, 255709, 166333, 30912, 171142,
    117038, 84903, 128499, 108365, 189302, 129994, 48907, 193465, 1195, 226559, 299008, 48957,
    44770, 107909, 149928, 46714, 250131, 148757, 54192, 308910, 208876, 64991, 116155, 280415,
    64857, 199869, 112470, 226611, 50631, 229689, 153183, 190065, 256065, 115119, 125961, 159402,
    171196, 35729, 243182, 268433, 170967, 105108, 229969, 226957, 65722, 380300, 16135, 218149,
    85842, 248063, 188569, 261897, 200729, 97186, 201520, 68807, 405743, 419859, 213007, 197803,
    230263, 392587, 357934, 274287, 249079, 222442, 182386, 237692, 373962, 106179, 354859,
    245054, 313461, 102517, 328469, 243011, 227445, 347362, 90178, 360881, 69137, 347560, 162751,
    68070, 264800, 234574, 121705, 315426]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [69679, 199453, 26802, 48449, 9961, 104055, 68208, 10057, 26796, 100705, 34451, 94286, 208654,
    66774, 48511, 266356, 115403, 107791, 242104, 260698, 42634, 161225, 368, 199384, 43677,
    180218, 260735, 287318, 308879, 43659, 205589, 208114, 147120, 322429, 379749, 115535, 150387,
    112130, 260998, 49223, 128540, 27787, 34954, 236384, 327112, 150359, 27873, 66326, 272292,
    104250, 271373, 35867, 129941, 353849, 166796, 128499, 10453, 10324, 10673, 1774, 39397,
    286838, 63701, 272428, 169571, 199683, 124542, 365056, 79062, 10337, 35024, 70533, 226559,
    188396, 28274, 205874, 129779, 289968, 94814, 27465, 282358, 261552, 54343, 34575, 100838,
    70216, 108365, 45218, 35188, 52851, 161329, 11251, 280398, 95558, 103209, 109405, 195812,
    250131, 169833, 82816, 55599, 3853, 66411, 222827, 2722, 294222, 294298, 217765, 101967,
    212509, 262026, 338114, 189860, 255811, 84903, 113335, 105108, 65722, 208945, 16144, 261897,
    5232, 68807, 268222, 49881, 63265, 68534, 260890, 189559, 128548, 267684, 36079, 12672,
    148757, 54192, 208876, 64991, 236474, 270877, 322483, 71622, 272112, 13795, 112684, 81969,
    209083, 313155, 44843, 228206, 185910, 5356, 50558, 137057, 159198, 117559, 111911, 31249,
    222926, 243860, 96914, 72460, 351923, 101468, 130832, 377580, 72554, 53134, 211116, 105642,
    35729, 151845, 84964, 170967, 167566, 362178, 322624, 17397, 206792, 299599, 140538, 39839,
    5188, 5219, 432149, 410016, 44375, 102428, 419863, 282873, 237413, 392587, 293101, 283027,
    274287, 341547, 249079, 402028, 222442, 87072, 373962, 209936, 263293, 102517, 401184, 392130,
    420302, 432132, 87959, 374015, 320941, 245361, 253354, 21930, 323912, 22213, 341883, 214825,
    264171, 431548, 155044, 8290, 219401, 328469, 161685, 155628, 162751, 99948]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38c0 : List Nat :=
  [34353, 48164, 10002, 69679, 266329, 9961, 78824, 205423, 161246, 68208, 150253, 104055, 107012,
    69823, 280295, 78969, 26802, 69997, 139071, 43624, 10057, 49223, 27150, 45789, 293769, 61592,
    34748, 205589, 208654, 48511, 78991, 94008, 267, 10200, 42531, 126936, 196411, 42549, 199196,
    161225, 34575, 483, 10324, 208114, 139297, 459, 79062, 34954, 10453, 308879, 260788, 303755,
    43677, 49353, 27187, 272292, 322429, 303836, 1053, 259170, 150387, 303802, 94649, 107791,
    49315, 79031, 37848, 48519, 79213, 310708, 270574, 260998, 236384, 10867, 331591, 271373,
    94814, 42849, 104250, 157893, 310723, 42975, 353849, 104484, 229029, 45944, 229060, 167012,
    44110, 220356, 147150, 64717, 166796, 953, 107090, 10673, 10925, 52851, 369116, 289985, 35452,
    94104, 10310, 1150, 136612, 161329, 205874, 129777, 70266, 891, 124534, 222586, 11733, 100838,
    27873, 112130, 115878, 5309, 95558, 44791, 28274, 260890, 34971, 27465, 79125, 35812, 291001,
    80565, 210945, 169596, 208781, 208792, 247958, 168422, 55599, 70216, 95093, 35024, 70928,
    70533, 94614, 35133, 286838, 96133, 80398, 188396, 210896, 130092, 236747, 348722, 196585,
    272736, 50037, 13846, 71738, 107319, 96452, 50558, 161499, 261032, 129941, 198152, 63701,
    268473, 142802, 299008, 280398, 44810, 189559, 169543, 250131, 330337, 196575, 12629, 294167,
    218201, 148757, 220464, 139392, 71157, 226752, 50441, 243741, 209083, 178931, 217765, 54343,
    313155, 255633, 65051, 40273, 131979, 236706, 41030, 41126, 84903, 267174, 143632, 261489,
    5232, 117343, 68494, 45218, 35188, 11693, 44686, 142166, 49621, 64892, 46701, 105256, 38985,
    38130, 317756, 149134, 101681, 208876, 30812, 209047, 236474, 322540, 71528, 254904, 176861,
    54249, 222795, 272112, 310202, 81969, 68611, 294222, 321405, 39725, 322712, 303143, 44843,
    116348, 291549, 290145, 116372, 228206, 72993, 3008, 3035, 142323, 36437, 168621, 312974,
    290890, 127097, 83274, 262026, 325291, 222926, 56338, 346056, 46955, 101468, 130832, 287220,
    31300, 36555, 139500, 249528, 255811, 151836, 152551, 170967, 105716, 397879, 85777, 153344,
    152802, 30361, 166456, 208945, 140538, 325815, 132720, 338209, 282612, 5219, 268222, 49881,
    150708, 79698, 70781, 63305, 108373, 36079, 269661, 242016, 229435, 200913, 180812, 103436,
    104816, 151433, 209456, 223554, 354747, 169176, 13808, 222827, 2722, 247092, 13974, 151147,
    151350, 167286, 127826, 130607, 72268, 343331, 217839, 124678, 322743, 97690, 137057, 330176,
    159203, 84512, 242354, 236809, 268648, 97757, 130749, 178987, 304761, 147724, 197637, 338114,
    83371, 223405, 226685, 255907, 229087, 212021, 73599, 241350, 113192, 5450, 305034, 36535,
    170879, 16955, 84845, 201301, 113295, 211116, 4547, 72630, 105648, 167173, 63398, 5527,
    301954, 144100, 218340, 17095, 84964, 167525, 193781, 30183, 67517, 4791, 4806, 3323, 218387,
    429398, 152677, 167568, 55993, 362178, 31593, 50260, 344084, 46618, 109895, 326691, 310905,
    273539, 179946, 205762, 206792, 299599, 322814, 51170, 55497, 16185, 105222, 351961, 131458,
    17681, 241428, 31933, 112857, 68807, 45602, 166079, 355406, 47186, 282750, 250829, 132868,
    295189, 362324, 398634, 32071, 181985, 98571, 102428, 373572, 282873, 118487, 253810, 86429,
    362580, 357932, 293101, 368373, 6037, 424095, 331827, 115212, 283027, 108510, 133436, 409482,
    425146, 106125, 248714, 237650, 182329, 6443, 385210, 413137, 177633, 419950, 428154, 64425,
    407067, 32300, 19997, 299603, 263293, 242043, 331556, 196867, 118826]
private theorem eq38c0 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -3, -4) (1, 1, 0)
  c38c0 = m38c0 := by decide +kernel
private noncomputable def c38c450 : List Nat :=
  [102517, 87657, 358199, 38617, 214257, 420302, 197310, 374810, 430008, 372823, 418755, 214386,
    191754, 227305, 188808, 407181, 312023, 374015, 154244, 340424, 320941, 393108, 245361,
    420699, 165023, 114340, 253354, 88578, 7515, 345096, 296607, 378472, 88600, 325721, 428370,
    336197, 427855, 323912, 421727, 119869, 382101, 383968, 432121, 22213, 341883, 214825, 412549,
    416573, 22397, 59197, 33362, 425563, 22554, 410319, 421990, 311890, 155409, 8432, 425268,
    76761, 345416, 358713, 281813, 207551, 361013, 425198, 121635, 106679, 100009]
private theorem eq38c450 : m38c0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -3, -4) (1, 1,
  0) c38c450 = m38 := by decide +kernel
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -3, -4) (1, 1, 0)
  (c38c0 ++ c38c450) = m38 := (fastChain eq38c0 eq38c450)
private noncomputable def c39 : List Nat :=
  [38766, 34325, 100821, 103, 63948, 34394, 157743, 34373, 43554, 94286, 34479, 34451, 48464,
    157950, 34537, 104091, 111542, 39276, 26637, 150264, 69889, 211479, 38868, 43653, 254335,
    64058, 327112, 140101, 189474, 100927, 71051, 312835, 368294, 369466, 70495, 69380, 49245,
    49307, 70674, 129532, 71018, 35293, 222543, 49463, 140199, 66411, 81812, 241178, 28499, 35922,
    1673, 70747, 311098, 80206, 36049, 148978, 38191, 130158, 62180, 270908, 40888, 392842,
    243913, 190149, 143437, 164362, 36656, 288268, 10471, 101536, 64878, 107063, 279599, 12330,
    115762, 48925, 1662, 1776, 208764, 28586, 260172, 180560, 3836, 258432, 198179, 72899, 4083,
    170261, 83124, 97760, 293269, 16793, 167476, 72554, 241382, 41109, 168633, 14561, 40444,
    62437, 55424, 200638, 236968, 17664, 17742, 335689, 74206, 86136, 351752, 320223, 86330,
    401113, 133813, 420644, 311788, 194791, 110742, 119616, 32836, 365991, 89041, 192296, 89152,
    323996, 22293, 8285, 238189, 397171]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [26579, 66, 52536, 38766, 34325, 34394, 63948, 43554, 94286, 103, 34373, 26836, 111286, 79084,
    26796, 26637, 48886, 157950, 254335, 64058, 195996, 161290, 39522, 109466, 35293, 69380,
    49245, 128540, 49307, 10718, 79644, 150618, 63327, 68396, 10471, 80543, 279599, 95385, 48925,
    1673, 311098, 280340, 49471, 140199, 254885, 201560, 38191, 195666, 130144, 62180, 229694,
    171196, 55932, 35825, 28499, 1579, 1662, 70747, 28586, 180560, 12765, 229403, 258432, 81812,
    198179, 294237, 321290, 68667, 81370, 338098, 4083, 272908, 233895, 170261, 83125, 72375,
    190149, 130897, 130990, 143437, 243173, 288363, 62437, 200638, 261846, 335689, 113715, 351752,
    320223, 358007, 401113, 202564, 251390, 197935, 365903, 428436, 89041, 192296, 89152, 323996,
    367133, 22293, 297002, 260393, 23658]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [100821, 34373, 79084, 260268, 48886, 115389, 150264, 52591, 26796, 104091, 27220, 161312,
    38868, 63148, 108726, 211479, 379749, 64058, 40547, 109405, 242104, 128540, 27787, 277822,
    66326, 205462, 254335, 327112, 100927, 35293, 282358, 195812, 49245, 35867, 101536, 303862,
    369466, 187, 26867, 107814, 279867, 35922, 30731, 71018, 28586, 70628, 802, 368294, 142872,
    158974, 261552, 241178, 30690, 70674, 80543, 158208, 2296, 11251, 79837, 280340, 36049,
    201560, 12704, 38191, 229403, 38007, 96305, 272728, 270908, 367336, 38293, 185910, 159198,
    189860, 243913, 105642, 113335, 36656, 299568, 288268, 65722, 16144, 108365, 35825, 39133,
    299059, 64878, 107063, 158243, 52874, 272428, 208764, 150922, 49132, 61825, 189313, 114932,
    29567, 67101, 206428, 28906, 112702, 46185, 123698, 97760, 300460, 72375, 31249, 304462,
    16793, 111659, 241382, 55859, 190207, 36569, 151844, 168633, 144201, 159509, 322365, 14561,
    152826, 40444, 50290, 98363, 171128, 335689, 62037, 47208, 351752, 396765, 86330, 106093,
    274287, 402028, 213470, 295785, 295833, 263061, 191289, 373962, 133828, 124108, 420644,
    245188, 214248, 224446, 249798, 427412, 248625, 110742, 119616, 428436, 89041, 323996, 347262,
    173440, 166193, 243036, 184112, 428303, 24483]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26579, 31, 52536, 66, 34394, 34325, 34342, 26796, 79084, 48886, 150264, 260268, 107038, 35171,
    108726, 27220, 379749, 351621, 26637, 109466, 915, 63148, 195812, 241178, 129719, 10471,
    26867, 49307, 205462, 279867, 39522, 49463, 312823, 36049, 159045, 80543, 35867, 1579, 52881,
    95385, 79644, 124525, 311098, 802, 280340, 38007, 130144, 142872, 185910, 36656, 299568,
    279406, 288268, 16144, 28499, 64878, 268241, 12249, 52874, 70628, 35279, 108799, 254885,
    61825, 140064, 229403, 198179, 294237, 28906, 248218, 2080, 166277, 38293, 140807, 190149,
    365434, 55859, 113335, 15594, 15722, 85793, 244278, 14561, 153439, 401994, 55486, 98363,
    74575, 30556, 335689, 106093, 402028, 401113, 373962, 202564, 124108, 395782, 365903, 428436,
    267450, 259860, 89041, 427458, 173110, 367133, 22293, 428303, 260393, 198115]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [9949]
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, 1, -2) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [9945]
private theorem eq44 : m0 ||| fastAccum 10005 maskTab 15 pool (3, 0, 1) (-1, -1, -2) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,7,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,5,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,7,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,5,-8) (1,1,0) R06.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,3,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,3,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,1,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,3,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,1,-8) (1,1,0) R06.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,1,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,7,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,5,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,7,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,5,-8) (1,1,0) R06.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,3,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,3,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,1,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,3,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,1,-8) (1,1,0) R06.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,1,-4) (1,1,0) R06.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,1,-2) (1,1,0) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-1,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-3,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-1,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-3,-8) (1,1,0) R06.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-1,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-5,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (3,0,1) (7,-7,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-5,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (3,0,1) (5,-7,-8) (1,1,0) R06.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-3,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-1,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-3,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-1,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-3,-8) (1,1,0) R06.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-1,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-5,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (3,0,1) (3,-7,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-5,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-7,-8) (1,1,0) R06.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-3,-4) (1,1,0) R06.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (3,0,1) (1,-1,-2) (1,1,0) R06.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done43 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,1,-2) (1,1,0) R06.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (3,0,1) (-1,-1,-2) (1,1,0) R06.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq44
    sp44
private theorem done0 : Certified 23 29 dirs23 dirs29 (3,0,1) (0,0,-1) (1,1,0) R06.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done44

theorem complete : Certified 23 29 dirs23 dirs29 (3,0,1) (0,0,-1) (1,1,0) R06.union 0 :=
  done0

end Sun273568.Quad.Geo8.R06.NegZ
