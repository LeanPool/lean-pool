/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R05Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R05.PosZ
/-- Packed bitset 0 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask0 : Nat := sunMask% [
  "777fff222e3fb22e2f622a2f32ffafa22a2fffffff222f2faaaaaf2faa2f222a2ffa2b2fa62fafffffff2f",
  "aa2f2f2a2fa22a2f2a2a2fff7fffaaaaafe66eefe62aef373bbfff6eefffffffaafaaf222aaf2e2aafbf7b",
  "bff22aaf666effffffff2fbaaf222aaf222aaf222aaf777ff7222fa3a22f32ffffff322fa6222f22ffffff",
  "222f22262f236fff6f262f2ffa2f22a22ff2ffffff2faf2faaafaa222f6ff73f37ff7ff73a2aa2fffffffb",
  "bbbb3ffab2ba2aafffffff3a2fb2be3aa23e2aff7e6ee6fe7ef6baaaaaffffffffaaafffffff3f6faf3e2e",
  "aaf77ff7ffffffaf2f23666e67f22aa3666ef7ffffff2f6a23aaaaafaafaaf2a2f23f22a23g14/aa2fa22a",
  "23222a2g13/223a27ffffff622aa7362ab76e6e67ffffff222f27262a272a2a2f622a27f22e37322aag13/",
  "222eaf222b2f222a27777ff7222a22a22eaa622a22766ee66fee66ffffff322a22f62a2faaaaef222a62f2",
  "2a222f2aa2ffffffffaaff222a222f2a2f226a22ffffff322a22bf2e23723b2f322ee2726bf2ffffff322a",
  "22322a267a3aaf322a22f22aa2366fafffffff3ffa2f322a22776e6f326a22ffffff377b33ffffff777b33",
  "377bb7377b33ffffff3ffb33377b333f7f3f777b33f77b33377fb3ffffff3ffb7f3f7bf3777b3fb77b7fff",
  "ffff37fb33e7fe2367fa22ffffffaffaaag12/27ff222ffa3f27fa22f7fa222ffea6ffffff2ffa2f27fa2f",
  "27ff2f6ffe66ffffffaafaafaaaeaaeeeeeebaaaaaaaaaaaffffffaaaeaaaaaaaaeeeeefaaaaaffbbbbbfe",
  "eeeeffffffbfabafaaafaaffffffaaaaaa777fff3e2faab26faf722babf22baa326baaffffff322baa322b",
  "ea3e2faff66feef32baab32ffaffffff7fabafbaabfa3e3bafbf3baaffffff2fff2aafaf6a6faf2a3fafae",
  "2faf2affffff2faf2a2fbf2a2fafff2faf2affaf2e2fafaaffffff6faf6fffaffa2faf6f2fef2a777ff7a2",
  "fef2a2ae22e76e66f22eafaaeeaeffffff22ae22222e22fb2e2ffffffff22e22f22ea2ffffffafaeag13/2",
  "22f22f7fff7b3bf33b3ff73f3bb3377fff777bb3fffffff33bb33ffbbb33fbb3f77ff77fbbb3733bfb3fff",
  "fff7fbb3fb3bb7333bb3fbfbbbbfffffffaaaffbaaeefeaffafbbaaafaaaabfffffffaaaaffaaaaffafeaa",
  "faafaaffaaaafaaafafffffffeffaeffffffffaaaafaaaaafffffff333f33b37f377f3b33bbbbbb333b33f",
  "fffff333bb3733f333b3b3f777f77fbbbbb333bb3ffffff3fbbffffffff3bfb3f333f37ff7ff7ffffffae2",
  "f32ea6f22fa2fa2aa3f22ffffffaaafafaf2f22ae2f2fbbbf33fa2f32ff7fffffffffbfbfbfaa2f22feef6",
  "fee6f66777ff72a2f62a62f22722b22ffffff222fa2ffffff223b63a22b22aaafaf223b26f22b22222ba6f",
  "fffff2fbb2f222b22ffffff222bff7f7ff7b2fb22b3bf33723f2f323aa2333a22fffffff23aa2bfbaaaba3",
  "a2f323e2ff23a22323aeaffffff3fba2f323fa2323e2f323e22777ff7f22e23ffffff622e22322ef2222ea",
  "fffffff22fe22222e2a2b2e6ff22e22f22ea6bbbfbfffffffbfbfbf2afe22226e2f262e2f777ff7333b33b",
  "33f3b733f3b373bf7333bb3ffffff333bfb333b3bffffff333f33f33b33g12/3ffb3f33fb33333b3f333ff",
  "3f77ff7a22f63af2f2fe23f22b22faae22f22ffffffa2ff32f22f2aaa2f2ffaafaaf33fffa22fafffffffe",
  "fafffb22f2ba22f2fa2ff23f7fff7aefa26a6fe26e6fa2fb6faaee6fe66g12/aefaaeaefaffa6fa26f6fa2",
  "6a6faaeffffffaffa2fa6fa26effa2ff6fe26g12/abee6367aa63ffffff23aa63ffffff3faa6323aa632bb",
  "a6ffffffff3af6323aae3ffffffafafef23ba6323aaff23aa63777fff2a2a2fe66e6f666f6f322aef232a2",
  "fffffff666e6f222aafaf2a2ff66e6ff63a2f222fffffffffafaa2fa22a2f3f3b3ff22a2f77fff72a2e22a",
  "afeea622e22ffffff2f2e22ffffff222e22222e22ff3e2f333ff3ffffff226ea2ffffff2fae2f232e62fab",
  "eff33bf37ffffffabaaaaaaaeaaeaaaaabaaaaaaaaaabffffffaeaaaaaaaaaaaaaaafaaaaeafaaaafaaaee",
  "affffffbfaaafaaaaafaaaaafffffff777ff7fffffff32ef763fef3732ff7232af3ffffff2f3af32f2af3f",
  "b3aff232af3f32af3abaafbffffff2faaff232af3f3aaff232af3ffffff226af2a26ef2626af232faf2226",
  "af2g12/2a6afffa6aff226af2faeafag12/2feaffaeeafa226aff666ff6"]

/-- Packed bitset 1 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask1 : Nat := sunMask% [
  "777fff222a3fb22e2f622a2f32ffaf222a2fffffff222f2faaaaaf2f2a2f222a2ff22b2f222fafffffff2f",
  "aa2f2f2a2f222a2f222a2f777fffaaaaafe66eef622aaf333bbfff6eefffffffaafaaf222aaf2a2aaf3f3b",
  "bff22aaf666effffffff2fbaaf222aaf222aaf222aaf777ff7222f23a22f32ffffff322fa2222f22ffffff",
  "222f22222f236fff6f222f2ff22f22222ff2ffffff2faf2faaafaa222f2ff33f37ff7ff73a2aa2ffffff7b",
  "3bb33ffab23a2aafffffff3a2bb23a3aa23a2aff7e6ee6fe7ef6baaaaaffffffffaaafffffff3f2faf3a2a",
  "a2f77ff7ffffffaf2f23666e67f22aa3666ef7ffffff2f2a23aaaaafaafaaf222f23f22a23g14/aa2f222a",
  "23222a2g13/223a27ffffff622a27322ab7666e67ffffff222f27222a272a2a2f222a27f22a37322aag13/",
  "222a2f222b2f222a27777ff7222a22a22e22622a22766ee66f6e66ffffff322a22f22a2faaaaaf222a22f2",
  "2a222f2aa2ffffffffaaff222a222f2a2f222a22ffffff322a22bf2e23723b2f322aa2322bf2ffffff322a",
  "22322a223a3a2f322a22f22a22322fafffffff3ffa2f322a22776e6f322a22ffffff377b33ffffff777b33",
  "377bb3377b33ffffff37fb33377b333f7f3f377b33f77b33377fb3ffffff3ffb3f377bf3377b3f377b3fff",
  "ffff37fb33a7fe2367fa22ffffffaffaaag12/27ff222ffa3f27fa22f7fa2227faa2ffffff2ffa2f27fa2f",
  "27ff2f67fe66ffffffaafaafaaaeaaeeeeeebaaaaaaaaaaaffffffaaaaaaaaaaaaeeeeefaaaaaffbbbbbfe",
  "eeeeffffffbfabafaaafaaffffffaaaaaa777fff322faab22faf722babf22baa322baaffffff322baa322b",
  "aa3a2faff66feef32baa332bfaffffff3fabafbaabfa323baf3f3baaffffff2fff2aafaf2a6faf2a3fafaa",
  "2faf2affffff2faf2a2fbf2a2fafff2faf2affaf2a2fafaaffffff2faf2fffaffa2faf2f2faf2a777ff722",
  "fef2a22e22676e66f22eafaaaeaaffffff222e22222e22fb2e2ffffffff22e22f22ea2ffffffafaeag13/2",
  "22f2277fff733bb33b3ff3373bb3377fff733bb3fffffff33bb33ffbb333fbb3f77ff77f3bb3333bfb3fff",
  "fff3fbb3f33bb3333bb3fbfbbbbfffffffaaaffbaaeafeaffafbbaaafaaaabfffffffaaaaffaaaaffafaaa",
  "faafaaffaaaafaaafafffffffaffaaffffffffaaaafaaaaafffffff333f33b33f337f3b33bbbbbb333b33f",
  "fffff333b33333b333b3b3f777f77fbbbbb333bb3ffffff3fbbffffffff33fb3f333f37ff7ff7ffffffaa2",
  "f32ea2f22fa2fa2aa3f22ffffffaaafafaf2f22aa2f2fbb3f33fa2f32ff7fffffffffbfbfbfaa2f22fe6f6",
  "fee6f66777ff7222b22a22f22722b22ffffff222f22ffffff223b23222b22aaafaf223b22f22b22222ba6f",
  "fffff2fbb2f222b22ffffff222bff7f7ff732fb22b33f33723f2f323aa2333a22fffffff23a22bfbaaa3a3",
  "a2f323a2ff23a22323aa2ffffff3fba2f323f22323a2f323a22777ff7f22e23ffffff622e22322ef2222e2",
  "fffffff22fe22222e222b2e2ff22e22f22e22bbbfbfffffffbfbfbf22fe22222e2f222e2f777ff7333b33b",
  "33f33733f33333bf3333b33ffffff333bf3333b33ffffff333b33f33b33g12/3fbb3f33fb33333b3f333ff",
  "3f77ff7a22f23af2f2fe23f22b22fa2a22f22ffffffa2ff32b22f22aa2f2ffaafaaf33fffa22fafffffffa",
  "fafffb22f23a22f2fa2ff23f7fff7a6fa26a6fe26e6fa2fb6faa6e6fe66g12/aefaaeaefaffa6fa26f6fa2",
  "6a6faa6ffffffaffa2fa6fa26affa2ff6fa26g12/a3ae6363aa63ffffff23aa63ffffff3faa6323aa632bb",
  "a6ffffffff3af6323aae3ffffffafafef23ba6323aaff23aa63777fff222a2fe66e6f666f6f322aaf232a2",
  "fffffff666e6f222a2f2f2a2ff66e6ff23a2f222fffffffff2faa2f222a2f3f3b3ff22a2f777ff7222e22a",
  "afeaa622e22ffffff2f2e22ffffff222e22222e22ff3e2f333ff3ffffff222ea2ffffff2fae2f232e22fab",
  "eff333f37ffffffabaaaaaaaeaaeaaaaabaaaaaaaaaabffffffaaaaaaaaaaaaaaaaafaaaaaafaaaafaaaaa",
  "affffffbfaaafaaaaafaaaaafffffff777ff7ffffffb32ef363faf3332ff3232af3ffffff2f3af32f2af3f",
  "b3aff232af3f32af3abaafbffffff2faaff232af3f32aff232af3ffffff226af2a26ef2626af232faf2226",
  "af2g12/226afffa6aff226af2faeafag12/2feaffaaeafa226aff666ff6"]

/-- Packed bitset 2 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask2 : Nat := sunMask% [
  "ff7fffffefffbfbfffff2bff3bg42/abg14/7fffff3f3fffbbfbff6b2bg10/eg15/bfbbg20/7e6eg22/eeg",
  "14/373bbffabeff326aafffffffffeff7af2fffffffff3b3g21/6f6g21/bfaffeffffff3fbg10/bbfffff3",
  "ff7fffffffefefeffffffffbbfbbffbg21/efeeeg20/afaaffffffffbbbfffffffbfffafffeeeeg12/bfff",
  "fffffefffbfbg21/efeeg16/eeg20/3fb7ffffbg15/6feg10/bag27/67e77g13/bbebfbfbg15/33ffbfbab",
  "bef3f7af7g128/3g28/eefeeg13/baffaffefeg15/3f3bfffffff2fff2g23/7g48/bfffbbffffff7g10/bf",
  "fffbfb7g16/effeaffffafag24/6ffff6g15/aaafffeag13/7fffffffffeg115/7f7fffffffffb77ffffff",
  "ffbfbfffbg18/777g16/bfbfbbg11/7ffbffbffbfffffbffbf7ffbg108/7g13/bfbffffff7g43/bbfbg31/",
  "b33fb7fffffff7g12/bfff7g42/bbfbfbfbfbg14/3ff7ffbffbfbfbg17/efffffffffbfbg22/eeg16/bbbf",
  "fbfefag20/effefaabbaffffffff7fff7ffffffffbbf3bfbbg20/77fff7g18/bfbbbbffffff3ffbg43/afb",
  "g27/eg17/ag12/bfffffbbfffbffffffeffffe7f7fffffefffaf2ffffffbfag26/6ffeg14/abfabffbg10/",
  "bbff3f3bfbffffff6f6bff7f7ffff6fff7b7ffbfff7fff7b7bg24/eg19/bg11/3ffbbfb37fbfffffff367e",
  "a7fffffffefeg10/bfffbbg41/bbeffbfbfffffffffbfbfffbfffffbafeeg19/bfbfbfffffff7f7g21/777",
  "f7g17/bg19/33fbbbbbbbbfb33ff3ff7ffff7efffaf6fefff7ff7fb7g22/76f6g37/b3ff7fbbffeg14/efe",
  "f6fffffffffeffbffbg20/eefefeg23/eg12/bffbfffffag20/bfffffffbbf7g25/7ff77g30/bfbfffffff",
  "ffbfbbff33bbf7ff7ffffeeg15/bbfbg20/666eeg16/aag16/bbfb37b3ffffffff26bafffffffffeef6fff",
  "fffffaefeg48/bfffbbffffff7fbffff77f7ffffffff3fff7ffffffffeffebfeeafffffffbfbbfbg20/eee",
  "eg13/bbbbfffeeeeffffffffbbbfbbbbbfbbbbbfffffff7f7g11/effffffef7ff3g21/efeeg16/bbffffaa",
  "ffffffff3fbbff373bfffffffff72bg14/e76effff6aff3bfbg20/6e6eg16/eag14/3fffffbffbffbffbff",
  "ffffff"]

/-- Packed bitset 3 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask3 : Nat := sunMask% [
  "g68/eg15/7g98/eg15/7fffffefeg20/efefffffffff7g49/efffffffff7g97/efeeg22/eg76/eg21/7g10",
  "7/7g192/effeffefeg115/7g35/effeeg52/efefffeeg23/eg115/7g12/7g70/7g131/7g114/7g16/7g66/",
  "7g92/eg23/eg14/7g171/eg48/efeg93/7g83/7g92/eg27/eg125/7ffffffeg76/7g93/eg21/eg186/eg25",
  "3/7g13/eg59/eeg15/7g30/eeg52/eeg14/7g23/"]

/-- Packed bitset 4 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask4 : Nat := sunMask% [
  "ff7fffffffffbg55/abg14/7g11/bfffff7f3g29/bg23/7g23/eeg15/77ffffbbefffbg12/eff7efefffff",
  "ffff3b3g21/7f7g21/bfafffffffff3fbg10/bbfffff3ff7fffffffefefeg12/bffbg46/bfaaffffffffbb",
  "bg31/bg12/bg43/eg21/3ff7g62/77f77g18/bfbg15/33ffffbbbbff7f7ff7g176/affaffefeg15/bf3bff",
  "fffffbfff7g72/bfffbbffffff7g15/bfbg17/effeag36/7g15/aaafffeag23/eg115/7f7g11/7g35/7g18",
  "/bffbg11/7ffbg11/bffbf7g111/7g13/bfbg51/bfbg31/bf3ff7fffffff7g62/bfbfffbg14/3ff7ffffff",
  "fbg19/eg11/bg47/efag23/efffbg136/bg58/bffffffbfffbg20/efffafag57/bg13/bfffbfbg17/7ffff",
  "6g16/7g47/bg11/3ffffff77fffffffff3f7g27/bg49/bfffffffffbfbfffbfffffbbg36/7g21/777f7g38",
  "/bfbbbg19/7ffffff7g76/7g23/efef6g12/bffbg49/eg12/bffbfffffag57/7ff77g48/7ffff7ff7fffff",
  "eg39/777g18/bag16/bbff37f3ffffffffb7bg10/eef6g60/bfffbfffffff7ffffff77f7g12/7g68/bbbff",
  "feefeffffffffbbbfbbbbbfbbbbbfffffff7f7g11/eg11/3g41/bfffffaaffffffff7fffff3f3bg10/3bg1",
  "4/e77effffffff3bfbg41/ag14/3fffffbffbg14/"]

/-- Packed bitset 5 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask5 : Nat := sunMask% [
  "g14/bg53/ag23/bfffffffffeg31/bg48/eg22/bg21/efag11/bg47/affeffffffffbg11/bg29/bffbg50/",
  "afaaffffffffbfbg11/ag135/bg53/bg19/bfffbg185/affeffeg32/ag23/7g96/effeaffffffbg45/efff",
  "ffeag23/eg345/bfbg51/bg59/bg47/bg53/eg53/bfffffffag23/efeg28/3ffbg47/bffbg101/eg23/bff",
  "ffffeffffeg12/efaffffffffag62/bffffffffbffffffeg133/bg47/bfffffbg127/bbffffbg19/efefff",
  "fffff7g70/7g34/eg106/bff7g62/bg109/bg95/bbffffffffbg143/eg11/bg47/aeg16/bg29/eeg52/eeg",
  "38/"]

/-- Packed bitset 6 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask6 : Nat := sunMask% [
  "g24/bbg42/abg20/bfbfffbbfffffbfbg26/bfbbg47/eg14/b7fbfffbbffffbfbg13/7efefffffffffbbbg",
  "45/bfaffeffffffbfbg10/bbg16/efefeffffffffbbfbg50/bfaaffffffffbfbfffffffbfffbg19/bfffff",
  "fffefffbg65/3g23/efeg10/bag27/7ff77g15/effbfbg15/b3g13/bg130/bg47/affaffefeg15/bf3bfff",
  "ffffbg27/7g96/effeaffffafag29/7g15/aaafffeag151/b7g11/bg23/7g22/bg14/bg142/bfbffffff7g",
  "44/bfbg35/bffffffff7g12/bg51/bfbg16/3ff7g27/eg53/bfffffefag26/bffbffffffff7fff7fffffff",
  "fbbf3bfbbg21/7fff7g20/bbfbffffffbffbg45/bg45/ag19/bfffbg24/affffffffbfag48/bffbg10/bbf",
  "fffbffbfffffffffbg18/bg10/bg59/bbff7ffbg11/bffffffffeg12/bfffbbg42/bfffffbg15/bfffffbb",
  "g59/7ff7g17/bg19/bbfbbbbbbfbg14/7ffffefeffffffff7g67/7g23/eg13/effbg52/eg12/bffbg63/7f",
  "f7g62/eg16/bffbg21/7g37/bbfb3fb3ffffffffbfbbg10/ef6ffffffffaefeg48/bfffbbffffffffbffff",
  "7ff7ffffffffbg126/effffffff7ffbg41/bfffffeaffffffffbfbbffbfbbg11/bg17/efffffffffbfbg41",
  "/ag14/bg23/"]

/-- Packed bitset 7 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask7 : Nat := sunMask% [
  "7f7g11/efefff2b2f3g17/7fff6fbfbfffffffff3f3fffffabafbf3fafffffff7fff7f6f6f7fbfbbbf3f3b",
  "3fffffffffefefffffeff73fef373g21/33bfffffffffbf7fbffbffff777fffffffff3fffbf7f6feff33ff",
  "f3b3fffff7fffefffe7effff6ffffff333g15/676ff627ff63ffffff373f3ffbbfbeb33ff2ffffff3fbf3f",
  "ffffff733f7fff3f37fffffffeffeefffffffbbbbbbffbfbg13/efffefebfeag15/efefabfabffffffffbb",
  "bg20/7g10/efefe766ee67f3bff3g12/6fee77aaafefffffff3fff73fbaeeg19/eeee6f37bf7g13/66ff67",
  "ffffffeabaaf373bf7g13/67f6766ff77ffffff777f77fffeff323feg13/6efefff33b3f3ffb77g115/eff",
  "eeffeefffebbafbbbffbg18/baafeeffffffbffffbfbaafafeffag10/bbfffeeeeffffffbbfbffffffff77",
  "ff77ffffff77ff33777ff7g12/7ffff7bffffbffffff777f33ffffbf377fb3ffffff7fff7fffffff777f3f",
  "bfff7ffffffff7ff77effee7e7fa2ag24/a7fff2ffffffb7fff3fffaaabffea6g12/effeffb7ff7fffff7f",
  "ffffffeeffefffffffeeeeeebbfbg14/eeeeeebbbfffffffffbbbfbffbfbbbfefeeeffffffbfbbbfefefee",
  "g26/7fff733bbbg18/77ffff33bffbfffffff77ffffbbbbfff7fffffffff7g11/3f3bffbf3bbg11/7fffff",
  "ff7fbf3g19/7fffffbfbffbg10/7fffffff3ffffbffffff7fff7fffffffffbfff7fff7f7fffffeffff6eff",
  "ee6effe66g21/e76g21/eaefffea2g24/3fff37fffffff7ff7ffffffff7bb3f77g16/77ff7fffbffffffff",
  "f7fff7fffbfbf37bfbfffffffffbb3fffff7fffffffbfbbbg14/eefffeeffeffbbg16/eeg15/bbffbffbef",
  "fffaffag25/bbbfffffffff77ff77fffff77fbbb3bfbbg14/77fff773bf73ffffff7fff7g19/3fbbffffff",
  "ff3bfb7f3bbf37g12/efffffebfff6g24/affff2ffffffbbfff3fbfffag12/bfffffeffffeg12/7f7fff6f",
  "eff6effff7fffff2g18/6f7ff7bfaff2ffffff3ffff7ffaffa3g11/3fbfff7f6ffeffffff3f3fff7f7g14/",
  "7f63fef3ffff3g18/bfbfeeffffff373fbfffffff363ffbffffff3fbfbffe7feef73fbf3fbfb7f77ffff7f",
  "f77ffffff733f3f333ff7g12/77ff77f3bf7bfffffff3bf73fbbfffbbbfbfffffffbfbfbf7fff7f33ff3ff",
  "fffff777fff77fff7ff7fff733f3b777ff7g12/777fff33bf7fffffff3f3f3ffbbbbg19/7fffff3f3b3fff",
  "fffff77fffe6ef6fef6feff67f6ef77g15/eefffeg25/6ffeg20/7ff7fffff77f7ffffeeffeeeefee6e6fe",
  "3fb7fbg20/eeffeffffffff7ff3ffffaafb6faaeg12/eefe7efffb3g22/eefefeeeg19/7fee6ff7ff7g37/",
  "6ffe6fffffff7fff7f777fff6fefefffffff666f6f3ffbg20/22afeg15/baag13/bfbbbffe6e6f3f3b3ffb",
  "7b3fffffff7eef66fffeeeeaaeaag18/666fe6g12/333ff3ffffff327ea6ffffff3fbf3fef6e6efbbffffb",
  "bf37ffffffefefeeffffffeeeeeeg18/eeeeeeaabfebfffffffbbffbfbabafbabefaffffffffbbbfeeeeef",
  "bbbbbfffffff7f7g23/3g15/7f7fffffbg17/bfffffbbffffffff3ffbff7f7fffffbbffff3fffffffff6ef",
  "fffee7eff627afa33fbg20/eeg10/377ffbfbfafag12/3ffbffeefeg14/"]

/-- Packed bitset 8 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask8 : Nat := sunMask% [
  "ff7g11/efffffabg46/abg26/bffbff7f3g13/eg15/3g22/3bg41/7ffff33ffffbffffff7ffffffff7eg11",
  "/333g26/7g14/bg15/bfbfffffffff7b3fffff3ff7fffffffeffeeffffffffbbfbbffbg22/bfeag20/bfab",
  "ffffffffbbbg40/efff3g22/bbffeg41/7f7fff7g27/bbg27/7ff77g18/bfbg15/7ffffff33b3f3ffbf7g1",
  "28/bg29/afeeg14/affaffffag26/bg27/b77g50/bbg18/777f3g17/77fffffffffafag24/affff2g15/ab",
  "abffebg19/bg133/7ffffffffbg29/bg162/7g10/6fffefffffefeg45/ebeg30/bfffb7fffffff7ff7g59/",
  "bfbg21/7fffffffbg19/eg11/bg49/ag25/bfbg134/eg29/eg30/bg23/7f7fffffefffeg10/eg26/eff6g3",
  "6/7f7g11/7fffff7g17/bfff3ffffbg18/bfbg21/bfbfffffffffbfbfbfff7ffff73fbf3fbfbg21/bfffbg",
  "47/bfbfbfffffffbfbfbfffffffbbffbg18/7g12/777g63/7g19/7ffff7ffffff7g82/7fffffffff7fffff",
  "ffefffefffffffffeffb7fbg71/b3g56/7ff7g49/7fffff7f7fffffefeg37/23efeg16/aag13/bffbbfff7",
  "f7ffffffffb7bbg11/77ffffffffaeg54/bg15/7f7fffffffffbff7g49/bbfebg14/bbbfbfbefbffffffff",
  "bbbg19/7f7g23/3g23/bg17/bfffffbbg14/7f7ffffffbffff3g15/effefffffafa33fbg41/afag12/bffb",
  "g20/"]

/-- Packed bitset 9 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask9 : Nat := sunMask% [
  "g21/bg68/6g11/3g29/37g22/33g40/7ffffff3g22/effffeffffffb3g17/7fffff7g65/eg11/bfbfbg29/",
  "ag19/efffbfffffffffbg39/efffff3g16/7fffffabg46/37g17/eg10/eafbff37fbg19/767fff7g15/eff",
  "beg16/7efefff3fbff3ffbg135/bfffbg19/bg21/afeg29/bg29/7g21/7g29/bg19/7g17/7g10/effafag2",
  "4/a7fff2g15/afafffeg14/effeffb7g34/bbfbg21/bg19/bfbg12/bffbg43/bg19/7fffffffffbg96/7ff",
  "fffbffffbg18/bffffbg30/7g11/effef6effeg25/7g23/efffefbg24/bg12/7g35/7g28/bg29/bg107/bg",
  "125/efffffebfffeg60/bfffffeffffeg24/effff7g24/7ffff7fffff6g17/eg18/7g11/7g162/bg22/bg1",
  "1/bg12/bg125/7g89/7fffffffff7fffffffeg10/eefeffb7g22/eg20/effbefeg14/eefffeg54/7ffffff",
  "7g40/7g17/7g23/bffbg20/23g19/ag14/bffbfffffeff3ffbg25/efffefbg51/eg17/eg62/abfffbg18/b",
  "efffbg30/7g74/bg23/bg15/efffffefefffafafa33fbg41/afag15/bfffefeg14/"]

/-- Packed bitset 10 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask10 : Nat := sunMask% [
  "ff7g17/2bffbg23/bfbg18/bg20/efefffbfffffbffbg10/eg15/bfbg21/b3bg46/bbfffbbg15/7g12/b33",
  "g21/bffff7g13/bbffebffffeffffffbfbg10/bbffffffff7fffffffefffeffffffffbbbbg25/ebffag22/",
  "abffffffffbbbg20/7g23/3g22/aag17/bg22/eeff6g20/6fff7ffffffffbabfbf7bf7g19/6ff77g15/eff",
  "bg18/efeffffffffbffbf7g128/bfbg26/aaffeg13/baffaffffag15/eeeefffffffbg11/7fff7g10/77f7",
  "7ff7g90/effeeffffabag24/affff2g15/aaafffeeg16/effbg133/7fffff7g27/b3g17/bg34/bg125/eff",
  "efffffe76g46/bg35/b7fffffff7g12/bfbg27/bg21/bfffbg25/bg19/eg52/bffffffffag25/bbg11/7ff",
  "f7ffffffffbbb3bfbbg21/3bff3g30/bffbg15/bffbg24/7g29/6g30/bfffffeffffeg20/efffeg10/ag24",
  "/bfaff2g18/bg19/effeg14/7g17/7ffffffff7g61/effeg12/7g20/bfbfbbg23/bg17/bbfffbfffbg19/b",
  "bg119/77ffff7efffef6fffff7ffef77g82/7g19/e3fb7g22/eg27/eeg12/effe7effffbg22/eefffeeg27",
  "/7ff7g56/77g21/bffbg56/bffbbffeee7fbfffbffbfbbfffffffffeff6ffffffffafbeg51/eaeffffffff",
  "bfffffee6g12/7g230/7effff7afaf3fbg21/eg19/afag12/bg23/"]

/-- Packed bitset 11 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask11 : Nat := sunMask% [
  "7g23/7g65/6fffffbg30/7ffffbg23/73g22/77g10/bg12/3g22/effff6ffffffb3g27/7g13/bfffeb7fff",
  "6g29/7fffffffeg11/bfbfbg25/efffag15/efefefffbfffffffffbg21/7g16/77fffff3g22/eag47/7g16",
  "/6eg10/eafaff37fbf7g18/e6fff7g18/36g16/7efefff7fffffffbf7g115/efffffffefffffbg45/bfafa",
  "feg31/bg117/7g10/effafag24/e7fff2g15/afafffef6g12/effeffb7g167/7g17/bg37/bg110/7fffffe",
  "fffffeffef6effeg49/efffef6g37/7g16/77g46/37g31/bg15/eg11/bg41/bfffffeg29/bg124/efffffe",
  "bfff6g24/effff6g30/bfffffeffffeg18/6fffffeffff7fffffeg29/6g18/7g17/7ffffeg31/7g53/7g33",
  "/7f7fffff7g11/7fffff7g23/3g17/bffffbg11/bg11/b3g119/7ffffe7ffffeffffff7fffef7g47/7g23/",
  "7g11/7g10/eefeffe6feffb7fbg20/eeg19/afff6fffeg12/effffeg30/effeg68/7g35/eeffffbffbg56/",
  "bffbfffefeffbffbg14/7g12/afffag49/efefeg12/effeg236/7ffffffefeff7afafa33fbg21/eg17/bfa",
  "fag15/bg20/"]

/-- Packed bitset 12 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask12 : Nat := sunMask% [
  "33f3f376f7ff4efff442f0f0ffffff07f0f2ffffffcff4f4aaf9f81ff1f793f5f1ffffff02f1f2ffffffd3",
  "f1f166f6f49ff9ff2afbf013f5f1effdff4ff4f443fcf807f5f1g12/c7f4f423f7f30ff4fc13f5f103f4f0",
  "23f4f00ff4f093f5ff67f4f4f7f7ffffffff93f1f9d7f5ffcef4fcf2f0ff82f3f983f0fafffffff6f5fcb3",
  "f1f9c2f9fc97f5f9aaf2fc82f0f88ff1f9fffffff6f4fc9ff1ff8ef3f9bbfbfbeeg11/afbfaaafafbabfaf",
  "ffffffffefeffaefbfaaafafffffffbabfafaaafafbbffbfbfbfbfbeefefeffffffaafffb93f3f346f7ff4",
  "ff6f4faf2f446f6f503f2f2fffffff6f6fc2af3f023f2f61ff7f102f2f0ffffff4ff2f09bfbf9ffffff17f",
  "3ff4ff7f4ffffffcefdff4effff42f0fc26f3ff47f5ffffffffe6f6f666f5f402f0fc13f5f50ff0f402f0f",
  "50ff0f49ff1f576f4f4fff9ff0af3f4fff1f1ffffff5ff5f55ff1f11ff9f11ff1f7ffffffdffdfdfff1f11",
  "ff9f55ffff1ffffff1ff1f11ff1f1bff3f37ff5f51ff1ff1ffff1fbfbfbfffffffefefffffbfffafbfbfbf",
  "ffag13/afbfafafffefffffbfafafafafafefffafbfbfbfbfefefefffffffafbfa3bfff3cffdff4ff5f647",
  "f5f4e3f3f343f1f2ffffffe7f7f6ffffff43f1f413f5f10ff1f003f1f02ff1f093f1f1fffdfc77f5ffffff",
  "fff3f5f5c6fdffffffffcff6f082f4f1abf4f3g12/a3fff0c6f6f493fdf182f5f0c2f4f4fff5f0f3f5ffef",
  "f6f697ffffeafff09bf9f9ceg16/8af8f98bf8fafffffffefcfeaaf9f89af8fcbbffff8af8f8caf8ffcffc",
  "fc9bf9f9fefefcffffffdbfbf9fffffffffdfffffffffbf9f9fffdfdg21/9fbfbf9fdfbfdfdfbf9fffbfbf",
  "9fff9f9fffdfdfffffffffdfffbfbfdfff1f14ff5ffcff4fcfff0f04ff4f50ff0f2ffffffcff4f42ff1f02",
  "ff0f43ffff30ff2f0affefa8ff8f89ff1ffeffcfdfff1ff0ff7f21ff1f34ff5ff4ff4f64ff0fffff8ff0ff",
  "0f2ffffffcff4f62ff1f2fff0feffffff0ff8fe0ff0f24ff0f2bff3f76ff4ff5ff5ff0ffbf213f1f156f5f",
  "f4ef4f442f4f002f0f147f4ffffffffc6f4f4ffffff96f0f457f5f50ff8f013f1f1fff0f1d3f1f1f6fcf41",
  "7f1ff0ff3f013f1f157f5ff4ff4f4ffffff23f8ff03f0f2ffffffc7f4f4f3f3f103f0f413f5f5f3f2f847f",
  "ef49ffff993f1f167fff417f9ff2bf3f2f3fff146ffff4efcf5c2f0f102f0f313f1fbg12/22f1f103f2fd1",
  "3f5ff22f0f12af2f30ff0f1f3f1f166f4f517f1ff0bf3f5f3fff9c6ffffceffffe2fff8f2ffffcbfffafff",
  "fffc6fffcaffff88ffffc93fff9faffff86fff8affff893fffbeffffc9fffff9afff8fff7f7efffff4ffff",
  "44ff5fccff4f54ff4f6ffffffcff4f46ffdf44ffffcffffff6ff4f46ffef6fffffffffdf57ff6ffdffdff4",
  "ffff413f5f1ffffff5ff5f5f3fdf1ffffff53f5f3ffffffd7f5f5bbfffdffffff13f5f11ff5f113f5f13ff",
  "7f393f5f1f7fdf517f5ff5ff7f5f7f3ffd7f5ffffffffd7f1ffd7f5ff93f1ffffffffd7f5ffb3f1ff93f1f",
  "fb3f7ff93f3ff93f9fffff1ff93f3fffff7ff97f1ff9fffff17f1f1fef5ffcffcfc42f8ff02f0f103f0f6f",
  "fffffcef6fc2fffff02f0f413f5f102f0f422f3fa0ff0f293f1f166f4f417f1ff0ffff0f3f1ffc6f5ffcef",
  "5f6f2f1fae2f3f3g12/cef5f6ffffffc6fdf7f3f5f39bf1f382f1f28ff9ffd3f1f3f7f7f797f5ff9af3f23",
  "3fbf3cefdff4ef4ff42f0f013f1f103f0f2ffffffc6f4f422fbff02f0f493f5f112f0f002f0f00ff0f8f3f",
  "1f366fff417f9ff0afff0g12/cef4f442f4f00ff4f147f4f6ffffffc6f4f433f5f1f3f7ffffffff02f4f00",
  "2f4f00ffff0bbf7f366f4f4f7f7ff1af7f013f3f1ceffffcef6f4f2f2f082f2f1f3fff2ffffffc6f6f422f",
  "3f006f2f413fff18afaf802f2f00ff2f49bfbf9fef6f41ff3ff4ef7f4bbfbfb57f5ff4ff4fcfaf0f8fffff",
  "f13f0faffffffeef4fc2af1fc02f0fc13f7f9f3f1f906f0f85ffffd9ff1fb66f4ffffffff0af3f8ffffffc",
  "6ffffdffff5c6fff4c6ffff83fff2ffffffc6fff4a2fff092fffcf7fff593fff18afff0affff093fff1f7f",
  "fffdffffffafff01ff9ff6ff7ff4ff5fffff0ff0fffff0ff0ffffffffcff4fffff1ff2ff2ff1ff5ff4ffff",
  "f0ff0ff0ff0ff9ff1ff6ff4ff1ff1ff2fffff13fff34ef5ff4ef4ff4af0f002f0f543f0ffffffffc6f6f4a",
  "2f1f18afafc17f5f902f8f442f0f02ff0f093f1f166f4f437f3ff1bf3f1"]

/-- Packed bitset 13 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask13 : Nat := sunMask% [
  "33f3f356f5ff4efff442f0f0ffffff03f0f2ffffffcff4f4aaf9f81ff1f713f5f1ffffff02f1f2ffffff93",
  "f1f166f6f49ff9ff0af3f013f5f1cffdff4ff4f443f4f003f5f1g12/c7f4f423f7f30ff4f413f5f103f4f0",
  "03f4f00ff4f093f5ff67f4f4f7f7ffffffff93f1f9d7f5ffcef4fcf2f0ff82f1f983f0fafffffff6f5fcb3",
  "f1f982f1fc93f5f982f2f882f0f88ff1f9fffffff6f4fc9ff1ff8af3f9bbfbfbeeg11/afbfaaafafbabfaf",
  "ffffffffefeffaafbfaaafafffffffbabfafaaafafbbffbfbfbfbfbeefefeffffffaafffb13f3f346f7ff4",
  "ff6f4f2f2f046f6f503f2f2fffffff6f6f422f3f023f2f61ff7f102f2f0ffffff0ff2f09bfbf9ffffff17f",
  "3ff4ff7f4ffffffcefdff4effff42f0f422f3ff47f5ffffffffe6f6f666f5f402f0f413f5f50ff0f402f0f",
  "50ff0f49ff1f576f4f4fff9ff0af3f4fff1f1ffffff5ff5f55ff1f11ff1f11ff1f3ffffffdffdfdfff1f11",
  "ff1f51ffff1ffffff1ff1f11ff1f1bff3f37ff5f51ff1ff1ffff1fbfbfbfffffffefefffbfbfbfafbfbfbf",
  "ffag13/afbfafafffefbfffbfafafafafafafffafbfbfbfbfefefefffffffafbfa33fff3cffdff4ff5f647",
  "f5f423f3f303f1f2ffffffe7f7f6ffffff03f1f413f5f10ff1f003f1f00ff1f093f1f1fffdfc57f5ffffff",
  "fff3f5f1c6f5ffffffffcff4f082f4f183f4f3g12/a3fff0c6f4f493f5f182f5f082f4f0fff5f0f3f5ffef",
  "f6f697ffff8afff09bf9f9ceg16/8af8f98bf8fafffffffefcfeaaf9f89af8fcbbffff8af8f88af8ffcffc",
  "fc9bf9f9fefefcffffff9bfbf9fffffffffdfffffffffbf9f9fffdfdg19/bf9fbfbf9fdfbfdf9fbf9fffbf",
  "bf9fff9f9fffdfdfffffffff9fffbfbf9fff1f14ff5ff4ff4f4fff0f04ff4f50ff0f2ffffffcff4f42ff1f",
  "00ff0f43ffff30ff2f0affafa8ff8f89ff1ffeffcfdfff1ff0ff3f21ff1f34ff5ff4ff4f64ff0fffff8ff0",
  "ff0f2ffffffcff4f62ff1f2fff0f6ffffff0ff0f20ff0f20ff0f2bff3f36ff4ff1ff1ff0ff3f213f1f156f",
  "5ff4ef4f442f0f002f0f147f4ffffffffc6f4f4ffffff12f0f457f5f50ff0f013f1f1fff0f193f1f1f6f4f",
  "417f1ff0ff3f013f1f157f5ff4ff4f4ffffff03f0ff03f0f2ffffffc7f4f4f3f1f103f0f413f5f1f3f2f04",
  "7f6f49ffff993f1f167fff417f1ff2bf3f2f3fff146ffff4ef4f542f0f102f0f313f1f3g12/22f1f103f0f",
  "513f5ff02f0f122f2f30ff0f1f3f1f166f4f517f1ff0bf3f1f3fff9c6ffffceffffc2fff8f2ffff83fffaf",
  "fffffc6fffcaffff88ffffc93fff9f2ffff82fff88ffff893fffbeffffc9fffff9afff8fff7f76fffff4ff",
  "ff44ff5f44ff4f54ff4f6ffffffcff4f46ff5f44ffff4ffffff4ff4f46ff6f6fffffffff5f57ff6ffdffdf",
  "f4ffff413f5f1ffffff5ff5f5f3f5f1ffffff13f5f3ffffffd7f5f5bbfdf9ffffff13f5f11ff5f113f5f13",
  "ff7f393f5f1f7f5f517f5ff5ff7f5f3f1ffd7f5ffffffffd3f1ffd7f5ff93f1ffffffffd7f5ffb3f1ff93f",
  "1ff93f7ff93f3ff93f1fffff1ff93f3fff7f7ff97f1ff9bffff13f1f1f6f5ffcffcfc42f0ff02f0f103f0f",
  "2ffffffc6f4f42fffff02f0f413f5f102f0f022f3f20ff0f293f1f166f4f417f1ff0ffff0f3f1ffc6f5ffc",
  "ef5f6f2f1f2a2f3f3g12/c6f5f6ffffffc6f5f7f3f5f393f1f382f1f28ff9ff93f1f3f7f7f797f1ff9af3f",
  "233f3f3cefdff4ef4ff42f0f013f1f103f0f2ffffffc6f4f422f3ff02f0f413f5f112f0f002f0f00ff0f0f",
  "3f1f366fff417f1ff0afff0g12/4ef4f442f4f00ff4f147f4f6ffffffc6f4f433f5f1f3f7f7ffffff02f4f",
  "002f4f00ffff0b3f7f366f4f4f7f7ff1af7f013f3f1ceffff4ef6f4f2f2f002f2f1f3fff2ffffffc6f6f42",
  "2f3f002f2f413f7f18afaf802f2f00ff2f09bfbf9f6f6f41ff3ff4ef7f4bbfbfb57f5ff4ff4fcf2f0f8fff",
  "fff13f0faffffffc6f4fc22f1f802f0fc13f7f9f3f1f902f0f85ffffd9ff1fb66f4ffffffff0af3f8fffff",
  "fc6ffffdffff5c6fff4c6ffff83fff2ffffffc6fff4a2fff092fff4d7fff593fff182fff08ffff093fff1f",
  "7ffffd7fffffafff01ff1ff6ff7ff4ff5fffff0ff0fffff0ff0ffffffffcff4fffff1ff2ff2ff1ff5ff0ff",
  "fff0ff0ff0ff0ff9ff1ff6ff4ff1ff1ff0fffff13fff346f5ff4ef4ff42f0f002f0f103f0ffffffffc6f4f",
  "422f1f18afafc13f5f102f0f002f0f00ff0f093f1f166f4f437f3ff1bf3f1"]

/-- Packed bitset 14 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask14 : Nat := sunMask% [
  "7g11/effffffffeg26/afffff3fffffbg29/7ffeffbg28/7fffffa37fff3g18/33fff3ffffff3ffff333ff",
  "ff37fff2ffffffbg10/6f7g11/3fffff7ffffeefefef2faffb3fbg15/7ffffb3fffbe6ffffb7fffbbbfbfe",
  "a6fafag13/efefefffbfffffbffffffffeeg11/bfbfafffbfbg19/efffag11/babfafaeefeg11/bg15/bff",
  "fff3g10/effff6fafff6f7fff7g13/7ffffaafffaabffff3ffff32g17/bg11/37g16/eeg10/eafafe37fbg",
  "15/7fff766fff7a2ffff77fff7ffffff26feffffffffbffbf77efef6fffbfffffbg123/efefffffbfffbff",
  "fbg25/afffffffffbfbfafafefafefffffffffbfbg13/bfbg111/7ffffe7g10/effef2g24/a7fff2e7ffff",
  "f7ffffe7fff2e7fef6g12/effef6bg12/bffffeeg16/bbfbg20/bbfffbbaffffbbfffffbfbfbeefaffffff",
  "ffbffbfbfffffefffffffbfbg23/bfbg29/bg13/bfbg33/bfbffffffff7g16/7fffff7g17/73ffff33ffff",
  "f3ffff3ffffffbffffbffffffbg22/77fffffefffffeffef6effeg25/72ffff2g12/affffefffef2ffffff",
  "bffff76g24/7ffffeefef666fefa33fbf3g13/7g10/bfffff7fffff3ffbfb3ffbfbfffffffffbf3fefef6f",
  "ffffffffbf777g15/7ffffff77g28/77ffff77fffff7ffff77fff7g11/7g17/7fbfffff6fffffefef7f2fa",
  "f3b3fbg20/b2ffffb3fffff7ffffb3fbffbefaf3fffffffffbf3fefef7b7fbfffbfff7fbg10/efffffebff",
  "feg24/affffaafffffbbfffbfbffffag11/bffffbeffffefffffffbg10/efffffeffff7g29/77ffff6eg11",
  "/6ffff66ffef6g11/77ffeg123/7fffff7g11/7fffff7g17/7fffff3ffffbffffff3ffffb3ffffb7g10/bg",
  "11/b7g119/3ffffe6ffffeffff7f2fbfaf7g21/7ffffffeg18/6fbg13/7fffffff7fffffbfbf777ffffeef",
  "fffeeffffeefeff37fbf3g13/7fff7eag17/7fafa36faf2fffffffffbf36efff67ffbfffbfff7g18/eefef",
  "eg23/77ffff7g18/6efef6g11/76efef6g11/7g19/efffebbfbfbg19/efffeeefffffffffbabfafaaefffb",
  "ffffffbffbfbfffeffbffbfffffffffbffff77fffffffefefafefag24/aafffe66ffff33fffbffffffeefa",
  "ffffffffbffbffeefeg11/bg218/73ffff7g11/7afef23bfbf7g13/7fff7f6ffffbaffff37fffbbbfafeg1",
  "5/bf37efef7g11/7"]

/-- Packed bitset 15 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask15 : Nat := sunMask% [
  "7g11/eg77/7fffffbg35/77g22/77g16/77ffff77g23/7g22/effffeffffffbg41/bffffeaffffbg36/eg4",
  "2/efffeg12/abfafaeefeg11/bg45/7g22/eag16/3g30/7g16/eg17/37fbg20/66g22/26g16/7efeg135/e",
  "fefffffffffbfffbg37/bfafafefbg11/bg17/bg116/e7g40/e7g17/7fffffffeg17/effbg35/bbfbg21/b",
  "g17/bfbfbg12/bffbg87/bfbg35/bg110/7fffffefffffeffefeg48/affffefffeg39/7g16/77g46/3ffbg",
  "11/bg17/bg230/eg35/effffeg13/bg16/bfffffeffffeg18/efffffeg40/eg17/e6ffeg14/7g126/7ffff",
  "f7g17/7g17/7fffff3g16/b3ffffbg11/bg12/7g119/7ffffefffffeg12/7g47/7g23/7g11/7g10/eeg11/",
  "7fbfbg18/eag17/7faffb6fafbg12/eefffeg102/effeg38/bffbg56/bffbfffffeffbg26/efeg31/bg22/",
  "eefeffffffffbfffffeffeg236/7g17/3bg23/eg16/bbfefeg36/"]

/-- Packed bitset 16 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask16 : Nat := sunMask% [
  "7g53/7g35/7g41/7g23/7g11/7fffff7g56/effffffffbffbg26/efffffbfffffbffbg23/efefffffffffb",
  "ffffffffeg46/eg12/abfbfbg15/bg15/bfffffbg47/bffffbbffff3ffffbg66/3ffbg20/6ffffffaffff7",
  "g23/bffbff7g138/efeg39/afffffffffbfbfafag15/bfbg15/bg203/eg15/bg47/bffffbbg11/bfbfbg12",
  "/bffbg87/bfbg35/bg110/7g14/eg50/bg23/7g30/efefffffffffbg65/efeg14/7g23/7g29/7fffff7g60",
  "/eg10/bg24/bffffbg11/bbfbg17/bfbfefefffffffffbfffffbg51/effffffbbfffbfbg16/bffffbg13/b",
  "g57/eg17/eg18/7ffeg171/bffffbffffffbffffbbg28/bg173/eg53/7g23/7ffbfbg39/bfbg18/7g65/7g",
  "88/bg24/eefffffffffbabfafag21/effbg28/eg42/3ffffbg18/bffbffeffeg230/7fffff7g17/7g35/7g",
  "29/7efeg14/"]

/-- Packed bitset 17 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask17 : Nat := sunMask% [
  "fff7ff7effff6g35/efffff7ff7fffff7g26/7ff6fffffffffeg10/efffff6g16/bg18/7bfffffffffebbf",
  "ffb2bfffaffffff6ffffffbffff7g17/bffbffffffffeffeffffffffbg29/effbfebfffffbffbg23/efeff",
  "fbfffffbfffbffffeeg21/bfffag14/effffeg12/abfffbg15/bffeefefefffffffbffffbbg10/7g36/bff",
  "ffbbffffbffffbg18/bbfffbg30/6g11/7g20/7ff6ffffefffffffff7g17/6fffff7g141/efeg39/afffef",
  "ffffbfbfag11/efffbfbfbg13/afbg203/eg14/bbfbg45/bffffbbfbfffffffffbfbfbg12/bbfbg17/bg59",
  "/bfffffffffbfbg33/bfbg110/bff3ff7ffffffff6g29/7g20/3ffbffffffff7ff7fffff3ff7fffff7ff7f",
  "ffffbg113/7ffffffff7g11/7ffffffff7g20/7ff7fffff7g23/7g26/6effff6efeffffffff3ffffbfff3f",
  "bg13/bffffabf3fffff7ff2bf2ffffffffeffefffff3fb6ef6fffff7fffff3fffbffffeeffffeeg39/efff",
  "ffebbfffbfbg16/bbfffbg13/ag16/eg32/7ffeffffe7g16/eg18/7ff6g125/3g29/3g11/7ffffffffbff3",
  "ffbff7ffbff3g11/7g14/bff3g117/bg10/effffefffffffbg35/bg16/eg10/bffffffbffffffbg10/eeff",
  "ff6efefffffffffbfffbfff6feg12/6fffffaafbffbbf7fffbfffaffffff6ff6fffbf3fb6efffebffbfffa",
  "g33/bfffefefffffffff7ff7bg16/6ff6feg12/bbf7fbfef6fffffffffaf7g27/bfffbg23/eeefbfefbfff",
  "bbbfafbffffffeffeg11/effbffbffffffffbffbffffffff6ff7feg15/afeg12/7fffff3ff3ffbffffbg12",
  "/7fffffbff3ffeff6g236/7fffff7ff7ffffffff7ffffffff6g11/7ffeg14/7ff6ffefefffffffff6fffff",
  "7ff6ef6ff7ff7fffff7ff"]

/-- Packed bitset 18 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask18 : Nat := sunMask% [
  "fff7ff7g41/efffff7g35/7ff6fffffffffeg10/eg59/effffeg51/eg77/efeg18/eg26/ag19/eg12/abff",
  "fbg15/bffeefefffffffffbfffffbg47/bffffbbffffbffffbg18/bbfffbg42/7g23/6g14/7g23/7g141/e",
  "feg39/bfffffffffbfbfag15/bfbfbg15/bg219/bg47/bffffbbg11/bfbg14/bbfbg17/bg107/bg116/7ff",
  "ffffff6g29/7g20/3g20/7ff7ffffffff7g119/7g29/7g29/7g23/7g26/7ffffffeg10/3ffffffff3fbg13",
  "/bffffbbfffffff7ff3bf2g17/3fb7ef6fffff7fffffffffbg51/effffffbbfffbfbg16/bbfffbg13/bg58",
  "/7g35/7ff6g176/bg11/bg29/bg120/bg23/bg35/bg71/bg22/7fffffbbg11/bg17/bf3ffffffffbffffff",
  "bg37/efeg51/7g15/ef7g27/bfffbg23/efffffffbfffbbbfafbg21/effbg14/bg29/afeg12/7g16/bg21/",
  "3fffff6g236/7g17/7ffffffff6g11/7g17/7g23/7ff7ef6g11/7ff"]

/-- Packed bitset 19 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask19 : Nat := sunMask% [
  "fff7fffeffffeg35/effffffff7g35/7g134/effeg79/eg13/bffffeeg25/ag19/eg12/abg22/eeg11/bff",
  "ffbbg47/bfffffbffffbg59/6g11/7g20/7ff6g14/7g23/7g141/efeg53/ag11/eg23/bg267/bffffbbg10",
  "9/bg47/bg110/bff7g11/7g29/7g20/bg14/7fffff7g11/7g119/7ffffffff7g11/7ffffffff7g20/7ff7f",
  "ffff7g23/7g26/7effff7eg10/3ffffffff3fbg13/bffffbbf3fffff7fffbf2g11/efffff7ff7ff7g11/3f",
  "ffbffffeeffffeeg39/effffffbbfffffbg35/bg52/efffff7g35/7ff7g155/3g11/7g11/3fffff7ffbff3",
  "g11/7g17/3g117/bg10/effffefffffffbg35/bg16/eg54/bg22/7fffffbbfbffbbfffffbg10/7ffffffff",
  "7g11/bfffbg37/efefffffffff7g20/7g20/7g15/bf7g27/bg27/efffffffbfffffffbffffffffeg20/bg4",
  "1/afeg12/7g29/7ffffffff7fffff7g236/7fffff7ff7ffffffff7ffffffff7g11/7ffeg17/6g23/6ff7ff",
  "fff7fffff7ff"]

/-- Packed bitset 20 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask20 : Nat := sunMask% [
  "6764cccaacd8eaaaaf5331113331f1ffffff03f400522000133911132f00ffffff82f01016a0225ff5f50b",
  "20042222229aff8922f000cfecff62a3ffa2a6ffdbb9ffbbb9g14/42a8ff22a2fff2ag15/16a0ff6ff6ff0",
  "af4ff02a1fffaafff02f0ffdffcccd320c53f2aa65775dd3333ffffffff9bec8d5320c43b22e61f2f84fff",
  "fff932184b726a67f75f53b228c1320f4dbaf8c13f084fffdccdaa8c8ffffffdbbb99bbb9fdffffffdfecd",
  "cdaa888faa8889bbf99fffffffaaa88feaffadffdfd9aa88cffffff9aaf88fffffff776efcffacf3f333f5",
  "3b11f3331ffffffff43740f42301faab88f9abfffffffff9b311fffffff6f77ffffffff82300f9abf8ffff",
  "fff6766ef6a2273222227fbbbbb3373f3ffffff2f2f23f22223e66667babfabffffffa2222f362ff36f76f",
  "7ffffff222233feafeb22f2f34fe4dcf3b155aaaabe53b13137b1f1ffffff03a41052a09016a0109aaf98f",
  "fffff82b01036a1324ff4f5ffffff02aff1ffffff02f130ffffff4226502a2e76573711fffffdffffffaba",
  "e984f261f022f30132f34ffffff822f103626ff4f76f54b2e14022618dfffdc03fe18ffffff77f55577777",
  "75777557777f7ffffff577555777f5557f555577f55ffffffd7755557f57f5f75f55f7d555775fddfffddd",
  "7f5554764cf422042222226dfbb9bf331f3fffffff32f02ffffff0262229faf8affffffa2222f1e20224f7",
  "4f7ffffff2226f29aaf8a02f00fcfecccffffff222226ffffffb331f1ffffff432f0042200053311f1f7f1",
  "1ffffff93f1111621224ff4f70a200c466444deefcc26f2a2577ddf53795f337b3f537f1f3379ffffffff1",
  "77d3f53f91f13799ffb7f5fffffffd37f1f97793fdfffff1ff91f3b791fffffff1ff99g109/4774cc43b04",
  "4abbaae577555g12/47744c633002fffffff33f00ffffff8bb888ffffff4f74f50b3004ffffffbfbfaef7f",
  "444fffffff337733f3b377331113331f9ffffff373fb353f1131b35f1133f1fffffff933191173f3b5f75f",
  "5fffffff33f119bbf99ffffff4774cdffffff6666f6ffffff33f5f1ffffff13fd117226f2026ff012fff0f",
  "fffff8224f016642fff74f54a244402f450daaf888afc8cdffffd53b1f177f777dfb1b133b9ffffffff13f",
  "5f953b93113b53313bf71ffffff9fbfbdf7b5f3dffdfd1bb33513b137bfbffb13f13147f4fcffffff27f2f",
  "6f3f1f1b3f3f3ffffff13f5f163f0f00bf2f017fff0ffffff83f0f0f7f5f7ffffff0bf2f523f2f29bfff82",
  "ff0f0cfecde4f20522f22265f311bbfbffbffffff0f24034f20020f20021fff86g12/1f2822ffffff0f202",
  "62f2f229fafff5ff5ffffeccefffffff7f77ff77f5fff75f7fffffff76546fffffff664f6ff6f46fffffff",
  "ff4f6f6666eff74fffe6466f66546fffffffff446f774cec23240aa3226d7311fb331f1ffffff833444e23",
  "222fab888923f00ffffff933f0f963022cf74f59b31158230009aff88ffffffc764cc42304fa32226fbfb9",
  "97775f5ffffff03f40042220002200012ff01ffffff82f08f1620224f74f52a32260220219aaf8902f0004",
  "76fcf47ef44e76f6f577f55777ff5ffffff476f5447ff644fef45g19/76f6fdffffd4f7ff4577f55ffefcc",
  "47ff54e76cccf7204fa7e226d77511b731f1ffffffc72500d728008ff810972f10ffffff872000g12/8f20",
  "048f3000bfafa88ff400ffffffce644cf6f666777ff7ff75f5ffffff4765c4cf6444466444566ff4ffffff",
  "f66444ffffff4f74f5ee66665775d5ffffff46f6445764fc4261f43662375775753f73f3ffffff0fee3042",
  "60300260319aeff8g18/4f74f51ff1350260369affb802f0b26764ce6a24423b37f77335173335f3ffffff",
  "23ff0a622f02aaac8a322f06ffffffa224027624226f76f77bb517222442ffffff32f412g108/776eccdae",
  "fc87fe6e673f391f333f1g12/522280f22280g12/9aaf89f662a25f76f53a2284122280fffffff2f28afff",
  "fff7b31f17676f67339f1f77df5ffffff733ff1ff30ff7e3ff032bff0ffffffb231f07f31f3ff7ff53ff1f",
  "4ffffffbfbffc76f4f4"]

/-- Packed bitset 21 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask21 : Nat := sunMask% [
  "4764cccaa8c8aaaaaf5331113331f1ffffff03f400422000133111122f00ffffff82f0101620225ff5f50a",
  "20042222229aff8902f000cfecff62a2ff22a2ffdbb9ffbbb9g14/42a0ff22a2fff2ag15/16a0ff6ff6ff0",
  "af0ff02a0fffaafff02f0ffdfeccc5320c53f22a65775d53331ffffffff9bac8d5320843322a61f2f84fff",
  "fff9320843722a65f74f51b20841320f49baf8c13f084ffecccdaa8c8ffffffdbb999bbb9f9ffffffdfecc",
  "cdaa888faa8889bbf99fffffffaa888feaffadffdfd9aa88cffffff9aaf88fffffff776efcff8cf3f333f5",
  "3311f3331ffffffff03340f42300f8ab88f9abfffffffff93311fffffff6f76ffffffff02300f9abf8ffff",
  "fff6766ef622263222227fbbbbb3333f3ffffff2f2f23f22223666667baafabffffffa2222f362ff36f76f",
  "7ffffff222233faafab22f2f34fe4dcf3b151aaaabe53b11133b1f1ffffff03a41042a01002a0109aaf98f",
  "fffff82a01016a0324ff4f5ffffff02aff1ffffff02f010ffffff422650222636533711fffffdffffff8ba",
  "e984f261f022f10122f10ffffff822f101626ff4f76f50a2614022610dfffdc02f610ffffff57f55577777",
  "75775557777f7ffffff577555577f55577555577f55ffffffd775555775775f75f55f75555775f5dfffdd5",
  "7f5554764cf422042222226dbb99bf331f3fffffff32f02ffffff0220029faf8affffffa2222f1620224f7",
  "4f7ffffff2222f29aaf8a02f00fcfecccffffff222226ffffff3331f1ffffff032f0042200013311f1f3f1",
  "1ffffff93f1111620224f74f50a2004466444deefcc22f222577ddf53795f337b3f537f1f3379ffffffff1",
  "37d1f53791f13791ff37f1fffffff93791f17793fdfffff1bf91f13791fffffff1ff91g109/4774cc43304",
  "0abbaae577555g12/477444433000fffffff33f00ffffff8bb888ffffff4f74f50b3004ffffffbfbfaaf7f",
  "444fffffff333733f33375331113331f1ffffff33373353f1111331f1133f1fffffff933111173f335f75f",
  "5fffffff33f119bbf99ffffff4764cdffffff6666f6ffffff33f5f1ffffff13f5116226f2022ff012fff0f",
  "fffff8224f016242fff74f50a240402f4109aaf888afc88dffffd53b1f177f7775fb13133b1ffffffff13b",
  "5f153b13113b13113bf31ffffff9fbfb9f7b1f3dffdfd1bb13513b131bfbfbb13f13147f4fcffffff23f2f",
  "6f3f1f133f3f3ffffff13f5f143f0f003f0f013fff0ffffff83f0f0f7f5f7ffffff0bf0f523f2f29bfff80",
  "ff0f0cfecce4f20422f22265f3113bfbffbffffff0f24034f20020f20021fff02g12/1f2022ffffff0f200",
  "62f2f229fafff5ff5ffffeccefffffff7777ff77f5ff775f7fffffff76446fffffff664f6ff6f46fffffff",
  "f64f6f66666ff74f7fe6446f66446fffffffff446f774ccc23040a23226d3311fb331f1ffffff833400e23",
  "222fab888923f00ffffff823f0f963022cf74f59b31158230009aff88ffffff4764cc42204f222226dbf99",
  "97775f5ffffff03f40042200002200012ff01ffffff82f00f1620224f74f52a22260220019aaf8902f0004",
  "76fcf476f44676f6f577f55777ff5ffffff476f4447ff44476f45g19/76f6fdffffd4f6ff4577f55ffefcc",
  "47ff54c764ccf7204fa72226d73111b731f1ffffff872400c7200087f000972f10ffffff872000g12/8f20",
  "048f20009faf8887f000ffffff466444f6f666777777ff75f5ffffff4764444f6444466444566ff4ffffff",
  "f66444ffffff4f74f56e6666577555ffffff46f4444764fc4260f02262375775753f73f3ffffff0f643042",
  "60300260319aeff8g18/4f74f51b71350260309aefb802f0306764ce6224423337377335133335f3ffffff",
  "23ff02622f02aaac8a322f02ffffffa224023624226f74f73b3517222402ffffff22f412g108/5766ccdaa",
  "fc87f66e653f391f333f1g12/522280f22280g12/9aaf89f622a25f76f51a2284122280fffffff2f280fff",
  "fff7331f17676f67331f1f775f5ffffff333ff1ff30ff323ff0323ff0ffffffb230f03f31f37f7ff53ff0f",
  "4ffffffbfbff876f4f4"]

/-- Packed bitset 22 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask22 : Nat := sunMask% [
  "ffffefffffffffbg11/3ff3g11/bffffffff3dd1g32/bffdfffbfbffffc9fffbcffffdg22/b9g22/beg23/",
  "cfffffeg11/9ffffbffffffbg10/7ff7ff2g11/3g23/2ff6g14/efffffaffeff7fffffbg11/bffeg15/efe",
  "ffffffffbbbbg26/befag15/eeeffaffaffffffffbfbg11/abg33/9g23/eg17/dg23/9g23/eg10/bbbbfff",
  "bf3ffffffffbf3bffffffff7e77g15/eefffbffbfffeg12/3fffbfeffffbfbffeg17/bbbbffbbfbfffffff",
  "fbfbbffffffffaefag15/efefffffffffeg13/bfffffffffbbafffffffffef6ff2fffffff33fffffdfffff",
  "fffbf99ffffffffaffcg14/effcffefffff7fffffffdfffff5dg11/8g20/7f57ff7ff7g10/ddfffffffffd",
  "ddg15/ddg17/ddfffdfdg15/dcfffffffffeeaffffb9bff79g10/7f17ffffffff6f73g15/eefffe8abfffc",
  "g13/bffffcfffffag111/7fdfffffffff7f7fffff5ffff9g22/7fdg17/dffffdg12/dg17/dg113/dffffff",
  "fffbfbfffffd7g14/7f5dg27/ddg10/dg40/bfffffbbfffffbg22/bg23/bg47/6g25/1fffffffff7g18/df",
  "fffedafff7fffffffdg11/efffff8g12/7ffffffffbbb3ffb9g13/9ffffffffbdf3g20/bdfbfffdfffffff",
  "5fff9bg11/bg16/efffff9f7fffff3g21/efag15/dfefffdg17/bfbfffffcfffffcffefffff7fffff2ffff",
  "ff9fbffbffbffffffff7ff7ffffffff2df2g20/a9g10/bff7g22/cg11/7fffff7ffffff7g10/57g11/eg35",
  "/7ffffdg11/ceff7dfffffefffffebfff3f3ffffdf3ffffffffbfdg10/ddbg20/beafff7dffffffdffffd1",
  "g15/efefffffffff2e2fffffbbff7ff7g10/7fffffffff2e7ag16/efffffffff7eg11/bbbffffaffffbaff",
  "fffefffffffff6f6fff7f77ff7g11/7ff5ffffffffef7dg35/7ffff7fffffecffffffff7fdfff7fffffee6",
  "fffff57ff7ff5ffffffff7f55g10/5dg35/5fffb5dffffedg21/e6fff7fffff7dg10/7g11/7f7g15/eg11/",
  "7cg28/edffff7g11/7d7fff7bg22/6eg28/7dffffffbffffb3g10/bbg219/7g11/eeg10/7g23/eg23/eeff",
  "ff7eg40/7eg10/7g42/dg10/7g27/"]

/-- Packed bitset 23 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask23 : Nat := sunMask% [
  "g14/bg120/dg47/cfffffeg11/dffffbg23/bg59/bg11/bg11/bg29/bffbg50/affag10/bg11/ag34/dg41",
  "/dg23/dg34/bg19/7g28/eefffbffffffeg12/bfffbfeg76/eg11/eg25/eg14/bg14/dg10/dg27/effcffe",
  "g32/ag23/7g45/dg54/bffffffbg45/efffffcaffffeg18/cg142/dg47/dg154/bfbg23/5g28/ddg57/bg1",
  "63/ag11/dg11/efffffag21/bff3fffdg46/bdfbg101/eg23/bfffffcfffffeg14/bffffffdfbg51/dg10/",
  "bff7g47/7g10/7g48/7g16/eg21/bffffffdg10/bfdg52/d7g42/7g10/7g53/bbffffbg23/7ffffff7g70/",
  "7fffffecg101/dfffffdg22/7g179/bfffff3g11/bg394/dg38/"]

/-- Packed bitset 24 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask24 : Nat := sunMask% [
  "g14/bg35/bg60/dg22/bdg22/bg24/cg17/dffffbg20/7ffeg11/bg23/bff7g14/efffffaffeffffffffbg",
  "11/bg18/efeffffffffbfbbg26/bffbg20/bffeffffffffbfbg11/bg34/dg41/dg47/eg10/bfbffffff7ff",
  "ffffffbf3g11/77g15/effffbg19/bg135/afffffff3ffffffdffffffffbf9fffffffffbffdg14/effcffe",
  "g32/8g22/77fffff7g23/dg15/dg25/dg27/eefffff9bg29/7g15/eeffffcabg22/dg142/dg47/dg154/bf",
  "ffffffd7g16/5g28/ddg57/bg29/bg23/bg47/eg25/9g34/dag11/dg17/8g12/7ffffffffbfb3ffbdg22/b",
  "ff3g20/bdfbg11/5g16/bg16/efffffff7g29/bg41/bg33/dfbg26/bffbg21/dg10/bff7g40/7ffffff7g7",
  "6/eeg20/bf3g15/bg35/bfbg17/3g27/bfffffffbbfffff7g10/7fffffffffbf7bg40/bbffffbg21/efeff",
  "fff77g70/7g17/dg17/5g17/dg11/ddg35/5ffff5dg27/eeg35/7g58/dg84/bfffff3g11/bg340/eg53/dg",
  "38/"]

/-- Packed bitset 25 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask25 : Nat := sunMask% [
  "g14/bg71/bg24/dg23/dg65/dffffbg23/bg59/bg11/bg11/bg18/eg10/bfbbg50/affbg10/bg11/bg34/d",
  "g41/dg23/dg34/bfbbg16/3bg32/bffbg16/bg15/eg66/eg52/bfffffff73g16/99g26/effdffeg13/dg18",
  "/9g22/d7g16/ddg27/ddg18/dfffffdg16/dg17/9bfffdg12/17g27/efffffebffffeg13/bffffdg142/dg",
  "192/dfffffffffbfffffffdg17/5dg28/dg51/bfffffbg127/1g35/bg11/dg17/9g21/bfb3fffdg13/bg35",
  "/bg53/7g71/bfffffdg20/bffffffdg19/7g44/bff7g40/7g105/bf7g15/bg55/7g15/eg11/bfffffffbbg",
  "16/7g40/eg12/bbffffbg48/7g52/7g54/7g47/5fffffdfffffdg33/dg102/7g65/bfffff3g11/bg298/eg",
  "134/"]

/-- Packed bitset 26 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask26 : Nat := sunMask% [
  "g14/bg35/bg35/bffffffbg17/dg23/dg47/efffffeg11/9ffffbg20/7ff2g35/2ff7g20/bfffff7fffffb",
  "g11/bg18/eg10/bbbbg29/bg15/eg16/bfbg11/bbg134/bbbbg14/bfbbffffffff7ff7g20/bffbg16/bg13",
  "2/7ff2ffffffff3g16/99ffffffffag17/effdffefffff7fffffffdfffffddg11/9g22/d7g16/ddfffffff",
  "ffdddg15/dg18/dffffdfdg15/ddg10/efffffb9ffffdg41/efffffefffffcg18/dfffffbg113/dg17/dff",
  "ffdg22/7g37/dg131/dfffffffffbfffffffd7g14/7fddg80/bfffffbbg28/bg23/bg47/eg25/9g35/bg11",
  "/dg17/9g12/7ffffffffbbb3fffdg22/bdf3g35/5fff9g12/bg16/efffff9f7g29/bg39/bfbfffffdg14/7",
  "g12/9g16/7ff7ffffffff2df7g35/7g146/3fbg15/bg14/bg26/7g13/bg135/7g23/7ff5g47/7g33/effff",
  "fff7g17/5g11/dg35/5fffbfdfffffdg21/eg34/7g17/eg59/7g59/7fffffffbfffffbg11/bg340/eg53/d",
  "g10/7g27/"]

/-- Packed bitset 27 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask27 : Nat := sunMask% [
  "7f6fffcfeddfeeeffff3799f337bffffffff8fff9fffffffd3ff9g13/8af99fffffbfffffff7bf99f66fff",
  "fbbff9f22fb9fdfedff7feg10/bffffbffbg20/73eg21/77fcffffffff1bfdfffffffffbffff13faffdffc",
  "dfdf7cd77ffef6ffffff337bffffffffdfeedfffffff7ffff7g12/9b6996b7fef6ffffff3bfb9fffffffdb",
  "ffdf5ffb9ffffddffffcdefffffffbfb9bg14/eedcfffffffeff9ag15/afafefffeffffffbff9bfffffffb",
  "fff99fffffff7g10/7fffff57fffff3g10/cg11/eag16/9bg22/c6g16/7fffff7f7ff7feeffffbfbbb3f7b",
  "f3ffffffbfefbbfffffff66ff7g13/26bbf36fffbg12/76g10/3ffbf3g114/4ffed66f6ef7577fd3fffffd",
  "ffffffbfff99ffffff426fb0g12/8a6ff076fefffffffffbff9547fedcffffff8ffef8ffffff7ffdd7ffff",
  "ff577fd7777ff7g18/dfffddg12/d77ddg13/5ffdff57fffdffffffd7ffdff7fcdf6ffddf66feffdffb9ff",
  "7g22/46ffbg14/6fabffefcg14/66feff9fffdf66fe9g25/bf7bg20/737g15/bbfbfb77g10/bbfbff77g10",
  "/77ffff7f7fdf5f7ddf777fff7f7f9ff3fbg20/737f9g13/d37f9fd7fdffffffff5ffddffffddfffffff1f",
  "fbg110/d7ffdfcffcf7effeffd7fddg13/cffedcg24/8bfc9dg17/7g13/7fef6ffffffff7fff7f7fff7f79",
  "9f33fbffffffffbfffbfffffff5b7g21/17ffbg14/7ffdf9bff9fffffff57fdffffffff7eeff6ffffff33f",
  "ff1ffffffbfffb9g24/82eff456fdbfffffff5bfdf5ffffffdffffd8affbcffffff5ffff777fff7dff9b3b",
  "bfbg20/53fff3g12/9fffbdg12/1bfbf5f7ffffbfffff13ffb1f7feffffffffe7fef6f3f9f7g12/9ffff9f",
  "fffffeffff6g12/8ff9fff7fdffffffff9bfbffe7fefe9bfffdaffaffffffff4f6fd66ffff7fff9dbg12/8",
  "fef9fffffff5f6f92g18/3ffab6ffffff5ffdf76ffffedfffff5ffffffffeg15/77ffffffff7g11/efffff",
  "ff66ff6g19/6fefeg13/6fffefffffffffef6f77fffcf7ff6effff6d77fbfb37ff1ffffffcffffcfffffff",
  "affb8g12/937fff96ffb2ffffff9bffbdfffffe9bfff9g114/d77fdfcfefdeef6ffff77fd7f77fffffffff",
  "cfefdcg31/7g10/dffff5d7ffdg14/7ffdfffffffe7fef6d7fd9ff7fff1g10/98ffffffcfff9g13/87f89g",
  "13/dffdd5cffcdcbfffb9g19/efeg20/cfefffffffff577fdg14/66fdg19/77fddfffffff46fedf576cff5",
  "f7dffffffff577fff3f7bffffffff8feeg44/1ff9bf46fcff9fffbf42fabfffeeff6f6eff7ffffffbffff3",
  "37fffffffffag12/bg23/efeffffffff7bffff66fefffffffff7g226/7f7ffffefefe73fdfbf77ffdg11/d",
  "fffffffe7g15/bafdf8g12/7ffdfdg13/6fffc"]

/-- Packed bitset 28 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask28 : Nat := sunMask% [
  "ff7g16/37bbffbg50/bg20/bffbffbfbbg28/bg22/eg24/eg21/bfffffbfbg10/7ff7fffff7fffffffbg27",
  "/7g23/7g19/bg19/efffffffffbfbbbg29/bg15/eg18/bg11/bffffffff7g23/bg65/eg24/7ff7fffffffb",
  "fbbffffbf7g20/7ff7g37/eg13/bg124/6efff77ff3g26/eg17/eg24/eg33/77ff7fffff7g91/6fefffffb",
  "bg46/efffffeg17/eg124/7g10/77fffff7ffffbfbg22/7g166/7g17/7g109/bbg98/eeg61/bg26/bffbg1",
  "2/7f7fff7fffbb3fbfbg25/3g33/bf7g13/bffbg16/ef7fbfbf7g63/bfffffeg22/7ffffffff7fffbfbg26",
  "/6ff3g21/bg13/7g37/77ffffffff7g20/6ff7g37/eg17/77fffff7ff7fffffff77fbffbfff3g23/bg22/b",
  "g20/bg119/77g11/6ffff77ff7g85/7g11/7fef7f7g69/7fffeg29/eg52/eg58/77ffffffbg59/bbffefef",
  "ffffffffbfbbfffffffff7eg65/eg17/eg238/7ffffefefff3fffbg84/"]

/-- Packed bitset 29 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask29 : Nat := sunMask% [
  "7f6fffffefffefeffff77fff777g25/bg13/efffffffffbg11/bf7fffffbfffbfffffbfffefffffeg10/bf",
  "fffbg23/73g22/77g10/bbg11/bg18/7ffffffffeffffff377g21/7g19/7ffeb7fffeffffffbbffbg17/bg",
  "10/efffffffffbfbfbg25/effbag15/efeg12/bfffbg20/7g16/77fffff3g22/eag64/7f7g10/bfbff3f7b",
  "g21/eg22/36g16/7eg133/effffeefffffffbg25/aefbeg14/effefefefffffffffbffbg128/7g10/e6feg",
  "32/e6ffbg14/7fefffefeg17/effbg35/bffbg21/bg34/bbfbg69/bg55/bg111/7fffffffeffeffefff7g4",
  "6/eg59/7ffbff77fbg44/77g34/77g11/eeffeffffff33g42/efff76g11/bg17/bffbfffffff7g14/bfbbg",
  "23/73fffbg31/bfbffffffffbffffffbffbffffeffffffffeffefffbfbg26/effffeg12/eg17/bbfbffeff",
  "efefbg16/ef6fffeg10/bg26/6ffag18/3fffbg13/7ffffeg31/77g28/77g58/7g23/7g23/bffbg14/7fff",
  "fbfffbfffffffbbffbfffffffbbg119/77fffefefffef6ffff77ffff77g46/7g35/7g10/e7fefef7fffff7",
  "fffbg18/efffbg14/7feg20/effffeffffbg55/77g18/eg63/bffbg56/bffbbfeefeffbffffffbfbbfffee",
  "ff6f6efffffffffbg29/bg23/efeg14/eefeg236/7f7ffffffeff73fffbf77g22/e7g20/eg36/"]

/-- Packed bitset 30 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask30 : Nat := sunMask% [
  "ff6g37/bg59/bg126/7fffff7g35/7g23/7g33/ddffffcg11/bfbg28/dbg15/eg30/99g122/7g12/bfbfff",
  "bf3g10/bbg35/bg255/df7g11/7fffff7g22/dg16/dg25/dg15/ddg10/efffffbg47/efffffeg17/efffff",
  "fdfffff9g111/7fdg15/7ffffffbg22/7fdg167/dg124/bfffffbg94/eg14/3g10/bg30/7ffffbg12/7g16",
  "/bg12/7fffff7fffbf3fffbg25/3g35/5g16/bg16/ef7fff9f7g45/dg23/efffffffdfffag10/7ffffffff",
  "7fff9fbg26/6ff3g35/7g38/7g29/eg54/eg13/7fffff7g11/1g11/dg11/9g22/bg141/7g11/7fffff7ff7",
  "g17/dg47/5g22/dg10/ef7fffdfffffff5g10/ddg10/dg16/dg19/5fffdfdfffffdg21/eg34/7g17/6g36/",
  "eg10/7g11/7g85/bg333/7ffffffeg92/"]

/-- Packed bitset 31 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask31 : Nat := sunMask% [
  "ff6g11/efffff7g31/bg47/bg130/eg11/bg47/eg29/bg11/eg11/bfbg28/bbg15/eg154/7g14/bfffffbg",
  "11/bffffffffeg384/eg11/efffffbg30/bg16/efffffeg17/eg12/bg28/bg22/7g282/eg95/eg10/7ffff",
  "f7fffff7bfffffbg12/bg59/bg21/eg14/bg10/bg27/eg37/bg22/bg31/bg52/bffffeg11/efffffbg71/e",
  "g11/ag10/7g31/bfffffffffeg60/eg16/7g29/eg54/eg54/bbg22/bg24/bg116/7g11/7fffff7g102/eg1",
  "3/bg10/bbg10/bg16/eg31/bg74/eg36/eg112/eeffff7eg65/eg17/eg238/7ffffffefffffffbg84/"]

/-- Packed bitset 32 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask32 : Nat := sunMask% [
  "g227/7ff2ff7ff7g53/2ff7ff7fffff2ffdfffffdffbffdfffffffffddffffeg10/bb99g45/efdffffffff",
  "fdffffaf9fffffffffbf9g47/bg53/bg123/eddg34/d99g32/efbg18/9g11/9ffffffff7ff7ff2ff7fffff",
  "1g16/99g26/6ff5ff6fffff7fffff6fdffffffdfffffdffffd9g111/5dg10/afffffb9ffff5g12/9g28/6f",
  "ffff6fffff4g11/6ffffff9fffffbg113/dg15/7fdffffdg46/7g13/9g17/9g113/dfffffffffbbffff7dd",
  "5g14/7dfdg77/7ffbff7ffb3f5fff7g13/3g27/7f7ffbg20/1fffff9g10/dfffffffff6g12/5g11/d9g27/",
  "75ffff67bfff75g16/bf9ffffd9g12/7ffffffffb3b7fffdg13/9g33/7g13/5g15/db9g15/ef7fff1f1fff",
  "7g41/6fffff7g13/5g11/9fffcfdffffffff7ff7ffaff7ffb9dg15/3797g44/2fb7g20/eg17/7ffffff7g5",
  "2/7fffff7g18/eg19/7ffffbg18/5g52/b1g14/eg11/2af7fffbbbfff7g11/7g40/76ffff7fbffff2b3g26",
  "/7g23/7ff7g47/7fffff7g15/dg11/af7fffdf5g15/5f5g47/5fff1f5fffffdfffeg11/efffffef7ff7ff7",
  "fff5g12/ddg26/6ff7g14/6ff7fff7g11/eg22/7g19/bg39/7fffffffbfffffbg11/bg231/eeg11/7g40/e",
  "fffff7ffffff7ffff6g36/eg53/7g10/7g27/"]

/-- Packed bitset 33 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask33 : Nat := sunMask% [
  "g230/3g59/bfffff7fffffbg11/bg18/eg10/bf99g45/eg18/9g11/9g225/eg113/7fffff3ffffffff1g17",
  "/9g26/effdffefffff7g26/9g130/9ffffdg12/9g28/efffffefffffcg11/effffffdfffffbg131/dffffd",
  "g60/dg141/bfffffffd5g14/7ffdg80/bg107/7g25/9g65/9g21/bfb7fffdg13/9g64/b9g23/1g65/7g11/",
  "9fffdfdg21/dg19/7g47/7g167/dg53/dg14/eg11/3fffffffbbg56/7eg11/eg28/7g23/7ff7g47/7g41/5",
  "g17/7g47/5fffffdfffffdg15/eg10/7ff7fffdg12/ddg86/7g67/bfffffbg11/bg405/7g27/"]

/-- Packed bitset 34 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask34 : Nat := sunMask% [
  "g227/7ff7g96/dfffffeg11/bf9g45/eg18/9g11/9g225/eg37/bbg53/bg11/bg219/dg17/bfffffdg41/e",
  "fffffeg17/eg126/dg22/dg60/dg131/dg15/7df5g14/7ffdg87/bg90/dfffffffff7g12/dg12/9g27/7df",
  "fffffbg23/dfffff9g12/7fffffffffbf7fffdg13/dg47/5g16/b9g21/9f1g65/dg11/9fffffdffffffff7",
  "g12/9g16/7ff7g47/7g167/dg52/bbg134/7g23/7ff7g47/7g41/5g17/5g47/5fffbfdfffffdg33/dg12/d",
  "g27/6g127/bfffffbg11/bg433/"]

/-- Packed bitset 35 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask35 : Nat := sunMask% [
  "g333/eg13/9g45/efdg16/9g11/9g225/eg36/d99g32/efbg18/9g11/9ffffffff7fffff7g53/6fffffeg1",
  "1/6g132/7g23/7g41/6fffffeg17/6g149/dg60/dg150/dg14/7dfdg87/7fdg45/7g25/dfffffdg20/7g25",
  "/9g27/7g31/9fffff9g22/7fffffdg13/dg64/b9g23/9fff7g61/dg11/9fffdfdg88/bg46/7g175/bg134/",
  "7g116/dg65/dfffffdfffffdg26/7ffffff5g12/ddg26/6g17/7ffffff7g54/bg47/bfffffbg11/bg285/e",
  "g17/6g90/7g38/"]

/-- Packed bitset 36 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask36 : Nat := sunMask% [
  "g227/7ff7ff7ff7g56/7ffffffff6g30/eg11/bf9g45/efdg14/eg13/9g47/bg177/eg37/9g35/bg250/7g",
  "17/bfffff7g41/7fffff7g17/7g142/7ffffffdg60/dg147/7dfdg14/7ffdg87/7fffff7g94/6g25/9g27/",
  "7g31/9fffff9g12/7fffffffff3f7fffdg13/dg33/7g13/5g15/db9g15/efffff1f1fff7g47/7g13/5g11/",
  "9fffcg10/7g29/7f9g45/7g107/7g38/7g23/5g52/b3g134/7g74/7g33/ef7fffdf5g65/5fff1f5fffffdf",
  "ffeg17/eg11/5g12/dg27/eg24/7g11/eg90/bfffffbg11/bg231/eeg11/7g58/6g36/eg53/7g38/"]

/-- Packed bitset 37 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask37 : Nat := sunMask% [
  "g225/ef7ff6ef7ff7dfffff3g22/66f7g14/75f7fff6f7ffffffff6ffffff2f7fffffffff0fffffdddfffc",
  "dg10/bf9g22/99fffafbg14/eeg16/eg13/ddg46/bfffffbg47/bg15/efffff7g14/bfffff3ffffffff7ff",
  "bfffff3ffeg26/7g17/7g15/7fffffff7g15/7g11/7b7ffffbffff7f7g21/7b7g17/7g11/7g219/5g11/ef",
  "ffffbfffff3g23/2g17/6fffff6g17/6g29/7g11/3g22/73g17/7g35/7ffff7fdg15/7ffffffbg22/7b9g4",
  "1/bg123/7fddfffdddffffffff7dg25/3g21/dg16/7ff7g17/7ffffffff7fffff7fffff73fffff3g10/7g1",
  "1/77g58/7g11/66g11/7f3g10/b7fffff3g20/6ff7fffeg24/bbfffebg10/df7fff7f7fff3f3fffbg18/b9",
  "fff5f3g17/dg17/5g11/bfff5b1g15/efffff1f1fff3f3g11/dfffff1fff3f5g21/7f7g11/dg11/9fff8f1",
  "ffffffff7cdffff6fffffdg16/7f9fffff9fff649g33/6g18/5g17/7ffff7g29/e6g17/6f7fff6g10/6fff",
  "fffff7fffffffff6g13/5fffff7g11/1g11/5fffffbffffb9g22/b7g16/bffffffbg116/6ffffffffdff7f",
  "ffff7ff5fffffdffffffff7ff5fffff5ffffd5g35/5g21/dfdfffffffff6f7fff5f1fffff1fffffffff7f1",
  "fffff1fff8f9g15/4fdg17/5fff1f5fffff9fffefbffffffff7dg17/7g10/77dfffffffff66g16/6g36/eg",
  "96/bg11/bg333/7ffffffefffffffbg45/7g35/eff"]

/-- Packed bitset 38 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask38 : Nat := sunMask% [
  "g225/ef7ff6ef7fffffffffbg25/7g21/ef7ffffffffeg18/8fffffddffffeg11/bf9g27/bfbg15/eg16/e",
  "g13/dg123/7g14/bg17/bffffffffeg26/7g357/dg11/efffffbfffffbg41/efffffeg17/eg41/bg23/bg6",
  "0/dg15/7ffffffbg22/7g169/dg15/7dg47/dg59/bfffffbg94/6g25/bg27/7g37/bg12/7fffff7fffbfff",
  "ffbg23/df3g35/5g16/b9g15/efffff9f1g27/bf5g35/dg11/dfff8g10/7g12/dg18/9fffffffffed9g33/",
  "eg18/dg22/7g29/eg35/effffffff7fffffffffeg19/7g23/dg10/b9g23/7g16/bg135/7ffffffffdg65/5",
  "g33/ef7fffdf1g17/9fffffffff9f9g15/cg19/5fff9f5fffff9g46/dfffffffff7g17/6g36/eg96/bg11/",
  "bg333/7ffffffeg92/"]

/-- Packed bitset 39 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask39 : Nat := sunMask% [
  "g231/effff7dg28/7g18/dfffffeg10/6ffffffeg11/8fffffdddfffcdg10/bfbg22/ddfffbg16/eeg16/e",
  "g13/ddg122/7g14/bfffffbg11/bffffffffeg44/7g339/dg11/efffffbg29/bg17/efffffeg17/eg64/7b",
  "g58/7fdg15/7g29/7b9g167/dfffffdg105/7fffff7fffff7bg28/7g71/eg14/3g10/bffffff3g20/eff7g",
  "28/bbffffbg22/bg24/b9fffdf7g17/dg17/5g16/b5g15/eg25/dfffffdfffbf7g35/dg11/dfff9g10/7cd",
  "g10/dg18/9fffffbfffeddg33/6g41/7g29/eg18/ef7fffeg10/6ffffffff7g23/dfffff7g11/1g11/dg34",
  "/b7g23/bg116/7g11/7fffff7ff7g23/5g41/5g23/dfffffffffef7fffdfbfffff1g11/dfffff1fffbg17/",
  "cg19/5fffdf5fffff9g15/dg30/dg27/eg36/eg442/7ffffffefffffffbg84/"]

/-- Packed bitset 40 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask40 : Nat := sunMask% [
  "g225/ef7ff7ef7ff7g54/ef7ffffffff6ffffffff7fffffffffcfffffddffffeg13/dg23/9fffbfbg15/eg",
  "16/eg13/dg47/bg75/7g14/bg14/7g11/eg26/7g17/7g52/bg35/bg250/5g17/bfffff7g41/7fffff7g59/",
  "7g23/bg17/7g35/7ffffffdg15/7g31/bg210/3g74/7fffff77fffff7g10/7g83/6g12/7g12/bg27/7g31/",
  "bfffffbg22/7g29/dg37/5g15/5f5g21/1f1g23/5fffffdg21/7g13/dg11/9fff9f7ffffffff7g29/7f9g4",
  "5/7g71/eg35/6ffffffff7g29/7g23/5g11/9g23/7g16/bg135/7g74/7g33/ef7fff5f1g17/dfffffffff9",
  "f9g15/4g19/5fff9f5fffff9fffefbg39/7dg27/eg36/eg96/bg11/bg340/eg53/7g38/"]

/-- Packed bitset 41 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask41 : Nat := sunMask% [
  "g236/7g30/6g17/5fffff6g10/6g18/cfffffdfdfffcdg12/dg22/99fffbg16/eg17/eg13/dg47/bfffffb",
  "g47/bg90/7g17/7g15/7fffffff7g28/bfffffbffff7g23/7b7g17/7g11/7g219/5g17/bg53/7g83/7g17/",
  "7g35/7g22/7g29/7f9g291/77g29/7g85/bg10/bffffff3g20/eg31/bbffffbg10/dg11/7g29/5g19/dg17",
  "/5g15/7f5g41/dfffff5g27/7f7g11/dg11/9fff9f7ffffffff7cg11/dg18/9fffffbg39/7g71/e6g19/7f",
  "ff6g10/6ffffffff7fffffffff7g13/5g17/1g11/dg34/b7g16/bg141/7ff7g23/7g41/7g23/dg15/5f9ff",
  "fff1g11/dfffff1fff8g17/5fdg17/5fff9f5fffff9fffefbfffffffffdg30/dg27/eg36/eg96/bg345/7g",
  "96/eff"]

/-- Packed bitset 42 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask42 : Nat := sunMask% [
  "36663f1444100444fcffffff155719ff6632044410ffffffcfdc9f1575132676328fcc98g12/2454111f64",
  "16b55d19f4cf1cg108/1f401f1f51114f60f4ffffff1f5311ff40320f401fdfd51f4f40141f711f2f62330",
  "fc3102ff632ffffff2f623b0f40149f5118ffc01530611f0068504f64g16/601000601071f519626016117",
  "11323633203e2f0g12/0f603f006015907058f1f11533ff3fffffff99fffdffffff115f31ff5f31f15f315",
  "fdf31dbdfbdb37ff333ff3317df31g12/99dfb9b37f37f17f39f5df7d5f403f0f40f20040f4ffffff11533",
  "1ff403010403851d5314e40351171f122623237d131044030ffffff0f4031115135b25138ffffff7f623ff",
  "fffffbaeafeffffff77777ffffa36226f3377f733726236bbfbbb6262332ff23a2662f2ffffffa26233226",
  "f37f2733af2e3367f6f3f226f32326af7ffffff33733bff6232626232ffffff6262363373332f62323be23",
  "2266232ffffff226a33ffffffbf733bffe236ffffff004014f048f4ffffffd55775ff4c5400401051dd315",
  "25014ffffff66667603f0109ccf9cffffff00403310f014905018f8c99cf4601f25411f0440ffffffff955",
  "31fffc89g11/3f46401f9dfbff667e7ff7c01ff4441g13/14429fd45f1ffccf1f32627fffffff226ffffff",
  "fffbf7b7bff627a22f27bffffff62627f33f37bf2627a33f27b66677effffff23f27f3f627ebf7f7ef6e2f",
  "eff723fffffff02c0f4g14/4f10024810ffffff62405437731166667603c0100e4014ffffff06401142401",
  "4935119ffc0f4g108/98461f80461ff046f4g14/4e18ffffffd1d71fffffff917751e2673283cf10864614",
  "ffffffe04611804f5fd476fcf0c614dcc8bf7e62bf4548ffffffff55739fff409f44409f5fd79f46449fd5",
  "719f6662bfffffff57519fffffff44529f4460dfdf509ffcc8bf1041fff15ff1004ffcfffffff15331ff41",
  "1093511559f511ffffff1f73113263f213cf5044455fffffff204111ffffff905118f2fb3610c83f20dff0",
  "00c0ffffffff11ff31ffc0b8ffffff71dd3142c43f31f13922e6728bc8b8g13/8c03110ef3491d038f0c23",
  "4b262ff844010f662g16/4454df5555d1d551e26236917111aa6372c3c010f66491ffffff88ca99c040949",
  "f5018f0c8149f64bf8f44908ff4f5ffffffffdfddff559f0f46f05ff591cfccdc1ff5d12f66b2ffefb22f6",
  "eb2ffffffff4cd50f64f49f5cbcffdf9514401f15ff151551f5g14/40180c541055d511466014fffffff6e",
  "2320fc0d1064018ffffff044855444f349f5058f4c01431443f004430014ff4ffffff115731ff44b4f4447",
  "571d5794244341f7539f3773313d5310445f0ffffff5044311264bc905438f5d575g108/30521fffffff00",
  "42f4ffffff135339fff210f4421851f71542421411731122623f03e3ff14c210ffffff2852111353159052",
  "19ffffff11401f1151110140fcffffff515311ff401001411f51df1143401499f9f933623203e018276232",
  "ffffff115015ffffff955018ffc014f0f85f00c0f4g20/c05400c05451f55546c6549ff55533f3f707c05c",
  "64c054ffffff20f255g13/2e276b8c89fa8c8f8aff8fcfffffff9db9bfffc98b8c89af9dd99fffffff9f9d",
  "9aaebbaabc898accf9fffffffa8c899e8e89fb9d9f9fccedc32eaffffffff33f3f7ffffff337333ff62362",
  "262727bff3f7f7b3fffffff2272333fe232eeeabaffffff2f6337a2623fb272fbf6e236f3c01f00c01211d",
  "1f7ffffff11f313ffc45ef1c01251d5134fe01611f1932fe232ffffff04c012ffffff00f01f40c21eb0d01",
  "af5c456g108/32663f337f332266feffffff777777ff66326666f673f73366667733773337f73323e73f2f",
  "6636ffffff7377332266f6fffffff6ee76"]

/-- Packed bitset 43 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask43 : Nat := sunMask% [
  "36663f0444100444f4ffffff155711ff6632044410ffffffcfdc9d1575112676328fcc98g12/0454111f44",
  "14955519f4cf14g108/1f401f1f51110f40f4ffffff1f5311ff40100f401f5fd51f4f40141f711f2f62330",
  "fc1102ff232ffffff2f62330f40149f5118ffc01510611f0060104f64g16/601000601051f511426014117",
  "11123633203e0f0g12/0f601f006015907018f1f11533ff3fffffff99dffdffffff115f31ff5f31f15f315",
  "fdf31dbdfbd337ff3337f3313df31g12/99dfb9337f37f15f39f5df751f403f0f40f00040f4ffffff11533",
  "1ff403000403051d5314240351171f122623213d131044030ffffff0f4031115135905138ffffff3f623ff",
  "fffffaaeafeffffff777777fff232226f3373f733626236bbfbbb2262332ff2322662f2ffffff226233226",
  "f37b2733af2e3363f6f3f226f322262f7ffffff337333ff6232226232ffffff6262363373332f623223e23",
  "2266232ffffff226233ffffffbf733bffe236ffffff004010f040f4ffffff555755ff445400401051d5114",
  "25014ffffff66667603f0109ccf98ffffff00401110f014905018f8c99cf4401f05411f0440ffffffff155",
  "31fffc89g11/3f46401f9df9ff66767ff7c01ff4401g13/14401f945f1ff4cf1f32627fffffff226ffffff",
  "fff3f737bff627a22f27bffffff62627f33f37bf2627a23f27b66677effffff23f27b3f627ebf7f7af2e27",
  "eff723fffffff0240f4g14/4f10024010ffffff42401413711166667603c010064010ffffff02401102401",
  "4935119ffc0f4g108/90461f80461ff046f4g14/4610ffffffd1d71fffffff917711a2673283c710844610",
  "ffffff804611804f1fd456fcf0c614dcc89f6662bf4540ffffffff55539fff409f44409f5fd59f46409f55",
  "719f6662bfffffff55519fffffff44509f44409fdf509ffcc89f1041fff15ff1004ff4fffffff15311ff41",
  "1011511151f511ffffff1f71112263f203cf1044455fffffff004111ffffff905118f2f33610c03f00dff0",
  "00c0ffffffff11ff31ffc030ffffff51d53142c03f11f13122e2328bc8b8g13/0c03110cf3491d038f0c03",
  "4b262ff804010f262g16/4454df5555d1d511e26236917111a2633283c010f44011ffffff88c8998040149",
  "f5018f0c0141f449f0f44900ff4f5ffffffdfdfddff559f0f44f05ff591cfcc9c1ff5912f66b2ffefb22f6",
  "6b2ffffffff44d50f44f49f5498ffdf9514401f15ff111551f5g14/401004501055d511464014fffffff66",
  "23207c011044010ffffff044011044f149f5018f4c01411443f004430014ff4ffffff115731ff4430f4447",
  "551d5314244341f7531f3773313d5310445f0ffffff104431104434905438f5d575g108/10521fffffff00",
  "42f4ffffff115311fff210f0421051f71142421411731122623f03c3ff144210ffffff0052111153159052",
  "19ffffff11401f1151110140f4ffffff115311ff401001411f51df1143401499f9f923623203c010276232",
  "ffffff115011ffffff915018ffc014f0f05f00c0f4g20/c05400c05451d55546c4541ff15533f37703c054",
  "04c054ffffff00f055g13/2e276b8c89fa8c8f8aff8fcfffffff9db99fff898a8c898f9dd99ffffffb9f99",
  "9aaebbaabc898accf9fffffffa8c899a8c89fb9d9f9fcccdc3262ffffffff33f3f7ffffff337333ff62322",
  "2623273ff3f737337ffffff2272332fe232aeeabaffffff2f633322623fb272fbf2e236f1c01f00c01211d",
  "1f7ffffff11d313ffc456f1c01251d5134fc01611f1132fe232ffffff04c012ffffff00f01f00c01690d01",
  "af5c456g108/32663f337f332266f6ffffff777777ff66326666f673f73366667733773333773323e73f2f",
  "6632ffffff3377332266f6fffffff6e676"]

/-- Packed bitset 44 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask44 : Nat := sunMask% [
  "3f66ff7f6effeeeg70/777ffff66ffb7fffff6eg111/bf72ffff7ffffff6feffffffbf73g17/7g20/bff3f",
  "ebffefaffffffbf73fbff66feff7fffffe2fffffbffeffeg38/eafffeg12/abfafag12/bffbg15/bfffffb",
  "g23/3fffbg17/bfbg16/3g25/7ffff37fffffffff7f77ff6f7eff7ffffeffffff3773g15/bf7fb6eg22/26",
  "fffbg144/effffffeeeffffffffbbfbfbg18/eafffeg12/bbeafaaefafffffffffbfbfbg14/eag111/7f2f",
  "fefffffe6f6fffffffff7f3g20/e6g17/7f2fffefeg17/6fffffffffeffff3362ffffffff777g11/7g21/7",
  "bg16/33f3fb66fffeffffffb3f3ffff66febf7ffff6e6fefffbg45/bg17/bg37/bg113/efffffefffffefe",
  "g25/3f7g20/bbfffeg13/7f7fffeg11/3fefefffaffff7eff677effffffff77f3g20/eeg22/77fbg11/3ff",
  "fe7efffffffffefaff33f7ffffffff6eeffefffffff3g17/bfffbg18/33effa66g10/b3f7fbffffffb3fff",
  "ffafffe33efff7fffff76e6ffffffff37g22/72g16/bbebg15/bf3fbfeefffbffffff3e2ffb3fafffffeff",
  "f7f6g27/bffffeffffeg13/bfbfff7g10/bbfbfbeff6fefffffff3faffff67ffef6fffeg34/bfffffeg14/",
  "effa2ffefeffffffff7fffff66febf7g12/effffffff7f77g32/66fffeg12/6ff6ff66fefefffffff77fff",
  "fe7ffeff7fffffe7fef37fffff7ffff77g10/77g16/3fffbf3g17/3fffff7fffbfffffff37ffbfffffff37",
  "g118/777ffffffffef67fffffffff777g15/7f7g20/6fe7fff7fffeffffffff77fffffffff77fffffffff3",
  "3f2ffffffff67f6feffffff73fbfbg13/3fffbebg17/7f2fa27fafag18/bg14/eg44/6eg18/e6g17/7g15/",
  "ef6ffbffbg23/bfbg13/bfffbg42/eeeeffbffffffeeefebbeaffffffff7ff7ffffffff337bg15/bg24/e2",
  "ffeefaffffffffbff3ffee66fffffffff7f3g224/7f7g15/777g16/3f7fff6g16/33ffff7ffefffffffff3",
  "77fbg13/6fefe"]

/-- Packed bitset 45 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask45 : Nat := sunMask% [
  "7f6fffffefffeeeg77/6fffbffffffeg115/effff7ffffffefeffffffbf7g39/bffffebffefaffffffbg76",
  "/eg13/bfafag12/bffbg45/7g23/bg16/bg47/6g17/3ffbg20/eeg22/3eg155/eeefffffffffbfffbg37/b",
  "ebfafefbfffffffffbfbg17/bg111/7ffffeg41/e6g17/7fafffefeg17/efffffffffeg53/bg16/bbfbfbe",
  "eg10/bbfbffffeffeg61/bg17/bg37/bg125/eg27/7g22/bffffeg35/effffffff7fff7g11/77fbg44/7ff",
  "bg11/bffff7g15/77g10/7eeffefffffff3g40/b3effe66g11/3g10/bffffffafffeffffff7fffff7eefff",
  "ffffff37g22/72g16/bfebg15/bfbfffeffffbffffffbg52/effffeg13/bg17/bg17/bg10/efefffeg40/e",
  "g18/2ffefeg14/effeg85/7g11/7ffffff7g16/77fffff7fffff7g10/77g16/7fffff7g17/7fffff7g143/",
  "77fffffffffef6g10/77g46/7g35/7g10/e7fefffffffff7fbfbg13/7ffffeg18/7fag41/eg44/7g19/eeg",
  "33/eg31/bg62/efeeffbffffffeffffffeeffffffff7g59/eefeg14/ee6eg236/7f7g40/eg16/bbg40/"]

/-- Packed bitset 46 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask46 : Nat := sunMask% [
  "7ff7ff7fffffeg80/6fffffffffeg115/3g11/6ffffffffbg20/7g20/bff3ffbffeffffffffbffbfffff6g",
  "11/3ffffffffeg46/eg12/abfffag15/bg15/bfffffbg47/bg16/3g47/7g10/effffff3g23/6eg22/2g156",
  "/efeg53/efffffeg153/efeg33/eg25/eg17/efffffffffefffffbg47/bg16/bbfbfbeg11/bbfbfffffffe",
  "g79/bg37/bg125/eg29/7g20/bffffeg19/eg19/bffffffff6ffeffffffff7g47/7ffbg11/bfffeg13/bff",
  "fff7g105/bffff7fffff7eg10/3g23/7ag16/bbfbg17/bfbfeg11/bf3fffbg51/eg13/bg17/bfffbg13/bf",
  "ffffff7ffffffffeg59/effeg17/6g341/7ffffffffeg32/7g65/7ffffffffeff6fffffffffbg22/ebg21/",
  "eg24/bg114/ef7fffffbg25/bg63/effbffffffefffefbfbffffffff7ff7g56/effag11/bfffef6g11/7g2",
  "24/7g17/7g24/eg16/bg22/bg18/"]

/-- Packed bitset 47 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask47 : Nat := sunMask% [
  "ff66ffffeefffeeg78/efffffffff6g115/effff7ffffffeg29/7g23/7fffffeg29/2g11/eg39/efffeg17",
  "/eg61/3fffbg19/bg60/7fffff7g40/eg23/6g359/7f6fffffffff6f6g33/eg17/7fefffffeg17/effffff",
  "fffeffffff67g22/7g22/bg17/7f7fff6fffefffffffbg17/6f6feg49/bg169/efffffeg33/7f7g25/eg33",
  "/efefffeffff7effff7efffffffff7g47/7fbg33/7f7fffffffffeeffefffffff3g42/effff6g11/bg11/b",
  "fffffafffeffeg10/6e7fffffffff7g23/2g18/eg16/bfffffeg11/3f3fffffefffffffff7f6g37/eg19/7",
  "g11/bg17/3fbg10/6g66/eg35/eg10/77g33/6fffeg15/6fffffefeg13/efffefffffffff7fef7g23/7g17",
  "/7g173/77g11/7g10/77g16/7g65/7g11/7f6fefffffff7g41/7f6feg104/e6g33/ef6g93/efefffffffff",
  "efeffffeeg21/37g46/efeg27/7f7g226/7g16/77g76/7fefe"]

/-- Packed bitset 48 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask48 : Nat := sunMask% [
  "ff77ffff6fffffeg78/efffffffffeg114/73ffff7ffffffeg29/7g23/7fffffeg10/7fffff6eg11/3g55/",
  "eg17/eg31/bfffffbg45/bfbg42/7g17/77ffff7g34/bf7fbfeg179/eeeg33/eg25/eg249/b7g23/7g22/b",
  "g35/bffffff7g18/bg257/7g65/bffff7fffff7eg59/bg16/7eg17/7g10/effeg50/eg38/efbg11/ee7g33",
  "/ag18/eg20/bffeg10/bf3fffbg41/bfffffffffeg31/bfffbg13/bg79/eg16/eeg28/77g37/eg15/6g16/",
  "7fffff7ffeffffffffe7feg218/7g11/7g11/7g59/7g24/3g11/7g55/eg105/6g33/ef7g31/bg62/eeffff",
  "fffffeeffefbfbg11/7fffffffffb7g16/bg24/e6fffffag29/7g226/7g66/eg31/e"]

/-- Packed bitset 49 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask49 : Nat := sunMask% [
  "7f7fff7e6e7f6f6g17/66g14/efffff7f77ff6f7f7g19/eefeff7ff6ffff7f7ffeff7g109/bf7f7fff77ff",
  "eff6ffffffffbf7fffff72g11/77fffff7fbf7bffafe27fbff3ffbff67fffffffaf627fef6efffff77ffff",
  "37ffbffffefeg23/eafag12/effffebbfbfbffeffaabeffbg12/bfeaffeeeefffffffffbfbff3bg45/bfbf",
  "fffbf7ffb3bfffb3ffffbg20/7fffff7g13/7f7g10/effffff3bfffffff3fffffffffbf77f6eff7ffbf3ff",
  "3ff37bffffffaff37fffffffafe37b7g138/afeg39/bfffffffbfffbeafffffafffffffffafag17/bg123/",
  "eeeg33/effffbffffffefeg11/eg16/eefffffffffeeffffb7g23/7fffff6ffeg12/6affff7bfffbffffff",
  "3bfffbeg11/abffff7f7fffbf7g44/eg17/efffbfffefefefbeafbfffefffffffffeeafbfeeefeffffffff",
  "ebg110/bfff7fffff7ffff6g29/77fffffffbg11/bfffffbff67g10/67bfffffffff6g14/7e66ff6f6efff",
  "fffff7fffffff6g23/77ffee66g11/7ffffffffeff6ffeeeeffff76ffffeg36/7g23/7fffff7g12/7g10/7",
  "7g10/7ffffffffbbffff7effff7eefffffffff3ffffffff3fbg12/7affffbbf3fb7fe6g23/2fb7feffffff",
  "6fffbf3ffbbffffeefffffeg21/efffffffbff7fffff7efffffbaaff7bfbfffbg12/bbfffbg10/7ffag19/",
  "7g32/efffff7ff7g10/efffeffeg10/eeff7fe6fffffeg120/7feff6ffeg20/6g14/efff7ffff7fffff77g",
  "10/7g12/7ffff6fffff67ffff7g111/b7fffffffffbb7fffffffffbb7g16/bff7fffffffff7fffabffffab",
  "ffffbg11/af7ffbffffffbf7f7fffffffbb7f7fffffffebf7fffffffffbffffffeafffffffffbff7fefff7",
  "fbbfbffbb62fffbefffaff27fffffffbb727fffffffbfff7fffeb7ffbg31/efffffffffbf7g11/7ff3bf7f",
  "f7ff6g14/bff6g15/af7g31/bfffffafffffffbg16/aafbfabffbfbag17/effeffbffffffefffffbg10/7b",
  "g10/7b7ffbff62fefffffffbffff7g11/7b7ffbffe2fbeffaffffffffeff3fffef6fffffffffef7g218/3f",
  "7f7f7f7f7f3f77ffffffff7f7fffff66g11/77f7fff7f3f77fbbffffb3fe7fffff67fffffffff777b7f66g",
  "10/ef7f"]

/-- Packed bitset 50 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask50 : Nat := sunMask% [
  "ffffff7fffff6g20/6g14/eg11/eg32/6fffffffffeg124/eff6ffffffffbffffffff2g11/7g14/aff6ffb",
  "ff3ffbg11/bffbffeffeg11/3ffffffffeg26/ag14/effffeg11/aabfffbg15/bffeefefffffffffbfffff",
  "bg47/bg10/3bfffbg48/7g10/effffff3g23/6eg10/3ff7fbffffffag11/bffbfbg139/efeg51/bfafffff",
  "efffffffffbfbg17/bg123/efeg33/eg11/efeg11/eg17/efffffffffefffffbg33/eg12/eag17/bfffbeg",
  "11/bbg10/bg78/bg37/bg125/6g29/7g20/bffffffffeg203/7g50/7fffff7eg10/3ffffffff3fbg12/7ag",
  "10/7ff6g23/bfbg13/bf3fffbg11/eg39/effffffbafffbfbg16/bbfffbg13/ag76/effeg17/6g339/bg23",
  "/bg35/bffffbbg21/bffffffbg23/eff7fffffffffbfffffffeg14/eg11/bbg10/affefffffffffbg10/bg",
  "12/bg31/eg50/bg18/af7g31/bg30/aafffabffbfbag20/effbffffffefffffbg31/2feg12/7g11/7bfffb",
  "ffffffeffeg11/bfffef6g236/7g17/7ffffffffeg26/bffffb3ffffffffeg13/bfff6g14/"]

/-- Packed bitset 51 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask51 : Nat := sunMask% [
  "fffffffeffffeg20/6g14/effffffff7g35/7fffffffffeg328/bbg47/bffffbfffff3bg63/effffffbg23",
  "/eefffffbfbffbffbg20/bffbfbg139/efeg47/bfffffbg17/bg143/eg38/bffffffefeg45/bg33/eg12/6",
  "affff7bg11/bg16/bbffff7g52/eg21/bfffefefffbfag21/efffefffffffffbg110/bg14/7g29/7g20/bg",
  "20/7g11/7g149/7g23/7fffff7g23/7g26/7effff7eg10/3ffffffff3fbg12/7bffffbbf3fb7ff6g23/3fb",
  "7ffffffff7fffbf3fffbffffeefffffeg39/effffffbafffffbg16/bbfffbg13/ag52/efffff7ff7g32/7f",
  "f7g128/eff7ffeg20/7g14/effffffff7fffff7g35/7g117/bg10/bbg11/bg35/bg22/bffffbg31/bf7fff",
  "ffffffbfffffffag21/bfbfffbfbfffbg19/3g21/bg31/eg11/7g11/7ff3bf7ff7g17/bff7g15/af7g31/b",
  "g30/bafbffbffbg33/eg37/afeg12/7g11/7g26/3fffff7g242/7ff7ffffffff7ffffffff6g11/7fffffff",
  "f7ff7ffffffff7ff7g17/7fffff7g14/"]

/-- Packed bitset 52 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask52 : Nat := sunMask% [
  "ffffffff6effff6g18/7g59/effff7ffffeg120/77fffff7ffffffffbffffffff7g11/7g20/bg19/7fffff",
  "6eg11/3g157/bfbg16/3ffffbg20/7fffff7g15/7g10/effffffbffffffff7fffffffffbf7ffeg23/ag156",
  "/efeg59/eg274/7g21/7bg16/3bfffbeg12/bffffff7fffff7g76/bg37/bg125/7g29/7g20/bg49/76ff6f",
  "7eg59/7g15/efeffff7g123/7fffff7eefffffffffbg23/7ag39/bg13/bf3g15/eg29/bfffffffffeg31/b",
  "fffbg13/bg19/7g56/effeg17/eg352/7fffffffffbb7g16/bg22/abg18/7ffbffffffff7g21/eff7g32/e",
  "g47/bffffffffbg45/bg22/7ff6g33/af7g31/bfffffbg54/effeffbffffffeg16/7g12/b7ffffff3fffff",
  "ffffbg24/e6ffeffag29/7g224/7f7g17/7g39/3ff7fffffeg32/"]

/-- Packed bitset 53 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask53 : Nat := sunMask% [
  "g33/6g51/eg17/eg377/bg10/bbfffbbg270/efeg69/eg286/eag16/bbg17/bg83/efefefbg17/efffbg15",
  "/bg125/7g29/7g20/bg212/7g57/eg10/bg24/bg13/6g25/bg13/bf3ffffffffeffffffeg39/effffffaaf",
  "ffbg19/bfffbg13/bg19/7g32/eg176/eg23/6g14/eg14/7g177/bg41/bg21/bg33/7g47/bg11/7g29/bg3",
  "5/eg26/bbf7g39/af7g31/bg30/aafbfabg29/bffffffeg29/bfffffffag27/bfffffff6g14/eg18/eg235",
  "/7g17/eg26/bfffffbff7g38/"]

/-- Packed bitset 54 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask54 : Nat := sunMask% [
  "ff67ffff4cdcfeeefffffffff55ffdfffffffff5f5ffffffffdddg16/cfcg13/efff5fffef6fdffddf6ffd",
  "cg110/63ffff7fffff7eg28/d7ffff40g16/d7fffff6g10/6g11/dffffff0ffff719ffffcdeg31/bf599fa",
  "f2f6g14/eff6g14/6ffffffbbfffffddfbff95f3ffbg20/15ff1fffffff97fb1ffffb3fbdffdg14/dg22/b",
  "ffb7fdfff9ffffffff4fffff6ffeg13/9dff9fffffff17ff9f9dff9ffcffdg13/7fff5f6fff6ffffffff6f",
  "f5f9fff5g15/3bg20/7g14/b7ffffbff7f7f7g19/7fbf7g13/bffb7fffffff3fff7g325/a67fffffffff6e",
  "g11/7g10/7g11/b77g15/7f7fff7f7fffffffffbg17/6f6fefffbbg34/db1fffffff3d9d5g14/dffffffff",
  "7g11/5fbffb5g11/5g109/84f9fff6edg32/1d7dg21/dffdg13/e6ff7g13/dfefcfddbbfff7efff77effff",
  "fffff57g11/7f9fffff9fff56g21/7f3bg14/dfaffffdf9ffffffff377ffff7ffff76ffefffffff3fff3ff",
  "fffff3ffb7fbffb3g19/7eff7g13/b7ff3fffffffbffbbfaffbef3c9bfffdffef6e7fffffffff3g17/bffb",
  "bf2e5g16/cdfcg17/1g10/bbfaf3b4faebffffddddfeg25/5d5fbd5d1ffffb7g19/7g11/aeff9fafbb6ffd",
  "ff9f3f9fffffdbfff4cdffff6g30/bfffccdg33/6ffffffeffffdfffffffdffeg11/777g22/7g10/666f6g",
  "14/e6f7f7f6feffffffff6ffffffff6fffffffff7fef5fffffffffcfffff6fffffff5fff5fffffff5fff5f",
  "ffffffeg23/efff6fffffffefff5fefffeg121/35g10/77g10/37ff9fffffff57f99f1ff95g19/7eg16/b7",
  "ff1fbffb5f9df9ffffffff7fbbffffffff7f6fefffffff7fff7fffffff7f7bfffffb7fffabeg13/7f6feg1",
  "7/7g15/abef4ffdfffcdg27/5f5dffffddg20/7c4g15/eg17/6f6fffeedffffddfdg17/bfffffffbffbbff",
  "ddfdg43/af8bffbdff9fefefcffebfffffffff7f7fffffffff77g10/3fffffbfffffffbg16/e6fffefag21",
  "/bfffff7f3g233/efefffffff7g11/7f7fff7fffff7g17/7f7fffffefeg25/7fefe"]

/-- Packed bitset 55 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask55 : Nat := sunMask% [
  "g224/7fffff7eg34/7g18/7fffff6g10/6g18/2g11/efeg41/eg14/effeg14/eg50/bg10/bbffffbbg53/b",
  "ffffffff7fffff7g20/bg11/bfffffbffeg491/67g10/eg35/7g18/7fffff7g29/6feg225/eg95/efeffff",
  "ffff7effff7g25/bfffffbfff7g24/7bg23/bg10/7g10/effeg11/bg10/bffffffbg20/eg31/bbffffbeg1",
  "5/7g89/3bg48/bg47/efffffffffbg10/6efffff6g30/bfffeg35/6g35/77g34/effeg15/6fffffefeffff",
  "ffff6ffffffffefffffffff7feg11/efffffeg59/eg17/eg122/7g11/7g108/6feg22/bfffffbfffffbeg1",
  "5/6feg44/eg59/e6g35/eg449/efeg87/efe"]

/-- Packed bitset 56 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask56 : Nat := sunMask% [
  "ffffffff6effffeeg69/efffffffefffffffffeg120/7fffff7eg29/7g23/7fffff6g10/6g18/3g157/bfb",
  "g51/bg14/7ffeg13/bg17/bg522/7g22/bg35/bg17/efffeg261/7g70/7effff7eg59/3g17/eg28/effeg2",
  "9/bg20/eg20/bg11/bfffffeg11/efee7g33/ag39/bg11/bfbf3feg13/eg29/bf7fbg37/bfffbfefffffff",
  "ffbfbg12/7ffffff7g70/7ffffffeg28/77g37/eg15/6g16/6g18/7feg49/eg35/efffffeg150/7g59/7g3",
  "6/7feg35/eg17/eg33/bfeg69/6g15/eg17/ef7g31/bg67/bfffbfefffeg15/7g10/7g16/bg24/e6fffffa",
  "g29/3g233/efeg57/eg31/e"]

/-- Packed bitset 57 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask57 : Nat := sunMask% [
  "g224/7g41/60g17/7fffff6g10/6g18/0fffffdfffffcdg35/99fffbg16/eg17/effffffbbfffffdg36/9g",
  "10/b9ffffbbg46/bffffff9g35/dg17/dg63/7g36/bfffffbffff7g382/e7g46/77g17/7fffff7g29/6g42",
  "/bg11/dg41/bg123/efffffffdg105/7eg28/7g12/6g23/7g17/eg17/7ffff7g20/bg10/bffffffbg20/eg",
  "31/bbffffbg52/5g37/dg15/7fdfffffffffdg31/dfffffdg41/dfffbfffffff9fff9g10/6cg36/bg39/7g",
  "71/e6g16/effffff7g10/6g18/7g13/dg29/dg203/dg16/ddg20/eg20/dg69/ag53/ag10/edg29/7dg27/e",
  "eg35/eg96/bg376/7g29/7fffffeg29/eff"]

/-- Packed bitset 58 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask58 : Nat := sunMask% [
  "g335/eg34/bbg38/7g19/bg38/bffbbffffbbfbg51/bg17/eg577/bg35/bg17/efffeg40/bbg182/6g36/7",
  "g70/7eg28/7g36/7g40/7g31/bfffffbbg20/eg32/bffffbeg11/eg37/bg39/bg11/bfaf3beg39/7g12/bg",
  "32/afffbg11/bfbg12/7g37/bg39/7g59/7g14/eg14/eg17/6g18/7feg49/eg191/bg17/bg42/7ffbg58/b",
  "fffffbfffffbeg51/abeg39/7g29/6g15/eg17/efeg31/bfffffffbffbbg55/bfffbfefefeg393/7fffffe",
  "g29/efe"]

/-- Packed bitset 59 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask59 : Nat := sunMask% [
  "ffffffff6effff66feg20/7efeg20/7ffeg19/effffffeefffffffffeg354/7ffffffffbfb7fbbffffbbfb",
  "g11/bffbbg26/7ffffbfffbg14/6ffeff77fefffffffbg11/a67fffbf7g15/b77g11/7g490/7g10/bg11/b",
  "g11/e6g22/bffffff7ffffffffeffeg38/bfffabeg19/efefeffefffffffbffffffffeeffffeeefeffffff",
  "ffebg118/6g26/bfffffffff7bg15/77feg20/6g14/eg14/6effff6eg33/eg11/e66g11/7g15/e6eg10/eg",
  "17/effeg10/bffffbfffff3bfffffbbg15/7faffeg20/bg11/afffbbg12/efef7g12/bbg19/ag11/ae7fag",
  "23/bg13/bf3bg10/6fffef6g23/7fffbf7fffaffbffffffffaf7g21/bfffffeg11/bg12/7ffffff7g30/bg",
  "15/7fbg10/eg10/7fffff7eg28/77g17/bffff7ebffff7fffffffeg14/e6fffffbg10/6fffff7ffefffffe",
  "ffe7g11/6g27/ef6fffffffffeg13/7g21/efffffefeg147/b7fbffffffbff6fbafbffbg29/bfffffffff7",
  "ffbfffffffbg25/7feg20/73g13/effffffff66ffffeffffffag10/7g17/ebg11/7g23/bfffaf2g21/bf7f",
  "ffff6g33/af3g31/bfffffbfbfffbg19/afffag31/bfffbfeg37/bfffb73fffbg17/b7fffffe6fffffbg21",
  "/afffffffbg232/e7feg21/efefffffbg17/bffe7fffffeg28/efff"]

/-- Packed bitset 60 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask60 : Nat := sunMask% [
  "ffffffff6effffeeg69/efffffffefffffffffeg375/bfbg42/7ffffbg18/7g16/bg17/bf7g520/7g22/bg",
  "35/bffffff7g120/bg155/7g70/7effff7eg59/7g16/7eg28/effeg50/eg52/ef7g33/ag39/bg13/bf3g15",
  "/eg29/bg41/bg17/bg19/7g59/eg17/eg28/77g37/eg15/6g16/6fffff7g11/e7g261/bg42/7ffbfffffff",
  "bg25/7g37/eg51/bg11/7g59/6g33/af7g31/bg67/bfffffeg47/bg24/e6fffffbg21/bfffffffbg287/7f",
  "ffffeg32/"]

/-- Packed bitset 61 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask61 : Nat := sunMask% [
  "ffffffff6g30/eg22/7g22/eg17/eg375/bfbg11/bfffbg26/7ffffbg576/7g22/bg35/bffffff7g54/efe",
  "g26/eg16/eeg17/ebg118/eg36/7g40/eg29/eg40/eg11/eeg41/eg66/7feffeg88/ag11/ae7g25/bg13/b",
  "f7g45/bg17/ag23/bg17/bg229/6g29/eg217/bfbg42/7ffbfffffffbg72/6effffeg17/7g17/ebg39/ag2",
  "3/bf7fffffeg33/af7g31/bfffffbfbfffbg19/afffag31/bfffffeg37/bfffffffffbg17/b7fffffe6fff",
  "ffbg21/afffffffbg257/efeg26/e7g34/efff"]

/-- Packed bitset 62 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask62 : Nat := sunMask% [
  "ffffffff6g76/efffffffefffffffffeg354/7g10/b7fbbffffbbfbg51/bg572/7g22/bg35/bg62/bg183/",
  "6g36/7g40/6g30/eg65/7g60/bg10/7bfffffbbg20/eg20/bg11/bfffbbg12/eg16/bbg19/ag39/bg13/bf",
  "fbg10/7g29/7g12/bg50/bg12/7g37/bg39/7g59/7ffffff7fffffffeg14/eg17/6g17/e7g11/7g29/7fff",
  "ffffffeg35/eg168/7ffffbg42/7g60/7g13/eg51/bg39/bf7g29/6g33/afbg31/bfffffffbfffbg55/bff",
  "fbfeg397/7fffffeg32/"]

/-- Packed bitset 63 in the quad geo3r05pos z certificate. -/
noncomputable def certificateQuadGeo3R05PosZMask63 : Nat := sunMask% [
  "ffffffff6g76/eg17/eg354/7g19/bbfbg42/7ffffbfffbg572/7g22/bg35/bffffff7g55/bg27/eg16/ee",
  "g17/ebg118/eg36/7g40/eg29/eg40/eg97/bfffffffbg20/eg20/bg11/bfffbg30/bbg19/ag39/bg13/bf",
  "fbg10/7g42/bg50/bg50/bg114/eg14/effffffbg10/6fffff7g11/e7g11/6g249/bg42/7g74/eg14/eg17",
  "/7g17/ebg39/bg31/6g33/eg33/bfffffffbfffbg55/bfffbfeg47/bg24/e6fffffbg21/bfffffffbg265/",
  "bg20/e7g34/efff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R05PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R05PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R05PosZMask2
private noncomputable def m5 : Nat := certificateQuadGeo3R05PosZMask3
private noncomputable def m6 : Nat := certificateQuadGeo3R05PosZMask4
private noncomputable def m7 : Nat := certificateQuadGeo3R05PosZMask5
private noncomputable def m8 : Nat := certificateQuadGeo3R05PosZMask6
private noncomputable def m9 : Nat := certificateQuadGeo3R05PosZMask7
private noncomputable def m10 : Nat := certificateQuadGeo3R05PosZMask8
private noncomputable def m11 : Nat := certificateQuadGeo3R05PosZMask9
private noncomputable def m12 : Nat := certificateQuadGeo3R05PosZMask10
private noncomputable def m13 : Nat := certificateQuadGeo3R05PosZMask11
private noncomputable def m14 : Nat := certificateQuadGeo3R05PosZMask12
private noncomputable def m14c0 : Nat := certificateQuadGeo3R05PosZMask13
private noncomputable def m15 : Nat := (sunMask% ["g3240/"])
private noncomputable def m16 : Nat := (sunMask% ["g3240/"])
private noncomputable def m17 : Nat := certificateQuadGeo3R05PosZMask14
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := (sunMask% ["g3240/"])
private noncomputable def m20 : Nat := certificateQuadGeo3R05PosZMask15
private noncomputable def m21 : Nat := certificateQuadGeo3R05PosZMask16
private noncomputable def m22 : Nat := certificateQuadGeo3R05PosZMask17
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := (sunMask% ["g3240/"])
private noncomputable def m25 : Nat := certificateQuadGeo3R05PosZMask18
private noncomputable def m26 : Nat := certificateQuadGeo3R05PosZMask19
private noncomputable def m27 : Nat := certificateQuadGeo3R05PosZMask20
private noncomputable def m27c0 : Nat := certificateQuadGeo3R05PosZMask21
private noncomputable def m28 : Nat := certificateQuadGeo3R05PosZMask22
private noncomputable def m29 : Nat := certificateQuadGeo3R05PosZMask23
private noncomputable def m30 : Nat := certificateQuadGeo3R05PosZMask24
private noncomputable def m31 : Nat := certificateQuadGeo3R05PosZMask25
private noncomputable def m32 : Nat := certificateQuadGeo3R05PosZMask26
private noncomputable def m33 : Nat := certificateQuadGeo3R05PosZMask27
private noncomputable def m34 : Nat := certificateQuadGeo3R05PosZMask28
private noncomputable def m35 : Nat := certificateQuadGeo3R05PosZMask29
private noncomputable def m36 : Nat := certificateQuadGeo3R05PosZMask30
private noncomputable def m37 : Nat := certificateQuadGeo3R05PosZMask31
private noncomputable def m38 : Nat := certificateQuadGeo3R05PosZMask32
private noncomputable def m39 : Nat := certificateQuadGeo3R05PosZMask33
private noncomputable def m40 : Nat := certificateQuadGeo3R05PosZMask34
private noncomputable def m41 : Nat := certificateQuadGeo3R05PosZMask35
private noncomputable def m42 : Nat := certificateQuadGeo3R05PosZMask36
private noncomputable def m43 : Nat := certificateQuadGeo3R05PosZMask37
private noncomputable def m44 : Nat := certificateQuadGeo3R05PosZMask38
private noncomputable def m45 : Nat := certificateQuadGeo3R05PosZMask39
private noncomputable def m46 : Nat := certificateQuadGeo3R05PosZMask40
private noncomputable def m47 : Nat := certificateQuadGeo3R05PosZMask41
private noncomputable def m48 : Nat := certificateQuadGeo3R05PosZMask42
private noncomputable def m48c0 : Nat := certificateQuadGeo3R05PosZMask43
private noncomputable def m49 : Nat := certificateQuadGeo3R05PosZMask44
private noncomputable def m50 : Nat := certificateQuadGeo3R05PosZMask45
private noncomputable def m51 : Nat := certificateQuadGeo3R05PosZMask46
private noncomputable def m52 : Nat := certificateQuadGeo3R05PosZMask47
private noncomputable def m53 : Nat := certificateQuadGeo3R05PosZMask48
private noncomputable def m54 : Nat := certificateQuadGeo3R05PosZMask49
private noncomputable def m55 : Nat := certificateQuadGeo3R05PosZMask50
private noncomputable def m56 : Nat := certificateQuadGeo3R05PosZMask51
private noncomputable def m57 : Nat := certificateQuadGeo3R05PosZMask52
private noncomputable def m58 : Nat := certificateQuadGeo3R05PosZMask53
private noncomputable def m59 : Nat := certificateQuadGeo3R05PosZMask54
private noncomputable def m60 : Nat := certificateQuadGeo3R05PosZMask55
private noncomputable def m61 : Nat := certificateQuadGeo3R05PosZMask56
private noncomputable def m62 : Nat := certificateQuadGeo3R05PosZMask57
private noncomputable def m63 : Nat := certificateQuadGeo3R05PosZMask58
private noncomputable def m64 : Nat := certificateQuadGeo3R05PosZMask59
private noncomputable def m65 : Nat := certificateQuadGeo3R05PosZMask60
private noncomputable def m66 : Nat := certificateQuadGeo3R05PosZMask61
private noncomputable def m67 : Nat := certificateQuadGeo3R05PosZMask62
private noncomputable def m68 : Nat := certificateQuadGeo3R05PosZMask63

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [35097, 28284, 25241, 203134, 138011, 228170, 91143, 230848, 231882, 184048, 204111, 76939,
    35905, 297, 203207, 93277, 49939, 47104, 217461, 141210, 198512, 8559, 108568, 74713, 8430,
    118597, 116004, 499, 207905, 45742, 8857, 150913, 273883, 207936, 39372, 104419, 28593, 92372,
    280363, 228202, 110356, 47398, 249174, 31915, 70782, 76959, 29107, 102361, 228308, 52416,
    92719, 50141, 240176, 9094, 116352, 203389, 217570, 972, 79352, 288254, 102764, 142837,
    104600, 48507, 8985, 53129, 1689, 156824, 116104, 60297, 9276, 93358, 203353, 230412, 60157,
    71005, 102590, 129609, 70591, 110347, 276694, 38726, 38738, 52462, 94190, 70519, 35196,
    150987, 245969, 952, 1222, 178961, 92818, 39673, 185676, 230702, 145359, 93328, 189033, 9452,
    178945, 93426, 60005, 203328, 118212, 102606, 52756, 32806, 313920, 39903, 85582, 80572,
    167172, 224225, 116873, 53529, 138346, 243993, 10458, 3492, 4853, 285096, 130772, 207161,
    192817, 214259, 22962, 60795, 51342, 147447, 77994, 61938, 154923, 235739, 26605, 53510,
    189981, 142908, 53543, 3524, 2446, 261510, 22406, 240233, 10684, 173869, 52774, 151785,
    110176, 1648, 157698, 138477, 80846, 124044, 145767, 189210, 144986, 169521, 199066, 163809,
    259582, 185124, 156956, 281372, 146183, 23123, 49604, 263770, 26687, 53633, 26700, 146970,
    146261, 214302, 100579, 52665, 76852, 40386, 129137, 121466, 111274, 10650, 155271, 180436,
    157871, 38995, 77548, 34065, 111320, 75437, 230262, 85972, 96989, 294575, 30273, 23388,
    116532, 199830, 172465, 158512, 55904, 138621, 13163, 112203, 217326, 206099, 136126, 97159,
    204835, 63178, 237645, 124348, 237746, 208591, 117347, 138437, 308146, 81130, 282768, 179040,
    284806, 235579, 155315, 33002, 249832, 249911, 105404, 22060, 208367, 246317, 142588, 122643,
    27632, 123485, 199765, 231345, 56040, 49656, 174027, 79735, 180309, 285173, 199001, 189920,
    169016, 122541, 13055, 124276, 26769, 142690, 224569, 185857, 142276, 111486, 30313, 2482,
    158011, 86045, 211374, 303771, 112246, 63161, 34210, 63769, 175656, 94250, 163887, 248354,
    2625, 3804, 96473, 197949, 158780, 158380, 299008, 40260, 86986, 147557, 224777, 111571,
    241966, 55225, 93734, 41434, 191282, 55324, 33888, 280386, 235085, 78155, 4947, 62464, 156991,
    37613, 257003, 11482, 72922, 100945, 2872, 102138, 117405, 152494, 78235, 83271, 61736,
    163985, 12531, 132098, 166130, 46462, 41500, 197615, 194383, 151724, 27928, 11531, 63523,
    143510, 292565, 112589, 245044, 158807, 145891, 216925, 257282, 167271, 141672, 141433,
    130884, 32429, 232346, 208243, 146657, 83928, 146685, 46525, 83369, 237529, 216427, 82504,
    172434, 94674, 172460, 41666, 204819, 72109, 105126, 112331, 216434, 207150, 40640, 229420,
    151607, 236945, 248377, 218005, 78134, 224794, 29899, 54083, 72941, 129728, 30560, 48182,
    156518, 263241, 96893, 54210, 131783, 4757, 129196, 271541, 93845, 256686, 303011, 314625,
    64332, 236210, 87542, 164157, 159048, 284626, 314676, 221876, 232702, 308542, 219867, 307727,
    101855, 30864, 159255, 263859, 166856, 191597, 316774, 186392, 322838, 193544, 275898, 320009,
    147868, 326943, 207493, 179474, 109169, 5561, 209031, 314766, 299318, 200412, 98455, 290700,
    139480, 220088, 237337, 65187, 148075, 139518, 5696, 314782, 314031, 254371, 232989, 184685,
    292620, 24012, 310478, 182539, 42534, 285379, 209168, 81393, 197750, 174165, 142609, 184375,
    297627, 302701, 148401, 31009, 272618, 148420, 133119, 170159, 174229, 302827, 296294, 56946,
    266522, 314923]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [182754, 126606, 161125, 326944, 304444, 126630, 244169, 173203, 236418, 300911, 314957, 262428,
    190911, 167618, 136160, 140700, 278603, 195467, 212734, 134133, 314994, 134150, 315019, 75718,
    117741, 294695, 326975, 205567, 95057, 300360, 218892, 295172, 309431, 226885, 308924, 57413,
    322655, 325183, 114202, 187535, 315031, 297256, 217800, 218031, 182967, 243107, 155851,
    180869, 281068, 217808, 302471, 16997, 255239, 243165, 283488, 122911, 183042, 255291, 304275,
    220858, 84569, 220878, 140915, 304818, 167664, 289583, 44377, 75738, 207768, 201879, 220935,
    81643, 164923, 326976, 167703, 195746, 285079, 143431, 263639, 121135, 302653, 247344, 198376,
    270375, 288380, 327006, 297341, 256428, 149716, 268586, 315090, 164951, 307306, 134584,
    304102, 222847, 263123, 243435, 280173, 237278, 300980, 171081, 315108, 315133, 46742, 324586,
    174569, 79786, 294257, 180734, 315140, 76596, 141048, 171151, 120147, 260986, 197434, 327014,
    267646, 202263, 38347, 192379, 17995, 273855, 310827, 18074, 321145, 303402, 109521, 18189,
    313145, 222858, 210502, 103873, 171412, 311224, 293769, 127455, 18449, 324016, 231146, 215927,
    58487, 289729, 162388, 106868, 325928, 183255, 297464, 284528, 81764, 267851, 312092, 253113,
    196149, 313236, 279049, 315198, 216179, 218465, 251649, 193949, 249752, 150180, 303432,
    298838, 312836, 268246, 74340, 150399, 247792, 99899, 214017, 45446, 228936, 107287, 165372,
    227996, 185342, 323618, 310444, 150545, 129081, 275701, 121400, 115611, 47000, 162913, 267959,
    323430, 312165, 25149, 91056, 47018, 58784, 319965, 196292, 272261, 156396, 69824, 19961,
    216230, 249158, 178896, 298365, 228839, 33180, 268077]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8094]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8094]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [8122, 28302, 25269, 8108, 69951, 48293, 118149, 47155, 55, 49813, 38711, 141152, 92352, 32257,
    323, 47608, 51589, 107452, 69985, 95803, 76673, 51693, 28372, 70078, 224057, 27435, 120427,
    35660, 70460, 173459, 468, 33467, 266590, 213531, 104444, 263656, 25807, 8262, 28518, 31750,
    95821, 108577, 74793, 100244, 59172, 8436, 685, 59406, 52895, 28507, 85193, 76728, 222330,
    60104, 39839, 178991, 21338, 198697, 221535, 180790, 228180, 59157, 30000, 60116, 122041,
    122300, 217503, 110276, 151130, 224154, 21407, 91489, 145622, 46213, 77130, 154599, 145582,
    131072, 33271, 110295, 47221, 52584, 25691, 25961, 82947, 82252, 219279, 218541, 116045,
    52148, 9861, 60282, 190611, 32729, 36458, 993, 52405, 9675, 184467, 77819, 3090, 45974, 1596,
    163308, 185619, 197471, 213091, 60743, 190581, 232025, 10416, 61348, 191208, 27457, 48726,
    47205, 9316, 198715, 35626, 244790, 144460, 47416, 70830, 82942, 71116, 59875, 28950, 237502,
    165822, 50155, 94201, 102771, 171880, 48752, 53476, 80596, 72635, 191243, 46404, 266684,
    124790, 61823, 71208, 163320, 145610, 49527, 218192, 52338, 1572, 204135, 122323, 28895,
    52878, 71701, 28749, 102396, 76159, 27521, 107505, 136589, 181828, 70496, 100479, 71771,
    174875, 72654, 212561, 46105, 22479, 48024, 184164, 147019, 166573, 117024, 230482, 3585,
    258865, 224611, 79981, 219676, 277346, 37008, 12265, 105187, 239431, 62441, 61642, 179150,
    158785, 252748, 71181, 155372, 246320, 5166, 29431, 102727, 154827, 277492, 84938, 259311,
    302956, 61396, 246093, 116891, 61105, 151538, 157816, 10767, 224553, 278007, 96325, 102887,
    219599, 231455, 100798, 95346, 23359, 55887, 224579, 144221, 112223, 224607, 93470, 62220,
    216364, 29822, 237807, 124917, 37542, 48943, 124423, 30481, 131889, 243905, 40766, 26853,
    180472, 276771, 107932, 158653, 50999, 279462, 50258, 96634, 224868, 218716, 23609, 301850,
    237560, 77321, 175381, 263211, 169421, 246140, 244044, 62718, 135479, 93773, 122197, 104916,
    111952, 172628, 12707, 12739, 103052, 294133, 11557, 51048, 265580, 116725, 138460, 49096,
    208233, 62871, 4473, 11570, 121826, 55523, 96869, 208619, 112009, 63642, 152697, 224677,
    208635, 5147, 317851, 315233, 87518, 239581, 309310, 315252, 299905, 42073, 319792, 193552,
    176254, 42274, 154216, 88063, 125525, 197336, 67563, 113927, 113949, 294672, 265888, 315339,
    299971, 89267, 296695, 49708, 57538, 49198, 311868, 187594, 252985, 81611, 234047, 277199,
    7628, 7643, 68080, 226997, 130868, 155921, 255435, 255444, 212018, 171088, 74080, 295678,
    36089, 31381, 267649, 24820, 190660, 115110, 18093, 239772, 299546, 107018, 167961, 107113,
    19630, 211838, 207650, 75754, 295878, 312139, 150651, 251887, 325136]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [81883, 47080, 27232, 192619, 32658, 28313, 92299, 69982, 8498, 229174, 26053, 8297, 48520,
    151058, 154335, 70403, 50801, 300550, 130972, 104141, 123146, 9540, 123111, 96078, 49824,
    33612, 25875, 152139, 71921, 93124, 303777, 193484, 91717, 112042, 83890, 101078, 64488,
    189353, 292549]
private theorem eq5 : m4 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [92299, 224027, 192619, 47101, 8359, 248627, 28394, 130972, 92330, 31728, 20438, 9204, 51653,
    282, 8297, 151137, 48520, 229512, 213351, 9982, 246349, 32706, 74647, 35220, 1046, 110015,
    59620, 212514, 185640, 33593, 138206, 184501, 102573, 79316, 104141, 45799, 32783, 59834,
    1152, 123111, 168055, 1094, 85406, 36658, 206616, 244809, 169258, 11786, 185352, 152139,
    163580, 70403, 49476, 211197, 59537, 52374, 96078, 9008, 49824, 9732, 283136, 163245, 256879,
    36712, 231945, 50982, 48776, 11216, 121511, 93142, 105086, 97323, 40306, 107729, 168872,
    152622, 97627, 4432, 218560, 79479, 37148, 83906, 4701, 101078, 64488, 159616, 137732, 118443,
    136179, 74027, 291226, 255618, 68380, 57871, 68436, 90292, 108426, 234623, 265118, 127831,
    171687, 292549, 239349, 107425]
private theorem eq6 : m4 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38, 47949, 47080, 32209, 27232, 240043, 58945, 28313, 206549, 51653, 32658, 48357, 197449,
    229174, 8297, 150799, 100721, 59207, 32706, 32320, 244575, 151137, 185640, 197037, 123146,
    70902, 1632, 218191, 212514, 28626, 35683, 77886, 169258, 154335, 51879, 21219, 247956, 1124,
    49552, 1667, 33612, 25875, 305210, 111331, 54688, 184189, 93124, 244002, 303777, 63852,
    138681, 124441, 72162, 12445, 152459, 186209, 220001, 170914, 270149, 264608, 255328, 149405,
    260247, 204009, 270680]
private theorem eq7 : m4 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [27232, 224027, 240043, 58947, 192619, 32658, 35586, 8359, 123752, 59207, 206549, 28394, 204529,
    31728, 150799, 151137, 32706, 48487, 70902, 70403, 1632, 218191, 212514, 28864, 9830, 222391,
    91158, 59222, 118190, 59537, 52358, 59834, 151224, 168055, 1094, 33593, 85406, 35683, 305210,
    11786, 185352, 245127, 12482, 211197, 9204, 45799, 32783, 9218, 35255, 110015, 9732, 33612,
    25875, 93072, 152139, 93142, 53933, 97323, 214395, 138681, 152333, 12445, 146527, 91717,
    152622, 79479, 111219, 112042, 186209, 310564, 170914, 270149, 305642, 324665, 253003, 291226,
    327028, 57871, 68436, 210353, 235944, 270680, 325068]
private theorem eq8 : m4 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [8122, 8108, 69951, 154043, 8195, 118149, 192619, 74688, 168015, 35586, 141152, 38711, 32257,
    76701, 51779, 31728, 92330, 20472, 27439, 8359, 59172, 35220, 32387, 95821, 211197, 228180,
    70460, 8460, 266590, 48330, 51878, 76728, 49476, 59157, 8525, 178930, 104444, 59528, 248627,
    33471, 263656, 52895, 108743, 74793, 150861, 184921, 25807, 150832, 100244, 208108, 47626,
    36658, 59537, 32783, 30000, 25961, 104535, 145602, 1065, 283136, 91158, 9204, 178991, 45799,
    110015, 74852, 91347, 91489, 25973, 28864, 168055, 59875, 107505, 122041, 85406, 35668,
    242097, 96181, 9675, 52584, 1183, 219279, 9982, 1094, 166525, 70496, 35303, 130551, 246349,
    32835, 48024, 79316, 52405, 163320, 184467, 29431, 77819, 145528, 9008, 102396, 48752, 156741,
    145822, 166190, 184164, 110295, 21219, 8954, 145692, 154599, 145582, 52148, 33593, 248347,
    40418, 10416, 53466, 11786, 214095, 80596, 60628, 96164, 71977, 46404, 110276, 1044, 198715,
    144460, 166085, 122323, 9732, 85836, 246233, 118276, 163388, 40184, 23106, 107550, 184456,
    46114, 100798, 22554, 234971, 212620, 224621, 219676, 277346, 109547, 37435, 297986, 37008,
    37440, 105187, 152289, 179150, 280439, 186095, 208317, 295220, 97465, 72971, 12482, 4404,
    186125, 263711, 166122, 146527, 61815, 4423, 63556, 96858, 49096, 55610, 190630, 50337,
    132044, 54232, 231005, 166573, 102885, 30270, 75442, 32027, 29689, 55887, 240571, 111402,
    71533, 35341, 62096, 55898, 53736, 180996, 117007, 269297, 112223, 137009, 230482, 180961,
    54879, 54893, 93142, 105086, 48883, 62220, 237807, 3856, 63221, 193334, 97323, 79984, 62338,
    77309, 121764, 225032, 50877, 152379, 199332, 168429, 229471, 193272, 124790, 169421, 79727,
    252748, 35732, 315217, 263487, 305086, 104916, 97627, 294133, 199732, 241273, 4432, 218560,
    11570, 4505, 286278, 55523, 208619, 51072, 63655, 138893, 14032, 13722, 152721, 83974, 124125,
    83387, 186148, 87417, 242293, 254127, 269443, 284302, 312396, 296505, 259331, 239581, 309310,
    42020, 301692, 189992, 205236, 186366, 241471, 200397, 132703, 235223, 301698, 191776, 233104,
    95677, 88063, 91957, 5908, 317557, 233269, 5959, 300428, 292213, 269990, 327050, 238680,
    170807, 228621, 168246, 170914, 243035, 224014, 279158, 299971, 89292, 205525, 78706, 231231,
    327060, 315521, 187540, 187594, 234024, 315060, 68084, 277238, 74027, 17129, 315570, 302667,
    264830, 256412, 161789, 143445, 212419, 293651, 81667, 190281, 36089, 68436, 114900, 134710,
    149924, 210353, 117881, 299198, 239772, 299546, 284106, 68955, 267779, 227430, 213834, 327087,
    265030, 310372, 107018, 101466, 307654, 216138, 107113, 315662, 207650, 178751, 150572,
    298999, 293980, 315687, 256009, 35077, 203100, 58833, 128218, 273741]
private theorem eq9 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [25269, 28302, 47159, 198472, 47101, 51589, 323, 49813, 47608, 76673, 28372, 70078, 55, 230879,
    107452, 28394, 307, 35660, 79626, 28507, 282, 476, 20438, 59427, 28518, 47205, 82252, 8297,
    74647, 8743, 217974, 8262, 20385, 9392, 180790, 39934, 224057, 49905, 59406, 35626, 9861,
    10097, 229512, 72635, 104141, 36458, 222330, 47416, 59620, 21407, 45974, 85589, 52878, 77130,
    131072, 122300, 206616, 50982, 175429, 61430, 48776, 37288, 228903, 224689, 25496, 70403,
    33271, 8436, 993, 198697, 213351, 244790, 151137, 49527, 82947, 218192, 123111, 145622, 71701,
    797, 240124, 27521, 60743, 94201, 35683, 102771, 184501, 72654, 163580, 117024, 168872,
    112009, 152697, 27457, 217503, 32729, 237440, 75842, 85193, 9943, 47221, 1152, 1572, 46213,
    163245, 277492, 256879, 28654, 166615, 259311, 171880, 208050, 110804, 11216, 147019, 100778,
    93470, 53814, 216364, 12267, 63364, 40823, 40306, 116679, 224864, 246140, 211955, 154196,
    5166, 56090, 317851, 316069, 319792, 42274, 159616, 34580, 166014, 113949, 315339, 323258,
    137732, 234039, 277199, 303509, 293646, 255618, 74080, 7898, 215739, 313899, 251515, 38619,
    234623, 230222, 150202, 19630, 19684, 304228, 173445, 295878, 150651, 239349, 107425]
private theorem eq10 : m9 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [20084, 51544, 25269, 47101, 27324, 198472, 25426, 35552, 51589, 28372, 51646, 70078, 28394,
    75899, 79626, 70160, 59427, 307, 115929, 104133, 20385, 8743, 224057, 282, 75842, 245795,
    45974, 8262, 32729, 49905, 25875, 203282, 9861, 100312, 231292, 224074, 8436, 92398, 85589,
    131072, 48419, 182013, 29023, 217697, 59406, 100726, 21663, 49527, 82946, 123111, 1572,
    277492, 181676, 124591, 124601, 39920, 26560, 184501, 236584, 163580, 63920, 168864, 152697,
    224689, 70096, 217503, 94511, 9943, 145365, 222676, 145622, 52878, 77130, 166615, 60937,
    168296, 61430, 245550, 110798, 46105, 228903, 229329, 224460, 121511, 217526, 86447, 184186,
    23466, 48146, 72222, 211955, 231505, 22861, 63537, 101017, 152628, 77790, 4620, 14050, 55701,
    317851, 316069, 81332, 319792, 179421, 249342, 259354, 274664, 327099, 319314, 215704, 120170,
    296376, 234714, 19684, 295879, 180235, 69789, 239349]
private theorem eq11 : m9 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [240043, 25269, 28302, 58947, 47608, 49813, 25426, 92352, 76673, 51693, 206549, 49469, 8389,
    35660, 107452, 70078, 224099, 8156, 55, 69985, 150799, 28518, 468, 28372, 213633, 59207,
    28507, 79585, 35626, 33296, 70902, 51589, 9316, 47416, 151137, 45974, 9861, 180790, 72635,
    32729, 70403, 33271, 59222, 224074, 52358, 151224, 1572, 252123, 222391, 305210, 175429,
    32706, 36458, 8436, 85193, 222330, 993, 35255, 49527, 145622, 28580, 28895, 77130, 163308,
    797, 25875, 76159, 82961, 277492, 131072, 122300, 93063, 181505, 102771, 259311, 232025,
    291325, 168296, 163580, 117024, 13482, 152697, 217503, 60104, 1114, 244790, 60116, 100596,
    154827, 28749, 168041, 71117, 256879, 38786, 35683, 302956, 171880, 246093, 110804, 22479,
    224553, 274115, 163547, 224460, 95346, 93470, 75503, 79981, 29822, 124744, 124917, 12267,
    181031, 214395, 26853, 51229, 152333, 50258, 116679, 224864, 12445, 244044, 93773, 33012,
    111952, 121823, 103052, 29920, 55442, 208233, 11597, 112042, 5166, 81248, 186209, 81332,
    217338, 42274, 214931, 166012, 294672, 315339, 134111, 296695, 49198, 324665, 17275, 255444,
    171088, 7898, 295678, 260936, 19630, 19684]
private theorem eq12 : m9 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20084, 51544, 25269, 28302, 58947, 47101, 25426, 49813, 79, 277980, 51646, 31819, 79626,
    115864, 8156, 48487, 245795, 55, 25496, 307, 25875, 32729, 20385, 21441, 228874, 224074,
    213633, 52928, 151224, 85589, 71117, 231292, 72635, 179074, 8389, 217503, 32706, 52358,
    100726, 21663, 70902, 9143, 28580, 277492, 252123, 102771, 124601, 222391, 175429, 236584,
    22479, 163580, 184186, 230944, 63920, 231505, 249734, 60104, 92398, 993, 224154, 1114, 145365,
    151137, 92810, 60116, 103075, 168347, 100596, 181676, 91373, 296484, 60937, 259311, 171882,
    10097, 100639, 208050, 246093, 110732, 168296, 224553, 274115, 224460, 54850, 29384, 48146,
    12267, 26853, 143093, 244044, 62743, 248406, 147308, 93809, 152628, 260746, 81332, 217338,
    186574, 259354, 133140, 166012, 324665, 211607, 244263, 255444, 17582, 327099, 7898, 319314,
    295678, 260936, 90274, 252048, 19630, 189694, 325069, 150651]
private theorem eq13 : m9 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [20084, 51544, 94143, 25241, 35586, 32257, 74688, 138011, 8205, 154043, 168015, 118151, 91143,
    51646, 47587, 32868, 47104, 76701, 228180, 115929, 509, 51878, 217503, 25496, 27439, 20633,
    307, 76710, 150902, 49476, 211197, 108568, 92330, 20385, 59174, 59269, 8857, 8803, 59466,
    52104, 150861, 168669, 51955, 79626, 269036, 8436, 93018, 168695, 244568, 39484, 108743,
    168644, 248627, 150832, 60223, 282531, 222676, 181676, 28828, 100312, 108791, 9276, 228868,
    150979, 36658, 231292, 102363, 123111, 9143, 38900, 198749, 192704, 82946, 151186, 228310,
    9943, 92398, 116334, 52750, 116090, 1234, 118969, 110015, 1648, 70467, 31915, 53129, 103075,
    95267, 52665, 48589, 77154, 283136, 9452, 138206, 21663, 145365, 45922, 48061, 165490, 45946,
    85589, 102674, 47741, 993, 70782, 25975, 76959, 38801, 163271, 28864, 145692, 60005, 9094,
    104216, 26440, 74893, 137182, 167294, 124601, 53447, 249403, 40128, 229275, 107550, 146938,
    107594, 240233, 26700, 35341, 62096, 276726, 97283, 103350, 97323, 280386, 71604, 50308,
    79735, 71646, 83928, 1183, 91204, 214176, 124591, 83395, 142866, 94201, 138477, 248347,
    296484, 96093, 60937, 242097, 197563, 222735, 27608, 221712, 10323, 131808, 277439, 281599,
    29196, 254035, 77096, 136077, 166163, 83153, 71269, 206036, 95733, 172232, 146856, 191056,
    53466, 2257, 2315, 138350, 156752, 118276, 40112, 259148, 53543, 246339, 236584, 163388,
    223388, 110798, 110916, 23106, 120499, 231005, 48816, 119803, 110955, 147019, 54654, 184456,
    104695, 228903, 111320, 46114, 121507, 214315, 84987, 280467, 71496, 13117, 163580, 71533,
    185182, 118752, 184186, 13786, 269297, 230944, 13170, 48146, 3910, 208546, 151607, 117245,
    211275, 224806, 163711, 4134, 206377, 107686, 35732, 80023, 80794, 120793, 11529, 76063,
    147308, 12763, 241273, 63556, 49096, 179202, 12836, 30598, 55610, 224677, 54208, 138883,
    260746, 239459, 199408, 14050, 96925, 55715, 131783, 26293, 1044, 39562, 21423, 101759, 61190,
    185726, 10097, 100639, 141348, 10945, 208027, 77455, 22995, 191301, 297681, 122079, 121431,
    92765, 129721, 204728, 94613, 3441, 157645, 32835, 47772, 241357, 26242, 10736, 13055, 224460,
    95328, 29689, 185857, 204795, 158512, 100835, 144220, 212620, 157996, 193334, 189813, 112331,
    144681, 144121, 158380, 123221, 83725, 191280, 248844, 29897, 36003, 81142, 30560, 80000,
    13999, 46417, 136354, 228434, 40347, 71158, 154146, 194383, 249853, 96858, 4434, 62871, 26256,
    207022, 252517, 95391, 32419, 55595, 180309, 2991, 119283, 22929, 14032, 13722, 63007, 13773,
    124125, 61842, 37182, 4825, 11684, 146760, 93572, 294004, 146093, 39920, 96136, 142690,
    219637, 55912, 214328, 37527, 192868, 193362, 37561, 217958, 40748, 199292, 54076, 112344,
    137358, 163985, 32544, 63920, 237003, 208367, 218560, 246320, 141435, 190779, 13680, 55701,
    231529, 297741, 289900, 237287, 181047, 303007, 273497, 242293, 132180, 208706, 181083,
    307841, 141760, 125107, 87550, 246448, 176103, 105919, 280588, 274410, 249323, 166884, 64960,
    105975, 98314, 176186, 302678, 206845, 311672, 219188, 159692, 196556, 148231, 98682, 266919,
    233104, 155544, 169992, 142964, 106388, 65792, 95667, 46590, 166318, 259354, 182600, 94804,
    133049, 133082, 139721, 160094, 204241, 203760, 249648, 291038, 242618, 274191, 244937,
    289275, 287765, 310487, 228497, 283681, 73590, 191013, 66413, 220227, 265428, 320847, 43171,
    113131, 317391, 304641, 125968, 229846, 32625, 316190, 6483, 235380, 200966]
private theorem eq14c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [88597, 315844, 229887, 287828, 259867, 66679, 239972, 265716, 215253, 279726, 327106, 240910,
    315309, 238504, 16277, 267278, 67255, 126417, 113520, 308213, 226453, 149097, 303988, 285596,
    251988, 78671, 304020, 273808, 133837, 293503, 126497, 56946, 226594, 255040, 73766, 182754,
    238657, 250993, 269990, 327050, 238680, 113843, 290015, 195388, 170807, 236406, 67634, 228621,
    177463, 168620, 57065, 195576, 293517, 114223, 161588, 89588, 211607, 285079, 263639, 177736,
    243336, 256412, 161789, 288370, 259252, 134560, 17582, 164949, 141003, 263123, 243435, 327099,
    293651, 202069, 221112, 189638, 252348, 127174, 324586, 79786, 319730, 321800, 28232, 277957,
    327126, 171120, 266195, 301627, 235671, 84673, 326421, 190962, 302166, 260389, 31381, 117881,
    252248, 297362, 104353, 101885, 210389, 58233, 278851, 162068, 278877, 79803, 183980, 162091,
    109521, 68722, 162129, 299198, 315902, 183990, 211684, 171403, 180023, 118879, 184285, 134885,
    90669, 44924, 58564, 282368, 300205, 272100, 178231, 18803, 241545, 210693, 156128, 136943,
    106930, 134931, 327141, 230646, 118887, 106990, 216799, 46868, 294849, 202740, 134994, 69225,
    196106, 202942, 196226, 298838, 221466, 150322, 74331, 272195, 309055, 150399, 46928, 244739,
    285795, 162835, 153808, 127932, 288194, 189680, 127973, 251807, 207658, 101619, 203047,
    315928, 213328, 241678, 315687, 322282, 216214, 315950, 69810, 115734, 290502, 271045, 100174,
    183629]
private theorem eq14c450 : m14c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [8094]
private theorem eq15 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [8094]
private theorem eq16 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [35097, 203134, 8122, 28284, 25426, 27324, 79, 58947, 277980, 35552, 141152, 69951, 8156,
    234886, 25807, 192619, 184048, 231882, 36349, 115864, 118597, 8359, 35220, 20472, 51779,
    245795, 587, 59537, 35872, 150913, 70096, 33471, 184921, 93358, 137044, 50831, 107505, 224074,
    92810, 25875, 91373, 70519, 94600, 178945, 276694, 118190, 8525, 144460, 102727, 166085,
    31716, 168347, 21441, 45799, 32783, 249172, 48507, 39845, 52928, 52756, 29111, 102396, 151886,
    207905, 100726, 39504, 71005, 181981, 22962, 35303, 136242, 246233, 169270, 152083, 163809,
    10650, 197097, 96989, 240571, 237075, 199765, 152628, 203328, 74852, 52416, 240176, 100596,
    122323, 239908, 91247, 189210, 137838, 156741, 53529, 152073, 214095, 51351, 61547, 179074,
    53633, 157871, 38995, 10684, 79397, 34065, 71977, 184164, 208458, 172434, 111413, 53736,
    142276, 224781, 62743, 166130, 172618, 48182, 208347, 199732, 32099, 47816, 63655, 152721,
    54232, 110356, 104600, 96181, 92719, 8954, 9008, 102743, 171882, 181911, 243993, 199066,
    40192, 54515, 75407, 155271, 253482, 229329, 75442, 62072, 11341, 29316, 94674, 11974, 116532,
    224579, 180996, 117007, 86447, 216434, 224656, 86986, 13326, 191377, 78134, 4107, 124790,
    12531, 224925, 79727, 263487, 158803, 231505, 105404, 93809, 13661, 4559, 130892, 231345,
    190630, 103546, 13759, 83955, 135498, 186148, 218279, 315767, 272451, 105629, 269443, 219182,
    78399, 81332, 249523, 223168, 245504, 182563, 132915, 36270, 109725, 240288, 88063, 233269,
    304749, 170914, 134309, 188739, 140875, 187594, 244263, 277248, 285104, 174508, 297341,
    263600, 261347, 212419, 264860, 155984, 315133, 270427, 190281, 319314, 260936, 195880,
    270468, 149924, 17952, 296376, 301497, 216770, 68645, 31438, 210414, 165101, 92199, 313413,
    315909, 275681, 174687, 19653, 228805, 298999, 315988, 58833, 323721, 19959, 228839, 33180]
private theorem eq17 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [8094]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [8094]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [92288, 20127, 8108, 25269, 47101, 29102, 184943, 229199, 31819, 45742, 8743, 230848, 297,
    49939, 70902, 228170, 75899, 55, 35196, 36368, 253912, 145602, 77819, 35255, 285096, 31728,
    218100, 52358, 25961, 180762, 1222, 144600, 74713, 47398, 118212, 151224, 82856, 52774,
    313921, 130551, 32027, 116725, 71630, 91158, 59157, 8430, 110295, 21219, 52405, 163320,
    198715, 29431, 213633, 203353, 8985, 28580, 76852, 230702, 145582, 145359, 71117, 214259,
    35683, 40418, 259311, 77994, 154923, 116873, 120488, 263770, 26224, 240240, 105187, 284806,
    143093, 245458, 249832, 146527, 63537, 146575, 14023, 225387, 64749, 184685, 214929, 215361,
    137878, 121216, 268246, 214017, 234714, 101640, 256009]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [31653, 92288, 74542, 20127, 184395, 20372, 31819, 229199, 55, 168017, 184943, 29102, 59427,
    28402, 59157, 70160, 253912, 218100, 198702, 207123, 36368, 92429, 131072, 75899, 31728,
    212489, 184093, 283216, 31954, 47256, 75180, 23072, 249734, 31804, 48456, 85446, 151224,
    157680, 144600, 130551, 206056, 71628, 146576, 5073, 152677, 110295, 154779, 29431, 213633,
    25961, 82856, 198657, 145582, 91384, 166617, 237582, 216303, 40418, 3257, 232030, 10450,
    26224, 107768, 23389, 13197, 199076, 81027, 284806, 143093, 146527, 116725, 120862, 139156,
    302288, 166260, 249342, 313991, 73470, 184900, 290436, 114474, 247379, 255545, 243418, 155975,
    142121, 44733, 114881, 121216]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [35097, 31653, 20127, 74542, 92288, 25436, 115853, 55, 27324, 79, 8156, 33410, 277980, 203173,
    141152, 35552, 69951, 192671, 36349, 184395, 58947, 51779, 20288, 224074, 212489, 75899,
    28402, 8525, 115864, 116004, 31819, 224040, 229199, 25807, 70096, 59054, 70160, 29102, 36368,
    95893, 20600, 33471, 59427, 276694, 206324, 294343, 185614, 206982, 36416, 92429, 52385,
    92810, 39845, 82422, 168347, 207123, 118597, 184093, 116073, 283216, 71117, 75922, 151886,
    100726, 48507, 76001, 52493, 131123, 71005, 166617, 237582, 91247, 74773, 222709, 129151,
    40536, 23072, 51478, 54515, 203586, 47816, 1405, 31804, 52928, 120075, 39610, 85446, 100596,
    39504, 157680, 91384, 72470, 216303, 144600, 171882, 232030, 53529, 53606, 54589, 11367,
    199076, 224656, 117200, 13326, 199279, 280495, 218002, 116725, 55512, 147702, 78253, 32099,
    71628, 146576, 5073, 152677, 218262, 41161, 154779, 120279, 203328, 27407, 116798, 76017,
    8954, 82856, 198657, 122323, 29111, 60710, 39962, 224524, 10290, 155106, 206013, 189876,
    172172, 3257, 169521, 145798, 243993, 10450, 169270, 85666, 61547, 21934, 41632, 26224, 10684,
    131462, 79397, 154071, 222403, 274113, 11917, 94660, 111406, 11974, 23389, 103171, 137949,
    212153, 224579, 117007, 13197, 192892, 219689, 260420, 62338, 13363, 243930, 4974, 155315,
    34361, 283235, 139036, 62743, 169459, 158803, 163770, 4559, 130892, 120862, 72374, 103546,
    56093, 129186, 186150, 23767, 139156, 269443, 219182, 249342, 132720, 223168, 164415, 132915,
    15143, 240288, 73470, 184900, 182708, 290436, 123271, 304749, 182777, 322536, 161725, 188772,
    294213, 297341, 255545, 237257, 243418, 155975, 142121, 190281, 44733, 114881, 215704, 294415,
    270468, 121216, 311237, 288763, 227523, 308107, 297903, 128033, 298999, 271763, 150633,
    123705, 253809, 323721, 192604]
private theorem eq22 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [8094]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [8094]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [28284, 168017, 20372, 234886, 39183, 118190, 184943, 115875, 8359, 144460, 253912, 35872,
    178945, 70213, 198702, 31716, 25875, 50831, 189038, 279994, 70126, 79847, 218100, 249734,
    91482, 102396, 124612, 216434, 143093, 48552, 48456, 151216, 52330, 239908, 2190, 137838,
    10650, 231334, 23253, 107768, 53736, 116640, 276542, 62330, 179321, 4149, 284806, 208238,
    63645, 63655, 83955, 23749, 272451, 105629, 302288, 313991, 88063, 155984, 68487, 234468,
    183320, 101379]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [154022, 25468, 20372, 82760, 39183, 115875, 35144, 20232, 51626, 50831, 192619, 28474, 48456,
    91482, 70652, 181862, 576, 129101, 198702, 157554, 116304, 70796, 178945, 279994, 124612,
    93729, 235612, 70126, 20505, 48552, 52416, 151216, 45974, 1611, 26102, 189038, 248669, 198818,
    2190, 46034, 109578, 231334, 230281, 235061, 206538, 62330, 284806, 246291, 175582, 208238,
    22891, 4588, 11637, 23749, 272451, 132407, 302288, 223148, 313991, 308553, 258934, 113927,
    270377, 90138, 68487, 286950, 234424, 99473, 183320, 244710]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [25269, 8122, 69907, 94143, 58947, 55, 141152, 101, 33414, 228170, 92352, 51569, 234886, 228180,
    59207, 49455, 266576, 206549, 35913, 297, 27435, 203207, 8359, 31728, 8389, 150799, 32729,
    8422, 269, 217461, 76728, 59222, 47587, 32706, 48487, 59172, 70460, 116000, 142809, 293038,
    25920, 157515, 109927, 565, 115962, 8861, 173667, 80373, 92372, 82841, 193437, 163121, 685,
    74793, 145272, 245795, 20600, 47398, 25961, 245081, 288316, 59485, 70902, 53129, 184467,
    154790, 100418, 122323, 116807, 178983, 52358, 145610, 1126, 35626, 151137, 29431, 93367,
    249172, 118212, 110356, 102363, 9143, 95266, 224136, 21219, 9316, 116352, 52303, 180616,
    75102, 118304, 70496, 181505, 77819, 52665, 102741, 110131, 277688, 180790, 110347, 206353,
    35196, 228874, 48726, 1025, 102727, 60116, 212091, 1065, 70826, 28864, 230702, 818, 82942,
    95211, 60182, 310098, 877, 277492, 33693, 145453, 9090, 168041, 157618, 168055, 59875, 82961,
    60411, 1222, 9861, 122300, 993, 143024, 271068, 102396, 25875, 100382, 85554, 185685, 71117,
    1094, 101695, 45922, 27407, 52774, 110190, 173689, 93328, 120279, 252123, 84918, 22972, 35303,
    40418, 102771, 54401, 118276, 253482, 10721, 10779, 318439, 184164, 278007, 166573, 96327,
    224154, 1114, 155098, 157698, 274204, 124034, 204144, 129957, 95533, 61938, 188307, 110897,
    276706, 80596, 259582, 157820, 154705, 194243, 75407, 224252, 232124, 131442, 189950, 10674,
    152167, 10767, 36898, 230927, 116197, 206706, 83399, 35683, 131266, 107576, 259311, 216316,
    75255, 197563, 53201, 155175, 61300, 151435, 222208, 50065, 3391, 54398, 189202, 63050, 72635,
    163823, 10508, 151538, 212561, 54556, 26687, 180438, 157871, 45916, 199018, 158222, 163527,
    23359, 179271, 182273, 163600, 245127, 245446, 224611, 219676, 82023, 248354, 53933, 122639,
    63854, 40699, 158481, 91401, 3212, 171880, 21771, 51190, 11049, 163493, 154923, 96136, 53604,
    22479, 196361, 23306, 274115, 230254, 102885, 75442, 96994, 294575, 54688, 138023, 55898,
    53736, 234971, 3585, 117075, 217538, 175471, 136126, 79981, 208515, 3754, 4886, 123194, 32055,
    3804, 263456, 49619, 40640, 105187, 239431, 189966, 62338, 290742, 261655, 236095, 4025,
    111654, 96634, 13482, 138978, 41442, 77706, 211298, 193515, 179032, 144555, 91702, 154764,
    61815, 55442, 62871, 63594, 55523, 111219, 79735, 241639, 47816, 55610, 190630, 280403,
    214259, 128327, 294004, 77455, 110589, 180256, 154889, 122079, 3336, 168959, 166163, 248789,
    136754, 119162, 96989, 157943, 116993, 112203, 157996, 217326, 303771, 2570, 244002, 163657,
    2643, 237807, 97323, 80923, 181031, 131889, 182196, 103423, 118777, 78155, 26853, 204887,
    51229, 12413, 50877, 152379, 117347, 5027, 147182, 12445, 282772, 229469, 13531, 172582,
    284806, 158793, 174941, 228435, 246147, 223463, 62828, 156518, 292565, 111917, 112514, 146527,
    145891, 172628, 12707, 208367, 12739, 96825, 49096, 13661, 55546, 208619, 12852, 102188,
    63651, 132044, 208635, 72374, 23699, 208664, 323980, 122057, 124125, 4757, 124188, 142866,
    25900, 230262, 138621, 54850, 199621, 2661, 2682, 204699, 107682, 121764, 96567, 147122,
    77683, 23609, 163722, 185416, 111836, 266750, 37676, 244044, 266297, 199707, 76063, 97659,
    12773, 96858, 2963, 112042, 218262, 135498, 129196, 261709, 283361, 311495, 291428, 319773,
    282557, 139190, 164096, 315233, 290358, 327166, 221820, 269429, 186226, 284626, 261786, 82109,
    271311, 14234, 105729, 92891, 287151, 242373]
private theorem eq27c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [188551, 301692, 257820, 327183, 290824, 269515, 166856, 34502, 327199, 254222, 42123, 219914,
    14598, 176099, 319503, 64756, 302288, 249523, 186417, 98231, 292904, 193552, 190047, 321216,
    65074, 274498, 132668, 299306, 318160, 65156, 148049, 274531, 276403, 282653, 159661, 264170,
    220113, 258833, 311748, 301241, 148245, 155544, 320971, 144778, 157094, 164471, 5908, 148420,
    317557, 88120, 66094, 292002, 15357, 310708, 112781, 250313, 259728, 303118, 214049, 242772,
    125732, 242801, 305012, 251972, 325349, 160405, 310297, 122243, 142470, 307549, 181285,
    280802, 302360, 43241, 320527, 66571, 274814, 324915, 113158, 313521, 66679, 113174, 239972,
    84417, 265716, 304665, 244156, 193047, 56747, 121009, 315309, 34682, 312975, 160783, 257139,
    286330, 56822, 117625, 16395, 67300, 267345, 288862, 279246, 160916, 149164, 7159, 315483,
    308225, 195353, 272940, 190149, 291503, 16488, 306364, 305529, 304749, 173177, 165984, 318486,
    170876, 113949, 294672, 170969, 284479, 144024, 279158, 89267, 195467, 137705, 134135, 188703,
    325328, 260067, 114117, 295408, 226885, 114181, 187535, 57538, 255174, 314279, 7483, 324665,
    302471, 258360, 187594, 297299, 183042, 255291, 253003, 68080, 201795, 7749, 195707, 251243,
    187701, 315592, 17275, 7832, 296605, 68196, 188772, 285688, 173553, 301072, 327006, 157311,
    268586, 90078, 90081, 212039, 327103, 263554, 293651, 279904, 171081, 271831, 190281, 295678,
    174571, 78784, 277957, 260936, 266270, 117846, 120170, 268969, 114952, 177974, 270521, 235944,
    82387, 92961, 288486, 305763, 127318, 118856, 165076, 310827, 301497, 297407, 306524, 307351,
    213256, 115178, 315902, 253489, 306543, 178074, 296815, 165141, 297814, 18439, 239055, 165247,
    189119, 106829, 217876, 247529, 289750, 213834, 58532, 193656, 262964, 202654, 300205, 327141,
    69158, 255876, 34936, 320395, 222120, 18926, 255899, 227575, 31567, 322254, 306166, 202763,
    127694, 210727, 69227, 196106, 19052, 276473, 307533, 115423, 27194, 316452, 253150, 251604,
    221441, 216138, 302538, 252440, 107117, 217913, 216187, 115562, 308470, 316383, 323931,
    268246, 178643, 309087, 214017, 32193, 315748, 267923, 35054, 19630, 292720, 196865, 221500,
    107305, 207650, 165368, 173645, 325068, 275701, 162913, 118072, 327201, 323428, 312161,
    150651, 91075, 150721, 47042, 69810, 150738, 319706, 211122, 206973, 273741, 298383]
private theorem eq27c450 : m27c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [204280, 38, 28302, 203134, 8108, 20163, 49813, 129782, 32257, 27335, 123592, 47155, 118149,
    51589, 38711, 35121, 45726, 107452, 32658, 172, 25807, 51693, 79221, 31750, 228202, 142192,
    198481, 74713, 95821, 28507, 150902, 59157, 45734, 91158, 47187, 51879, 244575, 51955, 207936,
    280363, 95803, 141204, 32320, 204529, 27352, 38755, 100244, 222330, 32387, 468, 108577,
    218191, 244790, 48378, 45746, 33296, 212071, 102606, 47416, 240176, 222637, 189033, 110333,
    9588, 288254, 47717, 246005, 308138, 60198, 52305, 28922, 294275, 198715, 91489, 120434,
    237480, 52148, 972, 110295, 59834, 21562, 154827, 9198, 230412, 154599, 219279, 33612, 116104,
    257654, 71208, 203328, 9675, 116229, 198805, 1632, 1667, 221580, 157615, 145582, 168801,
    144633, 191208, 131479, 10266, 93124, 60104, 245993, 9218, 93358, 3090, 30000, 20838, 151224,
    85582, 76959, 204135, 230391, 248347, 190611, 302956, 231995, 229482, 85717, 211334, 146858,
    77994, 232025, 10416, 71858, 305210, 246093, 235739, 146131, 110804, 166190, 180782, 54637,
    54657, 111331, 163547, 116957, 179249, 82504, 100798, 224579, 237090, 117024, 136817, 230482,
    62220, 240822, 124380, 235085, 224864, 46404, 152459, 107729, 219502, 142845, 52584, 1689,
    1596, 28895, 120624, 29107, 168829, 207161, 207360, 50155, 71771, 131290, 1762, 235712, 86824,
    146779, 252220, 157899, 146077, 53317, 232012, 41206, 265513, 207389, 95739, 169521, 122511,
    61396, 156741, 116891, 123626, 189920, 77268, 152149, 123639, 191243, 284260, 47383, 240248,
    38837, 100571, 122541, 278019, 141515, 231455, 216427, 36952, 55887, 248808, 214237, 224607,
    117065, 265401, 75503, 112246, 72737, 277346, 29822, 158335, 3856, 37491, 96495, 216432,
    124917, 192869, 103343, 147065, 229420, 241952, 93734, 124423, 111595, 30481, 23519, 191282,
    214395, 51386, 62441, 179321, 23553, 50999, 193842, 50258, 72875, 237536, 116679, 102123,
    97415, 12462, 218716, 244822, 301850, 108011, 186125, 193272, 237711, 77323, 77331, 302980,
    164157, 159048, 186276, 159244, 222476, 34524, 132412, 225436, 214835, 322417, 327231, 166941,
    310564, 42274, 299318, 42312, 65187, 310690, 84229, 135512, 139791, 308707, 119342, 269793,
    56493, 209493, 15708, 200932, 43349, 43379, 264333, 135619, 288810, 315319, 126630, 251107,
    57023, 170914, 114020, 299971, 218031, 89799, 265244, 264608, 140915, 134495, 299787, 185257,
    269213, 18074, 321145, 212258, 212956, 282284, 214075, 299546, 311224, 270680, 231146, 296629,
    320672, 178419, 216826, 167961, 268133, 256263]
private theorem eq28 : m27 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [47080, 27232, 32209, 20322, 323, 213921, 131, 138011, 203143, 51716, 28313, 25316, 120427,
    118597, 76939, 33271, 35660, 85161, 92531, 8156, 59106, 229174, 100721, 49527, 212514, 95726,
    60048, 9452, 224057, 27457, 85134, 151130, 39673, 52374, 163320, 9540, 143746, 116045, 218689,
    13163, 179150, 49939, 217503, 8559, 240923, 121694, 25691, 52416, 52756, 52338, 82252, 1572,
    163308, 10914, 141347, 2046, 216329, 48752, 72654, 103128, 85972, 123172, 95356, 268347,
    142276, 184189, 2482, 303777, 102945, 123677, 129728, 220001, 299693, 139849, 88528, 267398,
    255328, 134506, 177639, 161994, 18189, 293769]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [27232, 32209, 224027, 69951, 213921, 28284, 35586, 118597, 138011, 33271, 118190, 76939,
    104444, 95726, 8156, 91143, 51779, 59106, 35660, 49506, 228249, 9452, 217503, 100721, 49527,
    143746, 45974, 77130, 60048, 8559, 151130, 39673, 110015, 92719, 1572, 76852, 30270, 144221,
    13163, 179150, 12482, 49939, 144460, 52416, 52756, 167172, 2046, 74934, 222391, 48752, 185352,
    38995, 208265, 175286, 85972, 272392, 123172, 163580, 142276, 37008, 97262, 142720, 219689,
    81130, 129728, 221876, 220001, 42252, 139849, 66552, 209856, 281024, 161994, 115110, 18189,
    293769]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [47080, 27232, 32209, 228145, 20322, 25779, 75791, 211137, 51716, 136948, 120427, 25316, 33271,
    131, 118596, 118190, 59106, 8297, 229174, 100721, 228249, 116045, 247, 35652, 95826, 39673,
    9540, 21366, 175286, 239384, 31682, 85134, 20652, 8558, 9205, 151130, 154779, 60020, 1405,
    92531, 144460, 49527, 25689, 59931, 83424, 72433, 218689, 10914, 286541, 248252, 216329,
    116969, 272392, 95356, 142276, 184189, 183721, 142720, 93703, 101732, 55260, 26844, 4170,
    123677, 26910, 61753, 175722, 104304, 220001, 300782, 89457, 255328, 134506, 177639, 161994,
    293769, 213513]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [39162, 228145, 25436, 69951, 75791, 131, 104449, 25779, 8156, 118597, 118190, 136948, 36368,
    95826, 120427, 224074, 8559, 59106, 236045, 198512, 39484, 228249, 211137, 192689, 1405,
    21366, 47284, 193259, 180369, 12482, 36408, 154779, 92531, 213633, 110015, 207310, 143746,
    59931, 53018, 168296, 239384, 20652, 60020, 21105, 25689, 52416, 218689, 171955, 27778,
    261573, 291325, 165853, 208165, 175286, 71977, 23253, 30270, 163832, 272392, 123172, 214446,
    62178, 219689, 55260, 175558, 111730, 61753, 175722, 220001, 302370, 300782, 89457, 300917,
    137733, 134506, 19279, 180128, 19348, 223370]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [28302, 8108, 203134, 25426, 35105, 39162, 69951, 228145, 28284, 8156, 35510, 8195, 32257,
    168015, 51779, 118149, 35586, 118597, 45726, 109822, 49469, 74713, 219207, 214117, 75898,
    91158, 59157, 192628, 36368, 118190, 25807, 51955, 31819, 27352, 85211, 280363, 91135, 8559,
    74852, 82829, 100244, 224074, 198512, 212071, 110295, 203328, 59106, 82887, 48507, 35255,
    213633, 228249, 35668, 60104, 145582, 52405, 110015, 76959, 76159, 60198, 79305, 8954, 1689,
    91489, 193259, 9609, 9276, 150979, 154599, 283136, 107505, 308138, 221545, 165458, 52148,
    276694, 33665, 468, 93358, 208108, 207310, 151224, 85582, 70652, 143788, 22995, 274242,
    147539, 30270, 32027, 163580, 35341, 71208, 30000, 20838, 171940, 25973, 28580, 180762,
    180369, 144600, 248347, 53147, 95733, 130551, 10416, 206056, 291325, 53466, 156741, 116873,
    168296, 166190, 48024, 71977, 23253, 46114, 116532, 124790, 152628, 8460, 45799, 104600,
    143746, 92719, 29107, 80572, 207161, 296484, 96344, 93572, 10323, 75288, 53317, 71828, 146858,
    235739, 123910, 154942, 179084, 48841, 10650, 146261, 224553, 122541, 123172, 55887, 224579,
    142276, 214446, 230482, 277346, 204819, 55225, 93734, 62441, 54076, 179321, 12482, 4404,
    193272, 77331, 263211, 62714, 13560, 33944, 147256, 61778, 121823, 248406, 231505, 71181,
    116725, 259635, 93809, 286278, 14023, 12905, 146677, 46521, 54232, 37182, 60020, 52416,
    151785, 178945, 46026, 230463, 110522, 37243, 261506, 189920, 237529, 30197, 154102, 240240,
    163832, 231455, 272392, 29316, 172434, 229569, 184186, 112246, 63769, 62220, 240822, 124348,
    105126, 216434, 3902, 219689, 204873, 214395, 78134, 224806, 259610, 29897, 23553, 175558,
    208317, 72969, 12458, 218716, 207430, 152494, 186125, 237560, 175722, 143093, 163985, 132108,
    11529, 105404, 105415, 22056, 282863, 100696, 219528, 147359, 208368, 14032, 152721, 81248,
    269443, 87525, 87550, 291684, 214835, 166941, 327235, 257890, 159533, 299318, 289941, 254371,
    191776, 290943, 164341, 191818, 142416, 88063, 174229, 263112, 244937, 175004, 112843, 262116,
    130628, 286129, 246724, 238266, 259824, 43161, 325399, 240910, 278501, 238512, 24531, 266417,
    113520, 294645, 252959, 137868, 211508, 67476, 80124, 161026, 278570, 314923, 209856, 164802,
    327050, 166012, 183869, 251107, 236850, 170914, 134111, 299971, 278603, 283050, 57362, 89457,
    272971, 244263, 302667, 312031, 164951, 307306, 243435, 312047, 252348, 308359, 319314,
    319730, 68436, 114900, 144944, 121216, 31422, 18045, 19279, 99784, 210840, 74375, 150380,
    150399, 107287, 302580, 196263, 196893, 102030, 315687, 154311]
private theorem eq33 : m27 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [204280, 35097, 75791, 129782, 92699, 25241, 76673, 38711, 32658, 184921, 192619, 173459,
    138011, 25665, 104449, 32387, 33471, 45742, 204529, 49939, 9452, 288254, 49813, 91143, 95795,
    219279, 70519, 28507, 59537, 32783, 77130, 185623, 110333, 48752, 285096, 191208, 82504,
    95821, 151130, 198715, 116229, 47416, 228308, 1667, 50141, 240176, 100596, 28895, 120624,
    76852, 230412, 145359, 189033, 9588, 178961, 302956, 77994, 169521, 305210, 246093, 110804,
    179249, 100798, 23453, 117024, 214237, 3675, 124917, 241952, 235085, 111952, 157017, 108062,
    42274, 200397, 184685, 169881, 126630, 16582, 114020, 305642, 161994, 212956, 18189, 320672,
    256263]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35097, 20127, 25241, 129782, 192619, 277980, 32868, 184921, 115864, 76701, 79, 324, 92330,
    25496, 248627, 79626, 150913, 47104, 45734, 33471, 75875, 50747, 228308, 70583, 51646, 9452,
    21455, 288254, 70519, 91143, 8525, 32783, 92810, 36658, 236584, 59537, 1044, 100726, 21663,
    47284, 91347, 168347, 240176, 185623, 9982, 33326, 31954, 178961, 268532, 243967, 198702,
    116229, 52756, 141219, 1648, 230412, 219279, 189876, 77994, 244808, 261080, 249403, 263770,
    29059, 26700, 82504, 100798, 219624, 143622, 269297, 2509, 3675, 48146, 81027, 63920, 13999,
    46417, 80039, 91717, 119080, 103622, 81332, 258911, 200397, 95677, 214929, 132915, 94804,
    246599, 325752, 249648, 126630, 16582, 301168, 296717, 95057, 305642, 243418, 212062, 315133,
    270427, 136917, 90274, 297957, 247787, 127987, 298999, 319965, 100174, 167998]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [204280, 38, 75791, 27274, 129782, 324, 172, 27335, 236045, 104449, 25468, 28507, 45734, 95826,
    20163, 31682, 32387, 28494, 51693, 79685, 32320, 192689, 136948, 32658, 95795, 95821, 50747,
    240923, 288254, 47187, 204529, 21366, 25689, 219279, 60233, 189033, 49813, 198805, 21377,
    120625, 222637, 110333, 244808, 274219, 243967, 163547, 82504, 61753, 31750, 59834, 121694,
    198715, 116229, 52584, 103085, 28895, 154825, 237480, 131144, 261631, 171955, 302956, 10897,
    228888, 85717, 207389, 116896, 232037, 36952, 105021, 117024, 117065, 2509, 124917, 192869,
    235085, 107708, 5022, 242070, 79913, 111730, 42274, 142634, 320482, 15708, 135619, 268392,
    212258, 212956, 179938, 181368, 320672, 35447, 180128, 325691, 223370]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [204280, 38, 35097, 20127, 75791, 27274, 129782, 27335, 104449, 324, 25468, 172, 32868, 28494,
    95826, 59500, 204529, 36394, 50747, 21366, 21455, 74834, 70126, 59537, 80387, 1044, 28507,
    116229, 244791, 92810, 70796, 91347, 168347, 168770, 28749, 141280, 9982, 131144, 166617,
    171955, 165835, 100639, 268532, 124603, 274219, 249403, 213134, 236584, 26224, 29059, 243967,
    129431, 2509, 3675, 236598, 124917, 192868, 81027, 81332, 268392, 284483, 296717, 95057,
    320672, 35447, 180128, 223370]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [204280, 38, 28302, 47080, 8108, 75791, 39162, 228145, 198450, 20163, 49813, 20204, 172, 78,
    129782, 123592, 118151, 45726, 131, 25468, 35121, 118190, 32658, 25779, 45734, 95826, 79221,
    224074, 8558, 198512, 31750, 27335, 228202, 50747, 142192, 48378, 74713, 120427, 28507, 247,
    59106, 20652, 8623, 104449, 211137, 51879, 36370, 47187, 192689, 206990, 102606, 21366, 32320,
    468, 204529, 136948, 25807, 240923, 36408, 288254, 35586, 198714, 9155, 154599, 95795, 80387,
    9512, 39672, 47408, 198805, 228249, 189033, 31682, 141204, 9205, 50022, 1405, 116229, 25689,
    21562, 237480, 972, 80208, 92412, 59834, 121694, 30000, 48054, 20838, 21377, 60198, 231995,
    229507, 208165, 175286, 192869, 93734, 104600, 39589, 21105, 203262, 3090, 92531, 47284,
    54249, 1632, 204135, 168829, 230412, 59931, 151382, 10897, 285293, 207389, 95739, 232025,
    71858, 246093, 156741, 168296, 146131, 26222, 239384, 224553, 172364, 116969, 94659, 179263,
    163580, 124917, 144121, 3910, 103335, 41768, 214395, 107708, 152459, 4393, 110276, 52584,
    9121, 8960, 151224, 1667, 28895, 120625, 154825, 180762, 131144, 96213, 204437, 171955, 3239,
    131288, 34008, 235712, 138295, 206749, 230463, 53018, 116891, 2418, 22406, 110848, 23253,
    289872, 154391, 240248, 54657, 38837, 216404, 129980, 272392, 29312, 36952, 188459, 93124,
    3602, 54902, 112246, 37526, 40260, 93703, 55260, 22635, 138681, 224806, 37599, 13932, 179321,
    23553, 50999, 135470, 50258, 62541, 232473, 5022, 102121, 97415, 111730, 61753, 175722,
    315252, 42274, 299318, 233301, 320482, 56489, 15708, 302370, 300782, 233530, 265881, 299952,
    325391, 314265, 114020, 57362, 89457, 57485, 89503, 164876, 39068, 304818, 311965, 134506,
    239746, 115065, 300093, 238960, 282284, 288568, 162745, 268133, 19354, 223370]
private theorem eq38 : m27 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [203134, 32209, 20322, 59157, 203141, 107452, 25820, 51589, 280363, 32257, 38711, 198481, 51716,
    85134, 95821, 198528, 244575, 100244, 229174, 45746, 308138, 120434, 9540, 116045, 9588,
    52148, 10416, 121449, 27352, 71208, 100721, 155085, 27564, 47717, 144460, 32788, 1689, 218689,
    71771, 86824, 286541, 131479, 214446, 314193, 3662, 240822, 216432, 26844, 51386, 49003,
    123677, 62570, 301850, 214835, 220001, 244935, 175004, 315319, 299971, 255328, 312776, 167961]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 7, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [203134, 27274, 25436, 35105, 59157, 20322, 28284, 324, 49469, 198481, 107442, 91177, 32257,
    280363, 91158, 244575, 120434, 95821, 51955, 207936, 100244, 308138, 45746, 27352, 9588,
    52148, 8156, 51589, 47717, 1689, 93572, 10416, 129857, 237529, 131479, 22480, 71977, 117024,
    214446, 240822, 214835, 65022, 175004, 281962, 167961]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 5, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [20120, 25436, 35105, 20322, 203141, 51589, 324, 51899, 85134, 82776, 52003, 91177, 20694,
    192608, 198528, 25820, 143016, 45746, 207936, 120434, 94169, 79256, 145637, 198775, 80808,
    214446, 234985, 26844, 50791, 85136, 9540, 27564, 198686, 116045, 53173, 93572, 50045, 118585,
    286541, 169243, 53466, 129857, 207423, 208270, 104663, 22480, 216432, 55360, 51386, 123677,
    301850, 65022, 282613, 197260, 257559, 167961]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 7, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27274, 25436, 35105, 28284, 59157, 203141, 324, 49469, 85130, 91158, 91177, 8279, 70126,
    168015, 94169, 27352, 32375, 308138, 279478, 178963, 198775, 198686, 208270, 214446, 96461,
    143016, 129820, 145637, 35255, 103085, 21292, 80808, 74834, 259491, 71771, 93572, 286541,
    169243, 291325, 53466, 123974, 231455, 240822, 12492, 325296, 65022, 282613, 166975, 164341,
    186633, 188032]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 5, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [204280, 38, 35105, 75791, 39162, 228145, 198450, 25436, 28284, 8108, 8156, 20163, 27274,
    272307, 78, 172, 129782, 25468, 118190, 168015, 198481, 95826, 74713, 324, 59157, 224074,
    45726, 49469, 25380, 49934, 109822, 36394, 91158, 27335, 118151, 28494, 31682, 70126, 36368,
    120427, 104449, 198512, 8558, 59106, 28507, 91177, 47187, 206990, 308138, 35668, 32320, 27352,
    279478, 33665, 35586, 50747, 204529, 85211, 228249, 60198, 75898, 20633, 80387, 136948,
    143463, 39672, 198775, 9609, 74834, 95795, 468, 192689, 9512, 74852, 80208, 192869, 240923,
    60104, 50022, 21366, 35255, 207310, 9153, 240177, 120625, 141280, 231995, 118321, 175286,
    93734, 154779, 198702, 121694, 93358, 208108, 48054, 213633, 39554, 20838, 21377, 103085,
    151224, 168347, 28580, 154825, 237480, 9982, 285285, 85717, 207389, 95739, 71828, 130551,
    47757, 156741, 157659, 241942, 243967, 229556, 224553, 23253, 123974, 231455, 184186, 214446,
    124917, 144121, 53936, 219689, 214395, 13942, 79913, 12492, 104600, 60020, 92412, 80258,
    59577, 91489, 151777, 28749, 180762, 131144, 166617, 60831, 171955, 10897, 228888, 93572,
    22995, 310459, 110424, 249403, 116873, 168296, 246233, 142903, 173847, 213134, 130772, 104586,
    237529, 10170, 29604, 38999, 35318, 26242, 116938, 71977, 54637, 240248, 181900, 182047,
    216404, 163832, 272392, 29312, 36952, 172076, 105021, 229569, 188459, 2509, 54902, 29808,
    165856, 33834, 105111, 240822, 158335, 172556, 4915, 40256, 3910, 204873, 107708, 179321,
    23553, 135470, 78193, 232473, 5022, 175558, 102121, 186072, 111730, 61753, 175722, 132529,
    65022, 164341, 174994, 189392, 37964, 130628, 320482, 250506, 308782, 219020, 166012, 268392,
    236850, 134111, 311148, 326751, 258277, 89499, 164876, 281127, 128676, 324015, 303388, 216770,
    212258, 68714, 214075, 313145, 278903, 179938, 181368, 247601, 122968, 211805, 320672, 35447,
    239231, 307784, 223370, 244371]
private theorem eq43 : m27 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, 1, 4) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [203134, 28302, 25779, 123592, 35510, 69951, 39484, 280363, 36408, 288254, 32658, 25807, 25689,
    110015, 154599, 228202, 110295, 30000, 1689, 230412, 9588, 52148, 239384, 30270, 129431,
    63277, 208319, 31750, 25411, 110276, 198714, 116229, 52584, 198686, 198805, 8954, 248347,
    34008, 27778, 232025, 10416, 61068, 22406, 154391, 54657, 172364, 116969, 216427, 32027,
    23519, 191282, 77331, 42274, 299318, 259808, 325399, 161026, 300093, 24983]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 3, 8) (1, 1, 0) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [203134, 35510, 69951, 39484, 150937, 8195, 59254, 38891, 229199, 8460, 212071, 59537, 59500,
    110015, 154599, 60233, 229169, 70796, 59597, 8954, 52148, 180369, 146093, 151268, 30270,
    62121, 129431, 4404, 110295, 198714, 198686, 198657, 178963, 32472, 296484, 100639, 53317,
    206396, 124603, 2365, 241921, 26224, 77548, 116914, 172434, 32027, 143620, 169065, 224579,
    97117, 105126, 37527, 224806, 29899, 77331, 325296, 290943, 135548, 259808, 325401, 161026,
    278570, 161190, 182788, 296717, 18045, 289702, 106762]
private theorem eq45 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, 1, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [51603, 25779, 123592, 20512, 48378, 94171, 70008, 247, 39484, 150937, 228202, 8623, 217145,
    8279, 118946, 36408, 30000, 25689, 1543, 154599, 178963, 199527, 25807, 129820, 8606, 198714,
    116229, 59597, 198686, 229520, 208270, 239384, 63277, 143016, 31750, 59834, 52584, 70796,
    198805, 52416, 21292, 183671, 32472, 259491, 34008, 27778, 223911, 206749, 169243, 61068,
    2372, 241921, 96164, 289872, 54657, 172364, 116969, 32027, 169065, 129431, 54995, 105126,
    30506, 23519, 191282, 194335, 208319, 105315, 77331, 325296, 42274, 299318, 166975, 186633,
    325401, 265881, 57510, 300093, 309725, 24842, 284982, 268135]
private theorem eq46 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 3, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [58934, 20288, 35510, 32694, 247, 118946, 20512, 1543, 38891, 8279, 59254, 36400, 70796, 9447,
    70539, 8606, 59500, 35533, 8460, 52411, 8954, 154599, 229520, 62121, 37527, 212173, 30506,
    191282, 208319, 143016, 31750, 25411, 129820, 198714, 71217, 21292, 138185, 178963, 32472,
    259491, 100639, 206396, 223911, 124603, 2372, 241921, 154057, 10650, 116914, 172364, 116969,
    129431, 54995, 131860, 199277, 23519, 83207, 193498, 105315, 325296, 186381, 236900, 290943,
    186633, 259808, 325401, 265881, 7215, 57510, 104362, 253737, 18194, 289702, 309725, 149994]
private theorem eq47 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, 1, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [28284, 92288, 228145, 35105, 8156, 25426, 55, 25468, 80363, 39183, 27324, 141152, 25807, 45696,
    277980, 203173, 115864, 31682, 192628, 109822, 76710, 198481, 211137, 28402, 59157, 36368,
    59172, 29102, 224074, 31819, 115956, 108577, 685, 82829, 47176, 74729, 59500, 48013, 249734,
    59537, 143463, 229199, 288316, 245795, 25854, 33471, 163140, 207310, 47346, 198657, 120625,
    294987, 198702, 48552, 203328, 208108, 47284, 244791, 85215, 52695, 74852, 25961, 223816,
    120279, 184467, 143746, 168347, 143479, 110176, 60104, 154779, 165490, 59695, 52416, 103085,
    8954, 70826, 91347, 151224, 82856, 116807, 104216, 100726, 35255, 180762, 116104, 9982, 94381,
    39562, 116798, 29111, 228249, 9607, 21455, 93063, 102361, 213633, 33575, 221562, 33326, 75875,
    33665, 194203, 60182, 60198, 137987, 60233, 39632, 110066, 952, 178945, 85406, 276694, 150979,
    45799, 48456, 154599, 31954, 70510, 271068, 70652, 36737, 136589, 178963, 1183, 59577, 21859,
    179084, 48841, 54579, 180436, 26700, 83399, 75180, 50941, 142530, 175240, 144600, 3212,
    242097, 102771, 124044, 171882, 156874, 10897, 141348, 118585, 10323, 154889, 27762, 53317,
    245691, 196400, 3391, 71828, 146856, 243993, 40499, 213134, 61495, 130772, 237529, 48816,
    26687, 154102, 232124, 10684, 36906, 168151, 60710, 301036, 26440, 179008, 284608, 274204,
    3239, 4825, 100639, 11711, 152015, 38966, 120448, 249403, 173847, 110522, 276706, 94209,
    26224, 45916, 36913, 199018, 26769, 105006, 124906, 212153, 97117, 192868, 158380, 40256,
    3902, 40740, 29899, 32544, 136352, 139036, 93804, 105432, 100696, 246324, 207022, 146575,
    14023, 54135, 87375, 188401, 206706, 192817, 142225, 240201, 141305, 297681, 163493, 137078,
    124603, 116873, 152073, 119119, 3480, 61478, 85880, 146970, 95328, 29316, 13073, 96994,
    107768, 11974, 138603, 111413, 62121, 172076, 181523, 124669, 214446, 175656, 204819, 158780,
    253548, 23466, 167315, 122625, 224781, 229420, 219689, 203624, 199292, 13363, 107889, 152259,
    12347, 55428, 243930, 123657, 211393, 12492, 242092, 284806, 143093, 22770, 23618, 32979,
    79727, 155315, 46417, 112464, 259688, 172599, 172618, 197611, 111877, 249834, 276075, 282863,
    163770, 97659, 55546, 71630, 29952, 95407, 3002, 3009, 83913, 56093, 83369, 228302, 63030,
    37174, 189210, 172249, 53447, 291325, 246233, 259535, 1885, 281373, 224460, 11917, 136780,
    108627, 212620, 158011, 2509, 265401, 131645, 71553, 228425, 112274, 228987, 204835, 242053,
    86499, 4886, 234990, 2661, 172556, 2682, 248714, 230716, 55098, 37527, 224656, 13326, 189060,
    81027, 242177, 13942, 78193, 4208, 242070, 175354, 139004, 104833, 4393, 78239, 111802, 37676,
    266301, 260788, 97538, 245458, 136139, 61778, 116725, 231345, 5166, 4746, 185887, 232155,
    62338, 62383, 259610, 237672, 152379, 41442, 236181, 117347, 205808, 83776, 82647, 152494,
    83280, 152566, 112027, 120858, 297741, 64072, 158876, 291428, 23749, 64171, 231544, 291892,
    296062, 310141, 32129, 181083, 289105, 272451, 314209, 139249, 199973, 139286, 269443, 87550,
    176086, 327199, 290528, 191587, 284316, 325216, 207483, 319503, 302288, 193532, 81332, 249523,
    132466, 242465, 132494, 159401, 98231, 284322, 327235, 321216, 98341, 132670, 257081, 303864,
    65156, 296542, 137514, 286610, 232917, 316081, 289941, 291742, 274553, 290943, 23917, 152941,
    301926, 316927, 292690, 148271, 148293, 309899, 233126, 109407, 301769, 93946, 142416, 164447,
    46590, 214929, 166318, 132915, 15097, 78469, 172845, 148388]
private theorem eq48c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [81417, 246599, 253716, 271957, 327254, 125483, 238165, 157094, 106467, 214972, 160134, 284593,
    203760, 249648, 279572, 206248, 225935, 310483, 112843, 88297, 135890, 186698, 318939, 283711,
    196592, 112947, 42699, 286129, 246724, 314254, 125802, 179636, 240334, 250492, 125885, 73629,
    113096, 259808, 120882, 280828, 129745, 302360, 43257, 324919, 316190, 283764, 200985, 315844,
    316196, 326384, 233530, 130917, 201108, 192221, 160521, 24379, 295640, 66827, 80088, 316219,
    153106, 310048, 177200, 256755, 180514, 300876, 239632, 317219, 286804, 327267, 266551,
    201267, 292665, 245851, 286163, 226323, 67084, 311099, 261318, 173096, 316257, 149060, 201481,
    278501, 28085, 238532, 231114, 293381, 24531, 88935, 38090, 43943, 78653, 294645, 38119,
    136159, 67325, 144880, 67400, 279434, 67476, 133861, 272922, 260040, 182674, 188930, 182708,
    209851, 126546, 290436, 170770, 215361, 67563, 215390, 16547, 268392, 322536, 73853, 67634,
    243076, 174483, 67740, 265919, 212734, 238727, 278639, 67825, 73897, 270161, 229039, 233878,
    89371, 182878, 296717, 95057, 326751, 275270, 309860, 185006, 320216, 155851, 7483, 233955,
    272999, 302471, 258360, 126858, 270270, 244263, 188772, 223872, 301072, 293622, 282219,
    255476, 256412, 297341, 17537, 315090, 210249, 153597, 171081, 315617, 142121, 281231, 90207,
    142149, 218149, 57871, 281424, 319314, 44733, 114881, 260936, 277462, 268204, 295919, 301627,
    270468, 156079, 121216, 325287, 74121, 308396, 318110, 274001, 316031, 321117, 303380, 118856,
    310827, 320042, 216770, 306409, 79544, 278877, 309710, 68714, 18153, 228753, 214075, 99090,
    282299, 162129, 74158, 313145, 171385, 278903, 38444, 320659, 298249, 179938, 318716, 165141,
    68800, 68825, 312795, 180568, 326774, 215909, 241805, 106864, 178160, 247601, 122968, 311237,
    298987, 323706, 281300, 58564, 202654, 300205, 241545, 156128, 327280, 34936, 78987, 18936,
    305918, 297472, 178277, 45114, 202763, 234531, 127694, 188206, 316340, 109319, 322264, 101466,
    211813, 38635, 167934, 301512, 251649, 193949, 326037, 282437, 315662, 25079, 150380, 69477,
    46928, 245408, 285795, 285823, 46983, 19741, 203027, 298999, 162913, 33163, 288233, 241678,
    150633, 239319, 269020, 47042, 303493, 315950, 192604, 100174, 20073]
private theorem eq48c450 : m48c0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [35097, 25271, 25241, 84745, 39162, 20127, 8114, 8108, 58947, 79, 69951, 32257, 118149, 51779,
    168015, 59207, 8195, 25534, 49469, 228180, 91143, 27439, 76701, 32868, 219207, 31728, 92330,
    163121, 240083, 8389, 79626, 269036, 8460, 8559, 184921, 47264, 8359, 70460, 206982, 198512,
    51646, 70902, 52774, 35586, 118597, 118190, 52358, 91373, 228874, 231292, 214117, 35626,
    92810, 180369, 118212, 77819, 110015, 123111, 203407, 9732, 102396, 82961, 142861, 91247,
    20385, 110295, 993, 60020, 184093, 222676, 76959, 50831, 1094, 23253, 166573, 23306, 91158,
    249172, 29431, 145610, 45946, 91489, 100596, 70467, 102674, 25875, 92429, 36658, 80572,
    198947, 206056, 23072, 32099, 1044, 96181, 1065, 168055, 71117, 35303, 165728, 268532, 163798,
    274242, 53466, 151268, 236584, 3573, 10216, 38995, 29059, 77548, 46114, 294575, 163580,
    105187, 224806, 163711, 107686, 100982, 4404, 13531, 111836, 11529, 12735, 93783, 12836,
    12852, 46521, 4757, 178991, 110356, 104600, 1114, 71208, 28580, 28864, 102741, 214259, 22972,
    296484, 40418, 130551, 151469, 154923, 156741, 71912, 194243, 51203, 75407, 253482, 40222,
    79397, 30270, 119148, 13069, 179271, 29689, 240571, 35341, 182273, 224569, 53736, 214328,
    117007, 193362, 117199, 185795, 4134, 54076, 266705, 51229, 208591, 204906, 12458, 179161,
    193272, 244776, 163985, 12531, 224925, 13999, 47694, 62743, 146527, 105404, 152622, 218560,
    147370, 62871, 286278, 13661, 30598, 72374, 83955, 135498, 13773, 55701, 129186, 273497,
    105629, 325296, 214835, 78398, 257890, 316554, 318160, 200397, 254371, 164341, 159661, 159692,
    176417, 88063, 254577, 314923, 304749, 327050, 238680, 16582, 324665, 277248, 243418, 263123,
    264860, 155984, 270427, 190281, 319730, 180023, 44924, 206959, 178231, 234468, 227575, 58613,
    318773, 118887, 216072, 18949, 264998, 107018, 19052, 213909, 268246, 272195, 19602, 234714,
    196865, 196263, 101640, 297515, 315687, 150717, 150738]
private theorem eq49 : m48 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [203134, 228170, 154043, 47104, 25496, 92352, 297, 244568, 1126, 509, 245081, 280363, 206549,
    8436, 248627, 228308, 95472, 25920, 108743, 52405, 85589, 1222, 145597, 48487, 151137, 52928,
    151785, 93328, 47646, 60367, 70519, 35196, 74713, 168695, 93358, 48507, 102727, 52756, 240176,
    145582, 110347, 21458, 198794, 91204, 214176, 157680, 248347, 229275, 96327, 32027, 174941,
    37081, 468, 224136, 21219, 142837, 60005, 47398, 198715, 1648, 1079, 9452, 29454, 46026,
    189920, 21934, 10650, 240233, 243967, 163527, 96989, 13117, 230944, 216434, 86986, 191377,
    179321, 4149, 274131, 129728, 175722, 2905, 199707, 102188, 112042, 87531, 225387, 64749,
    319793, 258897, 223168, 148401, 174229, 164802, 315133, 295678, 174569, 19305, 216187, 275681,
    214017, 288912, 162835, 19653, 221500, 127987, 190480]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -1, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [51544, 74542, 35552, 154043, 26311, 20288, 36349, 509, 211167, 138011, 47104, 244568, 70096,
    35872, 95472, 1126, 59254, 76682, 70126, 108743, 206324, 79847, 8436, 48499, 102727, 70796,
    228310, 207123, 35196, 203586, 51899, 8745, 93358, 144460, 192704, 1648, 189038, 118969,
    10003, 21458, 118205, 91204, 214176, 157680, 229275, 54515, 199277, 37081, 212489, 168695,
    60005, 52928, 145692, 9452, 279994, 29454, 3257, 232030, 231461, 10650, 229329, 230944,
    105048, 263456, 86980, 4149, 4974, 30560, 283235, 208238, 4434, 141435, 63655, 105474, 55715,
    274404, 313991, 223168, 164415, 73470, 184900, 289566, 106945, 101379, 99568, 202740, 69710]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -3, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [204280, 129782, 27274, 228170, 172, 154043, 45726, 92352, 20288, 8606, 280363, 293038, 206549,
    59254, 95472, 1126, 70126, 116000, 50747, 245081, 36394, 224136, 48507, 74713, 47320, 80258,
    3090, 168770, 25973, 1079, 33660, 104515, 1222, 110347, 157680, 116914, 274115, 163527,
    259314, 80387, 21219, 47398, 52405, 1511, 93358, 102727, 52468, 151137, 70796, 230702, 189038,
    32472, 171955, 77895, 46026, 129957, 241921, 10650, 189950, 229312, 30235, 96327, 182047,
    230254, 53933, 263456, 199277, 13428, 175722, 147222, 91702, 235553, 109503, 12707, 81244,
    84136, 57498, 302667, 164951, 149994, 106945, 99567, 210727, 196100, 309442, 247787, 214017,
    221500, 197928]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -1, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [204280, 74542, 129778, 172, 20216, 138011, 20288, 70022, 244568, 104141, 92352, 95472, 26311,
    509, 28474, 76682, 50745, 108743, 47320, 70126, 59254, 116000, 20505, 110347, 47646, 211197,
    8606, 104515, 214176, 72451, 36349, 1511, 1126, 168770, 45994, 189038, 229275, 203586, 13449,
    37081, 51899, 168695, 224136, 151137, 70796, 25975, 230702, 1079, 9565, 197018, 157680,
    100472, 10290, 171955, 3257, 231461, 51478, 21934, 116914, 30235, 230946, 199277, 12392,
    39012, 63381, 246291, 283235, 320741, 81244, 287568, 191698, 193574, 311721, 223168, 164407,
    67624, 289566, 57498, 317863, 223487, 106945, 210727, 69237, 19305]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -3, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [35097, 25241, 84745, 74542, 20127, 58947, 69951, 79, 35552, 138011, 118149, 51779, 228180,
    76701, 8205, 32868, 36349, 206324, 116000, 509, 49469, 25534, 91143, 95472, 28474, 70022,
    28362, 70096, 20288, 8460, 70460, 211197, 50745, 212489, 20393, 8436, 95855, 188279, 192671,
    266590, 52061, 79626, 269036, 76682, 244568, 52076, 95165, 51646, 20505, 218100, 207936,
    60367, 51899, 59254, 174827, 163271, 180369, 231292, 168695, 184093, 9276, 228874, 52591,
    31804, 25975, 279994, 216267, 35196, 143016, 31885, 76959, 193259, 92429, 189038, 116090,
    47646, 70126, 70287, 20421, 79847, 92810, 110015, 21423, 171844, 25875, 118205, 91197, 28938,
    217503, 118597, 993, 60020, 70782, 70796, 71117, 50831, 207123, 60813, 1044, 77818, 222676,
    192704, 82422, 131123, 9094, 100596, 70467, 9565, 118969, 157680, 224225, 91247, 151886,
    171955, 3257, 146107, 53529, 46034, 156752, 229275, 241007, 21934, 109578, 184456, 203586,
    105474, 52928, 45946, 52750, 120075, 123111, 1611, 26102, 60687, 214176, 124159, 40386,
    248669, 60542, 166617, 87187, 185726, 172172, 198818, 151268, 23072, 154705, 51478, 241921,
    53633, 100334, 79397, 231334, 185182, 204795, 29384, 117200, 199277, 260420, 62330, 124929,
    4134, 78176, 259618, 13449, 50082, 237761, 4404, 63503, 283235, 11531, 168872, 37081, 93783,
    32099, 190779, 152677, 11637, 96181, 85446, 283216, 167172, 32494, 296484, 145769, 232030,
    151469, 156741, 259148, 40536, 102791, 257695, 46114, 111406, 137949, 35333, 224569, 199564,
    224579, 214328, 230946, 117052, 163631, 137009, 240151, 136112, 230759, 224649, 172573, 4915,
    55121, 111579, 236787, 83725, 211275, 218002, 166791, 163711, 54076, 204328, 39012, 22684,
    204906, 257003, 63381, 117320, 12458, 179161, 240946, 100982, 193272, 30560, 224925, 246291,
    13999, 34361, 237003, 80794, 208238, 12836, 55594, 5073, 72374, 158846, 269338, 13773, 75022,
    129186, 186148, 286404, 327302, 305273, 287568, 313991, 14730, 191698, 264039, 147998, 287624,
    98515, 65274, 254371, 223168, 65511, 65626, 106327, 164415, 169992, 170015, 95667, 269576,
    24101, 73470, 184900, 327050, 187423, 67604, 134031, 67624, 113927, 289566, 270377, 326837,
    161802, 255545, 321376, 243418, 270427, 190281, 76575, 216739, 270541, 247496, 309287, 314145,
    206959, 257269, 99500, 134931, 183320, 308107, 202740, 240031, 168586, 127736, 202784, 213464,
    245600, 326819, 271763, 323721, 150771]
private theorem eq54 : m48 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [51544, 20084, 8108, 115853, 32257, 118190, 27439, 211167, 154043, 59207, 35872, 168015, 47264,
    150861, 240083, 184444, 48499, 31915, 92330, 253912, 36416, 144460, 228310, 47104, 76001,
    76017, 53466, 23253, 158512, 146576, 32419, 108743, 206982, 110295, 52493, 91482, 80572,
    138477, 141442, 71331, 129151, 54515, 71961, 146233, 116185, 163580, 29689, 199076, 193362,
    117199, 286371, 224806, 4434, 26256, 141435, 4559, 83955, 287740, 88063, 255040, 182777,
    324665, 277248, 263123, 155975, 155984, 324586, 302719, 31381, 178231, 99473, 106945, 101379,
    213328, 315687]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -5, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [51544, 20084, 69964, 31653, 51558, 115853, 32257, 70268, 154043, 51626, 82760, 184395, 95136,
    35144, 70160, 181862, 35586, 59327, 129101, 20232, 48499, 36416, 76001, 228310, 104464, 53466,
    222709, 93729, 4559, 146576, 74816, 52493, 76017, 91482, 36493, 52330, 138477, 72451, 141442,
    206013, 40411, 169512, 194157, 54515, 61547, 154067, 218117, 199076, 189813, 144681, 192892,
    224806, 249507, 147640, 158464, 4434, 32419, 259651, 61846, 55715, 246585, 255040, 283882,
    44496, 263123, 155975, 322161, 31381, 99473]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-1, -7, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25271, 8108, 39162, 172, 207118, 51558, 82181, 32257, 59207, 20216, 27439, 118190, 25625,
    168015, 70358, 47264, 26311, 28565, 1126, 219207, 26041, 138157, 8606, 203407, 110347, 92330,
    198512, 52358, 35626, 168280, 70437, 23253, 214117, 1511, 145610, 70900, 198775, 168063,
    218645, 82961, 151113, 77851, 72451, 35303, 39672, 118212, 3090, 45953, 80572, 32472, 194157,
    95533, 274242, 53466, 123924, 26218, 172295, 253482, 243967, 71961, 146233, 116185, 30235,
    29689, 105187, 197671, 62871, 83955, 135498, 275755, 88063, 223487, 263123, 44708, 106945,
    315687]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -5, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [51544, 20084, 240043, 8108, 69964, 172, 20204, 51558, 115853, 207118, 84767, 745, 59207, 82760,
    154043, 26311, 20216, 35144, 95136, 189001, 222162, 8606, 26041, 168015, 219207, 138157,
    25625, 70437, 214117, 184444, 35626, 45953, 143053, 93729, 178991, 1511, 145602, 198775,
    76001, 32472, 77851, 46003, 72451, 141442, 206013, 40411, 194157, 95533, 274242, 10434, 26218,
    47479, 71961, 146233, 116185, 23362, 105175, 249507, 159389, 297616, 284757, 5991, 167108,
    99473, 150124, 221349]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -7, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [204280, 39162, 8122, 25269, 8108, 79, 58947, 20216, 27274, 172, 129782, 27335, 59207, 59106,
    51165, 118149, 45726, 51569, 49469, 92352, 49934, 36394, 219207, 28494, 70126, 206549, 59254,
    136948, 168015, 27439, 20633, 118190, 50747, 28507, 116000, 91158, 35586, 95472, 20288, 8389,
    266576, 47187, 184921, 214117, 293038, 21377, 198512, 8898, 705, 110015, 212491, 9049, 229169,
    8606, 198775, 8359, 240923, 565, 206990, 1124, 168770, 35668, 79670, 39672, 35626, 70900,
    70796, 52774, 70742, 224136, 1114, 3090, 240177, 110347, 118304, 118621, 79305, 184093, 83005,
    9804, 279478, 59954, 206353, 92818, 192689, 178991, 60020, 52358, 47320, 77819, 9090, 1079,
    203407, 104515, 60411, 237480, 138185, 20928, 208118, 110356, 47398, 52411, 29433, 145637,
    52468, 71217, 1065, 9121, 168055, 33660, 71117, 110254, 189038, 32472, 35303, 96344, 77895,
    223911, 1853, 142903, 51478, 241921, 38999, 26242, 116914, 166573, 23306, 143620, 53736,
    193362, 184620, 217461, 80387, 104600, 1025, 80258, 1511, 154788, 145610, 21366, 27576, 91489,
    1094, 80572, 258741, 214257, 60498, 10290, 171955, 39989, 1762, 228888, 128327, 51190, 50206,
    118321, 206396, 110424, 40084, 129957, 47757, 274242, 156741, 157659, 194243, 75407, 166548,
    243967, 71961, 35318, 23253, 123974, 156969, 182047, 30270, 163832, 240571, 163617, 41295,
    32055, 4915, 144121, 53936, 199277, 40699, 30506, 50082, 13482, 175558, 237560, 175722, 13531,
    13548, 283235, 11529, 131755, 147294, 112499, 130022, 219528, 151137, 92719, 22972, 166617,
    40418, 93572, 294004, 75255, 22995, 3336, 63050, 53466, 138269, 154923, 23072, 26218, 54563,
    253482, 189950, 40222, 30235, 123125, 272392, 172434, 29689, 182273, 229569, 112203, 54850,
    13201, 188459, 117075, 54902, 29808, 33834, 236598, 30465, 185795, 50225, 259079, 194335,
    13428, 51229, 204906, 141630, 79913, 13500, 193515, 147182, 144555, 12445, 111836, 147197,
    111843, 197671, 292565, 235553, 146527, 81244, 186226, 325296, 181108, 166248, 65022, 264039,
    98570, 166975, 164341, 176417, 304974, 159867, 322074, 174994, 34617, 189392, 37964, 307549,
    242887, 274814, 293340, 113174, 264382, 148653, 39043, 317215, 130952, 119389, 250633, 309604,
    226406, 284483, 311148, 258277, 57498, 302667, 149748, 197586, 243407, 155984, 324015, 253737,
    90473, 244301, 106945, 188179, 321998, 18926, 184294, 210727, 196100, 69237, 264998, 307784,
    74309, 309442, 178643, 35054, 19602, 99915, 234712, 212464, 221500, 197928]
private theorem eq59 : m48 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [35097, 38, 20127, 228170, 51779, 198450, 8195, 20163, 35510, 35913, 31728, 8460, 69951, 272307,
    74713, 104449, 110295, 180369, 228180, 245081, 28749, 95826, 70460, 118212, 45946, 20838,
    230702, 91401, 151268, 76728, 21219, 92412, 102727, 52826, 296484, 163798, 10650, 3804,
    240822, 263456, 37599, 135466, 318160, 254371, 161026, 278570, 279158, 275315, 307360, 196050,
    35447]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, -1, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [35097, 74542, 207118, 20127, 84745, 25241, 51779, 51558, 8205, 25534, 244568, 31728, 104141,
    59036, 70022, 8460, 76682, 118597, 28474, 180369, 69951, 211197, 118212, 52591, 45946, 25975,
    93005, 9565, 218645, 9447, 46003, 40386, 229275, 203586, 59820, 993, 222676, 123111, 45994,
    135313, 100472, 198818, 3257, 231461, 118752, 78176, 63381, 12458, 179161, 287568, 318160,
    254371, 159692, 164407, 243418, 196050, 178231, 115538]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, -3, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [38, 20127, 69907, 75791, 198450, 58934, 228170, 20163, 272307, 70539, 31728, 20512, 74713,
    32320, 32706, 95826, 36400, 59017, 76728, 120427, 104449, 1543, 35533, 35913, 224047, 228180,
    27352, 21219, 198686, 59036, 32694, 143016, 70456, 245081, 59820, 198714, 28749, 230366,
    203586, 212173, 23519, 92412, 121694, 50022, 118212, 52826, 151777, 259491, 100472, 310451,
    266286, 95739, 2372, 208270, 175286, 229556, 116969, 217326, 217538, 105111, 3804, 240822,
    131860, 135470, 193498, 34341, 236900, 88310, 284896, 130628, 164876, 307360, 24874, 35447,
    308472]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, -1, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [35097, 74542, 207118, 20127, 58934, 8195, 51779, 198450, 20163, 69964, 25534, 104133, 224047,
    143016, 70539, 69951, 70022, 28474, 25602, 104449, 59036, 35136, 59417, 48344, 198714, 45946,
    198686, 76682, 59820, 50022, 9565, 218645, 9738, 2372, 229275, 203586, 212173, 70456, 211197,
    92412, 52591, 93005, 45994, 28950, 135313, 46003, 46245, 100472, 3257, 85854, 231461, 208270,
    224579, 118752, 120740, 223079, 63381, 34361, 219508, 164112, 132608, 108152, 24019, 243418,
    307360, 196050, 270855, 19295]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, -3, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [35097, 204280, 39162, 74542, 20127, 207118, 27274, 79, 51558, 69951, 69964, 58947, 8108, 20216,
    129778, 82181, 172, 51779, 118149, 59207, 8205, 45681, 49469, 25534, 168015, 70022, 20288,
    95472, 92352, 148, 116000, 28474, 28494, 192671, 143016, 104133, 212489, 50745, 70460, 211197,
    35136, 244568, 76682, 70126, 74597, 48344, 8606, 150863, 219207, 20421, 20505, 9447, 110326,
    79305, 79670, 218645, 71117, 45994, 110347, 118621, 180369, 214117, 49545, 35901, 168770,
    93005, 193259, 189038, 197471, 118304, 47320, 9565, 20928, 91158, 217461, 59820, 60020, 52358,
    39672, 184093, 35626, 110015, 45950, 27576, 25975, 1079, 151113, 21710, 60813, 168926, 85692,
    229275, 232420, 1114, 47398, 29433, 198775, 222676, 70437, 91489, 100596, 28580, 80572, 60687,
    46003, 124159, 224225, 40415, 171955, 191056, 232030, 10434, 1834, 142903, 30465, 29876,
    203586, 117224, 62330, 54076, 78176, 50082, 184195, 237761, 63503, 283235, 147294, 178991,
    96181, 1511, 70900, 52468, 52591, 92810, 70796, 71217, 21261, 45953, 135313, 32472, 31977,
    40386, 100472, 10290, 35303, 144086, 22979, 198818, 63050, 274242, 53466, 154917, 71393,
    231461, 165522, 231267, 40536, 23072, 281618, 157659, 26218, 109578, 53633, 47479, 71961,
    40222, 116914, 53115, 95549, 142690, 229569, 96402, 194461, 224579, 118752, 111484, 163631,
    3636, 37416, 123192, 29808, 33828, 121758, 105175, 260420, 152231, 232452, 166791, 22684,
    37612, 204898, 141630, 63381, 11482, 117320, 102121, 138779, 191499, 12458, 168526, 111730,
    30560, 146433, 221791, 34361, 47694, 197671, 292565, 130022, 93783, 139114, 30769, 139266,
    125137, 263909, 159389, 166905, 287568, 200340, 65022, 316554, 264039, 147998, 309408, 148100,
    242518, 106327, 200634, 164415, 73757, 289475, 195423, 75718, 243407, 321376, 243418, 90704,
    196050, 272100, 188179, 270855, 311275, 190410, 306749, 240031, 168586, 107018, 311574,
    245600, 115538]
private theorem eq64 : m48 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-3, -3, 4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [25271, 25241, 84745, 8122, 27439, 91143, 92330, 509, 8460, 203407, 36349, 198512, 240177,
    168055, 47646, 51646, 59417, 1126, 33979, 166573, 11529, 35586, 59036, 8389, 118597, 118190,
    104515, 116090, 61574, 23261, 182273, 269311, 230946, 105187, 13449, 179161, 33048, 318160,
    254371, 113927]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, -5, 8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 30 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [58934, 84745, 35552, 20204, 35511, 36349, 91143, 20713, 509, 82760, 59417, 47646, 84767,
    224121, 31804, 171844, 116090, 70639, 118597, 96250, 33979, 143053, 145699, 144508, 207423,
    71533, 11531, 51646, 1126, 52750, 82422, 120075, 283216, 36138, 259148, 108845, 204757, 85929,
    154393, 205964, 23362, 2761, 22635, 23547, 13449, 179161, 34377, 303582, 190052, 33048,
    134031, 113927, 270214, 99473]
private theorem eq66 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-5, -7, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [25271, 58934, 27335, 20163, 20204, 8122, 45726, 27439, 35586, 198512, 571, 28950, 59417, 8389,
    1124, 33979, 104475, 168055, 203407, 212173, 11529, 59036, 92412, 21366, 104515, 36138, 46245,
    77895, 85854, 239422, 156741, 2372, 271519, 154391, 205964, 222420, 182273, 11409, 120740,
    144555, 34377, 190052, 33048, 258277, 57498, 302667, 307360]
private theorem eq67 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, -5, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [25271, 58934, 27335, 35511, 8122, 20204, 35586, 82760, 231893, 59417, 28950, 594, 47646,
    207423, 59036, 96250, 33979, 171844, 70639, 136663, 144508, 212173, 11529, 51646, 1126, 70666,
    1070, 77139, 36142, 143053, 77895, 85854, 239422, 2372, 271519, 154391, 205964, 222420, 11409,
    3816, 111547, 120740, 22635, 23547, 13449, 34377, 190052, 106016, 33048, 57174, 7374, 270214]
private theorem eq68 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 5, 5) (-7, -7, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,3,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,1,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,3,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,1,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-1,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-3,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-1,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,5,5) (3,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-3,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,5,5) (1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 29 dirs17 dirs29 (2,5,5) (-5,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (2,5,5) (-7,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 29 dirs17 dirs29 (2,5,5) (-3,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 29 dirs17 dirs29 (2,5,5) (-1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 29 dirs17 dirs29 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo3.R05.PosZ
