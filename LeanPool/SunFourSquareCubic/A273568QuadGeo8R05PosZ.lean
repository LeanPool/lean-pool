/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R05Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R05.PosZ
/-- Packed bitset 0 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask0 : Nat := sunMask% [
  "f26a2ff66e6fffffff322a3f6f6e6f3a6aaf222a2f2a2g10/b3f3f222b2g14/62aafffffff222e2f2a2a3f",
  "2f2a6ffa6eg15/62a2f2ffa2f622a2ff32aafe66eef3f7fbf223abfffeeef232aaf333bbf26ffff66feeff",
  "22eefaaabag13/6f2aafffffffeeeeef2aaaafffffff3b7fbg14/22aafffffff666efff32f23f66f66e66f",
  "76222f36ffffe622afff222f2222fff27e6f66f22f26aaffaa222f22ffffff622ffaeeafff262f22aaafab",
  "6fff663b6f22g13/22f22a2ff2a666f67fa2af3ff7ff7fa2fb33a2af6ff6ee63a2aaf3a2ae23a2ff2fffff",
  "ffa2ea23aafa23a2fa3ffffff7a2af23ffee23a3eef3a6aa3ffffff7e6feg15/2af33efaa67a2aa3f22a23",
  "e66e6fe26a33632a376f6e772a2aaf2f2a23262ff3fffffffaaeabbbbbbb222e63fffffffaaaab262a6322",
  "2a232e2b232f2a232f6e63g19/6fe6f623f23f3faafe66f67222a37632f37ffffff222aaf222b27233g10/",
  "22f27322f27aaaeafffffff722aa7g12/3a2a37ff2a272efe27g13/aaaaf22faa7622a2ff62e23e76f66ff",
  "ffff222f3f6f6e6efa2aaf222a22ffffff66ef66f22e2222fb62f22e33fffffff22aea262a6f222ae23a2a",
  "23ff2aa26e6e76g14/3b3322fa22733b33f2fa23f66fff32aa3f36aa767f6eff366aaf322aafffffff766e",
  "66faffaa32ab22322e33fffffffaaaaebfbbea322a3f7a2a23ff2a6f3a6f22g13/66a2232fa22f22a23fff",
  "f37f7ff77f77b333f7b377fff77377bbf377b33f7fffb777f77f77fb3377f3f377f3bfffffff77bf3777f7",
  "73f7f3b3f7b333f7b333f7f33g13/77f3337ff33777b33f7fa23e7fe6627ff32ffffff6ffe662ffafff7fa",
  "6267fffa67fee6f7fe22ffffff27ff23ffffff67faa267fe662ffa222ffa232ffa22g19/7fe66g13/bbbbf",
  "feeeeebbfbbbaeaabfefeeeeaaaaafaaafaaeaaffaeeeeeeffaeafffffffaaaeaaffffffeaaaaafffaeaaa",
  "afaaaaaaabafaaaaffeeaag13/aaeaaaafaaaefaaabf22baff7ffee322bba322bbeff7fee36fbaf373bbb3",
  "62ffa766feeff2faabaabaf322faaffffff766fee362ffaf22baa3e2beb3f2bae3a6fabg13/23baa32fbfa",
  "722babffef6fffffff6faf7a2faf3eefef6e6fefefffaf2a2faffa6fef6effaf2aafaf6a2fafaaffffff6f",
  "afaaafbfee2faf2b2faf6b2faf3a2fef2ag14/af2a2fff6a7faf2ff23ee3f66e66f22e3222ae376f6e6666",
  "eeefaaaeba222ff27feff6f2fe22333f33222e22ffffffeaaeaa263f63733f3f2a2e23af2e22g19/22e222",
  "2fff2666e67f3bb33ffffff33bf333bbb377fff77fbbbffffffff33bff377fff7f7ff7733bb3337bf33fff",
  "fff73bfb737bb7377bb337bbf333fbb333bff33g19/7ff33f7ff77faaaafeeeeefaaaabfaaaebfefeeffaa",
  "aaafaaafafeaaffffefeefffffffefefefaaaeaffffffffbbbbffeafefaaaaafbaaaafafaaafaaeeag14/a",
  "eaafaafaaffbbfffffbf3bf77f77333b3f3b3b377fff7f373bbf777f77333ff377fff7f33fb3333b33333f",
  "33ffffff733bb33fbf73733b333b3b33bfbbff3b7f33g13/33fb333fb33733b73feff23eeefeeaaff33ee7",
  "f76efeff6ab2fafaa2f22aa2ffaeeefeefa2f2affffffbb3f3fffffffeafff2ae2f62aa2f2abb3f33efef6",
  "6aa7f22g13/aafaaaaff32fa2f23ffffffe66f6e222b3222fb367f6f66666fef222b22222ff2eeefeef22f",
  "f2333b37222f22fffffffaafaa262b62226b222a2b23ffffff2a6f23g13/32b62a3fb22f66f6ff23b23f67",
  "e663a3a32323a36ff7e66323aaf323a22ffffff767e6ff23e2232fb22363e26fffffff23aa23ffa623f3a2",
  "f3a7a233f3ef23a7e22g13/23a2a33fa22723a23f66e67e66f662a2e32222e366f6e66262fef222e2f222f",
  "f2f66e66f2fe22ffffff22ae2fffffff62aea6373ff3222f222afe23ff2ea22afe22g13/aaefbffffff722",
  "e33f3fb37f7ff77ffffff333f377f7f77333bbf333b33333ff3ffffffff3f3f333b33333f7fffffff777ff",
  "7373b73333b3f3b3b333f3b3g21/3bbbfffffff3fb33f22f2ff6ff66a32f32a22f36ef6f66aaffafa26f23",
  "b22ff2fffffff22f22a22f22afafaafffffff33fb3e62ff3aa2f22aaaf27af2fa3ea6f22g13/22f22a7ff3",
  "2e22f23f6fafff7ff77f6fe76a7ff36fffe66a6faaff6fe66e6fff6eefeeef6fe6eaefbaea6fe26ffffffe",
  "efaa6affa66a6fa2faffa27fffe66aeff27g13/6fa26affe26e6fa27f3aae3efee6723fa77abaaff7fff77",
  "6feeefa3aa7373ffff67eefff3fe6323eb6323ae67g12/afaa63a3aae3ffffff2faf632bee63g13/3aa6f2",
  "7fa63f7ef67fffffff67e6f622e3f2aaa3fffffff22faafaaaabf2a2fff7e6e6ff2fe2f622b2fa22e3ffff",
  "fff622aef3fbb7ffaeaaf2a2a2f3f3b3fbf7f3g14/22e2fa2fa6f733b3ff2fe23e66e66666e7f666f7e6f6",
  "e66affeaf322f2a223ff2fffffff22e22222f222a2e22ffffff6a2ea22ffef2f66e762a2f232f2f232f6ea",
  "3g13/22e2222fe226f2f23faabafeeeeeeafaafaafaabfefeeefaaaaafafaaaaaeafffeeeeeefaafaaaaaf",
  "afaaaeaaffffffeaaffaffffffeeeeeeaaaabbafeaaafaeeaag13/aaaaaeefeeefeeeeff33ff3e7eef7fff",
  "fff333af77f6ef7232aff2b2eff733ff7676ef7f32ef3232bf327aef3g12/272af323fbf32b2af32f2af32",
  "bfff3g13/32af323faff732afff26ff3e66ef6266af2266ef6g19/2eff2eeeefef66ef66f6bf3226ef2fff",
  "fff626af22e7bf362fafag12/2a6ff3g13/37bf322fafaffffff"]

/-- Packed bitset 1 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask1 : Nat := sunMask% [
  "f22a2fe66e6fffffff222a3f6f6e6f222aaf222a2f222g10/33f3f222b2g14/22aafffffff222a2f2a2a2f",
  "2f2a2ffa6eg15/22a2f2ffa2f622a2ff22aafe66eef3f3bbf222abfefeeef222aaf333bbf22ffff66feeff",
  "22eafaaabag13/6f2aafffffffeeeeef2a2aafffffff3b7fbg14/22aafffffff666efff22f23e66f66666f",
  "76222f36ffff66222fff222f2222fff2666f66f22f22aaffaa222f22ffffff622ff2aeafef222f22aaafab",
  "6fff662a6f22g13/22f2222ff22666f67fa2af3ff7ff7fa2fb23a2af67f6ee63a2aaf3a2aa23a2ff2fffff",
  "ffa2ea23a2ba23a2ea2ffffff7a2af23efae23a2aaf3a2aa3ffffff7e6feg15/2af23afaa27a2aa3f22a23",
  "e66e67222a33222a376f6e67222aaf2f2a23222ff3fffffffaaeabbbbbbb222e23ffffffeaaaab262a6322",
  "2a232a2a232f2a232f6e23g19/6fe6f622a23f2fa2fe66e67222a37222f37ffffff222aaf222a27222ff7f",
  "ffffff22e27222b27aaaeafffffff622aa7g12/2a2a27ff2a272afe27g13/aaaaf22fa27622a2ff22a23e6",
  "6e66ffffff222f3f6f6e66f22aaf222a22ffffff666e66f22e2222fb22f22e22fffffff22aa2262a6f222a",
  "222a2a23ff2a226e6e66g14/3b3322fa22733b33f2fa23f66eff322a3f322a367f6eff322aaf322a2fffff",
  "ff766e66fafeaa322b22322e22fffffffaaaaabeaaea322a2f3a2a23ff2a2f3a6e22g13/22a2232fa22722",
  "a23f77b33f77f77f77b33377b377f7f77377bbf377b33f77ff3777f77f77f33377b3f377f33ffffff777bf",
  "3777f77377b333f7b333f7b333f7f33g13/77b3337ff33777b33f7fa23e7fe6627ff32ffffff6ffe6627fa",
  "aff7fa2227fff267fe66f7fe22ffffff27fe22ffffff67faa267fe6627fa222ffa232ffa22g19/7fe66g13",
  "/bbbbfeeeeeebbbbbbaaaabfefeeeeaaaaafaaafaaaaaffaeeeeeeffaeafffffffaaaeaaffffffeaaaaafe",
  "faeaaaafaaaaaaabafaaaaffeeaag13/aaaaaaafaaaefaaabf22baff6ffee322bba322bbe7f6fee32fbaf3",
  "33bbb322ffa766feeff2faabaabaf322faaffffff766fee362ffaf22baa3a2bab3f2baa3a6faag13/22baa",
  "32fbfa722babffef6fffffff2faf3a2faf3e6fef6e6fefefffaf2a2faffa6fef6effaf2a2faf2a2faf2aff",
  "ffff6fafaaafafea2faf2a2faf2b2faf2a2fef2ag14/af2a2fff2a6faf2ff22e23e66e66f22e32222e366f",
  "6e66666eefaaaeaa222ff26f6ef6f2fe22333f33222e22ffffffeaaeaa262f62333f3f2a2e232f2e22g19/",
  "22e2222fef2666e67f3bb33ffffff33bb3333bb377fff77bbbbbfffffff33bff377fff7f7ff7733bb3333b",
  "f33ffffff73bfb337bb7333bb333bbf333fbb333bff33g19/3fb3377ff77faaaafeeeeefaaaabfaaaabfef",
  "eeefaaaaafaaafafaaafffeeeeefffffffeeefefaaaeaffffffffbbbbffeafefaaaaafaaaaafafaaafaaee",
  "ag14/aaaafaafaaffbbfbfff3b33f77f77333b3f333b377f7f7f333bbf777f77333ff3777ff7f33f33333b",
  "33333f33ffffff733bb3373f73333b333b3b33bfbbfb3b7f33g13/33f3333fb33733b33faff23eeefeeaaf",
  "f32ee6f76ef6ff6aa2fafaa2f22aa2ff2eeefeefa2f22ffffffbb3f3fffffffeafff2ae2f62aa2f22bb3f3",
  "3ef6f66aa6f22g13/aafaaaaff22ea2f23ffffffe66f66222b3222fb366f6f66666fef222b22222ff2eeef",
  "eef22ff2333b33222f22ffffffeaafaa262b62222b222a2b23ffffff2a6f22g13/22b2222fb22f66f6ff23",
  "a23f67e66323a32323a367f7e66323aaf323a22ffffff767e6ff23e2232fb22323e22ffffff723aa23ffa6",
  "23f3a2f3a3a233f3af23a7e22g13/23a2232fa22723a23f66e67e66e66222e32222e366f6e66222eaf222e",
  "2f222ff2f66e66f2fe22ffffff222e2fffffff622ea2373ff3222f222afe23ff2e222afe22g13/aaefafff",
  "fff622e23f3fb33f77f77ffffff333b377f7f77333bbf333b33333ff3ffffffff3f3f333b33333f3ffffff",
  "f777ff7373b73333b3f3b3b333f3b3g21/3b33ffffff73fb33f22f2fe6ff66a22f32a22f36ef6f66aaffaf",
  "a22f22a22ff2fffffff22f22a22f22afafaafffffff33fb3a62ff2a22f22aa2f23af2f22aa6f22g13/22f2",
  "2a2ff22e22f23f6faf7f7ff77e6fe76a6ff36effe66a6faafe6fe66a6fff6eefeeef6fe26aefbaea6fe26f",
  "fffffe6faa6affa66a6fa2faefa27effe66aefe26g13/6fa26affa26e6fa27f3aa63e7ee6723fa73abaaff",
  "7fff7767eeef23aa6333bfff67eef7f3fe6323ab6323ae63g12/27aa6323aa63ffffff2faf632bee63g13/",
  "3aa6f23fa63f7ef67ffffffe66e6f222a3f222a3fffffff22faafaaaaaf222fff666e6ff2fe2f222b2f222",
  "e2fffffff622aaf373b7ffaaaaf2a2a2f3f3b3f3b7f3g14/22a2f22fa2f733b3ff2fe23e66e66666e7f666",
  "e766f6e662ffeaf222e22222ff2fffffff22e22222f22222e22ffffff622ea22ffef2f66e662a2f232f2f2",
  "22f6e22g13/22e2222fe226f2e23faaaabeeeeeeafaabaafaabeefeeeeaaaaafafaaaaaaafffeeeeeefaae",
  "aaaaabafaaaeaaffffffeaaffaffffffeeeeeeaaaaabafaaaafaeeaag13/aaaaaeefeeeeeeeeff33bf3e76",
  "ef7ffffff232af76f6ef7232aff232aff333ff3676ef7f32ef3232bf3232ef3g12/272af323faf32b2af32",
  "f2af32bfef3g13/32af323faff632afff26ff3e66ef6226af2226af6g19/26ff2eeeefef66ef62f6bf2226",
  "ef2ffffff626af2266af222faf2g12/2a6ff2g13/37bf322faf2ffffff"]

/-- Packed bitset 2 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask2 : Nat := sunMask% [
  "f7fbg22/effffb7fff233bffbbeg35/ag10/3ffff6ffbff3f3bfffbg35/7ffbg14/33bbffffffff32aff33",
  "3bg12/effffeefffebg16/afeffffffffeefefffeeg30/bffffffffeeeg15/77ff7333ff7fffffff3afffa",
  "bbffffbffff7f6ff7ffbg23/2ffeffbfffffffffefefff7ffff7g23/6ffffffefeffffffbfffffffffaafb",
  "bbfbbffffeffffafaffbfaaebbeeffaffffffffbffaffeffag14/abfaffffeffabfefbfeag33/efeeefafa",
  "abf6ff6ffffffff2fa7f73ff7ffffffffafag23/efffffbg17/bfffffffff3fb7fbefbff7ffb7f3ffe7g20",
  "/efffffbfffff7fbffffffff323e37777f77fffffff23eff7e7fe7bbg12/bfff7f7ff7g14/3bag14/e3aff",
  "ff3bb73fffag17/affefaaffafaag146/eff23g13/7ff77fffffff66ffff22fafffffffff7f77ffffeeffe",
  "ff2g14/ag10/22f3ffe2effff7f7ffaeg19/22fffefafbbfbbg13/7ffb33fff3g13/37ff33fffffbffff7f",
  "fffff3g25/7ff7fffffff3g11/3fffbg35/23ffffff7fff33ffffffeffffffffbfffffa6ffffffa6ffef6g",
  "28/a2fffe6fffff376ffag30/66g168/337ffb73fbfffffffff7fbffffffffbffffb7f7fffff7ffbfffbg2",
  "1/7fffff37bff3f7bff7f7fff7bg21/bfffbfbfffbg147/7fff7fffffff73f3g14/7ffffbbbg19/777ffff",
  "7g19/7bf7ff33f3f7fbg31/b7fbg11/7ff3fffffff77ff7f3bbg10/bbg10/bffff7fffffffff7f7g21/bff",
  "fbffff7ffff7fbfff3fbf7f3fff3g23/bffffffffefbafffffffafabfffbbfbfefeffffbbbffffffffeeff",
  "ffffffefffffffefeg17/bbbfffffffffabbfffabffffffffeeefeg17/affaffaffbbfffffff7fffffff33",
  "bb3g16/bff77ff7fffffff7ffff7ffbff37ffbf3g16/b3g12/3fbfffffffff3bff3g17/bbfbfbffffbbfbf",
  "ffffbffffffbbfffbffffffeffffeffffffabfffaabfffaeg10/ag36/bg36/bfffffbfffbg12/af2bf33ff",
  "bf7ffffffff7fff2f3bf2ffeffaefefffff3ff3fffbf7g14/affaffbbffffeffe6g11/2feg20/6g13/6ffe",
  "7ffffff3afab7g13/27affff7b37ffffff7f7f6fff7f7g21/7fa7fffa6fffffffbeffff3f7ff73bff3g22/",
  "aaffafeaffeffeg26/ebfffaabeefaafffffffeeffffeeg23/efffbfffffbfffaeffffffbffffbg29/abef",
  "ff7fbf7g12/33fff7fffffff3fbff3f3b3ffbfffbg12/7ffbfbg14/7ffff7fffff37b3fff7fff7f7f7g32/",
  "bffbbf7ff6fffffffa7eff2b37f7fffeffefbffffafef6fbbfffbg10/6fef6ff2g14/7ff3f7fffffb6f76a",
  "fefffffffffebef6g17/6ffffffaefefebf6fbfffffffff7fff7b7fff7fffffefefffffefff6fefffeeffe",
  "fffffefffffbfeg17/6fffffff7fbg14/beg28/eefefff7fbffffffff3ffb77bbbbg15/3bb77ffffff7g11",
  "/7ffbg22/bbfffbbfffffffff7fff77bbff7g17/7g25/726e3fffff7g13/aaeabfffffff7f6effffff6fff",
  "7g17/6bfffffffffeebafaefaff3ffb3g23/effffaeffbfbg14/6f6e7f777fffefeffefffefffa2ffabbff",
  "fbfffffffffe6e7f7g17/7fe6fffeg16/3f3fffeeag17/3bfafebaffffebfffbbfffffffbfbefafffbffff",
  "eg12/eaafeefffefeeeeffbfeaefeg17/affag13/eafffbffbbffbffbg17/bbfffeeefffffff7fff7g12/3",
  "73bf7ffeffff73bffffeeffffffff6f6eg10/7bf7g19/7beffffffff3f2aff3f7bff2g22/7ffffffffaeff",
  "f6g10/af6ag27/aefffefefffffffff6f6bg23/bfff2fbg14/7bg23/bfeffffffff"]

/-- Packed bitset 3 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask3 : Nat := sunMask% [
  "f7fbg22/effffb7fff233bffbbeg35/2g10/3ffff2ffbff3f3bfffbg35/7fbbg14/33bbffffffff32aff33",
  "3bg12/effffeefffebg16/afeffffffffeefef7feeffffffff7g21/bffffffffeeeg15/77ff7333ff7ffff",
  "fff3afffabbffffbffff7f6ff7ffbg23/2ffeffbfffffffffafafff7ffff7g23/6ffffffefeffffffbffff",
  "fffffaafbbbfbbffffeffffafaffbfaaebbaeffaffffffffbffaffeffag14/abfaffffeffabfefbfeag33/",
  "efeeefafaabf6ff6ffffffff2fa7f73ff7ffffffffafag23/efffffbg17/bfffffffff3fb7fbefbff3ffb7",
  "f3ffe7g20/efffffbfffff7fbffffffff323a37777f77fffffff23aff767f67bbg12/bfff7f7ff7g14/3ba",
  "7g13/e3affff3b373fff2g17/affafaaffafaag146/6ff23g13/7ff77fffffff66ffff22fafffffffff7f7",
  "7ffffeeffeff2g14/ag10/22f3ffe2effff3f7ffaeg19/22fffefafbbfbbg13/7ff333fff37g12/37ff33f",
  "ffffbffff7ffffff3g25/7ff7fffffff3g11/3fff3g34/b23ffffff7fff33ffffffeffffffffbfffffa6ff",
  "ffffa6ffef6g28/a2fffe6ffffb376ffag30/66g168/337ffb33fbfffffffff7fbffffffffbffffb7f7fff",
  "ff7ffbfffbg16/7ffff7fffff37bff3f7bff7f7fff3bg21/bfffbfbfffbg147/7fff7fffffff33f37g13/7",
  "ffffbbbg19/777f7ff7g19/7bf7ff33f3f3f3g31/37fbg11/7ff3fffffff77ff7f3bbg10/bbfffffffffbb",
  "ffff7fffffffff7f7g19/bfbfffbffff7ff7f7fbfff3fbf7f3fff3g23/bffffffffefbafffffffafabffbb",
  "bfbfefeffffbbbffffffffeeffffffffefffffffefeg17/bbbfffffffffabbfffabffffffffeeefeg17/af",
  "faffaffbbfffffff7fffffff33bb3g16/bff77ff7fffffff7ffff7ffbff37ffbf3g14/bfb3g12/3fbfffff",
  "ffff3bff3g17/b3fbfbffffbbfbfffffbffffffbbfffbffffffeffffeffffffabfffaabfffaeg10/ag36/b",
  "g36/bfffffbfffbg12/2f2bf33ffbf7ffffffff7fff2f3bf2bfeffaefefffff3ff3ff7bf7g14/affaffbbf",
  "fffeffe6g11/2feg20/6g13/6ff67ffffff3afa37g13/27affff7b37ffffff7f7f6fff7f777g19/7fa7fff",
  "a6fffffffbeffff3f7ff73bff3g22/aaffafeaffeffeg26/ebfffaabeefaafffffffeeffffeeg23/efffbf",
  "ffffbfffaeffffffbffffbg29/abefff7fbf7g12/33fff7fffffff3fbff3f3b3fbbfffbg12/7ffbf3g14/7",
  "ffff7fffff33b3fff7fff7f7f7g32/bffbbf7ff6fffffffa36f72b37f7fffeffefbffffaf6f6fbbfffbg10",
  "/6fef6ff2g14/7ff3f7fffffb6f76afefffffffffebef6g17/6ffffffaebefebf6fbfffffffff7fff7b7ff",
  "f7fffffef6fffff6fff6fefffeeffefffffefffffbfeg17/6fffffff7fbg14/beg28/eefefff7fbfffffff",
  "f3ffb77bbbbg15/3bb77ffffff7g11/7ffbg22/bb7ffbbbffffffff7fff773bff7g17/7g25/726e3ffbfb7",
  "ffffffff3ffffaaeabfffffff7f6effffff6fff7bg16/6bfffffffffaebaf2efaff3ffb3g23/6ffffaeffb",
  "fbg14/6f6e7f777fffefeffefffefff22ffabbfffbfffffffffe667f7g17/7fe6fffeg16/3f3fffeeag17/",
  "33fafebaffffebfffbbfffffffbfbafabfbbffffeg12/aaafeefffefeeeeffbfeaefeg17/affag13/eafff",
  "bffbbffbffbg17/bbfffeeefffffff7fff7g12/373bf7ffeffff73bffff2effffffff6f6effffffff7f7bf",
  "7g19/7baffffffff3f2aff3f3bff2g22/7ffffffffaefff6g10/2f6ag27/aefffefefffffffff6f6bg23/b",
  "fff2fbg14/3bg23/bfaffffffff"]

/-- Packed bitset 4 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask4 : Nat := sunMask% [
  "g80/eg15/7fffff7g60/7g11/7g25/eg33/efffffffeg57/7fff7f7fff7g29/7g26/eg26/7g23/7fffffff",
  "feg36/eg10/eg43/effeffefffeeg33/efeeg11/7ffffffff7fe7fffff7ffffffffefeg23/eg33/7ff7fff",
  "ffff7fff7g26/eg22/77fffff7ff77fffffff7g28/7ffff7g41/7g184/67g13/7ff77fffffff6eg19/77ff",
  "fffefffff6g14/eg10/6ef7g35/67g34/7g62/7ff7fffffff7g51/77g42/effef7g28/effffe6fffff776f",
  "feg30/66g168/7ffffff7g11/7g53/7fffff7ffff7g204/7ff7g71/7ff7ff7g53/7ffffffff7g46/7g30/7",
  "ffff7fffff7g45/eg47/efffffffeg69/efffffeg19/77ff7g36/7g11/7g234/efeg29/effeeg31/eg11/e",
  "ffeg35/eg16/effffffffefeg17/eg18/eg34/e6g13/7g32/eeffeffefffffeg38/efffffffeeffffeg81/",
  "efefffffff7g13/7fff7g61/7g70/e7fffff7g42/eff6g19/7ffffffeffeffeg39/efeg16/7fff7f7fff7g",
  "24/effefffffefffffffeg25/7g46/effeg14/7ffff7g42/7g41/7fff77g22/7g25/7eef7fffff7g27/eg2",
  "9/eg10/eefefefffffffff7g23/efffffeg19/effeg17/eg48/effffeg45/efeffffffeg18/eg26/efffef",
  "feeffffffeffeg17/eg17/eg36/eeg38/7g16/efeg34/7feffffffff7feeff7g37/eeg16/eeg27/eg16/7f",
  "eg28/6g43/effffffff"]

/-- Packed bitset 5 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask5 : Nat := sunMask% [
  "g32/7fff3ffbg40/eg15/7ffbff7ffbg39/7ffbg14/73fbffffffff73ffff3g19/eeg21/efefffffffffef",
  "efffeeg30/bg26/77ff7333ff7fffffff3afffbbfffffbffffff6ff7ffbg23/6fffffbg20/7g23/7g25/ab",
  "fbbbfbg10/afaffbffbfbfffffeffffffffbffbg28/effabfefbffag33/efeeefffaaff6ff7ffffffff7fe",
  "7f7fff7ffffffffafeg23/eg33/3ff7fbeffffffff7f3ffe7g20/eg11/7g11/73ff7777f77fffffff33fff",
  "7fffffbbg12/bfff7f7ff7g14/7g17/3bffff7fb73fffbg17/bffffbbg155/27g13/7ff77fffffff66ffff",
  "3ffbfffffffff7f77ffffeffffff7g14/eg10/22f3fff2eg10/eg19/67fffffbg24/3fff3g13/37ffbbg17",
  "/3g36/3g11/3g39/23g10/73g15/bg17/ef6g28/efffff7fffff77fffbg30/66g170/7fff77fbfffffffff",
  "7fbffffffffbfffffff7g34/7fffff77fff7f7fff7f7g30/bfffffbg151/7ffffffff3f3g19/bg21/77g32",
  "/3f3f7g34/7g13/7ff3ffffffff7ffff3bg23/bg14/7f7g30/7ffff7fffff7fffffbfff3g35/efffffffff",
  "afffffbg11/bg19/eg39/afbfffbfffffffffefffeg17/afffffag156/bfffffffbfffbg18/bbfffbabg52",
  "/bg36/bg24/affbbg22/bffeffeffeg29/efffffbg21/afeg20/eg13/6ffeg26/67g17/7g29/7fffffffef",
  "ffffffbfffff7f7g31/efffffeg38/bg58/bg48/7fff7g12/77fff7g12/7fffbffbg19/bg21/7ffffff7bb",
  "fff7fff7f7f7g35/bg14/7fffff77g41/7ff7g14/7ffff7g59/6g11/7fff7b7fff7fffffffeg19/efffffe",
  "fffffbg27/7fbg14/bg36/7g15/7g42/7g41/7fff77ffff7g17/7g26/66f7fffff7g27/6fffffff6fff7g1",
  "7/6g11/ebafaffbfffffb3g23/effffbeffffbg17/e7g16/eg26/7g19/7feg21/7f3fffffbg17/7ffefebe",
  "ffffefffffbfffffffffbefbfffbg22/effffffeeeffbfebg20/eg24/bffffffbg17/bffffeeeg24/3f3bg",
  "28/6eg10/7bg22/bfffffffff3f2aff7f7bff2g32/efff6g12/7bg27/ag16/7ffbg23/bfff2fbg14/7g24/",
  "bfeffffffff"]

/-- Packed bitset 6 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask6 : Nat := sunMask% [
  "g176/bg66/eg61/7g78/efeg32/6ffffffefeg17/eg11/effffffeg28/eg25/efffffeg40/eeg11/7g10/e",
  "7g16/eg142/bg32/7g16/bg15/bfffffffbg35/bg149/23g26/eg19/77ffffffffeffag26/af3fffaeg30/",
  "22fffeg96/7g59/23g10/77g30/effef7g28/effffeefffff37effeg30/66g536/bf3fffbg131/bg11/bg5",
  "9/efffffffbfeg35/efeg19/bfffffffffafbfffbg31/afffffafffbg19/7g36/7g11/3g16/bg15/bg41/b",
  "g27/effffeg113/bg14/eg33/eg37/bfffffeg38/6g27/ef7g15/eg18/6g35/eg46/efffffeefffffeg27/",
  "bg18/eeg39/bg47/befffffff7g59/bg28/bg47/bg15/eff6ffffffffeg31/7ffffffeg26/eff7efeg31/7",
  "fffffffefeg20/7g30/eg16/eg72/effeg18/7g69/bfffffbg37/7g27/ef7g34/effffff7g33/efbg11/bg",
  "51/eeffffffffefeffefffeg48/effffeg18/bg23/bbfffebfffffebg170/efffffbg15/eg37/beg10/aeg",
  "40/aeg64/eg72/effffffff"]

/-- Packed bitset 7 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask7 : Nat := sunMask% [
  "f7g34/e3fbg51/3ffffeffbffffbbg39/7g17/bfbg10/bbg29/bg35/eg41/eg15/7fff7bbg16/eg13/eff7",
  "g42/efeg32/6ffffffeg18/abfbbbg12/afbfffffaeg15/bffbg28/effabfefbffbg33/efeeefffaaff7ff",
  "7ffffffff7fe7g14/ag101/eg11/7g10/b2beg15/abffffeg27/7g16/eg15/baffffbfbg26/efaaffffaag",
  "149/23g25/eeffff6ffag11/77g11/3g25/2afbfffaeg30/23g25/7fff7g19/7fff7g10/7g32/7ff7g59/3",
  "3g10/73g21/a6fffffffeffff6g28/effffe6fffff37fffbg30/66g175/bfbg11/bg51/7fffff3fbg199/7",
  "ffffffffbf3g41/77g32/bf3fffbg49/7g13/bbg38/7g27/bffff7ffffffbfffffbg40/effafffffffafaf",
  "fffbg32/eg39/afbfffbg31/affaffag19/b3bb3g16/bfff7ff7g12/7ffbff3fffbf3g32/bg42/bfffffff",
  "bffffffbbfffbg18/ebfffeg17/bg36/bg36/bg22/efabffbffbg14/effbf6ffffffefeg12/bg22/bbffff",
  "eg38/6g25/efabg14/efbfffffbb7g45/beg46/aefffffeffeg29/ebfffebffeg11/eg39/bg11/bg40/7ff",
  "f7g12/bbg13/bffffff3g22/bfbg19/7fffffffb3g47/bg14/7eff6g18/eg48/7ffffffeff6efeg38/eeff",
  "ffff6g11/7fff7bg22/7ffffffeffeg11/bg27/7fbg44/effeg39/7ff7g89/7g26/2ef3g19/effag10/eef",
  "fffff7g32/eebbfaffbfffffbbg28/afffffbg14/efee7g20/bg20/7g23/eg21/bfbg23/3bfffebeffffeg",
  "163/bffbg10/bbfffffeg56/bfabfffffbg25/7fffffffffefff6g13/bg47/bg27/2fbg39/bfeffffffff"]

/-- Packed bitset 8 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask8 : Nat := sunMask% [
  "fffbafff6f6fffffffbfabbfffffff3f7fef2ffb2fefeg11/bf7f3ffb3g27/af2f6ffb7f6f2b6fff6g17/b",
  "f3f2fff3feffbaff76fbff7ffef3f7ffffbbfbfffffffbf2faf33ffbg14/3ffffbbffbg17/efffffffffef",
  "ef3fafefffffff3f7fbg14/bbfbg20/76f66e77f76abafbfffffff23bfffabffaaafffff7f6ff6ffff7g20",
  "/7ffffffbffff72f2fafafef6fff663f7f3bg13/7ffafffffffefffeffebafffffffffbffbbbfbafffffff",
  "fbafbafbafaebfffffefffffffbbffbbbffbg23/effabfefbefaeg27/bfffbefaaefafaaff6ee67e7fe6fe",
  "7ee77ebafffffffff2aafef2fff63g14/bffbfbg17/effeff7bf7fffffff2eaf7fefae6f2fee63g19/efe6",
  "feaffeff7faffef7f6f263e37eg11/223baf66ff67abbg15/337f37g13/6ffeg14/e3a7fff3f272ffe27g1",
  "3/abfffaafaaffafaag146/effabfeefffbaaabffeeeffffffffbeebafbafaag14/bfffbbbffbg14/eg11/",
  "bbbbfffaaefffaaefbfeg19/afbffbbbg11/7f7ff77f77f33bfffbfffffff3f7fbf37ff33ffffff77ff7ff",
  "7fff3f7ff3g31/3f7f7fffffff3f7f73g13/7ff3f3fff37ffffbff7ff77f7fe66a7ff73g12/affbfff7fa6",
  "3ffffffe7fff6g25/7ffeff7ff7ffffb37bffbg27/7ff6g15/bbbffeefeebbfbffafaabfffffffaabbafbb",
  "ffbbeaag42/beffaefafeeafefefaaaag20/bfafaafaaafffbbffffffff7ffff333ffbbbbbbffffffff7fb",
  "ff37fbbbbfbfff777fffffbffbbbffbg14/7fffff73ffff33bff7f7fffffffff3f7fbbg14/bfbf3ffbfbff",
  "fbbfffff7g12/bg22/3bbfbg11/bfffbfff7g21/bfffffbf3f3fffff7fbf3f3ffffbg14/bf3fbffffbffff",
  "bffffee7ffffeefffe36bfffbfffffff6fffefaffebfeg15/737fff77g16/eg11/3f2fff6g29/6fbffffbe",
  "ffefffffb3fffffff33bf3fbbfbg21/bbfff77fffff7ff7f33fb3g14/7ffffffbbfff7bb7f7fbf7f7fbbbf",
  "3fff3g23/3ffffffffeafefeeefefaaafbfaaafffffffffaaafefaaffafefafffffffeg32/eaffffaafaff",
  "eafefefbfafefefeg14/affaffaffaffbffffffbf3bf7ff773fbb3fbbbbbfffffff3fbbbf77ff7fbbbfff7",
  "7fff7f3bff333fb37g13/7g16/3fbb7fffffff7fff33g13/3bfbffffffffbfbfffffff3effffebbfff3g12",
  "/bbffffabfffaabg11/bfffbg31/bffffbg35/abfff2g12/ef6ffe6f2ff2ag11/6f7ffffffff2bfbfffefe",
  "g11/7ff7g20/2fffffeffe7g11/6f6ff7g14/bg16/67fe7fe7ff6g18/bebfaff7ffa2ffffff767fffffbff",
  "3b7ffb7g13/6ffffffffefff3faf3e7fef7f3ff23f7fa2g13/6ffef7fffa2feffaff77f7ff77f77bfbffff",
  "bbfbfffffff373ffffbffbfbbfffff7ff77fbfffbg19/7fffff73fffff3f773fff7fffbff33fff37g14/bg",
  "13/bff7fb37g24/333bbf33ff3fbbbg13/7f33fb37g13/7fffff7bfffff3b3f7f7f7f7f7f7g21/bfbfffff",
  "fffbfbbfff6feff6ff76f7ff7g13/eeffeff6ff67fefffefffffff7ff7ff77f77g13/7fffff66ffffe6f66",
  "eeefefffffefef6f6eg13/6ff6fffff77eeffeff6fafff7ff77f6ff76afffbfffffffaeffafffff77fefff",
  "eeefeeff7ff7fbffbg23/beff6fb2g10/eeeffff27g13/6ffafafff26ffffffffeeefffeeff6ffeg14/6fe",
  "feff7ff7fffffffefeefff7ffff77ff7g23/6fffffefffffff7fef6f7fff7g14/7ff6f7fff7g20/a2f3fba",
  "abffffffff2fffafeffaffaaafff7e6eeff3ff7f737b3g14/6ffefffbbfffeebaf2e3b6fff3b3fff7f3g14",
  "/abfafaffa6ffbfbbg13/66ee7feeefffffffffafffaf33ff3beefffefffffffbbffb3b7f3g14/effeg13/",
  "2eff6f6f2f23ffffbg14/abf2f2afe22efffeffeabafeeeeeeafaafbafaabfffffffafabefbffaafeeefff",
  "eefeeeffbffbfbg17/eg11/eefeebfbbffffeaeaffffbbg13/abfaffffeeeffffffff3g15/bfbbg22/bfff",
  "7g11/7f7g23/7fffffffff7f3bff7f3bff3g19/bg12/bfff6fffff7ffff3f7bfbeefeg21/afffeeefffef7",
  "ffff7ffbg21/efbfff2fbfeg12/6f7ffbg13/7ffff3bfbfbffffff"]

/-- Packed bitset 9 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask9 : Nat := sunMask% [
  "fffb2fff6f6fffffffbfabbfffffff3f7fef2ffb2fefeg11/bf7f3f7b3g27/2f2f6ffb7f6f2b6fff6g17/b",
  "f3f2fff3feffbaff76fbff7ffef3f7ffffbbfbfffffff3f2faf33ffbg14/3ffffbbffbg17/efffffffffef",
  "ef3fafefffffff3f7fbg14/bbfbg20/76f66e77f76abafbfffffff23bfffabffaaafffff7f6ff6ffff7g20",
  "/7ffffffbffff72f2fafafef6fff663f7f33g13/7ff2fffffffefffeffebafffffffffbffbbbfbafffffff",
  "fbafbafbafaebfffffefffffffbbffbbbffbg23/effabfefbefaeg27/bfffbefaaefafaaff6ee67e7fe6fe",
  "7ee77ebafffffffff2aafef2fff63g14/bffbbbg17/effeff7bf7fffffff2eaf7f6fae6f2fee63g19/efe6",
  "feaffeff7faffef7f6f263e37eg11/223baf66ff67abbg15/337f37g13/6ffeg14/e3a7fff3f272ffe27g1",
  "3/abfffaafaaffafaag146/effabfeefffbaaabffeeeffffffffbeebafbafaag14/bfffbbbffbg14/eg11/",
  "bbbbfffaaefffaaefbfeg19/afbffbbbg11/7f7ff77f77f33bfffbfffffff3f7fbf37ff33ffffff777f77f",
  "7fff3f7ff3g31/3f7f7fffffff3f7f73g13/7ff3f3fff37ffffbff7ff77f7fe66a7ff73g12/affbfff7fa6",
  "3ffffffe7fff6g25/7ffeff7ff7ffffb37bffb7g26/7ff6g15/bbbffeefeebbfbffafaabfffffffaabbafb",
  "bffbbeaag42/beffaefafeeafefefaaaag20/bfafaafaaafffbbffffffff7ffff333ffbbbbbbffffffff7f",
  "bff37fbbbbfbfff777fffffbffbbbffbg14/7fffff73ffff33bff7f7fffffffff3f7fbbg14/bfbf3ffbfbf",
  "ffbbfffff7fffffff7ffffbg22/3bbfbg11/bfffbfff7g21/bfffffbf3f3fff7f7fbf3f3fff7bg14/bf3fb",
  "ffffbffffbffffee7ffffeefffe36bfffbfffffff6fffefaffebfeg15/737fff77g16/eg11/3f2fff6g29/",
  "6fbffffbeffefffffb3fffffff33bf3fbbfbg20/bbbfff77fffff7ff7f33fb3g14/7ffffffbbfff7bb7f7f",
  "bf7f7fbb3f3fff3g23/3ffffffffeafefeeefefaaafbfaaafffffffffaaafefaaffafefafffffffeg32/ea",
  "ffffaafaffeafefefbfafefefeg14/affaffaffaffbffffffbf3bf7ff773fbb3fbbbbbfffffff3fbbbf77f",
  "f7fbbbfff77fff7f3bff333fb37g13/7g16/3fbb7fffffff7fff33g13/3bfbffffffffbfbfffffff3effff",
  "ebbfff3g12/bbffffabfffaabg11/bfffbg31/bffffbg35/abfff2g12/ef6ffe2f2ff2ag11/6f7ffffffff",
  "2bfbfffefeg11/7ff7g20/2fffffeffe7g11/6f6ff7g14/bg16/67fe7f67ff6g18/bebfaff7ffa2ffffff7",
  "67ffff7bff337ffb7g13/6ffffffffefff3faf3e7fef7f3ff23f7fa2g13/6ffef7fffa2feffaff77f7ff77",
  "f77bfbffffbbfbfffffff373fffbbffbfbbfffff7ff77fbfffbg19/7fffff73fffff3f773fff7fff3ff33f",
  "ff37g14/bg13/bff7fb37g24/333bbf33ff3fbbbg13/7f33fb37g13/7fffff73fffff3b3f7f7f7f7f7f7g2",
  "1/bfbffffffffbfbbfff6f6ff6ff76f7ff7g13/eeffeff6ff67fefffefffffff7ff7ff77f77g13/7fffff6",
  "6ffffe6f66eeef6fffffefef6f66g13/6ff6fffff77eeffeff6fafff7ff77f6ff76afffbfffffffa6ffaff",
  "7ff77fefffeeefeeff7ff7fbffbg23/beff6fb2g10/eeeffff27g13/6ff2fafff26fffffff7eeefffeeff6",
  "7feg14/6fefeff7ff7fffffffefeefff7ffff77ff7g23/6fffffefffffff7fef6f7fff7g14/7ff6f7fff7g",
  "20/22f3fbaabffffffff2fffafaffaffaaafff7e6e6ff3ff7f737b3g14/6ffefffbbfffeebaf2e3b6f7f3b",
  "3fff7f3g14/abfafaffa6ffbfbbg13/666e7feeefffffffffafffaf33ff3beefffefffffffbbffb337f3g1",
  "4/effeg13/2eff6f6f2f23ffffbg14/2bf2f2afe22efffeffeabafeeeeeeafaafbafaabfffffffafabefbf",
  "faafeeefffeefeeeffbffbbbg17/eg11/eefeebfbbffffeaeaffffbbg13/abfaffffeeeffffffff3g15/bf",
  "bbg22/bfff7f7fffffffff7f7g23/7fffffffff7f3bff7f3bff3g19/bg12/bfff67ffff7ffff3f7bfbeefe",
  "g21/afffeeefffef7ffff7f7bg21/efbfff2fbfeg12/6f7ffbg13/7ffff3bfbfbffffff"]

/-- Packed bitset 10 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask10 : Nat := sunMask% [
  "ffffffffeg23/7fff2ffbg23/bg32/6fffff7f3bg26/6g12/76fbfffffeffffffffbg12/3ffff7g17/7g26",
  "/efffffffffefefffeg28/bffbg21/7ff6f77ff7bbbfffffffff23bfffafffffafffffff6ff7g32/bfffff",
  "bfffffffff7ffff7bg18/7g18/bg10/bffbbbfbfffffffffbafbffbefbebfffffefffffffbbffbfbg26/ef",
  "fabfefbg44/baffefffffffe7ff7fe7g13/bag29/bg17/eg16/beffffffff7f3ffe7g20/eff7ffffffff7f",
  "fffff7ffff73f37g12/b33fff7fffffbbg16/737ff7g32/3fffff3fb73fffbg14/bffffbbfbbg152/effaf",
  "ffeg22/eeffffeffag14/bfffbfbg29/bbfbfffaeg10/eg19/efffffbbg17/7f77f77bfffbfffffff3f7ff",
  "f37ffbbg10/7ff7fff7g36/3g11/3g18/7g14/bg11/77ffff73g15/bfffffa7bg11/6g34/7ffffb37bg33/",
  "7g170/77ffbg13/7g18/7ffffffffbg19/7fffff7fffff77fffff7g38/bg161/efffe3eg24/eg15/737fff",
  "f7g28/3f2g35/bffffbfffeffffff3ffffffff7ffffbbg23/bg11/7ff7f77g29/7ffff7fffff7fffffbfff",
  "3g23/3fffffffffafefefefffffafffbfbfffffffffafag11/efffffffeg39/afbfffafffffffffefefeg1",
  "7/afffffag157/effffefbfffbg18/affffaabg47/bffffbg35/abfffeg12/ef6ffeff6ff7g12/6f7fffff",
  "fffeffffffffeg14/7g20/eg21/6feg34/77g27/bfbfffffffbbffffffff7fffffbffbf7g17/7g12/3fff3",
  "fffff7f3ffbg19/7ffff7fffbbffffbg20/bbfbg17/bg14/bg30/bfffffbfffbg15/bg29/bff7fff7g30/b",
  "fff3ffbg16/7ffbg21/7ffffff7b3fff7fff7f7f7g35/bg14/7g48/7ff7g13/7fffff7g41/7fffffffff7f",
  "ffffff6ffffffff7ff6ff77bfffbffffffffeffffffff7ffefffefffefff7ff7ffffbg27/6fb3g79/7ffff",
  "fffff7g14/7ffff77g40/7fff7fffff7g14/7ff7g26/a6f3fbg17/effag10/6eefffff7f7b7bg15/7g12/e",
  "bafafffffffff3g23/efaffa6ffffbg16/ee7g62/effeg21/3f37ffffbg17/7ffffebeffffefffbfbfefee",
  "feffbefbffbbg14/bffeffefeffffffeeeffbffbfbg17/eg11/eefeebffffffffbffffffbg14/bffbffffe",
  "eeffffffff3g15/bfbbg40/7g33/7f3fff7f7bff3g36/6g13/bfbg25/afffefffffff7ffff7ffbg23/bfff",
  "2fbfeg12/6g18/7ffff3bfffbffffff"]

/-- Packed bitset 11 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask11 : Nat := sunMask% [
  "fffbg32/2ffbg56/6fffff7ffbg32/effbfff7fffff7g47/7g40/7g11/3g18/bg23/7fffef7fffeg18/ag1",
  "6/eg37/7g35/7g29/bfffbg18/bffafbg19/bg29/affffbffeg39/efafffeffffe7fffff7g22/2g24/bg34",
  "/3g11/6g24/efffffbfffff7fbffeffffff6fef7g18/6ffff7g55/efefffffff76g23/eefeg153/efffffe",
  "fffffafeg23/eg21/bg29/bfffffffeg37/bg19/7fff7g23/3g13/7fff7g36/bg11/bffffbg23/7g13/7fe",
  "f6f7fff3g21/af3g11/6g25/7fffff7fffffffbf7bg60/bfbg20/bffffbg45/bfffbg13/bfbg25/bfbfbff",
  "fbg15/3fffbg23/bg37/7fffff7fffff3g45/bg23/bg78/7fffff7fffffbffffbg33/eg11/ef6g47/7g30/",
  "2g40/beffeg15/3g41/7fffff7g29/7ffff7fffff7fffff3g71/bg257/effffefbfffbg18/affffag49/bf",
  "fffbg35/effffag12/effffefffffeg47/7g42/6g275/bg11/bg186/7fffff7g41/7fffffffff7g13/7fff",
  "ff7g41/7fffffffff7fffffff7fffff7fff7f6fff7g23/7fffffffffefff7g35/6g107/7fffff7g40/7fff",
  "ff7g18/7g29/bg22/effag21/3g17/7fffffffbfffffbff6g35/effafffbfbg17/eg25/bg65/bg27/efag1",
  "2/eefffeg24/bg16/efffffffbg29/efffebg10/bfffffbg13/bfffffffffeg102/7g11/3g36/6fffff7ff",
  "fffffbg39/7g31/bfffffbg19/bg13/7ffff7bfbfbffffff"]

/-- Packed bitset 12 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask12 : Nat := sunMask% [
  "ffffffffeg11/eg15/effbg23/bg38/efabg39/7eg16/bg17/3g23/bg30/eg59/7ff7f77ff7bbeg29/6ff7",
  "g53/eg38/bg10/bffbbbffag17/aeg47/effabfeg38/efaaefffaaff7ff7fefffffe7ff7ffbg41/bg20/ef",
  "f7ff7g13/eg30/eg11/7fbffff7fffb63ef7g19/eg23/37f77g13/6ffeg21/bfbg26/efaaffffaag149/ab",
  "fffffffeeefffeeeg15/affag20/bg29/bbfbfffffffffeeg24/ag24/7f77ff7g19/7g14/7ffffffff7ff7",
  "g84/7fffefeaffff3g21/aefffffffeffff6g28/eg11/b7g204/b37ffffbfbg28/7g10/bg17/7fffff7fff",
  "ff37bg41/bfffffbg151/7fffffefffe36g18/effeg18/77ffff77g28/7g46/effffffbg13/bbg41/3g17/",
  "7g11/7g12/bg40/eafefefefffafafffaaeg31/eg39/afbg35/affaffag18/7bfbb3g20/7ff7g12/7fffff",
  "7f3fb7g76/bfffffffbeffffebbfff3g18/ebfffeg90/ebg16/ef6ffeef2fffag29/efeg14/7g20/afffff",
  "eg59/7ff7g28/e7ffffffff7ffffffff7f7g17/6ffffffffeg47/efffffeg38/bg48/bfffffbg11/bg37/b",
  "g147/6ffffffffef7g27/7g20/7g16/7fffff7efffff6ff6g42/effffff6fbfffffffff6ff76afffbg17/7",
  "7ffffffeffeeg10/bg24/eff7fb2g12/eg22/eg15/effffffefffffeg21/7ff7fffffffefeg10/7g26/eff",
  "fffefffffffffeg25/6g26/bef3fbbg16/effag10/6effffff7ff37f7g14/7g11/eebbg10/bbg25/effag2",
  "0/eeee7feeeg19/bg23/7g14/effeg23/bg23/3feefebeefffeg290/6g10/bf7bg37/efffffffffbg27/2f",
  "bfeg37/bg10/"]

/-- Packed bitset 13 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask13 : Nat := sunMask% [
  "g96/6fffff6g42/7g53/7g71/bg23/7fff6f7fff6g23/eg11/6g37/7ffffeg10/7g49/bfffbg21/afbg49/",
  "afffffefeg33/efafefffag15/7g47/bg23/7g10/6effffefffff7g24/eg11/7fbffeffffff6fef7g61/7g",
  "17/efefffffff76ffef7g18/eefefffffag159/afag23/ag39/eg11/bfbfffffefffffag29/bg159/7fef6",
  "fffff3g21/af3ffffffe7fff6g25/7fffff7fffffffff7g205/3g35/7g29/7fffff7fffff3fbg41/bg155/",
  "eg11/ef6g21/eg25/7g30/6g41/effefffffbg51/7fffff7g17/7g11/7ffff7ffffffffbff7g36/effffee",
  "fffffag71/efffffafffffeffffefffffeg18/afffffeg159/beffffefbfff3g23/ag49/bg40/eg17/efff",
  "fefffffeg47/7g42/6g46/7g29/7g17/7f7g17/7g27/7fffff7g13/7g23/7g71/7fffff7g209/7fffeg29/",
  "7g37/7fffff7fffffffff6eg11/effffeg13/7g17/7fbfff7fff7f6fff6g23/7ffffffeffefff7g35/6g13",
  "/efeg19/6ffffeffffeg15/eg38/eg59/7g48/bg25/ag11/efffffffffbg25/bfffefbffeeg29/effffeff",
  "ag21/efeg25/bg37/eg22/6ffffbg19/effffeffefeeg294/6fffff7fffffffbg33/efffff7g29/effffff",
  "fbg33/7fffffbfbffffffff"]

/-- Packed bitset 14 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask14 : Nat := sunMask% [
  "ff0f0f6f4f4f2f2f4fffffff7f7ff33f0f422f0f0fffffff6f4ff13f9f1f2fff4ffffff0ffff482f0ff33f",
  "ff122f0f04ef6f40ff0f0ffffff22f0fffafff8c6f4ff53f1f18af8f807f4f0fffffff3f4f2ffffffdbf5f",
  "f8bfcfcf3f4f0g12/83f6f1f3fff053f4f203f6f00bf4ff2ff5f083f4ff0ff4f0f3fff08ffff033f4fffbf",
  "ff08bfcffffffff8bfff882f4f8c6f4fcf2f0f8fffffffff5ff82f0fc82f0f8ffffffcff0f893f1fff2fff",
  "8fffffffff8fa82ffffa2f1f882f0ffaffffa82f0f89ef4f8a2f2fff6fffc82f0ffffffff9afff8ffffffe",
  "efefefbfffafffffffbfbffaafafeaafafaffffffaafffbbbfbfbfffffafafafaaafafafafaffaffffaaaf",
  "afaaffefaaefafbfefefafffffffafffaaafafffafafaaafafa02f6f446f6f4f6f6f4ffffff53f3ff22f2f",
  "646f2f0g12/9ff3f1g12/03f2f002f2ff62f3f002f2f03ff7f102f2f5cef6f033f3fffefff882f2ff46fff",
  "08afbf902f1ff4ef6fff6f0f4g12/02f0f402f0f4ffffff0ff0ff02f2f5f2fff65af0f4b3f3f7f3f0ff22f",
  "1f40ef0f5fef4f402f0f4cef4f623f0ffffffff86f0ff46f4f4ffffff1ffff15ffff5fff1f1ffffff7ff3f",
  "f9ff1f51ff1f1g12/1ff1f1ffffff5ffff11ffffffff3ff3ffff11ff1f11ff5f3ffffff9ffff33ff9fffff",
  "ff99ff1ff7ff1f19ff9f9fafffffefefefafafafffffffbfbfffefefefafafafffffffafafafafafbfafff",
  "bfffafafafafafag13/afafefefafefffafefefbfbfbfffafffffafafffafafafafafa1bf1f0fffffff3f3",
  "f2g12/47f5f4f3f9f0ffffff03f1ff67f5f5f3fff0fbfbfa27f3f21ff1ffbbf9f80ff1f02ffff547f5ff9f",
  "f5f073f1fff3fff283f1fff3fff0fbf9f8ffffffc6f4f4f2f6f0ffffffd3f5ff83f4f482f4f0ffffff82f5",
  "f092f5f1f2fff0ffffffc6f5f482f4ffa2f7f882f4f08ff5f0g12/a2fffff3ffffc2f4ffd3f5f18ffcf89a",
  "fcf8cffffcg12/dbf9ff8af8fe9bf9fbffffff8ffcfc8ff8f9fffff8daf8f89afffa8bf8fffaf9f88afcf8",
  "9efff88af8f8ffffffaff8fffafff98af8ffcaf8f88af8f8g11/dfbf9f9fffffffffdfffbf9fdfbf9f9fff",
  "ffffbfbfdfbf9fffbfff9fbf9f9fffffdfbf9fffbf9f9fbf9f9fffdfdfffffffffdf9fbf9fffffff9fff9f",
  "ffff9f9fbf9f98ff8f85ff4f4fff2f0ffffff5fffff0ff0f63ff2ffffffff0ff8f00ff0f1fffff47ff2f20",
  "ff0ffaff8ffaff1f81ff3f10ff4f00ff0f08ffcf86ff0fffffff08ff0ffffffff8ffcff0ff4f2fffffffff",
  "4f6ffffff5ff9ff0ff8f60ff0f2ffffff1ff1f28ff8fbfffff75ff0f6fff2f22ff2ffffffff0ff0f20ff4f",
  "2ffffffcff4f22ff0fffffffbfff4ff5ff1f38ff8fa12f0f04ef5f5f2f5f0ffffff7bf1ff02f8f6g12/02f",
  "1f002f0fff2fff053f1f12af0f802f0ff22f1f002f0f00ff4f80af0f09ff5f3f2f0fff2fff282f0fff6fcf",
  "88af8f803f0f047f4fcf3f4f0ffffff53f9ff23faf683fff0ffffff03f0f48bf8f9f7fff553fff003f1f01",
  "3f0ffabf9f803f0f40ff5f003f0f88ffcf067f4fff3fff4f3f2ffffffff8bf8f883f0f1cefcfdf2f0fffff",
  "ffff3f3ff02f0ff46f4f5ffffff26f0f12af2f3f2fff952f0f112f0f106f0ffffffff22f0f54ef4f102f0f",
  "1fff5f166fcfff2fff182f1ff53f3f19afff982fff8c6fffcf2fff8ffffffd3ffff82fffc8afff8ffffff9",
  "2fff882fffffffff8d2fffff2fffaffffffa2fff882fff89ffff9ffffffcefff9b3g16/cffff8g12/4ff5f",
  "4fff4f4ffffff5ff5ff4ff4f4g29/45ffcf54ff4f4cffcff6ff5ff5ff5f5fff4f44ff4f4eff6fffff5ffff",
  "fff4cffcfffff5f4dffcfc13fff157f5f5fff5f5g12/9bfdfd13f5f1ffffff1bf7f13bf7f3f3fff153fdff",
  "53f5f1f3f5ff33f5f913f5f55ff5f5fbf5f1bff7f333f5fffbfff193f5ff53f5f1bbfffbb3f3ffd7f5ffff",
  "f1ffffffffd3f1ffd7f5ff93f1ffffffff93f1ff9bf9fff3ffffd3f1fffffffff3f1ffb3f9ffdff1ff9ff5",
  "ff93f1ff9ff5fff7f5fffbffff9ff1ffd3f1ff9bf9ff13f1f9cefcfcf6f0f0ffffff53ffff22f2f682f0f2",
  "ffffff0af0f006f0f1f2fff477fcf4f6f4f446f4ff33f1f102f0f02ef4f502f1f0cefff02ff0fff2fff2ab",
  "f8ff42f6ff8af9f88bf9fad6f5f6f2f1f2ffffffd3f1ff8af9fef3f1f3ffffff82f3f283f1f3f2fff2d2f1",
  "f28ff1f293f9ffb3f1f3f6f7f6cff5f68ef9fb8efffaaaf3fff2fff2b2f3ffd7f5f79bf9ff22f2f046f4f6",
  "f2f4f0ffffff53f1ff0afff456f5f4ffffff82f0f002f0f9f2fff172f2f002f0ff12ffff22f1f0a2f7f30e",
  "f4f222f0f0dff5f122f0ffffffff82f0ff42f0f2ffffff22f4f056f4f4f2f4f0ffffff53f5ff67f6f612f6",
  "f0ffffff8afef802f4f1f7fff452f5f002f4f48afeff66f5f402f4f0ffffff02f4f09ef4f022f6fff6fff4",
  "82f4ff46f4f0fffffffafffa46f6f4f3f2f0g12/06f2f6c2f2f8fffffffff2f016f6f1f2fff052f2f002f2",
  "f003f2fff2f3f402f2f06efff283fff08ef7ff62f2fff2fff082f6ff42f2f08bfafa22f2fa57f5fdf6f5fc",
  "ffffff5bf1ff02f1fc02f0f8g12/8af8f9fafffa72f0f88afcf812f0ffffffffcff4fe0ef4ff02f0f88ffc",
  "f922f8fffffffcf2f0ff4ff4f88ef8f892fff4c6fff4f2fff1fffffff3ffff87fff482g10/86fff08ffff1",
  "f2fff0d6fff4c6g10/bffff186fff09ffff0f2fff08efff0aafffffafff0ffffffc2fff0ffffff0fffff4f",
  "f4fffff8ffffffff5ff1ff2ff2ff0ff0ffffffff2ff2ff1ff1g14/0ff0ffffffff3fffff0ff0ff0ff4ff0f",
  "f0ff9fffff2ff0ffffffff8fffff4ff0ff9fffff02f0f446f4f4fef8ffffffff53f1ff46fff4g12/02f0f1",
  "86f4f1fffff052f0f402f2f882f2ff22f1f05ff3f32ef6f2ffffff8ef4f022fffff2fff2f6f4ff53f9f18b",
  "f8f8"]

/-- Packed bitset 15 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask15 : Nat := sunMask% [
  "ff0f0f6f4f4f2f0f0fffffff7f5ff02f0f402f0f0fffffff6f4ff13f1f1f2fff0ffffff0ffff002f0ff33f",
  "ff102f0f04ef4f40ff0f0ffffff22f0fffafff8c6f4ff53f1f18af8f803f4f0fffffff3f4f0ffffff53f5f",
  "f8bfcfcf3f4f0g12/03f4f1f3fff053f4f003f4f003f4ff2ff5f003f4ff0ff4f0f3fff08ffff023f4fff3f",
  "ff08bfcffffffff8bfff882f0f8c6f4fcf2f0f8ffffffd7f5ff82f0fc82f0f8ffffff8ff0f893f1fff2fff",
  "8fffffffff8f882ffffa2f1f882f0ffaffffa82f0f88ef4f8a2f0fff6fffc82f0ffffffff8afff8ffffffe",
  "efefefafffafffffffbfbffaafafeaafafaffffffaafffabbfbfbfffffafafafaaafafafafaffaffbfaaaf",
  "afaaffefaaafafafefefafffffffafffaaafaffeafafaaafafa02f2f046f6f4f6f6f4ffffff53f3ff22f2f",
  "602f2f0g12/1ff3f1g12/02f2f002f2ff22f3f002f2f01ff7f102f2f08ef6f033f3fffafff882f2ff42fff",
  "08afaf802f0ff46f4fff2f0f4g12/02f0f402f0f4ffffff0ff0ff02f0f5f2fff452f0f433f3f7f2f0ff22f",
  "1f402f0f4fef4f402f0f4cef4f422f0ffffffff82f0ff46f4f4ffffff1ffff15ffff5fff1f1ffffff5ff1f",
  "f1ff1f51ff1f1g12/1ff1f1ffffff5ffff11ffffffff1ff3ffff11ff1f11ff5f1ffffff9ffff13ff1fffff",
  "ff99ff1ff5ff1f19ff9f9fafffffefefefafafafffffffbfbfffefefefafafafffffffafafafafafbfafff",
  "afffafafafafafag13/afafefefafafffafefefafbfbfffafffffafafffafafafafafa03f1f0fffffff3f3",
  "f2g12/47f5f4f3f1f0ffffff03f1ff47f5f5f3fff0fbfbfa03f1f01ff1ffabf9f80ff1f00ffff047f5ff8f",
  "f5f033f1fff3fff283f1fff3fff0fbf9f8ffffffc6f4f4f2f4f0ffffffd3f5ff82f4f482f4f0ffffff82f4",
  "f082f4f1f2fff0ffffffc6f4f482f4ffa2f5f082f4f08ff4f0g12/a2fffff3ffff82f4ffd3f5f18ffcf88a",
  "f8f8cefffcg12/dbf9ff8af8fc9bf9f9ffffff8ff8f88ff8f9fffff8daf8f88afff88af8fffaf9f88af8f8",
  "8efff88af8f8ffffffaff8fffafff88af8ffcaf8f88af8f8g11/dfbf9f9fffffffffdfffbf9fdfbf9f9fff",
  "ffffbf9f9fbf9fffbfff9fbf9f9fffffdfbf9fffbf9f9fbf9f9fffdf9fffffffffdf9fbf9fffffff9fff9f",
  "ffff9f9fbf9f98ff8f84ff4f4fff0f0ffffff5fffff0ff0f42ff2ffffffff0ff0f00ff0f1fffff07ff2f20",
  "ff0ff8ff8ff2ff1f01ff1f10ff4f00ff0f08ffcf82ff0fffffff08ff0ffffffff8ff8ff0ff0f2fffffffff",
  "4f6ffffff5ff1ff0ff0f60ff0f2ffffff0ff0f28ff8fbfffff75ff0f2fff2f22ff2ffffffff0ff0f20ff4f",
  "2ffffff8ff4f22ff0fffffffafff4ff5ff1f38ff8fa02f0f046f4f4f2f0f0ffffff53f1ff02f0f4g12/02f",
  "0f002f0fff2fff053f1f102f0f002f0ff22f1f002f0f00ef4f002f0f09ff5f1f2f0fff2fff282f0fff2f0f",
  "08af8f803f0f047f4f4f3f0f0ffffff53f1ff23f2f603fff0ffffff03f0f08bf8f9f7fff553fff003f0f00",
  "3f0ffabf9f803f0f00ff4f003f0f08ff4f067f4fff3fff0f3f0ffffffff8bf8f802f0f1cefcfdf2f0fffff",
  "ffff3f1ff02f0ff46f4f5ffffff02f0f122f2f3f2fff152f0f102f0f102f0ffffffff02f0f10ef4f102f0f",
  "1fff5f166f4fff2fff182f0ff53f1f18afff982fff8c6fffcf2fff8ffffffd3ffff82fffc8afff8ffffff8",
  "2fff882fffffffff8d2fffff2fff8ffffffa2fff882fff89ffff9ffffff8efff8b3g16/cffff8g12/4ff4f",
  "4fff4f4ffffff5ff5ff4ff4f4g29/45ff4f44ff4f4cffcff6ff5ff5ff5f5fff4f44ff4f4eff6ff7ff5ffff",
  "fff4cff4fffff4f4cffcfc13fff157f5f5f7f5f5g12/9bfdfd13f5f1ffffff13f5f133f7f3f3fff153f5ff",
  "13f5f1f3f5ff33f5f113f5f15ff5f5f3f5f1bff7f333f5fff3fff193f5ff53f5f1bbfffbb3f3ffd7f5ffff",
  "f1ffffffffd3f1ffd7f5ff93f1ffffffff93f1ff9bf9fff3ffffd3f1fffffffff3f1ffb3f1ff9ff1ff9ff5",
  "ff93f1ff9ff5fff7f5fffbffff9ff1ffd3f1ff9bf9ff13f1f1cefcfcf2f0f0ffffff53ffff22f2f602f0f0",
  "ffffff02f0f002f0f1f2fff056f4f4f6f4f446f4ff33f1f102f0f00ef4f002f0f08efff02ff0fff2fff08a",
  "f8ff42f0ff8af8f88af9fac6f5f6f2f1f2ffffffd3f1ff8af9fef3f1f3ffffff82f1f282f1f3f2fff2d2f1",
  "f28ff1f293f1ffb3f1f3e6f7f6cff5f68af9fa8efff2a2f1fff2fff2a2f3ffd7f5f79bf9ff02f0f046f4f4",
  "f2f0f0ffffff53f1ff02fff446f4f4ffffff02f0f002f0f1f2fff052f0f002f0ff02ffff22f1f022f2f20e",
  "f4f002f0f09ff5f122f0ffffffff82f0ff42f0f0ffffff02f4f046f4f4f2f4f0ffffff53f5ff66f6f602f4",
  "f0ffffff8afcf802f4f1f6fff452f4f002f4f08afcff66f5f402f4f0ffffff02f4f08ef4f022f6fff6fff4",
  "82f4ff42f4f0fffffffafffa46f6f4f2f2f0g12/02f2f402f2f0fffffffff2f002f2f1f2fff052f2f002f2",
  "f002f2fff2f3f002f2f02efff202fff08ef6ff22f2fff2fff082f2ff42f2f08afaf822f2fa57f5fdf6f4fc",
  "ffffff53f1ff02f0fc02f0f8g12/8af8f9f2fff852f0f88af8f802f0ffffffff4ff4fc0ef4ff02f0f88ffc",
  "f822f0fffffffcf2f0ff4ff0f88af8f882fff0c6fff4f2fff0ffffffd3ffff82fff482g10/82fff08ffff1",
  "f2fff0d6fff4c6g10/bffff182fff08ffff0f2fff08efff0a2fffff2fff0ffffffc2fff0ffffff0fffff4f",
  "f4fffff8ffffffff5ff1ff0ff0ff0ff0ffffffff2ff2ff1ff1g14/0ff0ffffffff2fffff0ff0ff0ff4ff0f",
  "f0ff8fffff2ff0ffffffff8fffff4ff0ff8fffff02f0f046f4f4faf8ffffffff53f1ff46fff4g12/02f0f0",
  "02f0f1fffff052f0f002f0f002f0ff22f1f01ff1f12ef6f2ffffff8ef4f022fffff2fff0f6f4ff53f1f18a",
  "f8f8"]

/-- Packed bitset 16 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask16 : Nat := sunMask% [
  "fffeg35/eg32/2fffffag11/2fffff6ffeff6ffeg20/effeff7ffffffffefff7fffbg35/bg13/7fffffbff",
  "f373fff33fffff3bfffffffffbffffff3g10/2bffff2f7g11/bg17/afefbf6fefefffafag23/afffffffff",
  "efaf7g22/affffffafbfab7fbffafffffeffafabffffbf6g10/affaffffffffbag21/ag21/afag25/bfbfb",
  "affag13/aaafbfeaffeffeffeg20/aafefffafbfeaefeg19/6g23/2g30/2fffff2ffffff2fff2ffffff3ff",
  "fffeffff7effff2g18/6efff7aafffff3fbffeefefffffaf6g21/af6ffffff2ffefffffff7ffffff7ffbf6",
  "bffbfff3g17/efeffeffff6effef6f7g10/a6faff6efef7g151/eg13/ag23/afffffffffafefag11/bfffb",
  "fafffffffag13/bfffefefffffffbfffeg15/afafffffbfbg156/e7fef6fffff7g21/ef3ffffffa7fff2ff",
  "fffff7fff7ffffffeffffff7fffff7ffffb7fff7bg18/7g10/effefffffff3affefffafefbfffffeg29/bg",
  "25/afbfebfffffbbfffffafbfaaafffebeffffeffafag18/abfaffeafafbbffbg19/bg21/bfbfffffffbg1",
  "1/bfffffbfbfbfffffffbfffffbfbfbfbfbg19/bg15/bfffffbfffbg21/3g30/3ffff3fffff7fffff77fff",
  "f33fffffbg11/3ffff73fffff7ffff7bffffbg24/bffffffffeg11/ef6g21/efeffffff3ffffag11/77fff",
  "f6fffeffag11/3fffff2ffeg13/3g15/efffffffbaffefffbfbfbeefff7fffff3g30/63fffaf7fffff7fff",
  "777fff32ffeff2g11/66fff67fffff6ffaf6bffff3f6g10/affafffffefefafafffffffff7g33/7ffffff7",
  "7fff7fffffff7fff777ffff7fffff77g22/7g10/7g13/7g21/bfefefffffag23/effffffffb6fff3fffff7",
  "f3fffbf2fbf3bffaffb6g10/b2fbf7fefeg13/7f6g11/6g10/bafffffffffbeffffefffffbg23/ag23/bfb",
  "g17/bfffafbffffbg16/bg18/effffag12/effffefffefeg47/7fffff7effeffeg20/eff6ffef6effeg14/",
  "effefffffff7fffeg153/7g41/7g29/3fffff3g10/bg11/bffffff7g22/bg154/bf6fffefffbf2g21/bf3f",
  "fffffe2fff6fffff7f3fff3fffbf2fffffff3fffff3fbf3fefff6efffffeffbfbeffffefeg11/2fbffffff",
  "f7fbfffff3fbfff7fff7fffff2g23/7ffffffe6fffff7fffff3fff37ffbf6ffffff3bfffffffbf2a2ffff2",
  "ffeffeffefefffff3f7g10/a2faff6ffef6fffffffefefffefef6fffff6g23/6ffffffeffffeg11/7fefff",
  "effffffeefffffefff6eefffeg11/efffff6g12/eefeff7ffff7g12/eefefefffffag21/afafffffffffef",
  "efffffffbfffbfafbfaaffaffebfffffbfbffaafbfeeefffffffffabg17/bafeffebfafag13/7g31/bfbg2",
  "5/afbfaaffefffeg16/aeffff6ffffabffffbf6g11/efeff6ffefaaefbg291/2fafff6fef6fffag32/32fe",
  "f3f7fff7fffffbf2fffe3ffaffb2fffff2fbff7ffbg19/2g13/6feff7bfbf3bbfaff"]

/-- Packed bitset 17 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask17 : Nat := sunMask% [
  "g78/eg11/efffff6fffff6g96/7g10/77g81/bfffffefffffeg23/ag11/eg24/eg17/efffffeffffeg18/a",
  "g34/bg21/afbg25/bfffbeg16/aeaffffeffeffeffeg20/affffffafbfefefeg43/bg30/6g16/bffffff7f",
  "ffffeg30/efffffbfffffffbffeefffffffeg23/effffffff6ffeg20/bffffff7g17/efeffffffffeffeg1",
  "4/b7ffff6efeg167/ag23/afffffffffefefeg11/bfffffbg25/efefffffffbfffeg23/bg159/7feg29/ef",
  "fffffffeg23/effffff7fffff7g99/bg25/bffffbg14/bfbg15/bfbg25/bfbfffffbg41/bfbg25/bfffbg1",
  "9/bg43/bg155/eg11/efeg21/eg38/eg17/6ffeg38/effefffffbg44/77g11/7ffff77ffff3fffff7g17/7",
  "ffffffffbg20/bg12/bfbg295/beffffefffffbg23/ag23/bfbg21/afbg58/effffefffefeg54/efffffeg",
  "20/effeffefeeffeg183/7g41/7g29/7fffff7g209/7fffeg37/7g29/7fffff7g10/efffffefffffeffffe",
  "g13/7g19/bfff7fffffffffeg30/eefffff7fffffbfffbg23/eeaffffeffffffffefeg18/a2ffffeffffef",
  "ffffffffefffffeg38/eg29/eg11/eg92/ag11/efffffffffbfffffbffffafffffeffffffffbffeaffffee",
  "g28/baffffebfag15/7g33/bg29/bfffffffeg17/effff6ffffafffffffeg11/efffffffefeeeg293/efff",
  "ff6fffeg36/7efffff7fffffffffbffffff7ffffff6fffff6g27/eg13/7ffff7bg10/"]

/-- Packed bitset 18 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask18 : Nat := sunMask% [
  "g78/eg17/efffff7g148/eg39/efbg35/ag11/bg24/affffffffbfag12/effafag18/affbffffffffbg22/",
  "ag21/afag25/bfbffaffag13/affffffeffeffeffeg20/abfffffafffeaefeg43/bg47/bg48/bbfffffffb",
  "ffeefffffffefeg21/afeffffffbg17/7ffbffbffbfffbg17/efeffeffffeeffefeg12/effbff6efeg167/",
  "ag23/afffffffffbfffbg15/bg29/efffffffbfffeg23/bg200/bg100/bg35/bg30/bffffffbfffffffbg1",
  "7/bg27/bfbffbffbg41/bfbfffffffbg19/bg59/bfffffbg167/eg23/eg13/bg21/effbg20/eg41/efffff",
  "ffffeg41/bg22/efffffeg23/eg23/effffffffefffafeg50/7g17/7fffff7fffff7g72/efffffffag23/e",
  "ffffffffbffffbg13/bfbffffffffbg18/efeg38/bbfffffffffbeg10/bg49/bg21/ag60/effffffffefeg",
  "54/effeffeg20/eff6ffefeeffeg255/bg304/efffffefffffeffffeg33/bg62/7g11/3ffffffffbfbg36/",
  "bbfbff7g14/efffeg70/eefffffeg46/7g17/eg10/ag49/bfbffaffbffebfffffffbg38/bbfffffbfafeg7",
  "8/effeg26/6ffffag27/efeaffbg293/efffeg40/7g23/7ffffffefffffeg27/eg18/7g11/"]

/-- Packed bitset 19 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask19 : Nat := sunMask% [
  "effefffeg31/7g32/6ffffffef6g14/eeffff7ff7g15/eg10/7ff7fffefeffeffffeg31/bfffag12/bbg11",
  "/bg21/affffffeffffffbfffaeffffefffffffbfffbfbg10/bbffffaffefag35/afffffffffbfbg24/afff",
  "fffffbfbg12/effafeg21/affffffffbffffeffffffeefffffffffag21/afafffffffbfffbbbfbffffffff",
  "fbfbffaffafffafbfffffffaffffffeffeffeefeg15/afffafbfeffffffffaefefeffffff7g34/bg12/bg2",
  "3/3g10/bg12/bbg21/bfbffff7fffffbbg10/eg10/eg15/7fffff6fefffffffff7ff7g11/7ff7fffff7fff",
  "ffeg17/effeffffefff6feg15/eff6ff6feg165/bg21/bfafffffffffbfbfbfbfbg21/bg19/efffefffafe",
  "fefffffffffag11/afafefffbg194/bg32/eg47/effffffffbffefffffffbg31/bfffbg30/bffffffbfbff",
  "fbfbfbg12/bffbg19/bfffffffbfbffbffbg17/bg23/bfbfffffffbfbfffbfbg11/bg11/bfffbfbg37/bff",
  "fbfffffbg191/ag11/3fbbffbffffffff7ff7fffffaff3ff2g17/eg11/6g13/bfff6ffffffffbffag152/7",
  "g41/7g17/7fffff7ff7fffff7g47/7g14/effeffeefffffffbg17/7fffef6ffffffff3ffffb3bf3fffffff",
  "f7bf3ffffffff2ff3g17/eg11/7g26/bbffffaffffaeefffffffffag49/bg17/bfffag18/eeg40/6g10/eg",
  "15/7g38/effeffeffeg20/6ff6feeff6g13/efffefffff7feg165/bg17/7fffff3g14/bg14/3g32/bff3ff",
  "fff7g17/bfffffbfffffbg151/ag31/bfffbfffffffbfffbbbg23/bg16/efffffafffffeffffefffffffbf",
  "ffbfbg10/bfffffbffbff7eg29/ef7feg12/3bf3ffffffff7g11/3afffffaf3faffffffeefefffff2fag19",
  "/bf3ff6ef6feffffffaffeff7efffffffffag15/7fffbf7fffffffffbfffb3bg11/bg10/eafefffef7g14/",
  "bafefafefffefffffffefffefbfefffeg16/effffffffbfag49/bfbffaffbffebfafffbfbfffffffffefff",
  "fabg21/efbfefffbfafeffffffaffafa7g10/eg15/7g20/bffbg14/affeff7g17/effeff6ff2g23/2fffff",
  "7feaffbg290/effeff6eg40/7ff7fffff7g14/6ff6ffeef6fffefffeg21/efefffffffefffefff6ff7ffff",
  "feffffe"]

/-- Packed bitset 20 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask20 : Nat := sunMask% [
  "fffefffeg31/7g32/6ffffffef7g14/eefffffff7g26/7ff7fffefeg91/eg17/eeffffeg33/efeg72/eg23",
  "/effffeg21/eg13/effffffeefffffffffag21/afafffffffbg17/bfbffaffafffag16/effeffeg18/bfff",
  "ffbfeg55/bg36/3g10/bg13/bg21/bffffff7g17/eg10/eg21/7g11/7g14/7ff7fffff7g26/effffefff7f",
  "eg18/6ff7g167/bg23/afffffffffbfbfbg45/efffffffbfffefffffffffbg11/bfbfffffbg194/bg167/b",
  "g12/bfbg17/bg29/bffbffbg41/bfbfffffffbfbg17/bg15/bfbg37/bfffbfffffbg191/eg35/eff3ff7g1",
  "7/eg11/eg13/bfff6g11/eg221/7fffff7g47/7g21/efffffffbg23/6ffffffff7ffffbg12/7bf3fffffff",
  "fbg20/eg11/7g26/bbfffffffffaeg10/ag49/bg17/bfffag18/eg41/eg65/effeg26/6ff7ffeff6g17/eg",
  "487/bfffffffbg29/bg16/efffffefffffeffffeg11/bfbg19/bg62/7g11/7ffffffbf3g17/3g21/bf3ff7",
  "ff7g11/efffefffffffffeg21/7g38/effffffef7g19/efffffeg15/eg20/eg10/ag49/bfbfffffbffebff",
  "fffbfbg14/ebg23/bfefffbfafefffffffffbfeg11/eg54/effeg20/efffff6ff3g23/3fffff7feeffbg29",
  "3/efffeg40/7g23/7ff6fffefffffefffeg21/efeg15/6ff7g10/e"]

/-- Packed bitset 21 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask21 : Nat := sunMask% [
  "effefffeg31/7g32/effffffef7g15/efffffff7g29/7fffefeg146/effefeg72/eg23/effffeg21/eg13/",
  "efffffffefffffffffag21/afafffffffbfffbg13/bffffaffffffafbfffffffeffffffeffeg21/afffafb",
  "feg55/bg36/3g23/bbg21/bffffff7g28/eg21/7g29/7fffff7g26/effffefff7feg21/7g167/bg23/ag11",
  "/bg47/efffffffafefefffffffffeg11/efbfffffbg194/bg80/eg86/bg12/bg52/bg20/bg23/bfbffffff",
  "fffbg33/bfbg37/bfffffffffbg191/eg35/effbff7g17/eg25/bfff6g230/7ff7fffff7g47/7g17/efffe",
  "g29/ef6g13/bg13/bf3g29/eg11/7g26/bbffffeffffffefffffffffag49/bg40/eeg106/eg29/6ff7ffef",
  "f6g17/efffff7g167/bg23/3g29/7g35/7g23/bfffffbg189/bfffbfffffffbfffbg25/bg16/efffffafff",
  "ffeffffeg11/bg12/bffffffffbg74/3ffffffbf3g17/3g23/3g14/bg16/eg19/bf7fffffffffbg17/bg17",
  "/ef7g19/efeg17/bfefffeg25/bfag49/bfbfffffbffebfbfffbfbg14/abg23/bfffffffbfefffffffffbg",
  "13/eg54/effeff7g17/effeff6ff3g23/3fffff7fefffbg290/effeg68/6ff7ffeg10/eg21/efeg11/efff",
  "6ff7g10/e"]

/-- Packed bitset 22 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask22 : Nat := sunMask% [
  "566464522004522000826a016a2410fbbbff42f040ffffff26a400f33911022000f33ff366f56ff2f222fa",
  "a888f2210463f005efaa884f6444g12/133f13cefcdc6f2222f2a0ffceg11/2e2ff4aa2ffffa8ff52f0g15",
  "/3f1ff0aa0ff33b1fffffffff2f2fffffffff2a1ffa3a0ffcfaaffcfe4ffffffff2aafff03bfff8af8ff6f",
  "a2ff5324845320841324843363a75ba095fba8fc57f4c4ffffff772486f331953362a7ff31953fb1a4f3f2",
  "e6f3f195f37195332085ffffff5f75d5g12/1f7f869bff8f7f66e6daac8fffffff9aa8889aeaf9fbaabafa",
  "f8f8dff989fffffffeac88fbb9999aac899bf9f9baa9a8fafaaafaa888faad8cbba889g18/babaaf9abfae",
  "9af88cffffff57755f5f311f13300fffffff4a341ffabafff6ff2fffffffaebf8fff311f02322f3333bf62",
  "b12ff2f22ff3311ff331ff23301fffffff5ff55fffffff22b32f47ff4f8af8af7f333f632af3622f233226",
  "f323626f6a2f33faaefbeafeabffffff2726f3ffffff3222233b33b322a327f2f223f26223f6332ff72223",
  "efaaab6ff667ffffffbbbbffffffffaefaaf6ff223f2a21042ef90ffffff46fff56ba232fba8f8c2f010ff",
  "ffff26a510f3b11102a01ff3b19122a132f2f236f2a0f0f3f11423a011dfaa984fec74ffffff22a27f13bf",
  "128af89c6fb632432610fffffff2ae1f1766114b6610ffeffc46f610ffffff262610f33711022610dbbf99",
  "22f730f2f632faae98f227142b26f3cfee986f6654ffffff22263f0f3f128ffe9c6f26325775f557755d77",
  "7755577755df7d5ffffdfd57fdd5fffffff77555f7755d57755ff775d777f777fffffff77555f77755777f",
  "55dfffdd5f7555g12/577fd7dffddd7f7777422c02faaeaa9f21020262034aa21afaa8fa42f003ffffff26",
  "26f2ffffff02200233319322a122f2fa26f26282fa3116232003cffece4f644fffffff33333f063f02cefc",
  "ceffffff4260084220001721000262034a6ff0faaafafff888ffffff262400fffffff2200013319322a120",
  "fffffff23000f225043b2101cfbac86f644ffffffff2222f063f02cefcdc6f322253791f73f91f13791ff3",
  "7b1f5b799ffbf9g14/377f1ff3791f93791f1379ff33fd3ff3fb3ff3791ff3791f33791fdffb9f7f7f7fff",
  "fffffbfbbf137f1f9ff99g151/633000ffffff1730f41373115b3012fbb9fc4bf00g14/3311103b000333b",
  "b323f120fbfaaaf77555ff310f23b233efbe886f76f6ffffff27322f0f3f028ff88e6f32f2533111533111",
  "ffffff1373f37b3333ffffff57f111ffffffffbdf9f7711113391f13319933b733f3f33ffbb999f7339533",
  "3f11dfbb9d5ff755ffffffbbffff9bbf9b9bf99dffffff42242242640012240f126601caac99ffffffe2f6",
  "22ffffff27f400ffffff5735319bbd9b62f524f2fe26f22400f2a504f32481cfee884fe445ffffff22262f",
  "663f22aafeae6f2732d3bf3953b13113b13113f3317bf131ffb9f953f533ffffff37f531f3b13113f33113",
  "b1b133bf33fbfbbbf3b131f3f135f3b333dfffff5ff575ffffffbbfbbf13bfff9ff9bd7fb33347f4f44bf0",
  "f013f5f147f6f54bf0f4fbf9f943f0f8g13/3f1f1ffffff33f3ff63f1f0f3f2fff3f2f0f3f3ff3bf0f1cff",
  "af85ffdf5ffffff23g10/8bf8fffff2f24f600f4f2f021f20220fe2037f7157ffa8fa4ff042ffffffafac8",
  "effffffff28069fb99b2fa122ffff22ff2222ffab8e6f644fffffff6f6646ffffffaf222fff3f629ff99f6",
  "f2262fffffff66446f6fcc6ff7f47fe645efffdfffff466fffffff66f46fffffff6664ff775f7f6e5eff6f",
  "666ff65c6feedcef76467ffeeceff7447fffffffeeeeff67ffefffccefffe66c230f2c23000ffffffbb731",
  "1ca3410febafacbf8c8ffffffaef400ffffff823000933591e6f764f3f222f3b131f23f04a3b103ffba8af",
  "f7555ffffffff322f9fbf02aafaaeef3222f2f100caac88ffffff026a016a2010faa8fc6ff008g18/02200",
  "113319123a12ff2f266f6e444f22114232001cfabc84f6444fffffff2a22f023f0f8af88c6f2222476f44f",
  "76f5cf7ef44476f4f4f6f54fffffc47ff44ffffff676f44f77f574f6f4cdffffdfffffff7ff77f76f64f7f",
  "f55676f45ffffff4f6f44g12/477f4fcfffcc6f6f66e72314d7f111d72002b77333df2810fff8f8c7f140f",
  "fffffaf2600f7359187f040ff75d5e7e564fff23fff6544f72926a72001cfeececf6464ffffffa7222fc77",
  "f478ff88cef62224e654f6e66e656644f4e664d4e6454feeffcf7f755ffffff666644f775f56664645775f",
  "566ff64f6f666ff64c4feedcc676445dfeecc6f6546ffffffe666ff467f66g12/426f32fae8b8326232236",
  "63f4a6030fae8f84ff038ffffff266478f3713122e63f3373f322e330f3f2fafbf9b9f6613c27717fdfeab",
  "g13/22623f127f3a8af8be6f62327bff9362244232240f226f036a2632faacfa73f513ffffffaeff8bf33d",
  "1b22240abfbd9ba2bdf2f6f66ff2a442g12/efbe8a6f7c46ffffff22362f3a3f02aafc9eeffeaag144/532",
  "2aff226801ffff01373f15b3391faabf872f2a2ffffffb6f684ffffff12228013b39132a3a2fff2a2f2228",
  "0f2238c336281ffaa895f66c4g12/323f82fafa8c7f22bf7675f47a31f0b331ffffffff7af0f0fabff8g12",
  "/363ff0f731f1f230f1f331f132b9f2f6fff6fffffff3b1f43331f1ffbafc7f7cf4ffffff3232ff337ff3b",
  "af8fcffffff"]

/-- Packed bitset 23 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask23 : Nat := sunMask% [
  "4664444220001220000262014a2010fbbbfb42f000ffffff262400f33111022000f33ff166e56ff2f222fa",
  "a888f2210423f001cfaa884f6444g12/133f13cefccc6f2222f2a0ffcaag10/2e2ff4aa0fffaa8ff42f0g1",
  "5/3b1ff02a0ff13b1fffffffff2f2fffffffff2a1ff23a0ffcfaaff4fe4ffffffff22afff02bfff8af8ff6",
  "fa2ff5320845320841320843362a75b2094fba8fc57f4c4ffffff372484f331953322a6f3319533a1a4f3f",
  "2a6f3f195f33195332085ffffff5f75d5g12/133f869bff8f7f66e6daa88fffffff9aa8889aeaf9faaabaf",
  "af8f8daf888ffffffbeac88fbb9999aa8889bb9f9baa9a8fafaaafaa888faa98cbba889g18/baaaaf9abf8",
  "a9af88cffffff57755f53311f12300fffffff4a301ffab8fff2ff0fffffffaebf8ff3311f02300f3333bf2",
  "2b12ff2f22ff3311ff231ff23300fffffff5f755fffffff22322f467f4f8af88f7f333f6222f3622f23322",
  "2f322622f6a2f33faaafbeafaabffffff2626f3ffffff2222233333b322a323f2f223f22223f22327f3222",
  "3efaaab6ff667ffffffbbbbbfffffffaafaaf6ff223f2a01042af10ffffff46eff56aa232faa8f842f010f",
  "fffff26a410f3b11102a01ff3b19122a130f2f232f2a0f0f2f11423a011cfaa984fe454ffffff22a23f02b",
  "f128af89c6fa232422610fffffff2261f0266114a2610feeefc42f610ffffff262610f337110226109bbf9",
  "922f730f2f632faae98f227142326f1cfae984f6654ffffff22263f0f3f128ffe9c6f26325775f55775555",
  "775555777555f755ffffdfd57f555ffffff777555f7755557755f5775d577f777fffffff77555f77555777",
  "f55dfffdd5f7555g12/577f57dffddd7f7777422002eaaaaa1f20020262034a2012faa8fa42f002ffffff2",
  "624f2ffffff02200213319322a122f2f222f22002f22106232003cfeece4f644fffffff33333f023f02cef",
  "cceffffff4220004220001220000262014a2ff0faaafacaf888ffffff262400fffffff2200013319122a12",
  "0fffffff22000f22104232001cfaa884f644ffffffff2222f023f02cefccc6f222253791f53791f13791ff",
  "37b1f5b791ffbf9g14/377d1ff3791f13791f1379ff33f93ff3fb3ff3791ff3791f33791fdffb9f7f7f7ff",
  "fffffbbfbbf137f1f9bf99g151/433000ffffff1330f01373114b3010fbb8f843f00g14/33111033000333",
  "3b323b120fbfaaaf77555f3310f233223cfba886f76f6ffffff23322f033f028bf88c6f32f253311153311",
  "1ffffff1373f17b3333ffffff53f111ffffffbfbdf9f3311113311f13319133b333f3f33ffbb999f331153",
  "33f11dfbb995f7555ffffffbbbbbf9bbf9b9bf99dffffff42240042240012240f026601caac98ffffff62f",
  "622ffffff26f400ffffff1335119bbd9922f520f2f622f22400f22504f32401cfae884f6444ffffff22262",
  "f223f22aafeae6f262253bf3153b13113b13113f3315bb131fbb9f953f131ffffff37b531f3b13113b1311",
  "3b1b133bf31fbfbbbf3b131f3b13533b333dffffd5ff575ffffffbbbbbf13bfff9bf9bd7fb33347f4f443f",
  "0f013f1f147f6f54bf0f0fbf9f943f0f0g13/3f1f1ffffff33f3ff23f1f0f3f2fff3f0f0f3f1ff23f0f1cf",
  "faf85ff5f5ffffff23g10/8bf8ff6ff2f24f200f4f2f021f20020f62035f3113ffa8fa4ff002ffffffafac",
  "8affffffff20029fb99b2fa122ffff22ff2222ffa98e6f6447ffffff4f6446ffffff2f222fff3f029ff99f",
  "6f2222fffffff66446f6f446f66f47fe6456fffdfff6f446fffffff66f46fffffff6644ff775d7f6e56ff6",
  "f666f66446feedcef76447ffeeceff6446fffffffeeeeff67ff6fefccefff666c230f0c23000ffffff9373",
  "11ca3010fab8f8caf888ffffffa6f400ffffff823000933191e6f564f2f222f33111f23f04a33001cfba88",
  "df7555ffffffaf322f8f3f02aafaaeef3222f2f000caa888ffffff0262014a2010faa8f84ff000g18/0220",
  "0013319122a12ff2f222f66444f22104232001cfaa884f6444fffffff2222f023f0f8af88c6f2222476f44",
  "f76f44576f44476f4f4f6f54ffeffc47ff44ffffff676f44f77f55476f44dfffddfffffff7ff77f76f44f7",
  "7f55676f45ffffff4f6f44g12/477f4fcfffcc6f6f66c72000d7f111972000b77333cf2010fff8f8c7f000",
  "ffffffa72400f7311187f000d775d5e7e564f7f22ff76444f72104a72001cfeecccf6444ffffffa7222fc7",
  "7f468ff88cef222246644f66666656644f4666454e6454feeffc57f555ffffff666444f775f54664445775",
  "d566ef64f6f666f66444feedcc676445cfeecc4f6444ffffff6666ff467f46g12/426f30cae8b832623202",
  "623f4a6030fae8f84ff030ffffff266430f3713122623f3373b322e130f2f2f2fbf9b9f2613423603fcfea",
  "bg13/22623f027f328af8bc6f623273ff1362240232240f226f036a2632faacfa73f513ffffffaeff8af33",
  "513222402bbbd9b22a5f2f6f66ff22402g12/efae8a6f6446ffffff22262f223f02aafc8eeffeaag144/52",
  "228f5222801ffff01373f15b3391faaaf872f2a2ffffff36f680ffffff12228013339132a3a0fff2a2f222",
  "80f22384332281dfaa885f66c4g12/123f829afa8c7f22af7674f47230f03331ffffffff7af0f0fabff8g1",
  "2/363ff0f331f13230f03331f132b1f0f6fff6fffffff231f43330f1ffbaf87f74f4ffffff3232ff333ff3",
  "baf8fcffffff"]

/-- Packed bitset 24 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask24 : Nat := sunMask% [
  "566464522004522000026a016a2410fbbbff42f040ffffff262400f33911022000f33ff366f56ff2f222fa",
  "a888f2210463f005efaa884f6444g12/133f13cefcdc6f2222f2a0ffceg11/2e2ff4aa2ffffa8ff52f0g15",
  "/3f1ff02a0ff33b1fffffffff2f2fffffffff2a1ff23a0ffcfaaff4fe4ffffffff22afff03bfff8af8ff6f",
  "a2ff5324845320841324843363a75b2095fba8fc57f4c4ffffff772486f331953362a7ff31953fb1a4f3f2",
  "e6f3f195f37195332085ffffff5f75d5g12/1f7f869bff8f7f66e6daac8fffffff9aa8889aeaf9fbaabafa",
  "f8f8dff989fffffffeac88fbb9999aac899bf9f9baa9a8fafaaafaa888faad8cbba889g18/babaaf9abfae",
  "9af88cffffff57755f5f311f13300fffffff4a341ffabafff6ff2fffffffaebf8fff311f02322f3333bf62",
  "b12ff2f22ff3311ff331ff23301fffffff5ff55fffffff22b32f47ff4f8af8af7f333f632af3622f233226",
  "f323626f6a2f33faaefbeafeabffffff2726f3ffffff3222233333b322a327f2f223f26223f6332ff72223",
  "efaaab6ff667ffffffbbbbffffffffaefaaf6ff223f2a21042ef90ffffff46fff56ba232fba8f842f010ff",
  "ffff26a510f3b11102a01ff3b19122a132f2f236f2a0f0f3f11423a011dfaa984fec74ffffff22a27f13bf",
  "128af89c6fb632432610fffffff22e1f1766114b6610ffeffc46f610ffffff262610f33711022610dbbf99",
  "22f730f2f632faae98f227142326f3cfee986f6654ffffff22263f0f3f128ffe9c6f26325775f557755d77",
  "77555777555f7d5ffffdfd57fdd5fffffff77555f7755d57755ff775d777f777fffffff77555f77755777f",
  "55dfffdd5f7555g12/577fd7dffddd7f7777422c02faaeaa1f21020262034a221afaa8fa42f003ffffff26",
  "26f2ffffff02200233319322a122f2fa26f26282f23116232003cffece4f644fffffff33333f063f02cefc",
  "ceffffff4260084220001721000262034a6ff0faaafafff888ffffff262400fffffff2200013319322a120",
  "fffffff23000f22504332101cfbac86f644ffffffff2222f063f02cefcdc6f322253791f73f91f13791ff3",
  "7b1f5b799ffbf9g14/377f1ff3791f13791f1379ff33fd3ff3fb3ff3791ff3791f33791fdffb9f7f7f7fff",
  "fffffbfbbf137f1f9ff99g151/633000ffffff1730f41373115b3012fbb9fc43f00g14/33111033000333b",
  "b323f120fbfaaaf77555ff310f233233efbe886f76f6ffffff27322f0f3f028ff88e6f32f2533111533111",
  "ffffff1373f37b3333ffffff57f111ffffffffbdf9f7711113391f13319933b733f3f33ffbb999f7339533",
  "3f11dfbb9d5ff755ffffffbbffff9bbf9b9bf99dffffff42242242640012240f126601caac99ffffff62f6",
  "22ffffff27f400ffffff5735319bbd9b62f524f2fe26f22400f22504f32481cfee884fe445ffffff22262f",
  "663f22aafeae6f273253bf3953b13113b13113f3317bf131ffb9f953f533ffffff37f531f3b13113f33113",
  "b1b133bf33fbfbbbf3b131f3f135f3b333dfffff5ff575ffffffbbfbbf13bfff9ff9bd7fb33347f4f443f0",
  "f013f5f147f6f54bf0f4fbf9f943f0f8g13/3f1f1ffffff33f3ff63f1f0f3f2fff3f2f0f3f3ff33f0f1cff",
  "af85ffdf5ffffff23g10/8bf8fffff2f24f600f4f2f021f20220f62037f7157ffa8fa4ff042ffffffafac8",
  "effffffff28069fb99b2fa122ffff22ff2222ffab8e6f644fffffff6f6646ffffff2f222fff3f629ff99f6",
  "f2262fffffff66446f6fcc6ff7f47fe645efffdfffff466fffffff66f46fffffff6664ff775f7f6e5eff6f",
  "666ff65c6feedcef76467ffeeceff7447fffffffeeeeff67ffefffccefffe66c230f2c23000ffffffb3731",
  "1ca3410febafacbf8c8ffffffa6f400ffffff823000933591e6f764f3f222f33131f23f04a33103ffba8af",
  "f7555ffffffff322f9fbf02aafaaeef3222f2f100caac88ffffff026a016a2010faa8fc6ff008g18/02200",
  "113319123a12ff2f266f66444f22114232001cfabc84f6444fffffff2a22f023f0f8af88c6f2222476f44f",
  "76f5cf76f44476f4f4f6f54fffffc47ff44ffffff676f44f77f57476f4cdffffdfffffff7ff77f76f64f77",
  "f55676f45ffffff4f6f44g12/477f4fcfffcc6f6f66e72314d7f111d72002b77333df2810fff8f8c7f140f",
  "fffffaf2600f7359187f040f775d5e7e564fff23fff6544f72926a72001cfeececf6464ffffffa7222fc77",
  "f478ff88cef622246654f6666e656644f46664d4e6454feeffcf7f755ffffff666644f775f56664645775f",
  "566ff64f6f666ff64c4feedcc676445dfeecc6f6546ffffff6666ff467f66g12/426f32fae8b8326232236",
  "63f4a6030fae8f84ff038ffffff266478f3713122663f3373f322e330f3f2fafbf9b9f6613c27717fdfeab",
  "g13/22623f127f3a8af8be6f623273ff9362244232240f226f036a2632faacfa73f513ffffffaeff8bf33d",
  "1b22240abfbd9b22bdf2f6f66ff22442g12/efbe8a6f7c46ffffff22362f323f02aafc9eeffeaag144/532",
  "2aff226801ffff01373f15b3391faabf872f2a2ffffff36f684ffffff12228013339132a3a2fff2a2f2228",
  "0f2238c336281ffaa895f66c4g12/323f82fafa8c7f22bf7675f47231f03331ffffffff7af0f0fabff8g12",
  "/363ff0f731f1f230f1f331f132b9f2f6fff6fffffff331f43331f1ffbafc7f7cf4ffffff3232ff337ff3b",
  "af8fcffffff"]

/-- Packed bitset 25 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask25 : Nat := sunMask% [
  "fffdf5ffffffff6df7ffebc9ffffffffbbfffffde5ffffffffbdg24/effffbffffadcg15/ebd9g20/3fd3g",
  "15/dg17/afffffeffffb9g58/b9g28/bfffffbg11/bafffffff6ffffffff7ff7g32/3g11/6ff7ffffffffb",
  "ffefffffeg44/7ff6ffffffff6ff7g14/efefffeafbffeefffffbffffffefffffffffbfbfffffffffeg11/",
  "bfbfffffaaffeaefffbg29/bfffffbffefffaaeg10/7g10/e6g16/bg42/effffbeffff97ffff9g29/b6fff",
  "ff6g11/7ffffbg10/7effffffefffffffffbfffffffeg21/7ff3ffffffffbfaffffbabfffag17/abbg14/b",
  "bg11/aaffffa2bfffbbeg20/eefeffbbfffffffeffffffffbg11/eg11/bfbbfffbbeffaffffffbg10/eaba",
  "g14/baffffbfbffffabefffefbffff10g14/eefdffeedcffeffffffe54ffffffff3f7fff7f77ffeffag10/",
  "bbg14/2g11/ee9cg14/aeffffbf12fffefeff3f33g14/7fd5ffffddfffdfffffdfffffddg10/d7fff7fddf",
  "f7g23/7d5fff7ff5g44/7ffffffd03ffffffff7f57ffeaafffeedfffe9fffffc4g10/eg22/efbbffff67ff",
  "6ecfff7df7g26/7fffff7f03g160/7g16/bdffffdfffff9g16/7f7fff7fffff7dg18/7g10/9g12/dg21/7f",
  "5g160/df5ffffffff7dfdfffffffffdfffffdg24/ddfffdf5g10/bfffffffff7d5fff3dg28/3g17/7ff7ff",
  "fbg17/bg28/bg23/bffffffbffffbbg47/bg12/2fffffffff6d4fffefafffedg23/dg10/7dg18/bfffffff",
  "ffag13/9g15/efefff7f2fffffafff3f7g16/d77g15/9fffffd7g10/dfffffff5fffff3ffffffffbffffff",
  "bbbffbf7g34/bbfffbffffffbbfffbbfffffdf4fffffffffdf5fffffffffefcfff9fffffefeg17/dg17/af",
  "ffffffffag17/efcg27/afffffff3g14/6dfffffbfbfffdg11/df6ffffffffbdg10/6dg10/affafffffaff",
  "2bffffeg29/3bffff3ff2g27/ec6fffffffffedeg10/77g10/7g29/66ffffcg18/eg15/eeg10/efefffe6f",
  "fffdf6g21/cdfffbffffffccefffffffffcbfffffffff7df6g17/2ffbdffffbg12/efag14/3f2fffbffbff",
  "feaeff3ef3fffbb2g14/eaafffeffeffabfffffe7g24/bffffffffafafffff7fffeeffff6g11/ebg17/b3f",
  "ff3ffffffafeff2f23g14/efe6ffefefffeg13/65g16/7fff7ffeg17/7g11/7g34/6fffffeeffef6ffffbg",
  "10/6e47g15/bffffff45fffffffffe7fff7fdffffffdg16/7fff6f5fff6bg10/efdg15/6a6fff7f47ffffe",
  "fff6e67fffdg11/c4ffffeffffffdfffefffffff5g10/effff7fffff6g23/6fcfffedg10/eeg16/6effff7",
  "f6g17/3fffffffff6f7ffffeg10/e9fffffcg10/7cffffff7g22/bg10/7g12/bbg15/7a3fff7f3ffffbg33",
  "5/eg34/eg11/6effffeg35/7g11/6eg16/7dg46/7dg29/bg28/7affff7ffffffeffffffff"]

/-- Packed bitset 26 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask26 : Nat := sunMask% [
  "fffdg35/dg11/dg52/eg42/dg17/eg106/bg12/eg19/7g47/7g65/7ffffffffeff7g14/efffffeeffffeg3",
  "5/eg19/bfffffffffbg42/eeg11/7g10/e7g71/7g53/7g16/effffffeg42/7g16/bg22/ebg28/eeffffe2g",
  "27/effeg11/eg62/eeg29/efffffeffffff50g14/eefdg28/7fffff77ffeffag26/eg11/eebg23/12fffef",
  "fffbf33g17/5fffffdg27/d7ffffffdg28/7g59/43g10/57g10/dg10/cg11/eg30/77fffecffffff7g34/0",
  "3g219/dg227/dg11/dfdg40/ddfffdf7g26/bg50/7g86/bg71/efdfffefafffeg55/bg47/afffffafffbg1",
  "9/7g22/dg11/dfffffff7fffff3g16/bbffbf7g39/bg11/bffffffffcg23/cfffffffffefeg17/dg45/efc",
  "g27/efffffffbg14/edg25/6fffffffffdg34/bfffffeg35/bg30/ef7g34/7g30/7ffffeg46/efffffe6ff",
  "ffdg35/cg11/eg11/dg22/bfffffbg35/bg11/befffffff3g16/bg42/bg16/7g45/bg14/3g14/eff6ffefe",
  "fffeg31/7ffffffeg29/7g44/ef6g18/7g23/7g50/eg11/eg26/7fffffffffef7fffdg12/7g71/dg41/7g2",
  "7/ef7ffffeg17/eg11/eg54/bg484/dg47/dg80/"]

/-- Packed bitset 27 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask27 : Nat := sunMask% [
  "fffdg35/dg11/dg52/eg42/dg17/eg10/bdg107/eg19/7g65/eg47/6g26/effffffeg18/eg21/eg20/afff",
  "eefffbg35/bffffffeaeg10/7g10/e7g65/effffd7g70/effffffefffffffffbfffffffeg24/7g16/ag22/",
  "ebg28/eaffffeag149/11g15/efdg28/7fffffffffeffag26/ag11/ee9g23/16g10/bbg17/5g15/dg17/d7",
  "g34/d7g58/d13g10/57g15/dfffffc4g41/e7fffeeffffff7g34/67g189/dg29/dg227/df5fffffffffdfd",
  "g15/dg24/ddfffdf5g26/bg137/bg61/afffffffffeddg34/dg30/bfffffffffag37/afffffag22/d7g16/",
  "dfffffd7g10/dfffffff7fffffbg16/bbffbg41/bg20/dg11/7g23/eg17/dg27/eg17/efcg27/efffffffb",
  "g14/edg25/6fffffffffdg10/eg20/affbfffffeg35/bffag27/efeg22/77g41/6ffffeg18/eg27/efefff",
  "eeg33/bfffffffeg45/bfffffbg35/bg20/3g34/7g24/bg62/bg14/bg14/eff6ffffeg42/eg29/7g34/6ff",
  "ffffeffffeg17/57g22/57fffffffffeffffffdffffffdg22/7g17/dg23/57fffffffffeeffffdg11/cg16",
  "/efffffff5g21/eg25/efffeg11/eg25/6g27/ef7ffffeg11/dfffffcg11/cffffff7g47/bg484/dg47/dg",
  "80/"]

/-- Packed bitset 28 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask28 : Nat := sunMask% [
  "fffdg10/edg23/dg10/bdg34/bg17/eg23/bg18/dg17/eg70/bdg28/bg17/befffffff7g11/7g32/bg14/7",
  "g65/7g26/effffffefbffeg23/bfbg29/bffffeffffbg29/bg12/eg12/7g83/7g41/7g11/7g66/3g16/bg2",
  "3/bbg14/bg19/3bg26/eg35/eg41/eeg29/efffffeffffff55g17/dg17/7ffffffffbf7fffff77ffeffbg2",
  "6/eg11/efbg15/afffffbf17ffffffffbf33g16/d5ffffdg16/dg11/dffffffddg28/5g58/d53g10/57fff",
  "effffffdg10/cg42/77fffedffffdf7g34/33g249/dg197/dg11/dg42/ddfffdf5g22/5fffbg29/bg20/7g",
  "50/bg35/bg71/ef5fffffffffeg55/bg39/efffffff3fffffbg22/d7g22/dg11/dfffffff7fffffbg16/bb",
  "ffbf7g39/bg11/bffffffff5g23/dfffffffffeg19/dg75/efffffff3g39/dg11/dg11/dg22/bfffffeg29",
  "/bfffffbg30/eg66/77g51/efffffe7g87/bfffffbg29/bfffffbg20/3g15/eg17/eg25/bg21/effffeg11",
  "/eg19/3fffbffffffeffffaff3g14/eff7ffffffffeg68/7g44/eg18/eg25/7g23/dg65/7fffffffffef7f",
  "ffdg11/c5g11/dg33/eg25/dg15/eeg16/efffffff7g17/7fffffffffef7g107/3g394/eg200/"]

/-- Packed bitset 29 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask29 : Nat := sunMask% [
  "g21/bg59/bffffeg17/ebg22/7g18/dg17/eg70/b9g46/bag16/7ff7g32/3g11/eff7g62/7ff7g26/effff",
  "ffag28/bfbg21/bfbffffffbffeaffffbg42/bbg154/bg10/7g50/3ffffffffbfbffffbbffffbg17/bbbg2",
  "7/bbffffbg150/d9g17/dg17/5ffffffff3ffffffff7ffeffbg10/bbg14/2g11/ef9g21/bf97ffffffff3f",
  "b3g14/7fd5ffffdffffdg11/ddg10/dffffffddg26/7dffff7ff5g51/ddg11/dg10/edg10/cdg35/bg10/e",
  "fffffdg215/bdg27/7g42/9g12/dg23/dg171/7dg11/dg30/ddfffdf5g20/7dffff3dg46/7ff7fffbg17/b",
  "g28/bg23/bg83/eddfffffffffedg23/dg11/dg18/bfffffffffag13/dg23/bfffffbg22/df7g21/dg11/d",
  "fffffff7fffffbffffffffbffffffbbbffbg41/bg11/bffffffffdg11/dfffffffffefdg29/dg27/ag47/b",
  "fffffff3g21/bfffffdg11/dg10/bdg10/edg10/bg11/abffffeg35/3g30/eg11/eg55/7g57/eg54/bg30/",
  "3ffffffffbg14/bg20/bffbffffbg165/eff7ffffffffeg68/7g44/effffffbg11/ef7g23/7g23/dg27/bg",
  "37/7fffffffffef7fffdg11/cdg11/dg11/dg21/eg29/eg11/eg23/7g29/6g35/7g41/7g13/bg23/bg459/",
  "7dg47/dg64/7g15/"]

/-- Packed bitset 30 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask30 : Nat := sunMask% [
  "f6fdffdf7ffffeeddffffb9g14/2f9dffffffff6fd9ffffdff13f99ff37g10/7fbfffef9g14/efeb9fff6f",
  "dg13/137f9fffffffefebbff7f9ffdg14/eg14/73f8g20/3bfbff33fbg21/be9g14/dg17/dbg12/eeffff6",
  "cf7ff6cf6f77fd63fffb7g12/77fcf6ffffff776e96fffdd7337bb7ffffbffffffff3fbf6f7f9fff379bg1",
  "3/5f7fdg13/1f7f97bbffffffeefefeecfffffffffbefb9bffafdg15/9dffffffffeec98fffdddfffddfbb",
  "fbfbbaffbafafbfaffe9fffaffbeg30/baffffbafabefffffff7g11/7g46/53ffff33ffff62g34/5g24/eg",
  "11/76bffff6ff3f36ff37g18/affbfffffff377ff3ffffff337fb3bffbbb32ffbff2fbbffeebg16/efbb7f",
  "fff7g18/befbbffffbfbg148/91fffffff2eebf5ffef5g12/66fe96ffffff377f91ffffd533ff91fbffbb3",
  "2ffbafaffbefffffff26fb5ffffffffee9b6f6edg15/7f9fbfffbfffffbbf7fdf5fffffff77fd55fffdg13",
  "/77fddffffffff7fdd5ffffff577dfff77ff777g11/77dffff7ff5ffffffdfffdf5f7fddg12/577fd7g13/",
  "6fc9ffffefffffbdg20/6f89fffffff26g10/57fddfb7fbbf66fffff6fbfff6fffffffdbg17/dg39/7ffbf",
  "7fbff3ffbfbg37/37bfb337bfb3g12/77bfff77g14/b7f7g15/377ffbfffffffffbfbff799ffffffff37f9",
  "ffffbbg25/377fbfffffdf9bfd9f337bff3fffbff3fbbff77ffff379g14/7f7g15/3f7fbfbffbg153/7fcd",
  "5fffffff7fcf49fff91g12/ebfc9g16/dd593fdb1b3ffb3f3fffafbffbaf7fdfffffdffffffffeg23/cfff",
  "d7bfffffeffefeff7b9fdf7dffffffff3ffbg15/7f9g11/dfffffddf13799f377fbf3fffbff3ffbfffffff",
  "f77bbfffffffdfff9f5fffdg13/9bff9fbbfbfffffffffeefb7fffff3f2fdbf1ffff1g12/e2ffb6ffffffe",
  "7fdb0ffffff57ffb1bbffbb76fffef3ffb7feedfffaefbcffffffcfffb84feff5g12/6fffb3faffbeefeff",
  "affffffdffdf7f3f9b19ffbb9g12/77fdbfffffff37fdb1fffdf713fbbb33fbb33fffbffffbbbfffffff3f",
  "bb5g12/5ffff7g12/17g19/cfdcffcfaf3fdf1g18/e3f9feg15/dfdffffffb3fbffe3fffef3fbfffffbfff",
  "3fbg14/dffff5g18/abfefffffffaffffffcf6ffeffe8fa0fff93g12/6ffcd6ffffffafecg10/7b97bffbb",
  "beffffaffffbaff6bffffefbg13/6f6ed7g14/7ff3ffffffefeafaffffffff6ef6fefefeg21/ef7fffffff",
  "66g10/77g10/6fffff6fff6fffffffeeffeffffffffeffeff7ef7g13/67ffffffefefffefef67ff7cf7ff2",
  "g10/b1g12/ebg10/aeffb0g12/b37fb3fffffff3ffb2f7fffff27ff6g11/aff7ff5g12/bfffb3aaffbefff",
  "fbag146/6fddff6ffef7efd6ffffdg25/ef6fdcffffffdf7fddg13/7fff7ff6ffffffff7g12/cf6fd4g12/",
  "e7g10/efeffef7fbbfdffdfbf7fcd6bfffb3g15/9d7ffffffaffe91fffdd59ff9d9g16/bffffdfff7f9bg1",
  "0/ededffeg14/c7ffd7effffefffffffe6dffff6efff66cdg20/7ffdfffffff67efdffffdff777dff777ff",
  "ff6fffffeg11/eedffffffffdfefff6fefdg13/567g23/ecfffaefbfbffeg14/eff8ffffffff2e6cfffffd",
  "ff33ffbf337bff22ffbff3fbfffff9fff669bfffffffdfeabg19/9affbfabfabg13/ef6ffff26eg20/73g1",
  "0/eg12/37fffbfffffe2fffffeg22/effeg21/a7fffaffeffeg294/67ffdfffdfeff7dg32/3e7ff8ffffff",
  "ff7df9ff7ffb77g21/cg12/7f7ffdg13/77fffbbg10/"]

/-- Packed bitset 31 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask31 : Nat := sunMask% [
  "f7ffffff7g28/3fbfffffffff7g11/bfbg15/7g24/ebg21/37fbg14/7g19/eg39/bfbg28/eg34/bg13/eg1",
  "0/7ff7f77ff7g32/7g28/7g48/7ff7g25/bffbbfffag17/bg39/efffffffbfffag41/efabffffffff7g11/",
  "7g47/bg71/eg11/77bffff7ff7f77g22/eg23/37ff7g13/6g26/bg26/efbbffffbg150/b3fffffff6eefff",
  "ffef7g13/6feb7ffffffff7g10/3fffbg13/eg11/26g11/eebg23/bg11/bg14/77ff7g19/7g11/7g11/77g",
  "22/77g40/7g17/7ffbffffeg27/6fafffffffff6g29/6fffff6g204/7g10/37ffffffbg28/7g10/bg17/7f",
  "ffff77ffff37bg34/7ffffffbg153/7fff7fffffff7fff7g19/bg23/3fff7g81/bbg16/bg39/3fbg15/7g1",
  "1/7fbg41/bg10/efbffffffbfbg78/eg13/bbg22/bbfaffbg18/7f3fbbg20/7ffbffffffff7fffffffff7f",
  "3fbfbg61/7g25/efbfbfff3g19/bfbg47/bfffffbg39/bfeg16/6fffffebfffffff7g17/7g20/7bg22/6bf",
  "fffeg35/7ff3g20/6ef7fefeg25/7fffffff67g10/7g17/6g24/eg22/67ffffffefffffefff77fffff7ff3",
  "g11/7g13/bg41/7fffff7fffff37ff7g11/bg23/bg158/6g10/7eff7g44/7g16/7g15/7g31/7g17/7fbfff",
  "ffffff7fff7fffff7g15/bf7fffffffffeg11/bg27/7fbg33/7g18/effffffefffffeg21/7g23/7g42/eg2",
  "2/7g25/efffaefbffffeg17/afffffffffe7efffffffff3g17/7fffffffbfffeeg12/bbg20/efffffbfbg2",
  "1/26eg45/37g16/eg47/b7ffffffeg297/6g12/7g34/eg15/bg61/77g15/"]

/-- Packed bitset 32 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask32 : Nat := sunMask% [
  "ffffffff7g40/7ffbfffffff3fffbg14/7g22/efefbg19/bg15/bg38/3g22/3bffff33g24/eg34/bg18/ef",
  "fffffffef7fffeg19/7fffeffffff7f6ffeffffff337fbg14/3fffefffffff37fbg13/7g17/3f7g28/bffb",
  "bg21/bfffffffffeffbbg13/bfbfbbfffbffafffafffbfffaffbeg30/bfffffbefabeg19/7g47/bffff33f",
  "fff6g35/7g24/eg13/bffff7g28/affbfffffff3f7g15/bffbbfbfffbff2ffbg23/bf7g24/efffffffbg15",
  "9/eeeg21/efebeffffffbfffbbffffffbfffbbfbffbbbfffbffaffbefffffffbffbfffffffffeebbffeg21",
  "/bfffbg160/eg27/efaffffffffag23/effffff6fffff7ffffffffbg64/bg47/bffbbfbffbg14/bg19/bg1",
  "8/bg14/bfffffbbffffffffbg38/bffffffffbffbffbfbffffffbffbffbffffffffbfbg41/bg155/eg11/e",
  "feg19/bfebg20/7fffff3ffbbfffffffbffbag48/bfffffeffefffffbbg55/77fbbf77ffbf7fffbff7ffbf",
  "fffffff7fbbg11/bf7g26/bfffffffffeefbffffffff2ffbg20/2ffbefffffff7ffbfffffff77ffffbbffb",
  "b7ffffff3ffbffeeffffaefbeffffffeffffe6feg22/affbeg19/3fbbg20/7g10/b7fffbffffff33fbbbff",
  "ffff3fffbfffffbbg24/7g41/effefefbfffbg19/bfbfeg24/bbfbfffffffffbfffffffbfffbfbg38/abfe",
  "g14/ef6ffeg50/7fbfffffffefffffffffbbff6fffffefbg13/6f6g17/7g23/7g41/7g10/7g17/7g30/7g1",
  "6/77g52/bg14/bbg12/b3ffbffffffff3ffbff7fffff3g15/bg18/bg15/bg156/ef7effeg44/7g16/7ffff",
  "ff6g21/ef6ffeg13/7g10/effffffffbfffffffff7fffeg21/bffffffffaffebbfffffffffbfbg16/bffff",
  "ffff7fbbg10/efeg18/e7ffffeffffeffffffffefffffeefff7g23/7g10/efefffffffff77ffff77g36/ef",
  "ff6feg15/77g25/efffbefbg31/beeefffffffffbffbfbbfbffeffffffbfffffffbfffeebbg11/bg19/baf",
  "fffabfag21/aeeg46/7fffbfffffeffffffeg22/eg24/a7fffaffeffeg294/eg46/3e7ffbg11/bff7fff7g",
  "37/7g16/77g15/"]

/-- Packed bitset 33 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask33 : Nat := sunMask% [
  "g21/bbg29/bg28/bg22/ebg24/bg11/bg159/7ff7g32/7ffffffff7ff7ff7g17/7g44/7g29/efb9fffafdg",
  "15/ddg11/bfffffddfffddg11/bbfffffbffe9g47/bbg154/bfffffff3g50/7ff3g10/bffffbbffffbg18/",
  "bbg33/bg304/7fd5ffffdg16/ddg10/dg10/7g23/7dffff7ff5g34/dg16/dfffffefffffbdg22/cdg22/dd",
  "g28/dg197/9g10/7ffffffbg28/7g35/7fffff79g41/bg169/7g22/dg17/ddfffff1g11/bffffbbg63/bg1",
  "7/bg71/bg54/bg10/dfffffff7g17/7fffffffffdg13/7g16/b7ffffffffeg37/bbffffbffffffbfffffff",
  "ffdf7fffdf7g21/dg11/dfffffff7fffffbg15/bbbfffffffffbg55/dfffcfbfffff9g21/dg53/bg49/bff",
  "ffffffeg14/3g15/df7fffffffffdg10/7g14/bffffffff6bffffeg35/7ffbffffffffeg11/eef7fffeg34",
  "/7g32/7ffffffffeg11/eg23/7g12/eg54/bg30/3g11/7g11/bg23/bffffbg165/eff7g44/7ffdg29/7g44",
  "/effffffbg11/cd7fffff7g27/effffffdffffdddg21/dfffff9g12/dg40/dfffffefffffcdg45/7g29/eg",
  "11/eg23/7g29/efbg33/7g41/7g13/bg23/bfffffbg453/7g47/7g65/7g15/"]

/-- Packed bitset 34 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask34 : Nat := sunMask% [
  "g14/eg37/bg11/bfff7g35/eg35/efbg147/eg11/7g24/eg10/7eg10/7bg17/bfffffbfffffbg16/7g47/e",
  "fbbg33/ebbg15/bffffffbbfffffbfffbg47/bg154/efffffeg41/7ffbg53/bg338/7g77/7g17/7g42/eg2",
  "9/eg41/bg124/7bffff7bg17/bg19/bg20/7ffbg64/bg11/bffffbffffffbffffbbg10/bg41/bg167/eg23",
  "/eg25/bffffbffffffbffffbbg57/efffffbbg57/7bbfff7fbfffffbfffffbfffffffff7bg12/bg28/bg10",
  "/efbg11/bg35/bg11/bbg16/bfffefffffeg38/bffffffffeg18/bbbg35/bfffffffffbbbg10/bffffbbbf",
  "ffffffffbg67/bg51/bg11/bg11/bg58/eg53/7fbg21/6fffffeg17/6eg16/7g11/eeg10/eefffffeg34/7",
  "g11/7g29/eg11/effffffeg16/7g12/eg54/bbg29/bg23/bg23/bg164/efffffeg47/7g23/6g23/7g29/ef",
  "fffffbbg46/ebbfffffffffbfbg27/bg17/eg34/effffffeffffeg89/efffffeg41/efffffefbg47/bg39/",
  "efbg45/efffff6eg46/7g42/eg22/7g356/bg14/7g41/7g33/"]

/-- Packed bitset 35 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask35 : Nat := sunMask% [
  "g293/dffafffff7ff5g11/dg11/5ffffffff3fffff7ff5ffeff7g11/dfffff7g76/dffffaf9ffbbbg10/dg",
  "10/bfffffffddfffcg10/efb9ffffbbffe8ffffbg29/bfffffffbffff9bdg70/bg11/bfffffbfffffbg35/",
  "bg11/bfffffbg150/dfffffbg14/eeg11/dg11/dffffffddffeeg12/bffffbbfffaffffff9g10/ee99g14/",
  "bfffffbf9bg11/bffffdg17/ddg17/5ffffffff3fffff7ff7ffefbbg10/b9ffffffffbf9fff2ffdfffffff",
  "fef9g15/ag17/7fb3g147/ddffffefffff5dffffbfffffbdg10/cg23/d9ffff7ffffffbg10/edffff5g30/",
  "bfffffbg160/9dg16/bbffffbg22/7fbfff7fffffffbg17/bfffff9ffff9g12/dg17/bfffff9ffffdbg165",
  "/7dg10/b9g30/ddfffdf1g11/dfffbfbff7ddfff39g12/99g14/3g12/9bfff7ff7fffbf9g15/bfbffbbg22",
  "/bffffffff5g21/3g11/7f5g11/dg50/75dfffffffffadg23/5g11/5g18/bg23/dg15/efffffffbfffffbf",
  "ff77g11/5f7fff5fffffbb9fffbg11/5f7fffffffff5fffffff7fff7b9g11/bfffbbbffbfbffff1g30/bff",
  "fbg12/3fffffffdfffcfbg15/afdfffffffff4fdg17/5fffffffff7g37/bg27/9fffff7f3fff9dfffaff7f",
  "ffffffffb9ffffddg10/dg10/bdbfffffffffedbg21/abbfffag29/6fffffbffffff9bg15/eff7g14/eeg2",
  "2/7g11/eg11/effffffff7ff6fffffeg11/eeg49/3g16/bdg11/dg10/bg12/dg29/5g10/bbg23/bffffbg1",
  "0/bfbffeeg11/affffffbg10/6g23/7b3ffffffffefbffff7f7ffeeg16/ebg18/bfffbffffffbffff73f3f",
  "fffffffeffffffff7ffffffffeg32/7g35/7g51/bg11/dfffffbfffffffdfffffffff7f7fffffffff7g11/",
  "cf5fff7fffffffdfffffffffdfffff9g41/dfdfff7f7fffdfffffef7ff75dffffeddffeedg12/dg14/7fff",
  "ffe7f7fff7g18/dfffeffdffffffffeeg16/6g29/efffff7g11/efbg21/7g13/bg23/bfff7g29/7fffffff",
  "bfffffbg304/6g59/7ffffeg12/eg53/7g11/7ffff7g41/7ffffff7g29/7g50/"]

/-- Packed bitset 36 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask36 : Nat := sunMask% [
  "g302/7ff7g23/7ffffffff3g14/7g94/dffffef9g15/dg10/bffffffffdfffdg18/bbfffeffffbg29/bg37",
  "1/eg41/eeg61/dg17/7ffffffff3ffffffff7ffeffbg11/bg14/6g11/eg17/ag17/7ff3g160/dg22/cg47/",
  "edffffdg36/bg160/dg46/7fffff7g36/dg12/dg23/dffffdg166/7g11/bg31/ddfffdf5g20/7fdfff3g13",
  "/ddg14/3g17/7ff7g26/bg23/bg107/7fdfffffffffbg55/bg23/dg15/efffffffbfffffbfff7g25/bbg15",
  "/dg11/dg13/bg16/bbffbfbffffdg55/dg23/dfffffffffeg19/dg75/dfffffff3g51/dg175/7g101/dg23",
  "/dg41/bg41/bg15/eg17/eg25/bg21/eg16/eg19/bfffbg11/7ff3g17/7g41/7g35/7g89/7g23/dg71/dff",
  "fff7fffdg12/dg24/dg14/7fffffeg25/dg15/eeg16/6g35/7g13/bg59/bfff7g29/7g13/bg382/eg70/7g",
  "129/"]

/-- Packed bitset 37 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask37 : Nat := sunMask% [
  "g302/7ff7g23/7ffffffff7fffff7ff7ffeg20/7g81/ag17/dg36/bfffffbbffebg47/bg322/eeg34/eg18",
  "/bbfffeffffffbg10/eebbg35/bg291/dg17/bfffffbg11/cg23/dg29/dg197/9g17/bfffffbg22/7fffff",
  "7g36/9g12/dg23/dg171/7g12/dg30/ddfffdfdg26/7g13/dg33/7ff7fffbg17/bfffffbg53/bg76/7fdff",
  "fffffffedg23/dg11/dg18/bg23/dg15/efffffffbfffffffff7g24/bbbfffbg11/df7fffffffffdffffff",
  "f7fffffbg15/bbbfffffffff9g55/dg21/efdfffffffffdfdg93/bfffffff3g21/bfffffdg11/dg11/dg10",
  "/edg22/ebffffeg29/7g104/7g88/bg12/dg10/bg12/dg41/bg23/bg173/7ffffffffeg68/7g51/bg25/dg",
  "35/dg27/bg49/7fffdg12/dg11/dg27/7fffffeg29/eg11/eeg16/6g35/7g11/efbg21/7g37/bfff7g29/7",
  "fffffffbg459/7g129/"]

/-- Packed bitset 38 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask38 : Nat := sunMask% [
  "g305/dg23/dg17/dg100/dffffaf9g15/dg42/bbffeag42/bg95/bfffffbg35/bg17/bg150/dg21/eg11/d",
  "g11/dfffffffdffeg23/effffff9g10/ee9g36/bg50/7fffff7fffffeg59/eg17/7g162/7fffffbfffffbg",
  "11/eg47/efffff7g197/9g17/bbffffbg22/7fffff7g25/bfffff9ffff9g12/dg23/9ffffdg179/9g30/dd",
  "fffdfdg15/bffffffdfff7g29/7g12/9ffff7ffffffffdg53/dg21/7g11/7g13/dg50/7fdg65/bg23/dg15",
  "/efffffffbg28/7fffffbbffffbg11/5g11/5g13/bg11/bfffbbbffffbffff9g55/dg21/eg11/4g19/dg75",
  "/9fffff7fbffffdg17/dg65/bg160/eg103/dg29/dg11/bg23/bg303/bg17/bg29/7g13/dfff7g23/bg43/",
  "dfff7fffffdg11/7dffffedg33/7fffffeffffff7g18/dg15/eeg16/6g35/7g13/bg59/bfff7g29/7g378/",
  "7g17/eg53/7g16/7g129/"]

/-- Packed bitset 39 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask39 : Nat := sunMask% [
  "g302/7ff7g23/7ffffffff7fffff7ff7g23/7g76/dffffag17/dg36/b9ffffbbfff9g42/bffffdfdg70/bg",
  "17/bg41/bg17/bg172/eg11/dg11/dffffffdfffeg18/bbfffeffffff9g10/ef9g340/7fffffbfffffbg65",
  "/7g197/9dg16/bbffffbg22/7fffff7fffffffbg17/bg10/9g12/dg17/bfffffdffffdg179/9g31/dfffdf",
  "9g11/dfffbfbfffdffff7bg12/bg28/bffff7ff7g81/7g11/7g64/7fdg65/bg23/dg15/efffffffbg22/5f",
  "7fff7fffffbbdfffbg11/5f7fffffffff5g12/bbg11/bfffbbg10/1g55/dfffcfbg15/eg11/5g19/7g75/9",
  "fffffff3ffffdg23/dg23/bfffffffffefbg21/efffffeg62/7g50/eg20/7ffefffffeg11/eg80/dg10/bg",
  "12/dg29/dg10/bbg23/bg173/7g41/7g35/7g51/bg17/bg29/7g13/dfff7fffffffdfffffffffdfffff9g4",
  "1/dfdfff7f7fffdfffffefffff7dffffedfffffdg33/effffff7g34/eg17/eg49/bg35/bg65/bg310/6g59",
  "/7g71/7g11/7ffff7g129/"]

/-- Packed bitset 40 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask40 : Nat := sunMask% [
  "g291/dg10/6ff7fffffffff8g11/4f7ffffffff7cffff7ff7fffbg19/7fff9ffff71g16/77g16/7g29/e89",
  "ffffafbfffbbbfffffffffdddfffffffffc9bfffffdffffdg11/b9fffffbffe9ffffeffdg34/bffffbg36/",
  "bg35/bfffffbfffffbfffffbg41/bg17/bffffffbg20/effbg23/3g11/bg11/7g11/bff7g14/bfffff7g29",
  "/3g11/7g29/7fffffffff7b7g15/3bg10/3bg10/bg12/bffffff7g16/bg10/7f7g291/dfffffefffff9fff",
  "ff3fffffeg11/4g23/9fffff3fffff5g17/5g17/6g11/3g29/7fffffffbfffbfbg39/bffff7bg17/bfbg17",
  "/bfff7g10/7bffff7ffbffffffff77fbfffddfffffffff7ffffffbbffff99g21/7f9fff7fffffffbfff7bf",
  "ffffdbfffffbfffffffff79g12/9fff7g12/bbg10/bg174/d5fff9fbfffffffffddg18/dfff9f9ff7fbfff",
  "fdf1fffbbbfffdfdff7bg12/9fff7ff7fffffffffbbg10/bffff7ff3fffbfffff7g11/3g17/7g23/bffff7",
  "ffffff7fffff3g10/73g17/7g36/bbffffffff7efffff7f7ffeebbfffffffff6f7fffffffff6f3g10/bbff",
  "fffffff7b7ffffb7ffeffbffeg12/efffff7f7ffffffff66ffffffbbffffffff7ffbfffffffff5f7fff9b1",
  "fff3b9fff9b9fffffffff5g11/5f3fffff7fffbbbg11/3fffbbffffff9fff1g19/7fffffffffbbg24/dfff",
  "cg17/cfdfffffffff5fdg17/7fffffffffbfffff5fffff3g11/3g19/5g29/3fffd9fffeg12/69ffffddg10",
  "/4dg10/c9g10/dbfffffbffffdbfffffffffefffffeg35/7g12/7g10/e6f7fffeg10/eg23/7ff7g29/7ffe",
  "fffffeg11/effffffeg16/7g37/bfffffbbg11/dg10/bg12/dg11/5ffffb3g11/7g10/bbfffff7g17/bg16",
  "4/efffffefd7ffffdfffeg37/ddg17/7ffeffdfffff5g14/7fddg16/dg16/bg11/8fbfffff3fffff9g21/6",
  "f3fffff7fff9f9fff7fffffdf5fffffffffdfdfff9f7g15/eg11/ag17/7f3fffddfffffffff6cdffff6dff",
  "ffddg23/dfff7g11/77g11/7g10/eg11/efffffeg11/66ffff7g19/bfffefffffefbfffffbfffffbg35/bg",
  "11/bg27/efbg15/efffffffbg454/7ffff7g12/efbg23/bff7g20/bg15/7g11/effff7eg11/eg20/"]

/-- Packed bitset 41 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask41 : Nat := sunMask% [
  "g302/7ff7fffffffffcg11/cf7ffffffff7effff7ff7g23/7fff9g70/effffffafffffbbg10/ddg18/dfff",
  "fdg11/bbfffffbffe9g42/bffffbg217/bg41/bg35/bg435/dfffffefffffdfffffbfffffeg11/cg23/dg2",
  "9/dg71/bfbg63/bg19/bg35/bfffddfffffffff7ffffffbfffffbg22/7fffff7g35/79g29/bg191/dg12/d",
  "g18/dfffdf9g11/bffffbbfffdffff7g13/9g33/7ff7fffbg17/bg136/7g11/eg49/bfffffbfffffffffeg",
  "29/efffffffbfffffffff7g12/df7fffdf7fffbb9fffbg11/dg11/dfffffff7ffffbbg11/bfffbbg10/9g2",
  "9/bbg24/dfffcg17/efdfffffffffdfdg17/7g33/bg49/3ffffffffeg13/9ffffddg10/ddg10/dg11/dbg2",
  "1/efffffeg59/eef7fffeg10/eg23/7g32/7ffffffffeg11/eg61/bfffffbg12/dg10/bg12/dg17/3g11/7",
  "g11/bg23/bg164/efffffeff7ffffffffeg38/dg29/7g51/bg11/cfffffff3fffffdg33/df9g21/dfffff9",
  "g29/eg19/7fffdg11/cdg11/dg27/7g35/eg11/eg17/6eg28/efffffeg13/bg35/bg41/bg15/efffffffbg",
  "459/7g12/eg28/7g66/eg20/"]

/-- Packed bitset 42 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask42 : Nat := sunMask% [
  "g302/7g12/9g11/eg10/7effff7ffffffbg23/9fffff9g16/7g47/e8bg10/bbbg10/ddfffffffffc9bffff",
  "fdffffdg11/bbfffffbfff9ffffeffdg39/bg157/bg23/bg23/3g23/7g29/bfffff7g29/bg435/dfffffef",
  "ffff9g11/eg11/eg23/dg29/dg17/eg11/bg37/bg45/bffff7g18/bg19/bg14/7bffff7ffbg11/bfffddff",
  "fffffff7g12/bg22/7fdfff7fffffffbfff7fffffffbfffffbfffffffff79g29/bbg10/bg181/bg10/dg24",
  "/9g11/7ffffbbg22/9ffffff7g33/bg59/bffff7g23/7bg54/bg21/efbbg11/7g11/3g10/bbg10/bfffffb",
  "7ffefffffeg20/7ffffffffeffffffffbg21/df7fff9b1g10/bbg21/df3fffff7fffbbbg11/3fffbbg10/b",
  "g29/bbg24/dfffdg17/cg13/dg17/7g33/bg19/5g33/ddfffeg18/ddg34/dbg21/efffffeg35/7g23/eef7",
  "fffeg10/eg23/7ff7g29/7ffffffffeg11/effffffeg16/7g43/bbg11/dg10/bg30/3g11/7g17/7g17/bg1",
  "64/efffffefd7ffffffffeg37/ddg20/effffffff5g16/ddg33/bg11/cfbg11/9g21/ef3fffff7fffbfbg2",
  "7/9f7g15/eg11/ag23/ddfffffffffecdg10/ddg23/dg39/eg11/efffffeg11/eeg28/efffffefbg11/bg7",
  "5/efbg15/eg480/efbg23/bg23/bg27/effff7eg11/eg20/"]

/-- Packed bitset 43 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask43 : Nat := sunMask% [
  "g302/7ff7fffffffff8g11/df7ffffffff7effff7ff7g23/7fff9g72/dffffag17/dddfffffffffcdg24/9",
  "fffffbfff9g47/bg72/bfffffbg11/bg41/bg24/bg59/bg26/7g14/bg35/bg69/bbg22/bg12/bg328/dg17",
  "/3g17/dg23/dfffffbg23/7g71/bfbg63/bfbg17/bg33/7fbfffddfffffffff7ffffffbbffffbg22/7ffff",
  "f7fffffffbffffbg12/bg10/bg12/dg17/bg190/bg37/bg15/bbbffffffff7bg12/bg17/bg10/bg29/7g59",
  "/7g11/7g64/7ffffff7g17/7g11/7g24/bfffffbg39/77g29/5f7fffff7fff7fdg15/5g11/5fffffff7g29",
  "/dg59/dfffcg17/eg11/5fdg17/7fffffffffbg23/3g49/bffffdfffeg19/dg23/9g17/bg15/efffffeg62",
  "/7g71/7ffefffffeg11/eg61/bg18/dg10/bg12/dg11/dg17/7g200/effffffff7g77/7g51/bg19/3g27/7",
  "g13/9fff7fffffffdfffffffffdfdfffbg47/7f3fffdg12/dffff6dfffffdg23/dg16/7g22/eg11/eg18/6",
  "g28/eg19/bg35/bg11/bg508/7ffff7g129/"]

/-- Packed bitset 44 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask44 : Nat := sunMask% [
  "g302/7g12/9g11/6g10/7cffff7g30/9fffff3g16/77g48/bg10/bbbg10/ddfffffffffc9bg23/bfffffbf",
  "ff9ffffeg42/bg36/bg41/bfffffbfffffbg41/bg72/7g59/7g29/7g11/7g41/7g15/bbg22/bg12/bfffff",
  "f7g29/7g381/7g29/7g109/bg17/bg35/bg14/7g12/bg22/7fdfff7g11/7bffffffbfffffbfffffffff7bg",
  "12/dg17/bg10/bg181/bg47/7ffffbbg22/bffffff7g10/bg28/7g58/7ffffff7fffff7g11/7g17/7g37/b",
  "ffffffff7g11/efbbfffffffff7f7fffffffff7f3g22/bfffffb7ffeffbffeg18/7f7ffffffff77g29/5f7",
  "fffff5g33/5f7fffff7g17/7g11/dg63/dg17/cg11/7fdg17/7g15/7g17/3g19/5g38/eg18/ddg41/bffff",
  "fbfffffffffefffffeg77/eg26/7g29/7ffefffffeg11/effffffeg73/dg10/bg24/7fffff7g11/7g17/7g",
  "182/effffffff7g77/7g51/bg25/bg21/7fbfffff7fffffffff7g23/bf7g15/eg11/eg36/dg11/dg23/dg1",
  "6/7g11/7g10/eg11/efffffeg12/6g28/efffffffbg11/bg47/bg27/efbg478/7g100/7eg11/eg20/"]

/-- Packed bitset 45 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask45 : Nat := sunMask% [
  "fcccdd465f74ffc474ffffff2f7633fffffffc44102667fff44414f444301f551127677f66f67704c5f2f4",
  "445066e732446c5fafee98ffffff044f10g12/0447f4f46430g146/c899ffff76ff4f14ffffff1f6111fff",
  "ffffff010ff62f60f40f0ff40bf3f51318f4518ffffff0f4916fff0505f51114f6c5f0f62105f575d2ffff",
  "2ef40900f40f01ff3151f6130ffffff66ff76ffe898ffffff1f7111fffffffff8106666fff06011f171311",
  "ff15f5171fb26f23388e9faff707f406110446c5f0f6610546655446f544074100068f0006314ffffffffd",
  "g11/5f31ffffff3f7f33fffffff95f31ffffff115f31f9ffb911df33335f3937ff3b557fb3ff5f71df5ff1",
  "777f7f1fffff555f7515df39515f31555ff5115f3f117f31fcc8b9466ff4fff474ffffff0f70f1fffffff8",
  "c8b8a662f6224030f662f2ffffff4fc13a3ef23300f13ff15171ffffff547c7f8f6f30444674454f755040",
  "f0044ff0444774006070faeabb666f76ff6f3affffff2f6233fffffffa6a322262f7226ff2f66f3277f77f",
  "23633bffffff626b32f2627afbebba666e7fff6a32676f76226f32eaeaba3373fff26f362262f2g14/62ff",
  "ffffff2ff673fffffffa62322263f6226232f262f2377333abebba26fe33226332f263f27373b3e66e7f3f",
  "6232f66e7f226f3a626232f262ff2263362fe232f8f899ffffffff62baffffff1fff1ffffffff84092f262",
  "f610f010f26f3211d1f1ffffff26f23300493af05050404114446cdf0f6210444f74f05f104040100045f0",
  "115b15f06030fcfcfffe4f5fffc01fffffff2f605ffffffffc401f6ef6ff044f1ff440ff55555fffffff26",
  "f23ff4497ff4425f44451f5f7d5ffffffff44e5f246f1f44501f8440ff15431ffffffffaeafbf66f7eg12/",
  "3f627bfffffffb7f7a2262ff2fee7affffff33737f236b7f26ff7b22637afaeafa66677e666f7f2f627a66",
  "e6fe266f7ae2627a2262fa22637f26637afeccdd464f5cff40d0ffffff1f71f9fffffffe40106e66f60240",
  "10f3513133733313511926f233024912f24055424110466d5g13/4f4ff4cfc8980f50f0224316026030g14",
  "5/ccefdffffffffce98ffffff8f6f13fffffff8ce9fe666ff915711f6663291d7f1f16718f6fe3382c712f",
  "04650d447f0c46e5f8f6610c44654824f10ccfe98cf46f480c7f480663ffdc89f564fdfff409fffffff6f6",
  "09ffffffffc449f6662ff44c09ffc42bf55519f554f9f6ff3bf44419fffffff55539f446cffcfff9f5557d",
  "f44ffff44429fccc8ffcf4bfff660bffaebbb464f76ff4514ffffff0f6111fffffff841303663ff00f110f",
  "8dbb8155131014f9aaefbbb004112f0c150c8d998f46d5f4f6754555f5509cf1f4465540f41f0ffffff206",
  "170ffffff46cff4ffe031ffffff0ff131fffffffcc47f22e3f600c039fae23211d13101f13826fab38cf9b",
  "affffff60c330f4ec7fffffff44c67442cf3040c038ffffff2feff600ef34f8cf99c64f54ff6232ffffff8",
  "fe033fffffff84090e666fff040fff0403291df11914118a6f233fffffff94050e26333d57d5fffffffc44",
  "655816f10c04090ffcff8c44754af633ffffcdf6f4ffcff4490ffffff1f7591g12/2f66f6ffffffff4fb0d",
  "f55918f4599affebb0f4596ff4cd04f65916f6cdf0fe6f06f66f60f4f904ff4901f44f00f47940fe4b0fcc",
  "a994e4f54ff4010ffffff0f641ffffffffe409f36fff6054090f4f0f01551138fc998aefebb444912f4425",
  "0444310646c5f0f6f5044465f044f104440100440f0f44f14046032f8dcbf466f7cff4430ffffff2f663bf",
  "ffffff9d5313266ff044430f444301155313155392ff6f320cf32f04470404572c46c7f3f66f2444674444",
  "f30c9cfb8a8cef9004f34f0ef30g145/8fb99464f5cff4210ffffff0f62f1fffffff953112262f60042f2f",
  "842703b73330143f86ff677115313ff425f786310457e5f0f621044465c4fff12ffca9812c2ff115317026",
  "232f9c999474f55ff4010ffffff0ff011fffffff940102362ff03c010f150307373b36ff77fffffff11f11",
  "3f14158416110456c5f0f625045c654014f10c142902142f0014334fffffff8c8df66eff6ffc154ffffff9",
  "ff9ddfffffffbd15566e2fe01c254f1d0f673f37701c1dcffffff00c156f4d45448c15444ec5f9fefdc64c",
  "65444cf5440c2f4f0c0f411df55g12/eecfdcffc99cffffffbff999g12/aaeaffe9c89cfeccfcb9df99a9c",
  "9dfaefafba8cb9af9c9d8e8c998fdfddfafea9fffffffeaefbaecccdca8fcf8a8fbbcefe8bffaeabb7e6f7",
  "6ff6232ffffff2f6233fffffffb6f3affffffafeabaf262327f7333abefba26f6f362e732ff7373f2f332e",
  "67e7f2f6232666676226f326262b62262f3ff633622f272fdd99b46cf56ffc8beffffff2fe233fffffff8d",
  "f1f6ee2ff04f212f0c03233d11321c15a66f2ff01c133ffffff48c19244ec5f8fe212ccdede22ef3240c01",
  "ff0e0f203c316f0e13g146/aeebb667f76ffffbbffffff2f6673fffffffb6fb22267f62a6633f666763f77",
  "33af6f3a37f733aaefbaf666766f6732f66e7ffff632f66676626f326a66326666ff226f3666667e"]

/-- Packed bitset 46 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask46 : Nat := sunMask% [
  "fcccdd464f54ff4454ffffff2f6633fffffffc44102666fff44410f4443015551127673f66f6770445f2f4",
  "4450666732446c5f8fee98ffffff044f10g12/0447f4f46430g146/c8996f6f76ff4f10ffffff0f6011fff",
  "ffffff010ff62f60f40f0ff403f1f51110f4118ffffff0f4112fff0505f51114f6c5f0f62105f57552f6ff",
  "24f40100f40f01f53150f6030ffffff666f76ffe898ffffff1f7111ffffffff60106666fff06010f171311",
  "f711f1171f926f23388e9faff605f406110446c5f0f6210446654446f544060100060f0006314fffffffdd",
  "ffdffffffff5f31ffffff3f7f33fffffff95f31ffffff115f31f9dfb9115f31115f3937ff33115f33ff5f7",
  "15f5ff1777f7f1f7fff555f75115f31515f31555ff5115f3f117f31f8c8b9464f74fff474ffffff0f60f1f",
  "ffffff8c8b82262f6004030f262f2ffffff0f413826f23300f13ff15171ffffff446c7f0f6f30444674444",
  "f744040f0004ff0444774006030faeabb666f76ff6f32ffffff2f6233fffffffa62322262f6226ff2f26f3",
  "277777723633affffff226332f26272eaebba666e7fff6232666f76226f32eaeaba3373fff26f362262f2g",
  "14/62ffffffff2f6233fffffffa62322262f6226232f262f2337333abebba26f233226332f262727373336",
  "66e7f2f623266667f226f32626232f262ff2263362f6232f8c899ffffffff6232ffffff1f7f1ffffffff84",
  "010f262f600f010f26f321151f1ffffff26f233004112f04050404110446c5f0f6210444f54f04f1040401",
  "00040f0115315f06030fcccdff64f5fff401fffffff0f601ffffffffc401f6666ff044f1ff440ff55555ff",
  "fffff26f23ff4411ff4405f44411f557d5ffffffff4465f044f1f44401f0440ff04431ffffffffaeafb666",
  "f7eg12/2f627bfffffffa6f7a2262fe2f627affffff33737b23637f26ff7b22637afaeafa66677e666e7f2",
  "f627a66667e226f7a62627a2262fa22637e22627afeccdd464f54ff4010ffffff1f71f1fffffffa4010666",
  "6f6024010f3513133733313511926f233024112f24050424110466c5g13/464ff4cac8980f40f002431402",
  "6030g145/cceddffffffffce98ffffff8f6f11fffffff8ce9fe666ff915711f266329157f1f14718a6f633",
  "804712f04650c047f0c46e5f8f6610c44654804f10c8ce98cf46f48047f480663ffcc89f464fdfff409fff",
  "ffff4f609ffffffffc409f6662ff44409ff440bf55519f454f9f66f2bf44419fffffff55519f446cdfcfef",
  "9f5557df44ffff44409fccc8ff4f43fff460bffaebbb464f54ff4110ffffff0f6111fffffff841102263ff",
  "00f110f8c9b8115111014f18aefbbb004112f04150c8c998f46d5f4f6754555755004f1f4445540f41f0ff",
  "ffff006130ffffff46cf74ffc030ffffff0fe031fffffffcc47f22e2f600c030f2e23211d13101c13826f2",
  "3388c9baffffff40c130f4ec7fffffff44c67400cf3040c030ffffff2feff600ef30f8cf99c64f54ff6232",
  "ffffff8f6011fffffff84010e666fff040fff04030915f11814118a6f233fffffff04050e26332d57d5fff",
  "ffffc44654804f10c04010ffcff8c44754af623fffccdd4f4fd4ff4490ffffff1f7591g12/2f66f6ffffff",
  "ff4fb01f55910f4598affebb0f4592ff44d04f45904f6cdf0f66f06f66f60f4f904ff4900f44f00f47940f",
  "64b0fcc899464f54ff4010ffffff0f601ffffffffc401f266ff6044010f4f0f01551118dc998aefabb0441",
  "12f44050444110446c5f0f6f1044465f044f104440100440f0f44314046030f8ccbf464f74ff4430ffffff",
  "2f6633fffffff955312266ff004430f0443011553111553926f6f3004f32f04470404530446c7f2f66f244",
  "4674004f30c8cfb888ccf8004734f06f30g145/8ca99464f54ff4210ffffff0f62f1fffffff953112262f6",
  "0042f0f042303373330143f866f677115313ff425f404310446e5f0f62104446540fff10cfca980042ff11",
  "5315006230f9c899474f54ff4010ffffff0f6011fffffff940102362ff014010f1403033733367677effff",
  "ff115113f14050414110456c5f0f6210454654014f104140100140f0014314fffffff8c8dd66ef76ffc054",
  "ffffff9ff9ddfffffff9d15522e2f600c054f0c07433f37701c15cffffff00c156f4c45440c15444ec5f8f",
  "efdc44c65444cf5440c0f4f0c0f411df55g12/eecfdcffc898ffffffbff999g12/aaeafea8c898fcccfcb9",
  "df99a9c99faefabba8c99af8c8d8e8c998fdfddfafea9fffffffaaefbaecccdca8c8f8a8cb9cafe8bffaea",
  "bb666f76ff6232ffffff2f6233fffffffa6f32ffffffaaeabaf26232337333abebba26f2f3226332f37373",
  "626332666e7f2f6232666676226f326262322262f2ff633622f232f9d99b46cf56ffc89affffff2fe233ff",
  "fffff8cf1f22e2ff00c012f0c03211d11301c11a26f2ff00c112ffffff40c11244ec5f0fe212cccede22ef",
  "3240c01ff0c0f200c316f0e03g146/aeebb666f76ffffbbffffff2f6633fffffffa66322266f6226632f66",
  "67633773323673a37f733aaefbaf666766f6732666e7fff6632666676226f326266326666ff22673666667",
  "6"]

/-- Packed bitset 47 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask47 : Nat := sunMask% [
  "fcccdd465f74ff4474ffffff2f7633fffffffc44102667fff44414f444301f551127677f66f67704c5f2f4",
  "445066e732446c5fafee98ffffff044f10g12/0447f4f46430g146/c899ffff76ff4f14ffffff1f6111fff",
  "ffffff010ff62f60f40f0ff40bf3f51310f4518ffffff0f4916fff0505f51114f6c5f0f62105f575d2ffff",
  "26f40900f40f01ff3151f6130ffffff66ff76ffe898ffffff1f7111fffffffff8106666fff06011f171311",
  "f715f5171fb26f23388e9faff707f406110446c5f0f6610546655446f544074100068f0006314ffffffffd",
  "g11/5f31ffffff3f7f33fffffff95f31ffffff115f31f9ffb9115f33335f3937ff3b557fb3ff5f715f5ff1",
  "777f7f1fffff555f7515df39515f31555ff5115f3f117f31fcc8b9466ff4fff474ffffff0f70f1fffffff8",
  "c8b82662f6224030f662f2ffffff4fc13a36f23300f13ff15171ffffff547c7f0f6f30444674454f755040",
  "f0044ff0444774006070faeabb666f76ff6f3affffff2f6233fffffffa6a322262f7226ff2f66f3277f77f",
  "23633bffffff626b32f2627afbebba666e7fff6a32676f76226f32eaeaba3373fff26f362262f2g14/62ff",
  "ffffff2ff673fffffffa62322263f6226232f262f2377333abebba26fe33226332f263f27373b3666e7f3f",
  "6232f66e7f226f3a626232f262ff2263362fe232f8f899ffffffff62baffffff1fff1ffffffff84092f262",
  "f610f010f26f3211d1f1ffffff26f23300493af05050404114446cdf0f6210444f74f05f104040100045f0",
  "115b15f06030fcfcfff64f5fff401fffffff2f605ffffffffc401f66f6ff044f1ff440ff55555fffffff26",
  "f23ff4497ff4425f44451f5f7d5ffffffff44e5f246f1f44501f0440ff15431ffffffffaeafbf66f7eg12/",
  "3f627bfffffffb7f7a2262ff2f6e7affffff33737f236b7f26ff7b22637afaeafa66677e666f7f2f627a66",
  "e6fe266f7a62627a2262fa22637f26637afeccdd464f5cff40d0ffffff1f71f9fffffffe40106666f60240",
  "10f3513133733313511926f233024912f24055424110466d5g13/4f4ff4cfc8980f50f0224316026030g14",
  "5/ccefdffffffffce98ffffff8f6f13fffffff8ce9fe666ff915711f6663291d7f1f16718f6fe3382c712f",
  "04650d447f0c46e5f8f6610c44654824f10ccfe98cf46f480c7f480663ffdc89f564fdfff409fffffff6f6",
  "09ffffffffc449f6662ff44409ff442bf55519f554f9f6ff3bf44419fffffff55539f446cffcfff9f5557d",
  "f44ffff44429fccc8ff4f4bfff660bffaebbb464f76ff4514ffffff0f6111fffffff841303663ff00f110f",
  "8dbb8155131014f9aaefbbb004112f0c150c8d998f46d5f4f6754555f5501cf1f4465540f41f0ffffff206",
  "170ffffff46cff4ffe031ffffff0ff131fffffffcc47f22e3f600c039f2e23211d13101f13826fab38cf9b",
  "affffff60c330f4ec7fffffff44c67442cf3040c038ffffff2feff600ef34f8cf99c64f54ff6232ffffff8",
  "f6033fffffff84090e666fff040fff0403291df11914118a6f233fffffff14050e26333d57d5fffffffc44",
  "655816f10c04090ffcff8c44754af633ffffcdf6f4ffcff4490ffffff1f7591g12/2f66f6ffffffff4fb05",
  "f55910f4599affebb0f4596ff4cd04f65916f6cdf0fe6f06f66f60f4f904ff4901f44f00f47940fe4b0fcc",
  "a99464f54ff4010ffffff0f641ffffffffe409f36fff6054090f4f0f01551138fc998aefebb444912f4425",
  "0444310646c5f0f6f5044465f044f104440100440f0f44f14046032f8dcbf466f7cff4430ffffff2f663bf",
  "ffffff955313266ff044430f444301155313155392ff6f320cf32f04470404572446c7f3f66f2444674444",
  "f30c9cfb8a8cef9004f34f0ef30g145/8fb99464f5cff4210ffffff0f62f1fffffff953112262f60042f2f",
  "042703373330143f86ff677115313ff425f706310457e5f0f621044465c4fff12ffca9812c2ff115317026",
  "232f9c999474f55ff4010ffffff0ff011fffffff940102362ff034010f150307373b36ff77fffffff11f11",
  "3f14158416110456c5f0f625045c654014f104142902142f0014334fffffff8c8df66eff6ffc154ffffff9",
  "ff9ddfffffffbd15566e2fe01c254f1d0f673f37701c1dcffffff00c156f4d45440c15444ec5f9fefdc64c",
  "65444cf5440c2f4f0c0f411df55g12/eecfdcffc99cffffffbff999g12/aaeaffe9c89cfeccfcb9df99a9c",
  "9dfaefafba8cb9af9c9d8e8c998fdfddfafea9fffffffeaefbaecccdca8fcf8a8fbbcefe8bffaeabb766f7",
  "6ff6232ffffff2f6233fffffffb6f3affffffafeabaf262327f7333abefba26f6f362e732ff7373f2f3326",
  "67e7f2f6232666676226f326262b62262f3ff633622f272fdd99b46cf56ffc8beffffff2fe233fffffff8d",
  "f1f66e2ff04f212f0c03233d11321c15a66f2ff01c133ffffff40c19244ec5f0fe212ccdede22ef3240c01",
  "ff0e0f203c316f0e13g146/aeebb667f76ffffbbffffff2f6673fffffffb6fb22267f6226633f666763f77",
  "332f6f3a37f733aaefbaf666766f6732f66e7ffff632f66676626f326266326666ff226f3666667e"]

/-- Packed bitset 48 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask48 : Nat := sunMask% [
  "feeeff667fffffeeg11/efffffffffef6fffffffff6f6fff77fff3ff7g14/26f7fff7f7ff66e7ff66feffe",
  "feeg33/eeeg148/eafbfffffeff6ffeffffffffebfbfffffffffafaffffffff62faff77ffbf73fbg12/bff",
  "bfffff3fafff3ffff6fffffe2faff77g10/62ffbff3faffffffbfebfeg17/afffffffffbfbfffffffffbfb",
  "fffffffafafbg13/bfbfbaefafbaafbfffffbffeafbfeeefeffeffefffffefffffffffafeffaaffffaafbf",
  "eg20/7g14/bg11/bg18/77ffff33fffbfffffbffffffff7ffbffffff777fffffffff7f7g14/bffffffff7f",
  "ffbbffffffeafb6e6ffefffffeffffffeffffbfffffffafafaffffff2362fef777ffffffff6fe3fabef2fb",
  "22f3g15/67effff7ffb6f66fefffffff773fb377ffb6ef7fffaeafeg158/eaffffffffeffffbfffffffefa",
  "faffffffaaeafaffffffbffffbabebfabefefbag14/bffeeeeffffeafbffeefffffffffaefffffebffbfff",
  "ffbffbg153/eg16/effafffffffffef2ffffffffag12/7f7ffffffffe6f7fff6fbfff6f3fff7f7g27/6f2g",
  "11/7fffffffffefffbf66ffeg15/afbfffffffbfffbg20/73ff23fbff26fffb32f3fffafbfa6667feeeeff",
  "fefeafa6fe6g10/6afb2363fa2a7bffafebfeg15/bfbg21/bfbfffffffbfbfbfffffffbfffbfbfbfbfffff",
  "bfbfbfffbfffffbfbg29/bfbfffbfbfffbfffbfbg147/efeg11/efeg11/bfffffffafeg15/7f7ffb3f7fbf",
  "3fffaf6fefbbag11/6f7fef6feg11/6fefffffffefefbfff7febffffffefefffffaff7e7fffff7g24/7fff",
  "fffffe7f3ffff77ff7773ff777fff6ff3ff6g11/7773ff667effefffff7ff7g17/bffeffbfffffbfffeeff",
  "b6eeffeg12/efeg10/af7faffffff23f7ffffffff77f7fb2beffaeeffff33f7fffaeffafafffef6efff6fe",
  "7fe7g12/6e7feffe7faffffffaaeffeffffff76efffffeafbfffffffffbfbfffffffef6ffffffffb2f2fbf",
  "ff7ff33f3fb33f3fb36fffbbefbffffffff72e3fff6eeffffffff7fe6g10/ebg14/baeffffffffbeffffef",
  "ffbfbffffffeffafbfffffffbf3fag13/7f7ffbfffffb3f3faf7f2fffffffffbf7faf3f3fff7g13/7fffff",
  "ffff3fffag24/6f6ffeg50/7ffbefefffaffefb2ff7ffff6fffffefff6f6eff6ff6fa6f66g11/6fa3f67fa",
  "ffffffafeefeffffff6e6ffeffeefeffffffefeeg11/6ffffffff6f6ffeffffff7777ffffffffeffefff6f",
  "ffff667feffffff666eff6f6ffe6f66fffffffff6f6fe6667fefefffeeefefefffffff77fffff7ffbg11/b",
  "fffffffbfffbfffffff7fffbffffffff7ffbf37ffbfffffff3fffff37ffbf3ffffff7fffff7ffbff7g20/b",
  "fb7g159/676ffeff6ffeffffffefeg21/6767feff77ff7fffffefeffeffffff77f7ffff67fffff7fe6f7ff",
  "fefeffeef67feffffffffeffe77e7ff7f77g11/bff67fffffffffafffffffffefbfffffffbf3fbffffff23",
  "f2fbf7f7fff3f3fb6ff7ffffffff3ff3fff7f7fee3fbfe6ffffffff2fe6ff6fffffffff7fffa23f3ff6ff7",
  "fefffffffeeeff7eefffffeg24/7ffffffffefeffffff7ff7ff7ffefefffffffffeef7fffef7ffeeg12/ef",
  "ff7feg10/ee6fffee7g20/eeeffeffeffeg30/ebeafeffffffbbfffbabebffaefafbebfbfffbebfaeaebfe",
  "ffffffffeg17/eefebafffaabfbfeffffffffefff7f6fffff6affffffffefebg20/affffff77fff7f73ffa",
  "fefffeefeff66f7g15/6feff6ff3g16/66ff3a63ffff77ffaafbg293/eff76fffeg15/efbg18/3a7efbf77",
  "7ffbffffbff7ffa37fffbg12/7f77fff7fefffffefaff76fefffffffa76fa7677ff3b7ffffefffe"]

/-- Packed bitset 49 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask49 : Nat := sunMask% [
  "fefffff67g28/eg11/6fffff7g22/26fffff7ffff66efff6effffeg187/eefbfffffeffeffeg21/efeffff",
  "ffff6efaffffffff7ffbg12/bg47/bg34/ag21/bfffffffffafefbg13/bfbfbbffaffbafffffffbfffafff",
  "efffefffffefffffeg14/bafffffafbfeg67/7ffff73fffbg17/bffffff7g11/7g37/ebffeeeg28/ag10/2",
  "feg18/bffbffbfffbg17/eg10/6g17/7fffffeefffffffbg160/eag21/efafffffffffaeefag11/bfffbfb",
  "g21/bfffeeefffffafbffeeg16/eg166/eg29/efaffffffffag12/7g10/effffff6fffff7fffff7g53/eff",
  "fbffeffeg55/bfbffag12/efbfaeeeffeefefffeffafag18/afefffeefffffffbg41/bfffffffffbg11/bf",
  "ffffbfbfffffffffbg11/bfbg41/bg167/efeg21/eg15/7fffff7fffff7fffbfffeffbg20/eg41/efffffb",
  "ffff7g40/7g11/77fff777fff7fffff7g11/777bff7g11/7g26/bfffffbfffeefffeeeg28/afffeffffff2",
  "3g11/7ffff7bfffbffffff33fffffeeffafafffefeefff6ffffe7g19/efffffffffeg12/6efffffebg21/e",
  "g10/b6fffbfffffff3fffbffffff3ffffffeg10/72ebfffeeg51/effffefffffbg19/bfffeg25/bg21/efb",
  "g58/efeffeg60/affeff2fffffffefffffeffffffeffeffefa6feeg16/eg12/eg10/7g41/7g10/77g16/7g",
  "18/7fffff7fffff7g16/77g22/77g58/77g10/7g11/7g12/7fffff7g184/76ffeff6ffeg31/77g28/7ffff",
  "ff6fffffffffefffffefffffef6ffeg13/7eg18/bfff7fffffffffag30/a7fefbf7fffffffffbg12/bg10/",
  "ee7ffffeffffffffefeg18/a7ffffeffffefffffffeeefffeefffffeg33/efeg27/eefffffeffffeeg16/7",
  "feg16/eg23/eeg41/eefffffffffbfffffbfbfffffaffebfffffffbffeeebg32/baffffebfbg16/7fffffe",
  "eg32/eg13/7fffffffffeffefffeg17/efeff6g24/a6fffffffffeg300/6fffeg36/3a7ffbf7fffffffffb",
  "ff7fff7g17/7ffffffffeg13/eg13/77ffffbg10/"]

/-- Packed bitset 50 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask50 : Nat := sunMask% [
  "fffefffefffffffeg21/ef6g38/6ef7ffffffffeeffff6efeg39/efeg149/eg47/6g26/bffffffff3g17/7",
  "fffff7g14/bff3ffffffffbg22/ag21/bfbfffffffafffbg13/bffffaffaffeafbffffffffeaffffeffeff",
  "eg18/affffabfffffafffeg47/bg47/bffffff7g28/bg24/eefffffffffeg19/bfafeffffff2ff6g14/7ff",
  "3ffbff3fffbf3g15/eg10/eff6feg12/7fffff6ef7g167/eg23/efffffffffefeg47/eg11/efffffffffeg",
  "173/eg29/eg10/bg36/eg63/bg31/bfffbg30/ag12/efbffeefffffeffffeffbfeg17/baffbffeafbffbff",
  "bg41/bfffffffffbg17/bfbfffffffffbg11/bg37/bfffffbfffbfbg161/efeg21/eg35/effbeg11/effff",
  "fffeg11/6fefffffffefffbfff7fffffffffefefffffbfffeg40/eff7g14/7fffff6ff3ff6g17/7fffffef",
  "fffffff7g17/bg11/bg53/7g29/7g47/7g21/efffffffag21/ef6ffffffffbff6fbg12/7bf3ff3fffffbef",
  "bfffffffffbfffffefeg11/7g27/efffffffffbeg10/bg49/bg23/bg33/ag24/eg65/effeg23/eff6ff7ff",
  "effeg512/eff7feg42/efffffefffffeffffeg11/efff7fffff7g11/bg13/eg30/eg38/7feebffffefffff",
  "fff3fefff7g14/bbf3ffeff7fefffffffffefffeg71/efffffef7fffeg37/7g20/eg10/eg33/efeg13/bfb",
  "fffffbffebfbfffffbffeag33/ebbfffffbfbfeg21/bg56/effeff6g18/efeff6ff3g21/bf3fffff7fffaf",
  "bg293/efffeg40/3efefbg18/3g40/efffffffefffafff7ff7g11/"]

/-- Packed bitset 51 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask51 : Nat := sunMask% [
  "fefffffe7fffffeeg21/ef6fffffffff6f6fff7g23/7f7g15/efeffffeeg34/eg149/ebg10/6g24/eg10/6",
  "eg35/bfffff3ffff6g11/77g49/bg31/afefbg13/bfffffffbfffbfffffffbfffag13/eg21/afffffafffe",
  "g73/3g78/effbfe6g28/eg11/36g28/3g17/e7ffffffffbg25/eg449/eg31/6g35/7fffefffffefffff7f7",
  "g55/bf66ffeg55/3fbg15/efbfffe67fefffffffffbfaffe6g19/ag61/bg17/bfbfffffffffbg11/bfbg41",
  "/bg167/eg23/eg15/7f7fffffffff3g11/bg19/eg11/6feg17/eg15/bffff7g30/7g17/7fffffffff77fff",
  "fff7g15/773ffff7g12/7g23/bfffffffffeeffbfeeg28/ef7fefffffff3f7g27/3fffffefffffafffefef",
  "ffffffffeg20/effaffffffffeffefffffff6ffffffebg35/7fbfff7g21/efbfffffffff2e3fffeeg11/e7",
  "g43/efffbfbg21/7feg13/7f7fffffffff3f3fffffbg15/3f3g58/6g77/efffffefffff6eg10/eeg16/7g1",
  "1/eg10/e6ffefffeg34/6g28/6g17/e6effffeffeff7eg15/e6ffefffffefffffefffffff7g59/7g11/7g1",
  "1/7g203/76ffeff6g34/76ffeg25/7ffffffeg11/7g29/eg18/bfff7g41/7f6fff7f7g11/7g21/7fbfefff",
  "ffffffefefff6g25/efffffffeeffffeefffffeg35/effffff7g21/ef7fffefffffeg12/efffffeg16/eg3",
  "0/eg34/beeg15/bfbfffffbfffbfbfffffbfffeebg10/eg22/bfffffbfbg16/6fffffeeg63/6f7g15/efeg",
  "27/a6g310/7g41/bfffbf7f7g35/7g11/efaff7ffeg30/"]

/-- Packed bitset 52 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask52 : Nat := sunMask% [
  "ffeffffe7fffffeg22/ef6g16/7g22/ef7fffffffffeeffffefeg40/eg149/ebg10/eg12/bg22/6effff7g",
  "30/bg22/7g12/bfffff7g31/bfffffffffbg21/afefbg13/bfffffefbfbfbg11/afffffffeg21/afffffaf",
  "ffffafffeg20/7g52/bfffffffffbg11/bffffffff7g47/effffe6g41/67ffff77g17/7fbfbg17/eg12/67",
  "g11/7fffffffffeg168/eg24/efffffffffeeeg21/eg23/eeeg10/eefffffffffeg315/bff6g76/afffffe",
  "eg29/eg20/eg15/bfbg31/bg17/bfbfffffffbfbfffffbg37/bg11/bg191/eg17/7g17/eg23/eg11/6feg1",
  "5/7g17/bffff7fffff7g24/7g11/7ffff7g11/7ffffff3g22/7eg11/7g23/bg10/efffffeg30/7feffffff",
  "fff7g37/eg32/e7fffff7g10/effefffffffeffffffebg35/7fbfff7g19/bfefbfffffffffbeffffeeg12/",
  "7g10/ebg37/bg73/bg29/bg30/eg66/eg10/eg11/eeg10/eeg46/eg24/6g10/6ffeg21/eg10/effeffffff",
  "ff6effff7fffff6eg17/7g13/eg302/6g35/6ffeg32/eg11/7g11/effeffffffffeg24/bg53/7g11/7g19/",
  "eg15/3fffff7g17/3fffffffeg13/eg73/7fffefffffeg31/7fffef7g64/eefeg13/bfffffffafbfbfbfff",
  "bfbfffeeg29/effffafffffbfbfeffffffffeg11/ebg57/efefffff7g15/efefffff3g17/7fffaf3g355/b",
  "ff77g19/bg33/6feg29/e"]

/-- Packed bitset 53 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask53 : Nat := sunMask% [
  "ffeeff6e7fffffe77fffffffff77fffffffffe667g31/6eff7f6ef7ffffffffeeefff6e6eg32/7ff7fffee",
  "g149/eag10/ef7fffffffff737g19/af62g26/affffffff2g14/efff7fff777g10/bffaff2ffffffffbfef",
  "ffffffffeeffffffeffafffffffffbg11/afafffffffaebfbg13/bffffaefbfbeafbfffffeffeaefffefee",
  "ffeg18/afffaabfeffbbg24/7fffffffff7f7g14/bg35/b7fffffff7ffbffffff7f7fffbfffffff7g10/bf",
  "ffbffffff3g13/efffeeeffffff77eg19/bfbfbffffff2ae37g13/7ff37fbff37ffbfbfffbf37bfffffffe",
  "ffffbfff7beee77efffffffff3fb6fffff6ee7g166/ebg23/afffffffffafag15/bebfffeg11/aebg10/ee",
  "fffffffffeeefffffffffafbfffffffffaeg160/eeg28/eefffffffffbfeg34/efeg41/effffeg14/bff6g",
  "28/bfffbg24/7fffff2ffffb7ffffffaefffeeeffffeefff2f7fffeeeffeffffffffeffb2bfffa3f7fffff",
  "effeg14/ebfag19/efafafffffffaeafeg13/bfbfffffafffbfffffbeafffeefffffeg23/ebfafffaffffe",
  "bfefbg176/7g10/eg35/e7bbff7fffffeg11/effbffffffff67g12/bfff6ffbg13/eeff7e6fffff77g32/6",
  "ff7g14/7f7fffefffff6ff7g14/7f7fffeffffffff7fffffffffee7ffeffeffef6ffffeeg13/7ffff77g11",
  "/7g22/77g28/7ffffff7g23/7g10/77ffff7g21/eefffffeg12/3fffffffffee6ffffffff7ff2fbg13/bf3",
  "ffbffbfbg13/bffffffeeg11/7g10/e7ffffffff3feg15/eefffffffffag49/bff7ffffffbfffffffbffff",
  "feg16/eeg11/efffag24/6fefffffe7ffffffff7ff7g40/efffeffeff7ff7ffffeeffffffff6feeff6ff7f",
  "fefe6g22/e7g158/effffffff77g10/77g10/7ffffffffeffe7g16/77feff6g12/7feffffffffefffff7ff",
  "effeg14/effeffeg172/bffffffff7g10/b7f7bfffffffb6ffag25/bg12/efffef7fffefffffef6f7effff",
  "ffffeffabfffffbbff7fbffffffffbffefffffffeg12/7g20/efef7g28/7fffb637eebefffef6efffff3fe",
  "efe67efffffffbeffebbf3ffeff77efffffffffeff7g10/eg19/bf7g13/eg13/bg10/bff7fffef6fefbfff",
  "ffefeffbffffefeg11/bf7fffbf6feg18/effffffffbfeg33/afeg13/bfbfffefbfbeafbfffbfbffeag10/",
  "ag22/efbfffafbfbfeffffffffebff7fffffffe3faffffff7g42/bffffeefefb6g12/bffffef7eff7f73g1",
  "7/7fefbf3fbff63fefag294/eeff7f7f7g13/7f7f7fffffffff6fffffffff3f667bg18/3ff77bbfffffff6",
  "67eg21/67eg12/7ff6ff7f7f7fffeffe"]

/-- Packed bitset 54 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask54 : Nat := sunMask% [
  "fffefffeg29/ef6g32/6effff6ef7g14/6eg193/eg47/3g26/affffffff3g14/effffffff7g14/aff6ffff",
  "ffffbg22/afffffffffbg11/afafffffffbfffbg13/bffffaefbfbeafbg14/effeffeg18/affffabfffffb",
  "g51/bg35/b7g10/bffffff7g28/bffffff7g17/eefffffffffeg19/bfbfbffffffbff3g14/7ff3ffbff3ff",
  "fbfbg15/efffffffffbeef7feg11/befffff6ef7g167/bg23/afffffffffbfbg21/eg25/efffffffffefef",
  "ffffffffag11/bg161/eg29/eg10/bg36/eg63/bg31/bfffbg30/bffffbfffffffag11/effffeg22/babg3",
  "1/bg23/bfbfffffffbfbg15/bfbfffffffffbfffffbfbg41/bfffffbg191/eg35/effbg20/eg11/eg13/bf",
  "ff6g239/7g47/7g21/eg19/bfffffffffef6ffffffff7ff3fbg13/bf3ffbffffbg21/eg11/7g38/eefffff",
  "ffffag49/bg17/bg22/eeg11/efffag24/eg65/effeg26/6ff7ffeffeg481/bg31/bfffbg25/bg16/effff",
  "fefffffeffffeg11/abg11/bffffffffbffeg78/bf3feffffffeffffffff3feg13/bffffbbf3ffeff7feff",
  "fffffffeg33/bg29/bg10/bffffffef7g21/eg17/bf6g20/eg10/eg49/bfbfffffbfbebfbfffbfbg14/eg2",
  "2/efbfffffbfbfefffffffffbg63/bffffeefefb6g17/effeff7ff3g19/efbf3fffff7fefag295/eg44/3f",
  "fffbg18/3ff7g11/7feg23/eg15/eff7g10/e"]

/-- Packed bitset 55 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask55 : Nat := sunMask% [
  "fffeffeefffffff7g11/7fffffffffef7g39/ef7g15/eg37/7g464/7g16/bg35/b7g10/bffffff7fffffbg",
  "22/bffffff7g18/efffffffffeg19/bfbfbffffffbg20/bfffffbfffbfbfffbfbfbfffffffeffffbffffff",
  "efffeg19/eg169/bg23/ag33/eg25/efffffffffeg11/eg11/eg161/eg29/eg10/bg36/eg43/eg92/7ffff",
  "ffag11/effff2g29/7g10/eg15/bg23/afag33/efffffffffbfbg37/efffafffffbfeg189/eg35/efbbff7",
  "g17/eg25/bfff6g173/7g65/7g47/7g21/eg19/3g23/3fbg13/bf3fffffbfbg21/eg11/7g20/7g17/eefff",
  "ffffffag49/bfffffffffbfffffffbg22/eeg40/6ffffffff7g92/eff7g23/7g167/7g11/7g11/7g29/7ff",
  "fff7g29/7g199/bg19/bfffbfffffffbfffbg25/bg16/efffffefffffeffffeg11/bg12/bffffffffbg23/",
  "7g53/7fffbf3fefffffffffefffff3g15/bfffefbf3fffff7feg12/7g10/eg19/bf7g27/bg13/7fffef7g1",
  "4/bffffffeg19/eg29/bfeg49/bfbfffefbffeafbfffbfbg14/ag22/efbfffffffbfefffffffffbff7ffff",
  "ffff7feffffff7g50/efb6g17/effefffff3g19/efff3fffff3feg345/7g23/7g13/eg23/eg15/eff7g10/",
  "e"]

/-- Packed bitset 56 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask56 : Nat := sunMask% [
  "ffeffffe7fffffeg22/e66g39/ef7fffffffffeeffffe6eg40/eg149/ebg10/eg12/bg22/6ag35/bg35/bf",
  "fbff6g172/7g62/bg11/bffffff7f7fffbg18/bfffbg20/effffeeg28/bfffbffffff2aeg15/7ff7fffff7",
  "fffbfffffbfffbfffffffeffffbfffffeefffeg11/b6fffff6ee7g166/eg24/efffffffffefeg21/eg24/e",
  "eg21/eg315/bff6g28/bfffbg36/7ffffffaefffeeeffffeefff2f7g17/effb2fffff3f7fffffeffeg15/b",
  "fbg21/bfbg25/bfbfffffffffbfffffbfbg35/bfffffbfffffbg191/eg35/effbg20/effbg22/bfff6ffbg",
  "17/7f7fffff7g33/eff7g14/7f7fffffffff6g17/7f7fffeg26/effeffffffeg55/7g29/7g41/7fffff7g2",
  "1/eefffffeg36/3fbg13/bfbfffffbfbg13/bffffffeg23/eg27/eg10/bg67/bfffffeg29/efffag24/6g6",
  "8/eff7ff7g17/effffffffeg484/bg31/b6ffag25/bg12/efffff7fffefffffeffffeffffffffeffabffff",
  "fbbg13/bffeg41/eg38/bfeeg14/3g19/ebff3ffeff7feg12/7g30/bg29/bg10/bff7fffefffffbg10/bff",
  "ffffeg11/bf7fffff6g65/afeg13/bfffffffbfbebfbfffbfbffeeg10/ag22/efbfffffffbfeffffffffef",
  "ff7fffffffebg51/bfffffefeff6g17/ef7eff7ff3g17/7fffbf3ffff63fffag298/7g31/7fffffffff3ff",
  "ffbg21/7fbbg34/eg15/eg13/e"]

/-- Packed bitset 57 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask57 : Nat := sunMask% [
  "fffffffefffffff7g21/ef7g39/ef7g15/eg37/7g529/bg12/bg18/bfffbg345/eg33/eg25/efffffffffe",
  "g11/eg11/eg303/bg31/bfffbg43/ag11/effffafffffeefffeg29/eg15/bg23/bfbg25/bfbfffffafffff",
  "ffffbfbg37/efffafffffbfeg189/eg35/effbg20/eg25/bfff6g173/7g65/7g47/7g21/eg19/bg23/3fbg",
  "13/bfbfffffbfbg21/eg50/eg10/bg49/bfffffffffbfffffffbg39/ag24/eg68/eg32/eg194/7g59/7g23",
  "/efffff7ffeg17/effeg175/bg31/bfffbg59/eg19/bg97/bfeg15/3fffffffeg11/efff3fffff7feg43/b",
  "g29/bg10/bff7fffeg11/efeffbffffffeg11/bfffffffeg81/bfffffffbfbeafbfffbfbg14/ag22/effff",
  "fafffffeg21/3g51/bfffffefeffeg17/effefffff3g23/3fffff3fffag340/bff7fbg21/7g37/eg15/eg1",
  "4/"]

/-- Packed bitset 58 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask58 : Nat := sunMask% [
  "fffffffefff6ffcdfdfffffffffefffffffffc66fffffffff464d6f55df5g19/5f5fffeddfcf6e7f6f4fcd",
  "fffeeddg32/7ff7g147/bg10/4g12/9g22/4cffff7g30/9fffff3ffff7cg10/77g11/afffff1fffffbg22/",
  "e9b9fffffffffbbbg10/d5fffffffaf491fffdfdfffffffb7ffffef3f3fbfdfafff9fffaeff9fe6effffee",
  "dcfeeeddfffffffa76fffafffffaefbeg34/bbg20/5ff1fdfffdfffffff3ffbfffffbbfffff3ffdffbffff",
  "fff77g22/3ffbg11/bg12/bf6eff6g17/9fffffffeeffefffffff34ff1f77ff7g17/3f3ffffffdff9fffff",
  "ff67ffffffff9f46ff4fffffff77g10/eeffeff7ff3fffffff7fff7ffffbg32/3fff7f7fff7fffffff3f3b",
  "g14/bfbfffbfbfff7ffffffffbff7fff7fffffffbfbbffbf3g453/eeg42/efeg19/7g11/afffafe67feg11",
  "/af6eefffffffff266fffff6faffffffff7ffbffffffffdfdfffd9f1fffffffffbf9g10/ddfffffff3ddd1",
  "f7ddf5fffffff3fbbfffffbbf3ff93fbdffdf3dbf1f7fddg22/bbffffdfbfffbbg165/effdffffffffeffb",
  "ffffffffeedg14/77g16/6fef7faff9bffffffffd7f1ff6fdfffff9ff666f6fffffffefebffff6fefefffe",
  "fffffffffbfff7dfdg26/d76fffffffff5d69ffddg10/77fbffff3bff7f39ffffffff553fff77effffff9f",
  "fdd7dg14/dfefffffbg13/bf7efffff7fbfffffffffefbbfffffffe67f6fffffff2f7b3g19/effbbf3ffb7",
  "faeffafafffaff7ffffffffef7fff7fffffff667fffff7fag19/6fff6ffe9bg11/b9g21/5b9fffff7g13/e",
  "fbbbfef9befffffffecbf8feedfffffffff6c7fffffffffaebbg27/cfdeg14/ecfbfffffffef7d4fffffff",
  "fcefff7fdf7g13/6f2bg14/2e3f7g13/7dfd5fffffff2eabffffffffeefffffffbfffffffffeg18/ddg41/",
  "bffffebfffffffffefffffefffff6cdg33/eg23/eg11/eg10/eeefffffffff76ef6g19/efefffefff6feef",
  "fefeeffef66effffeffef66eg15/ef6fffefffefffff7fffffff6fffefffff5g19/dfffdfffffffcg17/7f",
  "ffffffff7f4fff6fffffff5fff6f6fffffffffefdg23/efffeg157/7effeff6f91ffffffffeffbg19/14ff",
  "afd5g22/1ff93ffcffff9fff5f57fdfffefdcf5cfdcffffffffefbg17/b3fffbfff7fff7fffbbg10/bbg22",
  "/7bef7fff7fffffffff7g19/ef7fbf6fffffffffbfef7f6g11/afffff6fefffffeg14/efffffcddg10/ddg",
  "20/5cfdffdddfffffffff7f7fffffffff4f5dffefdfffceffff6ecdfffeffff4cg10/6e6fffcg30/efbg10",
  "/9b9g19/bccbfffdffdfffffffbfffffffafbfbfbbafbd9f9fecbf8ffffffffeabg14/eeefffffffafbfbb",
  "eg20/ebg57/efefff6f7fffffbfffffffff6fefffffafff6f6fffffffff262fffaf2ffffeg304/7g19/efb",
  "g19/bfffbf7g17/7f7fbg17/bf7fefffffefaf7f6fefffffffffeg20/"]

/-- Packed bitset 59 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask59 : Nat := sunMask% [
  "g291/bg10/6g12/bg22/7effff7g30/bfffff3g16/77g11/bg34/ebbbfffffffffbbbg21/ebbg21/bfbfff",
  "ffafffbffffeg11/eeg17/eg13/eg34/bbg23/bg16/bfffffbbfffffbg40/bg24/bffeg20/bg20/7g56/bg",
  "719/affeeg10/6efffffffag39/bg41/bffffffbfffffbg10/bg29/bbg10/bg181/bfffffffffeg42/bbff",
  "fffffff7g12/bffff6fefffffffffebg22/bg35/6g11/ebg15/7fbffff3bfffffbfffffffff73g12/bffff",
  "7g37/bg10/bfffffffffefbg10/7fefffffffff7bg23/bbffffbg12/eg11/eg14/e7fffffffag27/bbg11/",
  "bbg21/7bbg22/bbfffbbg10/bg29/bbg30/eg15/eg11/7feg33/3g17/3g58/eg61/bfffffbfffffffffeff",
  "fffeg65/eg11/eg23/7g32/effefffffeffeffffffffeffefffeg25/eg17/eg71/eg11/eg11/eg29/eg158",
  "/effeff6g35/7ffeg32/eg60/bg12/bg11/bg22/7bg16/7g23/bfeg11/efff6g11/ag13/eg20/eg66/7g10",
  "/eg11/efffffeg11/e6g34/efbg11/bg75/efbg15/eg480/efbg23/bg23/bg27/efafffefefffffffffeg2",
  "0/"]

/-- Packed bitset 60 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask60 : Nat := sunMask% [
  "fffffffeffffffeg12/efffffffffe66fffffffffef6ffff7g24/7fffffffffeeffffefeg191/bg10/6g12",
  "/bg22/6effff7g30/bg22/7g12/afffff7g211/bg13/bfffffffffbfffffbfffffbffffffff7g52/eeffeg",
  "26/effefffffffb6g28/bg17/eg11/e6ffeg614/eg76/afffffe6g16/eeg11/effffffffbg27/bfbg49/bf",
  "bfffffffbfffffbfbg37/bfffffffbfffbg191/eg35/efffffffbg27/6g11/efffff6fefffffefffffffff",
  "bg34/76g11/6g16/7ffffff3fffff3g16/7eg11/7g17/eg19/bffeg17/eg12/7fefffffffff7g37/ag32/e",
  "7fffff7fbg19/efffeffebg35/7fbg21/bfbfefbfeffffffffeffffeeg12/7g10/ebg28/effeg14/eeffff",
  "fffffef7feg33/6g15/ag29/bg97/eg22/7eg58/eg11/eg11/eeg35/efffffffeffeffeffffffff6eg10/6",
  "eg17/6g21/eg71/eg53/eg162/effeff6g35/6ffeg32/eg11/7fffffefffffeffeffffffffeg24/bg47/7g",
  "17/7g19/eg15/bfffff6g11/afffff7fffffffeg87/7fffefffffefffffefefffffffffeg13/7fffeg30/e",
  "g12/bg21/beeg15/bfffffffafbfbfbfefbfbfffeeg11/eg16/eeefffffffafffbfeg20/ebg57/efefffef",
  "7g15/efefffffbg16/e6fffaf3ffffeg324/eg25/bg21/7fbg21/eg11/6feg30/"]

/-- Packed bitset 61 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask61 : Nat := sunMask% [
  "g291/bg10/7g12/9g22/7cffff7g30/9fffffbg16/7g12/bg47/bbbg10/ddfffffffffc9bg21/bfbfffffb",
  "fffbffffeffdffffffffeeddg15/eg48/bbg23/bg16/bfffffbbfffffbfffffbg34/bg108/dg17/dfffffd",
  "g99/bbg22/bg12/bg520/eg37/bg17/bffeg11/76g16/7ffbg10/dg16/bg12/dg10/ddg16/bbfffffbffff",
  "f9g10/bg29/bbg10/bg178/effbfffffffffedg15/7g18/effffff9bg11/dg10/9fff6eg12/bg58/6g11/e",
  "g16/7ffffff7fffff7g10/77g17/7g37/bffffffff7g11/efbg10/7g11/7fbg22/bbffffbffffffbg32/77",
  "g71/5g29/dg13/dg75/cfbfffffffff7fdg33/2g17/3g19/dg38/eg18/ddg41/bffffebfffffffffefffff",
  "eg77/eg48/eg10/efffffeg11/effffffeg73/dg254/efffff7fdg69/effffffffdg16/ddg33/bg47/7g17",
  "/7g23/bg17/6g11/ag36/dg10/dg24/dg16/7g11/5dfffffffffeg11/efffffeg12/7g36/bg11/bg75/efb",
  "g496/efbg23/bg23/bg27/efbfffeg32/"]

/-- Packed bitset 62 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask62 : Nat := sunMask% [
  "g447/bfbg33/ebbg14/7g14/afffbfffffffbfffeg23/7g13/eg34/bg21/7ffbg13/bffbg12/bfffffbg61",
  "/efffeg29/eg67/efffeg614/eg44/eg55/eg61/bg39/bfbbg12/bfbg37/bg11/bg178/eg12/eg16/7g18/",
  "efffffffbfffffffff7g12/bg30/eg45/6g11/eg16/7ffffff7fffff7g10/77fffffeg49/bffffffff7fbf",
  "ffffffffefbg10/7feg47/afffffbg27/7g27/efffefffbbg11/bg22/7bbg19/efffffefbfeffffffffebf",
  "bg13/eg11/bfbg47/efffffffffeg37/6g15/af7g27/bg92/bffffeg23/eg70/eg12/eg11/eg23/effffff",
  "feffeffeffeffffffeg51/eg71/eg53/eg162/effeff7ffbg31/b6ffag32/effffbg21/eg33/bg12/bg10/",
  "bbg22/7beg15/7g19/efffbg29/bg89/7g11/7fffefffffefffffffefffffffffeg13/7g36/bg10/bg21/b",
  "eeg15/bfffffffefffbfbfefffffffeeg11/ebbg24/efffbg493/bg21/7g19/bg17/eg30/"]

/-- Packed bitset 63 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask63 : Nat := sunMask% [
  "ffeffffe7ffeffe7g11/efffffffffe66fefe6g11/7ffeg19/ee7fffefffefeeffffe6eg35/7feff6ffeg4",
  "46/7ffbg10/bg21/7fbbffffbffffffffbffbfffffbbfffffbfffffbffffffff7g25/bbfffffffbffbffff",
  "fffffeffffe6g28/bfffffe6ffefa6fffff7ffefffffffff7fffff7fffbg17/eg11/efffeg19/e67fffb7g",
  "587/6g28/b7ffafbg35/e6ffefaeffffeeffffe6fffff7ffffefffeffffffffeffaffffffff7ffffe7ffef",
  "ffffffeffffffebfbfffffffffbfffffffffeeabbfeeffefeeefefffbfffffffffbfbbffffabbffeffafbe",
  "bfffeeffffeeg24/abefffafffaebfeg152/eg11/eg23/eebfff6g11/7efeg15/efffffffaffffffffefff",
  "ff7effff7fbg16/ebafff6fefff7feff6fbfffefffff6fffff67g21/e66fffe6fffffe6g16/7ffffff7fff",
  "f67g15/e6eg27/efeffff7ffffeffffffebfbffefffffe7bfffffffffefbg10/bfaffeg12/bbeg15/bbbff",
  "e7fafffbfaffffbg27/e7fefff3fbg19/eeffeffefbg11/bg14/afffefff3bbg13/bfbfffffbbbg13/befb",
  "ffeeg23/e3bfffffffffeffeg22/bg10/efffffffffafffffeg31/7bg14/eg31/7bg27/7g47/7g13/bffff",
  "ebfff77g16/7eg35/7ffffffbg15/6fbfffffffffeg11/eabg10/6feg15/bbffffeffff6ffeffeffefffff",
  "fff6effff7g18/abefff3ffff7fbfff6ffefffffffefffffff7g41/eg17/6fffeg17/efefffff7fffeg17/",
  "efefffeg168/6fbbg25/bfffffb6ffag32/efffffefffff7fffff7ffffffffeffffffffefbeg13/bffffff",
  "fbg10/eg12/bg16/efffffeg18/7g16/ebfeffeg11/73fffffffeffffffffeafefff3fefff3fefffffffff",
  "bg23/bfffffffffbfffffeg13/afffffffffbg13/7fffefffffafffffefefffffffffeg11/bf3g47/bg15/",
  "afffffbfafefffefefffffffbfffffffafbfafbfefbfbfffeg29/efefefffffafffbfeffffffffeg11/e3g",
  "41/afffffffffbfffffefeffffe7fffffbfffffffffe7effff73g15/ee6fffef3ffff63fffag297/bg11/b",
  "ffffffffeg11/effffffffefff7fbfffefeg15/7fbffeffag14/eefffff7fffffffeg26/effe"]

/-- Packed bitset 64 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask64 : Nat := sunMask% [
  "ffeffffe7fffffeg12/efffffffffe66g39/ef7fffffffffeeffffefeg40/eg502/bfffffffffbfffffbff",
  "fffbffffffff7g47/effffe6g40/a6g18/7fffff7fffbg17/eg11/efffeg614/6g74/efbfffffeeffffeef",
  "ffff7ffffeg33/eg15/bfbg49/bfbfffffbfffffffbfbg37/bfffffbfffffbg191/eg35/efffffffag15/e",
  "g29/6fefffffeg14/7fffff77g22/76g11/6g16/7g12/7g16/7g30/eg16/efffffeffffff7g10/eg14/eg4",
  "7/eg33/7fffff7g21/efffeffeg36/7fbg21/bfbg13/bfffffeeg136/eg127/efffff7g17/eg58/eg11/eg",
  "12/eg11/efeg21/efffffffeffeffeffffffff6effff7g24/7g13/eg302/6ffbg31/b6ffag44/7g14/eg99",
  "/7g19/eg15/3g17/bfffff3fffffffeg73/bg13/7fffefffffbfffffefefffffffffeg11/bf7g47/bg21/b",
  "fefeg13/bfffffffafbfafbfefbfbfffeg39/afffffeffffffffeg11/e3g57/efefffff7g15/e7efffff3g",
  "17/7fffff3ffffebfffag345/bg21/7fbg35/eg29/e"]

/-- Packed bitset 65 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask65 : Nat := sunMask% [
  "ffeffffe7fffffe7g11/efffffffffe67g39/ef7fffffffffeeffffe6eg35/7ffffeg449/7g68/bfffffbf",
  "fffffff7g26/bg746/6g28/bfffag41/efaeffffeeffffeefffff7ffffeg15/bffffffff7ffffffffeg14/",
  "ebfbg21/bfbg15/bfffffffffbfbfffffbfffffffafbebfffeefffffeg30/affffebfeg152/eg11/eg23/e",
  "eg35/efffffffbffffffffeffffffeg25/bfff6g16/efffff6fffff7g22/e6g29/7g65/7ffffeffffffeff",
  "fffeffffff7g10/eg14/eg39/7fefffffeg33/7fffff7g21/eeg44/bg13/bfffffffffbg13/bffffffeg24",
  "/7g10/effeg97/eg127/efffff7g17/eg203/7g83/efffff7g23/eg175/bg31/b7ffbg38/efffff7g59/eg",
  "54/7g16/ebfeg14/73g23/3fffff7feg43/bg43/7fffefffffbfffffeg11/eg11/bf7g47/bg39/bfffffff",
  "bfffafbfefbfbg43/afffffeffffffffeg11/e3g51/bfffffefeg22/7effff73g17/7fffff3ffff63fffag",
  "297/bg20/eg11/eg36/7fffffffag56/effe"]

/-- Packed bitset 66 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask66 : Nat := sunMask% [
  "fffffffefffeg25/e6eg16/7ffeg21/7fffefffefeeffffffeg504/bg21/7g16/bffbg12/bfffffbg782/e",
  "g82/eeg11/7ffffeg101/bfbbg12/bfbg37/bg11/bg190/eeg16/7efeg15/efffffffag20/7g24/eg28/77",
  "g22/76g11/eg16/7ffffff7fffff7g17/eg29/eg17/bfbffeffffff7bfffffffffefbg12/eg17/eg27/bfa",
  "ffffbg28/7g27/efffeffffbg11/bg23/bg39/efbg76/efffffffffeg37/7g15/eg122/bffffeg23/eg70/",
  "eg11/eeg11/eg23/efffffffeffeffefffffffffeffff7g46/efffffff7g63/eg25/7g27/eg168/7ffbg31",
  "/b6g35/eg17/7ffffffffeg33/bg23/bg41/7g19/eg33/bg13/efffffffffbg23/bg53/7fffefffffbffff",
  "fffefffffffffeg11/bf3g47/bg21/bfefffffefefffffffbfffffffefffafbfefffffffeg541/efeg15/7",
  "g23/eg13/eg30/"]

/-- Packed bitset 67 in the quad geo8r05pos z certificate. -/
noncomputable def certificateQuadGeo8R05PosZMask67 : Nat := sunMask% [
  "ffeffffe7ffffff7g11/efffffffffe6ffffe6g46/eeffffffeg40/6g463/bg21/7fbfffffbffffffffbff",
  "bfffffbbfffffbfffffbg43/bg738/6g34/bg36/effefffffffeeg11/7g35/7ffeg43/eeffefffffffffbf",
  "ffffffffbfbbffffbbfffeffafbebfffeeg36/afffafbg154/eg35/eeg17/eg17/efffffffbffffffffeg3",
  "6/6g10/efbfffefffff6fffff77g22/77fffe6g23/7g11/6g46/eg24/effffff7g10/eg14/effeg12/bfeg",
  "15/bfbfffffefffbfag33/7fffff3fbg19/efffeffffbg11/bg14/afffeffffbg23/bbg16/bg28/7g47/eg",
  "15/eg31/7bg14/eg122/bffffebg22/eg42/bg15/7fbg22/eg29/bbffffeffff6ffeffeffefffffffffeg2",
  "9/7g10/6ffeg15/7g41/eg41/efffff7g199/bg25/bfffffb6g41/eg11/7g83/efffffeg18/7g16/ebfeff",
  "eg11/73g23/3fefffbfeg63/ag27/efffffbg29/bf7g47/bg15/afffffbfffffffefefffffffbfffffffaf",
  "ffafffefffffffeg45/effffffffeg12/3g41/bg17/effffeg18/efffff3g17/7fffef3ffffeffffbg297/",
  "bg11/bffffffffeg11/effffffffefffffffffefeg15/7fbffeffag56/effe"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R05PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R05PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g4320/"])
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R05PosZMask2
private noncomputable def m4c0 : Nat := certificateQuadGeo8R05PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo8R05PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo8R05PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo8R05PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo8R05PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo8R05PosZMask8
private noncomputable def m9c0 : Nat := certificateQuadGeo8R05PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R05PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R05PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R05PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R05PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R05PosZMask14
private noncomputable def m14c0 : Nat := certificateQuadGeo8R05PosZMask15
private noncomputable def m15 : Nat := (sunMask% ["g4320/"])
private noncomputable def m16 : Nat := (sunMask% ["g4320/"])
private noncomputable def m17 : Nat := certificateQuadGeo8R05PosZMask16
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := (sunMask% ["g4320/"])
private noncomputable def m20 : Nat := certificateQuadGeo8R05PosZMask17
private noncomputable def m21 : Nat := certificateQuadGeo8R05PosZMask18
private noncomputable def m22 : Nat := certificateQuadGeo8R05PosZMask19
private noncomputable def m23 : Nat := (sunMask% ["g4320/"])
private noncomputable def m24 : Nat := (sunMask% ["g4320/"])
private noncomputable def m25 : Nat := certificateQuadGeo8R05PosZMask20
private noncomputable def m26 : Nat := certificateQuadGeo8R05PosZMask21
private noncomputable def m27 : Nat := certificateQuadGeo8R05PosZMask22
private noncomputable def m27c0 : Nat := certificateQuadGeo8R05PosZMask23
private noncomputable def m27c450 : Nat := certificateQuadGeo8R05PosZMask24
private noncomputable def m28 : Nat := certificateQuadGeo8R05PosZMask25
private noncomputable def m29 : Nat := certificateQuadGeo8R05PosZMask26
private noncomputable def m30 : Nat := certificateQuadGeo8R05PosZMask27
private noncomputable def m31 : Nat := certificateQuadGeo8R05PosZMask28
private noncomputable def m32 : Nat := certificateQuadGeo8R05PosZMask29
private noncomputable def m33 : Nat := certificateQuadGeo8R05PosZMask30
private noncomputable def m34 : Nat := certificateQuadGeo8R05PosZMask31
private noncomputable def m35 : Nat := certificateQuadGeo8R05PosZMask32
private noncomputable def m36 : Nat := certificateQuadGeo8R05PosZMask33
private noncomputable def m37 : Nat := certificateQuadGeo8R05PosZMask34
private noncomputable def m38 : Nat := certificateQuadGeo8R05PosZMask35
private noncomputable def m39 : Nat := certificateQuadGeo8R05PosZMask36
private noncomputable def m40 : Nat := certificateQuadGeo8R05PosZMask37
private noncomputable def m41 : Nat := certificateQuadGeo8R05PosZMask38
private noncomputable def m42 : Nat := certificateQuadGeo8R05PosZMask39
private noncomputable def m43 : Nat := certificateQuadGeo8R05PosZMask40
private noncomputable def m44 : Nat := certificateQuadGeo8R05PosZMask41
private noncomputable def m45 : Nat := certificateQuadGeo8R05PosZMask42
private noncomputable def m46 : Nat := certificateQuadGeo8R05PosZMask43
private noncomputable def m47 : Nat := certificateQuadGeo8R05PosZMask44
private noncomputable def m48 : Nat := certificateQuadGeo8R05PosZMask45
private noncomputable def m48c0 : Nat := certificateQuadGeo8R05PosZMask46
private noncomputable def m48c450 : Nat := certificateQuadGeo8R05PosZMask47
private noncomputable def m49 : Nat := certificateQuadGeo8R05PosZMask48
private noncomputable def m50 : Nat := certificateQuadGeo8R05PosZMask49
private noncomputable def m51 : Nat := certificateQuadGeo8R05PosZMask50
private noncomputable def m52 : Nat := certificateQuadGeo8R05PosZMask51
private noncomputable def m53 : Nat := certificateQuadGeo8R05PosZMask52
private noncomputable def m54 : Nat := certificateQuadGeo8R05PosZMask53
private noncomputable def m55 : Nat := certificateQuadGeo8R05PosZMask54
private noncomputable def m56 : Nat := certificateQuadGeo8R05PosZMask55
private noncomputable def m57 : Nat := certificateQuadGeo8R05PosZMask56
private noncomputable def m58 : Nat := certificateQuadGeo8R05PosZMask57
private noncomputable def m59 : Nat := certificateQuadGeo8R05PosZMask58
private noncomputable def m60 : Nat := certificateQuadGeo8R05PosZMask59
private noncomputable def m61 : Nat := certificateQuadGeo8R05PosZMask60
private noncomputable def m62 : Nat := certificateQuadGeo8R05PosZMask61
private noncomputable def m63 : Nat := certificateQuadGeo8R05PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo8R05PosZMask63
private noncomputable def m65 : Nat := certificateQuadGeo8R05PosZMask64
private noncomputable def m66 : Nat := certificateQuadGeo8R05PosZMask65
private noncomputable def m67 : Nat := certificateQuadGeo8R05PosZMask66
private noncomputable def m68 : Nat := certificateQuadGeo8R05PosZMask67

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [48105, 266318, 63059, 48122, 77, 180, 266332, 208149, 104187, 48881, 313, 266359, 125485,
    66931, 63152, 27098, 103079, 52615, 26889, 340022, 45168, 10403, 100745, 10382, 161253,
    286005, 193354, 260720, 10479, 148648, 64478, 38912, 299002, 157876, 419, 272225, 61582,
    248816, 94511, 199489, 103226, 229266, 94728, 338058, 27872, 272394, 331586, 109201, 10787,
    10501, 129445, 193434, 95098, 139972, 217508, 115582, 53652, 286066, 52710, 52722, 233585,
    377310, 139996, 301788, 266525, 79997, 199647, 94813, 139966, 177865, 95215, 125648, 70302,
    125154, 126958, 95188, 243516, 43766, 412976, 94887, 125218, 48268, 11628, 205579, 111841,
    44109, 302158, 247961, 872, 956, 107144, 150555, 360390, 79577, 11580, 54048, 35940, 902,
    233569, 35029, 48593, 136400, 196141, 64889, 226544, 37913, 260916, 80634, 12158, 150770,
    206226, 163900, 95565, 28721, 157928, 70755, 209415, 163839, 70961, 95229, 108866, 1165,
    189547, 95413, 208838, 127420, 100991, 129953, 12239, 39388, 136436, 1614, 95646, 28115,
    158278, 293900, 44763, 150634, 68493, 162033, 168464, 45227, 1268, 268478, 49939, 129891,
    11516, 104607, 12634, 271527, 40033, 208904, 147255, 2306, 1868, 369334, 80969, 1880, 351570,
    190334, 81019, 80658, 270773, 64129, 414018, 62169, 42889, 39684, 185837, 206475, 2052,
    321289, 71801, 206506, 291525, 112078, 322351, 343382, 400361, 379764, 201684, 163566, 243801,
    164206, 164219, 206575, 31014, 169795, 291357, 127495, 2400, 130117, 12677, 180338, 82841,
    45446, 13556, 142852, 142936, 220490, 127771, 240740, 205949, 198526, 372200, 187426, 239782,
    200252, 187613, 163601, 54458, 107948, 226818, 351046, 326884, 109564, 181276, 108951, 357229,
    38355, 101429, 81469, 167348, 81528, 303199, 63748, 67467, 160949, 313152, 200187, 193610,
    82116, 290154, 12461, 14913, 208943, 243648, 136766, 48542, 36361, 222657, 72101, 151559,
    71482, 103753, 123707, 15040, 322594, 162142, 226866, 96744, 97739, 405417, 31228, 406965,
    279915, 105464, 82617, 389564, 143472, 177981, 170491, 195726, 30217, 36661, 300695, 108454,
    107538, 190242, 137500, 15664, 351103, 273529, 47031, 309190, 254996, 62373, 85124, 261773,
    17269, 110283, 15853, 36768, 143615, 15990, 47113, 132638, 294354, 30507, 67607, 171129,
    262229, 206171, 50337, 63258, 350489, 5222, 153628, 101684, 54201, 335541, 14047, 13276,
    44853, 217702, 272995, 131608, 212473, 40792, 117499, 168943, 167123, 31171, 282514, 189757,
    327369, 179474, 143220, 190044, 282574, 284837, 322754, 116868, 50679, 85625, 339664, 170791,
    143254, 110132, 15178, 180915, 268657, 123399, 325230, 96834, 139449, 347855, 250656, 65128,
    189837, 83489, 170339, 222412, 40296, 4288, 73695, 212070, 15325, 137394, 147492, 180714,
    132088, 415020, 190202, 55194, 84913, 212363, 333747, 209645, 113383, 131051, 196628, 309124,
    162319, 221409, 151929, 267889, 273217, 83713, 96964, 3450, 218098, 266819, 17263, 53154,
    261754, 53183, 305045, 46594, 30332, 65683, 85226, 17293, 48661, 361437, 209344, 15945,
    294942, 132509, 117189, 132585, 181598, 210802, 208958, 147540, 327332, 186054, 131355,
    123891, 248025, 143637, 63476, 102329, 131374, 200664, 14687, 223056, 235508, 74037, 85492,
    103863, 270841, 55560, 30685, 103876, 153641, 277954, 72182, 372230, 268581, 226594, 286676,
    73359, 291660, 327203, 304748, 196191, 243352, 46456, 189814, 44281, 127338, 97953, 362157,
    337612, 268371, 262102, 56396, 229508, 16897, 36516, 255339, 170429, 4425, 137385, 73753,
    3219, 161611, 190164, 16916]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [200474, 117832, 194211, 341142, 67043, 280428, 372525, 84938, 98140, 82734, 162332, 229788,
    294900, 271632, 110271, 131186, 281064, 132405, 178216, 181582, 164409, 325058, 288271,
    209687, 55481, 3544, 149983, 72674, 141028, 85474, 340068, 16282, 44354, 3658, 189939, 112873,
    124805, 5288, 167639, 408443, 319563, 305100, 351118, 118188, 309270, 144610, 85977, 113629,
    288389, 316740, 290949, 244441, 86046, 416313, 295261, 392690, 212932, 414062, 410937, 389466,
    341239, 356874, 369610, 335703, 362468, 320741, 177570, 190945, 259100, 354211, 256134,
    407848, 393717, 327501, 197846, 295380, 414065, 133251, 230215, 223813, 256182, 213231,
    242487, 312286, 269710, 262778, 105991, 56832, 429728, 380367, 293096, 396449, 395689, 201826,
    206926, 249038, 106094, 315233, 369653, 213397, 425785, 141208, 409473, 355582, 141224, 57031,
    416351, 331895, 244838, 269002, 391662, 145505, 139677, 241500, 137940, 271701, 202234, 32244,
    213602, 305595, 287845, 352321, 19743, 19744, 414107, 344718, 391242, 429688, 400192, 209922,
    410977, 20049, 20077, 202481, 263325, 209981, 126544, 332122, 323245, 425152, 251420, 367541,
    354826, 87487, 213858, 230728, 263394, 407091, 146130, 138926, 208341, 202687, 220609, 397469,
    371394, 379042, 191439, 214048, 311761, 390432, 274741, 20449, 299647, 227146, 325675, 32556,
    32566, 155142, 188923, 257289, 423772, 348471, 106514, 155246, 388225, 215220, 398060, 379574,
    22859, 227430, 194906, 354722, 215330, 366178, 8384, 377423, 106544, 281218, 161686, 243033,
    23014, 109123, 47581, 394834, 364849, 48734, 59514, 372053, 303413, 299761, 429752, 316497,
    128305, 120831, 76681, 23240, 264434, 402324, 297252, 411574, 45023, 280868, 307116, 429766,
    428296, 404526, 165318, 380816, 257413, 241731, 380836, 23465, 420121, 192786, 8946, 321050,
    369451, 249194, 289478, 412615, 399190, 257445, 397192, 278604, 361377, 264604, 426687,
    115341, 349526, 365280, 371005, 428136, 184426, 161730, 349626, 318699, 393278, 414514,
    165378, 197391, 114647, 246220, 246224, 187727, 33588, 328946, 232250, 232272, 378005, 410493,
    411124, 396252, 330633, 400277, 307501, 232334, 99802, 381182, 307536, 216062, 121419, 422236,
    321839, 225502, 393367, 99836, 394422, 297643, 324483, 429790, 179845, 404569, 265050, 249250,
    276746, 257688, 414562, 156559, 184886, 339606, 121632, 340359, 60662, 77284, 60682, 403002,
    351348, 392436, 363402, 417333, 429793, 405440, 77470, 270350, 77566, 421495, 156676, 307923,
    350701, 257753, 406899, 77695, 134350, 265209, 429386, 225794, 382828, 77785, 287181, 134451,
    299825, 185165, 265305, 121977, 92108, 397341, 342656, 351393, 363502, 429002, 265379, 404684,
    388757, 422783, 216674, 342767, 414641, 298076, 254866, 317229, 425769, 419108, 388836,
    240260, 422815, 185430, 407422, 308394, 351427, 373878, 234818, 380947, 146767, 333462,
    298381, 269532, 162944, 346001, 287435, 279037, 277464, 108675, 351600, 320029, 321745,
    146860, 384436, 37384, 148562, 331287, 280272, 384467, 325583, 354167, 146926, 26106, 93361,
    407534, 382612, 100401, 141850, 416209, 205044, 210617, 303616, 233329, 253524, 334895,
    298676, 226290, 207993, 266089, 350262, 157450, 284490, 266118, 333643, 372403, 329531,
    330270, 277768, 284556, 122991, 415660, 122995, 353789, 427014, 429699, 395566]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9950]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 24 30 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9950]
private theorem eq3 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [38767, 93967, 108712, 66773, 87, 235252, 43845, 64510, 129675, 38832, 10082, 43607, 64040,
    45208, 103105, 300216, 34557, 279555, 125134, 37668, 26807, 94186, 27009, 37595, 268021,
    94030, 68228, 303693, 69773, 100670, 293737, 484, 34662, 38875, 163755, 104088, 94476, 129741,
    48524, 79012, 298916, 42518, 61593, 27007, 10781, 248573, 64589, 79109, 44585, 300178, 317036,
    163349, 285999, 235671, 311053, 303775, 52675, 11589, 272019, 10340, 250099, 39062, 39375,
    39307, 95542, 259583, 236340, 45351, 205845, 112190, 95036, 139372, 79907, 290015, 235462,
    193420, 161506, 53744, 272425, 36037, 124621, 217628, 243523, 158061, 166793, 166956, 53743,
    79562, 10637, 101207, 1388, 95343, 28582, 266594, 287999, 361412, 70484, 180240, 95280, 37601,
    95001, 80615, 150747, 28669, 70864, 49925, 281632, 28546, 79538, 208727, 37921, 187501,
    169462, 158227, 11053, 79645, 199614, 103407, 147137, 107359, 49306, 80572, 128708, 97320,
    1179, 45289, 1462, 29307, 287373, 149929, 284674, 268490, 222041, 348727, 294268, 180827,
    335594, 294004, 107062, 300366, 44679, 124587, 158081, 101613, 95018, 53891, 382678, 260213,
    299174, 268520, 81073, 68426, 116149, 327238, 299440, 14879, 340051, 169692, 400892, 199868,
    16428, 255312, 84409, 14418, 236806, 107461, 50756, 198731, 144157, 193805, 84137, 54746,
    108366, 28477, 12305, 35406, 44604, 140316, 158038, 96125, 112546, 286847, 101022, 43746,
    63696, 70734, 64926, 198626, 27957, 70651, 312830, 3748, 136515, 303978, 199797, 46722,
    294153, 104652, 308905, 222765, 209446, 272581, 193536, 2552, 404025, 101190, 186682, 82967,
    159110, 408600, 292880, 2929, 95875, 187110, 43088, 110054, 83044, 130472, 272859, 228111,
    209222, 36424, 170757, 109820, 300098, 168599, 117991, 46923, 115057, 127306, 102109, 282658,
    223380, 73517, 170359, 98025, 16843, 50935, 240754, 43227, 371577, 212584, 84953, 382939,
    364434, 83732, 235684, 17225, 83807, 56449, 320127, 164370, 190261, 312238, 14636, 196665,
    226689, 223446, 211169, 261453, 325238, 341041, 126362, 302544, 294396, 117905, 16231, 50355,
    150115, 30633, 62057, 279439, 31976, 152124, 53952, 70659, 158262, 104614, 71078, 46715,
    62123, 314957, 80725, 253946, 66400, 375444, 66440, 272754, 109697, 13996, 95810, 255733,
    217678, 236178, 389011, 315015, 116012, 46426, 209195, 104949, 294507, 117478, 111879, 143784,
    261919, 160968, 105400, 117568, 29931, 44706, 229901, 239683, 126124, 294553, 150095, 256072,
    212292, 159248, 212319, 244255, 258526, 65378, 136818, 73456, 140735, 162213, 4192, 382697,
    40990, 73578, 409842, 290093, 105009, 144033, 167503, 111598, 15354, 30031, 230037, 66839,
    151749, 346777, 108036, 313108, 55126, 151766, 270415, 132063, 267062, 65599, 273176, 50998,
    371594, 73869, 163243, 209267, 30207, 107528, 331666, 82717, 337417, 143564, 131179, 282253,
    4880, 321453, 55298, 201385, 36751, 186592, 278035, 126310, 51115, 177464, 212663, 405716,
    56174, 230029, 55441, 273255, 335674, 18130, 105808, 65773, 51204, 261890, 65789, 103485,
    282619, 241447, 16313, 43329, 196241, 171303, 132916, 390747, 32072, 379853, 32085, 405773,
    365571, 44382, 139577, 144815, 242464, 86347, 322870, 419717, 313222, 182098, 18652, 18887,
    322961, 240461, 417043, 244685, 68837, 256281, 313404, 87055, 202191, 6584, 6597, 349011,
    254558, 274471, 305645, 383695, 197934, 224204, 419734, 191453, 172076, 383870, 399762,
    188782, 231888, 192536, 245765, 353022, 257296, 66705, 428095, 76455, 394850, 348310, 215540,
    8727, 120893, 342164]
private theorem eq4c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 3, 4) (1, 1, 0) c4c0
  = m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat :=
  [353132, 246061, 194931, 76857, 8969, 203538, 76952, 62697, 76995, 264586, 378753, 410429,
    259601, 413601, 375051, 203677, 106593, 180106, 259500, 260425, 289601, 307444, 193057,
    186849, 297588, 376886, 193208, 225551, 396513, 99939, 364055, 121596, 340331, 353380, 392425,
    232556, 423589, 77397, 366483, 24537, 259354, 236262, 219648, 354358, 106719, 426726, 399365,
    421365, 428863, 363506, 397681, 216607, 386935, 403815, 330244, 403870, 388106, 78246, 122137,
    422990, 387013, 407789, 48017, 371089, 414898, 291223, 25809, 135458, 135829, 419183, 334450,
    124306, 205036, 52507, 93684, 327059, 388942, 122875, 108258, 329951, 378720, 411211]
private theorem eq4c450 : m4c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 3, 4) (1, 1, 0)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 3, 4) (1, 1, 0) (c4c0
  ++ c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat :=
  [111275, 45153, 37504, 69631, 94152, 34350, 10137, 45769, 136235, 34535, 210776, 94355, 208479,
    180188, 142038, 45932, 220322, 69911, 68273, 66784, 139853, 78999, 150343, 64759, 199733,
    35427, 27117, 142061, 68314, 61667, 80347, 35076, 35124, 95262, 208826, 101642, 12697, 197563,
    62190, 136999, 15147, 48148, 35826, 80520, 42644, 129928, 80367, 45377, 115944, 61798, 272340,
    104764, 158134, 48954, 266558, 49984, 53934, 205554, 407895, 236738, 101274, 247850, 200316,
    168926, 322623, 123386, 102061, 262059, 55007, 153232, 74503, 278183, 130829, 310237, 261411,
    321311, 36570, 132282, 313019, 158830, 113423, 218471, 85330, 291716, 233834, 252963, 138862,
    17680, 17696, 334618, 3686, 84279, 408451, 137715, 419222, 372267, 406836, 393565, 362637,
    145582, 182389, 145686, 138044, 401138, 382720, 367520, 393872, 139696, 416383, 409512,
    278800, 395533, 42489, 26155, 205198, 235990, 355163]
private theorem eq5 : m4 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [63133, 94226, 205404, 26795, 298, 34454, 139829, 10199, 10137, 42528, 34350, 124490, 180188,
    94418, 45769, 49246, 107172, 277821, 228017, 210776, 37626, 272136, 94355, 48148, 725, 142061,
    94572, 45945, 100839, 111307, 186652, 95440, 129161, 243544, 11758, 69910, 44610, 66340,
    316994, 11410, 101642, 66784, 11556, 934, 189518, 221053, 139853, 100916, 186893, 95262,
    150756, 104764, 79977, 221975, 334911, 49480, 189624, 26710, 10648, 139036, 104744, 80548,
    80520, 35076, 35216, 35124, 205702, 11520, 217597, 303897, 143005, 211610, 268502, 208208,
    148727, 197563, 81785, 206490, 164461, 30951, 200316, 400636, 130829, 147834, 291716, 100903,
    80347, 42644, 1628, 45377, 61798, 205833, 272340, 269914, 369008, 115646, 49554, 229318,
    357771, 114931, 253884, 104703, 360418, 29681, 82205, 169728, 161934, 167092, 65321, 163400,
    158349, 322623, 15147, 262059, 153232, 241254, 153255, 302642, 74503, 272933, 339852, 295041,
    280156, 132282, 362177, 381386, 218471, 85330, 256005, 233834, 17696, 337382, 408451, 137715,
    18467, 362637, 19021, 145686, 263174, 145862, 367520, 148291, 393872, 416383, 429808, 120666,
    336350, 417967, 324347, 329821, 51636, 23282, 393963, 423364, 360043, 207558, 234427, 60081,
    420746, 156094, 387254, 48389, 232376, 100027, 278800, 265520, 428674, 185477, 102916, 414687,
    26155, 100491, 160613, 205198, 359319]
private theorem eq6 : m4 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38, 45153, 43537, 315675, 37504, 63949, 78769, 69631, 34397, 269584, 45769, 63109, 94206,
    10108, 100712, 124430, 10137, 27910, 43696, 78999, 27861, 195222, 316994, 45932, 220322,
    298967, 150343, 64759, 208479, 69911, 100903, 222009, 39026, 243544, 42528, 27500, 35826,
    35216, 208826, 169247, 158158, 35427, 209432, 304132, 253884, 292488, 205439, 44610, 80347,
    195825, 42644, 35124, 11831, 123249, 61798, 280391, 269914, 95523, 101642, 49984, 13418,
    357771, 239624, 81107, 222851, 4107, 124960, 72214, 108998, 268612, 31205, 107414, 356832,
    102061, 304435, 16704, 83431, 55007, 153232, 97981, 40996, 130829, 261411, 321311, 55944,
    3399, 212128, 17680, 372267, 268780, 259778, 274187, 309418, 86750, 19449, 19641, 416383,
    207293, 425347, 328592, 156094, 385915, 111110, 409512, 278800, 394265, 379332, 232838]
private theorem eq7 : m4 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [315675, 37504, 69631, 34397, 78771, 205404, 10108, 34454, 139835, 63109, 34350, 10199, 94418,
    45769, 100892, 124430, 42528, 94218, 272136, 94355, 205439, 94206, 277821, 37626, 142038,
    78998, 314912, 186652, 27910, 45945, 94572, 44610, 104249, 169247, 934, 221053, 160766,
    279569, 205710, 208826, 79795, 222009, 45932, 253884, 123094, 64679, 298967, 12182, 35826,
    195825, 35216, 229067, 280391, 269914, 44813, 11556, 11894, 115646, 125168, 143005, 268502,
    193526, 64843, 81107, 206490, 356832, 130829, 85167, 147834, 103818, 126341, 212128, 142831,
    100903, 34856, 34889, 35124, 1642, 123249, 49984, 221975, 369008, 35427, 357771, 304132,
    247850, 205743, 65021, 291557, 337865, 2960, 163400, 136509, 223317, 108998, 268612, 102061,
    304435, 55007, 241254, 74474, 73534, 302642, 74503, 55066, 310237, 272933, 339852, 261411,
    55157, 167192, 140901, 3399, 304562, 85347, 331549, 291716, 212113, 31831, 229098, 223090,
    309258, 408451, 362296, 118446, 398729, 415063, 19021, 274187, 415086, 114231, 367520, 148291,
    352429, 241600, 155441, 23282, 189408, 423370, 360043, 234427, 156094, 414967, 24148, 204370,
    77409, 385915, 121914, 238631, 216698, 415000, 298693]
private theorem eq8 : m4 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9c0 : List Nat :=
  [38767, 93967, 34350, 10110, 235252, 205404, 63109, 64510, 124490, 94418, 42528, 34454, 26807,
    37599, 94186, 26824, 27009, 104077, 293746, 10199, 303695, 79012, 277821, 104088, 272136,
    34662, 129741, 48148, 10428, 45769, 94206, 64458, 27007, 107172, 49246, 298916, 66340, 94476,
    279270, 300178, 79109, 94572, 228017, 317036, 248573, 10301, 64589, 69910, 314912, 109217,
    52635, 10648, 79907, 49382, 279569, 139372, 221053, 311055, 186652, 235671, 39307, 186893,
    123094, 27608, 101207, 11520, 205863, 70651, 208727, 199614, 45945, 12182, 35406, 80615,
    161506, 266594, 369008, 70484, 11758, 115646, 142791, 79190, 150747, 95343, 221975, 11556,
    147137, 934, 139036, 100903, 64787, 1179, 64911, 287999, 166793, 48484, 95280, 294004, 107062,
    80579, 1642, 70734, 150756, 27957, 348727, 49925, 95542, 49554, 38131, 143005, 268490, 189624,
    80984, 211610, 64843, 1929, 253884, 272604, 107359, 65321, 335594, 244301, 272095, 108366,
    44671, 140316, 96125, 112556, 205710, 63696, 205833, 269914, 299122, 12037, 66420, 36062,
    211596, 268502, 35484, 169865, 193526, 252804, 201574, 294268, 340051, 206490, 82207, 169728,
    255733, 16428, 95874, 236599, 67184, 400636, 335579, 123358, 54944, 49700, 140357, 209202,
    273494, 364434, 144157, 84058, 337382, 44679, 35216, 158081, 123249, 149111, 30736, 199797,
    288054, 293209, 294112, 114931, 189705, 269644, 205743, 325728, 236516, 299440, 108942, 14019,
    291557, 178833, 161934, 163400, 217678, 46372, 286188, 211875, 54925, 389011, 350470, 130472,
    272859, 261108, 304297, 96692, 73256, 320700, 115057, 102025, 15147, 160976, 50756, 171164,
    243916, 409842, 50935, 272933, 381021, 250499, 113419, 30300, 178149, 164370, 346285, 147834,
    312238, 125438, 103818, 331409, 331549, 273255, 31784, 331336, 212113, 51178, 117919, 261890,
    65789, 54746, 279439, 212719, 153589, 147232, 103500, 44604, 101576, 80367, 79645, 43938,
    64926, 160808, 303706, 46715, 322474, 148727, 344215, 66400, 39968, 151326, 169692, 109697,
    14000, 2929, 30936, 351635, 71421, 83044, 116012, 39764, 12557, 261919, 117991, 14418, 190340,
    229893, 152299, 322623, 16531, 294553, 101442, 279349, 112780, 212319, 73370, 143939, 73451,
    317689, 136818, 44267, 116527, 262074, 50804, 241254, 170840, 4194, 74474, 152490, 302642,
    98025, 74503, 396676, 140427, 73640, 292320, 4350, 167503, 252889, 339852, 74551, 132063,
    4566, 371579, 371594, 167192, 63402, 163243, 18016, 311644, 137458, 51062, 152641, 82717,
    109034, 300551, 235692, 132282, 140941, 56044, 3459, 56449, 38448, 49015, 393438, 36727,
    201385, 186592, 190261, 124977, 364964, 206067, 226522, 62458, 85330, 230029, 55441, 271670,
    261453, 254669, 31831, 137623, 16125, 18130, 267190, 140546, 51200, 208808, 282619, 340104,
    108107, 152124, 97242, 250843, 132916, 18415, 32085, 393453, 390386, 405773, 18467, 309302,
    171549, 392278, 288510, 118446, 125322, 293317, 398673, 18887, 415063, 415086, 290401, 244781,
    142490, 145422, 191136, 349011, 87094, 6634, 333797, 251308, 305645, 145756, 254569, 408532,
    202461, 367520, 202544, 357574, 197934, 87524, 352429, 379065, 87668, 388399, 114265, 271117,
    257254, 199084, 317377, 89768, 429808, 257319, 120603, 228769, 66705, 406869, 324347, 329821,
    307042, 429833, 165913, 184167, 8663, 8677, 329863, 421382, 393942, 23282, 393963, 220968,
    423364, 360043, 366273, 264586, 174156, 203652, 375063, 414880, 350633, 394942, 276496, 60164,
    184635, 297444, 193057, 361896, 232376, 329060, 396513, 9610, 248150, 357085, 284118, 24306,
    353380]
private theorem eq9c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 1, 4) (1, 1, 0) c9c0
  = m9c0 := by decide +kernel
private noncomputable def c9c450 : List Nat :=
  [180133, 204294, 423589, 353397, 100027, 77409, 91789, 363463, 249346, 265345, 235870, 345709,
    297993, 225897, 371263, 372126, 325484, 232839, 78311, 265745, 281441, 265802, 185477, 100285,
    138965, 397419, 414687, 280740, 239233, 135780, 233302, 419183, 205036, 205064, 383346,
    308700, 298693, 205198, 359319, 329951, 415245, 205330]
private theorem eq9c450 : m9c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 1, 4) (1, 1, 0)
  c9c450 = m9 := by decide +kernel
private theorem eq9 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 1, 4) (1, 1, 0) (c9c0
  ++ c9c450) = m9 := (fastChain eq9c0 eq9c450)
private noncomputable def c10 : List Nat :=
  [66773, 63133, 298, 10137, 87, 43607, 26795, 43845, 94030, 69775, 279555, 34648, 48524, 142061,
    38875, 45209, 103026, 293737, 268021, 300216, 37626, 43783, 492, 26737, 52675, 61593, 10781,
    94355, 115432, 163349, 79929, 95440, 139829, 26710, 28477, 160788, 104764, 124621, 195, 66881,
    49306, 210776, 272425, 39470, 45351, 100839, 725, 12305, 28546, 11840, 37921, 180240, 11589,
    166956, 235462, 10340, 45796, 10637, 35076, 53744, 61821, 1005, 315692, 217597, 334911, 49480,
    37601, 44585, 80548, 11433, 28582, 247817, 81073, 2552, 285999, 312149, 104744, 95001, 70659,
    97320, 124587, 70864, 45377, 281632, 48954, 36037, 112380, 208208, 268520, 322535, 272754,
    292894, 164461, 167092, 180827, 14932, 54500, 200316, 268567, 130531, 150095, 282658, 127626,
    153255, 198731, 16843, 193805, 380284, 152917, 325238, 5204, 178233, 312784, 80520, 1388,
    42644, 1628, 46702, 163873, 95262, 101613, 115944, 79538, 29307, 3748, 136515, 3801, 62123,
    81785, 327238, 375444, 104703, 71823, 360418, 14879, 54864, 400892, 13996, 159110, 2246,
    293516, 304005, 164092, 236178, 38351, 315015, 46399, 136606, 229497, 158349, 209222, 143784,
    233750, 65378, 262057, 73456, 140735, 73534, 40990, 212055, 140784, 278200, 290093, 230037,
    17054, 30207, 107528, 382939, 140474, 304549, 362177, 351678, 177462, 18105, 153478, 152901,
    369274, 218471, 256005, 196665, 226689, 223446, 56174, 291716, 105808, 65773, 170606, 153071,
    36853, 379853, 355426, 139577, 144815, 242464, 190910, 86347, 313222, 392947, 373947, 362637,
    334986, 256281, 254558, 249667, 389858, 263174, 145862, 227993, 141294, 251437, 393872,
    172076, 263476, 334774, 428095, 247767, 276022, 348310, 8727, 120893, 353132, 76786, 203538,
    76952, 234427, 76995, 259601, 60081, 203677, 376887, 412800, 392425, 77397, 354358, 421365,
    222354, 92089, 363506, 421472, 397681, 216607, 386935, 403815, 415000, 265520, 78297, 258199,
    102916, 371089, 217072, 267609, 350768, 135829, 334450, 93684, 100491, 388942, 108256, 354935,
    185685]
private theorem eq10 : m9 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26580, 69608, 195205, 100625, 34397, 48448, 63133, 26795, 107882, 108723, 100712, 34402, 43607,
    179231, 142053, 298, 94030, 157865, 103067, 94096, 103026, 61593, 26737, 115432, 44585, 725,
    129699, 293786, 210776, 11589, 293737, 66881, 45796, 45838, 161484, 104744, 160788, 180240,
    136360, 64723, 94032, 28477, 95379, 115918, 61821, 158949, 266562, 137527, 37601, 10340,
    312149, 217740, 260947, 35076, 222180, 361412, 236172, 303068, 3748, 5324, 138770, 185858,
    153478, 30488, 123497, 195, 285999, 30698, 44044, 70864, 163804, 163873, 115944, 268108,
    260883, 49593, 112380, 217750, 208208, 62123, 272754, 97568, 220507, 400894, 2246, 304240,
    14932, 294068, 236178, 221371, 151491, 167118, 200316, 243665, 124967, 130531, 46923, 73331,
    83269, 339685, 111598, 30317, 177462, 18105, 327317, 152901, 152917, 31879, 30523, 201525,
    383184, 355426, 137914, 263174, 145862, 227993, 141294, 251360, 393872, 76786, 184403, 393977,
    106637, 394986, 359617, 24302, 331265, 92089, 350768, 357666]
private theorem eq11 : m9 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [195205, 52551, 69631, 78771, 66773, 315675, 34397, 34402, 100712, 34557, 48524, 87, 124430,
    94030, 519, 38832, 43783, 205439, 94355, 38875, 9996, 10229, 139835, 179229, 100892, 300216,
    61593, 27910, 10781, 103105, 290992, 104249, 566, 78998, 484, 250099, 298967, 44813, 180240,
    52594, 49306, 53744, 169247, 222009, 103407, 112257, 11589, 45351, 293786, 28477, 272425,
    205845, 49984, 217628, 124887, 200295, 10637, 97320, 124587, 1462, 1005, 95037, 166956,
    235462, 334911, 136509, 356832, 44585, 66471, 95001, 158227, 34889, 115918, 281632, 36037,
    79538, 29307, 3748, 142871, 81107, 222060, 168512, 268567, 130829, 131059, 193805, 14636,
    211169, 126362, 285999, 44610, 217740, 35826, 320578, 286172, 35427, 351553, 303978, 103522,
    3801, 327238, 375444, 272754, 71823, 82967, 13996, 65021, 337865, 236616, 46402, 81586,
    229497, 126092, 209222, 36424, 109820, 29931, 236806, 150095, 83269, 320170, 127306, 107461,
    304435, 262057, 188362, 382697, 73534, 16820, 230037, 130968, 3399, 18044, 405716, 327317,
    196665, 223446, 248250, 326510, 362296, 379853, 144815, 242464, 313222, 18952, 256281, 309540,
    383695, 227997, 141294, 376366, 251360, 148291, 251437, 20348, 148381, 238190, 326160, 8727,
    353132, 194931, 8969, 62697, 9054, 413601, 378409, 307444, 385915, 221870, 121914, 299855,
    222354, 92089, 421473, 330244, 176629, 345748, 415000, 122137, 102916, 371089, 395920, 324823,
    350768, 135829, 321861]
private theorem eq12 : m9 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26580, 69608, 195205, 100625, 34397, 78771, 63133, 107783, 66773, 26795, 111, 107882, 108723,
    48823, 34627, 100712, 34402, 34648, 179231, 38832, 139835, 298967, 9996, 285999, 293786, 87,
    157800, 129699, 44585, 95037, 64679, 161484, 27729, 26737, 1388, 95379, 115918, 123149,
    303068, 137527, 10229, 44610, 44813, 205875, 35427, 299962, 200824, 138770, 375444, 185858,
    181302, 85165, 195, 66471, 95001, 217740, 320578, 163873, 27521, 281632, 260883, 286172,
    68390, 128750, 169247, 112380, 361412, 236172, 130281, 3748, 189611, 96180, 217750, 208208,
    81107, 104703, 272754, 82967, 13996, 2246, 65021, 196442, 221371, 43075, 40703, 136509,
    201237, 130531, 36424, 236761, 362104, 29931, 83269, 341123, 130865, 290200, 130968, 15506,
    30317, 330380, 327317, 152901, 83978, 205791, 113464, 147841, 304961, 30488, 30523, 371975,
    423136, 137914, 227993, 330426, 251360, 148291, 393872, 76786, 353234, 194931, 276517, 106637,
    394986, 385915, 104001, 92089, 350768, 382914, 308665, 204981, 321867, 135914, 357666, 327059,
    122875]
private theorem eq13 : m9 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [26580, 69608, 126927, 34397, 100625, 78801, 208149, 235254, 293746, 107005, 45771, 69973,
    129699, 26988, 108723, 26795, 27140, 157865, 429, 124490, 34648, 37599, 27241, 195, 44564,
    63152, 104077, 298916, 69910, 66340, 277821, 148648, 104054, 205590, 285999, 79014, 79141,
    26737, 10340, 303807, 27372, 104290, 27872, 115432, 179231, 10761, 193406, 10549, 35002,
    111307, 210749, 178757, 248573, 79190, 109201, 10787, 104482, 64125, 369008, 80255, 368291,
    140050, 64013, 52644, 260989, 94627, 157978, 914, 161817, 189518, 236172, 39356, 136360,
    11580, 148967, 11628, 299956, 205571, 49554, 303068, 39388, 226552, 293900, 189547, 28115,
    267660, 101205, 196143, 205825, 112380, 35406, 129953, 12158, 193492, 158038, 62102, 139036,
    30698, 12239, 45245, 80615, 150883, 180334, 147232, 104744, 68390, 64787, 44671, 39524, 35216,
    27521, 161342, 115918, 222180, 28721, 272095, 103500, 70961, 205702, 52897, 260883, 158949,
    70896, 70506, 101102, 103376, 49939, 44600, 35070, 12128, 1581, 163804, 46243, 123191, 104605,
    266653, 80589, 96125, 27957, 38131, 254476, 282368, 351027, 250130, 5324, 217750, 256042,
    1929, 96247, 147373, 101800, 206510, 2838, 339633, 293516, 241322, 290154, 208904, 54544,
    400636, 95912, 163416, 261108, 49700, 82475, 209202, 14985, 180642, 147463, 162111, 159180,
    340985, 178128, 218277, 212218, 126125, 142346, 73331, 83269, 194207, 212550, 151749, 30109,
    280996, 181461, 132088, 159393, 371579, 372525, 63678, 117919, 158867, 248078, 63503, 201525,
    123497, 130281, 149111, 269951, 30736, 205893, 3771, 130117, 208208, 375252, 223140, 29380,
    205935, 375428, 29443, 81057, 236738, 48328, 180338, 208877, 211745, 36225, 304207, 300369,
    2594, 54843, 104670, 38233, 116229, 67369, 176874, 151078, 74293, 223221, 339648, 343370,
    39968, 12980, 67167, 40003, 54390, 54405, 112078, 50515, 200192, 95802, 167092, 196539,
    379764, 163400, 350470, 72070, 208271, 335579, 124967, 277954, 158349, 142318, 268583, 237119,
    218225, 320700, 130645, 402377, 235008, 327369, 341117, 170257, 329985, 124705, 110138,
    279349, 196191, 339685, 205994, 144005, 56396, 144032, 402441, 115110, 286268, 4403, 164285,
    65522, 339852, 250371, 54652, 46482, 359355, 14491, 170943, 270957, 73933, 85165, 30317,
    405279, 322631, 310276, 83910, 140947, 30352, 36799, 15988, 144378, 206067, 113464, 84013,
    85316, 50316, 294971, 4953, 248025, 62506, 40462, 97137, 273617, 73945, 105201, 267190,
    194329, 30523, 14693, 141028, 85492, 131420, 385435, 44348, 282479, 167639, 62091, 266870,
    80959, 223111, 190320, 123293, 165853, 200942, 348510, 13704, 222621, 12915, 200170, 159059,
    161856, 185858, 316687, 201648, 45496, 71336, 2156, 303136, 199876, 127802, 343382, 44180,
    187613, 208925, 292446, 5341, 194081, 151471, 360440, 30973, 71421, 201176, 163172, 167118,
    357229, 66525, 123358, 130244, 113104, 362104, 35702, 14441, 229901, 97752, 341123, 65194,
    43202, 153327, 130901, 180686, 381021, 179538, 273150, 142388, 17012, 333747, 311644, 4697,
    113350, 201317, 250499, 230060, 124977, 105156, 137527, 56478, 312238, 178216, 144343, 218461,
    116557, 131264, 54698, 206765, 31734, 255991, 132589, 226522, 144432, 254669, 16153, 164784,
    152982, 74037, 164422, 159552, 340104, 259631, 208312, 104776, 13460, 127044, 206241, 64129,
    259391, 178093, 286203, 14802, 16399, 151312, 237042, 97568, 14019, 72013, 40099, 220804,
    67184, 217680, 12557, 130516, 127820, 105618, 55881, 186592, 346285, 325753, 17293, 55387,
    290105, 290036, 177462, 212779]
private theorem eq14c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [317716, 116562, 137635, 30685, 423072, 31994, 190622, 351118, 348784, 354652, 113629, 137732,
    381672, 287915, 268715, 212895, 181884, 137760, 41393, 282774, 371975, 394338, 18467, 44388,
    201756, 269710, 285761, 293079, 311270, 409679, 69481, 230425, 271695, 413770, 282983, 145282,
    283025, 19081, 369653, 415086, 68833, 230491, 19173, 253826, 65852, 402256, 137914, 390403,
    350893, 230595, 292653, 145819, 242532, 227993, 409503, 330426, 327656, 352349, 213759,
    360342, 331116, 263273, 288851, 334498, 251360, 202544, 254764, 32370, 415371, 354826, 389898,
    245024, 393872, 429843, 349075, 197912, 57609, 237831, 263398, 6688, 146112, 354435, 251487,
    148364, 182694, 315312, 41539, 219074, 325892, 370780, 394618, 371394, 309671, 311761, 210072,
    390432, 271117, 354884, 323406, 134034, 251560, 271150, 382770, 98900, 381896, 74671, 20576,
    214138, 429866, 167719, 214161, 429880, 159640, 350567, 429892, 364484, 245185, 214255,
    195926, 422996, 415400, 228524, 129241, 361680, 198315, 428652, 256631, 291763, 415415,
    398848, 344999, 415304, 278326, 88382, 316389, 348400, 231246, 251762, 338588, 408141, 195955,
    88450, 111770, 358431, 346640, 286316, 254399, 183287, 271820, 370886, 309844, 47435, 108582,
    318306, 296592, 422208, 75650, 253361, 407741, 88652, 306415, 367128, 154966, 33268, 8008,
    315399, 376634, 173229, 231752, 89523, 415465, 415476, 275782, 328277, 215011, 415501, 203338,
    22503, 249887, 203380, 356223, 303018, 366057, 8357, 385702, 257272, 328448, 339104, 406633,
    385753, 184005, 275929, 411060, 76205, 76217, 120476, 89858, 306908, 363270, 76254, 283838,
    420938, 225242, 370914, 178594, 228769, 354722, 297069, 211321, 192678, 173937, 404526,
    165318, 353234, 335194, 192786, 174024, 238473, 155801, 353274, 59888, 405569, 375027, 421804,
    184403, 195030, 276288, 429917, 114647, 246224, 368047, 106637, 373207, 91109, 51772, 121185,
    339435, 257604, 225411, 340303, 246336, 384140, 409244, 276626, 210439, 197213, 187976,
    297588, 297643, 289656, 232376, 397268, 424479, 375756, 257643, 174535, 248150, 114695,
    356425, 297688, 359617, 24302, 378780, 249250, 259520, 267576, 121606, 419081, 353397, 9809,
    219589, 91791, 381332, 415531, 403009, 246547, 24756, 232659, 299823, 221870, 265209, 300152,
    146389, 92139, 168210, 308182, 160260, 415576, 280696, 33851, 52171, 419375, 157046, 207824,
    319023, 422459, 135077, 162878, 321600, 249414, 398190, 42407, 277264, 415592, 374545, 122502,
    415614, 308619, 61201, 26013, 334873, 401862, 64356, 319206, 217193, 135782, 233302, 329454,
    353623, 204981, 205036, 239355, 242776, 326624, 327097, 122762, 308708, 207993, 396356,
    205184, 26336, 217377, 259069, 285423, 359756, 100525, 324968, 233470, 185637, 333692, 122967,
    104017, 354935, 337141, 233505, 236036, 298892]
private theorem eq14c450 : m14c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9950]
private theorem eq15 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -1, 4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9950]
private theorem eq16 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -3, 4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [48105, 266318, 195205, 34402, 111, 78771, 100712, 63059, 48448, 9996, 34350, 93967, 303695,
    10247, 69693, 94069, 10403, 107882, 63109, 208670, 94186, 26889, 49229, 107783, 26824, 94032,
    157800, 94418, 94169, 161253, 48148, 10199, 293786, 235671, 311055, 186652, 64621, 94572,
    115582, 39307, 161397, 34676, 139972, 259177, 49246, 160766, 49382, 94728, 272225, 161484,
    123149, 188164, 279569, 94887, 320578, 94813, 35427, 68335, 147137, 27729, 360390, 45176,
    10301, 95188, 136400, 266594, 139372, 233569, 315588, 66467, 35029, 115873, 268478, 205875,
    100903, 12182, 44679, 209415, 123249, 64911, 36062, 42889, 39684, 196084, 95379, 112556,
    29307, 286172, 127420, 66420, 143005, 112587, 266970, 280112, 82967, 62262, 267051, 73267,
    85212, 330382, 15945, 18104, 327317, 152901, 132490, 132509, 327355, 80347, 95343, 80367,
    95232, 288038, 293027, 111841, 49925, 128750, 189624, 211596, 255538, 199797, 351570, 80692,
    193526, 138770, 212156, 104703, 200187, 291525, 199858, 2246, 46372, 43075, 389011, 83044,
    130472, 205757, 80820, 40792, 31171, 143885, 405409, 31228, 255339, 272933, 149252, 167192,
    84938, 140970, 196655, 186054, 241081, 69259, 109603, 338206, 95485, 108866, 147602, 80922,
    2340, 80969, 123546, 268502, 288054, 148727, 109657, 293209, 294112, 228158, 64843, 414018,
    66400, 46289, 80754, 167059, 71801, 193610, 236547, 65021, 116382, 221371, 304281, 322498,
    136766, 243801, 38355, 80845, 303199, 291356, 72182, 52766, 96692, 411216, 168943, 117991,
    143220, 304401, 229686, 294553, 143254, 228273, 72412, 233750, 130754, 205983, 130865, 16897,
    43196, 36516, 15325, 212563, 180996, 130968, 5492, 415020, 15506, 63402, 212363, 305045,
    334203, 190261, 98230, 83978, 205791, 397863, 212113, 282599, 30488, 51200, 5087, 123470,
    270841, 5288, 357494, 171293, 196699, 147890, 293291, 218607, 390386, 309302, 312286, 399653,
    237495, 267273, 323024, 290399, 110495, 422142, 237731, 145756, 57297, 391242, 381799, 224060,
    376345, 425152, 118769, 313443, 87524, 379013, 207178, 379042, 183976, 419448, 155142, 403435,
    306852, 311880, 89768, 348471, 120493, 99349, 241575, 120537, 184081, 343717, 382268, 395421,
    356327, 318652, 410401, 60164, 393977, 411124, 307501, 60367, 324483, 387497, 121552, 63904,
    404569, 225603, 373254, 307923, 342515, 134332, 168187, 290622, 412944, 356516, 331265, 92089,
    121977, 239233, 148562, 325583, 354165, 61282, 382914, 217281, 205132, 175541, 359319, 277743,
    429935, 429942]
private theorem eq17 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -1, 4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9950]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -1, 8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9950]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -3, 8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [26623, 63133, 34662, 205404, 313, 34627, 103067, 180, 42528, 100745, 87, 61567, 38958, 48823,
    66931, 242111, 220105, 61582, 248816, 123094, 272394, 68259, 34709, 298967, 199489, 279258,
    199647, 235418, 64589, 199614, 95037, 314911, 79086, 302158, 412977, 48268, 79109, 49264,
    70528, 201574, 78990, 10382, 70755, 100991, 95315, 129942, 63696, 902, 3748, 189611, 112955,
    13996, 282514, 364964, 85226, 211149, 293690, 302657, 143637, 340068, 53963, 70659, 217740,
    12220, 108756, 151056, 1165, 1333, 127495, 96180, 253884, 239782, 187752, 81356, 17768,
    367335, 14913, 163147, 201684, 40703, 242289, 164206, 48542, 72101, 102025, 15147, 143277,
    304748, 4350, 14470, 161611, 132063, 280428, 209645, 201385, 211158, 310298, 123908, 72674,
    262229, 209727, 126391, 302584, 97242, 405773, 369610, 341571, 133868, 327726, 173527, 318603,
    184635, 193077, 394986, 399957, 350768, 405659, 343051, 379396]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -1, 8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26623, 100622, 69635, 310116, 241179, 69988, 42528, 34627, 103067, 136373, 38818, 87, 26756,
    242111, 48823, 63072, 94159, 45796, 268038, 125518, 298967, 199489, 94096, 128615, 123094,
    79109, 38958, 199614, 63192, 115500, 11413, 271395, 180240, 48126, 101598, 70528, 124509,
    42594, 12966, 49264, 100991, 95315, 150725, 95265, 1649, 369104, 209432, 279327, 15030,
    152334, 243177, 211158, 302657, 340068, 364126, 280297, 53963, 142830, 217740, 108756, 35076,
    151056, 95037, 1880, 124548, 288081, 253884, 261099, 127771, 272779, 163147, 187110, 13260,
    286221, 242289, 116773, 96718, 143277, 67491, 407634, 161611, 229546, 73897, 262390, 153468,
    85290, 267732, 139155, 31850, 143637, 209727, 302584, 230334, 426777, 201798, 206942, 309567,
    254568, 133868, 327726, 381876, 102708, 173527, 120579, 340468, 160113, 179873, 234567,
    297738, 175623]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -3, 8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [48105, 100622, 26623, 69635, 48126, 157773, 34412, 87, 111, 42612, 9996, 48448, 63072, 34350,
    78771, 49229, 93967, 310116, 27040, 38818, 241179, 63109, 103067, 280297, 94032, 107783,
    94186, 10247, 293768, 303695, 125518, 94069, 314911, 69988, 340022, 157876, 208670, 94159,
    34627, 157800, 293786, 10301, 38958, 94096, 298967, 94863, 268038, 69354, 186652, 48190,
    48823, 64040, 45796, 39244, 243502, 259177, 270372, 115500, 128615, 44679, 78894, 49264,
    360390, 103234, 161253, 66467, 115873, 11413, 160796, 196084, 101598, 136620, 95265, 369104,
    124509, 271395, 12182, 151056, 1649, 95037, 94813, 150725, 300364, 209415, 123253, 284675,
    189709, 138770, 272475, 187110, 113263, 72674, 201472, 53963, 142830, 95315, 108756, 97315,
    70946, 136400, 95232, 150828, 61788, 45377, 43946, 268108, 39860, 29307, 127420, 128750,
    64811, 189624, 80969, 211596, 124548, 211729, 266970, 280112, 12966, 13924, 279331, 272779,
    291557, 351639, 83019, 46372, 43075, 14952, 242348, 205757, 80820, 109815, 15030, 405417,
    31228, 152334, 159256, 41051, 43196, 132023, 15392, 197659, 400141, 268192, 149252, 294918,
    211169, 302657, 364126, 113567, 42644, 35076, 64911, 168464, 286172, 64956, 344208, 301886,
    199858, 223588, 72975, 228191, 217678, 123335, 247757, 351046, 272652, 261403, 286221, 53021,
    116773, 291356, 103462, 82501, 15021, 278065, 110098, 102025, 143277, 72412, 294797, 229508,
    272933, 313098, 229546, 294618, 415020, 73897, 305045, 259720, 153411, 299981, 31674, 117148,
    212646, 211149, 262390, 153468, 327317, 132509, 85290, 267732, 69259, 31850, 30488, 103848,
    229098, 113548, 338204, 103863, 181203, 143715, 362198, 131537, 212792, 194374, 190638,
    348816, 355426, 418697, 230334, 312286, 242206, 398693, 251114, 106044, 240822, 426777,
    206942, 309567, 422142, 254568, 98772, 255437, 141289, 149617, 365766, 87524, 355231, 309697,
    406151, 102708, 22740, 129050, 120579, 343717, 382268, 69579, 289610, 393977, 91137, 216048,
    264956, 276708, 276721, 225603, 335214, 160128, 179873, 297738, 257711, 329102, 114796,
    188050, 371828, 353552, 160345, 232923, 345838, 285361, 135070, 378284, 308277, 34235, 359319,
    175623, 326364]
private theorem eq22 : m14 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -3, 4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9950]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -5, 8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9950]
private theorem eq24 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (3, -7, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [100712, 26756, 10403, 160766, 242111, 285424, 10199, 157779, 311055, 27279, 94728, 64621,
    195205, 254648, 94572, 64759, 253611, 107882, 35427, 70378, 233569, 49246, 94334, 107815,
    10847, 143005, 100991, 136326, 49627, 163760, 68335, 247966, 365066, 291339, 46402, 243825,
    400655, 12220, 35029, 48922, 64397, 139372, 315588, 36062, 209432, 200077, 414018, 82158,
    62279, 261388, 294095, 223339, 36487, 64214, 167192, 84930, 179405, 279393, 262206, 211158,
    281098, 126391, 5087, 196699, 293291, 383195, 408489, 237495, 237559, 208338, 120537, 387856,
    376739, 318652, 287951, 307796, 160412]
private theorem eq25 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -5, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [100712, 34508, 26756, 43626, 157779, 311055, 27279, 195205, 52577, 38890, 254648, 189462,
    64759, 1762, 253611, 233569, 176941, 94334, 26873, 10847, 115599, 210776, 187493, 70378,
    365066, 236358, 379818, 53645, 68354, 100991, 136326, 35939, 266634, 163760, 35286, 30761,
    54871, 163158, 35716, 118083, 262206, 181609, 400655, 35028, 161412, 49627, 63697, 48922,
    299015, 68335, 247966, 94908, 209432, 200077, 130163, 211695, 350443, 82158, 277943, 64182,
    107363, 294095, 72245, 294523, 166847, 278010, 30088, 31383, 229562, 118103, 179405, 85187,
    279393, 102257, 131300, 201420, 144484, 129364, 393391, 367243, 268917, 408489, 415670,
    244661, 118824, 208338, 376739, 278546, 339369, 328940, 340464, 287951, 307796, 165562,
    315637]
private theorem eq26 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (1, -7, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [48122, 34397, 93939, 126927, 78771, 87, 61567, 63109, 34627, 38832, 124430, 94218, 10199,
    42528, 10229, 205439, 48889, 313, 37595, 266359, 298916, 111810, 150, 45722, 34662, 26807,
    94186, 45176, 44585, 10374, 286005, 104088, 78998, 64040, 94206, 34454, 139835, 27007, 349,
    48500, 69775, 44610, 79012, 157872, 94476, 49246, 52615, 26889, 64679, 632, 43660, 248597,
    128518, 79438, 94607, 208137, 211451, 94975, 161397, 248830, 94572, 100882, 193402, 70159,
    338037, 147170, 235671, 104118, 109217, 217547, 195222, 27910, 100867, 217504, 27608, 193420,
    298967, 39307, 208838, 79538, 44109, 260883, 286172, 1388, 1838, 63696, 934, 222009, 235288,
    150515, 128555, 361412, 902, 11589, 150555, 115682, 46077, 160704, 302158, 1026, 211474,
    70319, 80123, 80134, 166956, 235462, 1797, 44813, 221975, 353852, 95037, 139372, 79907,
    406946, 95280, 351553, 161412, 1749, 112190, 196416, 35427, 136398, 112257, 1085, 270385,
    48268, 100991, 95343, 64889, 243573, 228057, 125648, 299962, 195825, 1538, 34889, 101613,
    124926, 43946, 226552, 1462, 242859, 53784, 299109, 129891, 49925, 29307, 169247, 101230,
    48593, 80634, 95375, 79645, 123249, 147236, 293911, 205710, 1642, 205833, 361608, 70755,
    103281, 70659, 44604, 163839, 95232, 281632, 280391, 64767, 300366, 95119, 35883, 128708,
    11831, 269914, 206241, 379809, 116712, 53002, 103717, 181302, 140357, 209202, 81586, 142831,
    104776, 193899, 193526, 189705, 42889, 169692, 159106, 38284, 375676, 272773, 168506, 236616,
    96500, 50110, 129473, 82367, 209557, 83044, 229352, 116012, 272859, 163562, 50563, 205757,
    142257, 301838, 169795, 97637, 123661, 136509, 160929, 101576, 147602, 322474, 222041, 211596,
    351570, 271527, 344215, 2518, 253946, 195667, 205724, 303673, 229406, 198667, 36181, 81107,
    222768, 1965, 13629, 13772, 67104, 95737, 201640, 84371, 29627, 71760, 107330, 299201, 82006,
    71823, 63354, 200187, 4024, 2104, 13996, 107948, 270767, 217678, 83024, 167327, 95902, 130472,
    46402, 38355, 167348, 53021, 54944, 299529, 136807, 341117, 102025, 83269, 228273, 31228,
    273069, 83431, 4194, 40996, 55066, 4566, 31474, 5539, 4697, 240720, 113350, 85841, 261890,
    3635, 152124, 3748, 123546, 96180, 189960, 3800, 40612, 35484, 269644, 310877, 71197, 250234,
    294185, 35530, 72891, 243635, 250292, 383290, 325030, 240740, 128789, 199868, 337865, 208925,
    4107, 273005, 117478, 164520, 15032, 140380, 261919, 31181, 195851, 300098, 159222, 43147,
    83250, 143254, 107414, 159256, 317669, 212319, 73370, 107461, 125872, 74426, 242372, 82636,
    3177, 98025, 337614, 243879, 130829, 50935, 84769, 40328, 248956, 4425, 137385, 190164,
    288214, 73822, 132063, 267062, 159393, 181049, 243961, 280428, 84930, 209267, 144157, 36627,
    304562, 82734, 261436, 53183, 124977, 364964, 56127, 233954, 103818, 226689, 322670, 304961,
    4972, 40491, 51200, 117905, 206171, 36833, 312928, 30650, 248250, 74170, 112873, 149392,
    150132, 163952, 127495, 190320, 211065, 253884, 66400, 123561, 179389, 206374, 211782, 303947,
    97502, 44145, 68638, 97531, 396471, 36424, 222196, 84409, 108998, 97701, 113129, 302325,
    159210, 327369, 29931, 190044, 212278, 212292, 294571, 304435, 226631, 302160, 73456, 300340,
    143980, 181403, 262074, 362157, 73557, 162242, 409842, 179538, 30075, 125982, 115129, 151785,
    41091, 194211, 255936, 55194, 5556, 212584, 68745, 309124, 261709, 3399, 259770, 110254,
    229764, 140941, 149291, 56463, 152015, 321453, 31640, 62373, 190261]
private theorem eq27c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [309068, 330380, 98255, 181582, 294942, 30352, 279409, 226522, 223446, 288253, 211169, 331549,
    206800, 148704, 137604, 267173, 84100, 229098, 123470, 132782, 117930, 16313, 49849, 309258,
    97230, 327077, 29359, 71172, 222594, 71706, 357785, 365492, 220540, 185936, 107399, 73412,
    176123, 299545, 198696, 310473, 50998, 30163, 255837, 236287, 385188, 83707, 105752, 235684,
    98140, 273531, 261754, 36751, 55324, 186592, 15945, 144359, 147841, 230029, 109061, 105808,
    302572, 103485, 131539, 97242, 171303, 312243, 362237, 111444, 212932, 388317, 247246, 400929,
    123951, 390384, 405773, 316219, 44382, 171504, 337428, 144815, 113757, 171549, 341306, 392278,
    230197, 223688, 409462, 293317, 429965, 407000, 337674, 331813, 409679, 415063, 322961,
    213316, 240461, 274187, 86676, 68837, 6128, 56971, 295603, 213420, 331862, 402019, 341571,
    381732, 423136, 6228, 309440, 171723, 133496, 19306, 218823, 310383, 312323, 302017, 202025,
    145422, 263007, 251248, 19389, 274380, 319675, 194570, 428153, 349027, 271752, 429973, 244909,
    223892, 415252, 133697, 227997, 337924, 141323, 408532, 355653, 114227, 336005, 133820,
    410127, 218992, 422275, 376366, 32353, 263325, 245002, 367520, 227911, 148291, 425152, 323278,
    118769, 230753, 133884, 313443, 87524, 189398, 142547, 118849, 146113, 220609, 6788, 41582,
    177915, 57788, 296180, 397921, 309727, 428516, 259596, 306044, 270282, 351770, 389046, 408588,
    214231, 296239, 74756, 396919, 403251, 330847, 429999, 416042, 296296, 420293, 352570, 128044,
    357614, 219195, 280949, 197297, 227271, 327864, 343296, 430011, 341664, 254151, 153914, 88124,
    75090, 374852, 167775, 166496, 256707, 349230, 108567, 338453, 7160, 362954, 291414, 191881,
    58082, 355892, 397988, 45653, 176333, 408113, 58222, 400463, 251762, 165016, 258787, 313723,
    360632, 381045, 183287, 370868, 309844, 283420, 47435, 410769, 377605, 7518, 7520, 231344,
    306415, 32913, 166146, 316782, 347196, 279937, 300019, 186965, 183783, 419575, 415751, 376650,
    328294, 285111, 89536, 51589, 328342, 89574, 194853, 339032, 89623, 231848, 385702, 418922,
    245765, 347293, 311880, 309891, 186193, 235065, 128181, 286397, 245821, 76236, 379574, 120524,
    225226, 366165, 306969, 192548, 416617, 120603, 22926, 414390, 215361, 161686, 370942, 426931,
    59448, 411567, 340261, 429105, 238213, 419799, 184167, 419810, 417968, 326160, 336441, 90492,
    337744, 264495, 242618, 240870, 163298, 335198, 23465, 356327, 184315, 332993, 8969, 249194,
    23537, 358750, 318603, 76952, 369098, 293384, 430018, 62697, 284098, 264586, 69579, 59941,
    360993, 378525, 378753, 9054, 276288, 425739, 416675, 174146, 387208, 90768, 413601, 307327,
    378409, 215760, 232153, 430039, 360112, 203759, 23757, 9318, 179789, 281874, 375622, 373166,
    358819, 203872, 68107, 321820, 351599, 247524, 307444, 232187, 184635, 232199, 382297, 318746,
    257590, 193057, 410493, 257604, 193077, 91225, 246336, 312671, 193149, 414967, 197213, 121419,
    394422, 225551, 307656, 410518, 232431, 353380, 405197, 184900, 297738, 415221, 9749, 373254,
    419081, 265116, 216323, 24597, 156676, 349904, 330646, 128391, 353430, 111091, 385915, 106719,
    121914, 24853, 300152, 390141, 276962, 377792, 156823, 349942, 92089, 160245, 342656, 326229,
    421473, 219785, 403815, 330244, 394265, 379332, 363565, 176629, 415000, 409340, 78246, 146518,
    403904, 373307, 66108, 156999, 366595, 52152, 49060, 204488, 134959, 333348, 416237, 78348,
    66120, 366670, 204590, 204596, 135077, 321601, 314630, 325522, 426878, 61044, 78506, 216915,
    345929, 321627, 61109, 92895, 100215, 107743, 277378, 425610]
private theorem eq27c450 : m27c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1,
  0) c27c450 = m27c450 := by decide +kernel
private noncomputable def c27c900 : List Nat :=
  [175218, 387015, 233102, 308414, 386001, 62879, 265802, 345952, 380957, 61127, 414898, 34046,
    146826, 378700, 265914, 135458, 146860, 239233, 415614, 430056, 126875, 426344, 331287,
    298577, 217193, 350768, 61282, 308667, 282087, 175498, 93510, 377233, 226290, 426277, 93596,
    298693, 430067, 281375, 327059, 122875, 302928, 409939, 78612, 337143, 168316, 378715, 430093,
    378720, 421905, 298882]
private theorem eq27c900 : m27c450 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1,
  0) c27c900 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  ((c27c0 ++ c27c450) ++ c27c900) = m27 := (fastChain (fastChain eq27c0 eq27c450) eq27c900)
private noncomputable def c28 : List Nat :=
  [267832, 38, 266318, 52551, 108712, 66773, 69631, 38767, 26643, 279555, 266332, 27009, 235264,
    100674, 10082, 10108, 68228, 217470, 100712, 269584, 43588, 27098, 49518, 195232, 129741,
    129675, 299002, 220105, 38875, 100745, 61574, 205590, 42518, 106981, 123094, 260705, 69911,
    43696, 311053, 53652, 64538, 189115, 317036, 193348, 310428, 79109, 484, 27861, 250099, 61602,
    139972, 314912, 303881, 103226, 27500, 95001, 566, 94914, 316994, 289980, 208727, 11908,
    157928, 48839, 211535, 199614, 287999, 45932, 236340, 233569, 53952, 1123, 124587, 403194,
    291325, 163698, 150605, 222545, 66471, 35826, 11053, 301788, 322453, 80038, 70257, 70484,
    385123, 1165, 312840, 39322, 956, 199401, 161506, 96125, 43746, 95523, 205845, 79795, 124621,
    49984, 123399, 80615, 95188, 104607, 53891, 36037, 95427, 247961, 335510, 377310, 127707,
    29433, 68426, 124960, 105400, 180919, 82578, 65378, 55007, 16820, 66564, 260916, 129953,
    39388, 260948, 101207, 136436, 28669, 95229, 115875, 70506, 229067, 162033, 53744, 272425,
    208826, 11516, 39564, 95542, 303706, 28721, 284674, 2400, 405468, 188310, 45446, 239624,
    193536, 327238, 378302, 327249, 112677, 2733, 151120, 268266, 243991, 355311, 187426, 82967,
    222851, 400361, 255733, 235475, 379857, 163363, 228111, 72214, 117499, 322592, 167140, 268612,
    44706, 83177, 150095, 356832, 196191, 107447, 97839, 325230, 222923, 198596, 175920, 73451,
    139449, 136818, 44281, 223380, 143367, 97943, 97953, 97981, 382697, 97993, 418607, 290093,
    365411, 4350, 144033, 357809, 230037, 190415, 73753, 161611, 250375, 55157, 84913, 151901,
    82717, 313027, 17263, 108366, 294004, 45227, 72782, 46241, 151056, 286847, 28717, 2306, 13418,
    369334, 81019, 112920, 147302, 348729, 136548, 222765, 304182, 375444, 142889, 197616, 123608,
    272608, 209478, 49693, 66440, 127771, 179455, 186682, 193610, 408600, 164435, 96472, 163601,
    351046, 110054, 96548, 357229, 81469, 48542, 63748, 158664, 67467, 137055, 170765, 168943,
    167133, 160968, 299256, 292488, 14418, 115061, 294553, 236806, 151660, 102061, 244255, 138788,
    127306, 102109, 96787, 105464, 189814, 50166, 73517, 83503, 170860, 181449, 116954, 40953,
    18015, 389564, 117741, 36542, 351942, 407634, 30031, 166352, 151749, 132002, 30088, 250676,
    261411, 17011, 368562, 170942, 190202, 333747, 209645, 178305, 408425, 369568, 109874, 273207,
    300695, 337417, 30243, 132300, 131179, 266819, 18044, 408443, 396031, 414062, 268780, 365569,
    369610, 259778, 242464, 290323, 244543, 223739, 182079, 378924, 396785, 223862, 322949,
    305397, 425785, 86750, 407703, 414084, 410690, 191128, 244838, 87055, 19449, 349011, 389837,
    270685, 182892, 426748, 379929, 312418, 303391, 228542, 191643, 426633, 311340, 183083,
    219246, 245309, 301047, 322107, 348400, 58194, 75495, 245446, 326456, 32875, 253361, 196940,
    377701, 22709, 299725, 311406, 192562, 120633, 173661, 377423, 106544, 387892, 310015, 215540,
    184249, 429766, 353132, 189408, 346203, 422345, 194931, 419528, 292832, 410429, 426687,
    203677, 184426, 192983, 289700, 225656, 134091, 219648, 77695, 354358, 111110, 429386, 421365,
    397341, 385028, 407400, 78104, 298076, 254866, 398457, 388106, 122137, 232838, 146536, 317492,
    317273, 366807, 363622, 424976, 333462, 316990, 397419]
private theorem eq28 : m27 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [37504, 43537, 63059, 77, 64486, 195205, 104187, 163755, 115397, 285999, 293737, 161253, 119,
    69812, 180, 111510, 45351, 169462, 48524, 9996, 220322, 95098, 10690, 277845, 66931, 71078,
    150634, 129470, 11580, 78946, 37601, 115422, 198493, 54048, 217628, 168440, 104516, 338058,
    70701, 35029, 97320, 49907, 35216, 37913, 70651, 80248, 43952, 112970, 116149, 123707, 233745,
    386708, 10479, 140316, 136400, 261045, 150860, 70985, 28575, 104614, 28582, 127420, 158158,
    148977, 36099, 270773, 239774, 176874, 28878, 151305, 205949, 404025, 272754, 291525, 235710,
    253538, 74364, 405417, 110132, 185964, 258524, 181391, 153232, 372249, 367344, 66839, 108057,
    36661, 319563, 362468, 270463, 309418, 6268, 106241, 429360, 183105, 67824, 251836, 385526,
    367747, 424390, 328592, 111000, 115341, 336623, 366327, 289570, 428863]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 7, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [37504, 43537, 63059, 34350, 77, 93967, 235252, 104187, 285999, 161253, 272136, 160766, 180,
    111510, 45351, 48524, 95098, 169462, 94279, 125608, 9996, 10501, 80422, 129470, 11580, 66931,
    260720, 115582, 150634, 43952, 405417, 338058, 54048, 35029, 97320, 35216, 150770, 112546,
    37913, 127420, 143005, 313152, 81528, 123707, 65128, 302646, 74503, 78946, 10479, 198493,
    35011, 28477, 12182, 140316, 136400, 261045, 299122, 70651, 299049, 64843, 209446, 130383,
    205743, 176854, 176874, 125806, 28878, 331661, 272754, 291525, 54925, 72101, 223317, 126092,
    282651, 110132, 386708, 44267, 300137, 241250, 170359, 16843, 15325, 130968, 83807, 319563,
    362468, 421010, 118446, 415086, 352310, 256281, 430106, 106241, 67824, 88511, 332511, 341929,
    115341, 314216, 366329, 393278, 406562, 221870, 425769]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 5, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [37504, 43537, 298897, 103007, 77, 195205, 64486, 115397, 163755, 69812, 161252, 160766, 169462,
    285999, 69972, 94279, 45351, 10137, 129714, 260720, 277845, 48516, 27116, 10690, 78946,
    115422, 71079, 79739, 158061, 42562, 1345, 97320, 279596, 49907, 140316, 80422, 39882, 163779,
    243694, 340925, 233745, 386708, 304766, 10478, 70584, 35021, 70701, 279569, 261045, 79622,
    124514, 70985, 105249, 299122, 158158, 299049, 36099, 270773, 239774, 176854, 320638, 176874,
    36248, 331661, 404025, 350417, 82292, 82327, 72013, 223647, 72170, 223317, 168440, 123706,
    236768, 282651, 110132, 124725, 4127, 258524, 304455, 338125, 55796, 300137, 241250, 212018,
    302642, 84744, 31297, 49838, 130968, 198245, 177981, 375461, 313019, 309418, 415086, 179973,
    429360, 395235, 341929, 424390, 328592, 238360, 174125, 336623, 314216, 289570, 221870]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 7, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [53386, 298897, 103007, 63059, 34412, 195205, 93967, 311021, 160766, 260720, 9996, 48198, 49264,
    129714, 10479, 161253, 163755, 293786, 53645, 314909, 94279, 125608, 27116, 277845, 10648,
    70584, 253611, 79739, 1345, 71079, 150634, 39882, 235137, 78946, 12182, 12220, 320578, 80422,
    37913, 12263, 299049, 196508, 152641, 53973, 1298, 261045, 293027, 70985, 70750, 299122,
    235418, 45438, 43030, 320638, 36248, 281503, 38306, 73036, 116024, 222650, 223647, 223317,
    287380, 226594, 168440, 123706, 236768, 282651, 170022, 65128, 302646, 205994, 344115, 15325,
    31297, 147487, 16916, 130968, 291610, 198245, 365457, 375461, 69059, 309418, 352310, 413742,
    391743, 102649, 365951, 395235, 341929, 219429, 328565, 413676, 174125, 336623, 314216,
    366329, 361820, 221870]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 5, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [52551, 34350, 266318, 53386, 298897, 48129, 93967, 34402, 9996, 63059, 195205, 94418, 217470,
    27009, 10403, 69329, 103066, 161253, 100712, 26795, 235254, 38935, 43783, 150254, 100745,
    94279, 49264, 519, 123094, 220105, 282293, 160766, 79109, 107097, 293786, 260720, 10479, 680,
    199489, 236370, 311055, 53481, 103226, 64589, 94728, 125608, 27659, 226468, 10648, 78946,
    199614, 11929, 104251, 266442, 111841, 208727, 253611, 233569, 48484, 115582, 168389, 103407,
    70484, 199401, 43728, 198493, 12220, 1131, 150634, 46049, 10428, 484, 79190, 44671, 28721,
    94908, 252740, 139036, 129953, 80422, 303706, 299049, 80038, 235418, 360390, 235137, 10277,
    66471, 136436, 95188, 64911, 299122, 127420, 403194, 289961, 11628, 348727, 35029, 35940,
    80579, 101207, 70506, 293027, 70528, 49984, 28429, 369008, 147137, 205571, 284674, 65021,
    170575, 294004, 12182, 39388, 193492, 158095, 115875, 28115, 79977, 222180, 220114, 38131,
    30736, 254476, 143005, 12396, 125806, 266970, 39968, 151326, 81356, 236551, 255733, 14913,
    128841, 54925, 206544, 164206, 236761, 96692, 330177, 333747, 327317, 152965, 30507, 282479,
    206221, 217740, 279569, 320578, 96125, 149111, 189624, 1880, 81011, 288081, 64843, 325768,
    165853, 29535, 109513, 272608, 29597, 209092, 151120, 71801, 104907, 200192, 16428, 201684,
    351635, 71411, 67184, 267051, 163363, 101429, 291572, 48542, 36361, 161552, 223317, 201237,
    242423, 126092, 105386, 168943, 236768, 322754, 282651, 196191, 341002, 241278, 85679, 212070,
    4328, 365411, 73753, 161611, 167510, 167192, 163237, 243177, 152641, 151929, 261773, 178149,
    85167, 181698, 346285, 137527, 143615, 31727, 346302, 378135, 293690, 15990, 132638, 261453,
    51178, 97137, 72674, 131366, 17667, 248074, 201499, 350489, 194344, 44679, 95542, 112920,
    136548, 252804, 188325, 81988, 2740, 49695, 127771, 187752, 193602, 29725, 163400, 167300,
    163623, 226822, 136766, 54544, 72070, 357229, 242338, 67467, 201715, 72214, 320700, 299256,
    95615, 147684, 292488, 14418, 152299, 294553, 101442, 72412, 107447, 4127, 170022, 320170,
    406973, 268657, 236646, 325230, 73451, 16724, 317689, 65128, 116527, 351914, 300137, 74474,
    152490, 302646, 16820, 205994, 4350, 16897, 15325, 351942, 407634, 291037, 272933, 30031,
    190415, 151749, 16916, 55126, 180996, 73797, 130968, 291610, 415020, 190202, 198371, 55881,
    209645, 250499, 109874, 193809, 69059, 49015, 281064, 178216, 164409, 211149, 116553, 196655,
    322381, 132598, 31831, 137587, 139159, 143637, 63510, 108107, 357494, 305100, 309278, 293291,
    362296, 310544, 132916, 391582, 86119, 369610, 312286, 221643, 352310, 400168, 244838, 114133,
    251308, 311307, 422142, 223930, 224060, 395026, 202544, 133868, 197934, 323343, 230807,
    388399, 271117, 364180, 263553, 425823, 182892, 162437, 379929, 413742, 228542, 311340,
    253212, 224726, 364547, 390230, 322107, 75253, 402116, 348400, 323812, 58194, 67824, 88511,
    414246, 254399, 338654, 253361, 21447, 346371, 260131, 285583, 22570, 357639, 388225, 219429,
    328565, 228739, 155406, 307042, 76521, 413676, 23240, 413284, 23282, 284021, 120926, 76826,
    194931, 423370, 369451, 402966, 417672, 225411, 396254, 396271, 307501, 427202, 63918, 234567,
    234581, 204294, 403662, 271207, 278746, 363463, 221870, 429386, 276908, 299855, 222354,
    121977, 426240, 92126, 216985, 421004, 333462, 100285, 316990, 397419, 395920, 138532, 148562,
    207901, 382576, 325569, 388158, 343051, 93361, 419183, 205064, 233365, 217281, 52507, 324884,
    363738, 373463, 226405]
private theorem eq33 : m27 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [48105, 267832, 38767, 103007, 77, 205404, 69631, 66773, 180, 66931, 290992, 235264, 61582,
    100674, 27861, 272136, 186652, 338058, 287999, 199647, 243527, 233585, 124490, 129667, 45769,
    161506, 112556, 301788, 11580, 11908, 377310, 94887, 250099, 28669, 53744, 70651, 11556,
    38875, 95001, 54048, 45227, 158227, 140316, 124587, 136400, 95646, 268478, 293900, 205845,
    36037, 205863, 247961, 150605, 2400, 272754, 291525, 107359, 168512, 200295, 108951, 335594,
    209222, 110132, 55157, 151901, 53154, 85226, 14636, 62466, 126341, 129741, 35011, 35406,
    35826, 35216, 150770, 1165, 162033, 28717, 37913, 236340, 13418, 303978, 68426, 142871,
    205743, 375444, 206475, 343382, 222060, 351046, 243801, 164219, 124960, 81528, 228111, 63748,
    170765, 123707, 322592, 268612, 44706, 356832, 102061, 112780, 82578, 127306, 123399, 382697,
    255339, 36542, 357809, 63402, 212363, 273217, 17263, 405716, 131300, 85316, 341041, 325252,
    191136, 305595, 309540, 141344, 106544, 76455, 109123, 76681, 8727, 292832, 410429, 246224,
    187727, 232376, 232584, 111110, 317273, 366807, 185477, 280740, 403172, 93386, 319234]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 3, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [48105, 26623, 100625, 208670, 34648, 111, 44564, 63152, 314911, 124490, 104077, 157800, 107783,
    10247, 61574, 268014, 64621, 10301, 186652, 150866, 95379, 208149, 272136, 26737, 139972,
    39882, 271383, 199647, 243527, 27743, 42594, 233585, 94887, 293746, 68251, 161506, 150883,
    162033, 27521, 287999, 11556, 11758, 45278, 103139, 377310, 14019, 35413, 205863, 112380,
    301788, 11580, 49554, 167059, 185858, 129174, 54542, 35011, 35406, 45245, 136400, 196141,
    11413, 293900, 1333, 158949, 2400, 288054, 281503, 164435, 343382, 200295, 164219, 261108,
    53154, 242454, 85226, 83978, 310298, 62466, 273617, 35826, 80615, 35216, 180334, 1165, 189547,
    115918, 37913, 95207, 2306, 217750, 148727, 272604, 226776, 291525, 208904, 243801, 80845,
    130244, 96744, 250419, 127572, 110132, 97953, 171164, 73640, 389564, 255339, 164285, 15506,
    63402, 212363, 198245, 273217, 17263, 206724, 31734, 205791, 84013, 69259, 30488, 385435,
    302584, 43316, 270841, 16282, 356862, 371975, 18347, 394338, 56832, 429728, 425126, 191136,
    305595, 251360, 389898, 429843, 397469, 106514, 89858, 420938, 106544, 76681, 187727, 235206,
    121632, 49083, 414687, 321678, 403172, 204981, 407534, 239325, 337081, 321867, 49088, 324968,
    429659]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, 1, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [38, 267832, 103007, 37546, 69631, 27163, 100674, 129714, 66773, 61574, 311021, 314909, 34508,
    43696, 43588, 109240, 38875, 26643, 34443, 290992, 235264, 310428, 27861, 321381, 11908,
    42562, 260775, 80265, 129741, 303881, 189115, 36037, 39882, 129667, 69988, 205845, 271383,
    107893, 291325, 312840, 150605, 53645, 250099, 48926, 301788, 287999, 247961, 287805, 170304,
    70584, 124587, 70985, 49663, 64956, 12263, 95427, 377310, 320638, 206475, 185858, 281503,
    368833, 44706, 262095, 17011, 151901, 17263, 42518, 68251, 1345, 35826, 28669, 266625, 261045,
    150860, 162033, 28717, 37913, 158949, 2306, 244198, 2400, 197616, 201007, 28885, 36258,
    222851, 164435, 343382, 222060, 211859, 101832, 73036, 54542, 124960, 63748, 335594, 287380,
    226594, 268612, 40221, 123399, 127881, 55007, 97945, 97967, 97981, 73641, 344115, 36542,
    31335, 30088, 250676, 198245, 313027, 177438, 53154, 191128, 305595, 224411, 191643, 364578,
    167842, 75495, 395235, 326559, 326126, 109123, 387892, 353105, 419528, 225870, 317273, 102942]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 3, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [38, 48105, 267832, 26623, 103007, 37546, 100625, 43590, 129714, 109240, 69988, 235264, 34508,
    314909, 44564, 268014, 27861, 208149, 49258, 186652, 193472, 250099, 11758, 27743, 10493,
    94334, 53645, 233585, 38875, 68251, 271383, 100946, 1345, 45245, 150866, 150883, 95379, 39882,
    64956, 281503, 82280, 242125, 70584, 123182, 10933, 266625, 136400, 70708, 123201, 300561,
    27521, 70985, 115918, 158949, 97350, 211575, 80996, 129174, 315714, 236599, 54542, 136560,
    80845, 63748, 209176, 130244, 127572, 55007, 212722, 96870, 74433, 179503, 73641, 36542,
    250676, 15506, 63402, 311466, 212363, 31532, 222066, 50220, 109034, 206724, 133428, 191128,
    191136, 317973, 309540, 420938, 109123, 247497, 317273, 290690, 370491]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 1, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [267832, 38, 53386, 103007, 298897, 52551, 66773, 260642, 69631, 26643, 26700, 195205, 110,
    27163, 34508, 10082, 195232, 314909, 129714, 10108, 27009, 61574, 100712, 160766, 269584,
    69329, 100674, 220105, 43588, 69972, 235264, 293786, 78879, 106981, 519, 10478, 260720,
    299002, 42518, 310428, 68228, 163755, 327, 100745, 38875, 27116, 43696, 484, 94138, 64538,
    27032, 78946, 69911, 68251, 49266, 48198, 119, 53645, 277845, 272280, 303881, 189115, 226464,
    34443, 94279, 27861, 100854, 317036, 109240, 69988, 64486, 250099, 79380, 199468, 42562,
    168389, 186588, 124587, 312840, 266442, 208727, 80038, 79739, 193348, 316994, 36037, 12263,
    301788, 299049, 108816, 129667, 53952, 12182, 29250, 35826, 150725, 49907, 71079, 39882, 1728,
    247961, 235418, 956, 70584, 28669, 68508, 1527, 229067, 70985, 293900, 53891, 79795, 49663,
    188439, 96535, 250375, 390701, 66471, 1345, 45227, 260948, 101205, 266625, 95231, 70708,
    150860, 46241, 12323, 193873, 124514, 49984, 158949, 377310, 196508, 197616, 320638, 123608,
    327249, 36248, 2733, 127771, 321164, 243991, 186682, 82967, 82108, 193610, 222851, 255640,
    96472, 65021, 255733, 164137, 163623, 82314, 82327, 110054, 124960, 261109, 80850, 223647,
    72170, 287380, 272984, 72214, 123706, 368833, 304406, 44706, 110132, 124725, 341128, 181391,
    179503, 223005, 116954, 40953, 18015, 84744, 31297, 166352, 190415, 73752, 161611, 270415,
    291610, 17011, 170942, 5528, 369568, 140901, 152641, 151901, 229801, 266819, 260917, 35040,
    112503, 35892, 1298, 261045, 196084, 70506, 150828, 150966, 71090, 150866, 79622, 28115,
    80422, 11516, 39564, 39660, 158158, 116059, 2400, 45438, 188310, 180575, 136658, 176854,
    43030, 254973, 66440, 266970, 13930, 350417, 281503, 164435, 343382, 351858, 2996, 226822,
    235475, 96548, 116024, 222650, 111432, 63748, 209176, 223317, 14304, 300637, 168943, 162142,
    188454, 402382, 268612, 292488, 180898, 290077, 340925, 130742, 72412, 386708, 107447, 4127,
    138788, 97839, 127306, 65378, 123399, 198596, 175920, 143367, 312701, 97945, 97967, 97981,
    170860, 16820, 344115, 36542, 407634, 147487, 30031, 30039, 346777, 30088, 250676, 130968,
    132088, 72640, 229588, 333747, 198245, 186022, 181495, 109874, 82717, 375461, 337417, 304901,
    177438, 427373, 428069, 201868, 400687, 309418, 305397, 376251, 407703, 410690, 171760,
    191128, 404209, 244838, 139677, 397580, 87055, 19449, 133644, 357594, 43382, 318103, 413742,
    87936, 311340, 191780, 420037, 245311, 312490, 75253, 414183, 21225, 245446, 326458, 32875,
    365951, 395235, 326559, 178483, 369924, 311406, 8548, 23152, 128272, 387892, 310015, 173849,
    53234, 337940, 215540, 238360, 210266, 189408, 360918, 422345, 194931, 194954, 336623, 203673,
    192983, 225656, 252271, 221870, 111110, 426240, 399453, 25523, 326317, 342936, 428111, 111165,
    363622, 424976]
private theorem eq38 : m27 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 3, 4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [43537, 266318, 108712, 69812, 260705, 279555, 34572, 79109, 260736, 61602, 115397, 129741,
    11908, 277826, 403194, 70484, 221963, 199401, 163698, 158061, 100829, 10390, 53652, 169462,
    299122, 236340, 115422, 79397, 10690, 279596, 38976, 112375, 36197, 112677, 228111, 294004,
    128627, 35413, 96125, 101598, 11024, 1167, 286847, 115909, 105249, 28721, 239774, 354738,
    331661, 321402, 179455, 404017, 355311, 187426, 46824, 379857, 48542, 322592, 160968, 117568,
    294553, 151660, 304766, 325230, 304455, 44281, 351942, 49838, 17263, 162437, 312418, 291823,
    364578, 7276, 299725, 289570, 77691, 354358, 429386, 285241, 359210, 138982]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 7, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [266318, 37546, 34412, 48129, 108712, 260705, 123065, 217470, 10493, 79109, 61602, 129741,
    11908, 277826, 403194, 70484, 124437, 233569, 199401, 123094, 79190, 53652, 125608, 10690,
    236340, 279555, 10277, 109995, 38976, 299122, 28721, 163698, 45446, 69703, 242125, 294004,
    28191, 286847, 48926, 354738, 321402, 187426, 46824, 175823, 40109, 379857, 330177, 299256,
    14418, 151660, 48553, 325230, 73451, 351942, 248042, 31446, 190202, 17263, 352310, 414084,
    162437, 224411, 399776, 402116, 364578, 336095, 377701, 299725, 328565, 391892, 168871,
    429386]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 5, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26616, 48129, 34412, 108712, 126937, 123065, 260736, 10493, 115422, 61602, 69931, 196408,
    279555, 34572, 221967, 277826, 199401, 27151, 112120, 163698, 109384, 124437, 10390, 53652,
    35191, 236340, 158061, 100829, 79397, 10690, 260840, 279596, 129989, 109995, 38976, 36197,
    74364, 49838, 286232, 69703, 68464, 72782, 142175, 286847, 142801, 48926, 260858, 354738,
    168910, 321402, 404017, 46824, 175823, 330177, 304766, 181692, 248042, 31446, 17263, 6220,
    369701, 368957, 191590, 159725, 323548, 387755, 390596, 364578, 363245, 299725, 186233,
    391892, 342075, 76611, 99588, 248530, 25504, 138982]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 7, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37546, 34412, 48129, 126937, 123065, 124437, 10493, 79109, 115418, 221963, 403194, 28463,
    277826, 103226, 196408, 123094, 109384, 364358, 100946, 10119, 27151, 10277, 125608, 43815,
    233587, 69703, 79190, 260840, 39519, 109995, 48926, 38976, 39634, 330177, 48553, 181009,
    248042, 94334, 68464, 142175, 28191, 30732, 260858, 239774, 124638, 354738, 404017, 187426,
    255671, 101832, 40109, 379857, 36323, 365411, 15325, 151724, 31446, 403201, 56848, 313335,
    352310, 6220, 191147, 317973, 224411, 191590, 399776, 387755, 119278, 336095, 89820, 186233,
    328565, 297118, 391892, 76611, 369053, 285241, 225870, 292112, 407467]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 5, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [267832, 38, 53386, 103007, 48129, 298897, 52551, 260642, 34412, 37546, 9996, 26643, 110,
    195205, 34508, 129714, 160766, 69703, 314909, 10086, 124437, 150254, 293786, 69988, 208149,
    43588, 49258, 260705, 66926, 100712, 217470, 235264, 94279, 79109, 94418, 123065, 38875,
    100745, 163755, 103066, 43696, 260720, 27241, 42562, 78946, 310428, 123094, 49264, 94334,
    10478, 109240, 11758, 94138, 69329, 10493, 48190, 11929, 403194, 119, 103226, 299049, 80038,
    235418, 129667, 68228, 27861, 321381, 364358, 100946, 53645, 115440, 193472, 48484, 46049,
    108816, 79190, 250099, 27659, 12263, 312840, 10277, 68251, 484, 79476, 168389, 242125, 39519,
    268246, 39882, 260858, 64956, 125608, 176816, 260840, 35826, 48926, 303706, 70626, 271383,
    49663, 519, 70584, 1345, 266625, 28191, 293027, 150866, 180334, 80422, 70985, 28717, 49984,
    158949, 223607, 176105, 170304, 390701, 123182, 35892, 10933, 1298, 70708, 150828, 142801,
    3735, 28429, 211575, 45446, 196508, 320638, 126064, 36258, 187426, 281503, 13088, 65021,
    188439, 82280, 82314, 82327, 304271, 267045, 244213, 206544, 124960, 261109, 209176, 12497,
    236761, 330177, 368833, 243825, 236768, 180881, 130740, 179503, 40953, 73641, 48651, 73752,
    161611, 30109, 180998, 291610, 190202, 163237, 243177, 273469, 66471, 12182, 112503, 101205,
    320588, 150860, 123201, 101621, 39660, 163789, 97350, 130328, 80996, 206262, 322490, 197574,
    29535, 43030, 197616, 354738, 346728, 2740, 151120, 266970, 3976, 178120, 13924, 243999,
    193602, 222851, 315714, 239813, 236579, 211859, 226822, 73036, 39614, 40109, 400903, 242338,
    36323, 164206, 254991, 63748, 250306, 72164, 223317, 229110, 16474, 320700, 143210, 95615,
    127573, 292488, 14418, 31201, 294553, 151682, 4127, 138788, 175920, 127326, 65128, 73480,
    74433, 279651, 97981, 113180, 302646, 365411, 262097, 344115, 43196, 229535, 15325, 36542,
    351942, 407634, 248967, 151724, 30039, 190415, 250375, 346777, 30088, 250676, 46486, 365508,
    229562, 248042, 130968, 31446, 311466, 55881, 198245, 181495, 222066, 152641, 337419, 132234,
    313027, 266819, 177438, 322949, 352310, 142494, 191128, 397812, 114133, 127981, 364180,
    162437, 43400, 224411, 413742, 399776, 228542, 311340, 191780, 167842, 336095, 43430, 326559,
    89820, 285154, 370914, 326126, 215385, 297118, 387892, 76535, 247497, 346203, 76826, 194931,
    423370, 369053, 225656, 378605, 91791, 363463, 303510, 222354, 225870, 426240, 387542, 371827,
    45119, 403142, 424545, 277247, 216834, 220014, 111165, 92856, 216987, 421004, 290690]
private theorem eq43 : m27 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, 1, 4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [266318, 69631, 93967, 299002, 199401, 269584, 100674, 11908, 27163, 27009, 100854, 189115,
    208727, 70484, 78879, 34443, 226464, 233569, 303881, 291325, 277845, 28669, 36037, 301788,
    34579, 299122, 28721, 2733, 17011, 333747, 17263, 42518, 42733, 80579, 95188, 124587, 261045,
    46241, 377310, 116059, 2400, 109513, 66440, 127771, 48285, 355311, 164435, 343382, 5343,
    235475, 168943, 44706, 196191, 222923, 73451, 55007, 241278, 116954, 18015, 16820, 16916,
    369553, 151901, 151929, 309418, 244838, 391687, 251308, 182892, 87936, 191643, 402116, 338654,
    245446, 326456, 32875, 365951, 328565, 128272, 173849, 53234, 215540, 189408, 23413, 307151,
    134091]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 3, 8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [266318, 100625, 93967, 199401, 27009, 27163, 235254, 663, 208727, 70484, 233569, 233587,
    268014, 79158, 27521, 10428, 80265, 80579, 235137, 272113, 2733, 54871, 18015, 139036, 68464,
    95188, 261045, 46243, 115873, 70506, 199747, 111841, 95379, 127420, 197594, 71257, 28873,
    127771, 255640, 236547, 83006, 303643, 371265, 130244, 217725, 309002, 222923, 55007, 96870,
    16916, 337629, 244101, 31532, 50220, 151929, 267295, 133424, 317973, 391687, 251308, 416056,
    402116, 323812, 338654, 365951, 251947, 155406, 128272, 76611, 59888, 138430, 407467]
private theorem eq45 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, 1, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [69631, 26912, 161794, 299002, 126939, 27032, 100674, 27151, 220105, 269584, 327, 64538, 269858,
    189115, 78879, 34443, 180220, 277826, 303810, 226464, 208727, 196408, 221963, 10119, 199475,
    277845, 28669, 68508, 233587, 34579, 46241, 38976, 39634, 12368, 54871, 13078, 240971, 18015,
    42518, 68464, 136324, 35040, 70903, 142175, 49907, 124587, 261045, 30732, 53795, 109995,
    39564, 36037, 1728, 28143, 285657, 116059, 2400, 247118, 188325, 28873, 2733, 127771, 350417,
    186682, 255640, 223588, 279316, 255671, 29814, 96548, 316690, 168943, 162142, 44706, 312701,
    83485, 170860, 116954, 180725, 181009, 369553, 151901, 403201, 309418, 323066, 244838, 317973,
    191643, 420037, 402135, 338654, 326458, 32875, 365951, 411076, 328565, 128272, 120792, 76611,
    173849, 215540, 189408, 420171, 134091, 210499, 292112, 342936, 216954, 392012, 407467]
private theorem eq46 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 3, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [100625, 63072, 26912, 27032, 199401, 78850, 269858, 161794, 327, 663, 11575, 78879, 180220,
    277826, 303810, 208727, 10119, 108738, 79158, 10428, 27521, 129907, 233569, 233587, 196408,
    125499, 42518, 34579, 199475, 94928, 115475, 94843, 10883, 139036, 68464, 46241, 104621,
    189497, 197594, 54871, 161876, 13078, 371265, 217725, 18015, 337629, 136324, 44044, 261045,
    115873, 107955, 125762, 49627, 109995, 1777, 5301, 28143, 116059, 247118, 28873, 127771,
    255640, 127545, 240971, 29814, 73068, 170726, 316690, 130244, 309002, 162142, 180898, 170861,
    107157, 253922, 200468, 244101, 50220, 151901, 403201, 309418, 267295, 133424, 317973, 402116,
    326458, 365951, 342036, 120792, 76611, 160186, 148897, 160373, 204547, 342936, 138430, 392012,
    407467]
private theorem eq47 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, 1, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [195205, 100625, 298897, 48129, 9996, 34402, 87, 34508, 199401, 78838, 314911, 94422, 34627,
    48823, 208149, 157800, 42562, 252740, 150254, 104054, 260705, 38818, 34676, 26889, 38916,
    94069, 94186, 45168, 107783, 26795, 79109, 49264, 268014, 10403, 125518, 79012, 38958, 303695,
    293786, 103079, 10277, 103226, 272316, 68259, 53645, 235671, 311055, 259177, 298967, 228017,
    103191, 39244, 142107, 293458, 115582, 115500, 94983, 109310, 147232, 139036, 64759, 176816,
    266404, 178035, 346691, 161412, 46243, 104275, 27659, 624, 95188, 255579, 95294, 11486,
    267660, 108756, 300561, 45975, 46049, 127277, 124887, 233587, 53457, 53521, 35413, 235418,
    157928, 11758, 233569, 79470, 95379, 299049, 80134, 80038, 94908, 100991, 44044, 45245, 44671,
    80579, 150883, 27521, 353852, 53712, 187501, 11927, 27743, 1614, 158038, 208727, 289994,
    189267, 80265, 49393, 150674, 872, 115646, 45278, 205571, 44679, 70597, 11413, 222180, 360390,
    103139, 101205, 28191, 115918, 260883, 127420, 42594, 320588, 115873, 43938, 49984, 158949,
    196084, 293027, 53784, 286172, 52897, 205875, 1333, 70734, 280907, 114991, 194035, 252841,
    197620, 272113, 158588, 72013, 95888, 220804, 267051, 244213, 294095, 48365, 103717, 369330,
    62147, 179331, 320638, 49695, 272779, 13088, 351046, 40109, 140254, 312863, 46402, 400903,
    371265, 205757, 206544, 301838, 163416, 36062, 149111, 243341, 211575, 250130, 211588, 209432,
    130119, 268502, 288054, 261072, 239600, 190334, 286897, 236738, 189709, 208877, 304376, 3905,
    177013, 151398, 292183, 348632, 304207, 176874, 125806, 81295, 196163, 39723, 159059, 71760,
    81315, 208886, 3976, 185858, 13924, 243991, 255708, 101791, 177054, 281503, 52847, 228191,
    208904, 82280, 243650, 50110, 43075, 136560, 303199, 291356, 136511, 143150, 130244, 137030,
    209607, 143750, 84409, 50638, 143197, 243825, 229901, 170278, 187789, 205994, 107499, 291610,
    187185, 325051, 243177, 181698, 309068, 244126, 290845, 116553, 3548, 139155, 294971, 69259,
    132713, 40462, 55489, 117286, 338206, 131539, 282479, 29327, 288069, 3800, 293209, 288081,
    2444, 255868, 80692, 206262, 45446, 205724, 180559, 196508, 253884, 2552, 71257, 261563,
    346728, 293602, 39968, 63354, 187752, 53002, 236547, 14047, 381627, 166322, 169728, 163147,
    351639, 217678, 40703, 242348, 200342, 130549, 360509, 217725, 105386, 116821, 16474, 15030,
    73257, 236768, 282539, 292488, 142346, 294553, 102025, 167163, 212278, 31228, 406965, 337636,
    16724, 116527, 198696, 143980, 179503, 55837, 279651, 4186, 171156, 159297, 18015, 259407,
    130894, 351942, 272933, 46482, 181461, 180998, 295032, 72596, 209239, 250398, 200468, 84873,
    255806, 415012, 159435, 198245, 29052, 209290, 162300, 3399, 206685, 56013, 82734, 132316,
    197713, 187510, 103797, 98198, 259718, 85167, 55324, 334203, 111678, 346275, 279393, 137527,
    96050, 211149, 196655, 255999, 144432, 211169, 241081, 302657, 294986, 36826, 170575, 152965,
    270986, 171129, 229098, 51200, 302584, 101506, 55560, 150114, 97242, 229391, 299349, 206333,
    243724, 151312, 285516, 220163, 54405, 2929, 288188, 128841, 83006, 236599, 236616, 286676,
    127833, 278063, 96694, 178128, 250419, 36476, 116868, 282450, 116892, 322623, 83147, 102004,
    311611, 163196, 112776, 138790, 258524, 320170, 226631, 176123, 262045, 273668, 73436, 73451,
    96802, 188344, 83431, 65128, 190117, 242372, 131913, 55016, 111930, 392847, 162219, 170861,
    116969, 113198, 41051, 84766, 317793, 117741, 337875, 153327, 15325, 407634, 132023, 14496,
    31458, 212586]
private theorem eq48c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [110223, 236899, 365457, 108433, 161004, 181078, 189877, 4869, 47007, 166395, 309160, 132274,
    197515, 209664, 137513, 162016, 362136, 15787, 242454, 206724, 198757, 153382, 281064, 325753,
    267716, 290036, 209344, 140947, 253993, 31727, 293690, 15988, 83978, 132562, 322381, 39832,
    30488, 382983, 322840, 200668, 248074, 5288, 357494, 127572, 341117, 159238, 159256, 317675,
    143319, 142363, 96870, 262074, 243916, 73664, 83548, 262095, 381017, 212563, 229546, 36661,
    294900, 221427, 132490, 294953, 327355, 171293, 102372, 408443, 212851, 348784, 287485,
    362296, 218603, 391289, 144666, 196719, 137760, 295261, 371975, 284963, 394338, 250908,
    408468, 368853, 351142, 209732, 418144, 230338, 415921, 320482, 370740, 63812, 240457, 395689,
    201798, 417760, 300887, 133396, 6124, 56913, 256316, 267295, 86750, 415949, 6228, 133460,
    416351, 218811, 218823, 415979, 221681, 415986, 394483, 19344, 413490, 316287, 202126, 348966,
    317973, 334268, 385213, 145601, 211223, 414783, 391687, 331954, 267368, 311307, 356915,
    305645, 344666, 398748, 351189, 182541, 292653, 344703, 303344, 415254, 98772, 255437, 230646,
    305765, 352394, 224060, 228445, 138085, 389201, 416886, 20189, 393872, 221743, 429843, 327726,
    408068, 118803, 87524, 189398, 350300, 138912, 411303, 379013, 336043, 305909, 133957, 182734,
    354993, 253104, 302735, 191470, 191506, 388370, 172141, 381876, 396121, 274789, 51276, 47372,
    412743, 162437, 403261, 371651, 321189, 421687, 365115, 405064, 224411, 214264, 367609,
    416056, 357600, 153867, 343164, 164877, 6937, 421107, 423711, 110671, 7069, 306226, 154085,
    108567, 214410, 88250, 275077, 418620, 183144, 397970, 387769, 323706, 256781, 58146, 335264,
    248630, 404944, 374910, 323812, 408113, 119536, 251772, 21118, 415835, 253319, 197323, 183287,
    398906, 159819, 21493, 67915, 414280, 408970, 162564, 269214, 289113, 291871, 361503, 367791,
    7871, 231528, 119708, 263969, 330508, 416123, 341843, 401423, 325099, 372958, 293571, 336276,
    306636, 365265, 328165, 318422, 231733, 357028, 264220, 260131, 89383, 371309, 316782, 415751,
    43450, 214930, 394757, 173229, 225020, 120165, 303099, 33337, 354478, 245738, 215059, 303022,
    89605, 358566, 89679, 406129, 399082, 173527, 237944, 314050, 241575, 306936, 120574, 90065,
    379602, 342011, 66705, 377419, 128227, 380772, 369967, 307042, 76521, 388626, 419799, 215490,
    240130, 8625, 155578, 337941, 215529, 347497, 280601, 165318, 257413, 346203, 395421, 194931,
    121030, 174024, 353257, 169303, 339814, 353274, 241812, 246163, 184370, 405569, 66014, 106637,
    382289, 333125, 33603, 365190, 330611, 225411, 227510, 91225, 339469, 121324, 47731, 346427,
    415207, 276626, 60367, 232334, 121361, 378380, 276652, 216048, 121478, 289694, 216143, 315922,
    375748, 45707, 166706, 350988, 232495, 317020, 179902, 228786, 248481, 281286, 235206, 419066,
    287657, 430119, 365238, 103978, 77267, 60662, 379992, 102900, 331524, 91764, 91791, 363463,
    285226, 24777, 289724, 401724, 412398, 349924, 299825, 381605, 307985, 397320, 253441, 92089,
    225870, 121979, 169334, 385920, 300161, 42233, 318937, 298021, 420195, 216696, 403834, 284326,
    302302, 259942, 78131, 391080, 134717, 411281, 246678, 430138, 414998, 134772, 122137, 277169,
    168210, 175041, 335469, 308182, 134799, 232850, 52171, 148897, 286599, 409388, 160345, 246804,
    375646, 333348, 134992, 160369, 60942, 375203, 232923, 411756, 424545, 238923, 135104, 216832,
    381581, 138352, 92856, 138375, 416183, 216985, 25651, 100248, 420216, 290690, 403969, 425624,
    281455, 345974, 287185, 234818, 106816, 48017, 175293, 314689, 414898, 356597]
private theorem eq48c450 : m48c0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1,
  0) c48c450 = m48c450 := by decide +kernel
private noncomputable def c48c900 : List Nat :=
  [359193, 298381, 175310, 265872, 160495, 357107, 277464, 379390, 314737, 93153, 233187, 204730,
    176778, 148562, 382576, 405633, 350768, 382914, 329454, 405659, 343051, 208444, 383336,
    239301, 138616, 308690, 374541, 127207, 298777, 128435, 168292, 239388, 34271, 175541, 277743,
    122851, 302912, 217396, 314824, 429942, 26407, 325595, 185677]
private theorem eq48c900 : m48c450 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1,
  1, 0) c48c900 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  ((c48c0 ++ c48c450) ++ c48c900) = m48 := (fastChain (fastChain eq48c0 eq48c450) eq48c900)
private noncomputable def c49 : List Nat :=
  [48105, 53386, 26623, 114809, 34397, 48122, 111, 93967, 78771, 63109, 124490, 235254, 10086,
    37599, 42528, 104077, 44564, 298916, 100712, 10229, 49246, 45771, 26988, 10199, 94476, 260720,
    94206, 282293, 10428, 10479, 193406, 34454, 161253, 136373, 39307, 48190, 94572, 49382, 79190,
    221975, 266543, 934, 123094, 160766, 68335, 123149, 299962, 68349, 186652, 140050, 35427,
    235137, 303068, 26737, 139372, 124509, 64589, 180334, 196143, 64911, 94627, 11556, 196045,
    294004, 217740, 12220, 39122, 35216, 96125, 136400, 70528, 28115, 95037, 49554, 95343, 34889,
    123249, 63696, 39882, 112257, 66471, 284675, 189611, 193899, 223124, 29374, 229352, 167348,
    103500, 95315, 35404, 35029, 193492, 158095, 95232, 226552, 101621, 1749, 169247, 130283,
    143005, 189624, 80996, 294055, 266970, 13996, 329633, 67184, 350470, 40707, 40753, 130472,
    208271, 80845, 284874, 40328, 322631, 299981, 31674, 273617, 12182, 44600, 112503, 11831,
    104605, 112380, 107287, 38131, 30736, 123546, 81011, 64843, 272714, 66400, 127771, 299201,
    104907, 200192, 129174, 65021, 292446, 201176, 83044, 54544, 38355, 286221, 80820, 53021,
    123358, 236627, 261108, 158713, 130601, 113104, 223339, 15011, 330177, 411216, 130645, 43196,
    164285, 291037, 16916, 288214, 115129, 267062, 181049, 63402, 341142, 212363, 333747, 5556,
    15562, 31532, 17109, 131059, 144157, 267092, 193809, 166051, 69059, 364964, 144359, 18104,
    211158, 124999, 144378, 31734, 310298, 137623, 143637, 72674, 141028, 385435, 3633, 70659,
    12231, 279569, 205710, 80422, 28721, 217750, 1929, 237042, 199858, 116712, 360440, 163400,
    46372, 167327, 223317, 71482, 164491, 236761, 362104, 164520, 151664, 83269, 228273, 72412,
    65225, 14470, 273150, 161611, 142388, 105618, 365508, 339899, 370715, 130968, 197709, 167192,
    83642, 68745, 4744, 334856, 200550, 38057, 273494, 50220, 164338, 229772, 140941, 98140,
    85088, 49015, 333766, 305045, 186592, 190261, 124977, 85212, 153411, 170996, 15903, 290105,
    252917, 144343, 327317, 62466, 132638, 149340, 131336, 209727, 117905, 137643, 387136, 109603,
    340068, 123470, 43316, 208312, 196699, 31994, 190614, 293291, 132916, 18347, 405773, 230334,
    312286, 374129, 285782, 391204, 282983, 19083, 352310, 6128, 241459, 191136, 19389, 114133,
    422142, 145756, 293141, 223930, 118652, 227993, 188761, 408532, 376345, 355653, 202461,
    254124, 425152, 323278, 118769, 41520, 57609, 313443, 234227, 224212, 415379, 230807, 41582,
    271117, 283780, 219429, 173556, 420938, 283880, 192548, 228769, 192678, 76758, 414446, 37204,
    423370, 289464, 184365, 60164, 247524, 368047, 343909, 121182, 193077, 414967, 225603, 234567,
    297738, 9749, 419081, 395660, 387542, 134832, 204488, 416237, 204596, 135077, 160412, 247646,
    350748, 277376, 330133, 146750, 426569, 100285, 239233, 61260, 204981, 228974, 122762, 308710,
    157483, 359319, 314812, 217377, 356697, 324968, 429659, 61511]
private theorem eq49 : m48 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [266318, 63059, 34648, 34350, 61567, 63152, 108723, 208670, 129136, 293746, 139835, 94728,
    10247, 10787, 313, 104251, 199629, 38832, 10340, 100745, 136261, 64621, 161397, 272136,
    248830, 10761, 10648, 253611, 199614, 125648, 34662, 429, 139972, 63726, 79759, 48268, 129699,
    64679, 199489, 179231, 150866, 302158, 855, 228057, 150555, 44610, 484, 27986, 260970, 11628,
    64787, 39388, 299109, 11580, 902, 94887, 112955, 158867, 35940, 1298, 351027, 200824, 107330,
    401978, 97137, 85841, 30523, 5087, 400655, 142831, 111841, 48926, 44813, 266594, 66420,
    127495, 3771, 189960, 351570, 148727, 344215, 80754, 96247, 42889, 226776, 200187, 239782,
    317586, 193610, 81356, 343382, 14019, 4107, 164206, 48542, 335579, 244301, 168943, 31171,
    405409, 110138, 16617, 16897, 15392, 132063, 163243, 209645, 309124, 221409, 151929, 178149,
    31707, 177462, 98255, 294942, 113466, 84013, 16072, 16153, 388284, 351960, 63489, 327077,
    112873, 167639, 113629, 56995, 230498, 396840, 145704, 330426, 389898, 360822, 89858, 366118,
    379574, 155406, 353234, 23457, 356327, 318603, 184635, 193057, 361872, 210439, 349742, 160115,
    403662, 37347, 49083, 407422, 175218, 25705, 414687, 321678, 325539, 325583, 308665, 161787,
    379396]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -1, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [69608, 100622, 63072, 48448, 34350, 94032, 69973, 35175, 79086, 49229, 69988, 79158, 129136,
    429, 94728, 63152, 10247, 27279, 293746, 208670, 210749, 254648, 161397, 34996, 268038, 78990,
    10761, 48268, 94334, 45796, 179231, 104744, 11628, 34709, 270372, 94159, 44610, 107815,
    199489, 48926, 11580, 160877, 10340, 68354, 168464, 1649, 35286, 247966, 161817, 11779, 27986,
    365066, 255538, 82158, 158867, 69931, 70755, 136324, 64787, 39388, 62102, 271395, 351027,
    185783, 291339, 279327, 62262, 357229, 40830, 96718, 16897, 5492, 149252, 85742, 30523,
    400655, 280297, 53963, 300364, 97315, 70946, 1450, 189551, 293900, 66420, 30761, 104776, 3771,
    124548, 290806, 294112, 256042, 261099, 42889, 212156, 239783, 158626, 72070, 329985, 110138,
    144005, 67491, 43202, 54652, 113263, 151749, 30088, 30109, 15392, 229562, 243926, 132088,
    73897, 271650, 177447, 177462, 113466, 84013, 16072, 31850, 248025, 116562, 16153, 97137,
    85841, 63503, 167639, 195469, 113629, 348816, 253019, 6016, 426777, 425126, 206942, 19173,
    254568, 310970, 330426, 145990, 57457, 149617, 344777, 102491, 20248, 146112, 208338, 354884,
    102708, 76205, 404526, 192786, 318652, 276288, 353338, 210439, 160115, 196396, 160260, 157046,
    345838]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -3, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [267832, 63059, 63072, 37546, 34350, 43590, 49258, 69703, 34662, 69988, 208670, 27009, 139835,
    79158, 10787, 38836, 10247, 129136, 108738, 124430, 61567, 100745, 104118, 161397, 10648,
    94334, 282306, 250099, 322441, 157872, 68251, 199489, 299109, 302158, 855, 228057, 1131,
    150866, 44610, 484, 293911, 46012, 150555, 17465, 195825, 128708, 70708, 70985, 1777, 54043,
    142739, 247966, 902, 66420, 97350, 200843, 304132, 107334, 158626, 181302, 16897, 178331,
    309124, 70755, 260840, 35011, 123182, 300366, 48593, 150828, 1642, 48926, 44813, 266594,
    13429, 312876, 29359, 189960, 351570, 200187, 193602, 222851, 180018, 4107, 335579, 63748,
    31181, 322754, 110138, 123736, 16617, 67491, 4425, 30039, 190164, 30088, 30109, 229562,
    211015, 132063, 243926, 163237, 209267, 201337, 151929, 321453, 36688, 178149, 36751, 271650,
    98255, 294942, 97048, 187543, 430159, 311740, 230498, 312323, 142494, 202025, 427983, 391646,
    87195, 330426, 295958, 87269, 174002, 356327, 193057, 45111, 52152, 33859, 134945, 168252,
    277247, 138430, 233102, 414687, 138580, 330875, 308667, 26186]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -1, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [267832, 100622, 63072, 43590, 26680, 69988, 79086, 48500, 38890, 293746, 114840, 142061,
    300223, 69703, 35175, 139835, 27140, 429, 38832, 108738, 268038, 78801, 277821, 180198,
    136261, 61567, 129136, 79158, 161397, 78990, 26873, 282306, 254648, 250099, 61658, 68249,
    69354, 11293, 157872, 34734, 253611, 205657, 302158, 855, 34709, 331052, 266625, 150866,
    168464, 150555, 63726, 49229, 94334, 69931, 293911, 35076, 70708, 299111, 1777, 54043, 3720,
    129907, 142739, 247966, 200843, 351570, 96718, 5492, 4901, 17465, 260840, 104744, 123182,
    35040, 39519, 64787, 300364, 48593, 150828, 125762, 61788, 48926, 1649, 299015, 70850, 147438,
    13429, 30761, 351027, 3771, 208208, 256042, 107330, 82019, 29680, 255640, 83025, 29782,
    158626, 71447, 164206, 335579, 81500, 95615, 110138, 196191, 67491, 140434, 190170, 30088,
    30109, 15392, 229562, 161972, 211015, 132063, 243926, 244101, 131009, 201337, 320180, 338164,
    38428, 85770, 132145, 143539, 36688, 271650, 177462, 262206, 303202, 113466, 84009, 136910,
    16072, 171266, 253019, 274209, 171723, 19306, 427983, 145704, 145879, 310970, 330426, 295958,
    327647, 330437, 344777, 76205, 225242, 278553, 23377, 192786, 174002, 197125, 193057, 160256,
    45119, 386149, 134945, 139750, 285361, 277247, 138430, 425610, 414687, 321678]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -3, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [48105, 26623, 100622, 114809, 48126, 34397, 48448, 111, 93967, 78771, 63072, 34709, 63109,
    235254, 94032, 27279, 100712, 298916, 44564, 104077, 270372, 157872, 49229, 78801, 129136,
    78990, 45771, 429, 300223, 26988, 38890, 69988, 94206, 94476, 68249, 94159, 193406, 79158,
    10428, 108738, 94334, 277821, 26745, 27140, 45209, 26873, 180198, 69931, 10340, 268038, 69354,
    34996, 136261, 210749, 10761, 161253, 254648, 45796, 196408, 94271, 68354, 10501, 157978,
    11628, 34734, 48922, 11293, 226484, 161817, 39258, 48268, 79072, 285999, 27189, 123133, 63726,
    235137, 79759, 299962, 107815, 189551, 369104, 68335, 247966, 284635, 303068, 42845, 186652,
    150770, 64911, 168464, 253611, 35427, 35286, 124509, 160877, 104744, 35040, 196143, 28115,
    95265, 293900, 3720, 189624, 95315, 35404, 39388, 35076, 193492, 180334, 63697, 1649, 94627,
    95037, 271395, 365066, 221443, 255536, 280297, 150725, 12239, 300364, 70946, 1762, 150828,
    62102, 101621, 49939, 285720, 13429, 282368, 193891, 3771, 200077, 266970, 279331, 291339,
    62262, 72164, 149252, 158867, 44600, 97315, 321886, 95232, 49627, 123253, 272175, 130283,
    105293, 38131, 30761, 80996, 208208, 290806, 248877, 292461, 96247, 211632, 185783, 167049,
    163376, 237042, 96424, 272475, 239783, 82158, 103359, 67184, 107363, 350470, 40753, 279891,
    208271, 81477, 80820, 261108, 125836, 195683, 130601, 109815, 131637, 40830, 96718, 73326,
    284874, 43196, 313098, 280996, 5492, 105677, 118103, 301966, 38428, 38057, 166051, 31638,
    186592, 31674, 262206, 211158, 136910, 31850, 4953, 97137, 327286, 72674, 400655, 362198,
    103500, 39519, 1450, 104605, 64956, 163760, 128750, 28721, 147438, 112380, 284675, 312876,
    104780, 124548, 217750, 415800, 96217, 256042, 1929, 46289, 193536, 138770, 167028, 2838,
    29680, 199858, 200192, 279327, 39758, 292446, 360440, 14151, 29782, 147627, 71447, 261263,
    130492, 286221, 53021, 123661, 335585, 287381, 71482, 103462, 158713, 103762, 143885, 83269,
    110138, 196191, 140737, 412962, 102164, 181454, 40298, 236850, 378436, 110175, 294797, 67491,
    278010, 164285, 130901, 144054, 113263, 30088, 142388, 30109, 15392, 229562, 130968, 132088,
    315741, 4621, 4661, 15506, 63402, 333747, 73897, 85742, 131009, 304859, 320180, 162319, 85780,
    98136, 270605, 153370, 3492, 83783, 15681, 4901, 333766, 229973, 305045, 369541, 179405,
    85187, 322631, 153411, 299981, 132426, 212646, 15906, 177462, 144343, 18104, 346288, 113466,
    310298, 132638, 267732, 201420, 16072, 236976, 233817, 158834, 85841, 212128, 109603, 164422,
    385435, 220575, 63503, 208312, 196699, 190622, 367243, 113631, 381672, 348816, 86074, 355426,
    397558, 408489, 398693, 253019, 426777, 315192, 274209, 19083, 425126, 237559, 19306, 197887,
    6417, 310791, 182364, 417781, 114083, 148191, 374232, 422142, 254568, 251352, 428725, 310970,
    409503, 330426, 327647, 330437, 145990, 376345, 332122, 20248, 20348, 146112, 208338, 415379,
    297019, 76205, 406184, 120452, 76236, 225242, 283880, 173641, 228769, 376739, 76758, 382268,
    192786, 368047, 353338, 121182, 428780, 197172, 210439, 287951, 162786, 424479, 225603,
    160128, 196396, 297738, 307796, 92221, 351393, 92248, 391068, 302869, 429508, 368190, 129074,
    160260, 25413, 318980, 139750, 345838, 378615, 138392, 322168, 277376, 277397, 317515, 414687,
    321678, 359319, 356697, 324968, 355173, 136207, 326364]
private theorem eq54 : m48 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [69608, 26580, 157773, 310116, 69635, 10086, 124490, 37599, 69973, 79190, 63152, 293746, 179231,
    94572, 48190, 94728, 160766, 136400, 123094, 64787, 42644, 96125, 351027, 10549, 217740,
    12158, 80422, 1745, 72975, 379764, 357229, 223339, 16897, 142830, 294004, 12182, 12220,
    268098, 66420, 143005, 343370, 316687, 255640, 50515, 5341, 151473, 158626, 261388, 72070,
    38355, 143277, 65225, 14470, 151749, 288214, 17012, 243926, 167192, 178166, 170996, 84013,
    167639, 195469, 86165, 251114, 227993, 213732, 219074, 173416, 411522, 219429, 192678, 23377,
    276288, 388705, 419081, 371828, 160412, 378284, 175623]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -5, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [69608, 26580, 69654, 93980, 157773, 310116, 69645, 94412, 94055, 340022, 69973, 293746, 236388,
    79190, 94096, 179231, 176941, 241179, 128560, 70378, 236358, 114840, 35070, 64787, 48593,
    42644, 1777, 142752, 210776, 12158, 96125, 284706, 379764, 357229, 123362, 143277, 142830,
    54059, 42733, 35939, 61788, 268098, 351027, 201581, 130434, 130163, 343370, 101772, 316687,
    46824, 50515, 72975, 151473, 247757, 272652, 49800, 73220, 278065, 130663, 61949, 31383,
    338269, 200481, 178166, 153468, 36797, 85290, 84009, 288246, 181609, 103848, 129364, 103863,
    123505, 84313, 194374, 251114, 244661, 344430, 393498, 6680, 98885, 173416, 339369, 373207,
    335214, 378284, 100496, 271292]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-1, -7, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [53386, 69654, 37599, 10086, 267998, 94055, 35175, 26680, 124490, 260699, 69703, 34617, 260720,
    48190, 205657, 293746, 287445, 282293, 79190, 250099, 221983, 266543, 123094, 160766, 1777,
    112257, 150555, 282306, 12182, 64787, 48593, 80422, 114840, 35021, 39122, 1168, 96125, 855,
    143005, 351027, 123546, 223124, 284706, 151473, 143637, 30523, 61567, 142831, 294004, 217740,
    34889, 70708, 70528, 125762, 61788, 272425, 54043, 46154, 101772, 206510, 255640, 50515,
    167327, 38355, 181281, 95615, 16916, 200481, 243926, 244101, 167192, 5556, 201337, 334856,
    131059, 143539, 49015, 178166, 271650, 317737, 278232, 281084, 340068, 285457, 84313, 86630,
    394528, 227993, 213732, 41520, 173416, 219429, 23377, 197125, 339369, 193057, 77091, 47805,
    419081, 188077, 160412, 277243, 61511]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -5, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [69608, 26700, 69654, 315675, 26580, 93980, 157773, 69645, 310116, 35175, 267998, 94055, 26680,
    282293, 777, 10086, 69973, 128560, 79190, 312132, 123094, 179231, 42733, 69703, 34617, 282306,
    250099, 1777, 82846, 247945, 368879, 35884, 48593, 42644, 80422, 123546, 96392, 284706,
    114840, 142831, 54059, 294004, 1168, 34889, 70708, 261051, 147419, 268098, 272425, 39882,
    54043, 46824, 255640, 151473, 247757, 357229, 38355, 181281, 54944, 95591, 95615, 143277,
    243926, 167192, 178166, 40409, 325058, 153468, 36797, 317739, 149415, 251114, 404145, 344430,
    213732, 98885, 173416, 411522, 328470, 197125, 388705, 378284]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -7, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [267832, 53386, 111, 48122, 63072, 78771, 34397, 37546, 26680, 148, 38836, 63109, 78946, 94138,
    43590, 69703, 68989, 100712, 69329, 10086, 66926, 48500, 78850, 27241, 300223, 217470, 37599,
    79158, 124430, 49258, 94206, 157872, 94334, 10229, 139835, 282293, 129136, 108738, 123094,
    68251, 160766, 61567, 38875, 260720, 10199, 260810, 10524, 109240, 68228, 331052, 69988,
    282306, 48190, 322441, 266625, 63696, 280299, 69354, 250099, 37728, 161397, 35217, 52914,
    125499, 221975, 46012, 80123, 247966, 364358, 189497, 161357, 125218, 286005, 107097, 79190,
    211451, 168389, 663, 64589, 321381, 39122, 27584, 270385, 44813, 10988, 934, 150555, 48484,
    111810, 53480, 180220, 35892, 299111, 101621, 39882, 163789, 855, 142739, 94742, 112221,
    160704, 107830, 125608, 95343, 279569, 70708, 70528, 125762, 150866, 49627, 80422, 70626,
    266543, 95037, 150574, 79588, 136324, 195825, 268246, 123201, 124926, 48926, 272425, 54043,
    129907, 312840, 13629, 229352, 68464, 142831, 217740, 39519, 293911, 1595, 1298, 158095,
    49600, 61788, 196143, 1777, 70850, 272175, 1749, 123546, 267852, 12634, 364375, 29627, 383290,
    13078, 270082, 29814, 248940, 38355, 309002, 180881, 131777, 110138, 250477, 65225, 177445,
    17465, 199940, 260840, 103281, 35011, 28494, 12182, 123182, 48593, 1168, 180334, 11831,
    205702, 189551, 95265, 299015, 271383, 13429, 193899, 222041, 80996, 200843, 189960, 351570,
    81011, 221120, 206374, 250254, 35549, 266970, 178120, 96424, 272469, 255640, 188439, 360440,
    39614, 167327, 29782, 107363, 40753, 130474, 208271, 130492, 320037, 53021, 335579, 243308,
    151559, 35669, 223317, 130601, 236761, 330177, 167142, 176105, 14418, 29962, 16617, 212722,
    40953, 278010, 43196, 161611, 190170, 30088, 30109, 229562, 132063, 130968, 244101, 144157,
    50220, 98140, 167233, 36688, 98221, 124977, 271650, 51115, 98255, 327317, 309234, 317737,
    66471, 70584, 1345, 35029, 34889, 226544, 187055, 312876, 217750, 256042, 1929, 239624,
    272604, 71172, 67346, 229304, 201007, 126064, 331617, 107330, 71823, 71311, 82019, 13996,
    199868, 71370, 351858, 71929, 4107, 240971, 170180, 304271, 83044, 286221, 54944, 123661,
    72164, 242423, 36424, 272905, 164520, 36438, 143210, 186714, 95615, 180898, 83269, 228273,
    304747, 73370, 153219, 175920, 113180, 85679, 40296, 40996, 73641, 67491, 151724, 252889,
    253922, 30039, 243926, 31446, 167192, 5556, 209254, 68745, 294631, 48311, 338164, 131059,
    273494, 267092, 152641, 164338, 67311, 331724, 315111, 266819, 4901, 186592, 85187, 117130,
    361437, 372498, 416298, 303202, 319549, 305127, 430159, 197733, 18341, 86074, 405773, 365586,
    235762, 18952, 311740, 274209, 309418, 352312, 6128, 191098, 310383, 142494, 202025, 427983,
    218859, 19389, 251266, 114133, 422142, 305689, 227993, 330426, 295958, 87269, 330437, 410705,
    355653, 254124, 124099, 356942, 127981, 98938, 162495, 224509, 323636, 311340, 183083, 402116,
    231226, 345063, 368492, 365951, 398012, 251981, 267451, 88872, 363094, 387828, 337548, 202927,
    356075, 428208, 89113, 406109, 257178, 376724, 366101, 89820, 235065, 370914, 228769, 215361,
    430167, 120792, 76611, 192678, 278553, 174002, 184315, 197125, 369053, 247524, 368047, 121182,
    193057, 177216, 193077, 104001, 160186, 276908, 353456, 426240, 160256, 375933, 45119, 52152,
    308196, 204488, 134945, 308256, 277247, 403938, 138430, 107743, 277376, 425610, 366841,
    383172, 414687, 319168, 149831, 138580, 66214, 175469, 324834, 308667, 226290, 357666, 253762,
    26186]
private theorem eq59 : m48 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [38, 48105, 26623, 52551, 260642, 26643, 34662, 129714, 100745, 93967, 42528, 27009, 48889,
    44610, 27861, 34454, 298916, 94476, 10428, 39307, 10493, 104118, 10933, 302158, 52615, 104088,
    235254, 186652, 300366, 128708, 64911, 235137, 97350, 40328, 16916, 222066, 309124, 35404,
    35826, 35883, 1642, 123249, 70985, 5301, 49663, 30736, 209557, 80820, 181302, 97645, 411216,
    378854, 151664, 73456, 300340, 73517, 344115, 229535, 36542, 288214, 267062, 390701, 63402,
    163237, 337417, 177438, 171303, 132916, 329689, 218745, 191128, 391646, 305607, 76236, 283880,
    416617, 387542, 156999, 416237]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -1, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [48105, 100622, 114809, 26623, 69654, 78976, 79086, 93967, 114840, 27140, 142061, 61658, 10428,
    11293, 42528, 38890, 277821, 287445, 11575, 254648, 34734, 235254, 161253, 49859, 125213,
    235137, 321270, 95315, 35076, 123253, 185729, 30761, 189624, 3771, 237042, 284706, 96710,
    403215, 69059, 299981, 31674, 26873, 186652, 35404, 35040, 101552, 193492, 1642, 70575, 64911,
    5301, 180505, 380110, 261069, 124548, 29374, 29680, 104907, 292446, 67184, 71447, 80820,
    81500, 97645, 158713, 137061, 378854, 344115, 164285, 267062, 63402, 132145, 322631, 170996,
    252917, 262206, 153468, 175996, 16072, 171266, 132916, 329689, 408489, 398693, 424265, 344594,
    145879, 118652, 327647, 344777, 76205, 89790, 23377, 184365, 339369, 386149]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -3, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [38, 103007, 26623, 93939, 52551, 260642, 34662, 26643, 26912, 44610, 129714, 196408, 100745,
    94843, 42528, 27032, 293775, 199475, 104088, 27861, 298916, 34454, 43696, 10493, 310428,
    94472, 79484, 277826, 39307, 300366, 163755, 115475, 128708, 10933, 269858, 48889, 52615,
    94928, 108816, 312191, 130740, 40328, 222066, 35404, 35040, 261051, 109995, 123253, 70985,
    5301, 79538, 260858, 44109, 49663, 30761, 97350, 211859, 209176, 181302, 97637, 73456, 73517,
    97981, 414038, 229535, 107157, 36542, 190415, 250375, 250676, 267062, 390701, 337419, 403201,
    177438, 369414, 218745, 191128, 391646, 305607, 87931, 228542, 119413, 421132, 22878, 156999,
    386149, 175101, 416237, 204547]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -1, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [48105, 100622, 26623, 260642, 26643, 285435, 48467, 93980, 93967, 178922, 34770, 114840,
    267998, 260699, 100861, 34662, 142053, 61658, 196408, 94843, 27032, 27500, 293775, 100811,
    79448, 34454, 94472, 277821, 269858, 10493, 217547, 10933, 11293, 287445, 254648, 34734,
    163822, 68512, 125213, 11562, 29680, 38890, 186652, 49859, 261051, 79795, 195254, 39062,
    185729, 38154, 308976, 158555, 284706, 198578, 403201, 235254, 26873, 103500, 95315, 12207,
    128708, 70575, 123253, 5301, 49663, 180505, 380110, 261069, 29359, 229449, 81500, 181302,
    13334, 212459, 152236, 158713, 137061, 414038, 36542, 118083, 139502, 4621, 63402, 132145,
    31674, 171002, 262206, 153468, 175996, 16072, 171266, 305082, 329689, 145879, 344777, 89790,
    419810, 428285, 339369]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -3, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [48105, 267832, 53386, 26623, 100622, 37546, 111, 93967, 78771, 69654, 93980, 48126, 63072,
    26680, 157872, 129136, 64478, 108738, 94476, 68249, 78976, 10086, 267998, 282293, 34711,
    196408, 69703, 300223, 61567, 103114, 94334, 260699, 94159, 38890, 114840, 100757, 142053,
    277821, 26873, 280297, 79448, 10524, 61658, 69354, 136261, 27140, 107097, 282306, 250099,
    259583, 27584, 286005, 27189, 287445, 11575, 185729, 205657, 161357, 235137, 123094, 79190,
    48926, 125213, 11293, 79072, 254648, 39375, 247966, 150598, 150555, 69988, 66377, 34734,
    253611, 95037, 160704, 107830, 94863, 142831, 168464, 855, 312132, 260840, 35040, 68512,
    125499, 186652, 12207, 39122, 1762, 1808, 123253, 63696, 80422, 272425, 284706, 136324, 28494,
    39519, 1168, 35217, 261051, 125762, 49627, 11831, 11498, 189551, 70575, 64911, 95265, 1777,
    70860, 39882, 3720, 129907, 303960, 193899, 200077, 5494, 68464, 35021, 95315, 123182, 95343,
    34889, 70708, 49600, 61788, 196143, 45385, 11708, 101621, 54043, 169247, 130283, 13429,
    380110, 30761, 321270, 3771, 248877, 199820, 308903, 65281, 237042, 29680, 82158, 255640,
    360440, 53021, 35669, 72164, 195683, 164491, 96718, 73326, 280996, 252797, 243926, 139502,
    15506, 110196, 118103, 280519, 301966, 304859, 403215, 4901, 31640, 299981, 31674, 262206,
    153468, 17465, 70576, 103500, 48593, 1298, 266625, 147419, 80404, 66997, 5301, 104621, 272175,
    271383, 28284, 163760, 312876, 180505, 189624, 123546, 217750, 29374, 200054, 256042, 197464,
    239624, 43002, 130434, 249739, 331617, 96424, 308976, 199868, 40055, 351858, 175822, 39614,
    83025, 71447, 38355, 208271, 181281, 335579, 81500, 130506, 140270, 54944, 287381, 72245,
    272905, 103762, 137061, 167142, 95615, 143875, 110138, 16617, 143924, 279349, 304747, 268657,
    65067, 40867, 140405, 3096, 97915, 40919, 97945, 241250, 102164, 105514, 40953, 278010,
    164285, 140434, 218034, 346779, 30088, 65576, 200481, 4621, 31446, 244101, 4661, 167192,
    63402, 5556, 209254, 294631, 62340, 17109, 85770, 132145, 164338, 143539, 98136, 56437,
    333766, 178166, 222684, 179397, 98221, 212412, 40409, 171002, 312238, 372498, 18104, 303202,
    346288, 36797, 199940, 201420, 317739, 278232, 16072, 171266, 348816, 86074, 310327, 190771,
    365586, 408489, 398693, 145178, 86630, 171723, 191098, 150190, 182286, 427983, 413118, 251266,
    86952, 87082, 344594, 374232, 171900, 310831, 422142, 188717, 145879, 428725, 310970, 330426,
    327647, 376345, 254124, 183992, 22686, 173416, 76205, 89790, 173681, 416953, 173781, 399139,
    245960, 8761, 345442, 23481, 197125, 270529, 339369, 121182, 384124, 428780, 160256, 188077,
    25409, 139750, 368255, 66163, 185455, 185491, 139240, 414687]
private theorem eq64 : m48 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-3, -3, 4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [114809, 34397, 37599, 285435, 63109, 49229, 38832, 94206, 124490, 10428, 43590, 266543, 161253,
    260720, 235254, 221975, 142739, 157978, 27279, 10229, 48500, 160766, 429, 100712, 161397,
    12182, 49859, 158095, 150866, 28115, 163789, 63726, 38154, 144157, 45796, 368879, 104744,
    39388, 193492, 70946, 1649, 255536, 415800, 290806, 81011, 1929, 96392, 266970, 279331, 13992,
    39758, 292446, 167327, 350470, 40753, 81477, 63748, 123661, 223317, 242423, 158713, 236761,
    164520, 83269, 161611, 68745, 131059, 267092, 36688, 229973, 305045, 186592, 294670, 253019,
    195548, 114133, 118652, 409503, 120452, 228769, 368047, 134945, 308256]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -5, 8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [114809, 48448, 34397, 26700, 285435, 49229, 63109, 310116, 94206, 27305, 226484, 161253,
    114860, 303813, 95087, 429, 125647, 369104, 157978, 49130, 63726, 82846, 235252, 45796,
    115599, 209415, 70509, 268098, 28115, 1657, 186592, 27279, 268038, 368879, 39388, 193492,
    70946, 150770, 253899, 415800, 311445, 290806, 46289, 96392, 266970, 55668, 39758, 292446,
    350470, 40753, 123661, 125836, 158713, 130663, 406670, 83269, 36480, 113263, 16982, 15751,
    229973, 305045, 132426, 212646, 15906, 132469, 5990, 426777, 410822, 344430, 413464, 148191,
    114133, 409503, 332122, 411522, 328470, 173641, 368047, 204122, 33823]
private theorem eq66 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-5, -7, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [26643, 34397, 26700, 37599, 285435, 48467, 178922, 43590, 94138, 94206, 27032, 38836, 10229,
    100674, 100811, 217547, 269858, 100712, 235254, 78879, 68228, 260720, 115599, 109240, 142763,
    48500, 266543, 49130, 12182, 163822, 158095, 299111, 79795, 163789, 221975, 142739, 38154,
    36542, 70126, 161397, 217740, 269616, 68379, 150860, 70509, 150866, 205702, 70626, 39062,
    222043, 415800, 12634, 81011, 109498, 1929, 96392, 266970, 13992, 158555, 292444, 167327,
    123661, 223317, 242423, 212459, 397532, 158713, 164520, 131777, 83269, 340993, 113180, 252889,
    161611, 267092, 36688, 229973, 186592, 124977, 132469, 305082, 244749, 87269, 235065, 228769,
    215361, 179205, 368047, 177216, 375933, 134839, 134945, 366706]
private theorem eq67 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -5, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [26700, 285435, 178922, 43590, 27032, 38836, 100674, 217547, 100811, 69798, 161253, 303749,
    303813, 226484, 114860, 139922, 115599, 369104, 95087, 48500, 79344, 368879, 104211, 49134,
    63726, 82846, 49237, 70126, 12182, 269616, 163822, 70509, 79795, 163789, 38154, 170697,
    272717, 27279, 161397, 39388, 1291, 193492, 70946, 150770, 70843, 150866, 112310, 1657, 70626,
    39062, 193507, 415800, 290806, 12342, 1929, 188242, 96392, 325739, 158555, 39758, 292444,
    272630, 125836, 40149, 130663, 406670, 340993, 252889, 362160, 315037, 364405, 152723, 233670,
    36688, 229973, 294670, 132469, 84028, 253019, 5990, 410822, 344426, 195548, 315308, 409503,
    87269, 106192, 332122, 235065, 192678, 184349, 177216, 375933, 366706, 239068, 291212]
private theorem eq68 : m64 ||| fastAccum 10005 maskTab 15 pool (2, 5, 5) (-7, -7, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,3,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,1,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,3,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,1,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-1,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-3,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-1,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,5,5) (3,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-3,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,5,5) (1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (2,5,5) (-5,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (2,5,5) (-7,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 23 29 dirs23 dirs29 (2,5,5) (-3,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,5,5) (-1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 23 29 dirs23 dirs29 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo8.R05.PosZ
