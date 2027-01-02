/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R05Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R05.PosZ
/-- Packed bitset 0 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask0 : Nat := sunMask% [
  "326effe66fffaaafff766e6f222befaefaaf632a2ff2ae2f2b2a2f22fa2f232a3f76ef6ffbfebfa3fe3f23",
  "6fffb22b2f232f3faffaaf622fafffffff326eff666eeffaaaff766eef666eef262aaf632aaff6eeef2b6a",
  "af2ffebf232abf323aafff7eafa3feff226aff322bafa22fbfaafaaf622bafffffff336ff2667ff6222ff2",
  "3f2f63622ff2266f2ff33f3ffebf2a2f2f2f22ff2ff32f36332f22f37f2fa3ff22226ffa766f66222f32aa",
  "ffaf622fa2ffffff3aeeb27e6fe63f3bf3fffffffa2aa2fe2baf7baaeffaaaba7ffeef3afaa23b2aba7b3b",
  "b3fb7eafbbfea2ba6afa7e6fe63a2fb2befaaffeafaafffffff66ee7667ff7baaafb322a2befabab262a2b",
  "fffffff2fa2bffffff22fa236f6e7f322a23ff7e6fabfea3a26aff322b73222f33ffffff622b23ffffff32",
  "6eaf666e67263af7323e27222ea7afafaf6b2a2ff2ba2f2bg10/23fa37322a37f37effa3fe27227ef732fb",
  "2f333f37ffffff622b27ffffff326ea2666e66f22ef2363a23afbaaaaeaaaaffffffffab2bg12/232b3236",
  "2a22f37e2ff3fe2a366af2322b27222f72eafaag14/aeeaf7e6ef6322bf2326a23fa2fa23f3b3b732b2ff2",
  "aa2a3baf2ff2fe22776ef7322a2ff3ff3fb3fe6f326af2b22b22322f3fbbfaaf72fb26ffffff777fb3777f",
  "77bffffbffffff77fbb3777f7f7f7b3ff7fb3b3f7b3f37fb33ffffff777f33f77f3fb7ff33377bf337fb33",
  "377f33bffbbf777b33fffffff7fea2f7fe6627faf2bffaebg12/67fa2ff7ff6e2ffa2f27fa36ffffffb7fa",
  "23f7fe2g13/3ffb2267ff77affaaf67ff22ffffffbaeefafeffefaaabffbfafbbbaaaaaaeaabaebaaaffaa",
  "baeabaaafaafaaaabaafefbbbbffbfeffbbffaaeeeefebbffbbaaafbaaafaafeaebaaffffff3fefae766fe",
  "e322bfe322bab72ffab7f6fee732faffabfaa3bffafbffbaaffffffbfabaaf37fefb3ffae326ffef22bae3",
  "22fbabafbaf7a3bfaffffffffefeeefefee6faffabfaf2f2fafaa2faf2affff2fffaf2a2fff2f2fff2afff",
  "fff3fbf2bffff6fafff2a2feffbffffff2fafbaafffaf6faf2affffff366ea2666e66223ef2ffffff222ea",
  "6efafaae72e2ff2fe2a6f6e6f22fef2232e3a766f66f37f2fa3ff22626ef2fffffff32f32aafeaf622f3ff",
  "fffff73ffb377fff7ffffffb3bb33ffffffbfbbbb7fbb3ff3fb3b7fff7f3bfb3b7ffff733bb33f3ff3ff7f",
  "f7777fff73bbb7333ff33bbfbbf73bb33g12/eeffefeeeeffbaaaafeeeeffbfbbbffbaaaffabaafffffffe",
  "afaafabaabfbaafaffbfeafabfeefbafaffbeabffaaafbfaafaafeaabeg19/333bf3333b333b3fbfffffff",
  "733b3ff3bbbb3f7bbf77ff77f33b33333b33f37f3ff7fff7337bf33bfb33337f33fbfbbf73ff33ffffffba",
  "ffa3ee6f6faa6ff2fa2f23aa2fa2ef6f6effff3ffaaf2aab2f2faaff22ab2f32baff22ff7f2febff32ea6f",
  "f2ba2ff2fa2f33aaffffef2f22ffffff32efa2666f6e223bf23a2bf32f6ba2266b2aebfbaffaab2bfb2b2f",
  "22fbffff6f3a363ff2f37f6fa3ff22f2fff236ab32222f32aefbaf6afb22ffffff327ea2767e66323af232",
  "3a2f767ff6bebaaa733a2fffba2a3b3aaf32faf2fbbafa323a22f37e3g10/efe723f22ffffffbffaaf767f",
  "66ffffff337ffb667e6e26fef2f2ae23222ea26e2e2ag12/2b2e2f2afe26232e32fffffff77e6fa3fe22f2",
  "6ef2beaffaf32f32ebfeaf622f32ffffff377fb3777f77333bf3333b3ff33bb3bfbbbbf33b3ff3bb3b3bfb",
  "3fffffff773f33333b3bfbffbfb3ff3333fff3bbbbffffbffbbffbbf777b73ffffffba6fa2f77f7fa22ff2",
  "ff6f6fafafaaa62f2aeb2f2ff3bf3babafafa2fff2b33ff3baafaaf37f2fa3ff22a2fff2f6ef6fa22f72aa",
  "ffafe62f22ffffffb6fea6f6fef6a6fef6befaafa6fabfe6fe6eeffa2ffffa2fafff6ff6fa2fa7fa36b6fa",
  "26f7ff2ff7fe26ffffffb6fb26a6ffb6affaffeefbfeffffff33eeebffeee737bbf333ae632faae327aa6b",
  "63aaeff7eeff2faa6f2ffa6b23aa73g10/6fabff6323eaf333bb6323ff73ebfaeg13/326faf666fff222af",
  "f322e2fffffff666fff632aaffffffffb2a2f22faff232e3f322a6ff3ff2fffffff226aff766f6f666f7fe",
  "afaff622b2fffffff336ea2f77f7ff72ef2323ef3222ee2aeeeaa632e2ff3bf3b2b2e2g13/323e22f37e2f",
  "e7fe6fffffff337f332fff33befeaf62ff22ffffffbaeeaaeeeeeeaafafabeaabbabeaeaafaaaafbaaafff",
  "faefabaabfbbffbbabfabffaaaaafffeafabffaaaafafabaabefffffffbafbafebababffffff336ff3676e",
  "f7376af3332af3272af737aafbefaafff3aaff2b2aff67fef7f32aff372ef3fbfeffffffffabfafbf32ff3",
  "f32ff3abfafff33ff3g12/666ff6226af23a6af32a6af22f6afa7b6afff2eafa2beaffffffff236af3326a",
  "f2f3feffe3fef2226af2f66ff62f6ff2ffffff626ff2ffffff"]

/-- Packed bitset 1 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask1 : Nat := sunMask% [
  "326eff666effaaafff766e6f222aafaefaaf632a2ff2aa2f2b2a2f22fa2f232a3f766f6ffbfeafa3fe2f22",
  "6fff322b2f222f3faffaaf622b2fffffff326eff666eeffaaaff766eef666eef262aaf632aaff6eeef2b2a",
  "af2ffaaf232abf322aafff7eafa3feff226aff322baf222fbfaafaaf622bafffffff326ff2666ff6222ff2",
  "3f2f23222ff2262f2f733f3ff2af2a2b2f2f22ff2ff32f32322f22f37f2fa3ff22226ff2766f66222f32aa",
  "ffaf622f22ffffff3a6ea27e6ee63b3bf3fffffffa2aa2fe2aaf7b2aaffaaaaa7ffeef3afaa23b2ab23b3b",
  "b3fb7eafbbfea23a6af27e6fe63a2fb2bafaaffaafaaffffff766ee7666ff7aaaafb322a23afaaab262a2b",
  "fffffff2fa2bffffff22fa23676e77322a23ff7e2fa3fe23226aff322b23222f33ffffff622b23ffffff32",
  "6ea7666e67222af7322a27222aa7aeafaf632a2ff2aa2f2bg10/23fa37322a27f37effa3fe27226af732fb",
  "27333f37ffffff622b27ffffff326ea2666e66f22af2322a23afaaaaaeaaaaffffffffaa2ag12/232a3232",
  "2a22f37e2ff3fe22226af2322b22222f32aafaag13/baeeaf766ef6322af2322a23f22fa2373b3b732a2ff",
  "2aa2a3b2f2f32fa22776ef6322a2ff37f3fb3fe2f326af2322b22322f3fbafaaf72fb22ffffff377fb3777",
  "f77bffffbffffff377bb3777f7f777b3ff7fb3b3f7b3f37fb33ffffff377b33f77f3fb7ff33377bf3377b3",
  "3377f33bffbbf777b33fffffff7fea2f7fe6627faf2bffaabg12/67fa2ff7ff6e2ffa2f27fa22ffffff37f",
  "a22f7fe2g13/37fb2267ff76affaaf67fb22ffffffbaeefaeeefeeaaaaffbfafabaaaaaaaeaaaaebaaaffa",
  "aaaaabaaafaafaaaabaafabbbbbffbfeffabfeaaeeeefebbfbbbaaafbaaafaafeaabaaffffff3f6faa766f",
  "ee322bfa322bab32fbaa7f6fee732baff2abaa3bfbaf3ffbaaffffffbfabaaf37fafb3ffaa326bfaf22baa",
  "322fbabafbaf722bfaffffff7fefeeefefee2faffa3faf2b2fafaa2faf2affff2fffaf2a2fff2f2fff2aff",
  "ffff3faf2affff2fafff2a2feffaffffff2faf3aafffaf6faf2affffff326ea2666e66222ef2ffffff222e",
  "a2aeafaa632e2ff2fe2a6f6e6f22fef2232e32766f66f37e2fa3ff22226ef2fffffff22f32aafeaf622f2f",
  "ffffff33ffb377fff7ffffff33bb33ffffffbfbbbb7fbb3ff3bb3b7fff7f33fb3377fff733bb33f3ff3ff7",
  "ff7777fff733bb3333bf33bbfbbf73bb33g12/eeefefeeeeffbaaaafeeeeffbfbbbfebaaaffaaaafffffff",
  "aafaafabaabfbaafaffbfeafabfeafaafaffbaabffaaafbfaafaafeaabag19/333bf3333b33333fbffffff",
  "f733b3ff3bb3b3b3b3f77ff77f33b33333b33f37f3ff7ff77337bf333fb33333f33bbfbbf73ff33ffffffb",
  "affa2ee6f6faa2ff2ba2f23aa2fa2ee6f6efbff3ffaaf2aab2f2faaff22ab2f32baff22fb7f2fabff22aa6",
  "ff2ba2ff2fa2f32aaffffef2f22ffffff326fa2666f66222bf2322bf32f2ba2262b2aebfbaff2ab2afb2b2",
  "f22fbffff2b32322ff2f37f2fa3ff22f2fbf2322b22222f32aafbaf62fb22ffffff327ea2767e66323af23",
  "23a2f767ff6bebaaa733a2fffba2a3b3a2f32faf2bbbafa323a22f37e2ffffffffefefe323b22ffffffbff",
  "aaf767f66ffffff337ff3666e6622fef2f22e23222ea2262e2ag12/2b2e2f22fe22232e32fffffff77e6fa",
  "3fe22f26ef2baaffaf22f32aafeaf622f22ffffff337fb3777f77333bf3333b3f333bb3bfbbbb733b3ff3b",
  "b3b3bfb3fffffff333f33333b33fbffbfb3ff3333fff3bbbbffff3ff3bbfbbf733b33ffffffb26fa2f77f7",
  "fa22ff2ff6f6faf2fa2a62f2ae32f2ff3bf3babafafa2fff2b33ff3baafaaf37f2fa3ff22a2fff2f66f6fa",
  "22f32aaffafe22f22ffffffb6fea6e6fef6a6faf6befaafa6faafe6fe6ee7fa2ffffa2fafff2ff6fa2fa7f",
  "a36b6fa26f7ff2ff7fe26ffffffb6fb26a6ff36aefaffeefbfeffffff33eee3f7ee6733bbf333aa632faae",
  "327aa6b63aa6ff7eeff2baa6f2ffa6323aa73fffffffffe6fa3ff6323eaf333ab6323ff73abfaeg13/326f",
  "af666fff222aff322a2fffffff666eff632a2ffffffffb2a2f22faff232a3f322a2ff37f2fffffff226aff",
  "766f6f666f7faafaff622b2fffffff326ea2777f7ff22ef2322ef3222ea2aeaeaa632e2ff3bf3b2b2e2g13",
  "/322e22f37e2fe7fe6fffffff333f332fff32aafeaf62ff22ffffffbaeeaaeeeeeeaafafabaaaabaaaaaaa",
  "eaaaaebaaafffaaafabaaafbbffbbabfabfbaaaaafbfeafabffaaaafafabaabafffffffaafaafeaabaafff",
  "fff336ff3676ef7232af3332af3232af3272afbebaafff3aaff2b2aff67fef7f32aff332af3fbfefffffff",
  "fabfafbf32bf3f32ff3abfaff733bf3g12/666ef6226af2326af3226af22f6afa636afff2eafa2b6afffff",
  "fff236af2326af2f37effa3fef2226af2766ff62f6ff2ffffff626ff2ffffff"]

/-- Packed bitset 2 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask2 : Nat := sunMask% [
  "776fffe77g21/bg17/af2g11/3fff77effffbffffabffffff6ffff33fffefffffaffffff76fffffffff77f",
  "fff766eefffffff777fff7eefef37fbbg14/beaff3fffff7bffff32faafff7eefffffffbffbffbbbffffee",
  "ffffeffff7f2bbfffffff7f6fffeffffeg12/676ff637g16/ef6fff73ffffff3fff3f6ff6f77fffa3fffff",
  "f6ffff77ff6efeff7ffffff63fff7g13/eefeeg13/aaffaffffbg19/bbffbbffbffffffbbbfbfeafbfffff",
  "ffebg13/efeffeg14/7ffef76g10/3fffffffffeff7fbg26/7fff7ff6faefffff6fbbfeffbffbffb2ff7f7",
  "eg10/7aff6fffffff777feg13/333ff7babeag32/3ff7fbafafff37ffff7fe67bffff7f2ff3g14/abbbg14",
  "6/bfffbff2fa7ffff3bg13/bg11/77ffffafebffffffff3fe6fffeffaf23f22feefffffffefffff26g54/b",
  "fffff3fffb3ffffff77ffb3ffff3fffff33bffffbffffff7fff77bfffff7ffff3g10/e7fffe6efffffffff",
  "bg26/effafffffbbg10/bfbfffe6g17/226ffff7efffff6fff22g132/7f7g57/bffbfbfbffffb3ffffbfff",
  "fff77fff7g11/7bfbfbg134/7f7g14/33fb7ffffbg15/7fffffffff733f7f777f77f37f3fb3ffb7ff7g13/",
  "77bbfffff73f3g25/b3bfffffffffbfffbg19/bbg10/bbffbffffffff7ff7fffffffbbbfff7g11/7fbf7g2",
  "5/bfbfffefefffbffbbg31/bbffffffffbfabg10/bebfffeeefffefffefeaabg26/3bfbf73bbfbg25/77ff",
  "f7ffffff33fb33f3fffffffff7bffbf3bbff337fff7ffbg35/bfffbbbfffbg37/bg21/afbfffaffffffeff",
  "fffeg11/7fefff7g17/6f6ff63g19/2fff7ffbg16/7ffffffff3fffff2bfbff26ffff6affffffffbfbffff",
  "ff777fff767eefffffffb37bffffffffbffbbg13/bffaffb3fbf7fbffffbafaaff77f3g25/bfffef767ff7",
  "g13/efeeffffffffbbfffbbg22/abfefffbfffffbbg13/efffffefffffffbfbfffffffffefffffeabfffff",
  "ffff777ff77f7fffffffff777ffff73ffbbffbbbg13/bg15/bf3fb3ffbffbfb3fff3fffff3fbbfffffffff",
  "bfffff777f77ffffffffeg21/afefeag19/bffffbffffff37fffbbeffafbg10/bffff2f7ff6fffefffefff",
  "eg14/7fff7g15/bffaefeg20/affffff7fbffffffffb6faf6fffffff7fef7ffffffb7fff7fffff7afffffe",
  "efbfeffffff77g17/3bfff3fbfff7ffb7g15/bbfffffbff73bf7g11/7ffbfffffffbfff7ff777fff7g21/e",
  "fef666fffffffffb3g10/77g17/bfefff3fbff7f7f7fb26a6g20/effef6fef7fffffff6f6f6fffffff776f",
  "eff77f7fffffff333ff3222ee2bfffbbg12/bb3g15/bbfeeafbffbg19/7fff7fbeffef76fff2ffffffffef",
  "efeeeeeeffffffbfbbfbefeeeffffbbbg12/bbbbg15/bffbbfffffffbffbbbffffbbabfefffffffbefffff",
  "bffbbfffffff76ff7ef6fffffffff777ff727fef7g18/afbaff7g11/776ef7fffeg22/eff7eg10/7g12/66",
  "g10/bbfbfffa7eff3ffbg14/abebfffffffff37fff366affffffffe3feffbfebffff7g27/"]

/-- Packed bitset 3 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask3 : Nat := sunMask% [
  "776fffe77g21/bg17/af2fffffffff7f3fff77effffbffffa3ffffff6ffff33fff6fffffafffff776fffff",
  "ffff77ffff766eefffffff777fff766fef37fbbg14/b6aff3fffff73ffff32faafff7eeff7ffffbffbffb3",
  "3ffffeeffffeffff7f2bbfffffff7f6ff7effffeg12/676ff637g16/ef6fff73ffffff3fff3f6ff6f77fff",
  "a3ffffff6ffff77ff66feff7ffffff63fff7g13/eefeeg13/aaffaffffbg19/bbffbbffbffffffbbbfbfea",
  "fbfffffffebg13/efeffeg14/7ffef76g10/3fffffffffeff7fbg26/7fff7ff6fa6fffff6fbbfeffbffbff",
  "b2ff7f7eg10/72ff6fffffff777feg13/333ff7babeag32/3ff7fbafafff37ffff7fe67bffff7f2ff3g14/",
  "abbbg146/bfffbff2fa7ffff3bg13/bg11/77ffffafebffffffff3fe6fffeffaf23f22feefffffffefffff",
  "26g54/bfffff3fffb3ffffff77ff33ffff3ff7ff33bffffbffffff7fff77bfffff7ffff3g10/e7fffe6eff",
  "fffffffbg26/effafffffbbg10/bfbfffe6g17/226ffff7efffff6fff22g132/7f7g57/bffbfbfbffffb3f",
  "fffbf7ffff77fff7g11/7bfbfbg132/7f7f7g14/33fb7ffffbg15/7fffffffff733f7f777f77f37f3fb3ff",
  "37ff7g13/77bbffff773f3g25/b3bfffffffffbfffbg19/bbg10/bbffbffffffff7ff7fffffffbbbfff7g1",
  "1/7fbf7g25/bfbfffefefffbffbbg31/bbffffffffbfabg10/bebfffeeefffefffefeaabg26/33fbf73bbf",
  "bg25/77fff7ffffff33fb33f3fffffffff7bffbf3bbff337fff7ffbg35/bfffbbbfffbg37/bg21/afbfffa",
  "ffffffefffffeg11/7fefff7g17/6f6ff63g19/2fff7ffbffff7g11/7ffffffff3fffff2bfbff26ffff6af",
  "fffffffbfbffffff777ff7767e6fffffff337bffffffffbffbbg13/bffaff33fbf7fbffffbafaaff77f3g2",
  "5/bfffef767ff7g13/efeeffffffffbbfffbbg22/abfefffbfffffbbg13/efffffefffffffbfbfffffffff",
  "efffffeabfffffffff777ff7777f7fffffff777ffff73ff3bffbbbg13/bg15/bf37b3ffbffbfb3fff3ffff",
  "f3fbbfffffffffbfffff777f77ffffffffeg21/afefeaf7ff7g14/bffffbffffff37fffbbeffafbg10/bff",
  "ff2f7ff6fffefffefffeg14/7fff7g15/bffa6feg20/affffff7fbffffffffb6faf6fffffff7fef7ffffff",
  "b7fff7fffff7afffffeefbfeffffff77g17/3bfff3fbfff77fb7g15/bbfffffbff73bf7g11/7ffbff7ffff",
  "bfff7ff777fff7g21/efef666fffffffff33g10/77g17/bfefff3fbff7f7f7f326a6g20/effef6fef7ffff",
  "fff6f6f6fffffff776fe7f77f7fffffff333ff3222ee2bfffbbg12/bb3g15/bbfeeafbffbg19/7fff7fbef",
  "fef76fff2ffffffffefefeeeeeeffffffbfbbfbefeeeffffbbbg12/bbbbg15/bffbbfffffffbffbbbffffb",
  "babfefffffffbefffffbffbbfffffff76ff76f6fffffffff777ff727fef7g18/afbaff7g11/776ef7fffeg",
  "22/eff7effffff7fff7g12/66g10/bbfbfffa7eff3ffbg14/abebfffffffff37fff366affffffffe3feffb",
  "f6bffff7g27/"]

/-- Packed bitset 4 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask4 : Nat := sunMask% [
  "7fffffeg43/eg17/efffffffffefffffffeg40/6feg15/efffff7g19/eg17/efffffeg21/eg22/7g10/eg1",
  "2/67ffff7g19/effff7g12/effeffffffe7g11/7fff7ffefffffffff7ffff7g31/eeg49/efffffffffeg14",
  "/eg19/7ffff76g10/7fffffffffeff7g28/7ffffffffeeg10/efffffffff7ff7f7eg40/7ffff7g37/7ff7g",
  "24/7f7ff7g171/efe7g31/7g17/7g11/7ff77g16/77g60/7ffff7g11/7ffff7g19/7fff77ffffff7ffff7g",
  "15/e7eg39/eg23/e6g17/777ffff7ffffff7fff77g205/7g11/7ffff7g203/77ff7fffff77f7ff7ffffff7",
  "g16/7g11/7g26/7g59/7g16/7g11/7fff7g31/eg53/eg59/7ffff77g29/77fff7g10/77g11/7fffff7ffff",
  "f77fff7g168/eg20/eg38/eg11/eg25/efeeg58/eefffff7g31/7g18/effeg65/eg43/77g16/77g59/7fff",
  "7g24/7fff77g30/efeffeg31/7ffffffeffeg17/7f7g29/7g22/eefeg41/ef6fffffff7fef7fffffff7fff",
  "7g43/7g10/7g60/7ff777fff7g25/eeeg21/7g37/ef6g25/7fef7fffffff7fff7g31/eeeeeeg96/eeeeeeg",
  "109/7ffffefefffffffff7fffff67feg23/eff7g13/eefffffeg50/76g17/efeff7g19/eg10/7ffffffeeg",
  "16/eg33/"]

/-- Packed bitset 5 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask5 : Nat := sunMask% [
  "7f6fffef7g21/bg17/af2g17/efffffffffafffffff6fffff3fffeg13/7g10/7fffff77eeffffffff7ffff",
  "ffefeg20/bfefffffffffbfffffffeaffffeg15/bbfffffeg11/3fbfffffff7f6ffffffffeg12/676fffb7",
  "g18/6ffff7g12/effeff7fffa3g11/77ff7efeff7ffffff7bfff7g13/effeeg13/abffbg43/bffafbfffff",
  "fffbg13/eg19/7ffff76g10/3fffffffffeff7g28/7fff7ffffeefffffffbbfeffbfffffb3ff7f7eg22/77",
  "7g15/7ffff7bfbfbg32/3ff7ffffbg14/bffff7f3ff3g164/bfffbff2fa7g19/bg11/7ffffffffbfffffff",
  "f7fefffffffff73f33g16/37g54/bg21/bbffffbffffff7bffffbg10/77ffffff7ffff3g10/effffe6efff",
  "ffffffbg29/efffffbbg10/bfbfffe6g17/33effff7g10/33g132/7f7g69/b7g11/77g15/7g157/bg23/7f",
  "ffffffff7g13/7f3fbffff7g16/77ffffffff3f3g26/7g10/bg39/bffffffff7g10/bbffff7g11/7fff7g2",
  "5/bfffffefffffbg45/bfag13/bfffefeg11/bg152/bbbfffbg59/afbfffbg53/ebg19/ag32/bfffffag30",
  "/77fffff67fefffffffb7g10/bg24/7g14/eff77g33/777g99/bfbg16/bbfffffffff777g16/7ffffff3ff",
  "bg19/bg19/bbfffffbff3fffbfffffffbbg15/777f77g67/7g27/7f7g29/7g22/aefeg20/affffffffbg11",
  "/afefffffff7fef7ffffffb7fff7fffff7g37/7ffff7g66/7ff777fff7g21/efef666fffffffffb3g11/7g",
  "17/bg10/7fff7fffefeg25/6fef7fffffff7g11/776feff77f7fffffff37fff7262ee6bg19/3g45/7fff7f",
  "ffffff77fff7ffffffffefefeeeeeeffffffbffbfbffeefffffbfbg12/bbbg19/bbfffffffbfffbbffffbb",
  "bbg16/bffbbffffffff7fffef6fffffffff7fffff6ffeg20/afbeff7g13/eefffffeg50/66g10/bbffffff",
  "7effbffbg14/eg12/3fffffffag14/bffbffff7g27/"]

/-- Packed bitset 6 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask6 : Nat := sunMask% [
  "ffffffeg41/efag11/bfffffefffffffffefffffffeg42/eg41/eg23/eg16/bg17/bg20/eg12/efeg21/ef",
  "eg11/bfffffeffeffffffeg16/6ffefffffffffeffff7g32/affag28/bbg10/bbfffeafffffffffeg14/eg",
  "46/eg41/eg10/eg12/7g17/6g71/7g17/77fffff7ffff3g171/afa7g40/bg10/e7fffffffffbf22g16/26g",
  "65/7g16/7g23/77g11/7g11/7fffe7eg36/efffffffffbg12/bfffe6g17/26g12/efff22g392/bfb7g32/b",
  "f7fffff77ffffbffffff7g16/7fffffffffbf3g99/bg17/bg33/efeg49/bfeg13/bg15/efbg35/bfbg30/7",
  "g10/33g11/7g11/3ffff7g48/bg59/bfffffbg12/eg37/eff6g20/ag32/3fffff2ffbff2fffff6g27/eeg5",
  "9/efffff7g52/eeg37/effeg10/bg13/efffffeg25/eg16/7g59/bg10/bffffff3ffffffffbg19/77g30/e",
  "feffeg38/effeg17/7g54/effeg20/eg22/6fffffffffef7g24/effffeg32/bg67/77ffff7g25/efeg42/e",
  "g12/7fffef7g27/ef7g43/efaeeafffffbg14/bg19/eaffffbg36/ag132/efeg15/effeg20/efbeg23/eg7",
  "1/eg22/eg35/eg33/"]

/-- Packed bitset 7 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask7 : Nat := sunMask% [
  "f7ffffe7g40/afbg11/bfffffeffffbffffabffffffeffff3bfffeg24/7fffffffeg20/bg18/bfeffbffff",
  "ffbffffb3fffffffeffffffffbffbfffbbg17/bbg14/effffeg12/e7eff6bg24/3ffffffbfffbffffff7ff",
  "ffa3ffffffeffff7fff6efeg10/bfff7g31/abffag24/bfffbbffbfffffffbbfbffafbffffffffbg13/eg2",
  "5/6g10/bfffffffffeff7g32/7ff6ffefffffffbbfefffffffff2ff7ffeg14/7ffffffff7ffeg13/b3bff7",
  "g37/bff7fbag21/7f2ff3g14/bbbbg146/bfffbffafa7ffff3g14/bg11/7fffffaffbffffffff3fe6fffff",
  "fff2bf22feeg13/37g73/7fff7ffff7fffff77g17/7g11/7g11/7fffe7eg39/efffffbbg12/bfffe6g17/2",
  "6g16/37g192/bffffffbffffb3g11/7g17/bg140/7g15/bff7g32/bf7fffff77ffffbfbfffb7g17/7fffff",
  "fffbf3g26/7g10/bg23/bbg11/bg11/7ff7ffffffffbbg17/bf7g25/bfbfffefffffffffbg41/bfeg12/eb",
  "fffeeeg10/bbg27/bbfbf7ffffbg26/7fff7fffffff3ff3g12/7fffffffbff33g47/bfbfffbg59/afbfffb",
  "g50/eff6bg19/bg32/3fffff2ffbff2g15/bfbg13/6feeffffffff7fbg12/bg22/bf7fffffffeffaff7ffb",
  "g50/effeg14/bg29/bfffffbg14/efffffefffffffffbg16/bbg10/7fff7g13/7fffff7bffbg19/bg17/3f",
  "f3fffffbfb3fff3fffffffbbg19/77g67/7ffffffeffeg17/7f7g29/7fff7g18/aefeg20/effffff7g10/b",
  "efff6fffffff7fef7g27/bg27/7g14/7g56/7ff7g32/6efffffffffb3g11/7g17/bfffff3fbffffff7ff6e",
  "f7g20/effffefeg25/eff7g10/b3bfffa2aee6bfffbbg12/bbbg15/bbffeafbg39/3g131/7eg16/7affef7",
  "g18/afbeg23/eg22/eff7g11/7g13/6g10/bbfffffffeffbg17/bbg11/3ffffb6g11/3feffbffbg32/"]

/-- Packed bitset 8 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask8 : Nat := sunMask% [
  "7f6fffef6g24/bbg13/af2fffffffffafab3f7fef6fffffbfafff7fbf6fffbf2fff2f2fffaffbag13/776f",
  "ffff6fefffffff777fff77efefbfbfbg13/bb6faf3fffffb3afbf33ffafff7fffffffffb36fff3b2fafb32",
  "g21/7f6fffe77ff6ffffff7f7ff767eff6b7ff3g15/6f6f77ffbfffaf7e737f37f77f7fa3ff3fbbefff776",
  "f66a32fffabffag16/effffffeeg13/abaeaffbfbg19/beffaabbbfbafbbbbbfbffafbfffffbafafafeffe",
  "ebafffebefaag14/7eee7e7fff7ffffffffbefbffafebb7bffbg18/66feefefef7f36bf63ffff7fbbfef3b",
  "2eefff2af7f22fff3g18/777fefe7fe67ffffff323ef72ffea7g30/affb3fbafag14/b27ff772ff3g163/b",
  "afafbfaafaebfbbbbg12/bbffaffefefaffefffbaaaaffbffbffffeefffffffbaafaebbbfffbbfaag13/77",
  "7ff7g18/77fff3g18/bf7f3g13/777fb3f7ffbfffff77b77ff3ffffffb77ff3bfffbg14/7fee7fffe66fff",
  "fffbffafbg27/effa7fabfffffffb7fa23f7fe6g13/bfff26effff7fffaag23/efffffffbfbffbffffffbf",
  "bfbbg12/efeeefaeffeeababfefbbbfffffffffbfffafeeefebbffbfaafffaaefaag21/7g15/73ffbg28/b",
  "bbffffffbfbbbbfbffffb3ffbff7fffff77fffb33g39/bfbfff3fffbbg18/bfff3f3fffbfffffff3fbf3bf",
  "fff7fbfffbbbffffbffffffbfbffbbfffbg17/e7effe6g17/e6g30/affffa7fff66ffffafbfff33fffef2g",
  "11/2affeg33/7g10/bfbbbg17/7f3ffbbfffffff77ff7g14/7ffffbbbfff33fffffbg22/efffeg13/effff",
  "fbfbfbg27/afbffeefefffffbfabffefbaffffbeafffaaaffffaffag31/33bbf7g24/bfffbf77fff7fbbbb",
  "b33bb3ffffffff7fff7ffffff3bff3733fff3fffbbg18/7eg12/bfff3abfff2g18/abg10/bbfffabffff2g",
  "11/7fbfff2fbfff6fbfff3abg16/7feff7fffffeffffff3ffff32feff6bffffbg14/2fff6fffffffeffeff",
  "ffffff7fffaffff3fffff27feff6ffffffag17/777ffff77feeffffff363fff76fff6bfbfbbg12/bf3feff",
  "6fff2ffbffa363fa2f77fbg12/e76ffe6ffffffbfffag13/777ffff77f7ffffffff7fff333ffb7ffbg21/3",
  "fffb7f7g11/7ff7ff7ff77f37ff3bfbffff33ff3g36/b73bfff3bbf3bfbbbbg12/bbff3ffffffff7ff7f33",
  "bb3bffffbfb3ff3bfffffffbbfffffffffbffbbg15/6fe7g14/7fffefeffeffff7g17/efe6fff6f7fffffe",
  "effef77f7fe7ff66f6fff6f6efffe66ffeg21/eeg19/aefabg19/afffeff6faafbffb3fbefa26f7ff3ff7f",
  "ea6ffffffb7ff7faefff6affag14/77eeg15/7feff6ffeefffff7g13/efeeefeffeefe7ef7g13/efff6fff",
  "eeff77ff6f67g22/776feff76fffffffff32befffffffff7g17/bff2fffffffafaf3fff6e6ffbffaffffff",
  "ff26fffffffff66ffffeafag14/776ee7f77f7fffffff333ef322aee6bfffbbg12/ebafag13/bfbeeaf37f",
  "ffe7feeg13/3ffffbbefeag15/eeefefeeeeffffffbfbbfbefeeefffbbbbg12/bbbfbfffffffabfbfffaaa",
  "aaffffaffbffaabafffbbaafefffffffbafbag13/7f7fffff7fffffffff7f7fff3fbbfffffbg14/bf3fff7",
  "fffffffbbff3f3g29/3fffbffbg20/e7fffeffffffbbfffbfffafabffbfbg12/abg10/a7fbfb367afef7fe",
  "ffebfeffbffafaf67ffe2ffffag18/"]

/-- Packed bitset 9 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask9 : Nat := sunMask% [
  "7f6fffef7g24/bg14/af2fffffffffeffbffffefffffffffafffffff6fffff3fff2fbfffag19/6fffff7fe",
  "ffffffff7fffff7efeg20/b6g10/bffffffffafff7g11/effffbbfbff7eg21/7f6ffffffffeg12/67efffb",
  "7g18/6fff77fffffffffefffffff77fffa3g10/777ff7a3afffbbg26/eeg13/abffag43/bffafbfffffbff",
  "bffffffffbefffeffffeg16/efff7g20/efb7g32/7fffffefffff7fbbfeffb7fefff3ffff32g22/7f7g15/",
  "77fff73fffb7g34/7ffffbg14/b7fff773ffbg164/bfffbffafaffffffbg13/bfffffffffbg10/bg10/eg1",
  "0/bfbffbbffffbfeeg61/bf7g19/bbffffbffffff7bf7ffbg11/bbg26/e7effffffbffbg29/effbffbbg10",
  "/bfbfffe7g28/eg142/7g62/bfffffff7fffff7fffff77ffff7g151/e7g18/6g30/effffafffffeffffbfb",
  "ffff3g17/2bg36/7g10/bg23/bg35/bbffff73g46/efffffbg45/bfag11/bfbfffafefffffffeg139/eg12",
  "/bfffbbbfffbg35/afffffag17/afbfffffbffffebg16/7feg21/6ffff6g20/efff7g10/eg17/7fffff67f",
  "fff7ffffffeg17/7f7ffff77fffffffffb7g10/bg28/bfffffbffffbff77fbg25/bg107/bfbffffbbg39/b",
  "7fbffffbff3bffbfbg13/bg19/bbfffffbfb3fffbfffffffbbfffffffffbg78/7g11/77g14/7f7g31/eg20",
  "/aefebg19/affffffffbbffffb7ffffabefffffff7fef7ffffffb7ffffbfffffaffeg33/7ffff7g36/7ff7",
  "g25/77ffff77g22/7f6feff77fffffffff33g11/7g17/bg14/7fffeeefffffeg19/66g24/6feff77f7ffff",
  "ffff7fff7f6fee6g20/ag19/eff77g28/efeeg15/eeefffeeeeg14/eeeffffbfbg12/bbbfffffffffebfff",
  "fffffbbfffffffbfffbbffffbbbbfffffffffbeg16/7f7fffff7fffffffff7fffff3g23/bfffff7fffffff",
  "fbg34/bg27/e7fffeffffffbbfffffffefabffbfbg12/eg12/7fbfbfffafeffffffebfeffbffafaf7ffffa",
  "ffffag18/"]

/-- Packed bitset 10 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask10 : Nat := sunMask% [
  "7fffffeg41/ag11/bffbg14/afffffbfffffbfffff2g23/7g17/77fffff7g22/bbg11/3g22/bfffff7g40/",
  "eg18/b7g23/7g17/7ffffe3g11/7ffffa3ffffbbg19/efffffffeg13/bfffbg25/efffebbfffbfffffffbf",
  "fffbfffffbffaffffffffbafffeg24/e7g22/b7g23/6g28/b7fffff3ffff22g22/7g17/33fff7g60/b7fff",
  "773g167/afefbg11/bg19/efefag13/bfffffffeg15/bfffffbfeg39/7fff3g18/bg24/7fffffffff7b7ff",
  "f3g11/bbg20/efffffff7ffffffbffag29/effag20/eg14/bfffffeffff7fffag32/bffffbffffffbffffb",
  "g24/bbfbg15/bfffbffffffbbg10/bffbg87/bfffff3fffff7fffff7fffff3g40/bfffffbffffbg24/3g28",
  "/bg12/bffffbg47/7g30/bffffbg12/bffff3g17/2g37/7g10/bg23/3g35/bbffff33g52/bg47/bg11/bff",
  "fffbg149/eg12/bffffbbfffbg30/bffffbg23/afbfffffbfffbabg16/7g10/effffff7ffff7fffff7g53/",
  "7fffff67g174/bg64/bffffffbg197/7fff7f7g11/7g15/7f7g52/bg23/affffffefeffbg12/7fffff7fef",
  "7g12/aefffeaffeg33/7g41/7g29/7ffff77g22/7ffffff7g10/32fefffffffff7g17/bg10/bg24/7g10/6",
  "6g43/efbg77/bfffeg25/eg36/bbg10/bbg17/bfffbbffffbbbg10/bbg16/7g17/7fffffbg23/bfffff7ff",
  "ffffffbg63/7fffeg17/bbffbfbg25/7fbfbfffffff7fefffbfefffffafaf7ffff3ffffag18/"]

/-- Packed bitset 11 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask11 : Nat := sunMask% [
  "ffffffef7g39/af3fffffffffbfbfffffefffffffffafffffff6fffff2fffafbfffag18/7ffffffeg10/7f",
  "ffff7eg21/bbffffbfffffb3ffffb3g16/bfffffbfafffb3ag32/effffffff7ff7f7effeb7g18/7ffff7ff",
  "ffffbfffff7ff7f77fffb3ffffffefffff6fffb3ag31/eg14/abffag24/bfffbbbfbfbffbffbbfbffafbff",
  "ffffffafeffffffbffffefefeg20/eg21/eff7g23/7ffffffff7ff6ffefffff7fbg15/7faag23/7ffeg13/",
  "b33ff7bfffbg35/3fbag16/bffff7ffff3g164/bfffbffafafffffbg14/bg17/affbg10/eeg11/effbffff",
  "fbfeeg38/7g41/77ff7g10/77g13/7fff7g22/e7fffefeg39/effbffbbg12/bfffeeg17/ag10/eeg141/7g",
  "57/bffffffbffffb3g12/7fffb3g152/7g18/eg30/bffffbffff76ffffbfbfffb3g17/2affeg33/7g10/bf",
  "ffbg19/bg12/7g22/bfbffff3g46/efffffbg45/bfefffefffffffbfafffaaefffffffeg31/bbfbf7g31/7",
  "fff7fbbfbbb3ff3g12/7ffffffbfff3fb3fff3g23/7eg12/bffffabfffag35/bbg16/7fffff2fffffffbff",
  "f3eg43/effebg19/3g23/7fffaffff3fffff2ffefffffffffag18/7ffffff7feffffffff77g34/7fff7fff",
  "ffffeffeff77g31/eg38/bffbg29/bg31/bfbffffbg147/7g53/7f7ffffffeffef77g14/6ffefffe7eg25/",
  "eg19/aefebg19/affffff7ffbfbfff3fbeff26fffffff7fea7g17/7affeg33/7ffffefffefffff7g13/eff",
  "eg30/efffeeffffff6fe7g30/6fffffffffb3g11/7g17/bg10/bfff3fff6f7g25/e6g23/7ffefff7f7ffff",
  "fffb73ff3a6aeeebfffbbg34/eaf77fffe7feeg13/bffffbbefeg265/eg15/efabffffbg12/bbg11/7fffb",
  "b67ffefffffffbfeffbffafeff7fffbffffag18/"]

/-- Packed bitset 12 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask12 : Nat := sunMask% [
  "ffffffeg41/bg11/bfffff7g11/ag11/bfffff2g41/77fffff7g22/bbg11/3ffff77g16/bfffff3fffffb3",
  "g28/effffeg11/7f7ffffb7g23/7g11/7fff7f7ffffe3g16/a3ffffabg41/bfbfbg24/befffabbg11/bfff",
  "fbfffffbafafaffffffbafffeg24/eg24/7g23/eg11/6g10/bfffffbag10/2ag28/effef7ffffff73fff7b",
  "g38/bfffeg16/bffff77g168/afafbg25/bfffffefefag13/bfffffffeg15/bfffffbfag137/ef7g15/afb",
  "g27/effaffafffffffff7fff7f7feg14/bg14/ag159/3g31/bg15/bfffff3fffff7g11/3g147/7g54/bfff",
  "ff7ffff6ffffffbffff3fffefag11/2effeg33/7g10/bg23/3g11/77g17/7ffffbfffff33g28/eg23/bg47",
  "/abffffbaffffbfffffaafffffbg141/7eg12/bffffbbfffbg41/7g11/7fbfff2fffffffbfff3ag35/7fff",
  "f7g54/eg10/67g48/7fffff7g29/7g11/7fff7f7g70/bbg35/7g11/7fffff7fffff3ffffbffffff3g147/7",
  "g48/effff7f7fffffffffef7ffffeffff7f7fff6ffffffeffffeg42/bffbg20/bffffff6feffbffbfffeff",
  "fef7fffff7fef6g12/affffeaffeg35/eg29/effeffeg20/effffffffeffffffff6g42/bg29/bg10/bg24/",
  "ag10/eeffffeafag32/7bfefbb3g47/3ffffe7feg14/3ffffbbefeg281/bfbbffffbg12/bbg10/b7fbfff7",
  "fffef7fefffbfeffbffafeffffff3ffffag18/"]

/-- Packed bitset 13 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask13 : Nat := sunMask% [
  "4ffcf4cff4f49bf9f9ffffff92f4f80ff4f802f0f28af9f80af1f002f2f21ff1ff47f6f602f0f083f0fa0b",
  "f0f206f0ff0ff1f0g12/13f1ff4ff4f6d7f4f49bfdf903f4ff93f4f827f6f803f4f2ffffff23f6ff03f6f3",
  "f3f5ff47f4f503f4f483f5f227fef247f4f423f7f223fff2ffffff13f5f1dff5fde7f6feb3f3fbc6f4fc82",
  "f4f886fff8f2f0fa8ef8f9c6f1f897f3fff3f1ffd7f5fdc6fcffc3f0faffffff82f0fc82f3ff82f9f8ffff",
  "fff3f1f9effefeeffefebbfbfbaafafafafefaffffffaafafaffffffbbfbfbaafafafbfbffeefefeaafbfa",
  "abfafaaffafaaafafaeafbfag12/bbfbfbfff6f6e7f6f413f7f1f2f2f0ffffff86f2f802f3f29afaf8ffff",
  "ff42f2f213f3fff6f7fff3f3f1f3f2f28bfafcf2f3f002f3f002f2f0ffffff33f3f34ffff4c7f4f79ff9fd",
  "13f1f5g12/02f1f68afcff8af8fc02f2f617f1ffe6f4f4f3f1f7ffffff13f4f442f0f402fff402f0ffffff",
  "ff13f1f5dffdfddff5f55ff5f51ff5f19ff5f11ff1fb1ff1f39ff9f93ff7f7fff7f75ff5ff5ff5f55ff1f1",
  "9ff1f3fff1ff5ffff11ff1f1fff1f1ffffff5ff1f1fffffffffefefbfbfbfafafafefefefffafafafafafa",
  "fafbfefffefafafafffffffefefefbfbfbfffefefffffffefafafbfbfffafafafffffffbfbfb4ffff6c7f5",
  "f693f1f107fff083f5f00ff1f803f3f28bf9f817f1f213f3ff13f5ff47f5f403f1f083f1f203f1f0ffffff",
  "03f9f083f1ffffffff13f1f1cff4f4f7f5f5ffffff82f4f882f4f0a6f6fac6f4f68afcf8f3f4f08af7f293",
  "ffffc6f4f5a2f6f283f4f283f4f08af4ffcff5f1f2f4f0ffffffb3f7f3ffffffdffffd9bf9f98afff88afc",
  "f88ef8f88af8fa9afcfa9bf9f9cefffe9bf9ffcefefccefcffabfafaffffff9af8f8ffffff8af8f8ffffff",
  "9bf9f9fffffffffdfdfbf9f9fbf9f9fbfdf9fffdfdfbfffbfbf9fdfbf9f9fbfbfbfffffffffdfdfbf9f9fb",
  "f9fffffffdfbf9fbfbfffdg13/bf9f94ff4f4cff5f43ff3f30ff0f08ff4f00ff0f80ff0f28ffaf80ff0f02",
  "ff2f25ff5ff5ff4f64ff0f0cff8fafff0f00ffff28ff1f0g12/1ff1f16ff5f6cff4ff1ff9f7ffffff8ff4f",
  "28ff8fa0ff0f68ff8fa0ff0f20ffff21ff1ff4ff4f68ff8fa8ff4f20ff0f20ff0f2fff1f20ff0f2ffffff1",
  "ff1f34ff4f4cffefffff1f1f3f0f08afcf806fff802f8f3ffffff42f0f002f3f317f1ff5ff4f4ffffff8bf",
  "8fa47f6f402f0f012f9f0faf8f8fffffff3f1f1fff5f5cffcfff3f1f98bfaf8c3f4f027f0fcfbf2f2cffcf",
  "cffffff43f2f353f1ff57f6f42bf0f1a3f0f29bf8f803f4f08bf9fff3f8f0ffffff33f3f35ff5f5cffcfd5",
  "7f5f502f0ff82f4ff46f4f913f0f38bf8f902f0f102f6f79bf9ff46f4f502f0f183f8f303fff10af0f102f",
  "1fdg12/13f3f1cffffccffffc93fff9f2fff882fff88efff8a6fffafffff8c6ffffb3fffb93ffffc6fffc8",
  "2fff8c7fffea3fff8fafff882fff882fff8ffffffb3fffb6ff6f6cff4fcffffff4ff4f6cff4f44ffcfc4ff",
  "4f6cffcfc6ff4f4ffffff5ff5ff4ff6f64ff4f5cff5f65ff4f64ff4f4ffffff5ffff5ffffff5ff5f55ff5f",
  "dd7f7f7fffffff3f5f1d7f7f517fdf9ffffffbbfdf933f5f5fbffff53f5ff77f7f753f5f193f7f357f5f55",
  "bf5f11ff5f113f5f1ffffff13f5f1dff5ffd7f5ff97f1ffb3fffffff7ff97f1ff93f1fffffffffbf1ff93f",
  "3ffd7f5fff7f5ffd3f3ff93f3ff93f1ff97f1ff93fffff3f1ffffffffb3f3ffffffffeffcfc1ff1f102f2f",
  "082fcf0a6f0f822f0f29af8f88af8f802f2ff53ffff57fdf526f2f283f0f213f1f1g12/02f0f3ffffff33f",
  "fffcffff6c7f5f69bf9ffcef1f282f5f286f9fac6fff69ff9fe82f1f282f3f393f5ffc6f5f682f9f2a3f1f",
  "fa7f1f2c2f5f2faf9fa93f1f3ffffff9bf9fbg12/53f1f1ffffff82f4f00ff0f806f0f2ffffff22f2f312f",
  "2f293f1ffcefcfd42fff4c3f0f22ff2f202g10/12f4f0ffffff13f1f1fffff4ffffff13fff142f4f0bff4f",
  "006f4f8ffffffcafcf8f2f4f08bfefaf3f5ff66f6ff22f6f283f4ff07f4f0f2f4f083f7f042f4f1ffffff5",
  "7f7f54ffffcc7f6f613fff302f2f282fff147f6fc9bfbffffffff1bf3f1ffffff13f3ff46f6f48afafafff",
  "fff03f2f0ffffff46fff442f2f0fffffffff7f56ffffcc7fcff13f1f902f0f882f4f806f8f8f3f5fb9afcf",
  "842fff802f2fa77f7ff57f5ff12f0f883f0faf3f0f8faf8fc02f1f826f2ffffffff13f1f9cffff4d7fff49",
  "3fff9fffffff6fff4c6fffc82fffa8afff882fff093fff393ffffc6fff6a2fff293fff293fff882fff093f",
  "ff193g10/93fff16ff4ffcff4ff1ff1ff0ff0ffaffffffff0ff4ff4ff8ff8ff0ff0ff0ff2ff9ff1ff4ff4f",
  "f0ff0ff8fffff0ff0ff4ff4ff0ff1ff4ffcffffffff9ff1g14/1ff9f10af0f08ff4f006f0f806f1f28af8f",
  "802f1f012fff217f1ff47f4f446f4f48bf0faffffff82fff002f1f006f0f0fffffff3f1ff"]

/-- Packed bitset 14 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask14 : Nat := sunMask% [
  "4ff4f4cff4f49bf9f9ffffff82f4f007f0f802f0f28af9f802f1f002f2f21ff1ff47f4f402f0f083f0f203",
  "f0f002f0ff0ff1f0g12/13f1ff4ff4f4c7f4f49bfdf903f4ff83f4f007f4f803f4f2ffffff23f6ff03f6f3",
  "f3f5ff47f4f503f4f083f5f223f6f247f4f423f7f223fff2ffffff13f5f1dff5fde7f6feb3f3fbc6f4fc82",
  "f4f886fff8f2f0fa8af8f982f1f893f3fff3f1ffd7f5fdc6f4ff83f0faffffff82f0f882f1ff82f1f8ffff",
  "fff3f1f9effefeeffefebbfbfbaafafafafefaffffffaafafaffffffbbfbfbaafafafbfbffeefefeaafbfa",
  "abfafaaffafaaafafaaafbfag12/bbfbfbfff6f4c7f6f413f3f1f2f2f0ffffff06f2f802f3f28afaf8ffff",
  "ff02f2f213f3fff6f7fff3f3f1f3f2f28bfaf8f2f3f002f3f002f2f0ffffff33f3f34ffff4c7f4f59bf9fd",
  "13f1f5g12/02f1f68af8ff8af8fc02f2f613f1ff46f4f4f3f1f5ffffff13f0f402f0f402fff402f0ffffff",
  "ff13f1f5dffdfddff5f55ff5f51ff1f19ff5f11ff1f91ff1f39ff9f93ff3f3fff7f75ff5ff5ff5f51ff1f1",
  "9ff1f3fff1ff1ffff11ff1f1fff1f1ffffff1ff1f1fffffffffefefbfbfbfafafafafefafffafafafafafa",
  "fafbfefffefafafafffffffefefefbfbfbfffefefffffffafafafbfbfbfafafafffffffbfbfb4ff5f4c7f5",
  "f413f1f103fff083f5f007f1f803f1f28bf9f803f1f013f3ff13f1ff47f5f403f1f083f1f203f1f0ffffff",
  "03f1f003f1ffffffff13f1f1cff4f4f7f5f5ffffff82f4f082f4f0a6f6fac6f4f68afcf8f3f4f082f7f293",
  "ffffc6f4f5a2f6f283f4f283f4f082f4ff8ff5f1f2f4f0ffffffb3f7f3ffffffdffffd9bf9f98afff88afc",
  "f88ef8f88af8fa8af8f89bf9f9cefffe9bf9ffcefcfccefcffabfafaffffff9af8f8ffffff8af8f8ffffff",
  "9bf9f9fffffffffdfdfbf9f9fbf9f9fbfdf9fffdfdfbfffbfbf9f9fbf9f9fbfbfbfffffffffdfdfbf9f9fb",
  "f9fffffffdfbf9f9fbfff9g13/bf9f94ff4f4cff5f43ff3f30ff0f08ff4f00ff0f80ff0f28ff8f80ff0f02",
  "ff2f25ff5ff5ff4f40ff0f08ff8fafff0f00ffff00ff1f0g12/1ff1f14ff5f6cff4ff1ff1f3ffffff8ff4f",
  "28ff8fa0ff0f28ff8fa0ff0f20ffff21ff1ff4ff4f68ff8fa8ff0f20ff0f20ff0f2fff1f20ff0f2ffffff1",
  "ff1f34ff4f4cffcfffff1f1f3f0f08afcf806fff802f0f3ffffff02f0f002f3f313f1ff5ff4f4ffffff8bf",
  "8fa47f4f402f0f012f1f0faf8f8fffffff3f1f1fff5f5cffcfff3f1f18bf8f883f4f007f0f8f3f2f2cffcf",
  "cffffff03f2f313f1ff57f4f403f0f183f0f29bf8f803f0f08bf9fff3f0f0ffffff33f3f35ff5f5cffcfd5",
  "7f5f502f0ff82f4ff06f0f903f0f38bf8f902f0f102f2f39bf9ff46f4f502f0f183f0f303fff102f0f102f",
  "1f1g12/13f1f1cffffccffffc93fff9f2fff882fff886fff882fffafffff8c6ffffb3fffb93ffffc6fffc8",
  "2fff8c7fffe83fff8f2fff882fff882fff8ffffffb3fffb6ff6f6cff4f4ffffff4ff4f4cff4f44ff4fc4ff",
  "4f6cffcfc4ff4f4ffffff5ff5ff4ff4f44ff4f5cff5f65ff4f44ff4f4ffffff5ffff5ffffff5ff5f55ff5f",
  "5d7f5f5fffffff3f5f1d7f5f517f5f9ffffff9bfdf913f5f1fbffff13f5ff77f7f713f5f193f5f357f5f51",
  "3f5f11ff5f113f5f1ffffff13f5f1dff5ffd7f5ff93f1ffb3fffff7f7ff97f1ff93f1fffffffff3f1ff93f",
  "3ffd7f5fff7f5ff93f1ff93f1ff93f1ff93f1ff93fffff3f1ffffffffb3f3ffffffffcffcfc1ff1f102f0f",
  "082f4f006f0f802f0f28af8f88af8f802f2ff13ffff57f5f522f2f283f0f213f1f1g12/02f0f1ffffff33f",
  "fffcffff6c7f5f693f1ff82f1f282f5f286f1fac6fff68ff9fa82f1f282f3f393f1ffc6f5f682f1f283f1f",
  "f83f1f282f1f2faf9fa93f1f3ffffff9bf9fbg12/13f1f1ffffff82f4f00ff0f802f0f2ffffff22f2f302f",
  "2f213f1ffcefcfd02fff083f0f22ff2f202g10/12f0f0ffffff13f1f1fffff4ffffff13fff102f4f08ff4f",
  "006f4f8ffffff8afcf8f2f4f08bfefaf3f5ff66f6ff22f6f283f4ff03f4f0f2f4f003f5f002f4f1ffffff5",
  "7f5f54ffff4c7f6f413fff102f2f082fff147f6fc9bfbfbffffff13f3f1ffffff13f3ff46f6f48afaf8fff",
  "fff03f2f0ffffff46fff402f2f0fffffff7f7f54ffffcc7f4ff13f1f902f0f882f4f806f0f8f3f1fb8af8f",
  "802fff802f2fa77f7ff57f5ff12f0f883f0faf3f0f8faf8f802f1f822f2ffffffff13f1f9cffff4c7fff49",
  "3fff1fffffff6fff4c6fffc82fff28afff882fff093fff393ffffc6fff4a2fff293fff293fff082fff093f",
  "ff193g10/93fff14ff4ffcff4ff1ff1ff0ff0ffaffffffff0ff4ff4ff8ff8ff0ff0ff0ff2ff1ff1ff4ff4f",
  "f0ff0ff8fffff0ff0ff4ff4ff0ff1ff4ff4ffffffff1ff1g14/1ff1f102f0f08ff4f006f0f802f1f28af8f",
  "802f1f002fff213f1ff47f4f446f4f483f0f2ffffff02fff002f1f002f0f0fffffff3f1ff"]

/-- Packed bitset 15 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask15 : Nat := sunMask% [
  "fffeffeffeg20/affeffeffeffbfffff3g11/bfffff7ffeffaffeffafffffbffeffafffff2g17/bg10/6ff",
  "fff6ffffff77ffffb7fffbfffffa7g11/3bg11/3ffff77fff733fff6b3fff7b7fff27fffff33fff2b3fff6",
  "ffffff33fff3ffffffe7fefeffffffeffefeffffffa6fffff3faffeefefffffffab7fbfffffbfff7ffffe7",
  "feffe3fefaffffffb2ffffa2ffffa2fbfefffffff3fffbfffefeeffffeg13/bfffbg24/aefffbfbfbfffef",
  "efeabfffaeffefeaffafaeeffffeafffag12/bbfffbfffff6e7fff6fffffff2fffaffffffa6fffaeaffffb",
  "afffbffffff6eg11/6fffff3fff3fffff2abfffff2ffff22fff222fff6ffffff33fff3fffff6e7feffffff",
  "ff73fff7g12/eafbffaag10/affafebffbfff6fef6g12/bffef663g22/bbg135/efffffffafafaffffffff",
  "fafafafbfffafafffffffffefefafffffffffefffbfffffffeg15/bfffffbfafeg135/efef7g10/e7fefaf",
  "fffffa7fefaeffeffeffefefffef2affff6f7fffff7fef7a7fef2a7fef2ffffffafffffeffff3f7fef6fff",
  "fffb7fff3g19/afffaffffffaefbfaeafaffbafefaffffffeefffebbfbg14/abfefaffffffbag10/aefafe",
  "ffffffbbg29/bfffbfffffffbfffffbfbfffbfffbfffbfbg13/bfffbfbg11/bfffffbg17/bfffbfffff7ff",
  "fff7ffffff7ffff3bffff3fffffbg12/3ffff33ffff3ffffff7ffff77ffff3fffffbfffffb3fffffbffff3",
  "g12/bffffbfffff6effeg14/bffff3ffffff6ffeffaffffag12/bfffff7ffff6affffaaffff2effef22g10",
  "/26ffef6ffffff3g10/7g13/7fff7ffffffa6fffb62faffffffff7ffef67ffbfbbffbff7ffefeffffffabf",
  "ffee7fff62affff33fff2fafafefffffff3fff3fffff7g23/7g31/7g10/7ffff7fffff7ffffff77g11/7g1",
  "5/7fffff7fffefffffffff2g11/efefbf7fefffbfafbbbfefbb6fef7fbfbfff6fefffffffff7fef7ffffff",
  "bfffffbag27/eeg12/bffffbbfffbeffffeg11/affffffbffffbbbg10/bffffbffffffaffffafbfffffbff",
  "fbabg10/bbfffffffff6effefeffffff6ffef6ffffffeffffeeffeffeffefeg24/effeffeffffffffef66g",
  "11/7ffff7ffffff7g132/7g11/7g10/bffffff3g16/bffffff7g11/3fffff7ffffb3ffffbfffffb3fffffb",
  "g10/b3g129/6e7g13/bf2fffffbeefbfae6fffffffffefbfffae6fbf3f3fffffefffee3fff2e3ffffeffbf",
  "2e2fffffafffaf3fbf7fffffffbg28/bbffffaffafaeefaffffffff7bfff3f6feffb3fbfffeffff63fff6e",
  "3fef2g18/3ffef6ffffff33fff3fffffeg12/6efef6fffff7eefefeg15/ef7effefeffffff7efeffeffefe",
  "efffffeffef6feffffeffffefefef7ffffff7g10/efffffeffffffeafafabffffbeffffefbfbffffffffbb",
  "fffbffffffbbfbfffffefeabfffafffffffbfffaffffffeefffeeafafeg17/ee7feffffffff6ffafab3fff",
  "feefafaf3ffffbffffbffffff37fffbf7g10/33fefee3fefff3fefeffffff32fffa26faffffffffb3fffbg",
  "264/bffff3befafafeffffbafafa3bfffa3ffffab7fbfff7fef677fef7bbfefafffffff6ffff3ffff23ffa",
  "f6fffffff3ffff"]

/-- Packed bitset 16 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask16 : Nat := sunMask% [
  "ffffffeg41/3g11/bfffff7fffffbfffffafffffbfffffbfffff2g17/bg23/77fffff7g22/7g12/7ffff77",
  "ffff77g16/7fffff77g16/7g11/effffeg30/eg29/efffffeg17/bfffffag16/bfffefeeffffeg13/bfffb",
  "g24/aefffbfbfffffefffeabg10/affafaffffffeafffag12/bbfffbffffffeg12/2fffbfffffff7fffbff",
  "fffffafffbffffff6eg11/6fffff3fffffffffbabg10/3ffffbg12/bbfffbffffffeffeffffffff73g22/e",
  "ag16/bffbfffeg16/bffeff7g23/bbg143/afafbfffffffffbfbfffffffafafffffffffefffag13/bfffff",
  "ffeg15/bfffffbfag137/eg17/eg20/effefffffeffaffffff7fffff7ffffe7feffa7g25/effffffffb7g3",
  "7/bfbfffffffbg16/bbfbg15/bfffbffffffbg11/bffbffffffffbbg29/bg17/bg13/bfbg13/bfffffbg17",
  "/bg17/bg129/eg23/bg17/eg12/bfffff7ffffeafffffbffffbeffefag11/a7ffeffffffff3g24/7g28/7f",
  "ffff7g11/7g18/7ffffbfffff33fffffffbfffffffff3g249/eeg12/bffffbbfffbg17/ag12/bbg10/bg16",
  "/afffffffbfffbag11/bbfffffffffefffefeffffff7ffeg20/eg29/effeffeffffffffeff7g11/7g11/7g",
  "179/bffffff7g11/7fffff7fffff3ffffbffffffbg17/3g129/eg41/effffffe7fffff7fffffffffee7fff",
  "fe7ffffeffffeg54/bbg29/6feffb3fbfffeffffe3fffff3fefag18/bffeffffffffb3g25/eg29/effeffe",
  "g20/efffffeffeffffffffeffffffffeffffffff7g24/bfbg38/bffbffffffffabg11/bg10/eeffffeafag",
  "19/eg12/7ffefbb7g21/bffffff37fffbf7g10/33ffffe3feg14/32fffa3efeffffffffb3g268/bffffbff",
  "fffbfffffffafefa3g12/7fffff7fffe77fefffbfeg14/3ffffag18/"]

/-- Packed bitset 17 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask17 : Nat := sunMask% [
  "ffffffeg41/7g17/7g29/6g34/effffff7g47/7fffff7ffffeg18/7ffffeg24/effefeffffffeffefeg18/",
  "effefffffffefffbfffffbffffffffeffeffeffefag12/efffffeg16/bfffefefffffeg17/bg25/efffbfb",
  "fffffefffeaffffafffffffffbfbffffffeefffag12/bbfffbg35/bfffffffbfffbffffff7g22/bfffffbf",
  "bg10/3ffffb3bg10/3bfffbfffffeeffeffffffff7bg22/ebg10/bffafebffbfffefffeg42/bg136/effff",
  "fffbfbg13/bfffffffffefffffffffefffag21/eg15/bg145/eg17/eg11/eg11/effffffffbg20/effbg26",
  "/effffffffbg24/bg15/bfffffffbfffbg12/bbfbg15/bfffbg30/bbg33/bg13/bfbfffffffbfffbfbg19/",
  "bg17/bg17/bg153/bg30/bfffff7fffffbffffbg23/b7ffeffffffff3g36/eg47/bg17/bfffffafeffffff",
  "fffbg76/7g66/ag11/efefbfffffffbfbfbbffefbbefefffbfbg33/eg27/eeg12/bg27/effffffbffffbfb",
  "g10/bg16/bfffffffbfffbag12/bfffffffffeeffeg11/efeg18/effefeg24/effeg26/7g11/7g210/bg10",
  "/bbfffffbg10/bbg129/eg17/eg23/eg23/eefffffeg65/bffffffffbfbg12/7ffffbffffffbbfbg15/bff",
  "fbg18/3g11/7bfffbg21/eg29/efffffeg14/effeffeg17/effffffefeffffffff7g10/eg12/eefefebfff",
  "fbg18/bffffbg17/eaffffefffffffbfffbg13/ag21/eeffeffffffff7ffafabg10/bg11/bffffff3ffffb",
  "g12/3ffffefffeg20/2ffaffffffffbg276/efeg11/efefffffe7ffffeg11/e7ffefffffefeg17/e7ffeg1",
  "4/"]

/-- Packed bitset 18 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask18 : Nat := sunMask% [
  "effffffff6g26/7ef6ffffffff7effff7efffffff7ff7ff6g17/7ffffffff7g20/7g13/ebbfffb6fffffbf",
  "fffbffffff2ffffbffffff7g17/efffff2ffffeabfffffffffbffffffbbfffag12/bbfffbffffffeffefeb",
  "ffbfbeffefeg15/bfbeffefffffffafffffffffbffffffffefffffeffafag18/effbg13/bfffefeffffffb",
  "bfbfbeffefefffffbg25/efffbfbffffeefefeaffffafffffffffbfbfffffffefffeg12/bbfffbg12/3bff",
  "fbg18/bbfffbfbfffbffffff7fffffbg16/bfffffbfbg10/3bfffbg12/3bfffbeffffeeffeffffffff7ff7",
  "g35/efeffffffeffefeg15/7g26/7g134/efefffffffffag11/bfffafffbfffefffefffffefffaffffffff",
  "fefefffffbg19/bg17/bfffbg123/eg17/effbg20/effffffffbfffffbffffffffeffbfffffbffeg23/eff",
  "ffffffbg48/bfffbg12/bbfbg14/bbfbfbg30/bbfffbg13/bg15/bg13/bfbfffffffbfffffbg21/bg15/bg",
  "17/bfffbg123/7fffffeff7g11/bffffbfffbff7ff2fffffag14/bff3ff7ff6ffbffffbfffeg19/bfff6ff",
  "ffffff3ffffbg135/7g23/7g14/7ff7fffff7ffffffff7g41/7ffffffff7ffffffff7ff7g17/7ff7ff7fff",
  "bfafb3ef6fb3ef6fffbfbff6effff3ffffbg19/eg22/effffeefffffbbfffbg18/aefffbfffffefeffffbf",
  "fffbfbg10/ag16/bfffffffafffaeg12/bffffeffffeeff6g11/6feg12/6fffffeffefefff7g14/6ffffee",
  "g14/7g26/7ff7g137/7g20/bg14/7ffbff7g11/7ffffffffbff3fffff3ffffffffbffffffffbg11/7g127/",
  "eeffffeg11/abffffbffffffeg10/ebg10/bbfffffeffffeafffffag10/bg24/bbg16/7bf3fbffffffbfff",
  "fffff7g14/7ef6fb3ff7fbbbf3g13/efbf2fafff3fbg15/6ffffffff7bf7fbfffffeffffff3bfffb6ffeff",
  "bffffbg19/ef6fffffffffbf7ffffffffaffffaabf7fffff7fbffffffbbf7fag12/7ff7ffeffffefffffff",
  "bffffeffefebffffbffffffbbfbffffffffbffffbffffffbbfbfffffefeaffffefffffffbfbfbg12/effag",
  "14/effffeeffeff3ff3fbfff2fabffffbg17/bffffffbffefefff7ff7ff7ffbffffafff2fafff3g11/7fee",
  "ff2ffffffffbff7fbg276/eeffffeffefe7ff7fe7ffffefffffffff6ff6ffffeeffeg15/efffefff6g14/"]

/-- Packed bitset 19 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask19 : Nat := sunMask% [
  "effffffff6g27/ef6ffffffff7g14/7g32/7g34/effffffeg17/eg29/efffffeffffeeg22/eg24/effefef",
  "fffffeffeg20/effefffffffeg24/effefeg18/eg20/efeffffffbffbg13/bg25/efffffbffffeeffffaff",
  "ffafffffffffbfbfffffffefffeg30/3g23/bbfffbfbfffbg12/bg16/bfffffbfbg10/3ffffbg18/effffe",
  "eg11/7ff7g44/eg20/7g161/eg11/bg15/afffbfffefffffffffeg41/bg145/eg17/effbg20/eg14/bg17/",
  "bffeg23/eg57/bg16/bbfbg15/bfbg67/bg13/bfbfffffffbg27/bg15/bg145/7ffffffff7g16/bffffff7",
  "g23/bff7ff7fffffbffffbg23/bfff7g149/7g23/7g23/7g59/7ffffffff7ff7g20/7ff7ffffffff3ffffb",
  "7ef6fffbfbg33/eg22/effffeeg29/affffbfffffeg13/bg10/bg16/bfffffffbfffbg18/effffffff6g11",
  "/6g14/6fffffeffeg26/eg263/bg148/eg17/ag12/eg10/eg24/efffffeg10/bg42/7ff3ffffffffbg23/7",
  "fffff7ff7ffbbf3g15/bf3fffff3g17/7g19/effffff7fffff6ffeg41/7ffffffffeffffeeg22/eg18/eff",
  "ffeg12/effffebffffbffffffbbfbffffffffbffffbg18/affffefffffffbfffbg15/bg14/effffefffeff",
  "7ff3fffff2fag23/bg15/7g13/efff2fefff3g11/7ffeff2g291/efffffffefefffffe7g17/7ffffefffeg",
  "15/efffefff6g14/"]

/-- Packed bitset 20 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask20 : Nat := sunMask% [
  "effffffff6g27/ef6g206/effefeffffffeg26/efffffffeg48/eg20/efeffffffbffbffeffefefffffbg2",
  "5/eg10/eg20/bfbfffffffefffeg30/3bg22/bbfffbfbfffbg37/bg10/7g23/effffeeg11/7ff7g44/eg20",
  "/7g173/bg23/efffffffffeg187/eg17/effbg20/eg59/eg57/bg89/bg15/bg13/bfbfffffffbg189/7fff",
  "ffeg35/eg59/7g149/7g23/7g83/7ffffffff7ff7g20/7ff7ffffffff3ffffb7ef7ffffffff7g30/eg22/e",
  "ffffeefffffbbg22/aefffbg47/bfffffffefffeg18/effffffff6g11/6g14/6fffffeffeg209/7g20/bg2",
  "0/7g47/bg145/eg11/bg23/ebg40/bg42/7bf3ffffffffbg23/7fffff7g32/3g17/7g19/effffff3bffff7",
  "ffeffbg74/7feg18/effffefffffffbffffeffffebffffbffffffbbfbffffffffbffffbg31/bfbfbg15/bg",
  "14/effffefffeff7ff3fffff2fafffffbg17/bg18/7g20/3g308/efffffeffefefffffe7g46/efff6g14/"]

/-- Packed bitset 21 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask21 : Nat := sunMask% [
  "2f0f38e2960232f2f0220f10f210f73ff33ffffff2f22220f3fa0ffffff9f3f110a2f0093399f232ff2fa2",
  "f10022ff083a0f02aa2624e64cf22222f02f1ff5ee4ff12acff02a4ff02a0ff9bfdffffffff52a4ff02b2f",
  "f03b8ff13bfff02afff02b4ff23a2ff9aa8ff1aafff82a0ff4ee4ff2eaaff22a0ff13f4851f30f4136d8f5",
  "f64f513608f13f595ffffff1b21845332a413308f1b3f95133f955774cf3322a613208f776fe693a0ff1b2",
  "0c43b22a6f3218cfefdfd9aa9cfdeeddf9aaff99aa88f9bfddbffffff9aa888ffffff9ab8989bbf9ddbbf9",
  "bbbbaafbfabaf9aa888ffffff9aa8f89aa8fa9fa8a8baaaaaffffff0a304f023f0f0fb0ff0fb00ff3f5fff",
  "fffff0238ff02322f82700f133f1ff23f0f06f00f2332ff56744f023f0f02f0ffffffff4e744f0a700f22f",
  "2232aa263222f2f2232f33b333g13/222233ffffff223a33333f33aaafebf3333f676667322a33222f3b22",
  "a2f32a626f7b3b33ffffff06f019ffb15ff2ac1f06a0f1ffffff13f511ffffff1fb51122f232fffffff3bf",
  "1122bf1822b23f23a2f612a0118aef980fa0f00fa050fff89802f0100af61fffffff022e1f8aaef9122e1f",
  "f3f711ffffffaaae980236308ff614133f11023f1002361f232633122610022f1002aff02a26722a261446",
  "665f77f777ffffffdf7d5f5775f5577d5g13/d775555777755ff555dfffdd577ff55ff75f7777775f7557d",
  "fffdd57f5f55f75755ff5f5577755ffffff0f6042022f8f0230f3f3200f13f517ffffff4e65462332f28ab",
  "88fffffff82aff302380ffffffff6f44622ff06fffffffa20422a222622232213ff110a61c813ff1f02a0f",
  "fffffff93ff11ffffff02204002f26002ff0f133f15022f9002300f2363221335910a2f0402aff02e22628",
  "a228002f200ffffff5b795f537f3fd7fdff13791f13fd1fffffff137d5f57ff7ff3793f937f9f1f7f9ff37",
  "95f337b3f13f93f177f1f13f9fffffffffb799f337b3g121/03ff01fb3060033e0f0f30f1f33f0g13/873f",
  "000f32a0ffffff133f514f3f048bb88f33b3339bb88803ff00f3b0f04b30c40b30882b300fffffff1b3151",
  "dfffdff331f1ffffff57f555ffffff1b31113333719bbf99ffffff133f11ffffff3373339bbfb99bbf9913",
  "b3f11f31d11f311113311142f4010a2f40022c0f2afcf16f644f1ffd11fffffff22401023728g12/122f00",
  "1f351f2326261a2400222f0002e4f00a24400a241002640fffffff5bb17113fd3f1bb1f513f13f9ffdb9ff",
  "ffff1bb1311fb73953b13513bf3173bf339bb9bff3b333ffffff13bf3113b9f1fbb171ffffff13f13103f2",
  "f10ff0f04ffcff03f2f30bf2ff13f5ffffffff07f0f083f2f0fffffff3fff10ffff013f9ff33f3f3f3f8f1",
  "03fff203fff22ff2f20bf0f003f2f00ff8031f71530f3c0f0ff0f3ff644f3ff733ffffff0f2ff32f32229f",
  "3113ffbf17ffffff0f304f2f7222ff20022f2f02ffffff0f30620ff2020f600ff6ff47fe644eff6c4ff665",
  "fff6e44ff7fd57ffffffff7557fefeeef77557f77f57feefcef67f6ffffffffeeccef66f46fffffffe64e6",
  "fee4cef6644e82f02ffaf26f823c0f8ab8ff92f00fb3f7f7ffffff833000827220a2320f937f1182ff0182",
  "f20fe7f666f2300082bf04f3bff58a30f08a3000ca300f02f02d1b3171ffffffc66ff50220ff93f591ffff",
  "ff062820f63f20ffffff133f11422f0002300f3322a2ffffff8a2f008aa8f80a2f403e22220228f04fff45",
  "ff6f446f6f6fffffff476fcff7ff55ffffff476f444fff6c4f7f44f77f55476fc4477f4f6f6f67576f5447",
  "6ffc47eff4cf6f44efefeef76f4587f001af2262a72e2f8f20f987300g13/c720008736218736809f3f118",
  "f2f02ffffffa72222f72c00ffffffa7a3f28f28428fa000g18/577d5ff664ff47744f5ff575ffffff47644",
  "46676e4fefcccdfffdd4f6f54ffffff67666756f4fc466f4446e4f4ffffff6e64444e644402ff31fa60701",
  "37f3f13f1f18ae8bf13f5f5ffffff426070f276308270301f7f31066f3102703ffffffff66f74026f3f02e",
  "0f10ef0708fe8f802603122f403aa6442222c0f2324ff22240fbbfd9bffffff322416223622223f02777f5",
  "7eaaf8a22340f232622ffffff322f1222acf33e2cf26af402a2266g121/13f3f33e32e2322eaf5e66f5322",
  "2af13f791ffffff1f22c0127aa0123282133f91122f841232ff3323a2ffffff122f8012a2f01a22c19b228",
  "0122380f2f0f1ffffff723cffbab8f9ff30ff3ff5f1ffffffbab8f8babbf8b230f0333ff1323ff236f0ff3",
  "332f23270f0323ff036f0f03a30f03a3ff4fab8f8"]

/-- Packed bitset 22 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask22 : Nat := sunMask% [
  "2f0f10a2040222f2f0220f10f200f33ff33ffffff2f22220f3f20ffffff1f3f11022f0013311f232ff2f22",
  "f00022ff002a0f02a22624e644f22222f02f0ff4ee4ff02acff02a0ff02a0ff9bfdffffffff02a0ff02b2f",
  "f02b0ff13bfff02afff02b0ff23a2ff9aa8ff02afff02a0ff4ee4ff2aa2ff02a0ff13f0851b20f4132c8f5",
  "764f513208f13f595ffffff1320841332a413308f133f95133f955774cf3322a613208f776fe613a0ff1b2",
  "0c43b22a6f32084defcfd9aa8cfdeeccf9aaff99aa88f9bfd99ffffff9aa888ffffff9ab8889bbf999bbf9",
  "9babaafbbaaaf9aa888ffffff9aa8f89aa8f89fa888baaaaaffffff0a304f023f0f0f30ff0f300ff3f5fff",
  "fffff0230ff02322f02300f133f1ff23f0f02f00f2332ff56744f023f0f02b0ffffffff4e744f02300f22f",
  "2232a2263222e2f2222f333333g13/222223ffffff223223333f33aaafabf3333f676667322223222f2322",
  "a2f32a226f3b3333ffffff02f011ffa05ff2ac1f02a0f1ffffff13f511ffffff1fb11122b232fffffff3bf",
  "1102af1022b23f23a2f212a0108aaf980fa0f00fa050fff89802f01002f61fffffff022e1f8aaef902261f",
  "f3f711ffffff8aae980236300ff610133f11022f1002361f232632122610022f1002aff02a26720a261046",
  "665f77f777ffffff577d5f5775f557755g13/577555577775577555dfffdd577ff557755f777777577555d",
  "fffdd57f5f55f75555f75f5577555ffffff0f2042022f0f0220f3f2200f13f513ffffff4664460232f28ab",
  "88fffffff022ff202300ffffffff6f44602ff02fffffffa20422a222222222213ff110a204013ff1f0220f",
  "fffffff13ff11ffffff02200002322002ff0f133f11022f0002300f232222133111022f0002aff02a22620",
  "a200002f000ffffff1b795f137f1f577dff13791f13fd1fffffff13791f577f7ff3791f137f1f1f7f1ff37",
  "91f337b3f13791f137f1f13f9fffffffffb791f337b3g121/03ff01fb3040033c0f0f30f1f33f0g13/033f",
  "000f3220ffffff133f110f3f008bb88f3333339bb88803ff00f3b0f00b30400b300003300fffffff1b3151",
  "dfffdff331f1ffffff57f555ffffff1331111333319bbf99ffffff133f11ffffff3333339bbf999bbf9913",
  "b1f11b31511b311113311102f4010a2f40022c0f02f4f14f644f1ff511fffffff22400023620g12/022f00",
  "1f351f232622122400022f0002a4f00a24400a240002240fffffff1bb17113bd3f13b1f113b13f9bfdb9ff",
  "ffff13b1311fb33113b13113bf3133bf339bb9bff3b333ffffff13bf3113b1f1fbb171ffffff13b13103f0",
  "f10bf0f00ffcff03f0f103f0ff13f5ffffffff03f0f003f2f0fffffff3fff10ffff013f1ff33f3f3f3f0f0",
  "03fff003fff02bf2f20bf0f003f0f00ff0031f31530f2c0f0ff0f3ff644f3ff733ffffff0f2ff20f32221f",
  "3113ff3f13ffffff0f300f2f2222ff20020f2f02ffffff0f20420ff0020f200ff6ff47fe6446ff6c4ff664",
  "fff6644ff7f557fffffff77557fefeeef77557f77f57feefcef67f6ffffffffeeccef66f46fffffffe6446",
  "fe6446f6644682f00ffaf04f823c0f8ab8ff82f00fb3f7f3ffffff82300082322082300f933f1182ff0082",
  "f00fe77666f23000823f00f2bff08a30f08a300082300f02f0011b3151ffffff466ff50220ff13f511ffff",
  "ff022000f23f20ffffff133f11022f0002300f232222ffffff022f008aa8f80a2f402a22220220f047ff45",
  "ff6f44676f6fffffff476f4ff7ff55ffffff476f44477f64477f44f77f55476f44477f4f676f66576f4447",
  "6ff447eff44f6f44efefeef76f4487f001af2262a72e2f8720f187200g13/872000873220873000973f118",
  "72f00ffffffa72222f72000ffffffa7a2f28f20408f2000g18/577d5ff664ff46644f57f555ffffff46644",
  "4467664fefcccdfffdd4f6f44ffffff6766665664f4466f4446e4f4ffffff4e644446644402ff31fa60701",
  "37f3f1371f18ae8bf13f5f1ffffff026030f272300270301f7f31026f3002703ffffffff66f74026f3f02e",
  "0f00af0708fe8f802603022f4032a2442222c0f2224ff22240fbbfd9bffffff222402223622223f02777f5",
  "7aaaf8a22340f232622ffffff222f0222a4f22a24f22af40222262g121/13f3f13a22e2322eaf5666f5322",
  "2af13f791ffffff1f22801232a0123280133f91122f801232ff3322a2ffffff122f8012a2f01a22c01a228",
  "0122280f2f0f1ffffff323cffbab8f9ff30ff3ff5f1ffffffbab8f8babaf83230f0333ff1323ff232f0ff3",
  "332f23230f0323ff032b0f03a30f03a3ff0bab8f8"]

/-- Packed bitset 23 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask23 : Nat := sunMask% [
  "g35/bg14/3g11/bffdffffd1fffddfff2ff3ff6fd7ff6ff5ffbff7ffffffff6dcg16/cg23/dg17/afffff9",
  "g17/eg11/9ffffbfffffbg11/bbg19/eg14/eg23/7g11/3ffffffff7ff7fffff6ff6ff6fffff6ff6ffag11",
  "/2ff7g32/abfffffffbg22/bbffbfbfffffbbfffeafffabefffeffeg11/effffffffefeeg16/eg16/befff",
  "fdg17/afffffdg12/6g10/ag12/7g16/d6g17/6g46/bffff3f3bffffebff7ffffffe67ff7fb3ffff3g15/b",
  "bbbg68/bfbbffffbafffebfffabfeffeg11/bffeg44/afbfffff1g16/eg10/7fddffff9fffffffff2e3fff",
  "ffffff2f30g16/14g64/dg12/5ffff5fff7f77ff7ddfffffddfffff7fffffffffdf5g15/c5g40/afffff99",
  "g12/bff7c4g17/07g14/6f27g153/bg42/dfffffffff7b7fffffffff7f5g16/9g137/d7dg14/bfbg21/7g1",
  "9/55fffd9fffbff7fffdddffffffffbff5ffffffff3f9dg98/bg17/bbg12/dfffff4g15/efeffffd1g15/3",
  "g24/d1fffff6fffffffff2f0fffeg11/2d5g16/d7dg16/bg33/bfb9ffff33fffdfffffbb7ffffffffbf31f",
  "ffff7g23/5fffeg17/afffffdg17/ag13/9fffffffffdfffffff7fff9f1fffff3fffff7fffffffff9f1g15",
  "/dg16/effffffff3g14/3ffffff9fbg14/7dfffffbf2fffdf2ffaff2g15/bfag10/dffffe4eg22/57g23/7",
  "g10/ceffff7g35/cg16/e6g17/bffffff7g14/7effffff9fff7f1bg10/0fffff66ff7d82ffbffefffff7ff",
  "ffffff3d02g32/bbg22/3g19/23fffeafff2bf2ffffffffafaffffffeffffffff6f66g11/5g20/efefffff",
  "75g26/7fffffffecg17/5ff7ffdfffff5g23/5g21/aeg21/7effffffd5ff7f5dffff57ffffffff6a77g26/",
  "ebf5g39/d7g16/effffffdg21/efeffffdffff6f6g15/6d4g15/eg41/7efffff9bfff7f3fffff7g21/6f3f",
  "ffeg11/e9g275/eg23/eg22/7eg22/eg11/7g36/afffffdg17/bg10/7g17/7affff79ffff7g17/7fffffff",
  "ff"]

/-- Packed bitset 24 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask24 : Nat := sunMask% [
  "g62/bg12/dg10/eg23/edg17/cg47/dg17/eg16/bg17/bg20/eg14/eg35/bffffffff7g11/7g11/6ffeg14",
  "/7g32/bg31/bbg10/bbfffeafffffefffeffeg11/eg46/eg28/dg12/eg10/eg12/7g17/6g71/7fffffeg10",
  "/e67fffff7ffff3g15/bfbg82/eg10/eg14/eg44/afbfffff7g30/dffff9g21/bf30g16/14g82/7g18/dff",
  "fff7fffffffffdf5g15/cg48/bg12/bfffc4g17/07g16/27g237/dg139/dg14/bfbg41/55fffd9ffffff7g",
  "17/7g10/9dg98/bg17/bg35/eg49/9g15/bg17/afdg16/dfdg16/bg41/33fffdfffffff7g10/31g33/eg79",
  "/9fffffbg50/eg30/dg17/dfffffff3fffff2ffbffag33/eg60/efffff7g52/eg66/4fffff6g27/bdcg83/",
  "bffffff3ffffffffbg19/77g11/7g20/efeg42/cg17/5g57/eg43/7fffffffffef7g26/effdg40/7g23/dg",
  "35/7g33/eg55/7fffff7g23/bfffeg462/eg38/"]

/-- Packed bitset 25 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask25 : Nat := sunMask% [
  "g50/bg11/bg23/efffffefffffbg11/edg17/cg23/dg17/eg23/eg11/dffffbg38/eg14/eg35/bffffffff",
  "7g11/7ffefffffeff7ffag14/7g64/bbffbfffffffbbfffeafffffffffeffeg11/eg46/effffdg36/6g10/",
  "eg12/7g17/6g17/6g53/7fffffeg10/e67ffffb7ffff3g171/afbfffff1g35/9g10/e3g11/71g16/54g77/",
  "5ffff7fffff77fffdfffffffdfffff7fffffffffdf5g15/c7g40/effffffbg12/bfffc4g17/07g16/67g23",
  "7/dg137/d7g15/bfbg41/55fffd9ffffff7fffddfffffffffbff5g10/dg99/bg37/cg15/effffffd9g40/d",
  "9fffffefffffffffafffffeg11/eddg16/d7dg16/bg41/3ffffdfffffff7g10/33g29/5fffeg17/eg23/eg",
  "31/7fffff1fffff3fffff7g11/5g15/dg16/eg23/bg24/dfffffff3fffdf2ffaffbg33/eeeg47/7g10/eef",
  "fff7g53/6g17/bg29/bg17/2fffff6fffffafffbg19/7g77/33ffffbffffff3ffffffffbg19/77g11/5g29",
  "/dg34/ecg17/5g11/5g23/7g21/eg36/5fffff57fffffffffe77g29/dg39/d7g16/eg30/effffdffffff6g",
  "33/eg42/eg12/7fffff7g21/efbg15/edg395/efffffdg47/efffffdg32/"]

/-- Packed bitset 26 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask26 : Nat := sunMask% [
  "g62/bg12/dffffafffffeg24/dg65/dg17/eg11/dffffbg53/eg35/bffffffff7ffffffffefffffefffffe",
  "ff7ffeg91/bbfffebg100/dg12/7g10/eg100/bf7g17/7ffffff3ffff3g17/bbg86/efffffeg59/afbg41/",
  "9g21/af39g16/35g82/7g10/dffffffddfffff7fffffffffdf5g15/cg61/bfffc5g17/17g16/b7g237/dg1",
  "54/bfbg41/55fffd9fffbffffffdfdg11/7g10/ddg98/bg53/efffffff5g41/1fffff7fffffffffaf1g17/",
  "5g16/dfdg58/33fffdg18/3bg29/7fffeg17/eg59/df1fffff3fffff7fffffffffdf1g32/eg48/dg13/7ff",
  "ag36/eg24/77g23/7g16/7g119/7fffff7g107/77ffffffffbg11/afbg17/77g11/7g20/effffffff7g53/",
  "7g57/eg31/5g11/7g41/dg86/effffffdffffef7g16/ddg15/eg55/7fffff7g21/efbg340/eg22/eg102/e",
  "g38/"]

/-- Packed bitset 27 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask27 : Nat := sunMask% [
  "g50/3g11/bg23/6fffff7fffffbg11/eg42/dg17/bfffff9g17/eg11/9ffffbg53/eg23/7g11/3ffffffff",
  "7g11/7ff6fffff6ff7ffbg11/eg67/bfffbfbfffffbbfffebg33/eg186/bffff3ffffffffbg11/7ff7fb3f",
  "fffbg171/afbg33/7fdfffff9g11/bg12/9g16/ddg64/dg12/5g11/7ff7dffffffddfffff7fffffffffdf5",
  "g57/bfffff99g16/cdg17/9g172/bg42/dg21/7fdg16/dg154/bfbg41/d5fffd9ffffff7fffdfdffffffff",
  "bff7g10/ddg98/bg53/eg23/bg24/d9g15/af9g15/eddg18/dg16/bg35/bfffffb3fffdfffffbf7fffffff",
  "fbfb3fffff7g23/7g21/afffffdg17/bg23/dfffffff7fff9f1fffff3fffff7fffffffffdf5g32/effffff",
  "ff7g14/3ffffff9g16/7dfffffbf7fffdf7ffag62/7g23/7g88/bffffff7g14/7fffffffbfff7fbg11/bff",
  "ffff7ff7ff3ffbffffffff7g143/7g29/5g26/7g26/5ff7ffdg51/ag43/7fffffffffbf7g29/dg39/dg24/",
  "dg28/dffff6g18/ddg15/eg41/7fffffffbfff7fbg29/bg15/eg402/dg47/effff7dffff7g27/"]

/-- Packed bitset 28 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask28 : Nat := sunMask% [
  "d7fdffceedg10/69g20/afefbf0f7fbfffffff9f7f9f3aefbfbbfb9fa7ffffff6fdf0f6fff83efff2afbff",
  "4f6ddfffffffd7fdffdfecfffffffff7ecff77edfffbfdfffffffffbeeff13fbff3ffaff33ffff13efff13",
  "fcffffffff9fe8ff3fefffb3effffffcff7g11/dfffffdffcf6ffffffff6ef757ecff93fdffffffffbfebb",
  "ff77ff7737abf1f7fd7137f97577fdfb3fff6bf689f7f6fffb3ffff1bf8d77f6ff6fffffffffdfdfefddff",
  "ffffffbefffffffffbbfddbfffffffeeabaffffffbfffbafbff9dfbff9bbbfabfffffffbfe898ffffffbff",
  "ff8bef8faffedfcg12/ceg16/0ffffff3g10/aag11/effff5ffffff6ffff87ffffafffffdg11/0bg10/4eg",
  "11/7fffffeeff7fffffff27bf33ffbbg14/eefffffffffbafbbb3f7fb3baeffbfffffff7fff7ff6bb37fff",
  "bg13/7f7ff7g145/bfff9faef9fffffdffffffffafeba03feb1affef6d77fd7127f9f137f9fe7fef7fffff",
  "f0fffdff3eff82bfef26effd4fffffff7fff7g18/57fddg31/dfffddd77ff55ffffff7fff7dffdd7dfffdf",
  "f7fff7fffff75ffdf5g15/cdg37/27faffaefabfffffff96ffff47fcdg10/cff2fff9ffffffffef8df6eg1",
  "1/7g17/bg10/b3fffbffffffbbfffbffffff33ffff337fff7b7ffbfffffff3fbfbbf7ffbffffff7bfffbbf",
  "fbfbff7g15/dffdg14/53f99ff3fddfffffffbbffff57fffffb7bbfb37f9f1f7f9ffbf9dfb3fbbf9ff9bff",
  "f7fffb3g13/dg129/7ffd5g15/cfff3ff9g13/bfffbag12/9bfff9dfff948bff9fb3ffb3dffc98fffffff3",
  "fff0cbfcd4cfffdcg25/379ffffffffd7fddg13/777fffbbffbfffffff777fdfffffffbbfbbfdfffff9fff",
  "9f13ffff7ff9df5f7ddg10/dffcefff4fffffffafdff6fedff9ffff1ffffffffefbfffffb9g12/17ffb91f",
  "fdbfeffff69fefb02fefff03eff85bfff16eedf4g12/dffdf5fffffffbfbf513f9bg13/bbfbbb1fffbbfff",
  "fffbbffb9f3ffbf9bf9bff3fbb3ffffff3fffbf13fff1fff9f3g13/7fff7cffefffffffff3faff8bfaffd7",
  "fdffffffffaffafaf3faf1fffffff3fff39ffff99ff9fffffff7fff8f1fffffff3fff3effef6fffdf4ffff",
  "ffdffdd7dffdf7fffffffff8f3ffeedfbffff3ffffffafefffff7fb3bf7bffffff9fffffff0f78ffaffab3",
  "fff8b22fef9fffffff4ffff2cfffdefffffff7fff7feeefefffffff67ffff6eeg23/effff7ff7f77ff7fee",
  "ffef77g11/effeffeg12/effffeffeffffffdffffffeg11/effff92ffbff3fff7g10/ba8b7fb1aaffbf937",
  "fb1ffffff83ffbfe7fff6ff7fb08ffffff3fff58afff1ce7ff4g126/dfffd5g29/5ffffffeffffefffffde",
  "f7ff6f77ff5dfefdfc77fdffffff7dfffd4cf6fffc7eff4cffff4g12/d7fdd5g15/8f98ff89g13/effabb8",
  "7fff1a7febf9ffff19fffb2fffffff7fab2g12/affff28ff8ffcffddcg25/66cff67fcdfdffdffffffffef",
  "eeff677efffffeffdfffdg13/efffffdffcff4f7fdf67eg10/efddffffffff7fffffeedfffffffff3f9ff8",
  "ff8bf97fdffffffffeaeafffb7ebfa27abf1f7fbf9f6fbg15/6fff8fefbf47ffff4ef8ffcfedg14/eeeeff",
  "fffffff37eff33ffffbg11/bg11/337fff777ffffbefff237fffa3feffffffff3fffff33efff3efeff7eg2",
  "51/7fdfdg21/cffbffdf9ffffffbafefabbfff9bffefa337ff9b27ffa37fcfffbfefabf7cfc7f7fff3ffff",
  "83bfffb7eg10/"]

/-- Packed bitset 29 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask29 : Nat := sunMask% [
  "f7g18/eg29/7g11/7fbffffffffbffbfffffffff6fffff6ffff3g12/6g10/7ffffffeeg10/eefff7eg22/b",
  "fffffffbfff3fffff3fffffffeg11/bffffeffff3eg41/6ff7f7eg23/7ffff7ffffff7ffffffff7f77ffff",
  "3fff7ff6fffff6ffff3g12/6ff7g64/bbfbffbffbffbbfbffbg10/bg13/bg25/eg23/7g35/6g41/eg11/7f",
  "ffffeg11/27ff7ffffbg33/7fbffag18/7fb7ffffbg15/7ff7g145/bfffbfaefbg20/bfffffffff7f77fff",
  "faffbffffffff7feg15/beg10/efff7g31/7g41/7fff7fffffff7fff7g13/7fff7g11/7g15/eg41/efffff",
  "bbffffffffefffff7feg18/bg14/eg155/3g47/bfffff3g12/7ffff3g167/3ffbg32/bfffffffff7fbffbf",
  "f3fff7ffffbffffffff3fff7g37/7g38/bffffffff7g11/bffbg14/3g29/eg11/ag15/bg40/bg11/bbffef",
  "fffbeffbfffffffeeg28/bfbf7ffffbg32/bffbbf3ffbg12/7g10/bff3fff3g23/7fffefffffffffbfafff",
  "bfag21/bfefffffffffbfffbg17/7fffbf3fffffffbfff3g11/7g32/effffffff3g14/7ffffffbg16/7fff",
  "fffff3fffff3ffeg28/7fffffeeefffffffff77ffff7g33/7fffffffefffff77g11/eg23/eg34/3ffbffff",
  "ff7g22/bff37fbbfffffff3ffbff7fff7ff7fb3fffffff3fff7ffffffff7ff7g131/7g29/7g23/7f77g11/",
  "7ffffffff7fffff7fffffff7fff7g19/7fff7g21/ag27/7g15/7fffffff7fef7g17/7g37/7fffff7feg23/",
  "eg45/7g29/eeg10/3fbfffffffff7g17/b7efff7ffffff7fbg29/bff7g12/eg28/37ffff3g47/37ffff7fe",
  "g27/eg277/eg21/bg11/37ffbfffffffffefffbfefbff7fffff7ffffffffbg18/"]

/-- Packed bitset 30 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask30 : Nat := sunMask% [
  "ffffffefeg11/6g27/3f7fbfffffffbf7fff7fefffffffbfa7ffffff6fffff6fffa7efff2g25/eg10/7eff",
  "ff7g22/3bffff3ffffff3ffff77fffff3g16/3fefffb3eg32/effffffff6ffff7ffffb7g18/7fffffffbff",
  "f7fff777ffff77fffb3fffeff6fff7f6fffb3ffff3bg70/bfffbbfbffbffffffffbffbfffffffbffbfbfff",
  "fffbffffag24/eg24/7g23/eg11/6fffff7ffffag17/2g42/37fffbfffbg33/7fbffeg18/7fff7fffbg164",
  "/bfffbfbffbg19/bbffbfbffefeg13/bffbffffeffffffffbffffffbffffbbfeg182/bffeffaefabffffff",
  "ff6fffff7feg14/bg12/efag44/bffffbg18/bfffffbbg17/bfffbg18/bffbg39/bffbg28/bbg14/bfffff",
  "bffbffffbbffffffffbg167/bg34/bbg11/bffbfb3ffbbfffebafffffff3fffaeffeg33/7g38/bfffffff7",
  "7g14/bg13/77fffffffbg20/effffefffffffbg10/bffffbg30/77ffffffffbfeffffefffffe3fefffabef",
  "ff7bg35/bfbg26/3fffbffffffffbffbg14/7g10/3fffbf7g29/eg12/bfaffbbg23/bfefffffffffbg25/a",
  "fbfffffffbfffbeg40/bg11/bg14/7fffbfffffffffbfffffffff7fffafffbfffffba7fefffffffff6g36/",
  "77ffff7g47/77g69/bbffbff7g16/bbffbfffffbfb3ffbffffffff3ffbff7ffffffffbbbg203/effffef77",
  "fffffeffff77g14/effefffe7effeg42/bffbbg19/bffffff7febfbg10/efffffff7ffbbg12/affffaaffe",
  "g62/7ffefffffeg20/effffffffeffffffff67g30/eg10/bfbg27/bffbfeefeffbfffbfffeg17/efffbfff",
  "bfefffffeefag33/b7effb7ffffbg42/37fffa3feg14/3fffff3efeg284/bffffbg12/bbg10/b77ffff77f",
  "fef7fefffbfefabf7efeff7fff3ffffag18/"]

/-- Packed bitset 31 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask31 : Nat := sunMask% [
  "g20/6bg28/7fbg17/bffffbbfffffffff6fffff7fffffeg11/6g149/6fffffeg23/7g11/7ffffffff7ff7f",
  "fffffff7ff6fffff7g17/6g29/eg13/dg23/bfffff9fffff9bfffabg10/dfdg11/9ffffffffeg149/7ffbf",
  "fffbg33/7ffffffffbg11/7ff7bb3ffffbg336/5g11/7fffdf7ffffdffffff7g69/afffffbg17/cdg17/9g",
  "172/bfffffddg22/bg12/dffff9dg15/7g175/bg41/d5ffff9ffffff7ffffb9g11/1g99/bg59/dffffefff",
  "fffff7g16/bg18/bfffdbffffff7ffefb3ffffffffeffbffffffffeff7g17/dfffffffffbfdffffbg23/bg",
  "11/bfffffbffff9bffffbf7g17/3g23/7g15/ag11/dg17/ag23/9g11/9f1g11/3g11/7g41/7g14/7ffffff",
  "bg16/79fffffbfffff9f3g50/7g38/7ff7g11/7g11/eg61/bffffff7g16/bfffffbfffffbg11/bffffff7f",
  "ffff1g11/5g11/7g131/7g29/5g26/7g11/7ffffffff7fffff5ff7fffffeff7g23/7g15/8fffffag43/7ff",
  "fffffffbf7g17/7g38/7dg11/dg17/eg35/dg10/eg29/eg19/bg21/7fbfffffbfff7fbg29/bg15/eg450/e",
  "ffff7fffff7g27/"]

/-- Packed bitset 32 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask32 : Nat := sunMask% [
  "ffffffffeg11/eg23/efbfff7fbfffffffff7g23/6fffff7fffffeg161/6eg28/7g11/7g11/7g11/6effff",
  "7g47/eg24/abbg10/bfffffbg10/ag25/bg146/eg11/7ffbg35/bff7g23/6ffbg441/efffffag17/eg18/b",
  "g60/bg11/bg14/7g18/bfbff7ffbg87/bbfffffbg10/bg11/bbg179/bg17/bg41/bbg11/bg38/7g37/bg22",
  "/bbg83/bfffffbbg87/bfffffbbg16/bbbffffbbg10/bg10/bg65/ag23/afbfffefbg21/bg11/afbg11/bg",
  "39/eg28/7fffff7fffffffbfffffffff7effffffbffffeg52/7g35/7g17/7g11/eg61/bg17/bbffffbbfff",
  "fbfffffbg24/bg212/7g11/7g17/7fffffeg42/efffffbbg16/abbfffffbfffebg22/bfbg17/bg62/eefff",
  "ffefffffeg29/eg10/eg49/bg15/efffffffbfffffbg35/bg45/7eg34/7fffff7g11/7ffffffeg16/eg296",
  "/bg11/bfffffbfffefbg15/efffffefbff7effff7ffffffffbg18/"]

/-- Packed bitset 33 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask33 : Nat := sunMask% [
  "g245/7ffbff5ff7g11/6g23/bffdffffffff3ffffffff5ffffffffeff7ff6g11/bg11/6g43/dg23/9dffbf",
  "9fffff9bffbabg10/dfdfffffffff8fdffffffffabbbg34/bg23/bg17/bfffffbg167/bbg10/bg34/bbbff",
  "ffffffbfbfffff99ffbfbfffbbffffedfdg34/bfffffffff3fbfffffffff3g23/7fb1ffffb7ff3f9fffffb",
  "fff3f9fffffb3g26/afbg136/5ffffffbg10/a9g22/3fffff99g16/cdg10/5g23/3bg141/7fbg10/9dffff",
  "fdg22/9bfffff9fffff9ffff9dg34/bbg143/bfffffffff3f9g21/3bf1g16/d5ffb99fffbbf7ffbff9ffff",
  "ffffb9f7g26/b7f3g38/bffffffff9g11/1g17/dg20/b3f3g10/bfffefffff3fbfffffffff6g23/3fbg21/",
  "3f9fffffffff67bg10/5g10/27g16/b5f1ffffbg33/b7bbg10/bfffffb3fff9bfffbbf3g15/9f7g23/7fff",
  "6f5g15/ag23/3f1g21/9fffffbf3fff9f1g11/7fffffffff3f3g10/bffff5f7ffffbg18/7g14/7ff7fff19",
  "7g15/1dffffbb7ff61b7g23/7g11/7fff6ffff7g11/eefffffff7g21/7f7ff7g11/7g11/eg24/7g24/bg11",
  "/bffffff7g16/bfffffbfffffbg11/bffffff7ffffb3g11/5g10/bbg10/bfffb7f3g14/3bg22/7fbbg16/b",
  "3ffffffff7bf3g15/ag10/67f7g11/7ffffffff7g11/6ffffffff7g26/7g11/7g14/7g39/6f7g15/8g23/7",
  "f5fff7g13/7fffffffffbf7g27/3g34/7ddffffff5g15/7f5fffdddg27/5g22/67f7g14/eg19/bg21/7fbf",
  "ffffffff7g47/eg258/7ffff7g12/eg46/76ffffeg17/eeg10/67g22/7g11/7g54/effff77g11/eg10/7ff",
  "fffffff"]

/-- Packed bitset 34 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask34 : Nat := sunMask% [
  "g266/6g35/3ffffffff7ffffffffefffff6g67/dg24/dg10/9bfffeg11/dfdfffffffffcfdg10/bbg332/e",
  "g59/3g23/7g198/dg47/dg17/cdg35/bg191/dfffffdg195/3fbg41/d5ffffffffbffffffffdg11/7g142/",
  "bfffeg17/6g23/7g23/bf9g52/dfdg58/b3fffdbg22/df7g23/7fffeg17/eg47/dg11/df1g11/7g11/3g81",
  "/dg13/7g35/7fffeg25/7g23/7g95/7g53/3g11/5g11/bg10/bg45/7g20/7g41/7g11/7g20/6ffffffff7g",
  "26/7g26/7g57/eg43/7g74/7ffffffff5g77/7g14/eg41/7g11/7g371/7eg22/eeg46/7g54/effff7g12/e",
  "g20/"]

/-- Packed bitset 35 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask35 : Nat := sunMask% [
  "g245/7g20/6g35/7ffffffff7g11/7ff6g23/6g43/dg23/9dffff9fffffbbfffeg11/dfdfffffffff8fdff",
  "ffffffeffbg250/bbg45/bfbg10/bfffffbbfffffffffbffffeg324/bfffff9g17/cg191/9dg35/dfffffd",
  "ffffbg190/7f9g41/d5fffddffffff7fffffdg11/7g142/bfffeg17/6g23/7g23/7fdfffffffffeg12/dg1",
  "0/6g20/9g41/bg10/bfffffb3fff9fffffbf7g15/9f7g23/7fffffdg39/bf3g21/9fffffbfbfff9f1g11/7",
  "g11/3g41/7g14/7ff7fff9g17/9fffffbf7fff9f7g35/7g29/7g23/7g88/bffffff7g22/bfffffbg18/7ff",
  "fff3g11/5g11/bg161/7g26/7g11/7g14/7g57/ag25/7g17/7fffffffffbf7g62/7ddg28/ddg28/dg22/6g",
  "17/eg19/bg21/7g11/7g47/eg395/7g54/effff7g12/eg10/7fffffffff"]

/-- Packed bitset 36 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask36 : Nat := sunMask% [
  "g251/dg59/dg82/dg24/dg10/bbfffeg11/dg11/9g48/bg41/bg174/bg45/bg12/bfffffddfffffffffbff",
  "ffeg59/7g23/7g240/3fffffbg17/eg11/7g179/9dg35/9fffff9ffffbg190/7f9g21/7bg18/ddg27/bg79",
  "/dg11/dg52/bfffeg17/6g23/7g25/dfffffffffeg44/9g39/7g18/bbfff9fffffbg17/9g31/dg39/3g23/",
  "bfffffbfffff9fbg106/dfffffbg94/7g151/bg11/dg164/6g35/7g84/ag29/7g88/7ddg22/7fffffdfdg1",
  "10/7g11/7g371/76ffffeg65/7g54/effff77g11/eg20/"]

/-- Packed bitset 37 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask37 : Nat := sunMask% [
  "g245/7fffff7ff7g11/6g35/7ffffffff7ffffffffefffff6g23/6g43/dg23/ddffff9ffffffbg27/8g13/",
  "bg34/bg23/bg191/bg11/bg34/bbg11/bfffffdg10/bg305/bg23/3fffffbg29/7g166/7g12/9dfffffdg2",
  "2/9ffffff9fffffdffff9g180/bfffffffff7f9g21/7bf3g16/dffff9dffffbfffffff9fffffffff9f7g14",
  "2/bfffefffff7fbfffffffff6g23/7fbg23/dfffffffff6g23/eg20/1ffffbg35/bbg17/3fff9g23/9f7g2",
  "3/7fffff5g39/3f3g21/bfffffbfffff9f1g11/7g11/3g10/bg11/bg33/7fffffffdg17/dfffffbfff7g38",
  "/7ffffffff7g20/7g21/7f7ff7g23/eg49/bg11/bffffff7g16/bg36/3g11/5g11/bg140/7g20/7g26/7g1",
  "1/7g14/7g41/7g15/8g25/7fff7g13/7fffffffffbg65/ddg22/7fffffddg51/eg37/bg23/bg57/eg263/7",
  "g59/76ffffeg29/6g35/7g54/effff77g11/eg10/7fffffffff"]

/-- Packed bitset 38 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask38 : Nat := sunMask% [
  "g243/5g10/edffff66ffff6g23/77f7ffffffff7ffffffff7ff7ffffffff7ff64g11/bg10/6fffffe9g17/",
  "dfffffff9fffffffffddg22/89dffff9fffffbbfffag23/8f9ffffffffeffbfffbbbg16/bg11/bg23/bg17",
  "/bg57/eff3ffefffff7ff3g35/3ff7ffffffffbg11/7ff6ff3g20/7ff3fffffffff3bg11/bffff7f7fffff",
  "ffff7g17/3f7g10/bfffffbg10/3fffff7b7g28/bg262/0fffff0fffff5g17/2fffff8g17/cg11/4g29/bf",
  "ffffffbfffffbfffffffff3g31/bffffffff7ffffffffbff7bfffff3fbff77fbg23/bfffbg28/79dffffdd",
  "g22/9bfff7f9fffff9fff79dg10/bbg28/bbg137/bfffffffff7f9g21/7bf3g16/9fffffdffffbf7ffffb9",
  "fffffffff9f1g11/bffff9g21/77g11/7g17/bg58/7ffffffbfffff7bfffeff3ffffbfffffffff66g23/7b",
  "bg16/b3fff7fffffff7ff66f7fffffffff6f3ffffffffeffbfffeg13/1ffffbffff3f5g28/bbg10/bfffff",
  "b3fff9fffff7f7g15/9f3g15/9bffff3f7fffff5fffffffff2g11/7g17/2f3g21/9fffff3fbfff8f1g11/3",
  "g11/3fffafbfffd9g10/c9ffff4g28/7fffff7d9fffffbfffffffff74fffff6bfff74g28/ec9ffffff7fff",
  "fffffeeffff77ffffe6fffffff7g20/7fffff7g11/7g11/eg37/bg11/bg11/bffffff7g16/bfffffbfffff",
  "bfffffbg12/7fffff1g11/5g11/bffffbg125/ddffeff7g22/d5g22/d7ff7g11/7ffffffff7ff7ff5fffff",
  "fffeg17/efdffff3f3fffff3fffefffff0fffff0g25/3fff6g13/3fffffffff3f3fffcf9g11/3g11/3g26/",
  "75fffff4dffff5g17/6fffffcdfffffdfffffdg10/efffffcg10/ecg10/6fffffedg30/bg23/bg17/bg39/",
  "efffffffbg364/7fbfffffffffeg10/77fffff7g19/bff76fbg21/efbff76g11/efbffffffff7ffffffeff"]

/-- Packed bitset 39 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask39 : Nat := sunMask% [
  "g266/eg35/7ffffffff7g11/7ff6g12/bg10/6g42/ddg23/9dffff9fffffbbfffag23/8fdffffffffeffbg",
  "134/eff3g47/3g11/bg11/7ff6ff3g23/bg399/dg17/afffff9g17/cg11/dg37/bfffffbg59/bfffffffff",
  "bfbg29/bg33/9dffffddg22/9ffffffdfffffdffff9dg191/9g41/dfffffdffffff7ffffb9fffffffffdf7",
  "g142/bfffeg17/eg25/bg33/eg23/eg20/1g40/bbg10/bfffffb3fff9fffffff7g15/9f7g21/bf7fffff5g",
  "39/af3g21/9fffffbfbfff9f1g11/7g11/3g10/bg45/7ffffffd9g16/dffffffbffffdg37/7g20/eefffff",
  "ff7g26/7g11/7g11/eg37/bg23/bffffff7g16/bfffffbfffffbg18/7fffff1g11/5g11/bg161/7g26/7g1",
  "1/7ffffffff7fffff5ffffffffeg24/bf3g21/8g25/3g17/3fffffffffbf3g17/7g11/3g33/ddffffdg17/",
  "efffffddg28/dg60/bg23/bg57/eg450/effff7g12/eg20/"]

/-- Packed bitset 40 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask40 : Nat := sunMask% [
  "g255/dffff6effffeg23/7g11/7g11/7g11/6eg22/6ffffffbg17/dg17/ddg23/bfffff9fffffbbfffag23",
  "/cf9ffffffffeffbfffbfbg128/eff7ffffffff7ffbg35/bff7g20/7ff6ff3g20/7ff7g387/8g11/dg17/e",
  "fffffag17/cg49/bg56/7ffffffffbfffffffffbfbff7ffbg23/bfffbg29/bdffffddg22/bbfff7f9fffff",
  "bffff9dg10/bbg28/bg150/9g41/9fffffdg11/bbg11/1g11/bg26/7g89/7ffffffbg28/eg25/bbg17/bg1",
  "1/7ffeff7g20/effbg27/bfdg28/bbg10/bg10/9fffffff7g15/df7g15/dfffffbf7fffff5fffffffffag2",
  "9/af3g21/9fffffbfbfffaf3g11/3g11/3fffaffffffbg11/bffffcg28/7fffff7fbfffffbfffffffff7cf",
  "ffffebfff7eg29/cfffffff7fffffffffeffff7fffffeefffffff7g20/7fffff7g11/7g11/eg37/bg23/bg",
  "23/bfffffbg24/7fffff3g11/5g11/bg160/d5g23/7ff7g11/7g48/bf3fffffffffefffffcfffffag25/3f",
  "ffeg13/3fffffffffbf3fffeg13/3g11/bg27/dfffffedg22/efffffeffffffdg16/efffffeg10/eeg17/d",
  "g30/bg23/bg17/bg39/eg374/bfffffffffeg40/7efbg21/efbff7eg11/efbg15/eff"]

/-- Packed bitset 41 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask41 : Nat := sunMask% [
  "g266/6g44/7g11/7ff6g12/bg10/6g43/dg23/ddg11/bg27/8g10/effbg34/bg23/bg75/eff3g47/3g23/7",
  "ff6ff7g46/bg34/bg29/bg305/bg23/7fffff9g17/dg11/7g37/bfffffbg41/bg17/bfffbfffff3fbfff7g",
  "25/bg33/bdfffffdg22/9g12/dffff9dg179/bfffffffff7fbg21/7bf3g27/bffffffbbfffffffffbf7g12",
  "8/7g17/eg17/6g24/7bg33/67g11/7g10/eg20/5g59/7fffdfffffff7g15/df7g21/bf7fffff5g39/2f3g2",
  "1/9fffff3fbfffbf3g11/7g11/3g10/bg11/bg33/7fffffffdg23/bfff7g38/7g21/efffffff7g26/7g23/",
  "eg49/bg11/bffffff7g16/bg30/7fffff3g11/5g11/bg161/7g26/7g11/7g14/7ffffffffeg24/bf3fffff",
  "3g15/ag25/3fff6g13/3fffffffff7f3g17/7g11/bg34/dg22/6fffffcdg11/dg39/eg37/bg23/bg57/eg3",
  "95/7g30/6g23/effff77g11/eg10/7fffffffff"]

/-- Packed bitset 42 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask42 : Nat := sunMask% [
  "g243/7g11/dg10/6g59/6g23/6fffffe9g35/ddg22/8ddg11/bg27/cfbffffffffeffbg34/bg102/7g47/7",
  "g23/7fffff7g23/7g22/bg64/3ffffffb7g297/bfffffdg23/9g17/dg41/bfffffffbfffffbg59/bffffff",
  "fff7fbg29/bg32/7bdffffddg22/9g12/dfff79dg40/bg150/bg59/bbg11/3g16/bg34/7g76/7g17/eg17/",
  "6g25/bg18/3fff7fffffff7ff6ff7fffffffff7g10/effbg81/dfffffff7g15/df7g21/3f7fffff5g21/7g",
  "19/3g21/9fffff3fbfffff3g11/3g11/3fffaffffffbg11/bg33/7fffff7ddg16/4fffff6ffff7eg28/ef9",
  "ffffff7fffffffffeg11/efffffff7g20/7fffff7g23/eg37/bg11/bg11/bg23/bg30/7fffff3g11/5g11/",
  "bffffbg129/eff7g23/7g26/7g11/7ffffffff7g32/effffff3f3fffff3fffeg11/ag25/3fff6g13/3ffff",
  "fffff7f3fffeg13/3g11/3g34/dffff7g23/cdg11/dg10/efffffeg28/edg30/bg23/bg57/efffffffbg36",
  "4/7g11/eg40/76g23/effff7eg11/eg10/7ffffffeff"]

/-- Packed bitset 43 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask43 : Nat := sunMask% [
  "a66ef204441014f410cccc9814461024fed28cccd827e63a2eff333f7ff3064e9f666ff615559326673a04",
  "6c109f5d1f0544f00c4411ffffff044410g120/8f40180f40181fc1104f4490ff42140ff0f38fc0504fc45",
  "f2f6732ff62b21f481f5f5f551f409f2f66f24f445f5f7f5f3f7fb30f4811ffffff0f4118f160100060105",
  "4e456446090fcea9844f55400e052fff45effffff766ab2f06f1f446f54096092ffffffa060f01f795f046",
  "490086013ffffff226232915f31115f3911dfb9777fb3ffffff13ff71d9dff913dfbbffffff3f7fb3195f3",
  "f557f7591ffb33f7fbb19fff13f5f3f1f7fb1195f79ffffff195f31a2623a00483298c8b87373b34f42302",
  "fff7088c8ff00c03a2a6ff2beeaba00683f44cf74ffffff2262321060f01f5d3f13ffb9g12/00f230f2623",
  "322623332e2326262b226633222f27266e67622e6ba3a66327666f6f26a3f666f7ea272b26263ba2262327",
  "ffb3f2a66b22a6233ffffff2a6233aaeaba22623affffff7373b3f6fa7222ff7262e372aaeebafaeebb367",
  "fb2226f3f6f7f763262bf666676afefba7f7ffff266b22b6233ffffff22f232a26a3288f89e98d8d84444d",
  "40c431000fff00fff5000c0fa3b7733beeffa44481fffffff10f09f6262320840169fd91f00c4902f6233f",
  "fffff0240508dca9f15511f54cf5f54409f05421f04f45fffffff04c01f2e67bf3662bf84481f44cf5f446",
  "4df26623fffffff1f593f244f9f0c501fffffff26623ff2627a33737bffffff7262ffffffff22ff7a22e27",
  "a22f27affffff3662fba26a7f666ffe226afa2262fa2262faff7b7fffffff2a627bffffff22627eff6f320",
  "240f412e410c2409f46421082f05002c0f013d11f2ae6323662b3024f1fcecfdc1351dff262320240103f7",
  "f3f8244904a5ff1ffffff0a401g121/904612g18/cc4610a2f67280c65090d61effffffb66ff2884e1fcc4",
  "f54804f92b37733804f10bf7f3f805690ccf655ffffff904614ffffffccc89f54c0df4444dff4f29f44f4d",
  "f54c0dff4f09fefeefffffbbf444a9f444fdf4440ff66eabf4442bf5f5f9f464f9f6f62bfffffff44409f8",
  "f411000411410c11fcac99f44475c22fff608cf5064c55f2b67b2766bb20049ff464f540041f32263324f4",
  "554ffffff00459f39519fffffff024f10a2e332ffffff54c47440c0b08ccab808f07044c47c99d9bb2ae63",
  "236e2b2f0c83fffffff00c0b222ea3244c474ffffff4cc4f6g13/4c47fa2e2f280611090cf11ea62b28442",
  "5080f25480c45080c81afa6632b773b3a27a3fc44f548fc093f37333805850ff591f8264f18f4119ffffff",
  "8040348f44901ff4b83fe6b24f44901f57912ff6f20ff4d00fcefa2f6ff33f77b30f4c9f4f4fd40f44b23f",
  "66bfff54901f5d9ffff4d44f4fb1ffffff0f449084c810155f1114c21046419404421004f0501ccf5024c8",
  "1a2f66323662bf44491fffffff0442922f62bf8ccf985fdd5fffffff0c40bfffffff0440188accbf404430",
  "11d539444fb004473022f67ff0c470fff43a3b773fff66b2666e7f445f7432f6b2a2663f0054b01f5d3f4f",
  "64b40a4431ffffff0f443g121/804a50104212ffffff4842904c46f408f25040f25054e65ebbffbf36f6b2",
  "004aff465f54404a93226232f042101f5b3fffffff2a6233ffffff88ca9fe36232034ff033e2324140920d",
  "521001f0fff9c8d801c01a2b66323766b20148ffcdcffc0140962362320140381f5d1fffffff09441fffff",
  "ff01401080f1f420c0d410c0544fc0d404c25e00f05422ea7f00c05e2ae677beeafef0cb5fffffff20c0d6",
  "22f27700c05fffffff23e6f62ac055ffffff00c056a8c8bcf9d99bb8ea98e8c89aacca99a8f8f8a8c8d8a8",
  "c99aaaeebabffbbba8c89fefcfdca8c89afaefbaa8e89cbff99fa8ecd8a8e899ffffffa8ccb8aaeabaa662",
  "3232e2326a62ff377b37aefafa33f37337f33bffffff377bb3226a3f666f76226af62262363362363f7bff",
  "2266f22a6233ffffffa3627fffffff02c01250c1f250c29244c656ffffff98c8db02c01a3bf73376e2b280",
  "c89f44cf5f00c29233f33302e0121fd91f01c49288c033ffffff11d133g121/aeebaffffff72ee3fffffff",
  "26763222fe7322e77222f63aaa673a3f66ba326e3fe66f7622f6b2aaeeba2f76f23f7f3f2266b27ee677ff",
  "ffff626632"]

/-- Packed bitset 44 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask44 : Nat := sunMask% [
  "a666f204441014f410cccc9804461004f4508cccd826e63a2eff32377ff3044c1f666ff615559326663204",
  "44101f5d1f0444f00c4411ffffff044410g120/8f40100f40101fc0104f4090ff42100ff0f00fc0504fc45",
  "f2f6632ff62b20f481f5f5f550f409f2f62f24f445f5f5d5f3f77b30f4011ffffff0f4010f060100060105",
  "4e454406090fcea9844f45400e050fff45effffff3662b2f06f1f446f54006092ffffff0060f01f791f006",
  "490086011ffffff226232915f31115f3111df31737fb3ffffff11ff7199dff911df3bffffff377fb3115f3",
  "f555f7511ffb33f7f3311fff11f5f3f1f5fb1195f31ffffff115f31a2623200403098c8b87373b30f42300",
  "fff7088c8ff00c03a2a6ff2beeaba00483f444f74ffffff2262320040f01f593f11ffb1g12/00f030f2623",
  "222623232e2326262b226623222f27266e67622e23a2a66327666f6f26a3f666f762262b22262322262323",
  "f7b3f2266b22a6233ffffff226233aaeaba226232ffffff7373b3f6f23222ff7222e272aaeabafaeeba366",
  "fb2226a3f6f6f762262bf666676afefba7f7ffff266b22a6233ffffff226232a2623288f89898c8984444d",
  "404421000fff00fff5000c0fa3b7733beeffa00481fffffff00f09f2262320040101f591f0044902f6233f",
  "fffff0040108cc89f15511f14cf1f44409f04421f04f05fffffff04c01f2e663f3662bf04481f444f5f444",
  "4df26623fffffff1f591f044f9f0c401fffffff26623ff2627a33737bffffff6262ffffffff22ff7a22e27",
  "a22f27affffff3662fb226a7f666f7e2262fa2262fa22627aff7b7fffffff2a627bffffff22627aff6f320",
  "240f012c01042409f06421002f05002c0f013d11f2a66323662b3024f1fcecfdc13519ff262320240103f7",
  "b3f0244900a4ff1ffffff02401g121/804610g18/844610a2f67280c65080c61affffffb66ff2804e1fc44",
  "f54804f92b37733804f10bf7f3f804690ccf655ffffff804610ffffffccc89f54c09f44409ff4f29f44f0d",
  "f44c0dff4f09feeeefffffbbf44489f444fdf4440ff6662bf44409f5f5f9f444f9f6f62bfffffff44409f8",
  "f411000411010c11fc8c99f44475422fff200cf5044c55f2a67323663b20049ff444f540041f32263324f4",
  "554ffffff00459f19511fffffff004f10a2e232ffffff54c47440c0b08ccab800f07044c47499d9bb2ae63",
  "236e2b2f0c83fffffff00c0b222e23244c474ffffff44c4f4g13/4c47fa262f280401090cf10e262b28442",
  "1080f05080c05080c01afa6632b773b3a26a3fc44f548f4093f37333804010ff591f8044f18f4011ffffff",
  "8040108f44900ff4903fe6b24f44901f57912ff6f20ff4d00fc4fa2f6fb33f77b30f4c9f4f4fd40f44922f",
  "66bfff44901f5d9ffff4d40f4f91ffffff0f4490844010155f1114c01044409004421004f05004cf5004c0",
  "1a2e66323662bf04481fffffff0440922f623f8ccf985f5d5fffffff0c401fffffff04401088ccbf004430",
  "11d531404fb004463022f67ff0c470fff43a3b773fff66b2666e7f444f7422f6b222663f0044301f5d3f0f",
  "44b0084431ffffff0f443g121/804210004210ffffff4042904446f400f25000f25044c65ebbffbf36f2b2",
  "004aff444f54004293226232f042101f5b1fffffff2a6233ffffff88ca9fa36232014ff033e23241409005",
  "421001f0fff9c8d801c01a2b66323762b20148ffcdcfdc0140922362320140101f591fffffff09401fffff",
  "ff01401080f0f400c05410c0544fc0d404c25400f05422e27f00c05e2ae677beeafef0c85fffffff00c0d6",
  "22f27700c05fffffff22e6f608c055ffffff00c054a8c898b9d999b8c898e8c898acca98a8f8d8a8c8d8a8",
  "c89aaaeebabffbbba8c89fefcfdca8c89afaefbaa8c898bff99fa8cc98a8c899ffffffa8c898aaeaba2262",
  "3232e2326262bf377333aafafa33f37333f33bffffff3773b3226a3f666f762262b22262322262323f7bff",
  "2266b22a6233ffffff22623fffffff00c01210c0f240c09244c656ffffff88c8da00c01a3bf73336e2b200",
  "c81f44cf5f00c09233f33300c0121fd91f00c49208c013ffffff11d113g121/aeebaffffff32e63fffffff",
  "26663222f67222e67222f63a2a66323f66b2226e3f666f7622f6b2aaeeba2f66f23f7f3f2266b26e6677ff",
  "ffff226632"]

/-- Packed bitset 45 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask45 : Nat := sunMask% [
  "ffffffe667ffbff7ffeeeeffffffffeeffffeefeffafeeff3effff3fffffbf7fff766fffbfffffa6ffffae",
  "6fffbf7fff27e7ff6ee6ffffffff377g126/7ffff76febfebffff66fefff7ffbff6fbffe2ffffeeffff67f",
  "efff2faff7bffff7fffbf6fffbffffaff66ffff7fffbfffffbfeafbffffffff7ffbffffffeg20/bfbeefff",
  "feefefffffefefffffffefffbfbfffffefffeabfbfaffffffaefafaffffffaffffag12/bbfffbfffffff77",
  "fff3ffffff7fffbffffffbbfffbffffffbbfffbffffff7fffffff7fffff7ffff3fffbbffffbbbffff3f7ff",
  "f3ffffbg12/3b7ffbfff7ffe66efebfeaff7377fbg12/eeeaffeeeefeffffffbefafabf7bfff6effeg12/b",
  "262fa3g168/bfbfbfffbfffffffbefebfffaeefffafefbbffffabbfffffffffebbfbffeffeg15/beffaabe",
  "bfbg139/7f7fffffffff6f2ffffffffa6f6g14/bff7ffbefafff7fffff6ffffe7f6ffa6g10/bg12/ef2fff",
  "fffffb7g11/77fffffffff7a6fffffffffa2fffa77ffffaafefaffffff36f2fbb37bff7e6ffeffffffe2f2",
  "fab377fbff7fffffffff2ee6fbffffff33g33/bfbfffffffbfffbfbg11/bfbfbg13/bfffbfbfffbfbfbfff",
  "ffffbg17/bg127/7g25/bfffffffff6ffbafefeg12/bbfffffffffebbfffab3f7fbfefffebffffff3fffaf",
  "ef6ffffffffbbg19/2fff777fff7f3ffe6feff76fafffffbfffffeg14/7f7fffffffffeefbffe67fff7f7f",
  "ff67fffffffag17/7ffeefffe7fe7fffbfffffff7ffa2fffe7eefffeffffffbf7fa7fffffb3ffff76effe3",
  "ff7fbabf7fefffffeffffffabefff3bf7fffffffffbfffbfff7g10/e6ff72e2ffffffffbff6fb77f6ffbbf",
  "bfb3aeefb76f2fff3fbffffffffbbfbfbb2fafbg12/7ff7g23/7ffeff7ffbfffffebf3ffb7f3fbe7f6ffe7",
  "f6ffaffafafbf6fab7f3fbb3fbffffffffbffbfbf3f3fba3fafbfffffff3f7fbaff3fbffffffb3g13/6fe3",
  "ffeff6f66fafff7ffeffffa6ff6ffafeffeff6ffbffffffbf7fffffffff2f76fabff6ffff76fa3f7ffffff",
  "fff6feffbffffff3f7g10/77fff7fe6fff667ffffffffeefefe7eg12/66fe76fefff77g10/766fefff7ffe",
  "eeffe7g11/6ff7ffffffff77g11/77g11/7ffbfffffff3fffff7fffffffffbfb7ffffffffbf77ffff77fff",
  "f3fffbf7fffff37ffbg13/bfffbffffffff7g130/7fffeg18/eff7fe67f7fffffffeffffff77fffef77fff",
  "fffffe676fffeff7fff767fe7f7fffffffff7ff7g17/7ffffffff7ff2ffffffffbff3fbebf6fffffaffebf",
  "afa3bfffa37f6ffb3fbfffffffe23f2fea3f2faf3f2fag12/2ff6ffffffff73fffbfff7ffffffff7ffffff",
  "fe6fffff7ffeef6ff7fffffefeeff7ee6fffffeg20/eef6ffefe6ffffffffefefff6ee6ffffffff7g17/bf",
  "effffbfbfbbffffbaefffaeeeaffaafffabbfffbbffbfbffffffffeffeabeafafbfffbfaeffebfffffafff",
  "fafaeffbffffffbbfffbffffffe666ff3fe2ff6a62fff7fbffbefefff7f3ffbffbffffffff37fffff77fff",
  "feefff236bffa2f2fff3f2ff3fffff33e7ff2ee2ffffffffb37g255/7ffeffffffffbff7fbbafefbfeffff",
  "bafefaba77fa3ff6fab77ffff67ffe37f6ffbbfefabf76fe3f7fff33fffa7ef6g14/"]

/-- Packed bitset 46 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask46 : Nat := sunMask% [
  "ffffffef6g11/eg21/bfffff3g11/bf7fff7fefffbfffffa7ffffffefffbf7fff27eg15/b7g132/7efefff",
  "fffff7effffffffbg13/efffff7ffeffffffff7fffff7fffffffffbffffaffeeffff7fffbfffffbffeg10/",
  "7ffbg55/efffbfbg10/bffbg11/bfbffffffbffffag12/bbfffbg19/7g15/bffffffbbg10/7g23/bffffbf",
  "bg10/3ffffbg12/bbfffbffffffefeg10/bg22/eeefffffffffbffbffbffbfffeeg16/aefff7g168/bfbfb",
  "g19/aeefffffefffffffeg15/bfffffeg15/bfffbfbfbfbg151/6fag32/befafffffffff6ffffeffeffa7g",
  "10/bg12/efaffffffffb7g24/efffffffffbffffbffffffbafefaffffffbeffffbbfbfffeeffeffffffeff",
  "ffag18/aefefbffffffbbg47/bg13/bg17/bfffbg17/bg17/bg153/bg12/bffffeg12/bg11/bfffffb7fff",
  "bfffffefffffff7fffafffeffffffffbg24/77g10/7g34/7f7g16/7g10/77fffffffbg20/effffefffffff",
  "bg10/bg36/eeffe3fffffabfffefffffeffffffabfffffbg34/72fbg21/bfbfb3ffffb76fffffbfbg15/7g",
  "16/7g29/eg12/bfffffffffbg12/effffafffffefffffffbg27/bfffffffbfffbeffffbfffffffbg13/efe",
  "ffffff6ffefbg11/bffffffafeffefffffbg18/2ffeffbffffffffefa7g11/7ffffbffffff3g13/7g10/77",
  "g29/7g64/7g12/7g22/7g18/7g10/77g16/7fffff7g30/7g170/eg11/ef77ffffffffeefffffeffffff7ff",
  "feff7g51/bg23/bffffbf7feffbffbffffffffbffaffb7fffbg18/bffeg35/eg26/7ffefffffeg20/effff",
  "fefeeffffffffeffffffefeffffffff7g24/bfbffbg17/eag24/efffaffafffffffffaefffbfffffefffff",
  "fag24/7fffffffff6b7efff7g16/bg11/37ffffff7fffffffff2fffffe3feg15/3ffff3efeffffffffb37g",
  "272/bbffffbffffffbafefabffffa3ffefab77ffff7fffe3ffefffbfefafffefeff7fff3ffffa7efeg14/"]

/-- Packed bitset 47 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask47 : Nat := sunMask% [
  "ffffffeff7g38/7g47/6ff7g143/7fffff6ffbffbfffff6g17/3fffffeg17/bg14/bg17/bfffffbffbg20/",
  "eg22/bg25/efffffbfffffefffeaffbfag18/effffeg12/bbfffbg12/3g30/bfffbffffff7g22/bfffffbf",
  "bg10/3ffffbg12/3bfffbffffffeffeffbffaff7ff7g17/bffeffeg11/effbffbfffefffeg15/7g197/eg3",
  "5/eg179/eg33/eg19/effbg26/effffffffbg24/bg23/bfefafffffffeffffbbfbfffefffeffffffeffafa",
  "g18/affefbffffffbbg43/bfffbg31/bfffbfbg15/bg17/bg127/7g25/bg17/eg12/bg10/ebffffabff7fb",
  "g17/afff7ffffffffbg20/2fffff7g14/7ffbg26/7g14/bg14/7ffffffffag17/7g11/7g59/7g47/7g11/6",
  "g20/7ff7fffbfbfb3ffffb7ef6fffbfbffffffffbffbfbg18/7ff7g26/eg11/ebfffffffffbg17/efffffe",
  "fffffffbg15/bg11/bfffffffbfffbeffffbfffffffbg13/6ff7ffefffff6g14/7fffffeg29/6ff6fffff6",
  "fffff7g26/7g412/eg23/eefffffeff7fffff7g17/7g29/3ffffffffbg14/bg13/efff7ffbbfbg11/2feeb",
  "f2fefff3g14/bff6fffffffffbfffffff7ffffffff7ffffffff6g35/eg47/6ffffffff7g17/bg11/bffffb",
  "fffffffffbffebfffabffffbg17/eaffbfefffffffbg21/bg24/7ff3ff7bf2g32/7g17/7ffbfffbf2fffbf",
  "3fffffffffbf7ff6ff2fffffffffbg259/effffffffbg20/efabffffa7fffffbg10/e3ff6ffbffefag12/b",
  "ffffa7ff6g14/"]

/-- Packed bitset 48 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask48 : Nat := sunMask% [
  "ffffffff6g11/eg23/eeg16/7ffffeeg17/efffff7ffff7e7fffff6fffffffff77g126/7ffff7g11/66g11",
  "/7g16/7g11/7bffff7g17/e6ffff7g12/bg10/7g48/efeg11/bfbg13/bg25/ag13/bfffbg31/bfffbfffff",
  "ffbg39/bg17/bg13/bfffbffffffffeg11/7ffbg31/efffbff7ffffeeg17/effbg411/2g33/efaffffffff",
  "fefffffffefff7g25/6fffffffff7g12/7g11/eg10/3fffbfffffffafefafffffff6f7fff37bfffe6ffeff",
  "fffffff3fafff7fbg15/6fbfffffff3g35/bg11/bg13/bfffbg13/bg11/bg27/bg185/bg17/3f7fbg13/3f",
  "ffafff7fffffffffbg24/77fffffffff7g13/bg22/7g12/bg10/7ffff7fffffffag17/7g27/3g21/ag13/6",
  "fffefff7g13/efffffffbfffffff7fffffffffbg25/3g21/bfbfbfffffbfffffffbfbg11/bfff7g19/7g23",
  "/7g17/3fffffffff7f7g11/afbfffffafffffff3fbg11/bfffff7fffffafbfffffff3f7fbfff3fbfffffff",
  "3g25/6g28/7g24/6fffff6fffff6g28/7g11/7ffffffeffff77g31/ef7g30/effeg15/7fffffffff7g35/7",
  "g29/7g17/7g219/ef77g26/eff7g30/7g11/eg11/bg17/afefffffff7f6fffffbfffffffefff2fff7f3fff",
  "ffefeg15/eg35/7g11/7g11/eg11/eg29/eg10/effffffeg57/ag13/bg10/effffffag39/bg12/7g11/76f",
  "ff7g29/7ffffff7fffffeg10/3f6g15/3effffffefffffffff37g258/eg19/bfffffffbfffafffffffff6f",
  "af77ffff77ffffff6fffbfefafff6feff7ffffffffafff6g14/"]

/-- Packed bitset 49 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask49 : Nat := sunMask% [
  "fffffffe7ffffff7ffffeg10/eg30/7fffffeg29/e7g143/7ffff7ffffffbffff76g11/6ffffe3ffffeeff",
  "ff7g11/7bffff7g18/7g17/bg69/efffffbfffffefffefffbfag23/eg26/7g34/bfffbg29/bfffffbg43/e",
  "6g11/77fbg14/eg23/7ffffeeg16/bfffbg193/eeeg35/eg22/eg263/7g11/6g10/efffefffffffafffaff",
  "fffffefffffb7ffffe6ffeg11/afbfffbg14/effbg55/bfbg15/bg13/bfffbfbg161/7g73/bfff7fbg17/e",
  "fff7g34/77g17/afffffbg22/7g12/bg23/ag17/7g11/7g22/eg14/eg17/efff7g47/7g11/7g17/7fffff7",
  "fffbfbfbfffffbfef7fffbfbg11/bfbg21/7g73/efffffffbg15/bfbfffbfffffbg17/bg27/efffff6g53/",
  "7fffff6fffff7g40/7g11/6g12/eg16/7g11/7g12/6fefff7g23/7g289/eg11/eg14/7g72/3g17/6fffffa",
  "g13/efffffffffbfffffffefff2fefff3fffff3g17/6g35/6fffffffffef6g23/eg21/ef6g23/6g49/efff",
  "bfffafffafffffbg14/effffffafafffffbg17/effeffbg27/3ffff62fffffffffefeg11/bg16/7g12/bff",
  "fef2fffbf3g10/e7ffffe2g269/eg31/afffffffff6feff7g12/6fffffefafff7g17/6g14/"]

/-- Packed bitset 50 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask50 : Nat := sunMask% [
  "ee6fffee66ff7ff77g19/eefefffff77f7fff7f7fffffff7fffffffff7ff7ff7fff7f7fff7fffffff6fe7g",
  "143/77fef66ffbfebffeff6ffffff7fffffffffe3ffefe67fff6f7fffffffff7b7fff7f7ffffeffafeefff",
  "ff77g13/afebg16/eefeffffffffeeffeffefefffffbg25/efffffbffffeeefffaffbfag18/eefffeg20/7",
  "fffff7fff3bg28/bbfffbg12/bbffffff7ffffffffbfffffbfbg10/7fffffbffffbg12/eeef7eeeefffbfe",
  "bff7ff7fbg19/bf37ag12/bffb7f6eef7g13/7ff3fbg158/eeg11/bg22/eeffffeg10/bg17/efeg22/eag1",
  "36/eeg17/effbg17/bfeeffffeffffefeffbg14/effbefeg23/eg15/e6ffeff7g33/abfffaffffff7effff",
  "bb7fff6e6fffffffff2feffag18/bffffbg14/effefeeffffbeffffffafffffffbg13/bfbfffffffbfefff",
  "ffbg13/bfffaeafag13/eeffeg141/7g24/7g13/bff77g13/bfffffffff7fbffffbfff77g22/7g26/7ff6f",
  "f6ff6g14/7ff7fffff7g20/6f6fffeff6ff7eeg15/7fffffffeeg29/77g58/7g11/77g34/7g10/e6g20/7f",
  "f7ffffffff3feffb7ef6fffbfbffffffff7ff7g21/eeg21/eefffeeffffebbff7fefffffbfff7bffffffae",
  "g14/7efffffffbff7fffff7faffffbfbff7fffff7bfffffffeffffffff7bg12/effefffff6ff7ffefffff6",
  "g14/6fffffeffeg26/7ff7ff7fe6g17/7ffeg137/effefffffefffff7ffefffffffff7g10/eg12/7ffff6f",
  "fffff7fffff7ffffefffff77ffff7ffffffffeff7fffffeg136/6ffefffffeg11/ag12/efffffffff7ebg1",
  "1/bf7fffffffffefffffafef7fffff7bg12/bffffbg18/ef7ffefbf37fffffffbg23/bf6f7efff7ffbb7bf",
  "fefeffffff2feabe27efbf37g13/bfe6g15/ef7fefff7ff3bffff7ff6febg23/3ffffffffefffbg10/bffe",
  "fe7af6g17/7feg18/eefefefffffffbffffeffffebffffbffffffbffbffabfffabffffbg12/efffffaffbf",
  "efffffffbfbfffffffffefffffffffbg12/eeeffeffffff7bf3ff7ff2g23/7fbg14/7bffeeeffffffafefe",
  "f2fe7bf3fffffffffee7ffefe2g269/effffffffbffffbffffffbfefffbffefabf6f7a7fffffbf7fffffff",
  "7f3ff6febffefag14/efffffe6g14/"]

/-- Packed bitset 51 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask51 : Nat := sunMask% [
  "ffffffeff6g27/efefffff7ff7fffff7g41/6g146/7ffeff6ffbffbfffff6g17/3ffeff6g17/bg11/effef",
  "feg20/effbg29/eg13/bg25/efffffbffffeefffffffbfag18/effffeg30/3g30/bfffbg12/bbg15/bffff",
  "fbfbg10/7g10/bg18/efffffbffbff7ff7fbg19/bf7g14/bffbffeeg19/7fbg159/eg11/bg23/eg35/eg17",
  "9/effbg20/efffffffffeffffbg14/effbg26/eg57/bfffafffffffeffffbbffffeeg10/effffag23/bg41",
  "/bg13/bfbg29/bfffbfbg161/7g41/7g14/bg16/bg27/7g149/7g59/7g47/7g11/6g20/7ff7ffffffff7ff",
  "fff7ef6fffbfbffffffff7ff7g50/efffffbfffffefffffbffffbffffffaeg15/efffffffbg10/bg16/bg1",
  "7/bg21/6ff7ffefffff6g14/6fffffeg29/7ff7fffffeg421/ag12/eg10/ebg11/bg11/efffffag10/bg17",
  "/bg27/3ffffffffbg28/efff7ffbbfbffeffffffff2feebf2fefff3g17/6g17/7ffffffff3ffffffff6ffb",
  "g36/bg10/bffefffbg19/7g44/bffffbffffffbffbffebfffabffffbg12/efffffaffbfefffffffbg21/bg",
  "24/7ff3ff7ff2g23/7fbg27/afefff2fefff3g11/7ffeff2g269/effffffffbffffbffffffbffffffffefa",
  "bffffa7g17/7ff6febffeg23/6g14/"]

/-- Packed bitset 52 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask52 : Nat := sunMask% [
  "effffffffeg35/7g50/eg395/3bg29/bfffbg12/bg24/bg10/7g23/effffeefffffbffbfffffffbg36/bff",
  "bffeeg21/bg171/bg23/eg197/eg20/bg20/efffffffffeg49/eg19/eg36/ebfffeffffff7effffbfffff6",
  "g66/bfffffffefffffffbg13/bfbfffffffbfeg41/eg145/7g41/7g14/bg44/7g149/7g107/7g11/6g20/7",
  "ff7ffffffff7fffff7ef6fffffbg33/eg22/effffeefffffbbffffefffffbffffbg23/eg35/bfffffffeg2",
  "2/effffffffeff7ffefffff6g14/6fffffeffeg53/7g140/eg14/7ffeg38/7g187/efffffeg11/bg12/eg1",
  "0/ebg11/bg28/bg43/bf3g37/efffffffffbg23/3g17/6g17/7feffffff3bffff7fffffbg74/7feg18/eff",
  "ffefffffffbffffeffffebffffbffffffbffbffeffffabffffbg12/eg18/bfbg32/effffeffffff7ff3fff",
  "ff2g23/7fbg39/3g287/eg29/efefffffe7g50/6g14/"]

/-- Packed bitset 53 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask53 : Nat := sunMask% [
  "ff7ffffe7ffffff7g46/7g35/e7g143/7ffff7ffffffbfffff6g16/e3ffffeeffff7g12/bffff7g18/7g14",
  "/bffbg136/7fffff7g33/bbg16/bg35/7g30/eefffffffff7ff7fbg23/eg12/bfffffeeeg18/7fbg158/eg",
  "35/eeg58/eg263/7g33/abfffaffffff7effffbf7fff6e6g33/bffffbg41/bg13/bfbg197/7g38/bg17/bg",
  "44/7g29/efffff7g14/7g29/ef7g36/eg29/7g107/7g11/7g20/7ff7ffffffff7fffff7ef7fffffbg62/ef",
  "fffeffffffeg10/bffffffeg16/eg35/bg17/bg27/efffff6g14/6fffffeg56/7ffeg379/7ffffffffeg24",
  "/eg10/ebg11/bf7g26/bg12/bffffbg27/3g32/bffffefffffffffbffeg20/3g14/bff7g17/7g14/7ff6ff",
  "bg23/3g50/7g44/bffffbfffffffffbffaffffabffffbg12/eg68/3fffff2g40/7bfffeeg16/bf3g287/ef",
  "fffffffbg17/bffffabf7ffb7fffffbf7g42/6g14/"]

/-- Packed bitset 54 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask54 : Nat := sunMask% [
  "fefffffefefffff7g29/7g53/7g423/bg16/bg308/eg35/eg315/eg40/ebfffafffffffeffffbfffffeeg3",
  "9/bg41/bg13/bfbfffffffffeg187/7g41/7g14/bg44/7g149/7g107/7g11/6g23/7g15/ef6fffffbg56/e",
  "efffeeg11/efffffbffffbg59/bg30/effefffffefffffefffff6g14/efffffeg56/7g140/effeg11/7ffe",
  "g20/eg17/7g41/7fffffeg145/eg35/eg41/bg17/bg23/efff3g47/bg23/3g17/7g17/7g20/bg74/7g21/e",
  "fefeg23/bffffffbffbffeffffag18/eg53/eeg13/3fffff2g23/7g17/bffeeg17/bf3g287/effffffffbg",
  "11/bffffffffefag57/6g14/"]

/-- Packed bitset 55 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask55 : Nat := sunMask% [
  "f7fffffc4ff5fffcdfffcdffffcffff6fff7ffffdg12/7ffffffff5ffffeeffefddfdffef7fefe6ff6ffff",
  "fff544f6ff44d5fffffff6eff6g123/5ffff5ffffffdffff46ffff4afffff4ffffe4g10/7g12/9ffff5fff",
  "ffcg11/66g16/7bg10/e3fffffffffaffdffffcg15/ef5d7ffe4g15/eeaf2fb7f9ffefff6fbe8dg22/4f0f",
  "f62fffffffffbf3b3f1fffff95ff9ffffffff7g14/dffdg22/d5g10/dffffffffbbg14/7ff1g13/9dfb3f3",
  "fffbfa6ff3ffffffff7ffbg14/cg14/afeeffaff7ffffecffefffffff2fff2f26ff2fffffffbg38/bffff3",
  "fff7fffffff7f7g17/7fffffffbfbbff7fffffbfffff3f3fff3f3b7g15/3f7fffffffbf3bg362/3fffbfb7",
  "ffbffffffff66fffffffff6fffeg19/6f6fbf37ffff6fffefbfffffff6faf377fbg14/66fbfffffff2f6fe",
  "ffffffffdff5g15/b9ff7fddg18/7f7fbf3f3dfdfffdfdfffd9dffffffff3fbbbg17/3ffffffffd99g122/",
  "1f79g20/c4f9fffffffffc6dg14/6fff6f95fdfff4fdff8cfdff3f7bg14/1fef0fff7d5fffffff0df9ffff",
  "ffffddfffffffdfff77fff5ff9ff5f7dffff6dg27/5fdffdfbfffffabfffffbfffffffff7ffffffaffffff",
  "fffdda9ffff7f3fa6g17/6g11/eg13/baff6g10/67ff6g14/67f6fffffff3f7ffff77g10/efb7f7f7g11/d",
  "ffffd3f9fecffffff5f4ffc5g12/baf6f3f6f3d9bffffffffad9fff6fff6g14/c5f6g19/3f3f7faffd5fff",
  "f9ffff2ffffffdff6f7dfffc4g13/2f7f3f3ffffffffdfd7fff9dff3f3bbf2faf3fffffff3e6f3ffc1d9ff",
  "fffff2c2b6fff59g11/bfff54g11/efffffcg10/7fffff7ffffffd9fffdfdfffccfffff6bfff76g28/c4bf",
  "f7fff7ff7ff7fffeffff67fefffffff6f6f7g17/eff6ffff77g10/eeefffff6fffeeffeg14/66fffffffff",
  "6fffeg25/5fffff6g29/7fffff6fff6fefffff7fffff7fff6g11/4fffff7g136/d9fb6ff3g19/dffd4ffff",
  "dg11/bff7fffaf55fffff5fdff9cfffffffbbfb6fb2g14/6ff3fffffff9cf9ff7f3b7fffff7fffebffff2f",
  "ffffabffffefffffeg13/7f7f7fffffbfffffffefffafff7f3b7f7feg17/7fffffffff7f6f6fffffffeeg1",
  "1/d5fff4cedff6f6fffffeg15/eeefff5dfdffffffffccedff6f6g15/7e6ffffe6fffffffff4c5fffbf9fd",
  "fbdffbfffefffffdfffedabffffdfcffccg12/bbfffbfbffdfffffcffffaeaffffffbag15/dfbg13/afcba",
  "fbfbg16/62fff77ffffefeg21/77bffff7ffffeeffffbebfff2f2fff373fffffffff36fffff62fffffffff",
  "3eag243/bfffbfffffffffeg11/efff7g25/6faf7g13/efffbfefafff6fefffffff3fefbfff6g11/6fe"]

/-- Packed bitset 56 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask56 : Nat := sunMask% [
  "g243/7g16/66g11/6g16/7g17/7fffffeg11/e6g28/eg18/eg48/bg36/ag16/bbg62/7g20/bg44/eg11/7f",
  "fbg35/bff7fffffeg14/bffeffbg515/bg14/66g13/eg21/6ffff7ffffffffefffffffff7fafff7fbg29/e",
  "g27/bbg28/bg17/bg11/bbg155/bg23/bg52/7bg16/efag16/bg21/77g46/7g19/bg34/7fbg46/bag35/eg",
  "28/bg22/3g30/bbg10/bg10/bg23/7g23/3g17/2g11/7g19/ag21/bfffff3fbfffafbfffffffff6fbg17/e",
  "ffffbg11/bffff6g28/7fffff7fffffffbg10/efffff6fffff6g28/efbg16/effff77g11/eg19/eff7ffff",
  "f7g11/eg11/effeg29/eg89/eg11/eg146/eg50/eff7fffff7fffffeg41/effffff3bg10/ebffff6fffffb",
  "bffffeg23/7g13/efffafffff3bffffeg53/7g11/7g23/eg23/6g16/eeg16/eg31/bg23/bg15/efffffeff",
  "fffffbg35/bg366/bfffffffffeg41/6fag15/efffffefafff6feg11/bg18/"]

/-- Packed bitset 57 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask57 : Nat := sunMask% [
  "fffffffe7ffffffeffffeg41/7ffffeeg29/e6ffffe6g137/7ffff7g11/66fffffbfffff6ffffe6g10/7g1",
  "2/bffff7g18/7g17/bg135/bffffff7g74/bg37/bfffffe6g11/7g17/eg16/eeffeff7ffffeeffefffffff",
  "afffefbg515/bfffbff7g11/6g10/efffeg19/effffff7ffffefffeg11/afbfffbg14/effbg87/bg167/7g",
  "95/efefff7g34/77g11/7fffff6g28/7ffffffbfffffag23/ag19/bg32/eg14/effeg14/eg33/7g37/bfff",
  "ffffff7fefff7g13/efef7fefffbg11/bfffefffeg15/7feg19/bf7fffeg13/7fffffffffef7ffffe6g13/",
  "eg25/bf7fbfbfffbffffffffe7ffffe7fbg32/76g17/eg10/7g30/6fffff7g40/7ffffffeffff7g12/eg22",
  "/6fffff7g12/efffff6g23/7g45/eg216/eg53/7fffff7g54/3g17/6fffffbfffffefffffeg23/bfffffff",
  "efffafffff3g23/7g21/eg13/7g11/7g23/eg17/efffef6g17/efffff6g15/bfbg11/eg11/bfffffffeffe",
  "eg13/bg14/effffffafffffffbg37/bfbg16/62fffffffffefeg28/7ffffeeffffffbfffef2fffbf3g10/e",
  "fffffe2g269/eg41/6feg15/efffffefafff7g17/6g14/"]

/-- Packed bitset 58 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask58 : Nat := sunMask% [
  "g243/5g11/dffff66ffffeffffff4g40/eg11/6g17/7bg10/eg18/eg17/ddg21/eag41/cg31/9g23/dg26/",
  "7g19/bbg172/bffff7g59/3ffffffbg16/3g379/bfffffbffffffff66g59/6fbff7ffbg14/77fbffffffff",
  "feg30/dfffffdg35/dfffffdg189/ef9g41/dfffefdg22/efdffffddg10/dg21/77g11/7g83/efffffffbf",
  "feg17/eg59/6g12/7ffff77g35/7fdg51/dg23/5g23/3fffffffdfffffffff2g11/7g23/3fbg15/dfffff3",
  "fbfffffbfffffffff6fffff3fbfffffffffefffffd9g11/bffff4g11/eg22/7g13/dffffcfffff6ffff7eg",
  "28/eg18/effff77g11/6g22/7fffff7g11/eg11/eg17/77g115/dg142/ddffeg25/ddg26/7g11/eg41/efd",
  "ffff3g11/efffff2fffffag29/7g17/efffff3fffffeg40/eg12/5ffffeedffff7g22/eeg23/6g16/eefff",
  "ff7g10/edg30/bg53/bg412/eg41/6fbg21/efbfffeg17/7g11/eff"]

/-- Packed bitset 59 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask59 : Nat := sunMask% [
  "g375/eg17/7fffff6g17/effff7ffffffffeg27/7feg19/bfffffb7ffbg70/bbg14/7g28/eg47/efffefff",
  "ffffefffefffffffefffeg517/bfffbfb7ffbffffffff6g34/eg11/efffeg11/afbfffbg14/7ffbg40/bg2",
  "49/eg23/7fffff6g30/efefff7g34/77g11/7fffff7g28/7g56/bff6g17/7g11/eg17/6g14/eg14/effeff",
  "fffffff7ffff77g17/7g19/bfffffffff7fefff7g15/ef7feg19/efffeg14/e7feg19/bf7fffaffffffffb",
  "ffff7g11/7fffff6g17/7g21/bf7bbfafffbfffffffff7fffff7fbg16/bg11/bfff76g11/efffffeg41/6f",
  "ffffeg47/effff7ffefffffffff6g22/6fffff7g41/77g81/eg177/bfbeffbg23/eg26/7g44/bg15/3bg10",
  "/efffff2fffffbbg10/eg17/7g13/efffffffffbfffffeg17/7g21/eg13/7g11/7g21/efeg21/ef6g17/6f",
  "ffff7g15/bfbfffffffbfffeg11/bfffffffeffeg29/eg13/bbg411/eg41/6feg21/efafffffeg15/7g14/"]

/-- Packed bitset 60 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask60 : Nat := sunMask% [
  "fe6efefe7ffffef7fefffffefffffffffeffffeffffffefeffffffff7fffff7ffffeeg29/66feff66g375/",
  "b7ffffb7fbbffffffff7g22/bg54/7g22/b67fefa6ffefffffeff77g13/effeffffffffefffffffeeffeff",
  "7ffffeeg16/bf7g513/a6ffbfb7ffbffffffff7g10/efffefffffffafffafffffffe6g10/e6g16/bfffbg1",
  "4/7ffbg19/eeffefefffeg10/bffefeffffeffffbfbbffffffffeg186/66g29/6feffefffffffbg15/7fff",
  "ff6g30/6fefff7g22/effffeffffff76fffffffffef6fffff6fffefeg16/7effff6g18/7g17/eg16/ebfaf",
  "fefbffff3fffffbbg15/eg17/eg30/7g17/3g15/bf3bbfffffffef7fefffffbfffffffff7fefff7g15/ef7",
  "fefffbg34/effeg19/af6fffafffffaffbffff7bffffffffef6fffff6g17/7g27/bg13/7fffff7bg15/76b",
  "fffffbffff6bfff76bg10/6g29/eg35/6ffffffbg21/7fbffff6feff7bbefffffffffeg11/bbfffffffff6",
  "effff7bg40/63g15/efeg11/7g15/efefffffeg17/7fffffefffeg31/6fffff6g135/b6ffafbefbaffffff",
  "ff7fbbg11/effffffffeffeg14/7g41/6ffbg15/2feff7ffefff3ffff72fefffffffff6ffffeag16/7ffff",
  "f7affffeg18/3g16/77g21/afffffafffffff2g11/7fffffbg17/efffffbg35/6fffff2g15/afafffbfffb",
  "fafafeg15/efefffbfffefbfag73/afbg11/3ffff72ffff7ffffefeg11/bg16/7afffeeg16/bf3g16/62g2",
  "56/eeg11/eg17/effffeg17/e6g10/eg18/7g10/efffffe6g14/"]

/-- Packed bitset 61 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask61 : Nat := sunMask% [
  "ff7ffffe7g47/7fffff7g35/66g381/b7fffff7g11/7g77/7g22/b7ffffe6ffeffffffff77g33/eefffff7",
  "ffffeeg16/bg515/bfffbff7g11/7g34/eeg10/eg17/bfffbg17/bg255/7g29/6feg63/efefff7g34/77g1",
  "1/7fffff7g28/7g36/eg29/7g22/eg17/eg30/7g17/7g15/bf3fbfffffffff7g17/7fefff7g15/ef7fffff",
  "bg34/effeg19/bfffffeg77/bg55/6g77/6g28/7g11/7ffefffffffffeg22/6effff7g42/7g259/bffeffe",
  "g23/eg26/7g44/bg15/3fffffffefff3fffff2fefffffffff6g29/bg23/3g17/7g35/6g11/7g23/eg41/6f",
  "ffff6g15/bfbg11/ag19/efffbg81/bg13/3ffff72ffff7ffffffeg28/7bfffeeg16/bf3g287/eg17/eg23",
  "/6g47/6g14/"]

/-- Packed bitset 62 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask62 : Nat := sunMask% [
  "fffffffefffffff7g29/eg10/7fffff7g35/67g381/bg41/bg54/7g622/bfffbg37/bfffafffffffe6g10/",
  "e6g38/bg19/eeffefefffeg20/effffbfbfffffffffeg187/7g34/eg29/eg36/7g27/eg54/6g66/7g22/eg",
  "17/eg30/7g17/7g15/bf7fbfffffffef7feg21/7g17/7g40/effeg19/bfffffefffffag121/efffff6g41/",
  "eg35/7g155/7g23/eg17/7fffffeg35/7fffffeg135/bfffbfffffeg35/eg14/7g44/bg15/3fffffffefff",
  "3fffff2feg32/7ffffffaffffeg18/3g17/7g27/afffffff6g77/7g21/bfbfffffffffafafeg21/bffffff",
  "fag73/bg13/3fffff2ffff7g35/7afffeeg16/bf3g287/eg40/eg41/efffffe6g14/"]

/-- Packed bitset 63 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask63 : Nat := sunMask% [
  "ff7ffffe7ffffeg24/eg23/7g35/66ffff66g376/7fffff7g89/7g623/7fffff7g11/7g10/eg24/eg10/eg",
  "17/bfffbg14/7ffbg40/bg213/77g29/6feffeg23/7fffff6g30/efefff7g34/77g11/7fffff7g28/7g36/",
  "eg17/bfbffeffffff7fffffbg16/eg17/eg48/7g17/7bbfffffffef7fefffffbfffffffff7fefff7g17/7g",
  "40/effeg21/7fffefffffafffffff7fffffffffef7fffff6g17/7g27/bg13/7fffff7g16/7g17/76g11/6g",
  "94/7ffffff6fefffffefffffffffeg22/6effff7g41/67g29/7g15/eg25/7fffffffffeg31/7fffff7g139",
  "/bffeg26/eg26/7g41/effbg15/3g11/3fffff2g17/eg23/eg23/bg17/7g21/efffffafffffff2g11/7g23",
  "/eg41/6fffff2g17/bfffffffffafafeg17/eg459/eg41/6g47/6g14/"]

/-- Packed bitset 64 in the quad geo6r05pos z certificate. -/
noncomputable def certificateQuadGeo6R05PosZMask64 : Nat := sunMask% [
  "fffffffeg25/eg22/7fffff7g35/67ffff77g384/bbg86/7g632/bg55/eg17/bg18/7ffbg19/eeffefefff",
  "eg10/bffffeffffeg204/7g29/6ffffeg29/eg36/7g22/effffefffffff7g11/7fffff7g22/7fffff6g66/",
  "7fffffbg16/eg17/eg48/7g17/7bbfffffffef7feg15/7fffff7g17/7g40/effeg25/efffffafffffff7bg",
  "10/6fffff6g17/7g27/bg13/7fffff7g24/bg10/6bg10/6g29/eg35/7g30/bffff7fffffbbefffffffffeg",
  "22/6effff7bg71/7g17/eg23/7fffffeg35/7fffff7g139/bffeffbg11/bg38/7g44/bg15/3fffffffefff",
  "3fffff2fefffffffff7g22/7fffff7ag23/3g16/77g27/afffffff2g11/7g23/efffffbg35/7g23/bfffff",
  "ffbfafafeg15/efefffbg95/3fffff2g11/eg28/7afffeeg16/bf3g287/eg17/eg22/e6g10/eg29/efffff",
  "f7g14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R05PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R05PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g3600/"])
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R05PosZMask2
private noncomputable def m4c0 : Nat := certificateQuadGeo6R05PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R05PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R05PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R05PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R05PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R05PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo6R05PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo6R05PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo6R05PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo6R05PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo6R05PosZMask13
private noncomputable def m14c0 : Nat := certificateQuadGeo6R05PosZMask14
private noncomputable def m15 : Nat := (sunMask% ["g3600/"])
private noncomputable def m16 : Nat := (sunMask% ["g3600/"])
private noncomputable def m17 : Nat := certificateQuadGeo6R05PosZMask15
private noncomputable def m18 : Nat := (sunMask% ["g3600/"])
private noncomputable def m19 : Nat := (sunMask% ["g3600/"])
private noncomputable def m20 : Nat := certificateQuadGeo6R05PosZMask16
private noncomputable def m21 : Nat := certificateQuadGeo6R05PosZMask17
private noncomputable def m22 : Nat := certificateQuadGeo6R05PosZMask18
private noncomputable def m23 : Nat := (sunMask% ["g3600/"])
private noncomputable def m24 : Nat := (sunMask% ["g3600/"])
private noncomputable def m25 : Nat := certificateQuadGeo6R05PosZMask19
private noncomputable def m26 : Nat := certificateQuadGeo6R05PosZMask20
private noncomputable def m27 : Nat := certificateQuadGeo6R05PosZMask21
private noncomputable def m27c0 : Nat := certificateQuadGeo6R05PosZMask22
private noncomputable def m28 : Nat := certificateQuadGeo6R05PosZMask23
private noncomputable def m29 : Nat := certificateQuadGeo6R05PosZMask24
private noncomputable def m30 : Nat := certificateQuadGeo6R05PosZMask25
private noncomputable def m31 : Nat := certificateQuadGeo6R05PosZMask26
private noncomputable def m32 : Nat := certificateQuadGeo6R05PosZMask27
private noncomputable def m33 : Nat := certificateQuadGeo6R05PosZMask28
private noncomputable def m34 : Nat := certificateQuadGeo6R05PosZMask29
private noncomputable def m35 : Nat := certificateQuadGeo6R05PosZMask30
private noncomputable def m36 : Nat := certificateQuadGeo6R05PosZMask31
private noncomputable def m37 : Nat := certificateQuadGeo6R05PosZMask32
private noncomputable def m38 : Nat := certificateQuadGeo6R05PosZMask33
private noncomputable def m39 : Nat := certificateQuadGeo6R05PosZMask34
private noncomputable def m40 : Nat := certificateQuadGeo6R05PosZMask35
private noncomputable def m41 : Nat := certificateQuadGeo6R05PosZMask36
private noncomputable def m42 : Nat := certificateQuadGeo6R05PosZMask37
private noncomputable def m43 : Nat := certificateQuadGeo6R05PosZMask38
private noncomputable def m44 : Nat := certificateQuadGeo6R05PosZMask39
private noncomputable def m45 : Nat := certificateQuadGeo6R05PosZMask40
private noncomputable def m46 : Nat := certificateQuadGeo6R05PosZMask41
private noncomputable def m47 : Nat := certificateQuadGeo6R05PosZMask42
private noncomputable def m48 : Nat := certificateQuadGeo6R05PosZMask43
private noncomputable def m48c0 : Nat := certificateQuadGeo6R05PosZMask44
private noncomputable def m49 : Nat := certificateQuadGeo6R05PosZMask45
private noncomputable def m50 : Nat := certificateQuadGeo6R05PosZMask46
private noncomputable def m51 : Nat := certificateQuadGeo6R05PosZMask47
private noncomputable def m52 : Nat := certificateQuadGeo6R05PosZMask48
private noncomputable def m53 : Nat := certificateQuadGeo6R05PosZMask49
private noncomputable def m54 : Nat := certificateQuadGeo6R05PosZMask50
private noncomputable def m55 : Nat := certificateQuadGeo6R05PosZMask51
private noncomputable def m56 : Nat := certificateQuadGeo6R05PosZMask52
private noncomputable def m57 : Nat := certificateQuadGeo6R05PosZMask53
private noncomputable def m58 : Nat := certificateQuadGeo6R05PosZMask54
private noncomputable def m59 : Nat := certificateQuadGeo6R05PosZMask55
private noncomputable def m60 : Nat := certificateQuadGeo6R05PosZMask56
private noncomputable def m61 : Nat := certificateQuadGeo6R05PosZMask57
private noncomputable def m62 : Nat := certificateQuadGeo6R05PosZMask58
private noncomputable def m63 : Nat := certificateQuadGeo6R05PosZMask59
private noncomputable def m64 : Nat := certificateQuadGeo6R05PosZMask60
private noncomputable def m65 : Nat := certificateQuadGeo6R05PosZMask61
private noncomputable def m66 : Nat := certificateQuadGeo6R05PosZMask62
private noncomputable def m67 : Nat := certificateQuadGeo6R05PosZMask63
private noncomputable def m68 : Nat := certificateQuadGeo6R05PosZMask64

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [37177, 219406, 9074, 22455, 22422, 83531, 37841, 265, 219463, 100653, 52947, 49472, 22848,
    222143, 144823, 167, 33581, 104124, 50756, 214852, 100686, 34198, 22535, 31050, 118888,
    235925, 158922, 214880, 9519, 80249, 9422, 129925, 127316, 419, 225985, 48270, 82113, 164478,
    246954, 164455, 85338, 256237, 120028, 50265, 41076, 219507, 297199, 226017, 241985, 22956,
    55161, 143043, 9958, 188637, 37240, 256856, 276157, 109629, 91623, 265242, 226007, 163064,
    9705, 240150, 271080, 307423, 119703, 41048, 120235, 302534, 64665, 76855, 100354, 91772,
    215145, 250428, 219677, 28126, 28353, 64149, 49577, 55886, 236066, 316190, 112012, 37340,
    10396, 170331, 23040, 63786, 64484, 183531, 37587, 203596, 345728, 64301, 75981, 206073, 984,
    102222, 129448, 55906, 232145, 250798, 76159, 100784, 10300, 127480, 40470, 55422, 100338,
    195249, 247057, 80798, 144856, 55831, 34470, 164511, 111998, 144697, 195265, 764, 86040,
    118002, 109719, 99618, 100969, 81044, 160505, 56036, 56065, 934, 51115, 101095, 1071, 131670,
    89520, 101400, 113804, 35611, 76805, 76610, 129461, 56030, 63818, 55704, 1659, 252662, 91012,
    221480, 170397, 77195, 82230, 1371, 111114, 198150, 230018, 262175, 154298, 65977, 159394,
    243133, 43089, 65183, 206421, 117904, 24346, 100580, 65799, 243434, 90050, 200309, 222515,
    262319, 128124, 66578, 24425, 290787, 154130, 165417, 272857, 236294, 2709, 11829, 185296,
    260817, 65596, 332918, 236803, 147028, 232686, 243767, 262302, 51220, 202568, 57780, 2603,
    147105, 11683, 2677, 265367, 56393, 13066, 258726, 151985, 220076, 249093, 131182, 83827,
    195340, 320534, 130038, 12429, 185374, 269950, 38021, 147354, 104709, 176503, 197874, 147791,
    121572, 132299, 215376, 57953, 137622, 154211, 287252, 271156, 81122, 103841, 120709, 215700,
    57008, 57046, 236229, 11310, 28274, 80931, 303852, 104877, 50655, 56633, 56646, 12539, 136250,
    15259, 186167, 101251, 240832, 185711, 189129, 14481, 250514, 130531, 181594, 43402, 110078,
    128330, 14632, 176945, 111282, 173534, 173887, 68721, 4726, 38908, 4089, 153938, 67059, 12727,
    263100, 122637, 278009, 82456, 66327, 114847, 243836, 106666, 172745, 165887, 78733, 105814,
    290189, 248749, 84385, 293293, 190191, 237328, 58621, 297534, 24985, 163662, 37473, 170530,
    98799, 56375, 122878, 136601, 104014, 144990, 284322, 136261, 112418, 92282, 243522, 92978,
    145921, 110024, 276215, 164079, 153787, 58778, 307545, 86349, 12629, 181581, 230074, 43311,
    66772, 176884, 267478, 93724, 159472, 39410, 13396, 233005, 106095, 176605, 159238, 243387,
    58357, 15419, 257900, 161759, 105455, 57381, 78378, 211085, 226617, 138204, 306015, 67907,
    162418, 159529, 297741, 196832, 118084, 243915, 2934, 159581, 14792, 173559, 106381, 30492,
    105538, 211992, 118360, 161803, 121817, 138284, 110266, 207517, 166445, 41914, 114777, 42818,
    303639, 39616, 89832, 253097, 166954, 215935, 290978, 256948, 43668, 77664, 41936, 257387,
    285203, 32552, 42957, 105682, 285221, 171663, 78709, 305923, 165906, 81595, 67378, 183692,
    281501, 68456, 195546, 93420, 165965, 30292, 207356, 303886, 340022, 105880, 24248, 220391,
    188839, 15185, 58042, 92994, 248958, 153188, 267558, 132394, 176589, 192312, 155963, 51952,
    235099, 58312, 247575, 181772, 271197, 118291, 12669, 207467, 267604, 24595, 58457, 67868,
    260839, 37435, 135048, 209323, 267620, 128456, 343973, 215552, 93936, 166872, 191723, 48789,
    87297, 105489, 12683, 37467, 112811, 177364, 114685, 207498, 48829, 309733, 106394]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [220255, 219863, 67096, 77608, 32489, 67222, 24755, 177439, 32530, 172839, 84361, 230743,
    225177, 287368, 176697, 115451, 172926, 114904, 137911, 272882, 105824, 284648, 136786, 59123,
    243753, 105893, 181637, 14181, 203895, 192433, 159726, 197039, 306241, 115667, 294019, 278908,
    331267, 319206, 263519, 69231, 115821, 249594, 335537, 296929, 198342, 266431, 163173, 100116,
    233125, 361139, 267791, 260964, 346776, 275941, 304032, 350042, 5078, 177959, 312042, 340807,
    315242, 272297, 16098, 278056, 116156, 295297, 346804, 328413, 348239, 148728, 348245, 90609,
    257145, 300750, 113945, 69964, 54700, 192809, 212177, 278065, 273135, 253842, 308693, 148938,
    315337, 308973, 107405, 107416, 216660, 70180, 167328, 257983, 192950, 309226, 222863, 224224,
    334451, 348293, 5668, 227477, 223912, 149083, 78996, 220497, 208109, 300833, 175948, 16771,
    320783, 247713, 172951, 16841, 263950, 113246, 272392, 157148, 294158, 276301, 211596, 276704,
    320878, 300389, 107725, 70704, 190587, 190595, 244644, 157302, 314926, 18470, 35130, 18527,
    338055, 96082, 60436, 187483, 319575, 293383, 268914, 356927, 275144, 318638, 320434, 349644,
    286137, 141094, 259920, 335022, 150538, 248289, 325434, 212952, 324839, 286971, 347497, 36826,
    273998, 201893, 131284, 346994, 314769, 72953, 61055, 234159, 204916, 353515, 200581, 325044,
    199042, 224647, 154964, 323879, 288253, 308786, 61397, 19200, 277271, 150624, 347016, 8325,
    96717, 361158, 298726, 46597, 153224, 8360, 8394, 298765, 150698, 231894, 335845, 213069,
    133045, 320328, 218099, 292265, 258408, 316600, 347028, 245756, 8702, 174843, 347052, 224672,
    292381, 260131, 172323, 279556, 144660, 187586, 213137, 19757, 158659, 162382, 125644, 158686,
    347074, 347099, 255000, 332206, 169093, 269318, 33136, 266791, 284810, 335393, 97069, 286336,
    190997, 218327, 47088, 49225, 180035, 275823, 286428, 73510, 125868, 335949, 218359, 284052,
    237494, 284074, 321154, 303346, 184096, 125949, 20153, 153874, 61738, 245978, 361180, 163977,
    234311, 73634, 169260, 221224, 350339, 169336, 175020, 180128, 262872, 61895, 20264, 126085,
    73783, 218669, 73832, 304678, 252507, 191104, 342933, 110758, 318009, 110771, 195973, 324045,
    327834, 20401, 260306, 255317, 62315, 347149, 335379, 180377, 231094, 230489, 269626, 188207,
    20656, 62443, 344177, 361198, 347159, 213378, 336610, 328123, 129155, 197526, 275010, 299192,
    199702, 352451, 223372, 225612, 136041, 119490, 108996, 288882, 353253, 288917, 113550,
    188321, 21730, 277835, 296344, 173025, 286687, 293820, 142726, 172650, 265154, 188419, 169673,
    277908, 188437, 276133, 246764, 219264, 344763, 345459, 142777, 113637, 331224, 293055,
    181234, 126758, 304919, 281462, 133478, 129297, 133519, 314462, 181271, 126881, 314938,
    169903, 103733, 103759, 210595, 22234]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9070]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 30 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9070]
private theorem eq3 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4c0 : List Nat :=
  [257023, 57, 75400, 75471, 52741, 159, 50718, 71, 169965, 9177, 164245, 48234, 163214, 54884,
    75694, 104107, 29889, 30043, 127269, 145406, 33638, 242777, 246932, 104141, 31083, 340, 63348,
    131707, 37660, 23328, 9428, 63737, 100940, 119933, 63317, 34841, 31276, 246964, 235967,
    154044, 23216, 301652, 83160, 281735, 54386, 219414, 76204, 50989, 111275, 22934, 155262,
    119884, 219503, 164423, 31226, 77948, 145365, 260724, 274758, 202449, 117996, 38414, 53997,
    188678, 153565, 137228, 34449, 1351, 88877, 76383, 117825, 64650, 76672, 225699, 38346, 9785,
    120607, 48459, 55795, 257070, 1616, 111516, 64227, 275101, 55316, 258542, 35351, 48388,
    103988, 63957, 241191, 10231, 23267, 89438, 30065, 303380, 127581, 146800, 10373, 34362,
    56548, 81317, 317092, 109849, 120723, 136968, 251614, 23834, 51323, 111126, 235665, 37624,
    82382, 181372, 237903, 76284, 203603, 82143, 214383, 197636, 31638, 134649, 134908, 98640,
    92806, 104700, 263353, 160915, 51693, 103449, 136684, 24279, 197346, 55728, 101104, 222230,
    104421, 104490, 23388, 266021, 236611, 127701, 76845, 88682, 173239, 164622, 240223, 41311,
    11124, 164793, 282528, 226250, 197716, 50338, 87145, 161629, 164985, 41675, 145819, 51801,
    147341, 100027, 207150, 147761, 76986, 236252, 223645, 42416, 57324, 243577, 171447, 144552,
    87646, 211946, 111357, 4297, 105073, 51696, 10112, 111559, 170292, 248901, 152017, 1286, 1313,
    104402, 196742, 98639, 114178, 265355, 65406, 172875, 25231, 92154, 81233, 197920, 196799,
    145884, 121413, 57831, 203676, 121054, 183225, 155594, 166219, 38847, 11330, 315190, 251748,
    12471, 53412, 144969, 181450, 201660, 57234, 319139, 3568, 122940, 242363, 154319, 226573,
    31788, 118247, 68093, 106442, 226480, 219900, 67140, 266977, 173914, 275308, 341882, 170891,
    230137, 34404, 166487, 105721, 200973, 145730, 263021, 39706, 220362, 3137, 262731, 114969,
    247657, 24195, 251544, 15578, 31291, 1030, 22904, 1208, 1153, 28749, 215094, 153578, 114158,
    10089, 159389, 119086, 35874, 243255, 98771, 93512, 42174, 134960, 170702, 219776, 290845,
    197822, 28227, 3455, 232611, 49695, 77420, 121952, 109944, 262332, 85953, 38859, 283026,
    195437, 188999, 14256, 15270, 66666, 135160, 13228, 128271, 114491, 58139, 200227, 13345,
    247563, 43317, 237123, 261914, 14431, 231775, 196224, 222547, 295161, 281796, 186032, 176911,
    13445, 106173, 48747, 256337, 145985, 191958, 192181, 106252, 243621, 215846, 58492, 198014,
    114592, 261514, 262339, 42607, 132093, 106349, 112835, 132123, 290959, 232926, 221867, 67112,
    68199, 68213, 115402, 192031, 248721, 14944, 146045, 326548, 191760, 24848, 114824, 77691,
    316394, 247634, 67306, 152277, 190343, 225188, 12870, 166621, 90397, 15071, 236339, 183553,
    122824, 81602, 3155, 128624, 67471, 43756, 39118, 276461, 100001, 128642, 103015, 32139,
    101846, 318251, 197047, 303889, 251214, 87742, 4886, 107026, 330804, 4975, 285459, 216321,
    282551, 207781, 113122, 237774, 204130, 216509, 271398, 16165, 263711, 257713, 343106, 340330,
    253808, 164120, 347234, 335234, 318768, 26106, 270405, 333859, 248828, 301980, 332600, 306492,
    124770, 189651, 338310, 85805, 356383, 257319, 345226, 234111, 350905, 347303, 298627, 277212,
    264398, 231886, 155133, 8470, 168908, 73253, 73365, 338355, 162301, 310280, 141518, 288390,
    323962, 133108, 281724, 194368, 150977, 97176, 236721, 174971, 174990, 306909, 47216, 317881,
    279099, 347319, 304615, 237722, 347336, 301412, 102060, 274991, 351311, 136486, 199300,
    326226]
private theorem eq4c0 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 3, 4) (1, 1, 0) c4c0 =
  m4c0 := by decide +kernel
private noncomputable def c4c450 : List Nat :=
  [316301, 113373, 189811, 351475, 218854, 326968, 323013, 310838, 264824, 117328, 111427, 264936,
    255576, 126597, 307180, 110976, 357804, 194841, 286657, 333290, 74880, 75002, 176206, 75009,
    331204, 109168, 111811, 200043, 229857, 321624, 182933, 27353, 30898, 182948, 197237, 333673,
    182961, 360892, 48134, 270939, 118876, 311524]
private theorem eq4c450 : m4c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 3, 4) (1, 1, 0)
  c4c450 = m4 := by decide +kernel
private theorem eq4 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 3, 4) (1, 1, 0) (c4c0 ++
  c4c450) = m4 := (fastChain eq4c0 eq4c450)
private noncomputable def c5 : List Nat :=
  [88363, 29808, 75500, 35264, 63197, 110, 172815, 48201, 146652, 22550, 119990, 104170, 158938,
    54983, 270196, 170210, 9337, 63335, 37316, 109973, 35628, 41182, 92648, 22687, 63749, 98514,
    104375, 321448, 127245, 111885, 75907, 22749, 53969, 89918, 56197, 56238, 80776, 64737,
    112110, 52784, 51886, 137853, 216159, 113789, 265792, 91654, 320521, 104943, 37902, 135069,
    23814, 114339, 51134, 215160, 219573, 27891, 243244, 161268, 219952, 87208, 35973, 48709,
    4428, 101737, 58279, 34585, 110217, 78587, 52089, 190305, 110299, 68294, 112920, 302608,
    82300, 25044, 173313, 328723, 178021, 314847, 178085, 100191, 223975, 334160, 315949, 142643,
    200023, 75042, 49845, 342231, 143004, 113729]
private theorem eq5 : m4 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [49469, 83080, 35264, 75500, 63187, 110, 146652, 30998, 9305, 22550, 127245, 104170, 119990,
    9255, 250, 33616, 229981, 85524, 37316, 99562, 9337, 134074, 54982, 183155, 51158, 181357,
    31177, 104397, 98514, 155534, 279055, 22687, 52548, 113789, 89918, 56224, 114339, 23368,
    38759, 184615, 10900, 309296, 35641, 38552, 321448, 297313, 2104, 11913, 111885, 34882, 80327,
    56117, 56197, 104943, 80776, 75828, 215160, 104498, 64736, 52784, 203624, 10366, 966, 91886,
    38418, 202487, 163247, 103862, 236673, 51886, 137853, 216159, 67350, 75907, 265792, 28036,
    135069, 100926, 91054, 23894, 252617, 183837, 219952, 224329, 222043, 50367, 138019, 130445,
    80687, 197956, 195347, 122006, 25431, 290850, 43294, 43370, 35810, 13408, 3684, 34585, 58389,
    144536, 89805, 219837, 213816, 78587, 148304, 86377, 4194, 68294, 216107, 50028, 68889, 77835,
    302608, 39133, 121901, 25044, 173313, 328723, 314847, 257170, 178258, 356443, 100191, 250020,
    8151, 37494, 150936, 169085, 174910, 275612, 53816, 286469, 250679, 357861, 255595, 189900,
    142643, 200023, 75042, 175301, 183798, 118850]
private theorem eq6 : m4 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38, 50205, 261387, 29808, 34145, 63105, 35264, 27442, 48201, 127245, 191, 169983, 63335,
    270196, 54983, 35628, 9337, 172815, 33616, 34272, 63498, 56224, 109973, 250457, 27891, 34882,
    104397, 104939, 104952, 37902, 51134, 104375, 219932, 55670, 31618, 203624, 137853, 4428,
    216159, 265792, 91654, 320521, 120529, 56197, 1569, 98514, 135065, 23245, 89343, 50276, 38758,
    297392, 243244, 161268, 152731, 171246, 185283, 206109, 121115, 162757, 25431, 105121, 222392,
    290850, 258774, 145950, 58279, 34585, 58958, 68788, 173313, 360117, 287405, 178021, 178085,
    182008, 216627, 100191, 248142, 325522, 155029, 223975, 315949]
private theorem eq7 : m4 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [261387, 29808, 63107, 35264, 75500, 191, 9255, 169983, 33616, 229981, 9926, 219440, 63334,
    55670, 119950, 162345, 51079, 214924, 183155, 63749, 80776, 104952, 215160, 100866, 109973,
    309296, 91886, 100256, 56117, 56224, 38758, 250457, 35628, 27891, 103862, 34882, 75907,
    120529, 1569, 104943, 23814, 114339, 89343, 76651, 184615, 10900, 10726, 89954, 28987, 2616,
    138019, 261894, 11917, 144709, 102733, 216159, 67350, 98454, 129422, 91654, 135065, 31342,
    23894, 56049, 64737, 966, 183837, 65050, 243244, 65839, 222043, 130445, 185283, 206109,
    143311, 122006, 35973, 105121, 114432, 290850, 43370, 202613, 77584, 52046, 148304, 39088,
    171645, 173605, 93350, 50028, 171698, 114929, 68435, 39731, 39133, 121901, 192239, 224490,
    293931, 360117, 178029, 314847, 16185, 178085, 357997, 100191, 103260, 248142, 141032, 260047,
    250020, 8151, 311301, 37494, 152612, 346137, 340076, 174910, 275612, 33194, 97319, 218603,
    292622, 153094, 62048, 315949, 50155, 47853, 248877, 175235]
private theorem eq8 : m4 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [90905, 257023, 57, 75400, 75471, 50718, 169965, 127269, 99562, 83149, 9255, 33616, 119950,
    30047, 22712, 37316, 63348, 50746, 246932, 229981, 76204, 83160, 104141, 9452, 9469, 52548,
    246964, 85524, 63317, 129901, 119933, 54982, 173111, 54386, 146709, 197611, 219503, 22934,
    134074, 267257, 146697, 31177, 274758, 155101, 183155, 137228, 297372, 143104, 38414, 9649,
    56117, 80776, 53997, 56224, 188678, 184615, 111516, 117825, 111076, 114135, 98454, 136684,
    1564, 104952, 48459, 75828, 55795, 51158, 241191, 202449, 173239, 10900, 309296, 120607,
    215160, 164622, 64227, 966, 35641, 91886, 104943, 23814, 222230, 23465, 64189, 55316, 10366,
    50445, 226530, 81317, 109849, 105073, 251614, 114339, 104421, 131774, 23894, 37624, 104498,
    76845, 145525, 237903, 183837, 76672, 191827, 138019, 261894, 129588, 145817, 103862, 31283,
    51323, 248901, 152017, 64523, 127701, 23267, 104406, 134649, 38418, 64809, 114178, 77255,
    89964, 226250, 196799, 219776, 50367, 130445, 57831, 203676, 155594, 51801, 197867, 105121,
    15270, 236307, 43370, 77572, 279835, 226480, 323621, 216107, 200963, 4299, 251544, 57638,
    120723, 51696, 135065, 120571, 1153, 28749, 31342, 266021, 170514, 297409, 35874, 219975,
    49613, 112345, 349936, 42033, 134960, 56353, 297313, 222043, 145884, 243447, 121413, 28227,
    41675, 49695, 195347, 86408, 201468, 11330, 315190, 183547, 12471, 165555, 195437, 105145,
    14256, 144709, 138460, 24585, 203143, 145950, 2763, 226573, 35810, 13408, 303759, 148269,
    48747, 54135, 128468, 243621, 148138, 191968, 130015, 290945, 219900, 294997, 68197, 165826,
    170891, 230137, 67350, 114879, 112963, 156531, 198100, 12903, 77835, 39133, 165120, 1288,
    114158, 98771, 243323, 197822, 235767, 206109, 65557, 122006, 330891, 102985, 222315, 114491,
    176862, 261914, 281796, 243565, 161685, 176911, 13445, 4543, 4552, 148011, 39513, 216019,
    191958, 165663, 261514, 210879, 68669, 289281, 13629, 53472, 42765, 78563, 221867, 148304,
    266120, 176651, 232946, 67140, 173226, 14889, 14944, 146035, 39102, 226690, 152277, 12870,
    118410, 231246, 166621, 15071, 181841, 247657, 121901, 284578, 128642, 115608, 15578, 4312,
    293931, 99091, 77933, 303889, 352976, 330804, 186427, 222702, 216321, 202766, 15969, 261005,
    210953, 314847, 282563, 16165, 312090, 16185, 192818, 167256, 335234, 248828, 282914, 306492,
    36666, 227876, 295452, 101994, 187397, 235300, 254662, 351400, 124770, 286050, 235334, 141032,
    292201, 258303, 189651, 338310, 270996, 337286, 153842, 345226, 234111, 335025, 259970,
    351770, 72924, 250020, 86208, 305559, 53702, 37494, 303063, 339526, 73279, 90833, 174910,
    323962, 340081, 133108, 125686, 134503, 280988, 275612, 205206, 174971, 174990, 284097, 61661,
    229279, 292570, 347319, 304615, 53816, 292622, 292631, 102060, 338963, 133220, 286469, 108072,
    189819, 351475, 218844, 97631, 255355, 250679, 323013, 349205, 234529, 321278, 21438, 255578,
    126597, 277750, 307180, 199851, 234746, 126690, 277821, 74888, 74902, 349797, 75002, 176206,
    50155, 21833, 248877, 109168, 111821, 200043, 175235, 175301, 183798, 182948, 333673, 118850]
private theorem eq9 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [52741, 83080, 49469, 110, 71, 75694, 164245, 54884, 119990, 30998, 63187, 9305, 250, 127245,
    242777, 104170, 9337, 82050, 22550, 31276, 145406, 27688, 275, 34841, 38393, 40883, 23328,
    63737, 23216, 9177, 22687, 145365, 301648, 29889, 31083, 113789, 9428, 348, 164423, 63597,
    861, 261452, 37660, 117771, 160915, 235665, 10231, 206009, 181357, 279055, 34362, 235967,
    31226, 136968, 1030, 23368, 104490, 23388, 257070, 55860, 30065, 10373, 38552, 164793, 2104,
    163247, 263327, 283026, 38346, 22609, 9785, 120529, 28048, 48388, 260724, 197346, 55728,
    23834, 1616, 117996, 10880, 146800, 219717, 282528, 265355, 87145, 230689, 190203, 202487,
    80687, 236673, 230878, 121952, 104700, 258554, 102655, 12005, 223645, 201660, 13228, 137853,
    211934, 105721, 75907, 35351, 52913, 258496, 80327, 10112, 111126, 64736, 196742, 50338,
    42174, 197920, 290845, 200897, 317007, 135102, 128139, 92001, 262332, 85953, 38859, 226389,
    53412, 105118, 147822, 251060, 66666, 200227, 243577, 250465, 118247, 58389, 224352, 106252,
    216036, 219837, 48603, 132121, 144552, 78587, 122540, 32510, 78645, 24848, 316394, 32111,
    122804, 236339, 39706, 3155, 67471, 43756, 39118, 165115, 173313, 209383, 251214, 4925,
    207781, 271398, 70067, 253808, 164120, 347547, 257170, 26106, 237441, 262418, 256554, 99262,
    60369, 187507, 104074, 308114, 350905, 61412, 298839, 8659, 162301, 252149, 150937, 34696,
    194368, 174924, 97198, 229234, 136486, 264936, 255818, 74955, 299316, 331204, 200023, 316346,
    270939]
private theorem eq10 : m9 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22260, 54776, 82039, 119, 37552, 49469, 27474, 75694, 82091, 110, 163214, 75712, 82050, 250,
    38393, 242777, 275, 34841, 242945, 22687, 40883, 75616, 29889, 127289, 9428, 242826, 117771,
    160915, 164423, 225849, 117996, 27891, 109656, 251596, 235967, 113781, 75883, 127558, 56135,
    23388, 237115, 219554, 10373, 283026, 214838, 22609, 9785, 1569, 249244, 104490, 50949,
    235665, 55677, 55860, 146800, 197404, 219717, 2293, 102833, 118046, 42172, 35753, 200897,
    2104, 202487, 230878, 243517, 201660, 110192, 43756, 63879, 23656, 10112, 28048, 48388,
    111126, 91910, 89583, 64736, 91737, 50915, 31830, 155786, 197920, 32236, 133993, 83687,
    135102, 128139, 223645, 77034, 200227, 224352, 48603, 78645, 203823, 225921, 29350, 15072,
    112986, 39706, 130569, 3155, 50047, 48957, 192239, 173313, 237445, 256554, 228750, 335762,
    150669, 305688, 34696, 191502, 229234, 49252, 37797, 213205, 310329, 255818, 333686, 200023,
    347950]
private theorem eq11 : m9 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [261387, 63107, 52741, 27474, 71, 164245, 242799, 48234, 163214, 75694, 9132, 54884, 219440,
    9285, 191, 214838, 31083, 9177, 169983, 34841, 37660, 63334, 340, 146677, 9428, 23328, 50884,
    197265, 119884, 145406, 214924, 31276, 260724, 219414, 63737, 301652, 117996, 861, 89281,
    35351, 38346, 162345, 160915, 181372, 27891, 279055, 40482, 235967, 75907, 164423, 103988,
    1030, 23388, 100866, 237115, 76383, 56049, 164793, 282528, 77279, 317092, 283026, 57234,
    34882, 242826, 31226, 51693, 120529, 1569, 136968, 197346, 23834, 170292, 76237, 257070,
    235665, 88682, 76651, 250457, 76285, 134908, 87145, 102833, 92154, 2616, 11913, 77034, 243577,
    159591, 192031, 341882, 105721, 4837, 9785, 77948, 24279, 10112, 104490, 153578, 64737, 82382,
    146800, 10373, 196742, 99927, 119086, 50338, 81233, 197920, 235507, 28987, 290845, 109944,
    38859, 215368, 223645, 42416, 181450, 13228, 128271, 290850, 192154, 13345, 210183, 66788,
    203790, 118247, 224352, 359010, 111298, 132123, 106442, 203823, 326548, 24848, 166487, 122804,
    236339, 122824, 81602, 174027, 3137, 3155, 92500, 128624, 276461, 24205, 48957, 251214,
    207781, 178029, 44187, 263711, 253808, 164124, 26106, 270405, 202926, 343335, 350873, 249005,
    350905, 260047, 311301, 298835, 218121, 73253, 34696, 61608, 97198, 47216, 130841, 213205,
    163985, 136486, 113373, 218854, 326968, 310838, 142595, 74985, 321624]
private theorem eq12 : m9 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22260, 54776, 91374, 63107, 52741, 119, 49469, 242799, 27474, 95, 71, 163214, 214838, 9132,
    34841, 302012, 40883, 275, 235967, 242945, 50884, 191, 27688, 9285, 146677, 127096, 9428,
    158941, 242826, 48296, 200169, 162345, 225849, 76285, 251596, 51079, 75883, 27891, 98509,
    85701, 22609, 120529, 50949, 237115, 197404, 1777, 2293, 102833, 118046, 11712, 77034, 43756,
    34882, 1569, 103988, 76237, 91737, 23521, 248698, 155786, 271272, 81118, 282528, 100285,
    235969, 50338, 276286, 32236, 290845, 135102, 128139, 121952, 224458, 251748, 262673, 263274,
    251060, 222387, 290850, 241337, 192154, 13345, 66917, 48603, 67186, 14866, 123102, 30499,
    203823, 132158, 166487, 29350, 122822, 66406, 3137, 92500, 128624, 50047, 24205, 48957,
    253496, 139073, 70080, 201827, 202922, 335762, 161198, 311301, 169051, 34696, 191502, 37797,
    213205, 324412, 296151, 126246, 142595, 248582, 172595, 181118, 229850, 142793, 237099]
private theorem eq13 : m9 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [22260, 54776, 102207, 90905, 164236, 163214, 102345, 91374, 22453, 169955, 54864, 100659,
    34756, 49472, 83149, 246932, 127289, 429, 54982, 235967, 27688, 30047, 22777, 275, 83094,
    170262, 40883, 52548, 229981, 118888, 99562, 22609, 63397, 63350, 9428, 164423, 242903, 86826,
    321810, 131663, 50267, 242945, 129901, 164455, 9666, 271080, 117771, 9958, 173111, 64543,
    308611, 76563, 197404, 31676, 109656, 75883, 321723, 120603, 251614, 76610, 23894, 236611,
    111906, 120260, 215197, 10300, 127594, 946, 130393, 155534, 119063, 10396, 248692, 170323,
    38418, 251596, 54540, 91661, 57638, 1564, 56219, 80784, 50413, 75828, 41321, 63879, 28048,
    152017, 55677, 55774, 309296, 91012, 80776, 10433, 34298, 55886, 83378, 50429, 127558, 63912,
    1071, 55860, 10876, 30170, 84064, 38929, 188699, 64523, 37624, 56065, 91737, 145525, 225849,
    56117, 63976, 249244, 1090, 170514, 105073, 56238, 100969, 93516, 219975, 321448, 161074,
    89954, 112345, 210618, 311031, 155659, 89490, 211308, 2293, 132234, 243767, 202568, 243323,
    2052, 28227, 133993, 153265, 286851, 197867, 137734, 98698, 282935, 65491, 81308, 201468,
    224458, 65557, 102655, 201632, 127834, 210036, 137397, 109886, 56633, 56646, 198183, 118173,
    330891, 147822, 25489, 297708, 242346, 166314, 184249, 39050, 170775, 119185, 37435, 225127,
    138662, 271215, 112963, 248749, 173307, 29350, 198100, 4760, 112986, 127949, 136786, 284578,
    25030, 165120, 23040, 64809, 155786, 92541, 23749, 98799, 43089, 51742, 170565, 118046,
    226309, 147449, 80879, 284168, 80668, 41557, 15152, 87022, 159193, 183250, 120744, 93621,
    130416, 28202, 12249, 34387, 66522, 120944, 12327, 176795, 270283, 2530, 1991, 154123, 35753,
    51220, 222043, 145884, 243447, 50456, 226530, 2085, 11712, 83687, 92788, 258726, 145817,
    65977, 31562, 297380, 128139, 86408, 206109, 315190, 92256, 232693, 81345, 65596, 137583,
    28578, 57196, 176808, 121601, 183890, 66614, 105121, 207417, 189001, 90153, 247203, 215759,
    114432, 153787, 77530, 260892, 324454, 52621, 128456, 52031, 121708, 176973, 121715, 243915,
    243817, 48603, 156287, 3992, 14889, 316362, 67346, 105682, 290924, 132560, 13974, 156531,
    15022, 90394, 15063, 226969, 130569, 276432, 162572, 3137, 24952, 50047, 39129, 129699, 81618,
    59123, 43062, 243753, 135390, 67563, 93487, 14181, 114158, 31830, 297409, 155720, 12080, 2335,
    56243, 312664, 23765, 225857, 56745, 66528, 2462, 42172, 51766, 215490, 262175, 30109, 171255,
    40447, 290797, 163247, 53127, 37988, 38021, 138403, 284205, 156116, 203240, 247190, 76738,
    39395, 13336, 267558, 66099, 122187, 24585, 67795, 32423, 3797, 58860, 249361, 42563, 138880,
    58523, 68633, 249504, 177364, 309523, 25801, 132520, 270323, 34404, 14960, 28673, 177157,
    66363, 122771, 251831, 85519, 90344, 110335, 58621, 77835, 145589, 53008, 165115, 303886,
    12965, 247253, 87027, 137363, 171179, 86396, 65351, 135144, 251060, 222387, 240832, 148019,
    88739, 159531, 12683, 170493, 99012, 24906, 52996, 49744, 220391, 160745, 319283, 197025,
    156831, 297781, 94322, 278898, 319187, 139073, 262356, 139101, 183934, 347659, 249570, 347678,
    348197, 119616, 241740, 345794, 237423, 347693, 204130, 314847, 282563, 259145, 87793, 259167,
    16165, 167128, 44121, 69853, 307696, 244296, 110522, 69987, 148788, 87902, 201827, 347707,
    273306, 330511, 44506, 291395, 167535, 275437, 287706, 320823, 157159, 314679, 70549, 44615,
    5726, 276301, 322221, 36666, 320852, 162062, 256514, 309854]
private theorem eq14c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [354147, 361209, 237795, 336905, 174352, 315453, 317571, 259347, 161431, 154742, 17135, 149504,
    256554, 160096, 129745, 291528, 339377, 95070, 257488, 178694, 135402, 59308, 250605, 336533,
    256570, 70934, 247912, 298220, 17395, 326034, 149645, 347448, 313973, 345088, 308718, 316439,
    189452, 230155, 321749, 355612, 315536, 359355, 71546, 45333, 287834, 281854, 17589, 206972,
    208502, 59846, 217267, 233712, 228263, 223000, 344489, 71649, 193630, 223468, 208592, 273825,
    84861, 60048, 347826, 291989, 230272, 7636, 357469, 18338, 248103, 152815, 153516, 124447,
    228675, 168478, 304402, 60279, 324996, 179214, 236433, 337207, 187397, 135635, 158165, 302902,
    135651, 334498, 334524, 140934, 150412, 18676, 228771, 96136, 279193, 190941, 327445, 189659,
    18748, 161198, 220980, 231563, 308786, 280789, 96647, 168651, 125210, 182560, 61451, 19258,
    235893, 352618, 279502, 150669, 295993, 61509, 189667, 158669, 347074, 150937, 326180, 73424,
    26868, 169045, 174910, 125686, 218276, 134503, 347559, 145301, 284810, 335393, 176109, 331724,
    286336, 191502, 19987, 20002, 73510, 125868, 293757, 284054, 237494, 305718, 151029, 174945,
    303350, 304581, 174990, 337993, 49252, 37797, 303229, 338397, 160411, 321191, 33178, 234311,
    237831, 350332, 73644, 180108, 53816, 97329, 338431, 218561, 97346, 357620, 326883, 169359,
    206900, 351311, 189775, 349728, 358463, 117162, 255278, 188073, 246235, 352174, 74114, 62315,
    20482, 189819, 277723, 223483, 296256, 97854, 348468, 255428, 194696, 281305, 184521, 194776,
    47568, 108670, 324442, 108673, 200698, 344696, 202210, 151470, 286625, 223501, 302436, 325259,
    74795, 37131, 322775, 277833, 255792, 74968, 349797, 281398, 347950, 334603, 181120, 308568,
    333525, 29722, 336050, 47873, 229850, 113637, 240088, 75065, 229882, 98216, 109325, 304897,
    304919, 281687, 205951, 136066, 109428, 347953, 328260]
private theorem eq14c450 : m14c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, 2) (1, 1, 0) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9070]
private theorem eq15 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9070]
private theorem eq16 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [37177, 219406, 95, 27474, 257023, 63107, 119, 37552, 9132, 75471, 144823, 214838, 38285, 22712,
    119933, 129925, 75616, 9255, 127096, 37316, 242826, 48168, 219507, 183155, 134074, 164478,
    158941, 188607, 241985, 76855, 188637, 226017, 22956, 98509, 154004, 256856, 120089, 48296,
    302534, 261252, 9469, 297372, 31177, 54031, 117825, 143043, 237115, 54386, 302002, 55704,
    136684, 75981, 27891, 252662, 101400, 37587, 111516, 225985, 1569, 23814, 55795, 131774,
    31342, 129422, 48443, 104952, 50949, 241191, 241176, 195265, 48459, 76237, 64026, 248901,
    230880, 56036, 89583, 23521, 104989, 114339, 80429, 1153, 64189, 56030, 143118, 188678,
    159394, 65183, 147105, 29004, 40371, 103862, 240281, 191601, 136934, 185330, 92978, 222315,
    32489, 122637, 173980, 53997, 120571, 10452, 1288, 35874, 85598, 103901, 78018, 176413,
    262298, 198150, 191827, 154298, 66578, 120705, 65959, 151985, 48670, 11861, 92001, 81317,
    320534, 127519, 197755, 127843, 112183, 41770, 252763, 156568, 112418, 263274, 276215, 77034,
    132394, 54135, 243621, 36094, 13773, 176668, 85701, 203823, 230137, 190332, 288982, 165887,
    160664, 81595, 135330, 93420, 23656, 215145, 202449, 81118, 226284, 287252, 32236, 39277,
    120848, 236294, 336799, 185296, 28274, 136605, 130038, 241235, 12419, 122006, 175727, 284522,
    122028, 306175, 136261, 15259, 144709, 186167, 66093, 164071, 177290, 12629, 241337, 200942,
    210652, 58457, 226467, 49705, 138615, 209323, 258825, 162418, 252930, 4639, 210223, 114592,
    87297, 165703, 198075, 28649, 177439, 165826, 132158, 32530, 177143, 172839, 176672, 89071,
    77735, 106666, 152279, 78709, 53517, 66406, 195546, 165965, 48957, 57605, 293931, 295009,
    159726, 100436, 211461, 347981, 300366, 156843, 100097, 261957, 336503, 253679, 343729,
    280000, 348225, 148728, 319337, 332353, 107282, 220497, 273246, 278103, 149187, 110702,
    306492, 149369, 326631, 227894, 311848, 198823, 258172, 158188, 254640, 304986, 60353, 319549,
    319575, 141032, 46450, 311301, 347016, 143749, 150698, 90833, 49201, 361222, 275612, 125949,
    315910, 237527, 97312, 351812, 324412, 355204, 231595, 274991, 306968, 344169, 62239, 327834,
    229389, 205357, 260306, 347149, 322741, 255766, 296344, 255818, 316961, 181118, 113614,
    111821, 219264, 113630, 327108, 175235, 235458, 169839, 200069, 133478, 310506]
private theorem eq17 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9070]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9070]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [22303, 57, 50718, 49469, 71, 242799, 33616, 202239, 22848, 31102, 82091, 265, 38320, 80249,
    224844, 191, 48270, 34198, 222143, 307423, 41076, 63660, 297199, 111826, 50884, 1659, 183531,
    98454, 63317, 9422, 63867, 1371, 55906, 99618, 345729, 164622, 37340, 52947, 30134, 250798,
    164511, 76285, 197434, 934, 67209, 120254, 64149, 135065, 1208, 222230, 28749, 248715, 77255,
    1777, 111114, 11683, 48684, 105145, 15270, 106824, 320514, 120529, 91772, 160505, 232145,
    23267, 155799, 243216, 98805, 24346, 134960, 200309, 56375, 197822, 147134, 49695, 109849,
    104877, 262673, 121572, 247472, 102931, 251666, 203688, 176862, 93069, 94204, 191958, 146002,
    66917, 3887, 29174, 67186, 14866, 170891, 305923, 290189, 84385, 281501, 302619, 297534,
    251544, 15578, 361238, 263519, 294158, 329028, 139945, 101994, 295848, 335762, 361158, 331740,
    8769, 169189, 20153, 229279, 208933, 181068, 333688, 176206]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [80222, 22303, 57, 80204, 27908, 201531, 224844, 71, 33616, 202239, 31058, 82091, 38320, 22628,
    191, 63317, 75712, 37231, 231401, 31102, 48221, 309376, 224947, 98454, 197576, 9949, 63660,
    99613, 143014, 302059, 63867, 164622, 76285, 49560, 111844, 127359, 64286, 30134, 146800,
    33698, 65201, 146470, 56418, 1392, 91772, 32185, 112082, 303280, 51242, 326461, 188809,
    156105, 249476, 260926, 163632, 58565, 15578, 118149, 320514, 81033, 120324, 41186, 80809,
    248715, 155326, 98805, 11510, 232656, 258598, 137488, 39228, 197822, 203676, 131965, 53378,
    247472, 251666, 226817, 57208, 93069, 121639, 155930, 221794, 94204, 146002, 3887, 165663,
    77655, 67186, 67209, 105735, 4219, 300244, 251088, 38220, 67460, 302619, 25066, 207727,
    221878, 209461, 5764, 79089, 247835, 17154, 96065, 136846, 18690, 295848, 252148, 61531,
    234263, 229279, 8883, 234330, 317931, 248622, 151880]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [37177, 80222, 22303, 80204, 27484, 95, 71, 127021, 9132, 50713, 119, 63107, 75471, 37552,
    231401, 201531, 38285, 27908, 222117, 242826, 242808, 48221, 91452, 50209, 82091, 224844,
    75616, 38320, 127316, 9469, 31058, 127096, 224036, 75712, 63246, 230848, 63482, 270197,
    158941, 134074, 9949, 143014, 188607, 63867, 143030, 31102, 302059, 287217, 129925, 183155,
    63640, 232537, 309376, 63660, 48296, 54386, 297372, 117870, 99613, 197576, 236145, 302002,
    241176, 224947, 111844, 120089, 81033, 203550, 48443, 91772, 131774, 230880, 237115, 76285,
    82162, 302534, 100955, 56165, 76130, 29004, 65959, 55704, 320514, 55795, 50949, 76237, 114166,
    109972, 75981, 155822, 203325, 81118, 137974, 258598, 326461, 133737, 36094, 127359, 64286,
    136684, 104954, 226165, 80429, 248901, 1153, 109641, 82344, 134938, 89583, 109735, 80809,
    35874, 155326, 93558, 65183, 303280, 121347, 39228, 51242, 40371, 188809, 165405, 56418,
    56933, 37926, 53369, 3562, 12397, 191601, 184199, 185330, 127519, 226817, 57208, 161310,
    58128, 77034, 121639, 253184, 135052, 175755, 253041, 68023, 128491, 66952, 4668, 58565,
    251088, 38220, 66406, 289297, 118149, 58670, 120254, 1392, 109704, 76446, 32185, 170312,
    64189, 112082, 82230, 156020, 219747, 226284, 65657, 32236, 137488, 41675, 65924, 56890,
    131965, 336799, 173484, 57898, 302074, 100026, 11861, 92005, 112181, 38693, 176503, 241218,
    309708, 284522, 163561, 105144, 263274, 15259, 164079, 163333, 155930, 83882, 234947, 166335,
    68594, 226467, 223708, 146002, 3887, 243621, 198014, 260926, 165661, 2972, 28649, 339810,
    320548, 165826, 132144, 266763, 172839, 190332, 288983, 89155, 4219, 160664, 81599, 281503,
    195546, 77821, 24983, 4275, 57605, 4330, 272966, 43073, 100436, 332967, 300352, 156843,
    100097, 285362, 207727, 349888, 209461, 116255, 238697, 351014, 5764, 334299, 257296, 329993,
    113329, 217014, 198823, 330015, 304986, 96065, 136846, 262504, 18690, 295848, 268967, 83001,
    162626, 241879, 330058, 264624, 284975, 61531, 8883, 234330, 97312, 351561, 54759, 53852,
    324559, 313729, 314862, 27115, 194715, 328991, 239915, 218976, 151358, 142361, 263065, 260528,
    119694, 235458, 169839, 248622, 98270]
private theorem eq22 : m14 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9070]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9070]
private theorem eq24 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [9081, 9255, 202239, 191, 91387, 127139, 202, 129422, 9222, 9232, 9795, 119852, 261252, 54790,
    83131, 22628, 75813, 219589, 27891, 75710, 23814, 120324, 37587, 206078, 195265, 305898,
    146470, 86279, 241191, 209819, 111516, 55306, 25089, 326537, 297552, 49662, 63789, 248715,
    219726, 77255, 209219, 65201, 191827, 197822, 162653, 31749, 81319, 77433, 156105, 14274,
    137863, 58457, 252930, 48583, 67209, 251159, 211954, 58687, 159726, 356592, 253564, 227894,
    17005, 17154, 101994, 251008, 60353, 141032, 310237, 229279, 317931, 360734, 47443, 281280,
    255440, 354235, 151880, 310504]
private theorem eq25 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [9081, 40260, 50682, 63095, 27596, 191, 158, 91387, 202, 127139, 9222, 9795, 250775, 197686,
    54790, 83131, 1632, 219589, 75710, 242215, 76540, 326537, 22697, 164698, 55923, 23268, 209819,
    153557, 206078, 305898, 25089, 89474, 162653, 196629, 297552, 22628, 63789, 131131, 56080,
    28454, 55306, 195265, 219726, 209219, 147012, 65201, 77433, 54147, 138242, 48583, 172924,
    251159, 118439, 25018, 58687, 91160, 12959, 334725, 356592, 346226, 346254, 227726, 110705,
    281280, 255440, 354235, 151880]
private theorem eq26 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [57, 75427, 102207, 63107, 71, 163214, 50718, 9255, 33616, 9285, 169983, 246932, 75508, 22848,
    91414, 119852, 119950, 127269, 119933, 191, 37849, 265, 30043, 219463, 219414, 219440, 235925,
    83160, 63334, 237, 34841, 9414, 63348, 51079, 76204, 145406, 34882, 127312, 22765, 9587,
    301648, 63749, 111826, 50884, 203553, 162345, 23115, 9705, 89271, 214924, 9958, 219503,
    307419, 274758, 41089, 31272, 50835, 51696, 55906, 104939, 76805, 104421, 55795, 64484,
    241191, 23267, 248698, 103493, 1569, 143104, 104558, 56191, 303592, 120529, 91012, 101095,
    1030, 248901, 80574, 196742, 35597, 1659, 104954, 127468, 188699, 76285, 111516, 64227,
    109758, 100784, 89281, 303380, 134908, 120235, 91826, 197265, 37340, 1351, 31283, 48459,
    64523, 76651, 190041, 27891, 196600, 64091, 129504, 56117, 222230, 170393, 1313, 250457, 882,
    55359, 76672, 224049, 251614, 170292, 1208, 109719, 31342, 56030, 64737, 176354, 89438,
    203573, 296428, 120275, 340962, 685, 934, 966, 10373, 24279, 135065, 1153, 184615, 161552,
    103419, 64326, 28749, 114158, 250798, 105073, 51115, 266021, 152017, 76845, 129448, 153578,
    165278, 172875, 163483, 191827, 161629, 120705, 247152, 38819, 65557, 262332, 251748, 173511,
    185429, 165203, 171040, 238016, 77279, 81122, 2308, 50338, 176413, 65839, 66571, 28987, 28227,
    50456, 51801, 92806, 130490, 65471, 185283, 49695, 56563, 195340, 206109, 81317, 109849,
    11913, 11367, 340155, 38859, 202499, 12429, 296890, 316758, 12471, 236252, 77255, 98771,
    93512, 98805, 243133, 65140, 100285, 1777, 159165, 262262, 133697, 326509, 64924, 263300,
    25147, 293942, 146954, 127633, 226355, 102878, 88911, 196785, 200309, 57831, 230044, 183225,
    154130, 197867, 155892, 137763, 188984, 173464, 173783, 104667, 130339, 258609, 317092,
    262673, 53398, 296625, 105917, 156568, 112552, 293624, 76996, 186188, 238085, 286898, 236307,
    243577, 3666, 112471, 4552, 138194, 118299, 223694, 260892, 131434, 165596, 306015, 128468,
    29174, 252930, 210879, 177364, 68669, 156531, 248749, 3137, 297534, 39118, 191817, 251544,
    77874, 37473, 293931, 14168, 247246, 35874, 89954, 340406, 238210, 80668, 101155, 155236,
    3351, 81174, 266410, 54408, 207213, 258099, 165314, 176772, 28488, 272901, 56933, 121952,
    122006, 247472, 122018, 77464, 121601, 39356, 105121, 195437, 240832, 290812, 93069, 192154,
    226881, 181581, 210183, 43319, 145950, 83862, 281796, 209288, 143206, 77574, 13445, 54135,
    226467, 3838, 258825, 215846, 198014, 335494, 175792, 105489, 166881, 14765, 2984, 111282,
    173534, 110246, 294997, 165789, 12790, 175444, 67306, 101379, 165062, 67350, 171663, 171675,
    200973, 136334, 90344, 106756, 13955, 272882, 290189, 293293, 106824, 165097, 127931, 237328,
    92500, 166656, 181845, 135374, 24205, 4837, 15578, 25030, 91160, 103015, 93499, 215436,
    134220, 3396, 66522, 86396, 144321, 101529, 183890, 14256, 138460, 102733, 58139, 289252,
    122936, 66788, 51947, 186048, 159236, 148269, 105455, 57402, 215994, 91091, 210652, 66917,
    165663, 114640, 231815, 301665, 210014, 171461, 257930, 118322, 220255, 53472, 24689, 106419,
    128547, 156587, 221867, 66284, 147712, 87646, 36446, 32469, 34028, 146045, 220333, 39088,
    201570, 256948, 170891, 34404, 230743, 272486, 243836, 32552, 221616, 152277, 257393, 105763,
    195531, 118410, 285234, 135330, 106812, 84393, 213762, 115597, 276432, 121876, 114969, 284831,
    4299, 283158, 131164, 290464, 307545, 43294, 262339, 68633, 14710, 225136, 111684, 2934]
private theorem eq27c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [289281, 130015, 211919, 121804, 153942, 67112, 166448, 32048, 173914, 67186, 14866, 14944,
    326548, 166487, 77691, 114839, 25859, 92466, 236122, 329775, 192412, 160732, 192433, 279125,
    154454, 227087, 238377, 348551, 253496, 253512, 192475, 69081, 278908, 347659, 263519, 307597,
    87742, 323561, 330804, 69415, 317496, 241772, 36516, 271364, 274932, 216379, 210265, 222765,
    69540, 84447, 192675, 69599, 342738, 348220, 16098, 261005, 16167, 212102, 195580, 242021,
    257145, 253741, 256462, 52216, 178183, 70013, 227379, 54700, 192809, 70080, 207907, 313874,
    182022, 262393, 164124, 262405, 70234, 319407, 355528, 309226, 222863, 357997, 107496, 223912,
    315359, 208109, 175944, 280174, 332471, 330511, 182188, 208184, 81702, 167596, 282914, 70471,
    139799, 294158, 220592, 157215, 331051, 162062, 336905, 315461, 247823, 113306, 17151, 160096,
    247865, 70884, 327397, 276743, 361250, 295488, 344364, 338686, 17304, 296556, 264171, 299774,
    211185, 291725, 359446, 312268, 289067, 312286, 162139, 302699, 289133, 358720, 291903,
    258029, 209644, 71459, 59745, 273582, 312709, 330605, 328305, 71515, 228179, 217180, 281852,
    261056, 6779, 258131, 281879, 307950, 29551, 264269, 306608, 321770, 124342, 7369, 7400,
    146616, 18247, 310036, 7598, 344136, 360596, 357465, 7670, 298541, 237469, 187331, 273866,
    124564, 103260, 314926, 283603, 195854, 294302, 305798, 248142, 293670, 145451, 140900,
    338296, 124770, 96086, 160279, 140930, 350873, 140984, 320421, 235334, 349061, 338310, 286095,
    7864, 324839, 347499, 234111, 347406, 245628, 359163, 254808, 96461, 7988, 271972, 260047,
    346610, 241641, 172196, 311301, 264398, 339492, 231886, 361158, 310825, 361269, 168704,
    283858, 168777, 228986, 361295, 172241, 316952, 298835, 19387, 135751, 26824, 125424, 239467,
    152612, 182609, 8659, 301271, 325851, 316612, 346137, 229112, 347588, 229145, 141446, 85039,
    282287, 213137, 254990, 158669, 96959, 90833, 187620, 79800, 205141, 282490, 276029, 327462,
    303100, 218308, 335913, 49225, 340851, 255124, 289022, 189732, 288975, 352817, 8769, 141730,
    169152, 206534, 47245, 235589, 33194, 61765, 163977, 231927, 338431, 338952, 194452, 297464,
    292622, 332244, 8983, 158843, 97425, 332792, 73765, 348122, 265679, 62048, 239634, 352282,
    73832, 73847, 202383, 136507, 205357, 141955, 345348, 108072, 20465, 20509, 338447, 341993,
    229466, 231074, 74165, 230489, 205404, 33328, 338991, 189846, 286552, 269645, 342165, 360357,
    194614, 330252, 180455, 234529, 310691, 74350, 360004, 194643, 21011, 74368, 246408, 281242,
    180667, 169461, 129081, 21117, 133262, 21151, 175098, 62623, 353353, 126313, 135898, 119672,
    333656, 47559, 218998, 74544, 108673, 327054, 308489, 142383, 151430, 325470, 302356, 307148,
    319234, 21367, 234658, 341784, 135966, 126597, 86248, 108871, 110976, 199793, 355242, 27226,
    21646, 223387, 341672, 199884, 126690, 97941, 286646, 277784, 359863, 316095, 301548, 74880,
    340702, 74955, 74968, 172595, 50155, 47853, 21833, 353674, 209975, 325310, 40717, 188415,
    188419, 109170, 275670, 109223, 265195, 297160, 321624, 272234, 142826, 75065, 256008, 325321,
    235458, 88317, 342960, 210576, 182950, 126758, 197233, 200090, 324813, 314462, 98276, 182961,
    126859, 85235, 237099, 126881, 126904, 80132, 251499, 129331, 109428, 29790, 118850, 343702,
    328262, 210595, 22234]
private theorem eq27c450 : m27c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [221768, 38, 75400, 219406, 35264, 9074, 257023, 27442, 52741, 22339, 222143, 22535, 249192,
    22453, 54884, 104141, 119884, 33638, 219431, 54983, 246954, 164245, 80249, 50756, 31083,
    160448, 63317, 214865, 104107, 98454, 48262, 170262, 34272, 119703, 169965, 146697, 85349,
    111275, 22956, 109587, 38414, 109629, 85338, 100836, 158916, 256237, 91623, 340, 31226, 55257,
    137228, 252662, 50810, 10740, 48274, 56224, 241053, 64102, 48201, 215145, 35628, 64149, 10112,
    40459, 56036, 176319, 120509, 55316, 31354, 764, 279734, 56197, 77948, 101400, 260724, 103988,
    23834, 76037, 160505, 37624, 127701, 237903, 267333, 338666, 55569, 206073, 127480, 28357,
    127407, 63957, 129469, 232145, 202449, 250439, 250428, 195265, 185185, 65406, 201566, 57234,
    186167, 159472, 186032, 155262, 38758, 215094, 55670, 219573, 82382, 240188, 258520, 197636,
    316190, 11672, 293834, 130445, 262175, 56548, 11829, 290850, 230074, 173887, 66161, 91654,
    136684, 120723, 136968, 160936, 77195, 91772, 35611, 99618, 104490, 247057, 104542, 257070,
    109973, 173239, 323347, 65050, 243244, 82396, 171056, 98640, 327379, 252718, 171246, 145884,
    121413, 66578, 165417, 147481, 207150, 11310, 11330, 104700, 15185, 15259, 319139, 114432,
    106019, 12629, 226904, 154319, 189129, 216159, 192312, 118247, 88744, 171357, 87297, 37467,
    289211, 13619, 4726, 30492, 219900, 101104, 76359, 23472, 88682, 104402, 112110, 131778,
    170530, 243255, 207377, 256249, 92710, 159215, 290845, 2616, 11683, 197822, 222515, 41675,
    265367, 203676, 166219, 87208, 185296, 28274, 320534, 109944, 76986, 315190, 114379, 85961,
    176503, 162757, 15214, 58763, 135160, 13345, 43311, 232712, 31788, 101268, 106095, 181594,
    80733, 58357, 57381, 216023, 58457, 256337, 192181, 173852, 243621, 138639, 191723, 14792,
    78430, 253262, 106381, 66971, 39583, 106442, 68788, 144552, 148355, 318251, 159726, 159752,
    360117, 216239, 326579, 163173, 285435, 216321, 216348, 309604, 178029, 279987, 341640,
    204130, 216509, 178085, 221918, 90609, 263711, 257713, 343106, 355889, 16353, 253808, 244366,
    5668, 116664, 26106, 190636, 70921, 257488, 303310, 208390, 360574, 355952, 6667, 6759,
    308762, 254638, 317172, 286137, 133005, 325522, 311252, 273998, 200581, 323879, 356497,
    125344, 73150, 29599, 258408, 316600, 347028, 130855, 189811, 351475, 20524, 20656, 326968,
    272129, 234488, 117328, 113436, 275010, 135981, 29654, 299211]
private theorem eq28 : m27 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [29808, 34145, 33556, 104124, 235967, 129925, 27551, 83531, 114071, 83283, 167, 54916, 131707,
    154044, 29889, 127053, 52947, 145365, 28126, 159, 29887, 35351, 37660, 27971, 51134, 10300,
    127581, 9132, 9785, 271072, 88877, 39139, 111953, 103966, 39410, 242777, 63218, 91518, 86323,
    320521, 37902, 111559, 181372, 34512, 266349, 144969, 92978, 171447, 9519, 50278, 219932,
    64536, 98639, 155231, 265355, 215623, 249443, 11568, 120838, 147105, 57046, 41703, 147341,
    183628, 121115, 269950, 283026, 13184, 222392, 101251, 258774, 3568, 176589, 295161, 235099,
    250514, 247575, 37449, 201705, 173559, 4089, 282551, 320410, 182008, 216627, 118561, 204401,
    347250, 273509, 341943, 155029, 351311, 310838, 349205, 264824]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [29808, 34145, 22447, 75471, 104124, 144228, 235967, 129925, 83531, 52947, 63218, 37660, 145365,
    28126, 9132, 35351, 129422, 222161, 247017, 34512, 296681, 271072, 88877, 103966, 10300,
    39410, 9785, 100866, 87098, 164985, 144709, 159591, 214880, 9519, 30134, 111559, 76610, 80798,
    219932, 82230, 98639, 215623, 11568, 12151, 1972, 147105, 57046, 147340, 183628, 269950,
    12543, 283026, 92978, 101251, 128271, 110024, 24585, 3568, 176589, 235099, 250514, 247575,
    161759, 162418, 159529, 171447, 148138, 12705, 173559, 4089, 211992, 296929, 177959, 278065,
    341549, 258157, 249005, 351311, 349205, 264824, 111427]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [29808, 34145, 246881, 82031, 235654, 232011, 100659, 33556, 114071, 235473, 129924, 54916, 167,
    9202, 215, 235967, 131707, 145365, 39139, 64443, 127053, 159, 35351, 27971, 29887, 63218,
    37652, 129422, 247017, 127581, 104146, 91518, 30134, 24297, 1268, 87098, 248715, 226040,
    92061, 144177, 9337, 33538, 320521, 63938, 37902, 236702, 111953, 50278, 55852, 219932, 64188,
    165178, 164829, 215623, 12151, 266345, 190124, 340990, 41703, 183628, 121115, 39362, 128271,
    258774, 15325, 235099, 13531, 13567, 37449, 173559, 112852, 320410, 182008, 333928, 204401,
    178809, 343770, 310783, 195863, 349654, 155029, 234381, 144093, 351311, 73816, 319084, 203084,
    188223, 194561, 349205, 239882, 264824]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [40778, 246881, 82031, 22447, 104124, 27484, 129925, 75471, 27578, 114071, 63676, 100659,
    242826, 257565, 127053, 247017, 64443, 9132, 63218, 197434, 29887, 38320, 131707, 104146,
    214880, 87098, 159591, 33556, 129422, 9519, 76307, 320521, 196369, 92978, 42692, 22748, 55962,
    30134, 114339, 55610, 131774, 1268, 100866, 248715, 209819, 165178, 243216, 154065, 92061,
    12151, 57046, 41703, 29041, 183628, 203873, 258774, 4446, 216059, 145025, 12705, 112852,
    42709, 320410, 182008, 333928, 343770, 359336, 195863, 79634, 349654, 354498, 315847, 144093,
    319084]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [9074, 257023, 219406, 37185, 40778, 9132, 27474, 75471, 246881, 91357, 54864, 22447, 232481,
    169965, 22453, 214838, 144228, 242799, 82090, 48234, 22535, 80249, 129925, 48201, 119822,
    31050, 104124, 63317, 129422, 232501, 242826, 98454, 38320, 85433, 50265, 63218, 214880,
    119703, 146697, 109587, 302012, 219507, 129901, 56224, 103988, 131774, 31177, 82197, 256856,
    54386, 215145, 87098, 240233, 111076, 35681, 9519, 28336, 131356, 202449, 197434, 209092,
    188637, 136684, 252662, 80784, 117825, 338666, 64102, 183010, 302534, 55704, 120571, 76237,
    309296, 10396, 170323, 340, 64149, 76037, 56036, 237115, 173239, 209819, 247017, 10761, 55316,
    196369, 114339, 91772, 129469, 160505, 100866, 56049, 63818, 127701, 248715, 82143, 195265,
    185521, 9452, 34298, 37624, 76540, 200222, 145884, 243447, 262175, 129588, 155594, 185330,
    215368, 186167, 207325, 198100, 67501, 155262, 30134, 1288, 164622, 51335, 271272, 282528,
    65183, 65201, 299530, 92154, 2616, 121413, 197822, 50445, 66578, 203676, 165417, 320534,
    315190, 215742, 92978, 290850, 274505, 190264, 12629, 32423, 190332, 148192, 81595, 15071,
    183692, 24983, 32114, 207356, 188678, 104402, 98799, 104989, 188874, 53288, 207391, 84137,
    83776, 87407, 243767, 202568, 154298, 41675, 151985, 166219, 147340, 11330, 28274, 33949,
    29081, 269950, 186158, 32285, 203873, 144709, 101251, 77034, 156153, 156177, 200256, 203437,
    49705, 32443, 243621, 58493, 145025, 173887, 173546, 159591, 4726, 106373, 30492, 203823,
    177439, 165826, 177143, 173605, 66327, 284884, 42924, 176697, 77735, 81555, 43878, 29360,
    281501, 247657, 121901, 68479, 106839, 94141, 48957, 220391, 243216, 81118, 1850, 39185,
    65761, 87022, 12151, 306107, 256908, 226331, 262298, 219776, 290845, 236294, 57046, 87208,
    57898, 86408, 176503, 307487, 309708, 114432, 241293, 293873, 276214, 105288, 43311, 176884,
    159472, 39410, 232728, 106095, 303759, 138554, 58372, 211085, 222468, 258803, 58457, 162418,
    216059, 243915, 148138, 13619, 114685, 111298, 66985, 219900, 127898, 52118, 93990, 29251,
    39616, 173226, 122637, 123102, 192031, 230137, 171645, 270175, 216107, 166580, 166621, 13985,
    68445, 15564, 220377, 43756, 54204, 12965, 77933, 299567, 285287, 159726, 352976, 223776,
    204130, 221878, 167128, 201782, 221918, 257713, 52652, 52868, 278065, 304136, 220456, 257983,
    351352, 5668, 220497, 248828, 273306, 273354, 301980, 306492, 139945, 123365, 162608, 182268,
    157366, 123487, 128776, 84692, 44905, 343770, 204487, 186960, 238901, 289172, 268332, 355952,
    287808, 258157, 45424, 333072, 59974, 308762, 259488, 99389, 158072, 168337, 268595, 124409,
    204764, 273849, 258080, 168478, 302147, 321022, 202922, 187501, 249005, 259970, 125013,
    201893, 19252, 298726, 158686, 30767, 347613, 133108, 49201, 255080, 335393, 275733, 356568,
    150966, 275614, 284052, 351269, 274181, 205206, 224915, 174990, 125949, 20153, 229279, 245976,
    97299, 304615, 221224, 175020, 107808, 107868, 223213, 351738, 110758, 351475, 108772, 21438,
    275010, 352451, 361116, 97979, 142595, 173025, 246679, 316961, 176206, 208974, 265147, 293820,
    342814, 181118, 334603, 181120, 111811, 200043, 142777, 47931, 35255, 200069, 175301, 183798,
    246825, 205601, 333673, 209027, 360077, 248893]
private theorem eq33 : m27 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [221768, 37177, 75400, 35264, 82031, 52741, 222143, 249192, 164245, 111275, 143043, 38414,
    54884, 50756, 52947, 134074, 22956, 164455, 10740, 48270, 241985, 206073, 10300, 76855, 99562,
    104141, 31226, 23834, 23245, 76383, 197636, 120509, 31083, 183155, 23040, 232145, 250428,
    10900, 195249, 316190, 80840, 111114, 147105, 136968, 80776, 49577, 183531, 215160, 23894,
    82382, 88682, 237903, 164511, 203607, 263433, 261894, 262319, 83810, 103862, 260817, 278009,
    290978, 341882, 93350, 104099, 34449, 77948, 99618, 63786, 104490, 215094, 37587, 109973,
    56065, 65050, 119086, 155860, 175591, 302546, 2603, 138019, 222515, 2709, 232611, 24497,
    109944, 76986, 104877, 143311, 35975, 42416, 136250, 15259, 57234, 271178, 110024, 13345,
    232712, 88744, 216023, 159529, 191723, 68721, 14792, 42692, 106394, 148304, 153286, 248735,
    215935, 314847, 178085, 116317, 253808, 244366, 26106, 343335, 150538, 325522, 323879, 153224,
    8360, 150698, 340095, 136486, 189811, 197526, 234746, 75009, 98004, 219264]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [37177, 22303, 75400, 90905, 91374, 214852, 119, 34198, 27688, 127096, 34756, 83149, 49472,
    99562, 40883, 9469, 242945, 222143, 48262, 41076, 134074, 100659, 173111, 164455, 143043,
    241985, 22956, 297372, 95, 50756, 158941, 183531, 64189, 22609, 225849, 99618, 250428, 33698,
    76855, 53931, 1371, 63786, 232145, 23894, 237903, 76151, 10366, 35326, 82179, 195249, 316190,
    160956, 111114, 303280, 266705, 147105, 83810, 183155, 127558, 53997, 1136, 49577, 23040,
    37587, 203607, 10300, 23535, 38418, 297409, 92061, 134960, 297313, 57780, 263433, 282935,
    260817, 66614, 278009, 253110, 236339, 93420, 54540, 120631, 101400, 80776, 120324, 76610,
    55886, 164511, 64809, 210618, 203656, 2293, 118046, 32236, 258726, 103862, 11946, 104877,
    136250, 263274, 191897, 110024, 159495, 200776, 232712, 226588, 159529, 263383, 68721, 14792,
    42692, 106394, 290945, 153286, 67209, 132158, 305923, 13974, 122822, 195546, 128624, 58621,
    50047, 67460, 302619, 115608, 300366, 171731, 314847, 116317, 335567, 253842, 201827, 150538,
    353326, 295876, 250020, 161198, 308786, 153224, 8360, 150698, 125686, 331740, 347359, 260203,
    197526, 255766, 246705, 181192, 229850, 47908, 142793, 142801, 304915]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [221768, 38, 35264, 75400, 82031, 29850, 22475, 27596, 100659, 222143, 219431, 127053, 27578,
    249192, 52741, 22339, 33638, 104146, 48262, 104141, 31083, 111275, 154045, 50756, 34272,
    10740, 76307, 31226, 76383, 85909, 164245, 53931, 206073, 120509, 29887, 33538, 257565, 55283,
    183531, 250428, 316190, 293834, 33556, 120631, 136968, 237903, 241053, 258520, 64393, 80840,
    56548, 263274, 57234, 88744, 263383, 104099, 28383, 101400, 55962, 35611, 55656, 82382, 88682,
    160956, 92061, 82396, 160567, 39160, 159215, 222515, 114379, 319139, 13345, 186032, 101268,
    226588, 155340, 171349, 261514, 191723, 171434, 42709, 68796, 178085, 320410, 116317, 171892,
    26106, 190636, 299722, 254638, 194064, 195863, 79634, 349654, 325522, 273998, 354498, 8360,
    204997, 150698, 191071, 144093, 218691, 189811, 29654]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [221768, 38, 37177, 22303, 82031, 35264, 29850, 27596, 91374, 249192, 90905, 119, 111, 100659,
    104146, 120009, 27578, 75710, 87375, 158992, 10366, 38298, 109704, 80514, 34756, 53931,
    195249, 147104, 31083, 183155, 55962, 23535, 266705, 50368, 127558, 28383, 136968, 101400,
    55886, 92061, 258598, 160567, 303280, 297313, 162728, 40371, 24444, 103862, 260817, 11946,
    24075, 66614, 15355, 222564, 226588, 155340, 224359, 48763, 263383, 106394, 42709, 195508,
    4135, 13721, 29237, 12772, 178085, 44133, 116317, 182008, 299607, 171892, 194064, 195863,
    295848, 327445, 79634, 269098, 325522, 311831, 295876, 89181, 153224, 335468]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [221768, 38, 75400, 40778, 35264, 9074, 27442, 80204, 246881, 82031, 214786, 22339, 52741,
    22380, 27596, 100659, 22475, 119884, 249192, 94, 48262, 160448, 242826, 129422, 104146,
    214880, 80249, 246954, 75528, 9202, 33638, 102345, 31083, 50756, 215, 131707, 29887, 85349,
    9518, 54983, 22748, 340, 127053, 119702, 83215, 63218, 111275, 313288, 226056, 109587, 50810,
    38322, 34272, 53931, 114071, 76307, 55257, 206073, 33556, 56224, 87098, 248715, 64443, 197434,
    164245, 89316, 24297, 76037, 764, 33538, 215145, 55656, 64102, 158916, 56197, 32163, 30134,
    247017, 65406, 190124, 11672, 293832, 28357, 91654, 252662, 103916, 260726, 55962, 40459,
    1268, 64188, 109973, 82382, 173239, 86688, 57234, 186167, 88995, 202604, 66161, 88560, 104099,
    320521, 80753, 136968, 103988, 48369, 104542, 23472, 23709, 127701, 23281, 250428, 316190,
    238010, 164829, 1728, 171056, 28202, 120927, 120838, 202568, 197822, 130445, 29041, 147481,
    173259, 128180, 92978, 186032, 4527, 101305, 224094, 224359, 171357, 3842, 13567, 243621,
    58493, 132068, 289211, 13619, 106373, 222486, 144552, 147701, 156364, 155262, 55610, 10167,
    101104, 99618, 75893, 75839, 38758, 129469, 219573, 23398, 258520, 165178, 243216, 92061,
    82396, 166050, 155184, 2616, 222515, 154298, 41675, 201630, 87408, 41703, 30436, 87208, 57898,
    11330, 104690, 114379, 85961, 25505, 247198, 319139, 258774, 13359, 154319, 101737, 101268,
    138168, 192367, 58457, 152186, 171434, 78430, 253262, 112852, 130551, 66971, 225052, 42709,
    68796, 12727, 24118, 320410, 343106, 307731, 182008, 220456, 192929, 190636, 333928, 352892,
    157366, 204451, 193352, 59637, 359334, 251376, 315547, 311055, 289544, 308762, 194064, 195863,
    204855, 310132, 286137, 133005, 349654, 325522, 273998, 304536, 89181, 26786, 46795, 324389,
    144204, 29595, 258408, 315847, 348891, 267152, 290042, 330345, 300041, 234381, 144093, 107828,
    130883, 62550, 356242, 281253, 360734, 176174, 213516, 223353, 184984]
private theorem eq38 : m27 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [34145, 219406, 257023, 222143, 235654, 232011, 235473, 54916, 63317, 214896, 219431, 22453,
    54884, 31226, 27971, 127581, 214865, 104141, 48274, 31304, 27612, 10112, 50278, 10740, 55316,
    159, 23834, 219932, 56036, 338666, 327379, 307391, 197832, 144177, 91518, 85338, 234843,
    101400, 77195, 111953, 104490, 63957, 131774, 215094, 55852, 232145, 257070, 37624, 197636,
    209193, 262175, 166219, 207150, 39315, 128271, 13367, 152144, 13531, 37449, 140309, 310783,
    73150, 130855, 213520, 135981]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 7, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [219406, 37185, 29850, 27484, 257023, 63317, 9132, 120009, 54884, 27578, 98454, 104141, 98441,
    309324, 31226, 131774, 214865, 48274, 10740, 40823, 195265, 131571, 104490, 100866, 56036,
    338666, 55316, 327379, 263383, 30492, 104124, 101400, 215094, 131778, 197636, 80840, 192099,
    197832, 166219, 140309, 254638, 79634, 212935, 218691, 130855, 269554, 335129]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 5, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22296, 90910, 37185, 257023, 27484, 27578, 235473, 109577, 214896, 120009, 40823, 54884, 89240,
    120158, 262243, 48274, 56036, 232011, 167, 161544, 91518, 27612, 31304, 86968, 234843, 50278,
    104490, 127581, 101124, 327379, 224408, 263383, 98441, 23834, 111953, 215094, 55852, 257070,
    131778, 197636, 1719, 258598, 207194, 192099, 197832, 153181, 121075, 207150, 39315, 191872,
    215832, 67868, 162418, 340532, 140309, 268389, 130710, 335127, 135981]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 7, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37185, 29850, 27484, 134127, 27578, 63317, 109577, 232011, 98441, 120009, 98454, 75710, 467,
    40823, 50826, 131571, 167, 91514, 80461, 1128, 86968, 305254, 9319, 234843, 87375, 23594,
    100866, 80514, 195251, 101124, 80840, 263383, 111953, 55852, 338666, 258598, 192099, 147104,
    137752, 147327, 191897, 162418, 53187, 279845, 287514, 49097, 291497, 178830, 268389, 60854,
    269554, 262645, 180807]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 5, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [221768, 38, 75401, 40778, 37185, 35264, 246881, 82031, 80204, 9132, 214786, 29850, 27484,
    22339, 134127, 27578, 94, 27596, 134813, 100659, 242826, 129422, 80249, 52942, 63317, 104146,
    131571, 214865, 119822, 104124, 249192, 31083, 33538, 38298, 75710, 63218, 131707, 86804,
    98454, 29887, 22777, 214880, 38320, 98441, 109587, 34272, 9518, 120009, 197434, 64102, 82090,
    87375, 55886, 247017, 305254, 10761, 10366, 111076, 35681, 40823, 48201, 104099, 76037, 55656,
    87098, 338666, 158992, 22475, 53931, 340, 109704, 82382, 80514, 80461, 64188, 13570, 229954,
    76307, 89316, 136680, 23472, 100866, 248715, 258520, 86688, 147104, 92978, 203437, 32443,
    263383, 80753, 32173, 55962, 30134, 10167, 40459, 129469, 237115, 109973, 10089, 213743,
    243216, 54649, 31715, 163317, 1973, 266705, 147327, 181453, 109999, 57234, 88995, 13293,
    77034, 156177, 105288, 231797, 128391, 224092, 224359, 166335, 171349, 49705, 13567, 162418,
    58493, 57505, 155254, 127558, 136968, 114339, 23245, 75839, 170312, 188678, 23709, 109735,
    219573, 165178, 243244, 92061, 203656, 258598, 160567, 65761, 192099, 252693, 87407, 249074,
    120831, 162728, 2616, 197822, 154298, 203676, 51249, 137752, 41703, 30436, 87208, 87231,
    77421, 57898, 147481, 29081, 137397, 243869, 191897, 222387, 115128, 232634, 231493, 222564,
    14474, 106095, 3654, 36049, 145981, 276392, 226936, 171434, 13619, 53187, 42709, 68796, 89823,
    177030, 78563, 176651, 339197, 285586, 178085, 167128, 320410, 116317, 212170, 294916, 182008,
    49097, 220456, 171892, 351352, 5588, 161398, 190636, 178741, 270466, 44905, 182361, 268332,
    279435, 259471, 333072, 59974, 53663, 258172, 202922, 194064, 195863, 276163, 204855, 310132,
    79634, 325522, 311831, 324728, 295876, 297057, 89181, 8125, 224159, 19226, 204997, 144093,
    296136, 218691, 191104, 126246, 269554, 351475, 356242, 360734, 224294, 30810, 169527, 47539,
    262645, 234640, 200698, 335468, 180835, 111802]
private theorem eq43 : m27 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, 1, 4) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [219406, 9074, 27442, 257023, 246954, 75471, 111275, 55257, 164245, 127053, 146697, 33638,
    131774, 10740, 50756, 27635, 252662, 56036, 55316, 37624, 127701, 250428, 173239, 241053,
    195265, 238010, 56548, 173259, 243621, 145025, 103916, 120571, 55610, 91772, 215145, 316190,
    82396, 1850, 92750, 190124, 222515, 66578, 129588, 11330, 114379, 114256, 122055, 319139,
    186032, 101268, 4527, 262554, 58457, 106373, 30492, 222486, 333928, 273998, 108772, 335129]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 3, 8) (1, 1, 0) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 20 30 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [219406, 75471, 54837, 144228, 249169, 127053, 22455, 146697, 160902, 9827, 120089, 131774,
    173239, 55316, 22493, 63382, 120324, 55283, 120571, 56036, 37585, 127701, 80809, 195251,
    12327, 101185, 66614, 243621, 320514, 101400, 91772, 215145, 219700, 1231, 80429, 55891,
    37624, 64393, 195265, 196369, 207089, 1850, 329757, 92720, 314749, 170673, 303280, 226530,
    66578, 284856, 50368, 36202, 53369, 137732, 57046, 11330, 185330, 58737, 153477, 240385,
    66099, 186032, 145025, 216518, 5668, 198823, 60322, 83037, 274085, 187983, 351738, 108772]
private theorem eq45 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, 1, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [27442, 9074, 109579, 54837, 9202, 22496, 246954, 30984, 467, 111275, 102345, 50810, 226056,
    215, 130258, 33638, 271071, 9319, 9827, 55257, 50826, 75528, 50756, 27635, 173259, 243621,
    127053, 103916, 23594, 127701, 173239, 238010, 25300, 56548, 161544, 252662, 1128, 260726,
    55610, 219700, 235737, 195251, 82396, 190124, 166147, 284856, 201630, 87408, 114256, 122055,
    153477, 319139, 58457, 93860, 3842, 106373, 222486, 216203, 166410, 42806, 12727, 291497,
    315547, 60322, 83037, 274085, 288258, 234381, 180807, 264991]
private theorem eq46 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 3, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [27442, 202, 22496, 54837, 30984, 467, 215058, 215, 130258, 75995, 226056, 33638, 10295, 9319,
    9827, 50826, 173239, 127053, 63382, 27635, 120089, 131774, 164654, 155513, 53354, 22493,
    103916, 23594, 80809, 238010, 12327, 101185, 66614, 66099, 262583, 84228, 145025, 161544,
    9452, 48443, 320514, 55610, 120324, 80429, 80784, 104542, 55891, 195265, 82396, 1850, 92720,
    146594, 190124, 201630, 173259, 278017, 58737, 122055, 153477, 319139, 256289, 67673, 240385,
    57332, 262554, 93860, 222486, 166410, 42806, 216518, 291497, 361303, 198823, 179410, 83037,
    274085, 288258, 110930, 324140, 180807, 264991, 302465]
private theorem eq47 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, 1, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [90905, 246881, 37185, 9132, 27474, 71, 27596, 75508, 144224, 40823, 111, 91374, 127096, 100659,
    33538, 209092, 119822, 83094, 214865, 31058, 214838, 242799, 191, 145406, 63348, 31102, 63317,
    38320, 242826, 137211, 131356, 48296, 302059, 158948, 120089, 183155, 91613, 100755, 137224,
    63608, 265242, 88388, 86804, 302012, 134074, 153135, 252546, 55171, 197576, 240150, 111826,
    143043, 80809, 248715, 114339, 219649, 9827, 54540, 55704, 91661, 320514, 129450, 55886,
    109735, 55891, 231175, 91586, 101400, 91908, 170323, 1313, 173239, 296428, 30134, 76446,
    188699, 247017, 64102, 120178, 153565, 984, 10759, 127480, 10366, 23535, 33698, 35681, 41328,
    38513, 197434, 82179, 102413, 195251, 76540, 23345, 120324, 55750, 76237, 1153, 134614,
    240250, 91886, 35326, 99927, 211755, 91772, 131774, 143104, 237115, 64326, 195265, 302534,
    127558, 80429, 55774, 76130, 155299, 76686, 64393, 104527, 35671, 120631, 28383, 80784,
    299530, 1850, 133632, 65364, 176772, 1973, 87407, 88911, 56812, 297380, 195340, 38833, 57898,
    173818, 258647, 154091, 137622, 34533, 35874, 77255, 92573, 98805, 226250, 11510, 251135,
    65154, 65183, 232656, 261794, 89490, 200218, 65201, 2293, 258598, 160567, 170565, 80668,
    133697, 35931, 89995, 65761, 84137, 147242, 146958, 135086, 78113, 12327, 2544, 137484,
    101029, 314749, 4373, 266705, 243447, 56926, 153265, 200818, 137732, 137773, 224458, 80931,
    118075, 185330, 136605, 88472, 348180, 197755, 127843, 121228, 12419, 236187, 137397, 24075,
    132297, 109872, 121590, 307487, 309708, 57955, 243216, 104989, 51185, 51742, 147012, 147224,
    53086, 118046, 306107, 127617, 184179, 127633, 165324, 290831, 77328, 261712, 32236, 303280,
    162728, 2085, 40371, 65959, 252817, 24444, 145817, 162653, 154130, 152122, 65559, 262332,
    13080, 173507, 112183, 28582, 175727, 296625, 251666, 66614, 12587, 293893, 85643, 93836,
    173859, 106293, 138915, 196846, 57505, 114640, 25714, 308871, 253110, 177439, 270175, 123217,
    115449, 105735, 166580, 68397, 15541, 293289, 24952, 195546, 49744, 68479, 211954, 210251,
    271272, 89964, 100285, 85598, 23975, 56353, 257591, 200309, 197822, 226530, 11946, 247472,
    284522, 243869, 215742, 32285, 306175, 25505, 195437, 122093, 144520, 263274, 247496, 14274,
    203240, 222387, 112587, 240385, 102725, 274505, 37396, 226881, 188818, 232713, 200256, 106095,
    270947, 93107, 3701, 15419, 58372, 83882, 32423, 224092, 115259, 222468, 138238, 146002, 3887,
    86108, 165663, 163632, 121715, 41847, 59037, 177384, 161783, 112835, 121804, 4164, 68199,
    67186, 67209, 323620, 165821, 114862, 216107, 78733, 137014, 207325, 84014, 166670, 224909,
    54206, 235850, 210152, 207356, 303886, 236126, 39206, 252353, 13165, 88995, 159127, 93069,
    3613, 66829, 260780, 94168, 200776, 66862, 232728, 267393, 257880, 128330, 3666, 105367,
    14578, 148298, 138546, 4543, 102754, 216190, 138204, 324454, 106198, 224359, 87549, 58446,
    49705, 121708, 173852, 58493, 297741, 198014, 216059, 131538, 170798, 220255, 53472, 24693,
    42751, 3039, 130120, 115381, 78558, 110266, 106477, 147688, 121866, 118398, 314766, 188746,
    123140, 123171, 203823, 165826, 132158, 190332, 176672, 15071, 29360, 78770, 67460, 302619,
    32114, 57588, 283158, 4341, 215962, 113069, 66578, 161302, 241293, 143312, 293887, 4446, 2763,
    198249, 110078, 138139, 138145, 203790, 253041, 42692, 130551, 243707, 66218, 13721, 14866,
    36491, 207565, 159726, 348549, 216258, 347981, 297781, 139113, 319153, 156843, 227097]
private theorem eq48c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [100097, 329192, 110407, 347987, 346494, 119616, 332978, 161924, 211122, 69599, 171731, 341640,
    256444, 225213, 306356, 259134, 16165, 209461, 167128, 227333, 307696, 348225, 348244, 192754,
    192769, 348269, 253733, 16229, 178183, 335567, 209494, 70043, 280018, 216621, 225942, 257411,
    44278, 53589, 49097, 276647, 207976, 162843, 178222, 164124, 329376, 110584, 198613, 318768,
    319407, 211564, 252483, 220497, 182146, 87902, 175944, 212268, 280174, 308997, 335596, 227775,
    334467, 167596, 149297, 300881, 44577, 351014, 163778, 322221, 5764, 44674, 259321, 116937,
    17005, 116945, 29445, 270462, 174352, 139945, 300389, 348350, 317602, 149504, 5899, 311848,
    295054, 17154, 101994, 54240, 240561, 70884, 190636, 361250, 134393, 268118, 95154, 149622,
    17405, 299722, 285768, 347448, 348397, 345088, 308714, 275184, 132680, 132700, 285784, 228067,
    291725, 359446, 261553, 359965, 310936, 289067, 44905, 204487, 361324, 268332, 208473, 211649,
    249870, 71546, 45363, 337111, 345686, 149786, 340360, 146409, 259471, 276871, 311730, 193610,
    228292, 212605, 135516, 306649, 338721, 303441, 236932, 140382, 132787, 135525, 84773, 304963,
    298301, 228390, 195751, 301765, 281909, 223942, 288003, 72027, 162161, 172125, 187106, 95639,
    295637, 343248, 214733, 347801, 290457, 239211, 245010, 176025, 337183, 285973, 361336,
    193948, 18149, 187194, 306685, 190806, 341341, 26593, 323502, 279335, 18338, 275520, 303667,
    150348, 60242, 198823, 60290, 258172, 195854, 158178, 124691, 202940, 251008, 60353, 334498,
    295848, 184079, 327445, 141032, 306736, 60532, 311589, 214278, 351620, 315717, 7868, 212921,
    308085, 326370, 96349, 150544, 323810, 60798, 347497, 295876, 294388, 8032, 308153, 79657,
    358215, 96498, 311283, 358038, 96546, 161198, 228890, 237704, 61228, 242536, 194156, 311301,
    125181, 264412, 310825, 168680, 96790, 194210, 204997, 346369, 330058, 252148, 179923, 49201,
    275733, 275614, 269384, 356928, 172977, 352821, 351269, 174943, 311519, 304583, 317881,
    130826, 97265, 237831, 345311, 331292, 73634, 234330, 136437, 158813, 361353, 317931, 175020,
    354628, 332244, 20247, 355394, 9021, 214353, 307336, 348126, 265679, 79936, 136457, 348424,
    296136, 191104, 62130, 358463, 202383, 62239, 229389, 197497, 326226, 274276, 180361, 333194,
    62309, 262983, 230475, 126246, 180381, 351475, 205404, 206551, 246313, 189848, 97635, 36961,
    62447, 194614, 348446, 356544, 142156, 251570, 282762, 249057, 143905, 325194, 328123, 296256,
    224294, 175098, 255440, 194696, 208843, 47480, 281297, 30810, 142309, 354235, 176150, 172488,
    97858, 288762, 133310, 110930, 269738, 357695, 142383, 202210, 119694, 314406, 62743, 302436,
    325259, 74666, 246544, 126536, 21438, 299196, 356744, 339607, 126618, 108871, 199770, 237625,
    27254, 316069, 322767, 199921, 359863, 255766, 275838, 74955, 248582, 102156, 255840, 286730,
    265147, 181118, 80092, 246736, 333525, 111821, 113630, 200043, 335434, 47908, 319929, 142793,
    240088, 360832, 235458, 33446, 175301, 75184, 133476, 133519, 188502, 338619, 246825, 205601,
    144126, 133549, 151855, 151880, 129371, 130254, 343702, 210595]
private theorem eq48c450 : m48c0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [37177, 90921, 22303, 40778, 75471, 95, 63107, 164236, 48201, 119, 163214, 169955, 22455, 34756,
    30047, 246932, 54864, 99562, 83149, 9255, 9232, 33616, 144819, 104124, 9285, 48168, 50756,
    119852, 214880, 76204, 129925, 9519, 219507, 31177, 50265, 275228, 9452, 188637, 158941,
    164478, 54386, 297372, 129901, 232501, 129422, 242945, 40883, 22609, 9666, 82197, 111089,
    120571, 146697, 80776, 111906, 219695, 76285, 161261, 98509, 38418, 31342, 23894, 10900,
    196369, 248698, 251596, 248901, 76563, 111516, 89281, 219440, 98454, 162345, 301648, 225849,
    251614, 27891, 54031, 966, 119933, 153578, 37587, 184615, 120254, 103493, 136684, 104952,
    56224, 135065, 55795, 64523, 23267, 99613, 165203, 171040, 1777, 1659, 48459, 249244, 152017,
    56036, 210618, 272475, 272826, 185521, 28274, 120529, 1208, 64189, 55677, 202449, 37624, 1288,
    188874, 117904, 203656, 103901, 176413, 39228, 50456, 146470, 51469, 282935, 258609, 81317,
    320534, 127519, 210652, 94204, 32443, 243915, 105073, 56117, 1569, 257061, 188678, 64809,
    185842, 335229, 93499, 219747, 98771, 98799, 101456, 81122, 39277, 154298, 41675, 57831,
    203676, 120705, 151985, 183225, 251748, 269950, 137583, 92978, 101626, 66093, 77034, 249476,
    54135, 203437, 243621, 162418, 87293, 114592, 68633, 78472, 230010, 146035, 270323, 177143,
    67279, 275371, 25859, 53517, 300244, 13974, 156531, 81595, 135330, 106812, 29400, 24983,
    67493, 106839, 15578, 43062, 48443, 100866, 81118, 232686, 30370, 191827, 166756, 155594,
    197867, 249093, 185296, 38819, 86408, 206109, 122028, 105121, 136261, 90153, 135144, 15259,
    290812, 263369, 307547, 12629, 192154, 234947, 306015, 226467, 258825, 115291, 66917, 25689,
    29174, 262339, 58523, 210879, 249504, 12683, 165703, 14765, 226936, 2984, 78402, 148138,
    78430, 173550, 4724, 106394, 89823, 219900, 166421, 127898, 195508, 303414, 171506, 147701,
    32489, 39102, 201570, 34412, 77664, 175444, 28673, 42924, 177452, 67350, 152279, 99012, 24891,
    90344, 248739, 67400, 4760, 162572, 3137, 58621, 123298, 81618, 315147, 25030, 165120, 227087,
    211463, 300366, 296854, 244211, 259053, 253679, 221878, 314847, 148728, 350073, 227362,
    192809, 207958, 294070, 5668, 223914, 16651, 107524, 208116, 100473, 341113, 330511, 182188,
    291395, 306492, 276301, 274561, 117007, 187397, 202922, 293670, 316721, 140934, 187501,
    136389, 189651, 338310, 306752, 241641, 19252, 153224, 150698, 158669, 90833, 96984, 245799,
    205141, 354581, 125688, 356568, 280970, 61531, 229279, 231927, 194452, 321200, 347359, 324012,
    292622, 206900, 126281, 360734, 313729, 328512, 353353, 169529, 262645, 47568, 269714, 199690,
    194816, 151505, 302356, 199884, 322741, 277784, 74968, 172595, 316961, 208974, 200762, 113614,
    27327, 109198, 47873, 229850, 195081, 47931, 109325, 281687, 49432, 49445, 327909]
private theorem eq49 : m48 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [219406, 57, 50718, 257023, 49472, 48221, 80249, 27688, 22848, 429, 48248, 103760, 31050,
    184823, 50884, 31486, 76855, 265, 63867, 934, 9428, 9958, 164455, 9939, 252662, 10433, 340,
    256856, 241985, 250798, 23058, 49918, 37340, 51079, 214924, 173111, 164423, 75887, 807,
    209819, 100784, 10396, 34882, 41089, 55906, 170292, 230880, 190041, 10300, 164573, 64719,
    215130, 160956, 92061, 226284, 111114, 147105, 307419, 53997, 63912, 215145, 75828, 241191,
    76610, 63976, 129469, 160505, 120235, 297409, 321448, 243133, 112345, 132234, 175648, 222043,
    145884, 263433, 49695, 191601, 260817, 128468, 122637, 305923, 160664, 112963, 58565, 198100,
    64149, 91012, 23040, 109719, 222230, 104421, 34298, 56030, 87098, 127701, 164622, 155786,
    243767, 262298, 297313, 28227, 262175, 128124, 11712, 83687, 258726, 137538, 48684, 315190,
    262673, 112523, 191897, 186167, 76996, 240832, 276215, 164071, 58457, 48763, 252930, 68721,
    14792, 12694, 153286, 294997, 28649, 305914, 166487, 171645, 148192, 106824, 237328, 93420,
    297534, 39129, 24205, 4299, 243753, 4312, 94322, 347659, 16098, 242021, 159954, 257983,
    253895, 116620, 320783, 201827, 347707, 149187, 282914, 294158, 157159, 326631, 49151, 53623,
    317571, 350873, 196347, 346088, 308786, 361158, 174990, 20153, 315910, 338952, 351812, 324412,
    301930, 288849, 352451, 223372, 47853, 50605, 21833, 327108, 169839, 304919, 297175]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -1, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [54776, 80222, 54790, 27908, 91387, 40795, 37552, 429, 28103, 80204, 38285, 143030, 9222, 50209,
    75616, 49472, 63660, 202, 75710, 48221, 231401, 63382, 9958, 31486, 103760, 86279, 111844,
    10433, 104477, 305898, 37340, 9939, 81033, 206078, 23058, 129501, 83131, 224036, 197622,
    75887, 64286, 1191, 28454, 10396, 103915, 10771, 132234, 56418, 55003, 9428, 173111, 63912,
    87375, 91012, 63976, 82344, 236611, 224947, 10300, 130393, 226284, 121347, 145884, 58457,
    52031, 118149, 34882, 56219, 234843, 28048, 23040, 241191, 230880, 34298, 41321, 91737,
    155786, 219726, 155326, 321448, 137974, 112345, 65701, 53065, 28227, 11712, 30254, 57068,
    114335, 197739, 121163, 56646, 39395, 200942, 252930, 42563, 128491, 326539, 3992, 132520,
    28649, 85701, 305914, 270346, 160664, 58565, 251088, 130569, 127949, 39129, 129699, 4330,
    94322, 253564, 345794, 280000, 87793, 259167, 201827, 347707, 149187, 157159, 314679, 79089,
    320852, 49151, 317571, 247835, 96065, 18690, 292188, 308786, 61451, 361158, 239599, 337993,
    303229, 97312, 223483, 169839, 248622]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -3, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [221768, 57, 29850, 50718, 48234, 91452, 48221, 80249, 22848, 202, 38298, 50209, 9222, 48248,
    63382, 27578, 75710, 184821, 50884, 226056, 934, 31050, 22493, 9958, 9587, 91414, 103760,
    53931, 340, 214924, 76037, 250798, 206078, 120235, 127312, 173111, 87375, 222230, 23115,
    109704, 1231, 807, 41535, 145884, 147104, 34882, 35523, 55906, 55962, 170292, 129469, 56030,
    35852, 92061, 243133, 65140, 197739, 260817, 278019, 58457, 3838, 294997, 122637, 305914,
    41089, 80753, 136968, 28047, 51115, 215145, 109719, 87098, 64737, 170393, 219726, 28810,
    12050, 290936, 65701, 2616, 56428, 30254, 127497, 183628, 114335, 109944, 109849, 315190,
    38859, 121554, 105995, 203873, 191897, 76996, 122918, 263383, 14710, 68669, 12694, 114675,
    24669, 39613, 67085, 29237, 89024, 166487, 173605, 32552, 347659, 110392, 16098, 87793, 44133,
    242021, 116317, 348636, 216518, 159954, 359387, 216659, 257983, 171892, 351352, 110635,
    248828, 216851, 228717, 196347, 316558, 346610, 52334, 361158, 335913, 169461, 129081, 21117,
    47443, 21151, 126313, 110976, 341672, 126690, 246679, 75009, 50605, 21833, 275670]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -1, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [221768, 80222, 27908, 429, 9081, 22392, 28103, 91387, 29887, 158, 9222, 91452, 202, 48248,
    50209, 75710, 31114, 184821, 80204, 27578, 48221, 40927, 91414, 22493, 63382, 226056, 103760,
    807, 127312, 53929, 22697, 113789, 214924, 10433, 229981, 164423, 81033, 250798, 209819,
    10685, 170233, 55003, 75887, 103915, 1231, 104477, 1191, 206078, 120235, 49918, 14710, 38285,
    87375, 63976, 82344, 10876, 48346, 114115, 28810, 92061, 321448, 41535, 226284, 211308, 56428,
    128491, 326539, 305914, 136968, 234843, 160936, 230880, 241178, 170312, 127701, 64737, 91737,
    219726, 297409, 12050, 155326, 101448, 137974, 112345, 43117, 185458, 65701, 53065, 11726,
    30254, 114335, 263260, 197739, 121163, 203873, 191897, 319140, 66099, 138881, 210859, 138662,
    3992, 165739, 12694, 118345, 67085, 28649, 89024, 99119, 161877, 332967, 192475, 26031,
    110392, 184716, 44108, 44133, 116255, 348636, 359387, 216659, 84550, 70267, 116620, 26097,
    347699, 149187, 216851, 167535, 18690, 218241, 223483, 62623, 270090, 74609, 288849]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -3, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [37177, 9081, 90921, 80222, 22303, 54790, 75471, 63107, 95, 37552, 27908, 119, 163214, 80204,
    169955, 22455, 91387, 34756, 75616, 224036, 246932, 158, 144819, 83149, 9297, 48221, 429,
    48248, 127312, 31114, 50756, 50209, 91452, 119852, 9222, 86279, 231401, 76204, 103760, 53929,
    9795, 275228, 202, 22617, 75710, 80776, 38285, 55003, 9428, 9666, 100739, 164423, 184821,
    232537, 63176, 111844, 158941, 9949, 226056, 297372, 52770, 81033, 83131, 9552, 111089,
    133616, 146697, 129901, 10433, 63382, 22661, 22697, 229981, 242945, 230880, 161544, 301648,
    28454, 127594, 305898, 129501, 98493, 251596, 33837, 23894, 104477, 1191, 91737, 224947,
    248698, 129925, 9452, 225849, 248901, 131131, 114166, 241176, 10685, 76285, 27891, 37340,
    10396, 235967, 75887, 120571, 49662, 56165, 109972, 209819, 188660, 99613, 130393, 234859,
    196369, 75759, 91012, 219589, 41321, 134938, 1288, 76563, 309376, 54031, 206078, 31530, 49918,
    56219, 234843, 103915, 63912, 87375, 100969, 82344, 117870, 64719, 207048, 155326, 226284,
    211308, 65657, 88984, 235029, 309693, 12082, 147449, 263432, 146468, 104952, 28385, 28047,
    76212, 109704, 127451, 63976, 64189, 55677, 236611, 82230, 25089, 64809, 89454, 297409, 2233,
    101448, 81118, 206350, 65701, 53065, 155720, 51242, 28227, 56428, 37926, 336799, 12397,
    114335, 11861, 81319, 320534, 236005, 202499, 127519, 111613, 90153, 77034, 253184, 52031,
    128491, 326539, 68633, 249504, 224219, 305914, 251159, 58565, 251088, 130569, 38220, 297552,
    198125, 59123, 118157, 105073, 136684, 1208, 63789, 41186, 202449, 219726, 219747, 98799,
    209219, 137974, 210618, 93558, 101464, 41535, 11712, 284856, 326461, 196629, 30254, 98698,
    282935, 81308, 35791, 100026, 131513, 191601, 77433, 41770, 102682, 137583, 284205, 156105,
    93661, 136261, 132363, 226817, 200942, 176884, 279817, 13408, 315215, 247580, 78367, 338067,
    122321, 249476, 234947, 226467, 41808, 243621, 25689, 66952, 48583, 225136, 48603, 3992, 2972,
    165737, 13629, 118345, 153942, 127898, 67085, 171506, 279845, 147701, 35418, 156380, 209200,
    14889, 192033, 28649, 85701, 339810, 270323, 266763, 177143, 77664, 175444, 177452, 99012,
    300244, 160664, 110335, 13974, 156531, 81595, 162572, 52996, 3137, 58621, 24983, 57605, 3190,
    165120, 4330, 103015, 99119, 227111, 241723, 345794, 253679, 280000, 314847, 116255, 227362,
    184366, 148788, 148873, 148893, 256960, 155373, 157048, 308693, 216659, 84550, 154643, 192960,
    16516, 149187, 209576, 157159, 332030, 79089, 320852, 247835, 113329, 316721, 96065, 168597,
    61451, 150698, 218241, 312835, 125868, 61674, 8883, 338423, 351561, 54759, 206900, 209774,
    338991, 218788, 260422, 110852, 223483, 313729, 281280, 184521, 242632, 199690, 302352, 80042,
    248622, 109325, 98254, 49432]
private theorem eq54 : m48 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [54776, 22260, 48201, 127021, 129422, 30047, 9232, 63660, 82197, 63640, 9958, 50265, 98454,
    54386, 37587, 99562, 49472, 173111, 127359, 226165, 37624, 321448, 1777, 336448, 56646,
    105144, 39395, 58457, 201022, 127949, 56117, 10112, 28048, 215183, 23040, 100955, 188678,
    64523, 155786, 93499, 145884, 243323, 147134, 50456, 262175, 302074, 135144, 57208, 12629,
    94204, 29174, 67241, 132520, 132167, 15578, 253564, 259167, 317571, 329993, 190568, 153962,
    310237, 308786, 235893, 337993, 229279, 37797, 97312, 314862, 281687]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -5, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [54776, 40260, 50674, 22260, 75484, 127021, 54806, 91424, 201531, 40883, 75772, 103392, 188607,
    63660, 114080, 197686, 75712, 1632, 109641, 173111, 63640, 55193, 276154, 127359, 336448,
    122364, 127949, 313030, 54386, 164698, 64286, 10112, 100955, 37624, 23268, 114158, 55306,
    155786, 321448, 117977, 50456, 39270, 56933, 56646, 181666, 58128, 260892, 191937, 138242,
    110192, 210859, 177364, 4668, 132520, 152268, 170929, 290182, 289297, 272966, 334725, 285362,
    329993, 308786, 314862]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-1, -7, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [40260, 50674, 40778, 48201, 54806, 82097, 22392, 27578, 91424, 30047, 9232, 129422, 27625,
    54864, 214880, 1632, 214924, 82197, 89281, 170233, 22493, 164478, 184623, 40927, 99562, 28103,
    98454, 54386, 1659, 164698, 136968, 153578, 37624, 807, 219695, 1777, 103901, 336448, 185521,
    232501, 160914, 10424, 160936, 100955, 188678, 120235, 31486, 183210, 28810, 109849, 263260,
    29174, 210859, 78430, 24141, 174027, 15148, 289297, 25030, 15651, 259053, 44133, 223914,
    26097, 254074, 153962, 196347, 292188, 335453, 353328, 328512, 270090, 47568, 85121, 264991,
    75247]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -5, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [54776, 40260, 50674, 22260, 261387, 22380, 75484, 54806, 29836, 127021, 22392, 91424, 9232,
    103392, 82197, 63660, 27625, 1632, 82097, 98454, 713, 55193, 40927, 28103, 232501, 63640,
    136968, 153578, 188678, 1777, 122364, 313030, 206057, 160914, 127359, 1659, 164698, 10112,
    160936, 100955, 63993, 64047, 114158, 183210, 155786, 156041, 137989, 276286, 147134, 231461,
    181554, 191937, 138242, 29174, 12877, 290182, 67511, 285362, 350935, 311546, 196347, 292188,
    335453]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -7, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [221768, 75401, 40778, 95, 63107, 22392, 29850, 48201, 54837, 80204, 164257, 144819, 91414,
    40927, 163214, 9232, 27578, 119852, 22777, 91452, 30047, 29887, 63218, 52942, 75710, 54349,
    104124, 9285, 63382, 50209, 53931, 127312, 129422, 38298, 103760, 22848, 127269, 22493, 9255,
    31083, 231403, 98454, 214880, 219440, 232501, 202, 9222, 119936, 230837, 50884, 50826, 226056,
    9587, 214924, 120009, 50835, 87375, 10089, 807, 31272, 55283, 155513, 40418, 224049, 82197,
    80461, 103493, 80753, 28047, 37585, 219695, 76285, 305254, 35523, 114115, 64091, 76502,
    206078, 966, 80234, 235925, 10104, 48443, 136968, 55962, 1208, 87098, 120235, 129965, 23616,
    85433, 23115, 160914, 104952, 31342, 153578, 164654, 184615, 35852, 258520, 111076, 129504,
    100354, 85830, 229954, 234843, 109704, 257061, 89373, 11036, 1659, 111559, 170312, 100866,
    55656, 64047, 64737, 120350, 213743, 165203, 326499, 147104, 87199, 56117, 160936, 170292,
    64484, 152031, 188678, 114154, 165178, 321803, 81118, 265356, 1777, 101023, 92720, 215677,
    163317, 2616, 146468, 247152, 114335, 263260, 197739, 101626, 290812, 192154, 294984, 32443,
    165739, 176651, 42843, 305914, 177143, 171675, 92466, 241191, 1231, 23281, 28810, 265768,
    92061, 12050, 93499, 98771, 137974, 272826, 290936, 111105, 207089, 161097, 81194, 225073,
    226353, 31715, 83497, 249074, 162516, 50456, 154298, 57831, 235693, 56428, 51469, 98698,
    121469, 81317, 109849, 38859, 127834, 121554, 156568, 105953, 226779, 153477, 203873, 191897,
    293624, 222315, 115113, 289254, 77034, 238293, 276392, 231797, 87524, 177348, 210652, 203437,
    210859, 68617, 135285, 12694, 130374, 13629, 23797, 119765, 68133, 128547, 171506, 52118,
    89024, 339810, 171635, 67279, 152277, 82344, 144854, 183210, 219726, 33889, 92580, 210618,
    43117, 98640, 203656, 103901, 65701, 81122, 130312, 166050, 192099, 130460, 30254, 137752,
    173452, 284403, 224338, 86408, 203337, 114242, 252775, 90099, 58737, 105995, 92978, 13293,
    66099, 58173, 39428, 222564, 51947, 14474, 226588, 14538, 32002, 185722, 58808, 102475, 36049,
    57381, 145981, 58388, 306015, 13567, 66925, 210223, 138881, 87293, 262339, 91115, 263383,
    210879, 224980, 14710, 225136, 14765, 226936, 2984, 25735, 121745, 206467, 123055, 253315,
    238236, 89823, 303414, 138314, 200407, 67112, 340122, 12772, 186298, 12790, 146045, 200951,
    186077, 39088, 270323, 201570, 34412, 331903, 25863, 43694, 148339, 99119, 227087, 253496,
    192475, 347659, 184716, 296854, 148448, 341620, 339197, 221878, 44108, 148728, 107236, 314669,
    257144, 116317, 348636, 216518, 244329, 273168, 359387, 171867, 87844, 220456, 171892, 70267,
    116651, 223914, 90663, 149119, 300852, 26257, 17204, 70920, 17304, 204423, 95189, 178907,
    45044, 358720, 204516, 312709, 359279, 261340, 258157, 157516, 333072, 59974, 300450, 318692,
    344533, 360134, 259634, 204683, 228717, 202922, 140930, 204855, 310132, 347406, 304509,
    201893, 61093, 83037, 252113, 274085, 346610, 96984, 205141, 354581, 282488, 125688, 19883,
    187966, 187983, 218691, 269531, 205357, 141955, 33314, 269554, 317245, 20524, 199552, 356242,
    313729, 21151, 169527, 47539, 307132, 200698, 359855, 264991, 302450, 296332, 255789, 255819,
    74968, 75009, 50605, 21833, 205985, 109198, 344757, 275670]
private theorem eq59 : m48 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [38, 37177, 22303, 35264, 22339, 57, 48168, 214786, 75471, 119, 33616, 80249, 109587, 37849,
    104146, 184821, 9452, 89271, 250798, 22455, 246932, 83160, 134596, 32173, 23594, 222230,
    196369, 34882, 76204, 301648, 51115, 135065, 76037, 243244, 120831, 243621, 146697, 120254,
    41089, 251614, 55795, 248901, 129469, 56030, 64523, 170393, 160614, 282528, 243133, 318951,
    176458, 302546, 50368, 282935, 269950, 54520, 76996, 307545, 105288, 290906, 57332, 281796,
    234947, 258803, 3838, 114592, 272874, 106394, 294997, 300366, 69681, 16098, 207958, 351352,
    5668, 195863, 338310, 96271, 203016, 360734, 269714, 302356, 199884]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -1, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [37177, 9081, 80222, 22303, 90921, 54806, 27908, 119, 75471, 91387, 22455, 48221, 158, 31114,
    48248, 184821, 111089, 151953, 33616, 9452, 10295, 91424, 301648, 10685, 196369, 129925,
    229981, 103915, 22697, 113789, 146697, 100253, 318951, 326539, 36092, 215183, 63789, 222230,
    55795, 248901, 170393, 48346, 64809, 185842, 155326, 101448, 160614, 272475, 65657, 176458,
    53065, 286889, 11726, 336448, 247396, 50368, 282935, 236005, 269950, 319140, 307547, 112463,
    234951, 226467, 114592, 78402, 78430, 118345, 77664, 26031, 244221, 178033, 350073, 351352,
    5668, 26097, 287707, 153224, 218241, 360734, 328512, 270090, 74609, 302356, 324140, 199884,
    80042]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -3, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [38, 75427, 22303, 82031, 57, 22339, 214786, 50723, 104146, 49493, 29836, 134813, 30984, 83160,
    249192, 33616, 34272, 75995, 158, 103807, 242815, 215058, 109587, 246932, 80249, 22496, 34882,
    131707, 23594, 31137, 134596, 146697, 135065, 111582, 129461, 82374, 37849, 161544, 76200,
    301648, 136215, 51115, 104421, 86688, 238210, 3351, 222032, 262583, 84228, 13570, 41089,
    225849, 32173, 103989, 10167, 40459, 249220, 76045, 28749, 109973, 170393, 65140, 318951,
    51249, 112463, 57332, 234947, 262554, 171349, 3838, 128424, 41808, 206625, 43561, 272874,
    320410, 207958, 351352, 228040, 291497, 53663, 361303, 195863, 325522, 89181, 224159, 129081,
    360734, 229657, 302356, 324140, 136541, 237158, 199884]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -1, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [37177, 9081, 80222, 22303, 50674, 22339, 214786, 75484, 75471, 29836, 91387, 49493, 119, 158,
    242815, 75995, 31114, 27954, 136215, 161544, 23011, 151953, 91424, 222032, 30984, 113781,
    229981, 215058, 184821, 225849, 28137, 100253, 10685, 76200, 22697, 134596, 51115, 215183,
    10906, 170416, 326539, 36092, 10424, 32173, 10167, 249220, 55795, 28749, 31445, 31638, 272475,
    65657, 88984, 318951, 286889, 196629, 57116, 236005, 54520, 90153, 319140, 112463, 43351,
    57332, 81440, 106146, 234951, 202687, 84228, 253207, 43561, 13672, 118345, 122786, 78825,
    300366, 203968, 178033, 69681, 350073, 351352, 294411, 74609, 302356, 324140, 136541, 318662,
    199884, 80042]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -3, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [221768, 37177, 80222, 22303, 40778, 9081, 40260, 50674, 29836, 75471, 54806, 63107, 95, 29850,
    75484, 22392, 27908, 119, 91387, 29887, 80204, 91424, 144819, 27578, 40927, 158, 91452,
    127312, 50209, 31114, 103760, 76204, 53929, 231401, 75710, 197251, 80261, 161544, 197611,
    226056, 22493, 9795, 184821, 54864, 30984, 232501, 22697, 113781, 229981, 164423, 91414,
    98454, 109561, 196369, 23616, 85433, 10433, 807, 170233, 129504, 85830, 22661, 82197, 250773,
    209819, 10685, 76285, 120502, 151953, 100253, 48346, 10295, 129965, 235925, 164698, 103915,
    230880, 131131, 219589, 64737, 114154, 237269, 206078, 214383, 120235, 160914, 80767, 234843,
    136215, 55795, 188678, 1191, 137974, 171044, 65741, 155720, 249505, 1659, 10424, 136968,
    28047, 160936, 1414, 82344, 257061, 183210, 165178, 41535, 318951, 65701, 53065, 56428, 30254,
    243492, 137752, 98698, 236005, 203769, 112463, 238293, 234951, 128491, 326539, 138881, 36092,
    14710, 283133, 28137, 104952, 170292, 249220, 63789, 100969, 127451, 84064, 56165, 170312,
    100866, 64189, 55677, 202449, 64047, 219726, 89454, 272475, 65657, 117939, 290936, 286889,
    146468, 185521, 183225, 196629, 173452, 57068, 12397, 282935, 81319, 320536, 203337, 263260,
    197739, 77433, 127519, 269950, 41770, 101059, 130068, 319140, 101626, 115113, 66099, 294984,
    279817, 103596, 267381, 222564, 112471, 113876, 112713, 58388, 191937, 166832, 154321, 41808,
    29174, 210859, 48583, 225136, 166881, 12694, 130374, 13672, 119765, 118345, 253315, 130104,
    138314, 39088, 270323, 77664, 25863, 156484, 123275, 99119, 184716, 148448, 342272, 15709,
    235166, 350935, 244221, 178033, 329962, 276609, 329974, 214118, 44133, 69862, 350073, 348636,
    227362, 224526, 300771, 216659, 167322, 192960, 26097, 259310, 216851, 167535, 280202, 338233,
    202922, 196347, 282074, 83037, 252113, 310202, 294411, 335453, 275823, 125868, 317217, 281280,
    270090, 169527, 242632, 142361, 74609, 324140, 318662, 80042]
private theorem eq64 : m48 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-3, -3, 4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [48201, 75401, 90921, 22455, 9232, 129422, 429, 30047, 214880, 119852, 91483, 38285, 9452,
    111089, 184615, 163214, 1632, 127594, 9285, 75887, 83131, 129925, 49662, 117870, 153578,
    10876, 219695, 49918, 114592, 23797, 99562, 56219, 1208, 114166, 152031, 104477, 64809, 88984,
    103901, 235029, 247152, 232690, 56641, 262339, 48603, 3992, 78402, 171506, 4739, 24141, 92466,
    203968, 148728, 314669, 216518, 5668, 313729, 62623, 302352, 319836]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -5, 8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 20 30 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [54790, 48201, 22380, 90921, 37552, 22455, 22793, 9297, 429, 312641, 38285, 9666, 111089,
    129925, 109592, 1632, 127594, 111844, 75887, 117870, 63912, 49662, 38202, 76527, 253184,
    52031, 83131, 56219, 1208, 100955, 63993, 153578, 104477, 64524, 1288, 309376, 188660, 64809,
    336799, 232690, 25689, 48603, 224219, 127898, 53220, 28649, 165851, 77775, 280133, 16516,
    61451, 313729, 302352, 180821]
private theorem eq66 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-5, -7, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22339, 48201, 75401, 22380, 22455, 30047, 214880, 185095, 127265, 114091, 184615, 134596,
    215058, 80234, 33580, 9285, 35523, 80362, 31272, 56117, 49662, 1208, 28749, 153578, 219695,
    114115, 23797, 83123, 241191, 38202, 88984, 43117, 103901, 249102, 121074, 232690, 56641,
    13293, 316772, 262339, 153210, 4739, 295187, 203968, 341620, 15678, 201348, 148728, 107236,
    314669, 216518, 310671, 313733, 302356, 136541, 319836, 199884]
private theorem eq67 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -5, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [48201, 75401, 22380, 49493, 279712, 185095, 91483, 214970, 312641, 9666, 109592, 83443, 129925,
    80362, 1632, 260719, 117870, 33580, 252533, 31272, 49662, 82230, 104333, 309376, 31638, 38206,
    76527, 253184, 23797, 83131, 113752, 56219, 81044, 63993, 104477, 64524, 188660, 51391, 65645,
    146886, 249102, 121074, 247152, 232690, 56641, 122048, 317384, 316772, 258804, 48603, 101820,
    53220, 77775, 139151, 203968, 317545, 216518, 227431, 310671, 279326, 313733, 302352, 136541,
    319836]
private theorem eq68 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 5, 5) (-7, -7, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,3,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,1,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,3,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,1,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-1,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-3,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-1,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,5,5) (3,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-3,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,5,5) (1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 29 dirs19 dirs29 (2,5,5) (-5,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (2,5,5) (-7,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 19 29 dirs19 dirs29 (2,5,5) (-3,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,5,5) (-1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 19 29 dirs19 dirs29 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo6.R05.PosZ
