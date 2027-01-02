/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R02Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R02.PosZ
/-- Packed bitset 0 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask0 : Nat := sunMask% [
  "ffaaffefeefeafbeaeafafaaafaaaaafaafaffeeeeffeeeeafaaafafabafffeeeeffffffbfbfaag12/afaa",
  "aaafefafafaaafafafaaafaaaaefaaaaffffaaafaaaebfbbfbff67ffff6776ffffffff7f66ffffffef676e",
  "ef67f6efe76effffffef6766ff7f6eff6f66efffe6ef6766g11/7ef6766ffffffefefeeef6766ef77e7ff6",
  "f66efefeeff77f7g147/233eff6f6afffaeffff22affafaaff222eff666bff266aff222aff272fff22abff",
  "aaaafffa2eff766ffffffbffbb3aff2f2aff22fffffffaffaabaff2aaffffffaff226bfff33fffaabeff67",
  "fafff26afff2faffaeafff22fffffffbff2e6ffffffaff232fff23abfff32afffeaeff77effffffaffaa2a",
  "ff232affaffffffffbff333aff2a2ffff23eff666bffbb3ffaaffeffefeaffeffafaffeafaafeaffafefff",
  "fffafaafeafaafeafaefeffaffebfaafeafbffeg12/afaafeafaafeafaeffafeffeffffffafaafeffbfffb",
  "feffeffffffff23f3efe677bf3737afafafbfbffbffffffef66f7ffffffbf3333afa2f3ff222bbff22faff",
  "fabef6ff7ffffffffaaa3af2223af222faf6f23af2a23ff22e3ff3f33afabag10/32fffffffbf373faf3f2",
  "feffeefaf322fef766fafba6faf322faf32afff3f2fbf362faf3fafeff77fffffffaf3fefef322fbf333fa",
  "f3f2faf322fff72afff3f2faf322fbf33ffff2affff66ffaf76ffafbfffafaaffbf33ffffffffafa2ffbf2",
  "6g10/22ffff3affaf3g15/af2affaf22ffaf26ffafafffaff2ffaf22ffffffffbff2g11/aabeffefebffff",
  "fafffafffffffefffeaeffeeeffffffaffaaafffaabfffbbfbffaaaffffffefffeeffffffefffeeaffaaaa",
  "ffaafafffaaaffeaag10/aaaffaaebffbbbg147/223eff6f6aff62eafff22affaaaaffff2eff666fffffff",
  "ff622eff666ffffffbff222affff6fff766ffffffafffe2aff222aff2ffafff22bff3f3aff6a2ffff22aff",
  "a26fff33fff266bef6676af3666af2f62afaaeaffffffef6667afa66fef2f62af2262ff226bbf2262af7fe",
  "aef6766ffffffafbae2bf2f66af226fafff62bfbbfbaf22e2ffaf6abfafe7ff3373ffffffff6ef6ff7ef7f",
  "faffaffffffff2ff2fffffffffaf6ffffffff2af2ffffffff2af2ff3ff2ff6ff6ffffffffaaf3ff3ff3ffa",
  "fffff2ff6ff2af2ff3bf3ffffffff6ef6ff3bf3ffffffefeff6aff6f6afafa2afaaefff2222efe667afa36",
  "6ef2222aff2f2ff222abf222aafbfaaefef66ffffffef6feeffffffaf222faf2fa2ef6666ffffffff2f22a",
  "ffaaebf3333g146/33bg13/bf3f7bffbbbbff777fff777fffb37fbf333fbfb3bbff333bbfbbbbbf3fbbff7",
  "77g13/bf333bbf333fbf3f3fbf333bbf33bbff3f3fbf733fbf333bff3373ef66f7ef7f66af2fa2afaaaaaf",
  "2222ef6666efa2f6af2222af2222ff2f2abff222afbfa3ef676eg12/af2222ef667fafff22af2222af63af",
  "ff2fa2afa2a6bf7333ff3373ef6776af3e26ff2f62affaaaaf2226ef6666aff267afafaaaf2222ff222abf",
  "2262af3fa2ef6f66ffffffaf2aa2ffffffaf222fbf3f33afa226ffffffffafaaaf2226ffbbbbff2327ffff",
  "ffff7766afbfa6ffffffaf33ffef67f6afa366ffffffaf2327ff232ebfabaeffffffef6766ffffffaf2baf",
  "af6726aff32faf2f26af2336aff3a6ff2f26af332ebfbfb7g146/b333fff777fff777ffbf33ffffffffb33",
  "3fff777ffb377bfb3b3bfb733ffbfbfffb3b3bfbfb3fff777ffffffbfbbb3ffb333bfbb3fffffffbfbf3g1",
  "1/77bfb337bfbb33ff26ffef6effaf3effaf3fffbfaeffbf36ffef66ffafa6ffaf26ffaf36ffff26ffbff6",
  "ffaf3fffefefffffffffbf3ffffffeffaf26ffffffffaf26ffafffffff2fffafaeffbf37g149/2f3ef6f77",
  "af3626af2f22afaaaaaf2222ef6666bff3f7ffffffbf2222ffaaaaff2222af3fa2ef676fffffffefabafaf",
  "2232ef676fafff22af2223af22f2ff2f62af2226bf3333ff3a63ef7e76ffbeeeafbf7aafbfeaaf3e62ef7f",
  "66afba6faf3a62bf3b73ff3a6abffa63ef3fe2ef7f66ffffffff7ee6ef3e62af3a7faf3f66af3b62afbaf6",
  "ffff6faffe66fffffffff223eff67faff626affff6affaaaaff222efffeeaff266ffffffaff232fff23abf",
  "f333afffa2eff766ffffffbffbbfeff666aff26fbffff2aff222fff2a2fffff2aff22effffffff2f23ef66",
  "f7ef7627af2f23afaaabffffffef6667afaaefaf2a23af222ffff2abffffffbf3fa3g12/bfbbbfaf6263af",
  "222faf2f23af6233eff6e7ff2f23ffffffbf333bff2227efeefeaf3626af2fa6afaaaeafa2f6ef6666afbf",
  "66af222fff22a6ff333fbfeaaeafffa6eff766ffffffef6ff6af2226bf337faf2fa6ef2226af22a6ff2f26",
  "af2226g150/"]

/-- Packed bitset 1 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask1 : Nat := sunMask% [
  "ffaaffefeefeafbeaeafafaaafaaaaafaafaffeeeeffeeeeafaaafafabafffeeeeffffffbfbfaag12/afaa",
  "aaafafafafaaafafafaaafaaaaafaaaaffffaaafaaaebfbbfbff67f7ef6776ffffffff7f66ffffffef6766",
  "ef67f6efe766ffffffef6766ff7f6eff6f66efffe6ef6766ffffffff7ff7ef6766ffffffefefeeef6766ef",
  "77e7ff6f66efefeeff7777g147/233eff676afffaeffff22affafaaff222eff666bff266aff222aff232ff",
  "f22abffaaaafffa2eff766ffffffbffbb3aff2f2aff22fffffffaffaabaff2a2ffffffaff226bfff33fffa",
  "abeff677afff26afff2faffaaafff22fffffffbff266ffffffaff232fff23abfff32afffaaeff776ffffff",
  "affaa2aff232affaffffffffbff333aff2a2ffff23eff666bff333ffaaffeffefeaffeffafaffeafaafeaf",
  "fafeffffffafaafeafaafeafaafeffaffebfaafeafbffeg12/afaafeafaafeafaaffafaffeffffffafaafe",
  "ffbfffbfaffeffffffff23f3ef6677bf3737afafafbfbbbbffffffef66f7ffffffbf3333af22f3ff222bbf",
  "f22fafffa3ef6ff7ffffffff2aa3af2223af222faf2f23af2223ff22a3ff3f33afabag10/32fffffffbf37",
  "3faf3f2feffeefaf322fef766fafb26faf322faf322fff3f2fbf322faf3fafeff77fffffffaf3fafaf322f",
  "bf333faf3f2faf322fff32afff3f2faf322fbf33ffff22ffef66ffaf36ffafbfffafaaffbf33ffffffffaf",
  "a2ffbf22g10/22ffff32ffaf3g15/af2affaf22ffaf22ffaf2fffaff2ffaf22ffffffffbff2g11/aabeffe",
  "febfffffafffafffffffafffaaeffeeeffffffaffaaafffaabfffbbfbffaaaffffffefffeeffffffefffee",
  "affaaaaffaafafffaaaffaaag10/aaaffaaebffbbbg147/223eff6f6aff626afff22affaaaaffff2eff666",
  "fffffffff222eff666ffffffbff222affff2fff766ffffffafffa2aff222aff2ffafff22bff3f3aff2a2ff",
  "ff22aff226fff33fff2263ef6676af3666af2f62afaaeaffffffef6667afa26faf2f62af2262ff226bbf22",
  "62af3fe2ef6766ffffffaf3ae2bf2f62af226fafff62bfbbfbaf22e2ff2f62bf2f67ff3373ffffffff6ef6",
  "ff7ef7ffaffaffffffff2ff2fffffffffaf6ffffffff2af2ffffffff2af2ff3ff2ff6ff6ffffffff2af3ff",
  "3bf3ff2fffff2ff2ff2af2ff3bf3ffffffff2af6ff3bf3ffffffef6f76aff6f6af2f22afaaafaf2222ef66",
  "67afa366af2222aff2f2ff222abf2222afbfaaef6f66ffffffef6fe6ffffffaf222faf2f22ef6666ffffff",
  "ff2f22affaaebf3333g146/333g13/bf3f3bbfbbbbff777fff777fffb37fbf333fbf333bff333bbfbbbbbf",
  "3fbbff777g13/bf333bbf333fbf3f3bbf333bbf33bbff3f3bbf333fbf333bff3333ef6677ef7f66af2f22a",
  "faaaaaf2222ef6666afa2f6af2222af2222ff2f2abff222af3fa3ef6766g12/af2222ef667fafff22af222",
  "2af23afff2f22af2226bf3333ff3333ef6776af3626ff2f22affaaaaf2222ef6666aff267afafaaaf2222f",
  "f222abf2222af3fa2ef6766ffffffaf2aa2ffffffaf222fbf3f33af2222ffffffffafaaaf2226bfbbbbff2",
  "327ffffffff7766af3f26ffffffaf33ffef67f6afa366ffffffaf2327ff232ebfabaeffffffef6766fffff",
  "faf2bafaf2326aff32faf2f26af2336aff3a6ff2f26af3326bf3f37g146/b333fff777fff777ffbf33ffff",
  "ffffb333fff777bfb377bfb333bfb333ffbbbbffb333bfbfb3fff777ffffffbfbbb3bfb333bfb33fffffff",
  "bfbf3g11/77bfb337bfb333ff26ffef66ffaf36ffaf3fffafaeffbf36ffef66ffafa6ffaf26ffaf36ffff2",
  "6ffbff6ffaf3fffefefffffffffbf3ffffffeffaf26ffffffffaf26ffafffffff2fffafaeffbf37g149/2f",
  "3ef6f77af3626af2f22afaaaaaf2222ef6666bff3f7ffffffbf2222ffaaaaff2222af3fa2ef676fffffffa",
  "fabafaf2232ef676fafff22af2223af22f2ff2f22af2226bf3333ff3a63ef7e76ffbeeeaf3f72afbfeaaf3",
  "a62ef7f66afba6faf3a62bf3b73ff3a6abffa63af3fe2ef7f66ffffffff7ee6af3a62af3a7faf3f62af3b6",
  "2af3af2ffff6faffa66fffffffff223eff67faff626affff2affaaaaff222efffeeaff266ffffffaff232f",
  "ff23abff333afffa2eff766ffffffbffbbfeff666aff22fbffff2aff222fff2a2fffff2aff226ffffffff2",
  "f23ef66f7af3627af2f23afaaabffffffef6667afaaefaf2223af222ffff22bffffffbf3fa3g12/bf3bbfa",
  "f2223af222faf2f23af2233eff6e7ff2f23ffffffbf3333ff2227efeefeaf3626af2f26afaaaeaf22f6ef6",
  "666afbf66af222fff2226ff333fbfaaaeafffa6eff766ffffffef6ff6af2226bf333faf2f26af2226af22a",
  "6ff2f26af2226g150/"]

/-- Packed bitset 2 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask2 : Nat := sunMask% [
  "g176/eg95/eg162/bg18/effffbfffffbeg10/bg17/bg29/bg11/beg29/eg10/aebg21/bfbg15/eg17/efe",
  "fffffbfffffeg15/afag21/bfbffffeg11/eg10/bg16/bg12/afeffffffffaafeg14/effeffeffeffbg20/",
  "effffffffag17/eeffffbg78/aeg40/bg17/eeg52/eg83/eg173/aebfffffeg22/eeg22/ebfffbg41/beg2",
  "8/beg162/eg10/eg12/eg22/eeg35/eg28/eg11/eg15/effeffffffffbg23/eeefffefffffffefffffffff",
  "bffffffffeg17/effffffffbbg11/bffffeeefffag23/effeffffffffaffbffffffffag12/afeg20/eg11/",
  "eg12/ag10/eg11/eafag44/affeg11/effffffffaffeffeg11/bfffffag26/eg20/eefeffffffffaffeg34",
  "4/bg17/bg11/bg104/eg10/eg11/eeffffeefffffeg34/eg573/eg12/eg199/bg29/bfffbfbg27/bg53/bf",
  "ffffffeg11/afffffbfffffefffffffffag17/bg13/bg15/efefffffffffbg11/bfbg28/eg29/eg113/eff",
  "feg11/efebg20/efefffefffffffeffffaebg27/bg10/ebefffffffffeefbg11/bg20/effeg10/eeffffff",
  "fffefeg32/effeg23/eg20/eefeffeeeg163/"]

/-- Packed bitset 3 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask3 : Nat := sunMask% [
  "g272/eg467/bg23/ag83/bg79/eg371/eg101/eg333/eg11/bg37/efffffffffbg59/ag83/eg95/bg23/eg",
  "17/bfffffag59/ag347/bg17/bg11/bg127/efffffeg41/eg1049/eg143/efffeg49/efffffeg41/eg45/e",
  "g59/eg55/eg163/"]

/-- Packed bitset 4 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask4 : Nat := sunMask% [
  "g272/eg192/bg11/bg17/bg41/bg41/afbg21/bg43/bfffffeg15/afag28/eg11/eg10/bg29/bg10/eag49",
  "/eg27/effffbg78/aeg40/bg155/eg173/aebfffffeg47/bfffbg41/beg28/bg163/eg47/eg142/effffff",
  "fffbg36/bg11/bg10/ag60/ag22/eg24/ag23/afag68/eg17/bfffffag59/affeg344/bg17/bg11/bg127/",
  "eeffffeffffffeg851/bg113/bg47/bg41/bg172/efffeg49/effffaeg28/bg11/beg10/efbg11/bg20/eg",
  "59/effeg23/eg21/eg170/"]

/-- Packed bitset 5 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask5 : Nat := sunMask% [
  "g272/eg467/bg23/ag23/efffffbg53/bg139/eg747/eg11/bg25/eg11/efffffffffbg83/eg59/eg95/ag",
  "23/afffffeg17/ag59/ag347/bg29/bg127/efffffeg1091/eg143/efffeg11/efeg27/efffffffeg47/eg",
  "45/eg59/eg53/eg165/"]

/-- Packed bitset 6 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask6 : Nat := sunMask% [
  "g176/eg95/eg193/eg71/eg29/eg12/bg65/bfffffeg46/eg11/eg42/effffffffeffeg20/effeffbg20/e",
  "g32/bg139/eg312/bfffffeg23/eg23/bg286/eg65/eg11/eg51/efeg11/efffffffffbffffffffeg17/eg",
  "32/ag23/eg59/eg11/eg98/effffffffeffeg20/ag26/eg23/effffffffaffeg344/bg17/bg11/bg104/eg",
  "10/eg11/eeffffeffffffeg851/bg95/eg65/bg17/eg196/efffeg49/eg47/eg12/bg32/effeg23/eg32/e",
  "ffeg23/eg23/effffeg163/"]

/-- Packed bitset 7 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask7 : Nat := sunMask% [
  "g176/efeg23/eg77/eg154/abffffeffffffbg16/bbg10/aefffffbg10/bbg11/efffffeg16/bfffffaag1",
  "0/afffffeag22/afbfffefffffffeg40/bffffeg13/afffffefffffffffaaafffbfffffeg18/eg22/affff",
  "fefeg21/ag10/eag10/bfffffag11/bg18/afeffbbffffeeg16/befeg21/bfffffeg46/bfffffaaeg11/ag",
  "16/aafffbbfffffbg41/bg28/bag10/bg11/bfffffbg35/bbfffffbg11/afffffeg11/ag155/aaffffefeg",
  "22/eeg22/bbfffbbg17/eeg10/eefffffffffaag10/efeg15/aag160/efefffffeg17/eg22/eeg22/eeg10",
  "/eeg27/eeefffffffffeeg51/eeefffffffffbfeeg20/efeefffffffffafeg21/bffffbg173/effffffffe",
  "g16/beffffffffefffffbfbbfffffbffaebg52/efeg16/bg329/bfffffffffbg17/bfbfffffffffbfbg21/",
  "bg37/bg15/eg23/effeg10/eg11/eeffffeg11/eeffffeeg20/eg56/eg26/eg11/bg62/efffffeg599/bff",
  "ffffffbfbg39/bfbbffbfbfffffffffbfbbg16/bffffffbg20/bffbg10/bg12/bffffffffbffeg14/bg11/",
  "bffffffffbg20/bffbfffffeg11/eg23/bg172/efffeeg48/affffaeg11/ag16/bbffffbfbffefag12/bg3",
  "2/eefefffffeg15/efeg22/eg17/eeffffeg12/eg21/eg18/eg151/"]

/-- Packed bitset 8 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask8 : Nat := sunMask% [
  "g176/efeg269/bg16/bbg10/bg17/bbg40/bag40/eg13/eg45/eg13/eg15/afag28/eg30/eg21/ag11/ag4",
  "7/afeffffffffeg18/efeg21/bg58/aaeg11/bg16/ag11/bg70/beg10/bg17/bg54/eg173/aaffffffeg23",
  "/eg23/bfffbbg40/bag10/efeg15/bg163/efffffeg40/eeg35/eg28/eeg10/eg65/eg58/bffffbg182/eg",
  "16/beffffffffeg17/bfbg401/bfffffffffbg17/bfbfffffffffbg61/bg42/eg22/eeffffeg198/efffff",
  "eg610/bg108/bg32/bffeg14/bg11/bg29/bffbg41/bg172/efffeg49/effffaeg28/bg10/efeg12/bg41/",
  "eg15/efeg59/eg21/eg18/eg151/"]

/-- Packed bitset 9 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask9 : Nat := sunMask% [
  "g178/eg23/eg232/ag41/aeg52/bfffffbeg40/eg59/eg13/eg15/abag51/efffffeg23/ag11/ag47/afef",
  "ffbffffeg18/efeg21/bg52/bfffffaaeg11/bg16/aaffffbfffffbg41/bg28/bag28/bg36/bfffffbg17/",
  "eg11/ag155/abffffeg95/bg29/abg160/efffffffeg40/eeg34/eeg27/eeg10/eeg129/bg182/eg17/eg1",
  "7/bfffffbg406/bg27/bfbfffffffffbfbg75/eg23/effeg22/eeffffeg12/eg26/eg56/eg101/efffffeg",
  "599/bg88/bffffffbg23/bg32/bffeg14/bg44/bg214/efffeeg48/effffeeg11/bg16/bbffffbfbffffbg",
  "46/efffffffeg15/efeg22/eg36/eg40/eg151/"]

/-- Packed bitset 10 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask10 : Nat := sunMask% [
  "g176/efeg359/eg42/bg71/eg110/eg17/eg11/bg20/effffffffeg20/eg80/ag13/bg99/bg11/bg17/bg2",
  "36/eg23/eg23/bg59/eg292/eg11/eg51/efeg11/eeg35/eg26/bg200/effffffffefffffffbfffffffffb",
  "fbg71/bg329/bfffffffffbg17/bfbfffffffffbg61/bg53/eg11/eeffffeg815/bg41/bbg76/bg21/bg17",
  "/bg11/bffffffffbg20/bg20/eg23/bg172/efffeg49/eg45/efeg12/bg35/eg23/eg59/eg192/"]

/-- Packed bitset 11 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask11 : Nat := sunMask% [
  "g176/efeg23/eg305/eg29/eg114/eg16/bag59/eg83/eg29/eg74/bfffffafeg11/ag17/ag81/bg11/bg1",
  "1/bfffffbg35/bg193/bg53/bg77/bg245/eg29/eg11/eg51/efefffffffffbfeg23/eg39/bg173/eg26/e",
  "ffffffffefffffffbbfffffbffafbg71/bg329/bfffffffffbg17/bfbfffffffffbg23/bg91/eg11/eefff",
  "feg198/efffffeg599/bffffffffbg41/bfbbg14/bfbg17/bffffffbg34/bg21/bg17/bg11/bg247/efffe",
  "g49/efffffeg11/eg24/bg53/eg23/eg40/eeffffeg12/eg40/eg151/"]

/-- Packed bitset 12 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask12 : Nat := sunMask% [
  "ffffffffefffafbfafafafaeg11/effffffffefeeefafffeg10/effffffffbfbeg12/ag11/afefag11/afe",
  "fafaffffffeffbfeeffbg11/7f7fffffffff7f7g19/efff7fffffffff7f7fff7fffffffffeg45/7fefffff",
  "ff6g11/7g151/bbefffffafffafffffabg10/aaffffffbffffeafffabefffffffffaaffffebafffaaefffe",
  "fffffffbffffbffffffefffeg11/abafffag11/eebffffbffffebefffffefffafffffbg11/ag12/effffff",
  "effffafffffefffffbefffeag24/eg15/bbg16/eefffffbffffffeg11/afaffeg11/effffffafaffeg17/e",
  "ffeffeafbg15/affffeffffffafeg15/efefffffbffffffffeg11/bffff7fff3fffbfafag25/bf7f3bffff",
  "ffff6fffffffffbfffabffeg21/bf6f2g15/2fefffbffbg16/efffffffbfff3fafffbg23/7fafff3fefffa",
  "fffff2fffff6fafffag13/ag11/bg15/6fffffag11/afbg17/eg31/eg17/6fffffffffeg17/ef6g27/ef6g",
  "26/beffffebfffffeg16/eg12/affffbfffffbg18/eg11/eg11/ag34/ebffffbg150/efffffefffffefffa",
  "g29/afefffeg11/7g11/efffffffeg29/efffeg11/3fffff7fffffffefff7fafbfefbf3f7g19/afef6fef6",
  "f6fefff6fff7fefffafffafffeeefffefffffffaffffeffffffbf7f7g15/2feffffffeffffffff7g11/6g4",
  "7/7g11/eg11/eg11/eg29/3g11/7fffff7g23/efeg11/eeffffffefef6eef6fffeffffeffff6fff6f6efff",
  "fffefffefffffffef7ffeg22/6effffffffeffeffffeg171/7f7g21/bf7fbfbffffffffbfffffbffbffbg3",
  "0/bf7g13/7bff7fffff3fffff7f7fbf7f7bfffffbef6fffef7f7fff7g13/eeffffffffbfffafaf3fefffee",
  "ff6f2bffffeaafbfebefffeg21/ef7g11/afffffffff2ffeffbfaeffff7bffffffeffffeefff7g25/efff6",
  "fafffebefffaaffff2affff6ag10/eg19/bg15/3g12/efffffeg10/bfffffffff7f7fffbfbg33/7f3fffff",
  "bfffbg37/3g11/3fffffbfff7fffffbfbg161/7fffff7g29/7g59/7g29/7g329/eeg22/eeffffeeffffffe",
  "fffeeefffefffffffeg11/efffeg11/efeg15/eeg10/effffffeffffeffffffag10/eg11/efffffebfffff",
  "bfffffbffffefffffebffffeg53/eeg10/efeg27/eeg10/6effffffeffffbffff3affff7bffffffefffeff",
  "fffffbg11/efffeg11/2ag28/ebefefffefffefaf2f6bg18/afafefaf2f6bffff6g17/eg25/af6f6g11/7b",
  "ffffffff7g11/7f7fffffefefeffeff7f6fefffeeg11/eg10/7eef6f6fff7fffff7f7fffefeefffffeg12/",
  "efeffeg10/7g12/eff6fefffeg159/"]

/-- Packed bitset 13 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask13 : Nat := sunMask% [
  "g216/eg47/efffffffeg165/eg15/eg25/efffefeg17/efffefeg57/eg169/bfbg23/bg27/bg17/bg11/bg",
  "113/bfffeg47/eg313/efffffbfffffeg29/eg29/eg11/eg11/bg35/bg155/efffffefffffefffeg29/efe",
  "fffeg61/efffeg25/eg11/bfbg21/efefefefefefefffeg13/afffeg13/ag61/eg113/bg41/eg23/efffff",
  "efffeg23/eg11/eg37/eg203/bg57/bg85/bg27/bfbg115/efffffefffffefffffeg1091/eg73/eg69/efe",
  "fefffefffffafafeg19/afafffefefffffffeg17/eg25/bg47/efefffffffffeg29/efeg39/efeg29/eg16",
  "5/"]

/-- Packed bitset 14 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask14 : Nat := sunMask% [
  "g272/eg163/bg11/bfffffag11/ag17/eg11/bg11/eg29/eg17/bg11/eg11/ebg16/bg11/bg30/efffffbf",
  "ffffag41/bg16/effffffbg20/bg14/effffffffeg20/effeffeffbg20/effffffffeg17/efffffbg77/eg",
  "13/ag29/bg15/afeg312/bfffffeg23/eg23/bg83/bg166/ag29/eg71/eg11/bg27/bg23/efefffefeffff",
  "fefffffffffbffffffffeg17/eg212/efeg11/eeffffffffefefffeg20/eg23/eg23/effffffffeffeg344",
  "/bg19/bfffffffffbg61/bg53/efffffefffffeeffffeefffffeg59/eg16/bg15/bfbg35/bfffffbfffbg3",
  "7/bg17/bg11/bg731/effffffeg11/ag10/eg11/efffffeffffffbg16/ebg58/eg66/bfffffbfffffbg47/",
  "bg28/efffeg11/efebg26/efffffffeg17/eg27/efeg12/bg35/eg10/eeg11/eg35/efffffeg17/eg23/ef",
  "fffeg163/"]

/-- Packed bitset 15 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask15 : Nat := sunMask% [
  "g152/7f7fffffffff7f7g19/efff7fffffffff7f7fff7g55/7fffffffffeg11/7g152/bg17/bg29/bg23/b",
  "g17/bg47/bfffffbg53/bg17/bg41/bg23/bg18/bg53/bg17/bg63/7g65/eg47/eg175/eg31/eg17/eg27/",
  "ef6g27/efeg26/beffffebfffffeg16/eg42/eg11/eg47/bffffbg166/eg29/eg29/eg41/eg37/bf7f7g19",
  "/afef6fefefefffff7g13/afffeeg12/effffeg26/efeg183/eg14/eg12/efeg27/eg13/7g26/effffffff",
  "eg179/7f7g23/7fbg16/bfffffbg30/bg15/7bg14/7fffbf7f7bfffffbef6fffef7f7fff7g13/eeg14/eg1",
  "1/6fefffffefffffefffffeg35/efffffffffeffeffffeeg22/7g29/6fbfffebfffffbfffffeffff7ag46/",
  "7g12/eg26/7f7g39/7f7g59/7g185/7g29/7g419/eeg28/eeg10/eeffffeg35/eg17/eeg196/6g12/bffff",
  "fag12/eg39/6ag182/7fffeffffeg11/eg12/efffffff7g14/eg18/eg197/"]

/-- Packed bitset 16 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask16 : Nat := sunMask% [
  "g152/7f7fffffffff7f7g19/efff7fffffffff7f7g13/eg45/7fffffffffeg11/7g295/ebffffffefffeff",
  "fffbg11/ag24/bfffffeffffffefffebg40/bbg16/eefffffbg72/bg29/bg46/bffff7fffffffbfefbg25/",
  "bf7f3bffffffffefffffffffbffffbg44/efeffffffbg305/beffffebfffffeg16/eg12/affffbg24/eg11",
  "/eg219/eg29/ag17/7g11/eg41/eg29/7fffffffff7f7g23/7fff7f7g87/7g167/eg14/eg12/ef6g20/eg1",
  "8/ef7ffeg23/effffffffeffeg176/7f7g23/7fbg16/bfffffbg30/bf7g13/7bg18/bf7f7bffffffff7fff",
  "ff7fffff7g31/3g11/3fffffffbg33/7g11/bg17/bfffff7fffffffeffffeeg29/efff6fafffebffffbbff",
  "fffaffff6eg10/eg35/3g12/eg26/7fffffffbg33/7f3fffffbg41/3g11/3fffffbg11/bg618/eg29/efff",
  "fffeffffeeg11/eg46/eg196/6g12/bffff3affff7fffffffeg27/eg11/2ag28/ebefefffefffefff6f6g1",
  "9/afefffafefebffff7g17/eg25/bf6f6g11/7bg42/effffeg11/eg12/eg22/efffffeg12/eg28/eg168/"]

/-- Packed bitset 17 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask17 : Nat := sunMask% [
  "g14/bfbg31/bfbfbfffbg17/bfbg17/bg11/bfffffffbfffbbffbfbbg10/bfbfbffbg32/efeeefeffeefef",
  "efffffffefffeeffffeg12/eefefeg37/eg173/efffffeg17/bg11/bfffffbfffffeg23/eg35/afffffag1",
  "7/bfffffffffabefffffefffeg17/bfffffffbfffeg12/affffbag11/eeg11/efffaabfffbbbg11/bfffbb",
  "afffaag17/bffffffeg23/affffeffffffag11/effffefffffeg11/eg12/effffeffffffbg17/effffeg11",
  "/eg11/bffeg39/bfbfbbffbffbffaffbg10/ag15/afabbfbfbfffffbg17/ebg10/eg11/afffffffbfbfbg1",
  "3/afbfffffffffafffefffffffefbfffffbfafffffffffbfafeg11/efbfefffbfbfbfffbg17/ag11/afffb",
  "g153/efffffbg17/efffffeg11/bg29/eg11/eg11/bg11/ag189/ag23/eg11/bg29/eg11/efffffbg23/ag",
  "11/afffffbffffffbffefffffbfeg21/efefffefefffffffffbfeaffafebg11/effefeg11/eaffbg23/bff",
  "bg10/effffffbg152/effeg20/efeeefffffefefefffffffefffffffffeg11/eeg12/efefeeffffffffefe",
  "g12/eg318/efffffeg19/bfbfefffeeffbfffbfbfbfffffffffbfaeffffffffbfefefffeg13/bfbg15/aff",
  "fag17/aeffffbfffffffeffffeefffeg13/eg11/efffefffffffefffeeffffeeg16/eg31/efffeeg17/eg1",
  "0/ag11/eg19/effffeag11/efffafffbfbg13/efefefffffffefafafbfffbfbfffafffffffafffbeafffae",
  "g10/aebfbfbg582/bffffffbfbfbg39/bfbbffbffbffffffffbfbg15/bfbfffbfbbg12/bfffbfbg15/bg11",
  "/efeffffeffbfeg15/bfefeffffeefbfefffbffbffbffbffbfeag10/eg17/eeffbffbg17/bg16/eeg10/bb",
  "g36/bg16/bffffbg29/bfffffffbg11/bfffbbffffbbg22/ebefefffefffeg19/efefeg13/efffeg17/eg1",
  "5/bfffbffffbbfefefffffffbffffbeg17/bffffbg11/effffeg13/effffeg23/eg16/eeg12/effffeg18/",
  "efffeeffffeeg162/"]

/-- Packed bitset 18 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask18 : Nat := sunMask% [
  "g176/eg403/ebg10/eg17/bg42/eg46/bg18/bg59/eg35/eg110/ag13/ag29/bg17/eg33/bg17/bg29/bg7",
  "7/bg487/bg29/eg41/eg11/ag51/efeg11/efffffeg17/eg12/eg26/bg200/effffffffeg50/eg23/eg356",
  "/bfffffbfbfffffffffbfbfffffffffbg61/bg53/eg11/eeffffeg17/eg119/bfffffbg59/bg11/bg599/b",
  "g41/bg77/bg21/bfeg15/bfefffffffffbfeffffffbg22/eg18/eg23/bg16/eg66/bffffbg54/bg28/efff",
  "efffffffeg41/eg17/eg27/efeg12/bg35/effffeg18/eg41/eg17/eg23/effffeg163/"]

/-- Packed bitset 19 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask19 : Nat := sunMask% [
  "g16/bg35/bg23/bg47/bbg10/bg39/efefffeffeffefeg11/eeg17/eg358/eg29/bg42/eg16/bag47/bg59",
  "/eg17/eg17/eg29/eg80/eg31/eg11/bg17/eg635/eg11/bg29/eg11/eg29/eg11/bfffffbg41/efffefeg",
  "11/eeg22/eg11/eeg200/eg23/effeffffffffeg50/eg23/eg346/bg17/bg11/bg71/bfffffbg12/eg34/e",
  "g11/eeffffeg17/eg119/bfffffbg54/effffbeg10/bfffffbg593/bg41/bg17/bg17/bg41/bg23/eg17/e",
  "g11/effffffbg22/eg17/eeg196/ebffefffffffeg41/eg17/eg24/bffefeg48/effffeg18/eg40/eeg17/",
  "eg192/"]

/-- Packed bitset 20 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask20 : Nat := sunMask% [
  "g16/bg31/bg27/bg29/bfffffffbfffbfffffbg61/eg393/ebffffffefffeg17/bg30/eg11/eeg39/bbfff",
  "fag18/bffffffeg28/effffffag22/eg24/effffeffffffbg17/eg28/bg42/bfffbbffffffffeffbg40/bg",
  "17/eg23/eg59/eg25/eg11/bg21/eg169/efffffbg35/bg29/eg11/eg23/ag225/bg29/eg41/eg341/eeg2",
  "8/eg25/efeffeg23/eg318/efffffeg39/bg11/ag13/efffeg31/efffag31/effffeeg29/eg21/eeg16/eg",
  "65/bg53/bfffffbg41/bg11/bfffffbg750/effffeg17/eg18/bfffffbfffffbg71/eg65/bg58/bbg28/eb",
  "efefffefffeg85/bfefefffffffbffffbg35/eg23/eg41/eg12/eg23/effffeg168/"]

/-- Packed bitset 21 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask21 : Nat := sunMask% [
  "g16/bg31/bfffbg71/bbg17/bg32/effeffeffeg35/effeg249/bfffffbg71/bg27/abg59/ag11/eg23/bg",
  "22/bbg17/bg30/bg11/bg22/eg29/effffffbg22/eg66/bg13/eg33/bfffffffffbg41/eg25/bg11/bg21/",
  "eg37/bg21/eg175/bg35/bg65/bg189/ag23/eg11/bg29/eg41/eg24/bg59/bg59/bg173/eg20/effeffff",
  "ffffeg32/eg14/eg11/eg14/eg346/bg17/bg11/bg17/eg13/bg17/bfffag23/bg12/eg52/eeg16/eg35/e",
  "g67/bg21/bg31/bfffffbfffbg11/bebfffbg12/eg598/bg101/bfbg39/eg17/effffffeg53/eg197/bffe",
  "g29/eg57/bffffbbfefffffffffbg40/effffeg18/eg41/eg40/eefffffeg162/"]

/-- Packed bitset 22 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask22 : Nat := sunMask% [
  "fffffffb9d99fb9d99fbbfbbff9f99fbddbdffddfdfbbfbbfb9d99fb9fbfffdg10/b9d99ffffffff9f99ff",
  "bf9dff9dd9fffdf9ff9f9dfffffffbbd99fffffffbbd9bfb9df9fafaaafaffabfaaaaafaafaaffafaffbaa",
  "aafeeefefabaaafffffffeafaefaaaaafffffffafeaafafaaaffffffffbbbbfbbbfbfffafafaafaafabbae",
  "faaafafaaaaaffbbbbffbbbbfaf9f8faf8f8faf8fffafffafffffffaf8f8fffffffef8fffffffffafffcfa",
  "faf8g13/ef9f8fffafcfff8f8fff9f9fffaf8fafffefaf9fdfefcfcfafafafaf8fafffffffafaaffaaaaff",
  "aabaffaafafffafaffffffffeeeeffabaaffbbfbffffffffbbfbfffffffffeaaffaaaaffeaaaffffeeffbb",
  "bffffeaaffaffaffefffffbafbg14/bbbbffaf888fac888faca88facf89ffcfccffc8b8fffffffafeaafbd",
  "ff9faefafffcaaafffffffac8fafeccccfef88fffe888fbd9dbffccf8faffaafeddccfffffffeeffefffff",
  "ffbd9f9fefcccfbf88cfaf88cfaff8cffff8cfff8adfefcfcfaf88cfbfddffaffacfaffbcfffffffaf8acf",
  "af88cfef98cffff8cfffffffffc8ffaff8cfefdccfaf88cfbfbbffafa9efbf99dfafafffa88cffecccffff",
  "fffffcf8ffa88affeceeffb999ffbbddffaafbffa8aaffffffffa88cffffffffe8fcfffa8cffbf9dfffeaa",
  "ffaff8ffa9f8ffff88ffaaabffe98bffffffffafbfafabafafffffffabffbfffffefabafafffffffebffbf",
  "ffffffabffefabafafffffffabbfafabafafebafaffbffafbbbfffffafafabffafafbfffabafffabafafab",
  "afag151/af88ffa88fffaeaag14/aa8affecfcffa988ffb9d9ffa8faffeceeffffffffa88dffa888ffeaaa",
  "fffa88ffb99ffffc8cfff8f8ffabfaffa888ffaaafffe989ffb999ffefcccfeecccfeecccfeffccffffccf",
  "eececfeecccfefccdfffdddfeefecg13/eeceefefcccfeeeeeffecccfffffffffcecfeefdcfffffffffddd",
  "ffeeeefffcdefffdddfbf9d9fa8888fa8888fa8f8fff8fa8fafca9fecccdfa98aafbbd99facfaeg13/a888",
  "8fa8888fe888fffaf88fbd9f9ffccdcfa8fa8fb9f9dfa8888faaaaafb98fafb9999faf888fffffffb9999f",
  "a8fa8ff8f88fffffffeccccfabaaffb9f9bfaafaefbbfb9fffffffa88fffb8888fea888ffa888fb9ffbfff",
  "ffffa8faafa99ffff8888fafabafa9c9afbd99bg145/af898fe9f98feeefefa8f9fffaf9afa88b8ffccdcf",
  "edfbafb9d99faafbdfa8abefffffffa8898fb8f98fe8898ffe898fb99d9ffe998fa8f98fa999cfffffffaa",
  "abafaf99afbd999fffffaffcffcff8af8ff9ff8ffffffffcefcffcefcff9bf9ff9ff9ff8ffcffcafafffff",
  "fff8af8ffffffff8af8ffffffff9bf9ffffffffaffaffdbfdff8ff8ffffffff9ag153/af8fffa888ffeccf",
  "ffa8f8fff8f8ffa89affffccffa9a8fff9d9ffa9ffffa8fbffffffffb999fff898ffe888ffffffffb99fff",
  "fc88ffa8f8ffab98ffa8ffffaaaaffffffffb999ffbfd99fa88c8fac888fa8f8fff8f98fa88f8feccccfa9",
  "888fbfd99fa8facfbfeaafffffffe8888ffffffff8888ffaaaafbdfd9ffc8fffa8f88fa998cfa8888faaaa",
  "afedcfffb9999fafadcfb8b9cfa8e9cfa9f9cffff9ffa9afefffffffa9b9ffb9f9dfb8fbcff9bbdfffffff",
  "ecedcfa8a9cfeca9fffaa9cfb9bddffca9cfaafdeffbbbefa8b9cfaafbefafa9efb9f9dfaf9f8fffbfffaf",
  "9f8g11/8fafffffefdfcfafbfafbfffbfafffcfefffcfffffffaf9fcfaf9f8fef9fffff9f8fbfbf9fff9f8",
  "fafffcfafbfcfef9fcfefbfafaf9fafbf9f9g289/efeceffcccefeffceffffffffdfdffffffffececefedc",
  "ceffdddffecfeefeceeefffffffecdcefecceeffcceeffffeeffdddfffccceffcfceffdddfffccceffffff",
  "ffdcdeffdddffaf888fffffffa988afecfccffafaaffffffffeeeefa9888fb9f99fa8facfa8aa8fffffffa",
  "8888faafaafe8898ffa888fb9dd9ffccdcff8f98fa9b8cfa9888faaaaffad89ffb9999fafc8ffa9d89fa9c",
  "c8fa9f88ff9f88fa9caffedfeefabc8cfb9d99fffffffafea8fffffffadc88fffffffebeaaffbc88ffffff",
  "ffdc88fa9faeff9d9dfafcfcfffffffa9c9afb9df9g145/af888fac899fac8c9facf88ffcf88fbd9bffeec",
  "ccg13/ecfacfefeeefffffffaf888faca88ffffffffe8affbd9f9ffcf88facf88fbd98dfffffffaeaaafaf",
  "abafbd999fefcdcfa9888fb9888fa9fa8ff9f88fa98a8fffffffa9888fb9d9ffa9faffb9ff9ffffffff98a",
  "8faf888febaabfffcccfbbbfbffd888fa9fa8fa998cfa98fafabaaafa9f9efb9999faf89ffb999ffa888ff",
  "e8fffff8fffff88affffffffab88ffb9d9ffa8faffefeeffffffffa88cffffffffecccfffa8cffbf9dfffc",
  "88ffa9ffffa998ffa888ffaaaaffa989ffbbfbf"]

/-- Packed bitset 23 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask23 : Nat := sunMask% [
  "fffffffb9d99fb9d99fbbfbbff9f99fb9db9ffddddfbbfbbfb9d99fb9fbfffdffdfffffffb9d99ffffffff",
  "9f99ffbf99fb9dd9ffddf9ff9f99fffffffb9d99fffffffb9d9bfb9df9fafaaafaffabfaaaaafaafaaffaf",
  "affbaaaafeeefefabaaafffffffaafaefaaaaafffffffafaaafafaaaffffffffbbbbfbbbfbfffafafaafaa",
  "fabbaefaaafafaaaaaffbbbbffbbbbfaf9f8faf8f8faf8fffafff8fffffffaf8f8fffffffaf8fffffffffa",
  "fffcfafaf8g13/af9f8fff8f8fff8f8fbf9f9fff8f8fafffafaf9fdfefcfcfafafafaf8fafffffffafaaff",
  "aaaaffaabaffaafafffafaffffffffeeeeffabaaffbbfbffffffffbbbbfffffffffaaaffaaaaffeaaaffff",
  "eeffbbbffffeaaffaffaffefffffbafbg14/bbbbffaf888fac888fac888facf89ffcfccffc8b8fffffffaf",
  "aaafbdff9facfafffcaa8fffffffac8f8feccccfef88fffe888fbd9d9ffc8f8faffaafeddccfffffffeeff",
  "efffffffbd9f9fefcccfaf88cfaf88cfaff8cffff8cfff8adfefcfcfaf88cfbfd9ffaffacfaffbcfffffff",
  "af88cfaf88cfef98cffff8cfffffffff88ffaff8cfefdccfaf88cfbfbbffaf89efbf99dfafafffa888ffec",
  "ccfffffffff8f8ffa88affecccffb999ffb9d9ffaafbffa8aaffffffffa888ffffffffe8f8fffa88ffb99d",
  "fffeaaffaff8ffa9f8ffff88ffaaabffa989ffffffffafbfafabafafffffffabffbfffffefabafafffffff",
  "abffbfffffffabffefabafafffffffabbfafabafafebafaffbffafbbbfffffafafabffafabbfffabafffab",
  "afafabafag151/af88ffa88fffaaaag14/a88affecfcffa988ffb9d9ffa8faffeceeffffffffa889ffa888",
  "ffeaaafffa88ffb99dfffc88fff8f8ffabbaffa888ffaaafffa989ffb999ffefcccfeecccfeecccfeffccf",
  "fffccfeececfeecccfefccdfffdddfeefecg13/eecccfefcccfeeeeeffecccfffffffffcccfeefdcffffff",
  "fffdddffeeeefffcdefffdddfbf999fa8888fa8888fa8f8fff8f88faf8a9fecccdfa9888fb9d99fa8facg1",
  "3/a8888fa8888fe888fffaf88fb99d9ffccdcfa8f88fb9f9dfa8888faaaaafb98fafb9999faf888fffffff",
  "b9999fa8f88ff8f88fffffffeccccfabaaffb9f99faafaefb9fb9fffffffa88fffb8888fe8888ffa888fb9",
  "fd9fffffffa8f88fa99fffb8888fafabafa989afb9999g145/af898fa9f98feeefefa8f9fff8f98fa88b8f",
  "fccdcfa9f98fb9d99fa8fbdfa8ab8fffffffa8898fb8f98fe8898ffa898fb99d9ffc998fa8f98fa999cfff",
  "ffffaaabafaf99afb9999fffff8ffcffcff8af8ff9ff8ffffffffcefcffcefcff9bf9ff9ff9ff8ffcff8af",
  "8ffffffff8af8ffffffff8af8ffffffff9bf9ffffffffaffaff9bfdff8ff8ffffffff9ag153/af8fffa888",
  "ffeccfffa8f8fff8f8ffa89affffccffa988ffb9d9ffa9ffffa8fbffffffffb999fff898ffe888ffffffff",
  "b99ffffc88ffa8f8ffa998ffa8ffffaaaaffffffffb999ffbf999fa8888fa8888fa8f8fff8f98fa88f8fec",
  "cccfa9888fbfd99fa8facfbfaaafffffffa8888ffffffff8888ffaaaafb9fd9ffc8fffa8f88fa998cfa888",
  "8faaaaafedcfffb9999fafa9cfa8b9cfa8a9cfa9f9cffff9ffa9afcfffffffa9b9ffb9f9dfb8fbcff9bbdf",
  "ffffffecedcfa8a9cfe8a9fffaa9cfb9bddffca9cfa8f9cffbbbefa8b9cfaafbefafa9efb9f9dfaf9f8fff",
  "bfffaf9f8g11/8fafffffefdfcfafbfafbfffbfafffcfefffcfffffffaf9f8faf9f8fef9fffff9f8fbf9f9",
  "fff9f8fafff8faf9fcfaf9f8fafbfafaf9fafbf9f9g289/efccefecccefeffceffffffffdfdffffffffecc",
  "cefedcceffdddffecfeefeceeefffffffecdcefeccceffccceffffeeffdddfffccceffcfceffdddfffccce",
  "ffffffffdcdeffdddffaf888fffffffa9888fecfccffafaaffffffffeeeefa9888fb9d99fa8facfa8aa8ff",
  "fffffa8888faafaafe8898ffa888fb99d9ffccdcff8f98fa998cfa9888faaaaffa989ffb9999fafc8ffa9d",
  "89fa9c88fa9f88ff9f88fa9caffedfccfa9c88fb9d99fffffffafea8fffffffa9c88fffffffebeaaffbc88",
  "ffffffffdc88fa9f88ff9d9dfafcf8fffffffa9c9afb9df9g145/af888fac899fac889facf88ffcf88fbd9",
  "bffeccccg13/acfacfefeecfffffffaf888fac888ffffffffe88ffbd9f9ffcf88facf88fbd98dfffffffae",
  "aaafafabafbd999fefcdcfa9888fa9888fa9f88ff9f88fa98a8fffffffa9888fb9d9ffa9faffb9bb9fffff",
  "fff9888faf888febaabfffcccfbbbfbffd888fa9f88fa998cfa98f8fabaaafa9f9afb9999faf89ffb999ff",
  "a888ffa8fffff8fffff88affffffffa988ffb9d9ffa8faffefeeffffffffa888ffffffffecccfffa88ffbf",
  "9dfffc88ffa9ffffa998ffa888ffaaaaffa989ffbbbbf"]

/-- Packed bitset 24 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask24 : Nat := sunMask% [
  "g46/bg29/bg47/bbg309/aafffffffffbbg29/aafffbfbfffffffffbfbfffffffffefeg16/eefffbbfffff",
  "aag15/bfbg22/efffffefeg46/affffaag12/eg15/abafffbfffffeg41/efffffefefffag17/bg11/ag31/",
  "eg17/efffffffffeg17/afeg11/efffffffffbfffffeg24/bg15/bfffffafffffaaag11/eg16/bfffffbff",
  "ffeag10/bg30/bfbfffefeg20/bbfeg23/effbag13/eg17/affbbfffffag17/ag11/afbg153/aaffffefff",
  "ffag17/bag17/bfffffbg23/eg10/eeffffbfffffaeg11/effffeeg10/abg162/eg34/eg11/eeg34/eeg28",
  "/eg12/eg20/bbg30/eg27/efffffefeefffffffffbeafffffbg14/bfffffbfeg12/bg165/eg19/eg14/bfb",
  "bffffffffbag10/bfbeg57/bbbg326/bbbg10/bbfffbfbfffffffffbfbfffffffffbfbg21/bbg16/bfffff",
  "bg29/eg23/effeg10/efffffffffefeeffffefffffffffefeeg16/eeffffffffeg13/eeg38/eg35/bfffff",
  "effeffbg17/eg23/eg11/bffefffffeg11/eg587/bg44/bfbfffbfbg15/bfbg17/bffffffbg20/bffbg10/",
  "bg21/bg17/bg44/eg38/bg20/bg154/abffeeffffeg43/affffeeg11/ag16/abffffbfbffffbg52/bg30/b",
  "fffffbfffbfbfffbg13/bg21/bbfbg14/bfffffbbg164/"]

/-- Packed bitset 25 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask25 : Nat := sunMask% [
  "g76/bg47/bg310/eg41/aeg52/bfffffaeg40/efffffeg48/effffaag12/eg15/abafffffffffeg41/efff",
  "ffeg23/bg11/ag49/efffffffffeg17/afeg74/bfffffaaeg28/bg11/bg43/bfffeg22/bbg28/bag35/bff",
  "fffbg17/ag11/ag155/ebffffeg95/ag29/abg209/eeg34/eeg28/eg93/efffffeg35/bfffffbg200/eg42",
  "9/bbg10/bbg15/bfbfffffffffbfbg22/bg16/bg35/eg23/eg31/eg39/eg95/eg59/bffefffffeg599/bg5",
  "0/bg17/bfbg17/bffffffbg20/bffbg32/bg17/bg83/bg175/efffeeg48/effffeeg11/bg16/bbffffbfbf",
  "fffbg83/bg15/bg13/bg22/bg16/bfffffbbg164/"]

/-- Packed bitset 26 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask26 : Nat := sunMask% [
  "g124/bbg309/eafffffffffbbg29/eg28/eg18/eefffbffffffaag15/bg24/eg54/effffag29/abaffffff",
  "fffeg53/bg79/eg27/bfeg11/eg40/bg21/bfffffaag29/bg11/bg10/bg32/bg26/bbg28/bag34/bg24/ag",
  "11/ag155/eag88/eeg23/effffeeg10/eg198/eg12/eg34/eeg28/eg12/eg100/eeg20/bfffffbfeg12/bg",
  "165/eg19/eg40/bg387/bfbg11/bg15/bg11/bfbg21/bg17/bg59/eg85/eg39/eg41/effeg56/bffefffff",
  "eg11/eg656/bfbg17/bg27/bg35/bg17/bg259/bbffffffffeg48/eg12/bg16/abffffffbffffbg52/bg30",
  "/bg15/bg53/bfffffbbg164/"]

/-- Packed bitset 27 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask27 : Nat := sunMask% [
  "g76/bg47/bbg352/eg29/eg29/eg95/afffffag12/eg16/bag59/eg65/eg17/eg29/eg11/eg62/bfffffaf",
  "eg111/bg29/bg35/bg193/bg53/bg240/eg47/eg34/eeg28/eg12/eg52/eg27/efffffefeg11/eafffffbg",
  "20/bg14/bg185/eg16/bg23/beg58/bbg328/bg11/bg17/bg87/eg37/eg11/eeffffefffffffffefeeg26/",
  "eg14/eg143/efffffeg11/eg656/bfbg17/bg41/bg21/bg17/bg263/eg49/bg17/bg17/bffffffbffffbg8",
  "3/bfffffbfffbfbfffbg35/bg23/bg165/"]

/-- Packed bitset 28 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask28 : Nat := sunMask% [
  "g124/bbg320/bg59/eg23/bg23/bg79/eg36/ag143/eg29/eg11/eg62/bg47/eg44/bg26/bg26/effbg32/",
  "bg41/bg154/bg329/eg12/eg34/eeg28/eg12/eg52/eg35/eg11/eeg26/bg14/bg185/eg26/bg11/bfbg59",
  "/bbg328/bg11/bg143/eg27/efeg41/eg39/eg44/effbg17/eg38/efffffeg11/eg656/bfbg17/bg41/bg2",
  "99/bbffffffffeg61/bg24/bffffbg99/bg35/bg23/bg165/"]

/-- Packed bitset 29 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask29 : Nat := sunMask% [
  "g29/bg95/bg309/ebg40/ebg27/efbg16/effffbfffffeabg15/bfbg22/eg29/bbg58/abg64/bg107/bg34",
  "/eeg18/bg11/bfffffffffbfffffaag22/efffffbbg10/eabg21/eefffffbg13/ag23/efffbfbg23/effbg",
  "23/bffbffbffbfffffffffefffffffeffffffffbag10/bafag153/ebg41/bg16/eg29/eg11/effffffbg10",
  "/ebffffefffffeg211/eg35/eg41/eg20/bbfbffffffffbffag32/bg20/bfffffafffffeg14/bffaffffff",
  "ffbg11/bffag153/efefffffffffeg13/afffbbbg20/bfffffbg13/bffffffbfffffeffffffffbffbg11/e",
  "g21/bbbg11/bffffffffaafbg35/bfffffffffag25/bffffffffbffbffffffffeffag11/affffffffbag18",
  "6/bg11/bg15/bg11/bfbg21/bg13/bfffffffffbg84/eg10/eg17/eeg34/eg18/eg10/eeg40/efffffbbg2",
  "9/effffbffffffeffffag11/bfffffeffffffag13/bfffffffffbg564/bg69/bfbfffffffffbfffffbfbg2",
  "7/bg13/bg298/ebbffffffffebfbffffffffeg36/eg12/bffffffbffffffffeabffffffbffffbfffefbbg2",
  "2/bbg20/bbfbg15/bbbg26/bg23/bffbffffffffbffbffffffffbfbfffffffffbbg126/bg17/bg19/"]

/-- Packed bitset 30 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask30 : Nat := sunMask% [
  "g29/bg405/ebg40/eg28/eg18/effffbfffffeabg40/eg89/abg64/bg162/bg11/bfffffffffbfffffaag2",
  "2/eg17/eag23/eg43/efffbg28/bg42/eg17/eg11/afbg153/eg89/eg29/eg11/eg211/eg35/eg41/eg32/",
  "bffag59/afffffeg41/bg153/eg11/eg13/ag46/bg12/eg68/aag47/ag25/bg45/ag226/bg23/bg119/eg8",
  "3/eg41/eg71/eg665/bfbfffffffffbfffffffbg340/ebfffffffffebg10/eg36/eg12/bg16/abffffffbf",
  "fffbg52/bg46/bg23/bffbg11/bg186/"]

/-- Packed bitset 31 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask31 : Nat := sunMask% [
  "g29/bg406/bg101/bg131/bg366/eg83/eg23/ag497/eg35/eg41/eg35/ag59/afffffeg17/eg23/bg179/",
  "ag46/bg12/eg11/bg11/eg119/bg1210/bg71/bg17/bg341/bg71/bg17/bffffffbffffbg71/bg54/bg11/",
  "bg148/bg37/"]

/-- Packed bitset 32 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask32 : Nat := sunMask% [
  "g29/bg95/bg380/eg23/bfffffeg17/bg55/bg287/bg11/bfffffffffbg29/eg17/eg68/eg29/effbg23/b",
  "ffbg32/bg11/bffbg154/bg41/bg77/bg222/eg35/eg41/eg20/bg11/bffag32/bg26/ag32/bg11/bffbg1",
  "79/ag26/bfffffbg13/bg12/eg46/bbg59/bg35/bg11/bg220/bg11/bg29/bg141/eg125/efffffbg35/bg",
  "695/bfbfffffffffbfffffffbg27/bg13/bg299/bfffffffffeg61/bg24/bffffbg51/bg19/bg27/bg23/b",
  "ffbffffffffbffbg20/bg165/"]

/-- Packed bitset 33 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask33 : Nat := sunMask% [
  "g29/bg580/bg426/eg29/eg29/bg23/eg23/ag497/eg77/eg35/ag53/bfffffag23/ag23/ag226/bg12/eg",
  "11/bg11/eg22/bg96/bg11/bg1270/bg17/bg341/bg71/bffffffbg17/bffffbfffffbbg65/bg53/bg11/b",
  "g148/bg37/"]

/-- Packed bitset 34 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask34 : Nat := sunMask% [
  "g31/bg17/bffbbffbg16/bbfbg17/bg27/bfbbfffffffbffbbfbbffbffffeffffffffeefeg15/efeefeeff",
  "effffeg11/eeffffeg12/efeffeeg34/eeg169/eg11/ag35/bg11/bg17/eg17/bg17/efffffbg17/bfffff",
  "fffeffeffeeg20/efbg11/bg11/afffefaaffffffffeffefeefeeffffffffeffafffffbffeg40/effeffff",
  "feeg22/affffffeffffaffbffffffffaefbffbefffffffbfffeg16/aeg10/affffffffeffeefafffefffff",
  "ffaffbffffffffefffffeefeffeefeg14/aafafffeg10/bffffffbffffbafafffffffffag17/afeffbffff",
  "ffefaffffffffbffbfffffeffffffffeffbffffffffeg29/bbg11/bg11/bffffbbg10/bbg17/bffffbg23/",
  "abg10/ag167/ag17/afffffeg11/bg23/bfffffeg17/bg17/bfffffeg11/eg161/efffefaffag23/efffbf",
  "affbffbfffffbeg19/effeeffffffffbfaefbg17/bffffffffeeg11/efbbfbfffffbbffffffffbg41/bfbf",
  "fbbfbbfffffffbg20/bfffbffbg20/bfbbfffffffbffbbfbg159/eg20/effeffefffffffbfffffbbffbfff",
  "ffafbfffffffffafbeg14/efbafffffbffeg13/beg16/bbffffbbg298/eg23/afffffefffffafffffbg11/",
  "bg17/eg35/ag23/bfffffffffefeefeffeg14/eg14/eg11/eeffffeeffffffffefeeg14/effeffffffffeg",
  "10/effeeg32/effeffeg29/bfbg11/bfffbfbfffffffffeffeffeffeffffffffafbefbbfffffffbg11/bef",
  "fffbefffffffbffbefbbg592/bbfbg27/bfffffffbg20/bbfbg15/bfbffbbg16/bffbffbg11/bffbffffff",
  "ffeffaffeffeffabfeg14/abfaffeffeeffbfaffbffbbfffffffbffaafffffffbffag17/eeg10/ag11/bg1",
  "4/afffffbbg148/effbbfeeffffeeg16/bfffffeeg19/bffffffefffffffbffbg20/bfffbffefbffffffff",
  "bffbg20/bffbbg13/bbfbg15/bfbg21/bfbffbbg11/bg23/bg19/bffbbg22/eg11/eefeg15/efeg29/efff",
  "ffffffeg19/efffffffffefeg26/eg10/"]

/-- Packed bitset 35 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask35 : Nat := sunMask% [
  "g56/bg17/bfbg47/bbg10/bbffbffbg32/efeg11/eg11/eg23/eg35/eg317/eg29/bg29/bg30/bg230/eg1",
  "7/bfffffafeg41/bg17/eg51/bg23/bfffffbg11/bg541/efffffeg35/eg11/eg29/eg33/bg47/bg38/bg2",
  "0/bffbg11/bg202/bfffffffffbfbfffffffffbfbg59/bbffffbg323/bfffffefffffefffffbg11/bg17/e",
  "g59/bg47/eg11/efffffeg11/eg41/eg83/bfffbfbg15/eg37/bfffffbg11/bg635/bg21/bfbg17/bfffbg",
  "37/bg21/bg17/bfefffffefffffeg29/eg17/eg197/bbffeg49/bg17/bg24/bffefbg11/bg81/bfbfffbg3",
  "5/bg19/bfffbg165/"]

/-- Packed bitset 36 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask36 : Nat := sunMask% [
  "g125/bg454/eg29/bg23/ag36/ag89/eg53/eg23/efffffeg52/efffeg17/bg47/efbg11/bfffffeg81/bg",
  "11/bg547/eg12/eg22/eeg10/eeg41/eg20/bg47/bg59/bg14/bg185/eg16/bfffffffffbg13/bg17/bg41",
  "/bbg328/bg11/afffffbg29/eg107/eg29/eg41/eg39/eg31/bg11/bfffbg17/eg37/beffffbeg10/beg63",
  "4/bg21/bfbg17/bg41/bg41/eg11/eg29/eg17/eg197/bbffffffffeg43/bg17/bg24/bffffbg11/bg39/b",
  "g19/bg21/bfffffbg35/bg19/bfffbg35/eg59/eg19/eg49/"]

/-- Packed bitset 37 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask37 : Nat := sunMask% [
  "g53/bffbg65/bffbg14/bffbg32/efefffeg40/effeg35/eg182/eg65/eg35/eg32/effeg71/eg15/bg49/",
  "eg32/bg59/bg11/bg14/eg11/eg18/eg23/efefffeg17/bg35/ag11/efag38/eg30/bg29/bg29/bg28/eg1",
  "1/eg185/eg47/eg53/eg161/efffffeffag23/eg11/bg29/eg11/eg29/eg24/bffffffffbg41/bffffffff",
  "bg32/bg23/bffbg11/bg182/eg59/eg11/eg361/bg17/bg29/eg35/ag23/bg17/eg14/eg86/eg87/bg55/b",
  "fffffbg15/bg595/bg35/bg39/bfbfffbg46/effeffeffffffbfeg14/effefffffffffbg49/eg38/eg155/",
  "efffbfeeffffeg87/bffeg38/bg14/bfbg15/bg23/bg41/bg19/bfffbg165/"]

/-- Packed bitset 38 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask38 : Nat := sunMask% [
  "g133/bg14/effffffffeffeg17/eg23/eg20/eg38/eg182/ag35/bg11/bg17/eg17/bg17/eg32/eg29/bg4",
  "4/eefefffffffffeffbffffffffeg40/eg32/bg26/bg32/bg11/bg51/efeg17/afffeg10/bffffffbg35/b",
  "g11/efbffffffffbffbfffffeg20/eg29/bg29/bbg29/bffffbg24/bg10/ag455/bffag32/bffbg29/eg11",
  "/affbg17/bg42/bg46/bbffbg28/bg27/bfbg629/bg17/bg29/eg249/bg29/efffffeg11/efffffbg19/bf",
  "ffffbg647/bg39/bfbffbbg16/bg17/bg14/eg11/eg17/eg41/eg17/eg11/eg182/effbbfffffffeeg82/b",
  "fffbffefbffffffffbffbg38/bbg41/bffffbg36/bg23/bg35/efeg57/eg69/"]

/-- Packed bitset 39 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask39 : Nat := sunMask% [
  "g16/dg12/9fbfffffffffdg13/bg20/ddg17/dffffddg10/ddg19/bffdffffffffaffabg10/afffffffffb",
  "ffffbffaafffffeffbfbeffffffffbfeefag11/bfffffbfffaffffffffbffffffffbfffffffabfaafaffae",
  "ffbg11/bfbbg37/bfff9g19/bfffffbfff9g29/9g19/bg21/bfffffffag35/eefffffbffffbg11/bg12/ef",
  "fffaeg16/bbfffffeffffbfffffeffffffbg22/eff89g20/effeffffb8g17/bfeefag20/eefcdg11/9ffff",
  "dfffeffffeffaafffffcg25/eg14/9g17/affeffffffffaffffffffaffaffag11/bffaffaffcfffff9ffff",
  "f8g11/bffaffeffeffcg17/dffffffffbg12/efeg21/efffffbfbffffffffbafbg14/bag11/efffffbffff",
  "bffffffefbfffffeffbffafffffafffffffffbg10/afffbg23/efbfffbffffffffbg10/afffefabg23/bff",
  "bffbffffbg11/abffaffffffffbg10/abffag151/bffbfffffffffefag14/affaffeefffffbfbffbffbffa",
  "afaffeeg10/bfffffaefafffefbfffafaffbffffffefefffefaffaffafffafaffffffffebg10/efffdffff",
  "ffffefdg12/cfffffdfeefddffffddg26/effffefffeffeffeffeg19/ddg22/deg10/dbg10/afffffffffb",
  "ff8ffffffffefdfffbfaefbffbffaefbeg13/bbfbffaffcaffafbfffef89fbfff9ffeffffffffdfbffddff",
  "bfbg12/eg20/bf9fffffffffbffbg16/bffbffbffffffffbbffdfffffffbbffffbfff9ffbf99ffff9g17/b",
  "bffffffffbfbffffffffbbf9bg151/effddg20/bfffffffb8fffffdfffffffbffbffabfbffabg10/bff9ff",
  "bff99fffffaffffbdfbffdffffffffeffdcfaffbeg13/aff9bg41/cfffffdfffffdfffffbg11/bg11/dg11",
  "/bg11/9g217/bffbfffffdfffffcfffffbffffffffbg11/bffbfffffafffffdffffffffbg11/bffaffbg29",
  "/bffbg11/bg14/bg12/bfbffbffbffbbfbffbg12/bfbg15/bfbg27/bfbg63/bfbfffffbfffefbg15/effff",
  "fefbfffffbfffefffffbfffffffbfffafffffffbfffffbg11/bg443/dg41/dg53/dg17/dg17/dffffffffe",
  "g14/cfffffffffbg17/bfffffffbg20/bafaffaefbfffaf9fffaf8ffbbg16/bffdg14/bff9g11/cg11/cg1",
  "2/dffffeg11/eeg28/cdg11/effffeg11/efffffeeffffddg169/aff99ffffffffefdg12/dg10/ddg16/bg",
  "17/9ffaef98g13/bfffbffefbffaef98fbffbg14/affbag10/dfffffffffbg14/bffffb9g20/bffffbbffb",
  "g11/dfbff99ffbfbbffffddfbbffbffffbffbbfbfffff9dffbg11/bfdffffffffbffbfffffffffaf8g32/b",
  "ffbffffffffeg11/beg11/efdfffafcffbffffffffbg15/bfbfffffffffbf9fffffff"]

/-- Packed bitset 40 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask40 : Nat := sunMask% [
  "g29/bg440/eg35/eg23/bfffffeg17/bg25/eg29/bag22/ag36/bg206/eg23/efffffffbfffffffffag29/",
  "efffffbg11/efbfffffeg11/eg24/bg23/efffffbg23/effbg23/bffbffbg20/effffffffbg14/bg154/bg",
  "29/eg11/bg11/bg23/bg11/eg11/efffffafffffefffffag209/eg12/eg34/eg42/eg20/bg11/bffbg32/b",
  "g20/bffbg25/bbffffffffbfbg11/bbg206/bfffffbg13/bfffffbbfffffeg23/eg22/bbg328/bg11/eg35",
  "/bg29/ag221/bfffffffffefbg15/efffffffbg15/bfffffffbfffag13/bg11/bg609/bg47/bfbfffffbff",
  "fbfffffbfbg41/bg11/eg29/eg11/eg29/eg12/effffeg11/efffffeeg178/bbffffffffeg43/bg17/bfff",
  "fffbg17/bffffbfffefbbg44/bg19/bg21/bfffffbg23/bg11/bg11/bfbfffffffffbg35/eg59/eg11/eff",
  "fffeg51/"]

/-- Packed bitset 41 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask41 : Nat := sunMask% [
  "g29/bfbg23/bg377/eg35/eg11/bg11/bg17/bg17/bg11/bfffffeg62/bg20/effbg374/eg53/efffffeg4",
  "7/efffeg23/eg196/bffbfffffbffbg14/bfffffbffbg14/bg14/bg32/eg135/eg61/efffeg77/eg35/bg1",
  "9/bg11/bg11/bfffffffffbg29/bg23/bg205/affbffag11/bffbffbffbbg13/bg11/efffeg19/bffbbg41",
  "/eg65/bg217/bffbg38/bffbfffffbg14/bg11/bffbffbg968/bfffffbg11/bg41/bg296/eg56/bg17/bff",
  "bfffbg13/bfffbffffbffaffbafbg17/afffag41/bg25/bfffbg13/bfffbg13/bfffbfffffffbg83/bg56/",
  "bg37/"]

/-- Packed bitset 42 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask42 : Nat := sunMask% [
  "g16/dg12/bg11/dg13/bg20/ddg22/ddg10/ddg19/bffdg344/bg11/bg17/aeg16/bbfffffeffffbfffffe",
  "ffffffbg47/efffffffbbg19/eeg22/eefcdg11/bffffdfffeffffeffebg188/efeg21/efffffbfbffffff",
  "ffbefbg15/eg17/bg11/efbfffffeffbffbfffffag20/eg53/eg377/efffdffffffffefdg20/eefddg37/e",
  "ffffffefffffeg19/ddg22/dg11/dg11/eg23/dfffffeffffffffeg26/cg11/cffffffdg11/dfffffdg38/",
  "bg11/bffbg31/bbffdg13/bfff9ffbg26/bffffffffbg206/dg40/ddg16/dg11/ddg22/dg329/bg17/bg29",
  "/afffffdg23/bg75/bffffbfffffbbffffbg30/bg29/bg757/cfffffffffbg25/bg21/efeffaefbfffbf9f",
  "ffaffffbbg16/bg17/bff9g11/cg11/cg17/eg11/eg29/cdg16/eg17/effffffdg169/eff99ffffffffefd",
  "g41/bg17/dffaefbbg13/bfffbffefbfffff99fbffbg14/afffbg20/bg41/bffffbg17/bffffffbg22/bbg",
  "11/bg25/bfffffffffaf8g32/bg24/eg13/dfffafcg41/9fffffff"]

/-- Packed bitset 43 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask43 : Nat := sunMask% [
  "g16/dg12/bg11/dg34/ddg17/dffffddg10/ddg19/bffdg182/bfffbg25/bfff9g29/bg19/bg21/bg43/ee",
  "g10/bg11/bg35/bbfffffeffffbfffffeffffffbg55/bg23/bg41/dg201/eg23/eg17/eg17/eg29/eg94/e",
  "fffffeg47/eg216/eg17/efffffeg17/eg23/efffffeg34/eg12/efdg20/eefddfffffdg31/effffffefff",
  "ffeg19/ddg22/dg23/bfffffffffbffbg14/bfbfffffbfffffbg24/bffffbfffffb9fbfff9ffeffffffffd",
  "fbffddffbfbg33/bg14/bg19/bg15/dg13/bfffbg29/bffffffffbg199/bbg19/abfbffbbg13/dffbffbbg",
  "25/effddg19/aff9bg328/bg17/bg29/bg29/bg47/bg27/bfbfffffbfffbfbg33/bfbg27/bfbg713/dg17/",
  "dg23/dfffffffffbg47/effffeefbfffafdfffbg25/dg17/9g23/dg59/ddg40/ddg373/bg15/dfbffffffb",
  "g22/bbffffffffdffbg35/af9g32/bg24/eg17/ag43/9fffffff"]

/-- Packed bitset 44 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask44 : Nat := sunMask% [
  "fffffffaefbaaaffaaaaefaaaaefafafffaeefefeeaaefafafefbefbfffbfeefbaffffffeeeffeffffffbf",
  "ffbbafffbeffffffbaefaaffffffaaffaaaaefafaaffaaaffffabaeffa266ff2377f73267f7a267f7af66f",
  "f2fefff22f6ff626ff7f6ffffa777f73f7effff6ff7266ef76666f7a377f733fff7faeeffafeff7affffff",
  "37ff73366f7f666f72267ff2266ff2afefaf226f2322ff2a226f2aff6fef2affa22f6f22aaefbf2f6fa27f",
  "7ffff6ef7e62ff22ffffff6f6f22377f77ff6f32bbffbb766f76g10/226eff2f636f322f7ffa326fa23fef",
  "a232efe232ffbff2efaab2efa23effa23ffff333ffbf3fefa2f3ffb7f2efbf7affa2f6eff672ffa237fff3",
  "3fefaafaefaa32efe2ffffffb2ffa232efaf3fffa232fff2b6efa2aaefaabaefabeaffbaaaefaaaaefaaaa",
  "ffaaffffffaeefafaffffafbffbbfaeffaeeffeeeeefffeaffbabfffbbffffffbbffbbg12/aaffabaaefaf",
  "afefaaaefffaeaefaaaaefeaa27fffffffffe26f6eaa6ffaaaffeaaf6f6fa26f6fafefeaf3ff7bf6ff7ef2",
  "ff6ae6ef7fe66f6abfff7baf6f6aeeefeeb36f6affffffa2ff6aa36f6faaefeaa27ffee66fff366fa2767f",
  "6f367f2a376f2ab66fa23fffb33f6f22b66fff3f6fa2777f73f6effeffffff76fff6ffffff777f773f6ff2",
  "beefbfbeefaag12/366faf36ef32367ff2366f2f666fee2f6f2a777f7eaa6f2fe66faa2affeb2f7f7a226f",
  "2f2f6faafbffbbf2ff3b66ff2a66ef7e72ff2a3f7f3b2f6f3afeefaa32ef2effffff33ff3b2a6f2f226ffa",
  "aafffa2a6f2a226fa2226ff2abffea2eef2aa26fa23bffb32fff22226f2f2f6fa2ffff33f6ef7ff2ff26ff",
  "ffff6a6f22377fb32f6f22g18/22ff22226f3f777f33227ff222ff27aaefbaaaefbabaffbbeeeffeeaefba",
  "eefffeafefbaffffffafefbafbffbbffefbffbfffbefefffeaefbabffffbafefbaaaefbffaffbbffffffab",
  "fffbffefbfaeeffaaafffbaaefbaafffff63ff2f22ff6f22ff2fa2ffaf2affafffffff22ff2f2fffaff3ff",
  "3fffffff62ff2f66ff7f6fff3f37ffbfffff2fafffffb2ff2fffffff22ff2f22ff2f22ff2f22ffffaaffaf",
  "626fa2666fe622ff2aaaefaaa26fa62affe2af6f22266f2fffefaafffffffaff3a72ff2666ef76666f22ff",
  "ffff2f6f22abffaaf66f66ffffff22ff62226f2faaeffa627ff2a2fff2faefaeaaefaeaaffaebbffbfabef",
  "aeffffffefefafeeefefafefaffbffbffaffbeebffaeefeffeeaefaebfffbfefffafaaefaebaffaeffffff",
  "aaffafeaefafaaffaeaafffeaaefaeg144/6f6fe6ffeffeffffff6f6f6eefefee6fffe66f7f666f6f6f6f6",
  "ff67f7f77ffff7e6fff666fef766fff677f7f776f6f66efefee7f6f66ffffff6fff66ffffff6f6f666f7ff",
  "76f6f662f6fe22fff232f7f2a2fff6fffffff3fffb32fef332f6f2fafefaa7f7f77ffff3e6fff66fffff66",
  "f6f227f7ff32f7fa2afefaabf6ff2ffffff3fff332f6f2f2f6f2aeffffe2fff2a377fbfffffff7fff7f3f7",
  "f7fffffff3ffffb3f7f3b377f3f3f7fbbf77f3ff7ff3b77ff3b7fff7fffffff377ffb3f7f3bffffbbb77f3",
  "bffffff37ff3b777f7f3f7f3bbf7ffb377f3b3f7fa36f6f772f7f3b2f6f2baf6fa36fffe72fef3bfffffff",
  "f6fa37f7f77ffef3b6fff23efef7f6f7f233f7f332f6f27afefab3fef27ffffff2fff237f7f7f3f6f23bff",
  "ffb2fef2366ffe66affa22fff2af2ffffa2ffa2ffffff3ffff322ff3fafffa2f3ff33f2ff3a66ff6666ff7",
  "676ff2237ff333fff33aaffaa32ff22ffffff2aff2f2fff2faaffba22fff262ff22337fb33b7f33f37f3b3",
  "37f3bb37ff33bffb33fff33337fbf3f7fb3737f33ffffbb73ffb377ff777f7f33777f333f7f3bbbffbfb7f",
  "f33ffffff3fff33337f3f337f373bfff3bfffbf22fff262fff267fffe22fffaa2fff22afff26ffff622fff",
  "f2ffff273fff3fafffe76fff666fff673fff337fff32ffff2aafffb32fff3ffffff22fff322ffff22fff22",
  "2fffa3ffff262ffaf22ff22f2ff2a2aef2affffffbbffbf6feff222ef2ffffffff3ff33f2ef3eeaffaa66e",
  "f7662effaffffff2fef62ffffffb2ef22ffffff22ff3232ef3f66ef6626fff222eff2g144/e66fefffffff",
  "22ff2a627f2aa26fb22affa36f6f32a2ff3fffffff737fb3f2ef3affffff66ef76626f22377f376f6f22aa",
  "efaaf26f26ffffff33ff3322ff2f226f22227ff2abefaag13/2ff3a22ff3aa6fff22affb22ffff2ffffff2",
  "fffb273ff33f2ff7a6fff3f66ff76e2ff3237ff332fff7fbbffbb33ff32ffffff22ff3f22ff3faaffba22f",
  "ffa22ff32666fe6666f66feffefeeefeee66fe66effefefefee676f6f6f6fe6777f77f6ef7eeeffee66ef7",
  "77f6ff6ffffff6f6f66eeefee766fe6ffffff6fff66766f6f666f76767ff6ffffff22ffb2226ff2ffffff6",
  "66f6fa26fa2ffffff2fefa2f66f2fffffff737f33f2ff3a62ff2e66ef76eeefef377f333f7f33afffaa76e",
  "fe6ffffff22ff22226f3ffaefaa327ff2ffffff226fe2226ff2ef7f6e326f6af66fe62afff26f6f62266f6",
  "f2f6fe277ff73ffffff62ff6266ef76eaefea777f772f6f62aaefeb336f66ffffff22ff62266fff66ff763",
  "27ff2aaefea767ff6fffffff27ffaaafffaa27fff2ffffa3ffff3aaffff2f7ffa737ff3f2fffae6fff2f6f",
  "ff662fff2377ff32f7fffaafffa33fff2ffffff23fff2f27fff627ff2227ff2677ff6626faf626f27667ff",
  "effffffe26fa66affa26f6f2f626f2f6f6fa2737ff3f2ef3a62ff6277ff77626f32777f77ffffffeeffeef",
  "37f33ffffffe2ff2fffffff766f76f27ff6ffffff"]

/-- Packed bitset 45 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask45 : Nat := sunMask% [
  "fffffffaefaaaaffaaaaefaaaaefafafffaaefefeeaaefafafefaafbffbbfaefbaffffffeeeffeffffffbf",
  "ffbbafffaaffffffbaefaaffffffaaffaaaaefafaaffaaaffffaaaeffa266ff2377f73267f7a266f7af66f",
  "f2fefff22f6ff226ff7f2ffff2777f73f6ef7ff6ff7266ef76666f72377f732fff7faeeffaf6ff72ffffff",
  "37ff73266f7f266f72267ff2266f72afefaf226f2222ff2a226f2aff6fef2affa22f6f22aaefaf2f6fa27f",
  "7ffff6ef7e62ff22ffffff6f6f22377f33ff6f22bbffbb766f66g10/2222ff2f226f222f7ff2226f223fef",
  "a232efa232ffaff2efaab2efa23affa23ffff333ffbf3fefa2f3ffb3f2efbf72ffa276eff672efa237ffb3",
  "3fefa2faefaa32efa2ffffff32ffa232efaf3fffa232fff232efa2aaefaaaaefaaaaffaaaaefaaaaefaaaa",
  "ffaaffffffaaefafaffffafbffbbfaeffaeeffeeeeefffeaffaabfffbbffffffbbffbbg12/aaffabaaefaf",
  "afefaaaafffaaaefaaaaefeaa26fffffffffa26f6aa26ffaaaffeaaf6f6fa26f6fafefeaf3ff7bf6ef7ef2",
  "ff6ae6ef7fe26f6ab7ff7baf6f6aeeefeeb26f6affffffa2ff6aa26f6faaefeaa27ffae66fff366fa2766f",
  "6f367f2a366f2ab66fa23fffb33f6f22366fff3f6fa2777f33f6effeffffff76eff6ffffff777f773f6ff2",
  "beefafbeefaag12/366f2f366f22367ff2366f2f666fee2f6f2a667f6e226f2fa26faa2affaa2f6f2a226f",
  "2f2f6faafbffbbf2ef3b62ff2a66ef7e62ff2a377f3b2f6f2afaefaa326f2affffff33ff3b226f2f226ffa",
  "aafffa226f2a226fa2226ff2aaffaa226f2aa26fa23bffb32fff22226f2f2f6fa2ffff33f6ef7ff2ff22ff",
  "ffff626f22377f332f6f22g18/22ff22226f2f337f33227ff222ff23aaefbaaaefbaaaffbaeeeffeaaefba",
  "eefffeafefbaffffffafefbafbffbbffefbffbffbbefefffeaefbabfffbbafefbaaaefbffaffbbffffffaa",
  "ffbbffefbfaaeffaaafffbaaefbaafffff22ff2f22ff2f22ff2fa2ffaf2affafffffff22ff2f2fffaf73ff",
  "3fffffff62ff2f66ff7f6fff2f37ff3fffff2fafffff32ff2fffffff22ff2f22ff2f22ff2f22ffffaaffaf",
  "226fa2666f6622ff2aaaefaaa26fa22affa22f6f22226f2fffefaafffffff2ef3a62ff2266ef76626f22ff",
  "ffff2f6f22aaefaaf66f66ffffff22ff22226f2faaeffa227ff222fff2aaefaeaaefaeaaffaebbffbfaaef",
  "aeffffffafefafeeefefafefaffbffbffaefbeeaffaeefeffeeaefaebfffbfafffafaaefaebaefaeffffff",
  "aaffafaaefafaaffaeaafffeaaefaeg144/6f6fe6efeffeffffff6f6f6eefefee6fffe66f6f666f6f6f6f6",
  "ff67f7f77ffff7e6fff666fef766fff677f7f776f6f66efefee7f6f66ffffff6fff66ffffff6f6f666f7ff",
  "76f6f662f6fa22fff222f7f2a2fff2fffffff3fffb32f6f232f6f2fafefaa7f7f77ffff3a6fff66ffeff66",
  "f6f223f7ff32f6f22afefaa3f6ff2ffffff3fff332f6f2f2f6f22effffe2fff22377fbbffffff7fff7f377",
  "f3fffffff3ffffb3f7f3b377f3f3f7fbbf77f3bf7ff3b77ff3b77ff7fffffbf377ffb3f7f3bbfffbb377f3",
  "bffffff37ff3b777f7f377f3b3f7ffb377f3b2f6fa36f6f672f7f2b2f6f2baf6fa36fffe72f6f23fffffff",
  "f6fa37f7f77ffef3b6fff236fef7f6f6f233f7f332f6f23afefab3f6f23ffffff2fff237f7f7f2f6f23aff",
  "ffb2f6f2366ffe622ff222fff2af2ffffa2ffa2ffffff2ffff322ff2f2fffa273ff33f2ff3a66ff6666ff7",
  "662ff2237ff333fff33aaffaa32ff22ffffff22ff2f2fff2faaffaa22fff222ff22337fb3337f33f37f3b3",
  "37f3bb37fb33bffb33fff33337f3f3f7fb3737f33ffff3b73ff3377ff777f7f33377f333f7f33bbffbf33f",
  "f33ffffff3fff33337f3f337f3333fff3bfffbb22fff222fff266fffe22fffaa2fff22afff26ffff622fff",
  "f2ffff273fff3f2fffa66fff666fff673fff337fff32ffff2aafffb32fff3ffffff22fff322ffff22fff22",
  "2fff22ffff222efaf22ef22f2ff2a22ef2affffffbbffbf2feff222ef2ffffffff3ff33f2ef3aeaffaa66e",
  "f7662eff2ffffff2fef22ffffff32ef22ffffff22ff2222ef2f66ef6622fff222eff2g144/666fefffffff",
  "227f2a226f2aa26fa22affa22f6f2222ff2fffffff737f33f2ef3affffff66ef76626f22377f332f6f22aa",
  "efaaf26f22ffffff33ff3322ff2f226f22227ff2aaefaag13/2ff3a22ff3aa2ffb22affb22ffff2ffffff2",
  "fffb273ff33f2ff3a6fff3f66ff7662ff3237ff332fff3fbbffbb32ff32ffffff22ff3f22ff3faaffba22f",
  "ff222ff32666fe6666f66feffeeeeefeee66fe66effefefefee666f6f6f6fe6777f77f6ef7eeeffee66ef7",
  "76f6ff6ffffff6f6f66eeefee766f66ffffff6fff66666f6f666f66667ff6ffffff22ffa2226ff2ffffff6",
  "66f6ea26fa2ffffff2f6f22f26f2fffffff737f33f2ef3a62ff2266ef76eeefef377f333f7f33afffaa766",
  "f66ffffff22ff22226f2ffaefaa227ff2ffffff226fe2226ff2667f6e226f6ae66fe62affe22f6f62226f6",
  "f2f6fe273ff73ffffff62ff6266ef76eaefea777f772f6f62aaefeb326f62ffffff22ff62226fff666f662",
  "27ff2aaefea667ff6fffffff27ffaaafffaa27fff2ffff23f7ff3aaffff2f7ff2737ff3f2fffa62fff2f6f",
  "ff662fff2377ff32f7fffaafffa32fff2ffffff22fff2f27fff227ff2227ff2667ff6626faf626f22667ff",
  "effffffe26fa26affa26f6f2f626f2f6f6fa2737ff3f2ef3a62ff2277ff77626f22777f77ffffffeeffee7",
  "37f33ffffff62ff2fffffff666f66f27ff2ffffff"]

/-- Packed bitset 46 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask46 : Nat := sunMask% [
  "fffffffbefffabffafbfffbfabffaffffffeffffffffefefafeffffbfffffffffeg11/eg12/ag11/bfefaf",
  "ffffffbbffaeebefag13/bfeffeff6ffef77f7fffffffef7f7eg11/efffffff7ff7ffffffff77f7ff7g11/",
  "7ff7fef6f7fffff7fffffffefeffefffffefffffff7ff7ff77g14/eef6ffeg148/bbffffffb3ffbfffffbb",
  "bbffbbffffbfffffffb3g11/3fffff3ffbffbg16/bffffbbffffbfffffffbfffbg12/b3ffbffffffff3fff",
  "fbffffbffffaabbffffebffbfafffbfafffebfbffaaffffffbfffffaffffefbfffbfffffeg12/effffffff",
  "fbfffffffbbffbbg12/bbffbbfbg15/eefffbaffffffbbg12/effebbfffafbfffag19/bfffbfffffefbfff",
  "ag12/bffffbbfeffeffeffefbefffffffffbffffaffeg10/bfffeffffffffefaaffff7fff7fffbf6f2fbff",
  "faaffffbbg12/bf6faaff7f7g18/eg18/bg25/6fafffffffff7fffbfeg16/7g10/eg18/3ffffaffffffbff",
  "fffbffffeffffff7g10/bfffffag11/bbg11/3ffffag12/bffffafffffffefffffffffafffffbfffffabg1",
  "7/befffaf7g11/effffbg16/bf7fffaf6g21/bfffffef6g10/bg15/baffffebfffffefeffeg11/eg12/aff",
  "ffafbg11/bfffbffffffefefffbffffbafefffabeffffbfffbffffffbbg17/bffffafeffag172/efffffeb",
  "ffffffbfffffffffabg11/bffff7g11/6g13/bfffbbg18/bfff6g13/bfffffffffbfabffffabffffffffbg",
  "21/efffefefbffbffbffbffbfebfffffffffeffefffbfffbfefffffbbffbg20/befbffffffffbfffeafefb",
  "eg162/efefffeffffefffffeg12/ef6g20/effffffeg13/7fffefeffeffeffeg11/eg14/7g155/7fbg11/7",
  "fff7g21/b7ff7fbf7fbbf77f3ff7ff3ff7ff7bffff7fffffffb77ffbff7ffbfffffbbfffbbfffffff7ff3b",
  "f77g11/7fffff7f7fff7ffbef6f7faf7f3fff7f3befffebffffeg15/efbfff7f7fffef3befffefffff7fff",
  "7fefbf7fbbbfffffafffafffffefffffffbfff2g19/afeffbf7ffeeeffffeefff3fffffffbbffaag18/aff",
  "faaffff3bf3fffae7ff6eg18/bffffbg19/bff3fafff2g17/3g14/37f7fffffbg20/7g20/bff3fffff7fff",
  "fff7f7ff77fffbf7fffbbffbfbfffbfffffffbfff3fb37f3g167/afebff3ff3ff2fafffaefffffffbffbff",
  "fffffb3ff6ffffffff7fffffbfffeg10/7eeg11/bffffbg18/b3ff3ag13/7fffeaffffag146/eg17/7g21/",
  "bg12/77ffff7eg17/6fffbf7fffff7g11/efffffffffb7ffffb7g16/bg27/7feffffefffffeg19/7ff7fff",
  "fffeffff7ff7ff7eefff7ff7ffffeg16/efffffff7ff7g18/efffffeg145/7ffbag18/bbffaag13/7ff6ff",
  "ffffff3fffbfbffbafffffff7ff7eefffefbfff3bbfffffeffffeffffeg11/2ag13/3g11/76fefabefffef",
  "ffefff6f6fffffeffbg10/bfefefaf6feff7ff7g14/7ff7fefffeff77f7fbfffffabefefbbffefffffffbf",
  "ff6g19/bfffffff7ffeffffffff7fffeffffeeg10/eg12/ef7fffff7ffffffffeeffffefffffeffffffff7",
  "fffef7g14/eg14/7g15/effffef7efffffff3fe77g13/bfffffbag12/efffbaff7fffffffffeffffaf7ff7",
  "feffffff77f7fffffffeffffeg31/77ffeffffff"]

/-- Packed bitset 47 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask47 : Nat := sunMask% [
  "g16/ag27/efeffffffffbfffffffffeg40/ag11/eefbefbg15/effefffffef77f7g24/efffffff7ff7ffff",
  "ffff77f7ff7g11/7ff7fff6f7g32/7ff7g21/6ffeg148/bbg10/bg47/bg24/bfffffbg28/bg18/bfffffbf",
  "ffffffbffbg14/bffbg20/bfffbg28/bg53/bbg35/bg19/bg33/bg13/bg50/7g47/7g65/eg207/eg47/6g2",
  "9/eg26/bfffffeg23/eg107/ag178/ebg16/bbg28/eg41/eg32/bg30/efffffffbffbffbffbffbffbfffff",
  "ffffeg44/eg10/bffffffefbeg179/eg14/7g41/7g26/eg211/7ff7ffffffbff7ffff7fffffffffbffff7g",
  "38/7ff7g15/7fffff7f7ffffffbff7fffff7g19/eg17/bfff7f7fffef3fffffefffff7fff7fefffffbbg16",
  "/eg11/6g26/7fffffffffeg46/bbf3fffef7ff7eg46/7fffffeg32/37g28/7g20/bffbg14/7g35/7fffffb",
  "g167/afffffbff7ffeg14/bffbffffffffbff6ffffffff7fffffbfffeg49/7g17/7fffffffffeg200/7g12",
  "2/eg19/7fffffffffefffffff7fffeg65/eg148/beg40/6g12/bfffffag10/7eg10/bbg16/eg11/6eg182/",
  "7g20/eg14/7fffff7g14/eg216/"]

/-- Packed bitset 48 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask48 : Nat := sunMask% [
  "g16/bfbfffbg25/bg53/bfffbfffffffbfffbfffffbg13/bg40/eg42/efeg56/eefeffeg149/bffffffbg1",
  "0/bg18/bg77/bg17/bffffbffffabg10/bfffffbg11/ag24/bfffffeg52/bbg17/effffbag23/eg11/ag23",
  "/bfffffefffffeg23/eg68/efeg117/eg51/ag41/eg11/bg35/eg17/afffffbg25/eg17/eg27/efeg21/bf",
  "ffffefeg27/efffffbfffffeg29/ag29/eg11/eg23/bg207/ebg16/abg11/bg16/eg37/bfffeg327/eg14/",
  "eg12/efeg68/eg172/bg43/bfffbfffffbfffffbffffffbg30/bg15/bbg29/befefffeg21/eg15/efbffff",
  "fffffefbbffffeg11/eg23/eg11/ag24/bg11/eg36/bfffabffffbbfffffaffffeeg46/bfffffag41/bg41",
  "/bg41/bg11/bfffffbg630/eg29/eg11/eg12/eg46/efffffeg149/bg53/bg17/eefffeg23/eg11/aag28/",
  "efffefffffffefffefeg19/bfefffbfefeg49/bfffeg31/bg23/effffeg11/eg12/eg22/efffffeg12/eg1",
  "97/"]

/-- Packed bitset 49 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask49 : Nat := sunMask% [
  "g16/bffffffffbffbg77/bg17/bg62/7g17/7g11/7ff7g38/7ff7g173/bbg10/bg11/bbffffbg29/bg24/b",
  "fffffbg28/bg18/bfffffbfffffffbg15/bfbfffbg107/bg31/bfffbg53/bg13/bg227/bg17/bg41/bg29/",
  "bg53/bg48/7g56/bg83/bg17/bg215/bg16/bbg16/7g11/7g122/bffbffbg65/bffffffffbg476/7ffffff",
  "7fbbfffffff7ff3ff7ff7fffff7g12/bff7ffbg10/bffffffff7ff7g15/7fffff7ffffffffbff7f7fff7f7",
  "g12/bg22/bg11/3g15/7ffffffffbg28/7g26/7g59/7fffff7ff7g47/7g38/bg50/bffbg56/bg176/7ff7g",
  "26/7g71/7g252/7g34/7g101/7ff7g41/7g174/bg22/bbg35/bg23/bg28/7g183/7g35/7g94/7ffffffff7",
  "ff7g14/bfffffbbg16/bbg19/7ff7g56/7g10/"]

/-- Packed bitset 50 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask50 : Nat := sunMask% [
  "fffffffbfffffbffbg38/bg50/bg17/bg312/bfffffffbg29/bg11/bfffffbfffffbg21/bg13/bg17/bg11",
  "/bfffffffffbfffffbfbfffffbg17/bg23/bg41/bg23/bg21/bg31/bfffbg19/bg15/bg17/bg13/bg29/bg",
  "197/bg11/bfffffbg41/bg29/bg159/bg49/bg11/bfffbg17/bfffffffbfffffbg29/bg206/bg12/bg133/",
  "bffbffbffbffbg53/bffbffffffffbg446/bg47/bbg10/bg24/bg11/bg47/bg10/bg35/bg11/bbg22/bbg2",
  "62/bg59/bg888/bg82/bbg352/bg23/bbg16/bbg90/"]

/-- Packed bitset 51 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask51 : Nat := sunMask% [
  "fffffffeeffffeffabbaefaag11/effefeefeefffbfefbffbfffffffffeg24/bffffeffffffbfefabfffff",
  "fbaffaaffefag12/abfeffaffeg32/eefeffeeeg23/efffeeefffeeeeg15/eefffeg30/efffffefeffeg14",
  "9/bfffffebafffffefffbffffffbffffaffffffbbfffffffffefbfffffbfffffefffefefffefaffffbg17/",
  "bffffbffffffbafffabag16/bffffaffefabfeefffffffffaaefafffffffaag10/bfeg10/bfffffbeffag1",
  "2/eaffbfbfffbfffffffbbffbg13/aaffabebefafffffffeffffaefefbaffffffeeg11/affeeffffffaeff",
  "eabfffffaag11/bfffbfffffefeffeefeg10/bfffffafffeaeeffeebfffefffffffaaffeaeg11/ebffffeg",
  "12/effffbfffafbfefeaffffffbfffbbffffffbfffffbfefaffffffbffeffefffffffefffeg18/beefffbf",
  "efaag12/beg15/affefffffffeg13/aaffbffffffffbffffafffffafffffafffaffbfffffbffbffeffefee",
  "fffffeffefbfffbfaffffffeffafbfffbg13/aaffafffffffebffffefffbfffeffffeefffffffffeeg23/e",
  "efffffeg11/effffeg46/eeffffeeeg27/efefffbeffffeeefffffffffeeffffbfefffffffffafeg27/eee",
  "fffbfffffaffffffeeg15/ag17/eg159/ag35/eg11/abg11/bg16/ag11/ebfffffbg17/bffffeg12/bffff",
  "fbffffbffffffffbfffffbffbg32/bffbffbffbg14/bffffffffbg11/bfffffbg14/bffbffffffffbg162/",
  "effeffffffefefefffffffefffeeeffffeefffffefeffeg11/effffeeg18/efefefefefeeffefeeffffffe",
  "fffeeg172/bg43/bfffbfffffbfffffbg35/bg13/bfffbg31/efefffafffffafefafffffffefffefffeg11",
  "/efafffffffffefbfffffefffffffefffafbfffbfbfefffafffefbfefafffffffafffag19/afefbfffffff",
  "eefffeaffffbfag16/bffffbaeffffafffeafbfffbfbfffafeffeefffffffeffefffffffbffffbg18/aaff",
  "efefffeg18/affffbbfffffffbfffffbffbg13/bffffbbbg11/bffbbffffbbg16/bfffffffbffffbbbffbf",
  "bfffbbffffffbfffbbbfffbffffffffbfffbbfffbffffffbg17/bg11/bg59/bfffffbg17/bg17/bfffffbf",
  "fffefeefffffeffefeeefeeg12/efeffeeeeg17/effefeffeeeefffeefefffffffffefefeeg18/eeg16/ef",
  "ffffffeffeg301/effffeefffeffffffeffffeeffffeg11/eg11/effffffeeffffeeg10/eg16/efffffffe",
  "ffffeeg21/effefeffefffefeffeffeefeefffffffeffeffffffeffefffffefeeffffffffeffefeffeefeg",
  "18/efeffeeffeffefeeg29/eg11/bg30/afefeaffeg10/bfffbg10/eeeefffeeeefefbfffbfbffffbefffe",
  "fffffefffffffbaffaaaaefbffffffffbfffag10/efffefffefffefbaefefffffffaaffffefefefaeefffa",
  "fefeg19/eeffffeaffefffffffbfffffaaefefbfefefffffffbbffffag12/bffffbg18/bffffaafffeffff",
  "ffaffffebg11/affffefbfffffbfffffefffefefffeeag10/efffffaefffebffffeffffffeffffefag16/e",
  "fffffffffbfffffffeeg16/eaffbbefefffefefffffffbbfbfffbffeffffeg28/eeg46/"]

/-- Packed bitset 52 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask52 : Nat := sunMask% [
  "g16/bfbfffbg25/bg57/bfffffffbfffbfffffbg13/bfffffffeg32/eefeffeeeg28/eefffffeeg15/efff",
  "feg36/efeffeg156/befffffffffbg11/affffffbg24/efffefffffefeg34/befffbbeg16/bffffaffffab",
  "g12/afffbg19/bg22/eg48/bfffbbeg16/eeffffafffffffeg15/eg11/ebg28/efefffefeg21/eg66/bfef",
  "eg25/bfffbfffffffffeg33/bg43/efffffffeg13/afffbg13/ag11/eg15/bfffffefeefffffeg10/effff",
  "ffeffafbfffbg17/ag13/eg155/efffffbfffffeg12/eg16/ag30/eg10/effffffeg16/ag225/abg11/bg1",
  "6/eg12/bfffffbg22/eg325/efefeg11/eeeg11/effffeg16/eeg18/efeg11/efeg11/eeg172/bg43/bfff",
  "ffffffbfffffbg35/bg17/bg31/efefffafffffbfffbg15/eg13/bfffffffffefbfffffeg11/eg13/affff",
  "fbfefbfffffffafffag19/efefbfffffffeffffeeg23/bffffbaeffffafffeag11/afeffeefffffffeg15/",
  "bg18/aeffefefffeg41/bg13/bfffffbg21/bg31/bfffffbfffbfffffffbfffbfbfffbg613/effffeg11/e",
  "effffeg23/effffffeeg16/eg24/eg27/eg149/bg66/effffeffffeg13/efffefffffeg11/aaffffbg23/e",
  "fffefffefffefffefeffffffffeffffefefefaeefffafffeg19/eeg22/afefefbfefefffffffbg23/bg23/",
  "effffeg11/eg12/eg22/efffffeg12/eg197/"]

/-- Packed bitset 53 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask53 : Nat := sunMask% [
  "g16/bg31/bfffbg53/bfffffffbfffbfffffbg18/bffeg33/efeg33/effffffeg220/beg28/bg24/eg11/e",
  "g34/bfffffbg27/ebfeg23/eg10/bg22/bg13/eg16/bg27/eg18/bg30/afffefbfffffag24/effeg19/eff",
  "feg25/eg30/eg40/bfffbfffffffffeg33/bfffffffefag14/eg58/bfffffbg21/bffeffffeg48/effbg16",
  "9/efffffbg17/eeffffbg11/bg30/eg10/eg23/ag225/bg12/bg16/eg11/ebfffffbg22/eg343/efffffeg",
  "47/eg347/efefffeg25/eg13/bfffffffffefbg17/eg13/bfffffffefbfffffffafffag23/bfffffffefff",
  "ffag23/bffffbafffffbffffbg11/bfeffeg11/eg12/bg18/aeffefefffeg55/bfffffbg21/bg31/bfffbf",
  "ffffbfffffffbfffbfbfffbg608/eg16/efffffeg35/eg17/eg24/effffeeg26/effeffffffffeg14/effe",
  "g32/effeg23/eg11/eg42/bg66/efffffffffeg12/bg24/afffbg27/efffeg23/efeg33/eg31/eg15/eg53",
  "/eg36/eg11/eg10/eg23/effffffeg34/eeg16/eefffbffffffefefffffffbbg13/eg76/"]

/-- Packed bitset 54 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask54 : Nat := sunMask% [
  "fffffffeffffffffefffefaeg11/effefeefeffffffeffffbfffffffffeg40/affffffffaffaeffffbg15/",
  "effeffeg32/effeffefeg23/efffefefffeg19/efffeg38/effeg149/bfffffffbfffffffffbg11/bfffff",
  "ffbg11/bfffffbg57/bfbg21/bffeffbg14/eg10/bg23/bffffffeffeg31/bg17/bfffbfbg15/effeffag2",
  "2/eeg10/eag19/bfffffffffeffffeg24/afffffeg13/bfffbg13/bg30/effag11/bg14/eg26/eg20/eg41",
  "/eg34/bg29/bfffffefffffeg23/eg35/bg12/effffeg35/eg18/effffeg96/eg10/effffffeg11/eg46/e",
  "eg241/ag12/bg16/eg12/bg70/bg38/bffbg56/bffbffffffffbg189/efffffeg11/eg11/efffffeg47/eg",
  "172/bg47/bg11/bg53/bg47/bg11/efffeg11/efbfffffffffefbg17/efffffbg17/ag33/efbg12/eg31/e",
  "ffffffffeeg11/efeffeeg43/effeg47/bg41/bg41/bg11/bg30/bg17/bg11/bg59/bfffffbg17/bg28/ef",
  "fffffffeffefffffeeg17/efeg29/efffeg37/eg27/eg434/efeffffffffeffffffefeeg46/eefeg23/eef",
  "feffffeg30/eg11/bg67/efffeffffefffffbg11/efffffeg11/bbg13/bg41/ag11/eg123/eg11/eg41/eg",
  "23/eg46/bffffffffeg17/effbbg16/bbg13/eg29/eg46/"]

/-- Packed bitset 55 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask55 : Nat := sunMask% [
  "g52/bffbg50/bfffffffbbffbfffffbg18/bg36/efeffffeg28/eg23/eg35/eg168/ag29/bg11/bfffffbf",
  "ffffeg11/bg40/bbg21/bffeffbfeg23/eg30/effbg30/bg35/efffffffeffbg34/efbg18/bg14/eg13/bf",
  "ffffffffeg38/bg17/eg88/beeg21/bg59/bfffffeg18/bfffffeffffeg11/bg12/eg22/bbg10/ebg160/e",
  "feg22/effffffefffffffffeg35/bfffffeffffffeeg15/ag17/eg159/eg47/ag12/bg16/ag11/ebfffffb",
  "g41/bg61/bffbg14/bffffffffbg32/bffbffffffffbg190/efffffefffffeg243/bg59/bg49/bfffbg33/",
  "eg29/eg13/afffffffffefbg17/afffffffffeg11/efag33/efbg209/bbg29/bbfffffffffbbffffffbfff",
  "bg747/efeffffffffeffeg45/efffffffeg21/efeffeeg117/efffffffefefbfffbfffffffefffefffffef",
  "ffffffbbffffbbffbffffffffbg22/eg18/effffefffffeeffffeg23/effffffbg16/eeg17/bffffbg12/b",
  "g23/bg34/eg30/bg10/efffffeeg16/effffffbg34/eeg17/eg10/efffffffffbbg13/eg28/eeg46/"]

/-- Packed bitset 56 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask56 : Nat := sunMask% [
  "fffffffbg35/bg392/bbfbfffffbffbg12/bg13/bg17/bffbg17/bffffffbfffffbg25/bg11/bfffffffff",
  "bfffffbfbfffbfbg83/bg23/bg21/bg29/bg59/bfffffbfffffffbg225/bfbfffffffffbfffffffbfffbg2",
  "3/bfffffbfffffbfbg29/bfffffffffbffffbbg23/bg11/bg11/bg41/bg37/bffffffffbffffffbfbfffbg",
  "77/bfffffffbfffffbfffbg25/bg195/bg10/bg29/bg12/bg47/bg61/bg59/bg11/bg309/bg29/bg11/bg3",
  "5/bfffffbfffffbfffffbg35/bffffbg36/bg10/bbg10/bg24/bg11/bffffbbg40/bbg10/bg12/bg22/bg1",
  "1/bbg22/bbg16/bg245/bg17/bfffffbg552/bg16/bfffffbffffffbfffffffbffbg14/bg21/bg293/bg23",
  "/bg11/bg22/bbg22/bbfffffbg205/bg27/bg23/bg23/bfffffffbfffbfffffbg13/bg75/bg90/"]

/-- Packed bitset 57 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask57 : Nat := sunMask% [
  "fffffffbg35/bg392/bbfffffffbffbg12/bg13/bg17/bffbg24/bfffffbg25/bg11/bg15/bfbfffffbg83",
  "/bg75/bg59/bfffffbfffffffbg227/bfffffffffbfffffffbfffbg23/bfffffbfffffbfbg29/bg14/bg24",
  "/bg65/bg46/bg90/bg17/bg232/bg152/bg59/bg11/bg351/bg35/bfffffbfffffbfffffbg40/bg47/bbg1",
  "0/bg24/bg11/bffffbbg41/bg10/bg12/bg22/bg11/bbg23/bg1211/bg23/bg59/bg263/bg23/bg17/bg89",
  "/bg90/"]

/-- Packed bitset 58 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask58 : Nat := sunMask% [
  "fffffffbg35/bg393/bfffffffbg29/bg17/bg33/bg25/bg11/bfffffffffbfffffbfbfffffbg83/bg23/b",
  "g21/bg89/bfffffbfffffffbg225/bfbfffffffffbfffffffbfffbg23/bg43/bfffffffffbg149/bg83/bg",
  "17/bg221/bg10/bg90/bg61/bg59/bg11/bg446/bg47/bg11/bg84/bg10/bg35/bg11/bbg23/bg1211/bg3",
  "5/bg47/bg239/bg23/bg35/bfffffbg180/"]

/-- Packed bitset 59 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask59 : Nat := sunMask% [
  "fffffffbg35/bg393/bfffffffbg29/bg17/bg59/bg11/bg15/bfbfffffbg83/bg75/bg59/bfffffbfffff",
  "ffbg245/bfffbg29/bfffffffbg29/bg15/bg23/bg65/bg46/bg90/bg17/bg232/bg152/bg59/bg11/bg35",
  "1/bg35/bfffffbfffffbfffffbg88/bg11/bg41/bg42/bg10/bg35/bg11/bbg23/bg895/bg611/bg51/bg3",
  "1/bfffbfffffbg13/bg166/"]

/-- Packed bitset 60 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask60 : Nat := sunMask% [
  "fffffffbg35/bg393/bfbfffffbg29/bg17/bg33/bg25/bg11/bg15/bfbfffffbg83/bg135/bfffffbffff",
  "fffbg245/bg71/bg14/bbg35/bg11/bg41/bg53/bg83/bg17/bg221/bg10/bg29/bg12/bg109/bg59/bg11",
  "/bg446/bg59/bg41/bg41/bbg46/bg11/bbg23/bg16/bg822/bg40/bg626/bg27/bg23/bg31/bfffbg19/b",
  "g166/"]

/-- Packed bitset 61 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask61 : Nat := sunMask% [
  "fffffffaeffffeffffbfffbbg14/effffaffffffefbffbfffffeefbbg36/bbefbfffffffbaffbbbg11/bff",
  "fffbffffbaffffbffffffaefffbg13/effffefeffffeffffeffffbg19/efffffffffbg12/affffbfefffbf",
  "fffffbffffbg12/afffffefeg15/baffabbbffbbg24/efefabfffffffeeffffeffefffffffffefbfbg10/b",
  "bffffbfeeg13/abg12/afffffbfefabbffffbbafffbfafffffffffbg19/bg11/bfffffafffffeg11/bfffb",
  "g19/eg15/bbbg16/bffffbafeffbbafffbeaffffbffffbffffffeeg23/bfffffaeffbg13/bfffbfffffbff",
  "ffffbbg16/bbfffbg12/afffffefeffbg19/bg14/efbfffeg11/ebfbg14/eg11/ebbffffbbffffbfffffff",
  "bfffbfffffffbfffbbg11/bbg28/bffffbg12/bfeffbffffffffeg39/bffffbbfeg21/bg11/bfffffbfeff",
  "fefefffbg11/bg11/eeffffaffffffaffffffeg10/afffffefffffefffffbffffbfffffbg29/bg11/abfff",
  "fefffffafefabfeefffffffeg19/bfffebfefffffffffbffffffffeffffeffeffffffffbefabbfffbbbfff",
  "fbg18/aeffag14/bg10/bffffbafeffbfffffbg12/eeffffefefffffffffefeg32/bbffffbafeffbaeefff",
  "fefffbffffffaffffbg12/ag24/eg29/eg59/eg44/abg28/efffffbbg10/ag11/bbg16/abg11/bg23/bg23",
  "/bfffffffbffbffffffffbffbg17/bg20/bffbg23/bg14/bffbffffffffbfffffbg11/bg154/eg35/eg59/",
  "eg191/bfffbg31/bfffbg11/bg11/bg19/bfffffbg23/bfffbg13/bg15/bg17/bg11/efffeg11/efafffff",
  "ffffefbg17/efffffbfffefefffffffffefag33/efeg13/eg30/effffeg12/efffffeffeg25/eeffeg14/e",
  "ffeg19/efffefffffffbfffffffffbfbfffbbg59/bffffbbbffffbbfffffbfffbbffffffbfffbbg12/bfff",
  "ffbfffbg24/bg59/bg11/bfffffbg17/bg28/effffffffeffeg26/eg23/efffffeg20/eg20/eg212/bbg22",
  "/bbg29/bg10/bg11/bbg23/bg146/efeffffffffeg26/eg20/eefffffffeffeg23/eeffffeefeg11/eg25/",
  "afffffaaeg27/bfffbg32/eg10/bfffffbfffffafffeffeffefffffffbbffbfbbg10/bbg22/eg17/eeffff",
  "effffffeffffeg18/eg22/efffffeeg59/afffbbbfffbffffffefffffbffffbffffffeffffffbfffffafff",
  "bfefffffefffffbfffbffffffaffffffafffbbffffbffffffbffffffbg16/efffffffffbfeaffbfeeg16/e",
  "effeffffffffag17/efffffeffeg32/bfffbg36/"]

/-- Packed bitset 62 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask62 : Nat := sunMask% [
  "fffffffbg14/bg20/bg11/bg50/bg330/bfffffffbfffffffffbg19/bg11/bfffffbg59/bg21/bfffffbfb",
  "fffbfbg41/bg41/bg45/bg19/bg35/bg39/bfffffffbfffbg25/bg197/bg17/bg71/bg159/bfffffbg95/b",
  "g221/bg10/bg12/bg16/bg12/bg47/bfffffffbffbffffffffbffbg38/bg59/bg11/bg446/bg47/bg11/bg",
  "101/bg29/bg11/bg23/bg17/bg203/bg65/bg17/bg35/bg24/bg71/bfffffbg769/bg125/bg167/bfffffb",
  "g35/bg65/bg26/bfffffbg133/"]

/-- Packed bitset 63 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask63 : Nat := sunMask% [
  "fffffffbg14/bbg19/bffffffffbffbg59/bffbg24/bfffffbg95/bg197/bfbfffffffffbg19/bg11/bfff",
  "ffbg17/bg41/bg21/bfffffbfffffbg53/bg77/bg19/bg35/bg51/bg25/bg33/bg17/bg53/bg91/bg17/bg",
  "17/bg53/bg159/bfffffbg83/bg11/bg221/bg10/bg12/bg16/bg12/bg47/bfffffffbffbffffffffbg44/",
  "bg23/bg32/bg11/bg446/bg59/bg53/bg47/bg29/bg11/bg41/bg197/bfffffbg65/bffffffbg10/bbg10/",
  "bg563/bg11/bg428/bg17/bg167/bg65/bg41/bg26/bffbffbg133/"]

/-- Packed bitset 64 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask64 : Nat := sunMask% [
  "fffffffbg35/bg59/bg333/bfbfffffbg29/bg17/bg17/bg41/bg21/bfffffbg59/bg23/bg53/bg89/bfff",
  "ffbfffffffbfffbg25/bg215/bg71/bg14/bbg35/bg11/bg41/bg37/bg15/bfffffbg77/bg17/bg221/bg1",
  "0/bg29/bg12/bg47/bg61/bg59/bg11/bg446/bg59/bg131/bg11/bg41/bg420/bfffffbg395/bg29/bg10",
  "/bg36/bg617/bg23/bg13/bg41/bg166/"]

/-- Packed bitset 65 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask65 : Nat := sunMask% [
  "fffffffbg10/bfffbbg19/bffffffffbg50/bg28/bfffffbffffbfffffbffffffbg83/bffffbg30/bg155/",
  "bfffffbbfffbfbfffffffffbg19/bg17/bg17/bfffbg36/bbg21/bbffffbbffffbffffffbffffbg41/bg17",
  "/bg12/bg35/bg10/bg19/bg16/bg46/bbfffffbg12/bfffbg12/bg11/bg34/bg12/bffffbg48/bffffbbg2",
  "3/bg84/bg17/bg64/bfffbbg30/bffffbg11/bg25/bffbbbfffbfbffffbg48/bffffbbffffbg72/bfffffb",
  "ffffbbg10/bg24/bg159/bbg34/bbg10/bg11/bg17/bg12/bg47/bfffffffbffbffffffffbffbg65/bg14/",
  "bg17/bg454/bg35/bg95/bg33/bg29/bg11/bg41/bg187/bfffffffffbfbfffbg60/bffffbfbg11/bfffbb",
  "g30/bfffbg539/bg409/bfffffbfffffbg23/bbg10/bg245/bg57/bffbffbg32/bg100/"]

/-- Packed bitset 66 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask66 : Nat := sunMask% [
  "bfafdfbaaffbdccfdfffffff998fd99cffd9988ff9988ffd99afd9999fdbfcffdfdccfddddcfddf9afff9f",
  "8fdfdffffbdccfdd988ff998afdd98afddbf8fff9f8ff998ffdff89ff9aeafabffffffaaafafffffffaaaf",
  "afaaffabaeaffbfaafffffffffbbbffbfabfeffeefefefeffffabfebffffffbfafebafafebffffffaaafab",
  "aaafaffabfafaaffabaaffabfbbfbbg12/888f8fffffffddcfcd88ffc988df8f888ffda98f89fffffff88f",
  "89dccfedffcfcff88fa98f9f8f9fffdb888ff9888fa9b8af8beaafbfeccfef8a8fa988ff89f88f8fafefef",
  "aaffebeaefffffffffbaaffbffffebaaafebaaefffabafebfbfffbfaafebfeefffefefeffaafebefefffff",
  "ffebaaafebaaafebbbbffbaeefefbbbfffabafebfffffffaafebbeafabbeffebg12/9c8fcb9cffa99cff89",
  "9c8ffdffffff9d9ffffc8ff9dddfddddcfddfc8fa9ffffff9fbffb9dff9d9c8fa9dcaf899caf8dfccfef9e",
  "8fa99efff9fc8f898cbf8bbfafabccefcfffffff88aff9a8ff89a8af89aaafff8daf8f99bfdbf8afc9fcef",
  "cdefefeff8afa999af8f8fefcff8af8999bfb9aaff89ddbfdda8efbf9bafa988ff89f8afddffffffeeefef",
  "aaefaffffffffaafabaaffababafabbaafffabafefbbfffbfffffffeefefefefeffaafffbbbfbfafaffbae",
  "efabaaafabaaafababafefaaafafaaafabbaffabffffffceaf99bbbfbb8aaf9fffffffaaafbbcaff999bff",
  "f98abffd9baf999bffdbfaaf99feefdfcfefdffaafbb8faf9f9fbfdf8afffdaaafbb8bbf99ffffffaaafbf",
  "aaaff98aff99faff999d9fd9eeefefff8f8fffffffc98fc9b9ff8f8c8fa9f8affdf98f89ffffffff8fc9dc",
  "dfddfdfffdf88fa9898f8f9fbfdb88cf89faffab88af8988af8fa88fafffffb9aaffebf88f898c8fbbafaf",
  "ab8e8faffffffffc8faf8cffab9e8fab8c8fff8d8faf9f9ffbfcafabdccfffcfdfeffc8fabad8faf8fffeb",
  "8c8fbbfc8fab8fafab8cffefbc8faf8e8fabccffeffccfffdeefcdffefefdcefcffffffffcefcdddffdddc",
  "efcdfeeffdfffffffdffdffcefcddceffddfffcdfcefedddefcfdfefcfffffffdcffedfcffddfdffdffcef",
  "ffffffffdcffcdfcefcdfcdf8bfaefabf8cf8ffffffffccf89fdffddf8cf8bfeeffff9cf8dfbffdbf8df89",
  "fccfcdfddfddffcfa9f9cf8fffefcbf9dfd9fccfadf8ef89f8efcdf9dfbffacfa9fffffff8efcbfd9f99fb",
  "bfbbf99f9ffffffff99f99fffffff99f99f9dffdf9df9ff99fdbf99f99fddfddfddfddf99ff9f99f9fffbf",
  "dfffbffbf99fb9f9bf99fffffff99fbffbbfbbf9ff99f99f9dfe8ff9faafabfccfcffffffff8af89f8ff89",
  "f8af8ffbbffff98f89ff9ffff88fadfdcffdfddfddfaafabf99f9fffbfcff8cf8ff88fb9f8ff9ff8af8dfc",
  "cfeffffffff8ff89f8cfcbaebfafaabfabaaffafffffffaabfafabffabaabfabaabfffabbfabfbbffbfbff",
  "affeffefefffeffaffabebbfafafbfefaabfabafbfabeeffefaabfafffffffeabfabbbffbbfbffabg144/8",
  "eff8ffaffff88ff8fffffff88ff8f88ff8faaffaf88fffff9ffcf99ffdfffff8fdcffefcfffcff8ffaf89f",
  "f8fffffffc9ff8ffaffff88ff8f88ff9fa8ffaf8affaf88ff8fffffff9f9f99eaafaf888f9fffffffaaaff",
  "b88ff898a8fff898ffd998f89999fdbf88f89g14/afab8d9f8fafafcf999fb9898fa9aaafab88af8fa88fb",
  "f8a9fa998ff89fa8f89cc8fcfeeefef88ffcfffffffaaafef88ffcf888fcf88afff8b8fcf999fdff8ffdfd",
  "ccfcfcdcfcff88feff9ffcf8fafdg13/88afcf8fafcfa88fef9a8g10/88fff9d9fb9bbbfbbf99f9fffffff",
  "999fd99dff99ffffff9d9ffdfd9ff999dfdbf99f99ffffffdddfddf99fb9bbbfbf9fbfdb999f99999fb9bb",
  "bfbbbfffbfb9ffbf9b9fb9d9ff99fbbfbbg144/8f9f89aaafabcccfcfffffff888f8988ff8feaafab888ff",
  "d898f89999fdbf98f89dcdfcdcdcfedg12/8fafcbffffff9bffb989af8d88af8fa8cfaf8a8fe98affcff98",
  "fc98ccfffaaefff88cfffffffff888fff88fffffc8fff88afffcdcfff999ffff88fffdccfffcdcffff88ff",
  "f9d9fffafbfff898fff888fff88afffd9bfffa88fff8a8fff88fffff99fff8e8f8bffffff888fcfffffff9",
  "99f9b8cffcb888ffb988fff89affb999fdbf88f9bffffffcfcfcfffffffabafaf8fbfcb888f8f89ffafa8a",
  "f8b8faf8feeffefffffff88ff8bf98ffb8c8f8faaafafa8ff8fffffffaaafeff8ff8f898f8f888fff9d8f8",
  "f999fdffccfcfdccfcfcfcfcffa8faf999f9f8fafcfa98faf999fbf8ffffff8af8fffffff8a8faf88ffcff",
  "ccfffdecfcfeeffeffccfcfffffffccdfcdccffcdfeffefeccffffdcfcddddfdffcefcdddcfcdcdcfcdfcc",
  "fedcdcfefffefefeccfcdcccfedccefcdcfefcdeccfefcecffdccffedfccfcfcfcfcdbbbfbf8bff8ffffff",
  "f9d9fd9g12/8f9ffd898fc9dddfdfffffffdddfddcdcffdf98fa9898f9f8fafcb89df8989ffa9ffffff99b",
  "ffda98faf8b9fa989ff89f9ff89cc9f99aaefbb888f9fffffff999fdf98fff9aaafbb8c8ffdabafbb999fd",
  "bf88f99dddfddddcfdff88fb9898f9fffffff888ff9888fb98caf99fbbf9da88fff9f9fb998ff99f98f99c",
  "c8fffaaafffc88fffffffff898ffd8ffffdd99ffd888ffd898fff9f9ffff8fffddccffdcdcffdf8affd9b8",
  "fff8fafffffffff9d9ffdaaafff8faffdf8afff8afffdaafffffccfff9d9fbbfaafaf888f8fffffffafafa",
  "b88ffc9ffffff8c8ffdbbffbb999fdbfccfcddccfcdcdcfcdffffff89bf8f8fafcf888ff9888fef99ff99g",
  "12/8a8fa99fff89f88fab"]

/-- Packed bitset 67 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask67 : Nat := sunMask% [
  "9f8fdfbaaffbdccfdfffffff988fd998ffd9988fd9988ffd998fd9999fdbf8ffdfdccfddddcfddf88fff9f",
  "8fdf9fffdbdccfdd988ff998afd998afddbf8fff9f8ff998ffdff88ff9aeafabffffffaaafafffffffaaaf",
  "afaaffabaaaffbfaafffffffffbbbffbfaafaffeefefefeffffaafabffffffafafebafafabffffffaaafab",
  "aaafaffaafafaaffabaaffabfbbfbbg12/888f8fffffffcccfcd88ff89888f8f888ffd898f89fffffff88f",
  "89dccfcdffcfcff88fa98f8f8f9fffdb888ff9888fa988af89aaafbfeccfef8a8fa988ff89f88f8fafafef",
  "aaffebaaafefffffffaaaffbffffebaaafebaaafffabafebfbbffbfaafebfeefffefefeffaafebefefffff",
  "ffebaaafebaaafebbbbffbaaafefbbbfffaaafebfffffffaafebbeafabbeffabg12/9c8f899cff899cff89",
  "9c8ffdffffff9d9ffbfc8ff9dddfddddcfddfc8fa9ffffff9fbffb9dff999c8fa99caf899caf8dfccfef9e",
  "8fa99cfff9fc8f898caf89afafabccefcfffffff88aff988ff8988af89aaafff89af8f99bfdbf8af89dcef",
  "cdefefeff8afa989af8f8fafcbf8af8999bfb988ff8999bf9da8afbf8aafa988ff89f8af99ffffffeeefef",
  "aaafaffffffffaafabaaffabaaafabaaafffabafafbbbffbfffffffeefefefefeffaafffbbbfbfafaffbaa",
  "afabaaafabaaafabaaafafaaafafaaafabaaffabffffff8eaf99bbbfbb8aaf9fffffffaaafbb8aff999bff",
  "f98aaffd8baf999bbfdbfaaf99deefdfcfefdffaafbb8faf9f9fbfdb8afff9aaafbb8aaf99ffffffaaafbf",
  "8aaff98aff99faff999d9f99eeefefff8f8fffffff888f8988ff8f888f89f88ffdf98f89ffffffff8f89dc",
  "cfddfdfffdf88fa9898f8f9fbfdb888f89faffab88af8988af8fa88fafffffb9aaffabf88f898c8fabafaf",
  "ab8c8faffffffffc8faf8cffab8c8fab8c8fff8d8fab9d9ffbfc8fabdccfffcfcfeffc8fab8d8faf8fffeb",
  "8c8fbbfc8fab8fafab8cffafac8faf8e8fabccffeffccfffdcefcdfeefefdcefcfffffffdcefcdddffdddc",
  "efcdfceffdffffefddffdffcefcddceffddfefcdfcefedddefcfdfefcfffffffdcefeddcffddfdffdffcef",
  "ffffffffdcffcdfcefcdfccf89faefabf8cf8ffffffff8cf89fdffddf8cf89faeffff9cf89f9ffdbf8cf89",
  "fccfcdfddfddffcfa9f9cf8fffefcbf9df99f8cfa9f8ef89f8ef8df9dfbffacfa9fffffff8cf89fd9f99fb",
  "bfbbf99f9ffffffff99f99fffffff99f99f99ffdf99f9ff99fdbf99f99fddfddfddfddf99ff9f99f9fffbf",
  "dffbbffbf99fb9f9bf99fffffff99fbffbbfbbf9ff99f99f99fc8ff9faafabfccfcffffffff88f89f8ff89",
  "f88f8ffbbffff98f89ff9ffbf88f89fccffdfddfddfaafabf99f9fffafcff88f8ff88fb9f8ff9ff8af8dfc",
  "cfeffffffff8ff89f88f89aebfabaabfabaaffafffffffaabfafaaffabaabfabaabfffabbfabfbbffbfaff",
  "affeffefefffeffaffababbfafafbfebaabfabaabfabeeffefaabfafffffffaabfabbbffbbfabfabg144/8",
  "cff8ffaffff88ff8fffffff88ff8f88ff8faaffaf88fffff9ff8f99ffdfffff8fdcffcfcdffcff8ffaf89f",
  "f8fffffff88ff8ffaffff88ff8f88ff9fa8ffaf8affaf88ff8fffffff9f9f99aaafab888f8fffffffaaaff",
  "b88ff89888fff888ffd898f89999fdbf88f89g14/afab898f8f8fafcb999f99888fa9aaafab88af8fa88fb",
  "f8a8fa988ff89f88f898c8fcfeeefef88ffcfffffffaaafef88ffcf888fcf888fff898fcf999fdff8ffcfd",
  "ccfcfcdcfcff88feff9ffcf8fafdg13/88afcf8fafcfa88fef8a8g10/88fff9d9f99bbbfbbf99f9fffffff",
  "999f9999ff99ffffff999ffdf99ff9999fdbf99f99ffffffdddfddf99fb9bbbfbf9fbfdb999f99999fb9bb",
  "bfbbbfbfbfb9ffbf9b9fb999ff99fbbfbbg144/8f8f89aaafabcccfcfffffff888f8988ff8faaafab888ff",
  "d898f89999fdbf88f89dccfcdcdcfcdg12/8fafcbffffff99ffb988af8988af8da88faf8a8fa988ff8ff88",
  "f898c8fffaaafff888fffffffff888fff88fffff88fff888fffcdcfff999ffff88fffdccfffcdcffff88ff",
  "f999fff8fafff888fff888fff88afff99bfffa88fff8a8fff88fffff99fff8c8f8bffffff888f8fffffff9",
  "99f9b88ff8b888ffb888fff898ffb999fdbf88f8bffffffcfcfcfffffffabafaf8fafcb888f8b88ffab88a",
  "f8b8faf8feeffefffffff88ff8bf88ffb8c8f8faaafaf88ff8fffffffaaafaff8ff8f888f8f888fff898f8",
  "f999fdffccfcfdccfcfcdcfcff88faf999f9f8fafcf888f8f999fbf8ffffff8af8fffffff8a8faf88ff8ff",
  "88fffcccfcfeeffeffccfcfffffffcccfcdccffcdfeefefcccffffdcfcddddfdffccfcddccfcdcdcfcdfcc",
  "fedcdcfcfffefcfcccfcdcccfedccefcdcfefcdeccfefcecffdccffcdfccfcfcdcfcdbbbfbf89ff8ffffff",
  "f999f99g12/8f8ffd898f89dddfdfffffffdddfddcdcffdf98fa9898f9f8fafcb898f8989ffa9ffffff99b",
  "ffda98faf8b8fa989ff89f9ff898c8f99aaafbb888f9fffffff999f9988fff9aaafbb888ffdabafbb999fd",
  "bf88f99dddfddcdcfdff88fb9898f9fffffff888ff9888fb988af9999bf9da88fbf9b9fb988ff99f88f998",
  "c8fffaaafff888fffffffff888ffd8ffffd999ffd888ffd898fff9f9ffff8fffddccffdcdcffdf88ffd898",
  "fff8fafffffffff999ffdaaafff8faffdf88fff8afffdaafffffccffd9d9f99faafaf888f8fffffffafafa",
  "b88ff89ffffff888ffdbbffbb999fdbfccfcddccfcdcdcfcdffffff898f8f8fafcb888ff9888faf99bf99g",
  "12/8a8fa98fff89f88f89"]

/-- Packed bitset 68 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask68 : Nat := sunMask% [
  "ffffffbbbg28/bbffbfbffffbbfffbbbbg27/bfbg20/bg14/bfffffffffbbfffffbbffbfeefabffffffaea",
  "fag17/abfeaffbffag16/ebfffffffffeffffffeffebffffffffbfffbffffbffffffaeafabbfefafffbfff",
  "ffffffbffffbffbfbbg12/bbg16/bbfffbg47/bbg10/bbffffbfffffbbbg22/bffffbg12/bffffbfag29/b",
  "ffffbbfffbfffffffafffffeg11/afffbg13/bfffbffffffbbfffbbeffffbbg17/efffbfeafabbefffbg18",
  "/befffffffffbffafffffffffbfbg17/effffeffabffffffffbffbbg12/eafbbfeffaffeefeffffffffeg1",
  "1/effefbfffag19/aaffaffbffefebffffbfffbfbbfffffafffffeffefeffffffaffafbfffbfefffeg11/b",
  "faaffefffffffeg12/afffffag10/eeffefaaefag13/ebffabfbafebfbafffabffeg14/effefeg17/efaff",
  "bbffffbffefabaaffabffffffaag11/efffbfffffffeffbfbbbfbfaaafbg14/bfffffbffffebg10/bfffff",
  "faafbffeffffefefffffffffbfbfbfffbfffbbg10/afbfbfffffffbaafbfffffffaafffffeg149/eefffff",
  "ffffaeag15/aefffffeafffffffffafffffbfbg10/effffefffffffbfffbfbfffefffffffbfffffefffbfe",
  "fffaefffffeafffffffffeeg20/effeffeg59/effeffeg11/eg11/eg38/effabfaffbffaffag20/affebff",
  "fffffbffaffffffffefffbfeffeg11/abffffbfffffebfbfffbfffffffaffabfafffffbffbg18/bffbfbbf",
  "bbfbbfbbfbg44/bffbbg13/bbffbffbfbfffbfffffbffbfffffffbffbbfffffffbbfbffffffffbfffffbbg",
  "151/efffffeg19/efffefffffffefffffeg21/efefffeg13/efffeg11/efefffefeg325/efffffeg19/bff",
  "fefffffefffffffafffffffffefbg15/efafffffffffeg13/ag35/bfffbfffffffffbg17/bbffffffbffff",
  "fffffbbffffbbfffffbg18/bg11/bg15/bbbfffbffffffbbg16/bbfffffbfbbbfbffbg32/bfffffffffbff",
  "fffffffbbg14/bfbbbfbfbfffbffbbfbfffffffbbbfbfbbbfffbfbfffbg12/bffbg299/efffffeg23/efff",
  "ffeg17/eg41/efffffeg11/eg33/bbg24/bffbfbfffffbfffbbbbffffbbfbbg18/bfbfbfffbffbbbffffff",
  "ffbfbbbfbbbfffbg13/bbfffbfbbffbg12/aaffbg14/bffbfffafffffffffbfffbffffffffeefffffffffe",
  "feffffaafbfbfbfbfefafffbbbfffffffffaffffffaeg15/bafffffeeffffeefefeeffeffeefeg14/effef",
  "feffefefefffffffeffffffffeefffffffffefefeg15/efefffffffffefefefffefeg17/eefffffeefffff",
  "ffffbbg64/efefffffefefbg10/bg10/efffffffbbffffabefeffffffffbfffbfbfffbfeffbbaaffbbeeg1",
  "7/afffffeffffefffffabffbfbbfffffeg17/affbbg17/bffffbfaeffbbfbffbfaag10/bafffbfbffbbfeb",
  "fffbabffffbbg15/affffffbg10/abffffbfbffffbg10/effffffabfffbfbfffeg17/aabfffeffffffabg1",
  "6/effffffffbffbffbfaeafag13/aaffebffffffefafffbbffbbbbbffffeeffffeffefefeg11/bfbg15/eg",
  "32/bfaafbb"]

/-- Packed bitset 69 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask69 : Nat := sunMask% [
  "g48/bffffffbg51/bg31/bfffbffffeffffffffeffeg17/efffeg40/effeg35/eg182/ag34/bg12/bg17/e",
  "g17/bg17/effffbbg17/effffffffabfeg22/bg48/effeg12/bbg77/bfffeg20/bg28/bfffffffffeg38/e",
  "fffffeg11/eg26/bfffefffffffffbg43/efffbfffffffefbg13/bg12/eg41/bg29/bffbg19/bfffbg32/a",
  "ffbffffffffafffffeg161/eg17/eg16/bg35/bg29/beg17/eg158/ebfefffffaffag23/eg11/bg29/eg11",
  "/ebfbfffbg13/bg27/bg61/bg71/bfffffbg588/eg25/bg17/bfffffffffefbg17/efffffffffeg63/bg17",
  "/bbg23/bfffffbg52/bffffffbg17/bffffffffbg59/bg19/bfffbfffffffbfffffffffbg11/bfbfffbg60",
  "7/baffbg14/bffbg17/bfffffffffeg16/eefffbfffbfffeffffbg17/ag17/afffffeefffffffeffeffeff",
  "effeg14/effeg59/eg38/efffffeg84/efefbg29/bbffffbbeg10/bfffbg11/bg25/bg23/bg45/bg13/bg2",
  "3/bfffbg13/bg16/bg17/bg12/bg22/bg36/bg53/affeg17/bffbffffffeg41/eg39/"]

/-- Packed bitset 70 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask70 : Nat := sunMask% [
  "fffffffbbg28/bbffbffffffbffffbbbg51/bg14/bfffffffffbbfffffbbffbffffeffffffffeffeg17/ef",
  "feg41/eg29/effefffffeg175/bffffffag34/bg12/bg17/ag17/bg11/bfffffeffffbg30/eg33/bg37/ef",
  "feg12/bg13/effbbg31/effefbfffag23/affbg10/bfffffbbfffffbg17/bffffffffbfffffeg11/bffaff",
  "eg26/ag17/eefeg14/bfffffbafffffbg47/bg11/efaffaffeg20/eg64/bfffffffbg21/bfbfffffbfffbg",
  "13/bg11/bg16/eg160/beeg15/befffffeafffffffffbfffffffbg27/bfbg23/efffbeffffffag10/eg20/",
  "efffffeg59/effeg14/eg11/eg38/effebfafffffaffag20/bffebg10/bg29/efffffbfffffebfbfffbfff",
  "ffffeffeffag27/bffffbbffffffffbfbg44/bfffbg13/bbfffffbfbg20/bffbbffffffffbfbg14/bg588/",
  "eg25/bg17/bfffffffffeg17/efafffffffffeg63/bg25/bg15/bbfffffbg30/bg16/bbg11/bg16/bbg735",
  "/baffbg14/bffbg13/bg13/eg16/aafbfbfbfbfffaffffbbg16/bg16/bafffffeeffffeffeffefffffeffe",
  "g14/effeg59/eg17/eg20/efffffeg149/effbbfaffbbfeg23/eg16/bbg23/affbg18/bffffbfffffbbfbf",
  "fbfbg11/bafffbfbffbbg56/bffffbg17/bffffffbg22/bbg11/bg25/bffbffbfffafag17/eg17/bffbbg4",
  "7/eg39/"]

/-- Packed bitset 71 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask71 : Nat := sunMask% [
  "fffffffbg35/bg11/bg76/bffffffbfffbffffefffffffeeffeg17/efffeg33/efffffffffeg211/bffffb",
  "fag29/bg17/bfffffeg11/bg17/bfffbg18/bg22/bffffffbefffbg19/eg64/bg53/bg23/eeg10/ebg11/b",
  "g11/eg16/bfffffeg42/bfffffeg11/eg30/effbfbg48/effbbfffffffeffbg12/bg65/eg21/bffeffffeg",
  "15/bg35/bg14/eg178/eeffffffefffffffffeg23/eg11/bfffffeg23/ag17/eg24/effeg77/eg11/eg41/",
  "abg34/ebg10/ag12/bg16/ag11/ebfffffbg41/bg79/bg53/bfffffbg178/efffefffffffefffffeg21/eg",
  "19/efffeg345/eg29/eg13/afffffffffefbg17/afffffffffeg13/bg187/bffffbg52/bbg22/bffffffbg",
  "10/bbffffffbfffbg747/efeffefffffeffeg45/eg29/efeg55/bbg72/efefbg29/bbffffbg12/bg16/bbf",
  "fffeg18/eg10/efffffeffffffbg23/bg35/bffffbg11/bbfffffbg10/bbfffffbg16/eg17/eg12/bg17/b",
  "g34/eg33/bffbffbfeeg16/eeffefffffffefffffffffbbfbg11/effeg73/"]

/-- Packed bitset 72 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask72 : Nat := sunMask% [
  "ffffffbfbg29/bffbg12/bfbg27/bfbg20/bg14/bfffffffffbfffffffbffbffffafffffffafbfag17/eff",
  "fbffbg30/eg10/bffffffffbfffbg13/bfabffffbfffbfffffffffbfffffffbfbbg84/bg10/bbg10/bg24/",
  "bg17/bffffbg71/bg29/bffffffbg22/bg11/bg29/bg14/bg26/bg26/affbffffffffeg27/bg35/eg11/bg",
  "29/bfffffeg29/eg29/efffffefeg15/efffffffaffbffbg27/eg19/bffbffffffffeffbfffffbffffffeg",
  "31/bfffefeg27/eg19/afffffffffeg15/bfffbg17/bfbfffffffffafbg177/eg15/efffffffeg33/eg17/",
  "eg13/efffffefffefffffffefffffffffeg27/eg65/eg11/eg11/eg41/ag35/ebg10/bg17/eg11/ebg10/e",
  "bg16/eg11/bg18/bg14/bg65/bfffffbfffffbg29/bg17/bg177/efffefffffffeg47/efffeg17/eg371/b",
  "fffffffffeg19/afffffffffeg199/bfbfbffbg32/bfffffffffbg31/bfbg17/bbffbfbbbg325/efffffeg",
  "47/eg41/efffffeg11/eg33/bg25/bg15/bfbg49/bfffbfbfbfffbg13/bfffffffbg15/bfffbg63/bfbfbf",
  "bfbfffbfffffbg33/bg15/eg11/eg77/eg17/eg37/bg73/efefbg21/efffffffbfffffbfefeg139/ag11/b",
  "g19/bg47/bg53/bg11/bg25/bfffffbfffefeg25/efffffffffbfbfbg13/eg33/eg39/"]

/-- Packed bitset 73 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask73 : Nat := sunMask% [
  "ffbffffbbffbdfffdg13/dffffdfbbff9ffbffffbffd9dfffdg11/dfdfffddg12/dfffffdfffddffbff9fb",
  "bfddffffffffbfffffffffdfffdffffffffeffabffffffeebfag13/ebffabfebffbg14/bffffag10/effff",
  "ffafffbffffffffbfffeffffbfffffffeffefeaffafffbfffeaffafffffbbg19/eg17/bfff9ffffffeg18/",
  "afff9fefffdfffffffafffdeg10/bg11/bfefffffag10/eaffffeffffbffffffefefffeafffbeeg23/aaff",
  "beffffffbfffbfffffffafffbfeefffeffffffaafffefeg10/abfffffeffffbbffbfeffffffbg28/eg26/a",
  "9fefffbfffffdffffffffbg19/ddfeafa9g16/dfffafabfeff89fffffdffefeffeafag13/eeg10/cg18/af",
  "ffffaffffeg11/dffffffafffffeffffeffffffafffffbffffeg23/dg12/bffffcg17/eeefefeeefeg13/e",
  "ffffffbafefffbffffbg20/efefeffffabg11/bfffeeffffffafaffaffefebffefefafaffaefbffeg10/ef",
  "fffbffbffbfeag20/bffffffefbg16/ebffbfeefffefefffffffffefafffffbfffeeg12/bffbffffffefaf",
  "ffeeag159/efeg27/ceffeffeefffcg18/eeffffeefffcg11/efffffcfffefffffffffefefffefefceffef",
  "ffffefeeefefceg11/eefefffefffdfefcg13/dffffdffffddfffffdg10/dfffeffddeeffddfffcdfeefed",
  "dfefdfdfffcg11/edfffffdffffdg13/deffdg11/bffaffaffeff8g20/aeffbg10/bdffffdffefffffeefe",
  "dffffddffffebfbffbfffefcbfbffd9ffeffdffefcdfaffcdffffbffbefbg15/bffbfbbffbffbg32/dfbg1",
  "5/dg13/bfff9ffbg22/bfffbffffffffbffffbbg165/eeffeg19/efffebfabfebefbffffffffbffbffffbf",
  "ffffeffefefffeffbffebebffffefffefeaffffffffefffffefeag21/bg301/eefeg20/eff9ffeg14/9g27",
  "/efafffffdfffeg29/efbfffffbffeg12/bfffffffffdfffdg21/bfffffbffffbffdfdfbfdffbffffdffff",
  "fdfffdg11/dfffbg19/dfffffffffbffffbbg308/bffffffdeg16/defffffeg15/9g11/dfefffddffffdg1",
  "2/dffffbg11/bfffffdg19/eg166/ceafcg20/aafffdfbffffbffffffbfdffeefffffffffdg17/efbfffeb",
  "ffcfffffaffabfafcfff8fefffefffffffceff9g19/efffcg14/aff8fffffcg20/eeg11/efcffaafafdbbf",
  "9fcfaffffbbfffdfbfbffffffffbffcfffffffeeafag14/effefeeffeffeffcg13/ceffcdg16/dddffffff",
  "efffddffffdg12/cfffffffffeg17/efcfffddg12/dg18/bbg33/dfbffdfbffffdfffdfffffffdfffddfff",
  "ffdfbafeffbag13/cfdffffbffffffdbfffdffafefffffeg13/eeffbfeaffbbfeff9g20/eg11/bffbfdfff",
  "dffeffffdfffdddfffdffaffb9g12/eafffbdfffb9ffff99fbffbfefffffffffbffeffbbffffffffbg32/d",
  "fbbg17/bffffbfffdfffffdfffffdfbfffdfbbfffffbg11/bffdfbbffffffffdffbffffbg20/bffbbfffff",
  "af8g25/cffffffbffbfdfbfdffefffffeefcfcfeg15/efafefffffffdfafeg19/eeafafdfff9fffffff"]

/-- Packed bitset 74 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask74 : Nat := sunMask% [
  "g37/bbffbffbffffbfffbg68/bg22/effeffffffffeffeg17/effeg41/eg29/effefffffeg38/eg17/bfff",
  "bg25/bfffbg29/bg13/efffffag21/bg19/eg35/bg11/bg17/ag17/bg11/bfffffeg69/bg70/bbg31/eg35",
  "/bg23/bg17/ag78/efeg21/afefffbg29/eg17/bg11/efafffffefffffefffffag81/bg11/eg11/bfffffb",
  "g17/bg11/ag196/efffffeeg65/efffffeffffeg17/eg11/eg12/efeg59/effeffefffefffffffeg11/eg4",
  "1/bg11/ag21/eg13/bg29/ebffffbfffefebfbfffbffeg10/bffffffffbg33/bg64/bfffbg29/bffffffff",
  "bg628/effbg17/bg27/efafffffffffeg29/efbg57/bfffffbg11/bffffbg30/bg29/bg757/eg17/ag39/e",
  "feffeefafffbfbfffafffffbg49/eg11/eg17/eg59/eg17/eg176/effbg32/eg41/effbbg17/bffffbffff",
  "fbbffffbg14/efffbg62/bffffbg17/bffffffbg22/bbg11/bg25/bfffffffffafag32/bffbfffbg17/eg2",
  "9/eg39/"]

/-- Packed bitset 75 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask75 : Nat := sunMask% [
  "g12/dfffdg21/bff9g10/d9dfffdg13/dfffddg12/dfffffdfffddffbg17/bfffffffffdfffdg11/afffff",
  "ffffbfbg13/efffebffbffbg30/eg19/bg25/ag17/bbg41/bg29/9g71/bg44/ag59/bfffffeg17/bg55/bg",
  "41/dg23/dg225/efeg29/efefeg29/efffffffffefffefefffeg19/eg67/efffeg49/eg199/efffeg23/ef",
  "ffffeg25/efffffffffefeg11/eg37/dfffdg23/ddfffffdg10/dg18/dffefffffefffdg41/dfffdg11/bg",
  "11/9g35/bdffffdfffffffffefefffffddffffefffffbfffffcbfffffdffeg14/dffffbg33/bg50/dg17/d",
  "g38/bg200/bffbfebeg13/bg15/efffefffffefefffffefffeg19/eg22/bg328/bg17/bg27/efeg39/efbg",
  "57/bg15/dfbg15/dg19/bg29/bg386/dg222/dg25/bfffdg29/dg17/efbfffffffefffffafffffffdfffbf",
  "efffefffffffefff9g23/dg17/bg39/efefffffffdfbfdfcfbfffffbfffdg57/dg17/eg17/dg31/effffff",
  "fffeg19/cffffdg12/dg376/dfffffdffbg32/dffbg25/bfffffffffbf9g39/bfdfffffffffefefffeg17/",
  "ag11/bfeg29/9fffffff"]

/-- Packed bitset 76 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask76 : Nat := sunMask% [
  "g148/eg29/eg37/eg23/eg17/efffeg169/efffffeg35/eg25/efffeg11/efeg17/eg183/eg41/eg29/eg1",
  "7/eg41/eg17/eg23/efffffffeg33/eg23/efffffffefffffffffefffffeg23/eg41/eg25/efffeg13/eg3",
  "3/efeg165/eg29/efffffffefffeg25/efffeg11/efffffeg13/efffffffffeg17/eg19/eg59/eg11/efeg",
  "11/eg11/eg105/efeg11/efffffffffefefffffffffeg13/eg343/efffefffffffeg29/efffefffffffeff",
  "fffefffeg419/efffffffffeg1093/eg59/eg129/efeg17/eg21/efeg375/efeg33/eg39/"]

/-- Packed bitset 77 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask77 : Nat := sunMask% [
  "g12/dfffdg37/dfffdg31/dg41/dg15/eg29/eg83/efffffffefffeg78/dg66/eg13/eg65/eg35/eg183/e",
  "g41/eg47/eg41/eg49/eg65/efffffffffefffffefefffffeg15/eg67/eg51/efeg199/efffeg23/efffff",
  "eg25/efffffffffefeg11/efffffefffefeg17/efffffffdfffdg24/dfffffdg10/dfffeffdffeg11/efed",
  "dfffdfdfffcg37/dg27/dg36/dg14/eg13/eg11/cfffffddffeg13/ddffffffffeg343/efeg41/efffffef",
  "ffeg389/dg27/efefffffdg33/eg37/dg37/dfffdg385/dg40/dg246/dg101/dfffdg13/dg27/dg67/dfff",
  "dfdg11/dg75/eg49/efffffffffeg19/eg71/dg11/dfffdg21/efeg17/dfdg11/dfffffffefefffffeg240",
  "/dg35/dg40/dg51/eg23/eg11/eg23/efeg13/"]

/-- Packed bitset 78 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask78 : Nat := sunMask% [
  "bfeffffaeffffeeg22/bfffbfaffffffefffbg24/beg22/aefffffffffbaefffbg11/bffffffbfffbeeffe",
  "bffffffaeefeg14/efffffeeffffeg28/efffffffffebffffffbfefebaffffbfffffffeefefbg17/ag10/b",
  "g12/baffag25/efffffefefabfffffffeeffffeefefffffffffefffbfffbffffffbbffffbfaefabg10/bg1",
  "3/bffffffeefbfbfefffbafffbfaeg28/affffffeg10/aeffbfeeg10/bfffbg13/aeffbfeeg11/efffbbg1",
  "7/bfffbfffffffefffbg19/efffffefffbfeg17/eeg20/bg25/eeg28/eeffbg31/efffffbffffeaffffeff",
  "fffbffffffefffffeg15/bbfffffaffffffefffffbfffbfeg10/bbg10/affffffag10/eeffffeeeg22/bef",
  "fbfaffffefeg17/efffeg17/afeffbaeeffffaeffbfeefffabffffbbg22/efefffffffffefeg16/eg10/ee",
  "ffffffefbffffffffeeffffeefffefffffffefbfffffbg19/eg15/bg14/effbfbffffbfeefffffefag20/e",
  "efabfaffffffffebffffffffeffffeg11/befabbfffbfbffffbg12/eeefefaeefag25/bg13/eg15/eeffff",
  "feefffffffffefeg21/eg11/bfffffafffffaeeffffeefffffefffag17/eg24/effeg26/eg17/efffffeg1",
  "4/eg11/effffffffeffeg32/effefffffabg34/bbg10/bg11/bbffffeg11/abg10/ebg10/efffffeg11/bg",
  "18/bfffffffbg95/bg35/bg148/efffefffffffeg17/eg11/eg27/eg19/efffefefffefffffffefffeg29/",
  "eg145/bg113/bg17/bg25/eg23/eg11/efafffffffffeg19/afffffffffefefffffffffefag17/bg15/efe",
  "g145/bfffbbbffffbffffbg37/bg33/bfbffffbg10/bbffffffbg27/bg149/efffffffffefeg21/eg23/eg",
  "29/efeg45/efefffffffffefffffeg35/eg11/eg47/eg45/bg41/bfffffffffbg19/bg21/bfffffffbfffb",
  "g13/bg17/bbffbfbfffbg20/bffbg38/bffffbfffbfbg24/bg16/bg12/eefeffefffffeefeg20/effeffef",
  "fffffeg10/eefffffefeg26/eg11/eefefffffeg25/efeg81/bfffbfbfffffabffefffffefffffffbbffff",
  "bbffbfffffffag17/bbg53/bg17/bffffbg30/bffffbbg10/bffffffbfffffeefffafeffffeg16/effffff",
  "bg10/efefffbffffffag10/effffffbffffbfffffafeg15/eeefffafeffffbg17/eefffbfffbffaffbfeef",
  "feg13/eeg10/eeg10/bffffffefffffeg28/aafffbfag35/effef"]

/-- Packed bitset 79 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask79 : Nat := sunMask% [
  "ffffffffeg95/eg51/efffeg21/eg33/efffffffffeg13/eg13/efeg19/eg157/eg59/eg35/efffffeg101",
  "/eg47/eg29/eg45/efffffeg41/eg41/eg49/eg53/efffffefffffeg41/eg39/eg29/eg35/eg209/efffff",
  "ffefffffffffeg23/eg17/efffffffeg11/efffeg17/eg27/eg77/eg11/eg41/eg77/eg11/eg17/eg349/e",
  "g11/eg27/eg23/efefffefffffffeg361/eg13/efffffffffeg19/efffffffffeg47/eg439/eg11/eg561/",
  "efeg11/eg45/efffffffeg41/efffffeg121/efffefffffeg211/eg17/eg65/eg41/eg29/eg101/"]

/-- Packed bitset 80 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask80 : Nat := sunMask% [
  "g148/eg67/eg23/eg15/eg19/eg157/eg95/efffffeg225/eg47/eg41/eg17/eg31/eg33/eg23/efefffff",
  "efffffffffeg29/efeg39/eg19/efffffffffeg35/eg209/efffffffeg33/eg17/eg13/efffffefffeg17/",
  "eg93/eg11/eg11/eg41/eg65/eg11/eg11/eg17/eg349/eg11/eg47/efffffefffefffffffefffeg357/eg",
  "13/efffffffffeg19/efffffffffeg47/eg587/eg53/eg47/eg325/eg35/eg29/eg41/eg131/efffffeg21",
  "1/eg41/eg35/efffffeg71/eg53/eg47/"]

/-- Packed bitset 81 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask81 : Nat := sunMask% [
  "fffffffeeg34/eg60/eg10/eg28/eg36/eeffffeg38/eg13/eg12/eefeg19/eg59/efefeffffffffeeffff",
  "effefffffffffeg22/eefeg32/eefffffeffffeg35/eg17/eeffffeg29/eeffffeeg46/eg23/eg29/eeg47",
  "/eg28/eeg51/eg41/eg60/eg30/effffeffffffeg41/effffeeffffeeffffeeg33/efeg28/eg11/effffff",
  "eg10/efffffeg40/eg30/eg178/eeffffffefffffffffefeg39/efffffeeeffffeffffffefffeg17/eg54/",
  "eg59/eg35/effffffffeg77/eg11/eg17/eg319/eg29/eg39/eg25/efffefffffffefffeg357/eg13/efff",
  "ffffffeg19/eg11/efffffffffefeg33/efeg437/eg572/eefeg32/effefffffffffeg10/effffffffeg26",
  "/eg11/effefffffeg121/efffefffffeg25/eg216/eg89/eg22/eeg11/eg17/efffffeg76/"]

/-- Packed bitset 82 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask82 : Nat := sunMask% [
  "g144/eg95/eg35/eg53/eg19/eg17/eg23/efeg33/efffffeg65/eg29/efffffeg225/eg47/eg91/eg29/e",
  "g23/eg11/eg39/efeg39/eg19/efffffeg249/efffffffefffffffffeg41/efffffefffffffefffffffffe",
  "g17/eg105/eg11/eg41/eg77/eg11/eg367/eg11/eg47/eg379/eg13/efffffffffeg19/eg57/eg439/eg3",
  "3/eg23/eg29/eg59/eg53/eg831/eg17/eg43/eg47/eg147/"]

/-- Packed bitset 83 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask83 : Nat := sunMask% [
  "g240/eg35/eg51/efeg19/eg17/eg23/efeg21/eg11/efffefefffeg35/eg25/eg27/efefffffeg183/eff",
  "fffffeg29/efffeg19/efffffeg11/efffffffffefeg39/efffffffefffffffffeg23/efffffffeg57/efe",
  "fffffefffffffffeg29/eg61/efffffeg59/eg189/efffffffefffefffffffffefffffffffefffffeg21/e",
  "fffefefffffffefefffffffefffefffffffffefffeg13/efefffeg59/eg11/efeg11/eg11/eg33/effffff",
  "feg63/efeg11/efffffffffefefffffffffefeg11/efffffffffeg161/efffffeg29/eg23/efffffeg11/e",
  "g17/eg41/eg33/eg11/eg47/eg379/eg13/efffffffffeg19/eg57/eg435/efffeg25/efffffffeg13/eff",
  "fffffffefffffffeg21/eg535/eg17/eg23/eg129/eg209/efffefeg21/eg37/eg23/eg21/eg25/eg65/ef",
  "ffffefeg21/efefffffffffeg23/eg11/efff"]

/-- Packed bitset 84 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask84 : Nat := sunMask% [
  "g240/eg35/eg157/eg65/eg35/eg221/efffeg25/eg11/efffffffffefeg39/efffffffefffffffffeg23/",
  "efffffffeg57/efffffffefffffffffeg29/eg61/efffffeg249/efffffffefffeg19/eg27/eg13/efffff",
  "ffffeg17/eg93/eg11/eg11/eg105/eg13/efffffffffefefffffffffeg13/eg343/eg11/eg47/eg379/eg",
  "43/eg57/eg1445/efffffeg83/eg47/eg71/eg35/eg35/efff"]

/-- Packed bitset 85 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask85 : Nat := sunMask% [
  "g240/eg35/eg51/eg21/eg43/eg21/eg17/eg65/eg219/efffffffeg33/eg19/efffffeg11/efffffffffe",
  "feg39/eg17/eg89/efffffffefffffffffeg29/eg61/efffffeg59/eg189/eg11/eg19/efffffeg21/efff",
  "efffffffffefefffffffefffefffffffffefffeg13/efefffeg59/eg11/efeg11/eg11/eg105/eg13/efff",
  "ffffffefefffffffffeg13/efffffffffeg161/efffffeg53/efffffeg11/eg93/eg11/eg47/eg423/eg12",
  "93/eg209/eg65/eg23/eg119/eg35/eg23/eg15/"]

/-- Packed bitset 86 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask86 : Nat := sunMask% [
  "g240/eg35/eg73/eg17/eg23/efeg33/efffffeg65/eg35/eg225/eg47/eg59/eg89/efffffffeffffffff",
  "feg29/eg61/efffffeg249/eg11/eg19/eg27/efffffefffffffefffffffffeg17/eg15/eg89/eg11/eg41",
  "/eg63/eg13/efffffffffefefffffffffefeg355/eg11/eg47/eg393/efffffffffeg19/eg57/eg439/eg8",
  "7/eg921/efeg21/eg61/eg21/eg25/eg147/"]

/-- Packed bitset 87 in the quad geo8r02pos z certificate. -/
noncomputable def certificateQuadGeo8R02PosZMask87 : Nat := sunMask% [
  "g240/eg35/eg51/eg21/eg41/eg23/eg17/eg65/eg219/eg41/eg19/eg27/efeg57/eg89/efffffffeffff",
  "fffffeg29/eg61/efffffeg59/eg189/eg11/eg47/eg13/efffffffffeg17/eg15/eg77/eg11/eg117/eg1",
  "3/efffffffffefefffffffffeg13/eg171/efffffeg53/efffffeg11/eg93/eg11/eg47/eg423/eg523/eg",
  "979/efffefeg21/eg61/eg21/eg173/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R02PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R02PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R02PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R02PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R02PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R02PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R02PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R02PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R02PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R02PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R02PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R02PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R02PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo8R02PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo8R02PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo8R02PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo8R02PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo8R02PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo8R02PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo8R02PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo8R02PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo8R02PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo8R02PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo8R02PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo8R02PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo8R02PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo8R02PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo8R02PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo8R02PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo8R02PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo8R02PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo8R02PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo8R02PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo8R02PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo8R02PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo8R02PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo8R02PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo8R02PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo8R02PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo8R02PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo8R02PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo8R02PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo8R02PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo8R02PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo8R02PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo8R02PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo8R02PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo8R02PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo8R02PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo8R02PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo8R02PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo8R02PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R02PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R02PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo8R02PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo8R02PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo8R02PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo8R02PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo8R02PosZMask58
private noncomputable def m57 : Nat := certificateQuadGeo8R02PosZMask59
private noncomputable def m58 : Nat := certificateQuadGeo8R02PosZMask60
private noncomputable def m59 : Nat := certificateQuadGeo8R02PosZMask61
private noncomputable def m60 : Nat := certificateQuadGeo8R02PosZMask62
private noncomputable def m61 : Nat := certificateQuadGeo8R02PosZMask63
private noncomputable def m62 : Nat := certificateQuadGeo8R02PosZMask64
private noncomputable def m63 : Nat := certificateQuadGeo8R02PosZMask65
private noncomputable def m64 : Nat := certificateQuadGeo8R02PosZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo8R02PosZMask67
private noncomputable def m65 : Nat := certificateQuadGeo8R02PosZMask68
private noncomputable def m66 : Nat := certificateQuadGeo8R02PosZMask69
private noncomputable def m67 : Nat := certificateQuadGeo8R02PosZMask70
private noncomputable def m68 : Nat := certificateQuadGeo8R02PosZMask71
private noncomputable def m69 : Nat := certificateQuadGeo8R02PosZMask72
private noncomputable def m70 : Nat := certificateQuadGeo8R02PosZMask73
private noncomputable def m71 : Nat := certificateQuadGeo8R02PosZMask74
private noncomputable def m72 : Nat := certificateQuadGeo8R02PosZMask75
private noncomputable def m73 : Nat := certificateQuadGeo8R02PosZMask76
private noncomputable def m74 : Nat := certificateQuadGeo8R02PosZMask77
private noncomputable def m75 : Nat := certificateQuadGeo8R02PosZMask78
private noncomputable def m76 : Nat := certificateQuadGeo8R02PosZMask79
private noncomputable def m77 : Nat := certificateQuadGeo8R02PosZMask80
private noncomputable def m78 : Nat := certificateQuadGeo8R02PosZMask81
private noncomputable def m79 : Nat := certificateQuadGeo8R02PosZMask82
private noncomputable def m80 : Nat := certificateQuadGeo8R02PosZMask83
private noncomputable def m81 : Nat := certificateQuadGeo8R02PosZMask84
private noncomputable def m82 : Nat := certificateQuadGeo8R02PosZMask85
private noncomputable def m83 : Nat := certificateQuadGeo8R02PosZMask86
private noncomputable def m84 : Nat := certificateQuadGeo8R02PosZMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [48107, 35, 315669, 100643, 93932, 78788, 10003, 26628, 66781, 93981, 94129, 205400, 43589,
    208157, 104191, 48883, 242107, 10088, 270368, 94400, 38808, 114834, 34656, 267995, 220107,
    227, 94353, 94454, 161313, 106965, 79044, 486, 27206, 38849, 94349, 69921, 340024, 108735,
    10411, 107829, 10475, 355, 115473, 311045, 104547, 109418, 139943, 210739, 233561, 115728,
    11195, 104155, 298961, 228027, 10888, 64712, 39581, 109256, 249574, 39017, 221356, 115574,
    64595, 52742, 61618, 66385, 107259, 108828, 53617, 287375, 259579, 11570, 311029, 311429,
    268054, 42640, 125632, 1817, 39504, 39126, 28544, 160800, 284660, 293943, 95121, 158252,
    80393, 189545, 28125, 260907, 163890, 272043, 112569, 79681, 299060, 150958, 300358, 310441,
    79941, 12025, 63706, 205839, 266647, 95678, 199714, 66479, 158207, 70780, 163794, 35128,
    272419, 29299, 129908, 12269, 11126, 1264, 136446, 161504, 95622, 1198, 71031, 167019, 53979,
    61813, 70998, 105261, 286170, 220406, 54203, 30887, 261169, 82975, 50071, 167003, 101570,
    158903, 193926, 205901, 116618, 299155, 209004, 147270, 63331, 243140, 1897, 294145, 62138,
    169847, 200074, 169886, 13540, 193550, 101198, 187436, 12428, 109701, 308983, 270911, 2256,
    359709, 210991, 217953, 300083, 13159, 54515, 49778, 54933, 206558, 169805, 152217, 104738,
    268233, 101069, 280363, 101129, 116639, 126974, 189956, 124959, 208852, 209040, 148769,
    180582, 12774, 321432, 71803, 169194, 161932, 158562, 151461, 35630, 13194, 14185, 110032,
    181280, 66540, 39787, 322582, 304075, 73144, 13384, 209609, 130537, 95944, 29893, 153117,
    131679, 82564, 365455, 65366, 3070, 16677, 188348, 131903, 180978, 162197, 102189, 16757,
    56370, 73582, 278179, 16828, 223048, 15277, 73738, 55145, 295026, 74545, 31438, 190179,
    139506, 117081, 385079, 170972, 201739, 17111, 201344, 304346, 55919, 4809, 144120, 280534,
    5589, 295070, 132196, 334340, 164357, 132230, 69080, 369332, 189607, 16447, 200324, 81473,
    158645, 56298, 104955, 217820, 256090, 178961, 170241, 15054, 152284, 282556, 178271, 389138,
    239689, 124717, 159234, 389394, 84556, 72363, 299274, 15157, 228386, 226629, 273678, 65450,
    312696, 83511, 304792, 292947, 255419, 304492, 254718, 72506, 311169, 310231, 68699, 111652,
    5446, 153284, 291027, 50950, 15364, 322794, 197682, 206648, 309108, 181037, 4651, 171193,
    35738, 273467, 369346, 110219, 334858, 365461, 311661, 272955, 131113, 187620, 161023, 190236,
    56053, 152729, 171212, 15703, 31606, 261765, 105172, 84127, 294381, 18150, 139196, 250606,
    131517, 97191, 220872, 5241, 262273, 243375, 153597, 360442, 130452, 139045, 83054, 286209,
    164243, 153165, 261965, 170797, 153191, 360492, 113165, 226921, 223438, 107477, 131982,
    259264, 4449, 16918, 112819, 65552, 110177, 4559, 136877, 344170, 162322, 187516, 162365,
    113499, 211043, 14683, 131449, 363971, 132780, 5125, 16293, 194340, 278249, 168678, 152118,
    334612, 317881, 137711, 190634, 273779, 365564, 190657, 319570, 295224, 262509, 171421,
    295274, 295281, 311222, 362396, 305172, 113735, 98557, 362434, 32098, 248657, 392247, 325835,
    392263, 126485, 392276, 133095, 125326, 133118, 196817, 139207, 295415, 353889, 182104, 18646,
    268905, 65825, 369070, 365609, 182154, 365679, 293100, 365688, 368372, 365727, 255087, 213393,
    311295, 65842, 344466, 309469, 191088, 63855, 213526, 19418, 367486, 360325, 305529, 137967,
    334687, 209907, 194568, 19678, 213610, 388359, 219028, 98835, 365827, 256603, 115268, 365868,
    392296, 333942, 354995, 230832, 191477, 87658]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [365900, 296171, 287568, 20502, 324125, 368501, 173449, 316828, 306858, 317317, 318475, 120462,
    363274, 306949, 392305, 106573, 370930, 392332, 90228, 297133, 392342, 173795, 297218, 359829,
    8644, 297250, 312086, 370966, 392355, 99585, 363346, 194912, 392382, 366207, 358659, 392398,
    373031, 76833, 367992, 318542, 238419, 8886, 386572, 366243, 286449, 286475, 343610, 366271,
    155882, 366281, 192915, 384603, 60012, 366300, 314182, 366307, 314236, 307294, 211331, 347636,
    90760, 60089, 365288, 392411, 215833, 307386, 68052, 264803, 77107, 60557, 108221, 24290,
    121572, 265044, 361580, 307758, 373262, 216232, 392417, 361545, 392434, 392450, 384242,
    259552, 185025, 148392, 134142, 392468, 383238, 134208, 91842, 134290, 286570, 238585, 353438,
    276932, 254243, 392484, 225813, 92102, 92157, 342675, 77952, 92183, 354149, 281311, 374095,
    392509, 247587, 280235, 25071, 314496, 368175, 298072, 259962, 371047, 342783, 257964, 78211,
    392526, 92463, 392535, 122169, 228903, 219919, 269747, 60786, 366588, 33853, 366617, 33897,
    135032, 232932, 366675, 345917, 246855, 392551, 126863, 366761, 277334, 216975, 366794, 92866,
    370437, 290716, 298334, 269828, 366844, 392574, 233109, 366873, 258222, 239108, 107752,
    157233, 135428, 93016, 351608, 366934, 93098, 162969, 52361]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 267835, 114800, 260653, 52555, 124464, 293743, 69629, 105, 45163, 199, 78803, 63129, 188,
    34644, 66902, 310419, 115380, 10212, 109197, 48228, 282302, 195236, 10230, 315970, 42540,
    37654, 1037, 66374, 147108, 34560, 34690, 45305, 125509, 27194, 254641, 357204, 310697, 48502,
    53642, 248, 68234, 100752, 139921, 303814, 247977, 78961, 45775, 52613, 34471, 27788, 217531,
    95088, 157949, 129693, 53422, 285636, 293187, 311070, 12102, 499, 235276, 39361, 247819,
    185736, 180242, 11597, 301782, 264, 104298, 39495, 45362, 70686, 12219, 254480, 63743, 198295,
    194020, 115757, 35027, 150788, 103512, 70836, 150892, 39632, 185753, 161375, 27965, 136519,
    189314, 112606, 112612, 101686, 308911, 268112, 285502, 320450, 140239, 255636, 223594, 81360,
    329636, 228362, 97719, 188498, 130936, 201253, 117026, 63462, 112131, 108358, 104425, 196015,
    368551, 1396, 261044, 28368, 196119, 12010, 49644, 79629, 70594, 158260, 39143, 299127, 39662,
    3723, 80904, 149038, 325681, 369131, 80929, 193939, 200026, 13527, 147284, 180530, 12695,
    228175, 303913, 253728, 103568, 286932, 139376, 301881, 178127, 71299, 48969, 159091, 46826,
    189336, 17760, 166267, 209510, 112352, 13144, 40077, 109712, 107940, 71912, 212477, 262324,
    84434, 53027, 31179, 162122, 127442, 178130, 84517, 282536, 15056, 302349, 14401, 136801,
    181648, 101984, 261997, 196550, 304334, 304768, 236846, 84737, 41045, 53109, 29034, 54629,
    164640, 273170, 41100, 105647, 4624, 167181, 73928, 108436, 209286, 152664, 304565, 313035,
    268449, 144606, 98465, 212924, 368349, 230117, 86104, 262546, 341235, 118254, 190868, 118309,
    194486, 5736, 312069, 392584, 368404, 295731, 310682, 213568, 202236, 247465, 314090, 322282,
    8858, 392593, 162697, 276209, 195014]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [93899, 16, 43855, 10271, 42621, 303788, 38819, 45357, 199474, 124454, 151023, 193461, 291505,
    61722, 61734, 48946, 331692, 304124, 80673, 239754, 210969, 54773, 169866, 286913, 107211,
    177404, 131828, 3528]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [100633, 42621, 129716, 10271, 94127, 111549, 310124, 128481, 128537, 45357, 199474, 193461,
    124454, 2280, 189309, 151023, 157982, 103543, 331692, 304124, 80673, 286913, 26648, 48219,
    1119, 291505, 107956, 48946, 28571, 288068, 239754, 210969, 169866, 142862, 177404, 196443,
    152263, 341089, 97783, 131828, 96808, 368306, 368323, 351758, 123970, 362633, 56897, 232061,
    203801]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [93899, 16, 10271, 42621, 111549, 45357, 123061, 38819, 124454, 193350, 317038, 151023, 331692,
    31506, 3528, 61734, 48946, 304152, 169866, 96808, 131929, 222993, 105109, 179598, 171816]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [93899, 100633, 94127, 123061, 111549, 34766, 136256, 28291, 34346, 310124, 199474, 53399,
    317006, 279583, 151023, 48946, 142862, 189309, 331692, 12953, 177404, 95964, 82559, 96808,
    222993, 209653, 392612, 362633, 171816, 203801]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 267835, 260653, 38763, 34346, 100633, 50, 69629, 26648, 66902, 220089, 45163, 157744,
    310124, 34400, 63129, 105, 199, 293743, 124464, 195236, 48219, 310419, 260737, 109197, 37652,
    129716, 499, 94127, 111549, 68234, 34471, 52613, 78961, 972, 107168, 222010, 157982, 27788,
    39361, 161393, 45305, 301782, 243538, 100752, 95092, 303814, 317006, 357204, 247977, 248,
    185736, 128481, 279278, 151023, 180242, 199474, 104298, 160790, 287235, 70836, 103512, 61722,
    115716, 103543, 331692, 200026, 198295, 12122, 150788, 368551, 189309, 28512, 70788, 1398,
    1119, 79629, 45391, 169597, 79956, 311100, 44105, 268140, 27965, 12100, 304124, 293226,
    147284, 12695, 97399, 303913, 268112, 200911, 178127, 82935, 81360, 329636, 71361, 13144,
    71912, 97719, 188498, 309085, 164640, 273231, 63462, 35056, 196121, 199753, 95636, 28703,
    124616, 266676, 80904, 357758, 80929, 288068, 392634, 210969, 101686, 269662, 103568, 312180,
    2796, 367341, 325266, 177404, 112352, 304246, 163402, 31114, 84444, 53027, 162148, 178134,
    181648, 101984, 82559, 196550, 304334, 16648, 96808, 73498, 335601, 304469, 193745, 236715,
    29034, 105647, 372527, 309145, 55974, 110244, 67559, 102224, 268449, 152847, 368323, 171361,
    98465, 375320, 212924, 368349, 86150, 123970, 118254, 44396, 343503, 392648, 362633, 244646,
    255104, 360775, 316483, 367885, 165915, 316511, 90438, 192657, 8858, 162697, 195014, 307334,
    203656, 264679, 392670, 9354, 203801, 297407]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [52555, 235276, 69002, 45775, 293187, 39495, 188, 217531, 247819, 11597, 300179, 220129, 34560,
    53642, 254641, 193461, 128537, 2280, 369469, 63743, 189336, 217666, 196443, 131828, 12273,
    28368, 107956, 80238, 158292, 11532, 161375, 311070, 325681, 369131, 375256, 239754, 199832,
    169866, 320450, 301881, 167042, 304239, 17760, 209510, 81431, 152263, 162122, 127442, 304407,
    53109, 54629, 105111, 152664, 197511, 179610, 138829, 351758, 118293, 5736, 65812, 256190,
    314090, 59398, 369489]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [34684, 26853, 288018, 45775, 293187, 49278, 217531, 315690, 220129, 49676, 100845, 254641,
    300179, 100697, 178925, 115760, 248849, 1159, 193461, 369131, 3788, 375256, 189336, 217666,
    10230, 53422, 42587, 95325, 12273, 49568, 2280, 80238, 35248, 158292, 36016, 1744, 270567,
    63735, 239754, 169866, 36188, 167042, 304239, 17760, 340648, 2252, 44200, 81431, 152263,
    127442, 304407, 29965, 117662, 126132, 209624, 4700, 152664, 151985, 327383, 288461, 369383,
    283941, 249184, 328745]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [93899, 123061, 235276, 28291, 288018, 52555, 39495, 45775, 157949, 293187, 217531, 147108,
    34644, 34560, 112149, 369469, 279583, 311070, 108358, 2280, 28368, 11064, 161375, 270567,
    36095, 369131, 63735, 286911, 199832, 320450, 159091, 189336, 209510, 44200, 83060, 162122,
    127442, 277989, 279345, 117662, 222993, 5406, 152664, 118293, 5736, 65812, 369489, 392687,
    379831]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [93899, 94837, 28291, 288018, 49278, 315690, 157945, 45775, 369469, 34560, 112149, 128537,
    248849, 28368, 80238, 3788, 42587, 95325, 49568, 2280, 150861, 80361, 1159, 270567, 217928,
    96213, 286911, 44200, 217666, 83060, 152263, 29965, 277989, 117662, 5406, 346545, 197511,
    213034, 369391, 5736, 65812, 288674, 283941, 369489, 215738, 328745, 9301, 379831]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [93899, 26617, 52555, 69629, 34346, 45163, 48219, 10207, 10212, 34644, 268008, 34560, 196404,
    195236, 94175, 111549, 100660, 68234, 34690, 147108, 64038, 123061, 161230, 48502, 235276,
    34766, 205427, 27194, 10497, 10765, 310732, 45775, 157949, 129455, 52795, 357204, 310697,
    247977, 260993, 28291, 369469, 269929, 39361, 39495, 123115, 205447, 285636, 68343, 70138,
    95044, 217646, 49137, 125156, 317006, 205493, 330953, 79849, 302464, 317038, 35056, 129940,
    28368, 11329, 108796, 101118, 94603, 103512, 64940, 228038, 108358, 104425, 80501, 1396,
    95636, 39632, 220467, 194020, 107940, 49579, 279583, 70836, 206228, 48618, 79973, 189314,
    12707, 2540, 320450, 185833, 115028, 188131, 196550, 96808, 222993, 73642, 103285, 150788,
    196015, 254480, 44052, 12010, 150892, 28679, 11064, 61796, 271379, 222184, 27965, 80929,
    266872, 198647, 147284, 112606, 178127, 12953, 279332, 159091, 329636, 35594, 117980, 303163,
    242166, 116728, 329631, 14241, 244009, 200340, 304090, 14324, 290180, 29911, 82559, 176141,
    131870, 299557, 198610, 181409, 362153, 4221, 101465, 73649, 31506, 271611, 209653, 3528,
    259081, 47143, 5647, 347861, 53966, 80613, 44805, 260851, 1716, 80904, 46137, 82800, 136519,
    96230, 255870, 180530, 199832, 103568, 140235, 249730, 325730, 255636, 223594, 166267, 337849,
    2964, 82996, 82296, 136980, 269665, 36321, 95906, 201711, 95933, 105348, 302615, 73135,
    220820, 14960, 239656, 212477, 162080, 95964, 162122, 40803, 178130, 282536, 14401, 181648,
    83132, 101984, 244034, 293673, 163639, 386706, 338149, 72457, 126190, 340664, 5406, 236846,
    186427, 140782, 344153, 63416, 167226, 3339, 169285, 193807, 144168, 152664, 273231, 36653,
    151950, 137494, 152847, 137600, 129519, 127664, 54735, 260635, 340064, 248620, 132756, 304657,
    55554, 17753, 315058, 164815, 167645, 262423, 85913, 190655, 390383, 98465, 212924, 392696,
    18318, 364156, 171392, 230117, 348872, 44920, 190868, 392709, 171584, 5736, 383588, 18685,
    305244, 295451, 223845, 392584, 392733, 191064, 5828, 202094, 251252, 392748, 177625, 171816,
    383678, 202236, 191337, 196876, 208343, 296049, 44411, 102501, 385231, 224292, 392761, 192542,
    178553, 367145, 44997, 89957, 314090, 173725, 173730, 343573, 347385, 155472, 369489, 342073,
    192657, 385271, 345482, 345500, 373790, 388056, 392670, 346527, 392768, 276719, 24279, 248493,
    307815, 232558, 376918, 129627, 384756, 235220, 299882, 384331, 298056, 175039, 363578,
    238783, 385475, 364278, 278997, 185434, 384356, 382514, 92988, 308451, 388135, 385346]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16, 3, 114800, 260653, 37536, 124464, 43603, 293743, 188, 10129, 38819, 66374, 105, 43704,
    48228, 34447, 193350, 45405, 293187, 48248, 311100, 266380, 42621, 10230, 499, 129693, 95088,
    39654, 331692, 369131, 199, 52613, 70686, 287234, 39521, 70594, 205869, 304152, 198295, 12695,
    303913, 48969, 112352, 139461, 392786, 294866, 4928, 270861, 181230, 138867, 267329, 6713,
    352479, 171987, 20483, 174588]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [267835, 3, 260653, 124464, 37536, 109197, 293743, 188, 53399, 63129, 499, 293187, 95088,
    270567, 157744, 199, 78961, 129693, 107050, 105, 128481, 39654, 27788, 151023, 52613, 331692,
    200026, 285502, 97719, 129993, 311100, 44105, 185753, 12102, 266676, 369131, 198295, 12695,
    286911, 71299, 197392, 48969, 367341, 163402, 71912, 262324, 136801, 73498, 335601, 55814,
    139461, 132210, 368349, 118254, 41448, 237376, 230250, 295731, 203801]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [114800, 78783, 260653, 37536, 48143, 34787, 10129, 34368, 63111, 38819, 43704, 193350, 48228,
    157752, 69808, 43603, 124424, 45405, 270567, 177863, 128468, 42676, 52638, 48248, 128481,
    34447, 240712, 247078, 94531, 169597, 103491, 140110, 80600, 108368, 176012, 115727, 70290,
    288067, 178055, 327363, 83477, 101514, 140591, 95088, 294000, 1570, 48599, 287234, 108810,
    52867, 161525, 36023, 39654, 205869, 2886, 2908, 351880, 205751, 209214, 262324, 247182,
    143846, 140694, 292480, 15092, 319477, 212726, 140397, 55814, 170502, 85452, 220447, 385439,
    201475, 334630, 190600, 368328, 118246, 118478, 335854, 62606, 335239, 47350, 379578, 228730,
    364261, 174588, 330101, 175012, 356603]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [260653, 37536, 48143, 124464, 26816, 124449, 10129, 34368, 109197, 63111, 43704, 105, 193358,
    157752, 39154, 125656, 45405, 43668, 39521, 270567, 34400, 248206, 193371, 52638, 177863,
    107050, 128481, 48204, 128468, 284613, 83477, 34447, 68269, 240712, 100983, 287235, 80600,
    108368, 176012, 54485, 13312, 223398, 206194, 52613, 294000, 35858, 48599, 129993, 161525,
    44105, 205869, 169245, 293226, 129176, 2908, 163402, 226840, 247182, 15092, 389538, 83309,
    268671, 319477, 392786, 85452, 101514, 271427, 334630, 362335, 392807, 335854, 62606, 283258,
    392823, 228730, 289321]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 93899, 100633, 69629, 34346, 38763, 50, 220089, 48219, 34739, 34400, 293743, 199, 310124,
    63129, 105, 157752, 53399, 195236, 196404, 100660, 94048, 124449, 109197, 123061, 94837,
    43668, 111549, 26741, 49278, 52613, 68234, 310732, 193371, 45775, 369469, 157949, 112149,
    109460, 34560, 68269, 28291, 107050, 128481, 217632, 39361, 317006, 228038, 80501, 45389,
    151023, 270567, 35056, 11343, 220482, 187611, 368551, 61722, 108368, 28703, 44105, 331692,
    80929, 193939, 208212, 293226, 142847, 82823, 147450, 211061, 101391, 95844, 108358, 12122,
    287235, 27936, 290029, 28368, 11064, 199770, 64940, 271379, 27965, 266676, 217928, 200026,
    198647, 101686, 103568, 325266, 163402, 82559, 96001, 222993, 392833, 101465, 38400, 197511,
    363939, 100983, 112513, 260866, 129993, 44081, 95636, 158260, 28260, 44805, 357758, 12707,
    200911, 140235, 178127, 159091, 14907, 112352, 83060, 84444, 29911, 218250, 117987, 43149,
    221383, 277989, 279345, 117662, 317771, 301903, 196550, 362050, 16648, 96808, 73498, 335601,
    198610, 5406, 74468, 193745, 126214, 346545, 153337, 193807, 259751, 209653, 151950, 304605,
    96989, 15661, 129519, 105215, 311685, 82782, 168956, 68808, 194366, 98479, 368349, 381680,
    315786, 392855, 5736, 56726, 149540, 230250, 392648, 370787, 392878, 283239, 381880, 275942,
    287599, 369489, 392687, 238287, 203611, 345500, 328745, 9303, 358878, 392881, 225563, 367049,
    24279, 314313, 372375, 286510, 334790, 174697, 216333]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [267835, 260653, 52555, 34644, 235276, 45163, 94127, 499, 48502, 34471, 388270, 1037, 124464,
    39495, 45305, 310697, 27788, 247977, 78961, 147108, 302464, 357204, 279583, 199753, 311100,
    187495, 320450, 303163, 116728, 97719, 73642, 196015, 189309, 103512, 70836, 79629, 115716,
    80904, 36095, 147284, 269662, 185833, 249730, 322225, 189336, 81360, 329636, 71912, 53027,
    212222, 181648, 304334, 338149, 236846, 152664, 110244, 273231, 102232, 137494, 63462, 152847,
    212924, 230117, 86150, 123970, 118254, 5867, 177625, 369955, 90438, 287395, 192657, 392670]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [267835, 48143, 260737, 94127, 26648, 124464, 972, 499, 45305, 27788, 279276, 247977, 78961,
    287211, 248849, 49568, 34471, 94849, 187495, 103543, 147284, 198295, 190013, 217666, 223398,
    73642, 103512, 28512, 158237, 70836, 199753, 70983, 311100, 163777, 115716, 392634, 97399,
    269662, 185833, 322225, 95778, 329636, 131588, 53027, 212222, 181648, 97719, 278104, 193728,
    194162, 309145, 152847, 368323, 86150, 123970, 44396, 369391, 5867, 288674, 133628, 360775,
    369955, 364863, 90438, 287395]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [48143, 34644, 63111, 45163, 52555, 235276, 10487, 26816, 10207, 48502, 64038, 217532, 103087,
    388270, 125656, 247977, 108796, 45405, 49137, 193358, 302464, 279583, 310697, 266872, 161230,
    100752, 103512, 44052, 80600, 357204, 95044, 79849, 147284, 112606, 320450, 185833, 329636,
    116728, 73642, 347861, 294000, 150788, 196015, 70836, 272512, 198556, 62232, 303163, 200291,
    72249, 95964, 247182, 83132, 223398, 4217, 137494, 152847, 85444, 101514, 5647, 390383,
    212924, 191064, 5867, 392907, 296049, 283258, 240060, 343573, 192657, 392768, 9583, 60572]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [285608, 48143, 26816, 235276, 10487, 26648, 63111, 217532, 388270, 103087, 27788, 279276, 972,
    49137, 169412, 248849, 94849, 189481, 48479, 100752, 199753, 45305, 310697, 187495, 300184,
    158219, 279583, 36095, 294000, 189309, 158237, 44052, 70983, 124616, 163777, 185833, 322225,
    177046, 268585, 212463, 72249, 53027, 140378, 247182, 190024, 247185, 343680, 83309, 170041,
    55740, 194162, 66552, 281033, 165992, 137494, 36704, 85863, 85444, 101514, 38575, 315058,
    195733, 212924, 86150, 123970, 5726, 191064, 5867, 234171, 351710, 241571, 90438, 287395,
    9598]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [3, 267835, 126913, 38763, 26648, 48219, 34400, 63129, 157744, 105, 94129, 220089, 310124,
    43589, 27255, 161243, 34739, 100780, 104052, 205588, 243484, 267995, 310419, 115396, 227,
    68234, 42513, 100752, 49278, 27790, 389, 303758, 38869, 68245, 94837, 112121, 26883, 208647,
    38924, 109187, 260737, 142059, 249557, 161393, 284655, 259579, 11570, 267949, 199499, 42659,
    12100, 268083, 68339, 303788, 199221, 972, 45305, 327117, 176824, 53502, 279276, 287211,
    49374, 317006, 70259, 104568, 241194, 27733, 287317, 270567, 104547, 109418, 248849, 94849,
    142766, 150861, 1716, 115716, 150788, 39124, 49568, 79956, 160814, 1608, 290029, 79941,
    151023, 287235, 158093, 129993, 12122, 95325, 272419, 269631, 11126, 95121, 140018, 158903,
    293037, 79629, 124517, 36016, 150638, 39654, 272043, 158219, 97321, 28512, 49916, 61722,
    226554, 70983, 10951, 124616, 160790, 80095, 43907, 108868, 109998, 95678, 39620, 1238, 68465,
    1358, 129529, 260866, 299011, 13443, 109663, 198295, 143039, 142133, 331619, 180830, 169226,
    205839, 189607, 243140, 248873, 294145, 142847, 12695, 272600, 12774, 211640, 179373, 178817,
    353862, 13689, 303995, 13823, 250283, 200997, 198218, 226770, 63350, 12976, 177046, 109701,
    233693, 169263, 101362, 315726, 340648, 236555, 2256, 4034, 35630, 241001, 115995, 38099,
    123529, 199770, 158925, 217928, 80929, 2346, 193926, 1915, 239618, 80795, 50014, 286828,
    223549, 364380, 179357, 151427, 52964, 376040, 344050, 159044, 13853, 201652, 101781, 4014,
    101198, 186684, 272480, 220167, 96464, 233661, 81414, 81431, 46892, 178961, 73286, 110096,
    136784, 212222, 190367, 82559, 112739, 151672, 170311, 290914, 244044, 261997, 152324, 226897,
    117662, 170041, 226913, 364426, 116907, 291366, 96808, 188348, 73498, 335601, 159294, 40966,
    137287, 65153, 223048, 236715, 40330, 309085, 15370, 201253, 250381, 16918, 127129, 369346,
    38400, 38439, 67559, 47033, 30284, 315041, 49730, 54833, 346245, 304208, 300583, 210991,
    29744, 311137, 140637, 212479, 113112, 375278, 84449, 217848, 181648, 97719, 239693, 129187,
    389394, 294323, 167153, 357177, 127596, 317771, 113155, 268671, 258470, 16648, 65413, 194162,
    97932, 113170, 73530, 193745, 126214, 66803, 55104, 310249, 273117, 188498, 67235, 73738,
    322794, 180732, 295024, 197682, 164640, 4559, 315731, 117838, 63392, 240734, 113371, 4746,
    334858, 31507, 115144, 168658, 38049, 41180, 131117, 200569, 259751, 344170, 241397, 164357,
    3430, 313016, 315107, 50264, 30290, 181533, 249785, 361653, 334599, 304956, 171081, 179951,
    237190, 337392, 97079, 330361, 392926, 105800, 169810, 282731, 209062, 228341, 319425, 158320,
    43130, 111384, 254953, 389138, 329993, 196550, 248273, 348518, 294772, 255417, 16765, 310231,
    30053, 54644, 64197, 31438, 151787, 41161, 102223, 132120, 55945, 105737, 229984, 179393,
    15825, 294653, 98224, 63774, 170542, 15947, 118141, 350392, 320675, 65275, 240435, 218544,
    32043, 273826, 368349, 392158, 250904, 123963, 190776, 300792, 86150, 389164, 18448, 18475,
    320221, 123980, 86195, 113774, 141179, 316238, 213034, 392933, 237242, 329956, 286038, 256145,
    182064, 5726, 295403, 385370, 230250, 274121, 392953, 315808, 392648, 270994, 352267, 218733,
    315171, 271691, 295576, 392962, 392983, 247877, 115203, 375943, 355531, 209830, 311295,
    376267, 111718, 323102, 344476, 114005, 274337, 248709, 242514, 348982, 334673, 182441,
    194568, 171857, 206962, 393005, 248323, 237733, 327613, 145754, 213706, 256458, 188724,
    106188, 188742, 300008, 333894, 274587, 20073]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [305801, 312368, 202586, 332128, 87744, 229164, 352542, 323452, 393010, 176205, 32637, 364492,
    318117, 330464, 292200, 364502, 365105, 331133, 224416, 393030, 269095, 172302, 274941,
    199002, 214274, 219208, 372785, 343302, 393047, 126616, 388459, 88087, 393062, 57927, 119181,
    224655, 251599, 348580, 393079, 321503, 352679, 362892, 306242, 372007, 301015, 325972,
    316383, 183073, 393097, 251675, 258755, 393115, 183167, 75353, 332439, 296543, 7356, 347872,
    183293, 75544, 275211, 275226, 364633, 306413, 259200, 359387, 67905, 41744, 334713, 7643,
    393134, 220934, 258852, 365330, 361501, 33002, 162586, 393148, 393158, 260581, 345246, 267472,
    155117, 368503, 155175, 316828, 317387, 313958, 215154, 275942, 360818, 375889, 382142,
    393172, 318503, 59421, 283941, 23055, 364863, 393189, 184149, 297198, 316636, 8623, 90438,
    242262, 45013, 314175, 393201, 45680, 287395, 128351, 8805, 76743, 373031, 367994, 162697,
    393226, 76871, 215624, 215644, 249184, 195014, 393245, 215706, 77063, 289528, 345502, 316837,
    368976, 23631, 33529, 60106, 215738, 257497, 321068, 328745, 315410, 393253, 391946, 264733,
    393266, 393287, 365179, 264792, 184609, 393300, 364915, 393314, 312568, 276564, 51790, 393339,
    303742, 33672, 393356, 91248, 60431, 307531, 361888, 393371, 48403]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, 2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [48107, 35, 34505, 100643, 50, 69629, 34346, 100633, 93932, 94238, 208157, 9955, 26628, 205400,
    78788, 66781, 93981, 293743, 199, 37652, 64448, 10003, 220107, 107829, 10473, 124464, 107168,
    42587, 34471, 114834, 157945, 94127, 128481, 26853, 64712, 129716, 301782, 243538, 488,
    311045, 112149, 222010, 39581, 157982, 79044, 115574, 314926, 53540, 266541, 108304, 34684,
    266524, 52613, 109254, 293943, 266506, 199474, 104298, 115760, 1198, 260907, 125632, 163794,
    268140, 82975, 72991, 44200, 217666, 39504, 2280, 189309, 44665, 103512, 80361, 310441,
    196119, 80238, 1159, 163890, 28544, 28703, 44105, 129908, 1744, 115728, 304124, 3788, 288068,
    13520, 96213, 97399, 304191, 178127, 82013, 355303, 312180, 270911, 325266, 241312, 13144,
    127854, 152263, 111652, 35738, 117081, 161023, 368551, 70780, 158237, 1520, 45389, 158292,
    266676, 80904, 357758, 200002, 293226, 210969, 268112, 62184, 212174, 285510, 2148, 95778,
    367341, 81360, 177404, 112352, 304246, 151461, 226613, 136775, 131679, 162148, 101984, 29965,
    163454, 226629, 180978, 162197, 181409, 223438, 236846, 304492, 16828, 46215, 137303, 190179,
    143426, 17111, 187620, 110244, 151950, 102224, 36674, 17259, 14584, 389762, 393389, 327383,
    375311, 198790, 118254, 44396, 288485, 311715, 369383, 133118, 362633, 369070, 295650, 309469,
    258667, 351711, 328516, 392332, 367885, 260375, 334542, 307294, 307334, 365290, 203656,
    215833, 9301, 9324, 361832, 365397, 90955]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -1, 4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [248, 78961, 315690, 535, 157899, 27206, 300179, 34965, 129816, 288018, 128537, 217531, 368869,
    100697, 178925, 70836, 311429, 12273, 1119, 200026, 314956, 2252, 2963, 71912, 169438, 499,
    46038, 35056, 299060, 70788, 1398, 107956, 193461, 112569, 284660, 311100, 287375, 331692,
    116639, 209004, 375256, 63735, 112932, 169866, 167042, 2136, 304239, 13970, 317829, 312972,
    102144, 209624, 4700, 280534, 309145, 190223, 273231, 179578, 171421, 65825, 368372, 316511,
    317401, 297407]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -1, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [108707, 279560, 115426, 535, 142111, 157899, 120, 300179, 253609, 161811, 217531, 34965,
    123092, 235442, 368869, 12273, 100845, 311100, 189481, 180771, 200026, 314956, 304239, 186416,
    35056, 104536, 48599, 1398, 101012, 35248, 193461, 39446, 116639, 288062, 63735, 112932,
    169866, 167042, 337981, 220506, 13970, 53004, 2252, 2963, 117445, 212463, 116802, 169977,
    312972, 261615, 137425, 212353, 190223, 273231, 375458, 179578, 86405, 256190, 202002, 328576,
    59398, 155532, 184193, 307318]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -3, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [93891, 69921, 315690, 199659, 27206, 288018, 111549, 535, 189481, 123092, 39361, 100845,
    311429, 1398, 101012, 71912, 499, 1119, 1817, 169597, 112569, 284660, 311100, 287375, 331692,
    200026, 178055, 71361, 161932, 212463, 277989, 223398, 346545, 280534, 309145, 273231, 287456,
    341215, 98465, 171421, 32098, 86405, 65825, 321002, 328576, 155532, 316511, 297250]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -1, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [93891, 124449, 279560, 315690, 199659, 108707, 142111, 111549, 535, 300179, 157899, 94320,
    157808, 123092, 39361, 189481, 39543, 39446, 48599, 45292, 101012, 112302, 311100, 287375,
    331692, 288062, 314956, 130379, 220506, 304239, 178055, 53004, 2963, 302599, 312972, 83429,
    223398, 346545, 280534, 250693, 375458, 179578, 287456, 341215, 56631, 86405, 328576, 155532,
    184193]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -3, 8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [48107, 35, 298900, 34505, 108707, 37652, 199, 100633, 93981, 9955, 293743, 269867, 66781, 120,
    157808, 94238, 220107, 38896, 26752, 10473, 44576, 312790, 64448, 169438, 42762, 124488,
    124478, 193481, 123092, 94320, 111322, 39278, 39581, 205377, 139842, 368869, 39325, 108304,
    161230, 235442, 114834, 34684, 79044, 314926, 64613, 266541, 535, 26853, 94127, 128481, 488,
    53540, 300179, 217, 46038, 111545, 157899, 315696, 115742, 39446, 279560, 42587, 112149,
    266506, 266524, 253609, 161811, 157982, 293756, 142111, 199474, 282314, 71014, 38979, 28596,
    211824, 82975, 304239, 299316, 260957, 48599, 44665, 35976, 115760, 28544, 28569, 208251,
    268140, 288068, 13520, 127026, 112416, 212174, 167063, 312180, 294246, 63367, 220506, 82944,
    322710, 30927, 71946, 127854, 41034, 50988, 74545, 35738, 259762, 161023, 43867, 35018,
    294000, 72783, 268255, 150958, 129971, 270034, 266632, 310441, 80224, 101012, 45391, 70560,
    299085, 112302, 44767, 28703, 266676, 294281, 130084, 304124, 130304, 3788, 288062, 12643,
    314956, 112932, 97399, 149149, 130379, 180555, 69410, 299207, 82013, 54148, 54868, 55632,
    337981, 2148, 270911, 82138, 329647, 241312, 177404, 2963, 117445, 255670, 151461, 128843,
    217666, 226613, 109825, 105395, 312972, 50704, 137182, 304326, 143941, 223438, 236846, 17988,
    111652, 301924, 313081, 16890, 117752, 46215, 66828, 196209, 137425, 143426, 212353, 4809,
    169285, 151932, 132153, 36613, 140916, 187620, 110244, 153347, 375458, 179578, 151946, 108081,
    15705, 40384, 17259, 14586, 369070, 247317, 357938, 295650, 393397, 309469, 311485, 202002,
    198280, 275963, 375330, 106516, 324240, 307009, 66748, 155532, 393409, 155598, 114604, 360074,
    215723, 307342, 9168, 347649, 215833, 9301, 361832, 311558]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69629, 69673, 107168, 94087, 34471, 157945, 205400, 52613, 104089, 100845, 104298, 12273,
    123070, 293943, 311100, 44105, 301782, 169701, 14885, 72991, 44200, 13144, 93932, 10003,
    115747, 49882, 1159, 35248, 68517, 80904, 180771, 167042, 211846, 13970, 367341, 81360,
    186416, 16828, 310490, 164319, 273231, 262149, 393389, 381705, 367885, 371333, 307318, 365290,
    90955]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -5, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [93891, 69604, 34631, 94087, 69673, 10888, 69819, 104089, 104298, 123070, 293943, 12273, 49882,
    163794, 1438, 68517, 80904, 170115, 167042, 169701, 13970, 14885, 13057, 367341, 44200, 13144,
    97692, 186416]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (7, -7, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [93891, 69629, 34471, 124449, 157945, 68278, 312148, 199659, 50, 205400, 104298, 241183, 115574,
    293943, 49882, 39543, 211846, 44105, 80904, 29469, 44200, 247185, 83429, 16828, 17111, 321448,
    393389, 360796, 367885, 47584]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -5, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [93891, 69604, 94087, 69673, 157945, 104089, 124449, 69819, 123070, 193358, 27494, 293943,
    44200, 97692, 72362, 49882, 1438, 167042, 103660, 300630, 261601, 65053, 83429, 16828, 360796]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (5, -7, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [48107, 93899, 69629, 100633, 50, 100643, 34346, 208157, 10003, 242107, 78788, 199, 293743,
    205400, 66781, 93981, 26636, 241183, 64448, 26816, 26960, 103108, 123061, 10473, 69921,
    124449, 272000, 157945, 140001, 27206, 114834, 128481, 287960, 64579, 535, 189481, 111549,
    39361, 217632, 123092, 243161, 39042, 199659, 52613, 109460, 115574, 112149, 61662, 293943,
    196121, 163777, 287375, 158292, 287975, 200787, 147450, 35044, 368551, 189309, 163794, 28703,
    272512, 95703, 360415, 220482, 322225, 308983, 127792, 325266, 44200, 151461, 128843, 104738,
    158008, 112283, 44665, 45292, 101012, 80393, 112302, 163890, 68388, 260907, 200002, 293226,
    212174, 2148, 82175, 112352, 161932, 217666, 212463, 82564, 176125, 83429, 279637, 130821,
    17111, 141003, 136320, 294000, 112513, 1520, 12325, 28125, 205695, 44805, 286170, 266676,
    302499, 97399, 130379, 341067, 355303, 63363, 304246, 360505, 268585, 72249, 247185, 178134,
    43149, 221383, 178271, 277989, 343680, 226629, 273678, 273402, 223398, 180978, 162197, 50823,
    223438, 292947, 255754, 304492, 16828, 346545, 280534, 250693, 221419, 153337, 193807, 287456,
    14584, 31631, 393426, 230056, 15884, 123798, 262214, 140519, 82759, 50289, 98479, 171421,
    393443, 311224, 56631, 392855, 86405, 244583, 367486, 393470, 327629, 393481, 393494, 274595,
    344773, 319743, 230694, 389615, 263341, 367549, 245856, 106558, 370930, 392332, 155532,
    238287, 280866, 178884, 215833, 9303, 156246, 361871, 225372, 374203]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35, 102999, 107829, 34471, 93932, 37652, 64712, 42587, 39581, 488, 109256, 266541, 26853,
    311429, 64595, 284660, 94127, 311029, 287455, 200026, 185833, 82975, 241312, 72991, 102114,
    5406, 66479, 2280, 80501, 125632, 158237, 199753, 115760, 129908, 268140, 13520, 392634,
    190013, 211061, 178127, 285510, 95778, 136775, 29965, 72506, 68748, 229732, 187620, 161023,
    132230, 167584, 17259, 325835, 133118, 295415, 5867, 351711, 393512, 321002, 369955, 316503,
    307294, 365290, 203656, 90955]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -1, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35, 34505, 108707, 157808, 279560, 9955, 34471, 42587, 94127, 161230, 104454, 193481, 37652,
    142111, 39581, 39325, 488, 266541, 26853, 94320, 79220, 108304, 2280, 158237, 39543, 287455,
    2323, 116060, 220506, 102114, 161023, 125632, 310441, 115760, 44759, 44105, 268140, 3788,
    288068, 13520, 314956, 190013, 254922, 211061, 285510, 241312, 177404, 302599, 15006, 127854,
    136775, 152263, 162156, 101984, 312972, 304334, 179505, 236846, 187620, 132230, 17259, 198790,
    325835, 288485, 133118, 5867, 363261, 369955, 307294, 307334, 365290, 347649, 361832]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -3, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [66316, 102999, 196404, 279560, 103087, 93932, 48479, 300184, 104454, 10487, 488, 109256,
    293957, 64712, 107872, 311029, 311429, 369469, 63111, 79044, 158237, 287455, 39581, 39325,
    217532, 39543, 29299, 302599, 66479, 80501, 70780, 199753, 101088, 158260, 44105, 190013,
    211061, 193550, 15006, 14356, 83309, 55740, 83420, 74468, 281033, 102189, 165992, 72506,
    170502, 209653, 113404, 197511, 304605, 15661, 17259, 312210, 326871, 190490, 153458, 16063,
    85376, 325835, 133118, 234171, 251366, 360774, 241571, 336380, 369955, 392342, 307294, 365290,
    361832, 393521]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -1, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [102999, 157808, 48479, 9955, 108707, 279560, 103087, 193335, 196404, 161230, 199374, 300184,
    10487, 104454, 266541, 64696, 94809, 360396, 293957, 193350, 79220, 39543, 39325, 268332,
    48502, 79044, 30700, 101088, 268140, 45933, 108304, 115632, 116060, 13520, 190013, 220506,
    322710, 241312, 102114, 218433, 115760, 158260, 44759, 28544, 2323, 221099, 217756, 130440,
    95844, 15006, 136775, 212525, 5406, 335416, 170502, 304605, 321448, 46583, 153458, 85376,
    288485, 393537, 333784, 87364, 331559, 309624, 336380, 369955, 386327, 361832, 292866, 343829,
    321331]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -3, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [93899, 93949, 108707, 100633, 50, 9955, 10003, 193335, 26752, 157808, 69788, 123092, 26816,
    64448, 94071, 157945, 26960, 114834, 111322, 94320, 199374, 124449, 48502, 161230, 279560,
    68278, 285627, 139842, 303877, 205609, 287960, 111545, 535, 211463, 70019, 94661, 266541,
    39325, 108304, 189481, 198477, 199659, 142111, 112149, 252755, 260719, 42690, 228031, 315696,
    109462, 293957, 222528, 115632, 79297, 115574, 79485, 45933, 27494, 79220, 286832, 101012,
    158292, 64696, 139366, 287973, 287347, 158008, 268140, 61662, 299316, 1520, 80224, 299085,
    112302, 163777, 130304, 211824, 196459, 35858, 64865, 150768, 39543, 115760, 284659, 255659,
    80704, 190013, 341067, 236524, 220506, 71946, 102114, 83429, 223438, 16828, 112283, 44665,
    35084, 45292, 270034, 70879, 35976, 63280, 101088, 112321, 44759, 28544, 28596, 242840, 2323,
    14718, 116060, 13520, 96226, 97399, 270064, 130379, 29469, 151392, 104818, 288109, 29573,
    14823, 322710, 82175, 241312, 268332, 151461, 97692, 72285, 247185, 72362, 228371, 176125,
    83365, 40257, 140397, 212525, 273402, 304469, 243881, 50934, 17111, 152000, 313120, 31631,
    46583, 218433, 55439, 95483, 112513, 42640, 142806, 158145, 13421, 369120, 330336, 81004,
    127026, 12643, 112416, 254922, 206266, 348624, 45312, 81183, 166023, 361620, 250060, 185813,
    200122, 189289, 177319, 13792, 103621, 63363, 2148, 317590, 82138, 53004, 35598, 381629,
    177404, 112452, 30927, 15006, 136775, 152263, 153129, 178134, 136801, 221383, 312972, 273052,
    241244, 102045, 107394, 273059, 131827, 304326, 268678, 273101, 65078, 149212, 223398, 179505,
    127482, 144122, 132141, 315103, 151932, 36613, 187620, 110244, 335416, 375458, 212395, 151946,
    15705, 261716, 321448, 178373, 190474, 190490, 96039, 171229, 212665, 62419, 123832, 47120,
    164756, 98308, 140519, 62484, 210791, 262423, 392060, 198790, 331734, 362370, 311224, 230175,
    288485, 123997, 86405, 331353, 118506, 393537, 313261, 393556, 202002, 182317, 369713, 148145,
    380182, 271709, 87174, 318030, 305743, 224025, 87364, 227895, 389615, 198266, 172234, 364200,
    325967, 374795, 182912, 346894, 263633, 228546, 164875, 323660, 256663, 256674, 327895,
    183059, 389072, 245312, 352738, 275091, 198280, 363261, 360796, 332838, 76246, 364992, 225240,
    155416, 328595, 336380, 336393, 285840, 66748, 238145, 388608, 283961, 155532, 120820, 376796,
    9168, 282273, 393576, 9206, 215772, 357652, 347649, 328764, 386327, 9301, 361832, 346527,
    393597, 165383, 60221, 63876, 340567, 186627, 370241, 342447, 343829, 393613, 264936]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -3, 4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35, 48107, 34505, 37652, 26692, 10473, 199, 120, 241183, 66781, 42587, 53540, 157899, 287375,
    26628, 293743, 217, 26853, 39042, 93981, 52613, 150958, 488, 293943, 128481, 294246, 44200,
    217666, 161023, 2280, 189309, 260957, 28125, 115742, 200002, 3788, 210969, 149149, 180555,
    3844, 82975, 270911, 178055, 112352, 2963, 284762, 40862, 347841, 180978, 162197, 169285,
    40384, 393389, 275963, 370930, 184140, 289284, 307342, 215833]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -5, 8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [69604, 48107, 298900, 34505, 26692, 37652, 10075, 199, 120, 35173, 69819, 39278, 93981, 44576,
    53452, 27015, 193358, 94809, 157899, 290860, 2280, 293464, 69673, 169438, 217, 42587, 53540,
    150958, 44200, 2963, 293743, 128481, 35018, 209417, 71014, 260906, 28437, 266676, 149149,
    82013, 82975, 270911, 103660, 83114, 149178, 347841, 46614, 190267, 65241, 288244, 330824,
    155285, 23931, 184731, 106653, 342455]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (3, -7, 8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [34505, 26692, 102999, 37652, 196404, 123061, 35173, 48452, 10473, 48479, 53452, 93981, 193358,
    26636, 94809, 11882, 360396, 272000, 28437, 287375, 78788, 252726, 94934, 64579, 39042,
    101039, 52613, 222456, 301584, 272289, 84625, 27015, 243161, 373548, 30700, 35044, 290984,
    205695, 260907, 13668, 290113, 5406, 131226, 128481, 28065, 189309, 261017, 209417, 28125,
    158260, 48618, 161375, 200002, 348780, 292424, 211788, 325266, 149178, 212001, 83511, 281033,
    168650, 85008, 170502, 131243, 153458, 85384, 198845, 269007, 357522, 243039, 302822, 393623,
    203822, 292866, 24150]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -5, 8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [298900, 78775, 34505, 26692, 102999, 52699, 35173, 48452, 48479, 69819, 53452, 193358, 44576,
    26636, 38820, 78860, 10075, 94809, 287375, 101039, 301584, 79008, 94934, 290860, 27015, 52613,
    79467, 109486, 373548, 80361, 30700, 35044, 290984, 125639, 101558, 281643, 150442, 286911,
    81371, 84625, 294859, 40423, 153458, 53540, 28065, 299071, 150958, 209417, 147227, 79634,
    158260, 199738, 161375, 260906, 62126, 292424, 200950, 206351, 81964, 247182, 40862, 212001,
    83502, 362153, 266814, 189892, 147822, 85008, 170502, 40384, 47111, 144395, 181159, 85384,
    191138, 357522, 330824, 318033, 148289, 327811, 316320, 302822, 330230, 307342, 203822,
    328876, 90956, 47758, 60383, 24150]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (1, -7, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [48107, 93891, 48143, 69629, 48219, 157752, 180175, 63111, 26958, 48479, 26775, 270368, 205447,
    38808, 34644, 48887, 157808, 196404, 48502, 128481, 10487, 208647, 61595, 107872, 108735,
    193358, 389, 27319, 140001, 142063, 111549, 34447, 161230, 147108, 68245, 34560, 34583,
    272008, 193371, 94503, 10765, 310732, 217532, 79206, 199499, 243566, 52740, 236137, 39003,
    68343, 311429, 247078, 129455, 375975, 52795, 247666, 369469, 193474, 272365, 94603, 48204,
    247977, 11642, 195256, 11329, 125656, 39154, 315690, 310697, 112168, 163732, 48861, 35447,
    104155, 158071, 49526, 125156, 139943, 79765, 270567, 199714, 127399, 70759, 150737, 1458,
    64940, 129993, 1141, 105261, 1716, 66479, 35044, 80501, 142173, 189545, 136611, 108368, 48618,
    271379, 176012, 161375, 28543, 46122, 27936, 28679, 1834, 80450, 1238, 95105, 71060, 158903,
    70522, 293037, 44081, 158260, 279583, 294033, 196131, 11064, 272419, 160814, 280363, 39124,
    1196, 79650, 44805, 108868, 208197, 301871, 5314, 236429, 194020, 54485, 65024, 201167,
    380997, 73032, 272835, 116002, 30983, 123624, 2346, 223105, 116061, 147268, 288087, 64988,
    209040, 103570, 169194, 198556, 186684, 239778, 2964, 5335, 54460, 261228, 200291, 54477,
    268548, 82996, 82296, 247756, 13194, 46412, 13280, 50590, 81520, 206580, 67469, 201719,
    302615, 13384, 220820, 103759, 52762, 321267, 169810, 193939, 223128, 208212, 104635, 294140,
    12707, 228175, 222745, 272591, 304180, 360415, 81341, 39972, 12953, 201025, 13954, 82138,
    199866, 129176, 2908, 55650, 340959, 112352, 128813, 303163, 30927, 81399, 304246, 272788,
    287797, 104922, 346186, 115995, 136476, 35637, 162075, 136988, 326892, 222258, 95933, 72125,
    130203, 96634, 147645, 273335, 84434, 53027, 247182, 131679, 340979, 393639, 73312, 278124,
    220559, 117675, 386706, 83309, 348079, 83378, 83420, 55804, 17960, 129210, 50890, 73588,
    140782, 117703, 83826, 190478, 85228, 31661, 322644, 30349, 152909, 132478, 16063, 137569,
    187539, 85384, 129519, 30472, 378424, 144536, 101514, 5647, 68808, 262275, 194362, 315058,
    84258, 82823, 280406, 29645, 279332, 220165, 68676, 277948, 180024, 13096, 209510, 35594,
    338087, 107921, 294110, 301623, 71494, 223353, 218250, 153165, 292482, 221383, 229889, 190054,
    82559, 228263, 84571, 290915, 151697, 164542, 130750, 16634, 279345, 72404, 228371, 170024,
    113155, 211962, 362048, 362076, 44261, 110144, 73458, 3150, 4161, 113178, 74493, 40309,
    131982, 278198, 212538, 4723, 187206, 137453, 311192, 338166, 132120, 309034, 144168, 136877,
    218108, 50231, 137494, 152756, 152809, 4920, 62379, 15849, 132392, 326871, 98224, 249787,
    132425, 31701, 56482, 171041, 320675, 123823, 244138, 62454, 140519, 250544, 227863, 210787,
    270821, 97141, 97163, 72684, 63668, 218173, 248616, 351952, 132780, 123483, 220872, 189941,
    243375, 334612, 167645, 14258, 81610, 226600, 375278, 300433, 247185, 113121, 261938, 176111,
    190034, 273042, 50700, 362118, 258470, 143361, 223398, 222993, 66552, 362153, 83511, 181429,
    255417, 166044, 116975, 127655, 4746, 31506, 193776, 311661, 3339, 280534, 236285, 38049,
    273490, 153337, 193807, 131102, 131113, 17211, 153347, 209653, 151950, 321421, 344258, 144214,
    96989, 15756, 31631, 18054, 309222, 55318, 40437, 83954, 31780, 127664, 85452, 262248, 141054,
    85525, 179955, 383030, 126410, 334918, 30675, 153597, 317870, 262423, 334630, 273804, 218586,
    365547, 316197, 282741, 132827, 312711, 392060, 98465, 295198, 212924, 362335, 282778, 362357,
    362371, 362396]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [273910, 330291, 250939, 393656, 309300, 393671, 171485, 32098, 393692, 362490, 147974, 86267,
    18516, 141179, 137874, 393705, 5665, 213014, 343477, 190964, 383547, 393713, 282901, 362516,
    237322, 197825, 133118, 198896, 393741, 5781, 341386, 393754, 145055, 362571, 362591, 393773,
    247281, 5828, 305291, 285019, 5847, 362598, 362618, 335854, 311485, 114047, 288645, 316281,
    392748, 319652, 388018, 333784, 19434, 177625, 315291, 145576, 171816, 255127, 19599, 393788,
    213610, 269730, 351710, 393805, 362696, 362719, 145729, 138034, 393821, 393827, 393850,
    327629, 125337, 145796, 331428, 393863, 344728, 350277, 211236, 202388, 389225, 202509,
    142522, 213851, 118741, 224167, 254752, 87481, 393878, 227118, 213884, 349060, 393895, 365788,
    133843, 383776, 393919, 274643, 62606, 382748, 110596, 208343, 296049, 57710, 383828, 207248,
    20423, 389493, 107628, 311779, 381880, 283258, 296195, 172158, 146273, 219380, 231894, 361244,
    361258, 109119, 313976, 283788, 363235, 22715, 366109, 275942, 393921, 360818, 392823, 197092,
    306912, 363274, 285158, 155282, 228730, 44997, 306930, 324272, 318503, 247446, 22893, 287303,
    228741, 76423, 285844, 285175, 155472, 311907, 102739, 23112, 59495, 348297, 376754, 238225,
    347441, 392687, 59557, 238287, 76692, 329861, 360890, 269232, 238339, 363356, 276083, 393950,
    245986, 328682, 393953, 393975, 393998, 368033, 232195, 384072, 23884, 394000, 342390, 339421,
    227495, 394030, 377763, 330639, 361884, 377432, 33673, 232328, 174431, 99800, 381174, 342490,
    99822, 307593, 216072, 77105, 225563, 77126, 121538, 91422, 42030, 63916, 378557, 394034,
    378778, 204227, 330101, 69304, 24348, 333245, 42063, 121746, 361194, 378583, 257717, 363381,
    284182, 363392, 77456, 60716, 363418, 174707, 114768, 91711, 165578, 378599, 225703, 225719,
    77558, 394055, 326213, 134195, 232644, 91838, 219678, 317439, 174826, 279711, 276970, 242885,
    216566, 354149, 227570, 299882, 315958, 225922, 382425, 255491, 394069, 298056, 363578,
    176631, 385483, 345752, 279728, 394089, 377079, 350092, 279005, 239070, 185434, 141735,
    291222, 394100, 363670, 394119, 363692, 329352, 148553, 334313, 277477, 389533, 330978,
    122522, 394137, 26038, 258286, 394153, 388148, 359739, 394169, 380970, 226256, 242811, 233343,
    394188, 227696, 61314, 308688, 378103, 359309, 363715, 298722, 34250, 185558, 356679, 277726,
    363779, 93738, 394206, 363797, 356693, 78572, 141986, 353714, 233482, 148625, 266226, 385070,
    227771, 371125, 353809, 78738, 241955]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, 2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [315669, 34310, 26617, 50, 45163, 93971, 26636, 66781, 34368, 10207, 129143, 260746, 34787,
    205400, 124424, 235266, 100660, 195236, 94400, 163747, 161313, 157949, 264, 64038, 10411,
    27289, 69921, 242107, 124492, 38931, 139833, 94339, 43704, 34694, 128498, 79044, 79241,
    148676, 28291, 10080, 106965, 27329, 259579, 376020, 243495, 123061, 107829, 66344, 311029,
    298961, 64579, 150557, 45775, 79147, 64605, 11780, 288005, 129886, 177863, 103403, 49483,
    340876, 125120, 452, 70138, 267639, 79849, 486, 53617, 42640, 103173, 196007, 48599, 39521,
    28251, 104263, 109256, 150788, 158207, 1570, 44052, 270034, 158252, 150962, 11827, 205869,
    129916, 222184, 103285, 80102, 287234, 95636, 95678, 208182, 79805, 29299, 248896, 294260,
    35858, 158010, 112513, 115856, 101570, 28368, 206228, 80393, 299085, 161525, 79973, 169245,
    260907, 150933, 200045, 288067, 124959, 180530, 220471, 185781, 12428, 151205, 54430, 40079,
    73649, 108358, 28467, 35056, 39390, 290991, 35242, 39543, 1817, 163890, 28703, 158419, 286170,
    149933, 209004, 195367, 44823, 12749, 2540, 272600, 320450, 140235, 205739, 249730, 169673,
    159091, 187436, 29689, 235700, 329636, 337849, 161932, 261213, 292441, 167308, 178000, 170179,
    54519, 14239, 205751, 270814, 39787, 322582, 292471, 200340, 14960, 54601, 372228, 84451,
    162122, 170797, 365455, 394221, 338113, 212726, 83466, 83477, 223411, 198610, 16751, 304492,
    65161, 322770, 15610, 143541, 132360, 36753, 267144, 55351, 190543, 294975, 363955, 354845,
    104738, 299060, 101069, 70837, 196121, 1159, 80600, 11252, 70738, 147600, 82800, 272528,
    266872, 205901, 269970, 272550, 235153, 198647, 195383, 255870, 279605, 82086, 2256, 39744,
    188131, 270765, 36321, 105348, 277884, 35386, 104955, 15006, 29911, 346739, 109810, 273363,
    131661, 170241, 40803, 327363, 143846, 143861, 228251, 15092, 239689, 312973, 127088, 124717,
    270026, 242444, 244034, 270153, 293673, 327207, 107426, 138784, 170831, 143349, 126166,
    140406, 340664, 5406, 118057, 4217, 236846, 73609, 74502, 15258, 110169, 186023, 48932,
    385079, 144131, 286856, 28646, 36613, 3408, 143523, 132238, 132302, 49021, 259081, 152847,
    36745, 29105, 171011, 83914, 209354, 15947, 179951, 206761, 16010, 177480, 132655, 226711,
    341043, 304967, 103836, 50289, 186050, 16108, 123901, 47143, 294381, 29212, 45596, 256024,
    147570, 220447, 62046, 55554, 347861, 206194, 206850, 164815, 394239, 149443, 362338, 86030,
    364156, 262509, 292826, 392709, 394246, 286038, 237277, 383588, 392584, 191064, 6264, 63855,
    202050, 242514, 367486, 383678, 218904, 19678, 372698, 358085, 335239, 182720, 242552, 172091,
    20461, 385231, 360812, 377390, 22837, 89957, 328516, 311392, 343573, 59468, 393409, 392355,
    173885, 280876, 246019, 346156, 193085, 343648, 373796, 165483, 60557, 9583, 196380, 364261,
    24279, 216232, 232558, 333249, 385297, 184994, 77421, 340407, 358913, 219759, 330246, 394267,
    227591, 345722, 78211, 269828, 388135, 366934, 93098, 280744, 377179, 61169, 277542, 277556,
    277572, 207944, 354374, 382898, 377239, 138637, 52511]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 3, 4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [267836, 100638, 34346, 78783, 93932, 52555, 69686, 128468, 34779, 310123, 69696, 37536, 10129,
    68234, 94103, 38819, 69808, 114834, 48228, 64571, 284613, 260993, 123115, 78960, 49304,
    205427, 10475, 247950, 136258, 28453, 53966, 103491, 161504, 196106, 11195, 168419, 70290,
    12774, 48969, 166267, 236567, 158562, 181280, 4870, 79681, 49579, 1396, 124592, 108810,
    310441, 70540, 52867, 150892, 169597, 61796, 36023, 103316, 112414, 294145, 55639, 13049,
    189167, 242166, 35630, 300083, 110060, 206558, 244009, 209214, 140694, 101984, 82564, 273064,
    55814, 72457, 293274, 73722, 223048, 169285, 309145, 152664, 36629, 109033, 218432, 361646,
    362001, 97079, 236964, 394275, 375389, 118478, 314017, 379578, 376746, 387874, 192657, 384756,
    238783, 392535, 384381, 329440, 100396]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 7, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [3, 66316, 34346, 52555, 100643, 34739, 93932, 104191, 26816, 10213, 69808, 68269, 49278, 78788,
    39581, 114834, 124449, 115574, 208157, 48248, 37931, 68234, 10475, 94837, 147155, 49137,
    285636, 210739, 70780, 108798, 103087, 43668, 79681, 100983, 61796, 169847, 62232, 107940,
    35630, 82564, 137600, 84127, 136258, 53966, 1396, 161504, 1119, 163794, 52867, 112569, 11195,
    188303, 293226, 294145, 12774, 166267, 72249, 117987, 261965, 55740, 46450, 278173, 65481,
    223048, 344153, 38400, 5125, 17753, 152126, 383067, 248657, 9513, 392881, 156491, 265008,
    60572, 216333]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 5, 8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [49200, 267836, 37520, 100638, 69686, 260684, 93962, 52555, 78783, 10213, 204, 128468, 208513,
    210, 94103, 104074, 298914, 103087, 68234, 94266, 64571, 63963, 312791, 49304, 68388, 377300,
    48969, 166267, 109726, 46416, 53966, 103491, 100983, 12309, 49579, 196106, 12325, 12004,
    150888, 300571, 79940, 169597, 61796, 167023, 55639, 272467, 175884, 325266, 35630, 14094,
    110060, 29826, 209214, 365488, 212225, 140694, 107445, 233768, 242374, 55814, 278173, 65481,
    16861, 73722, 55923, 140903, 3390, 153398, 218432, 361646, 15886, 362001, 47077, 304628,
    236964, 156437, 384756, 66149, 161195, 370485]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 7, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [49200, 3, 267836, 34346, 69686, 10213, 204, 100638, 93962, 94266, 124449, 78783, 279276,
    115632, 205437, 114834, 125523, 94103, 266475, 103491, 100983, 269888, 161504, 158292, 115727,
    55639, 272480, 175884, 291540, 325266, 116355, 212225, 82564, 46450, 65481, 73722, 15886,
    82758, 360774, 225240, 245856, 348287, 225374, 225428, 349762]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 5, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [3, 50, 34346, 93971, 78788, 26636, 66781, 26816, 205437, 10207, 10213, 208157, 124492, 45775,
    27159, 124449, 10411, 27289, 34596, 26741, 242107, 69921, 103087, 26883, 139825, 49278,
    254326, 179225, 28291, 311029, 243161, 331054, 123061, 210739, 287375, 11882, 100752, 10367,
    94837, 68306, 115574, 236329, 94877, 161327, 79044, 27206, 282314, 109418, 95044, 27015,
    94339, 43676, 109256, 260814, 302495, 64579, 104263, 42640, 129886, 303128, 360396, 158093,
    95636, 28260, 163777, 294000, 158010, 48599, 115856, 44052, 266475, 28125, 112302, 28703,
    187045, 299197, 96245, 103285, 100983, 108358, 160792, 368551, 112283, 1119, 101570, 101069,
    80393, 208182, 79805, 357758, 84336, 209004, 45426, 180530, 130379, 272600, 12428, 315712,
    158207, 112513, 39390, 70837, 158252, 205695, 158292, 29299, 260907, 150935, 149933, 272512,
    80929, 136951, 293226, 130139, 375287, 218194, 1907, 200074, 185781, 211537, 159091, 235700,
    163132, 2256, 54430, 161932, 95844, 84449, 17859, 82564, 365455, 55740, 226659, 165992, 65153,
    15884, 139147, 331704, 311685, 74097, 53979, 136446, 161504, 270034, 290029, 12325, 95622,
    1159, 124924, 11252, 286170, 266676, 193926, 116639, 255870, 294145, 130440, 12774, 205739,
    109701, 82086, 159134, 325266, 194074, 188131, 273003, 311137, 72249, 217820, 109810, 218235,
    152256, 190024, 168614, 389138, 127088, 124717, 151692, 244044, 270157, 327207, 176125, 46450,
    236658, 45531, 223411, 198610, 392833, 5406, 74468, 304492, 278173, 126214, 65481, 272955,
    351657, 38400, 131063, 189898, 143523, 218117, 15765, 164717, 46583, 62393, 361647, 123798,
    293528, 137537, 136892, 16019, 331551, 212091, 30424, 103836, 50289, 149979, 123897, 73991,
    85863, 62011, 5064, 143718, 103481, 62046, 5125, 55554, 201529, 271427, 152118, 103872,
    190585, 273749, 381674, 305126, 44920, 383067, 392709, 286038, 213082, 149540, 223845, 202050,
    218864, 367486, 383678, 57154, 19678, 394299, 344748, 263267, 305803, 148285, 358085, 365764,
    219028, 213909, 394312, 305915, 230832, 296159, 41597, 287568, 106507, 360774, 240060, 321018,
    332916, 245856, 343573, 287599, 378363, 168077, 173885, 280876, 361871, 225374, 343648,
    319860, 257626, 174485, 392881, 156491, 394330, 108211, 184867, 216243, 336843, 385297,
    216333]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [66316, 34400, 34368, 34739, 93932, 107, 64038, 100643, 38931, 68269, 10003, 114834, 26995,
    103403, 107829, 486, 259579, 39581, 10475, 95279, 195236, 66344, 298961, 205400, 125523, 535,
    100660, 79147, 70780, 39521, 125632, 11195, 211519, 188233, 79849, 106965, 220471, 235276,
    150788, 35858, 260866, 163794, 161525, 284660, 27965, 11570, 205901, 116080, 124959, 228144,
    320450, 249730, 209140, 101391, 372228, 338113, 73649, 105172, 84127, 347861, 157949, 79681,
    80102, 11827, 1817, 80600, 163890, 169245, 235153, 44823, 169847, 211061, 193550, 329636,
    13133, 104955, 304306, 170241, 43149, 239689, 170797, 163639, 212313, 228386, 317771, 300464,
    212726, 4217, 29105, 262193, 179951, 206761, 97079, 341043, 294381, 228305, 45596, 105215,
    206194, 164815, 394239, 365564, 362338, 394342, 311222, 392263, 344295, 125326, 383588, 18685,
    378932, 392584, 394361, 133672, 319743, 247493, 358878, 9583, 364261, 24279, 314313, 77421]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 3, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [102999, 100633, 66316, 220089, 34400, 310124, 34739, 100643, 107, 169412, 287960, 94566, 68269,
    63129, 26995, 248849, 298961, 486, 94849, 39581, 70480, 10003, 100660, 69941, 95279, 45305,
    104547, 259579, 195236, 109187, 125197, 70780, 189309, 1034, 205400, 106965, 10475, 151023,
    284660, 44105, 266541, 211519, 114834, 157945, 123529, 226554, 27965, 11570, 143039, 211061,
    105425, 84127, 5241, 300184, 272043, 80527, 163794, 1520, 125760, 28251, 61722, 163890,
    169245, 105266, 64809, 369120, 81004, 288062, 124959, 228144, 112969, 193550, 30887, 35630,
    372228, 104955, 343680, 228386, 125886, 28646, 190509, 262193, 171070, 97079, 331337, 294381,
    105215, 153581, 159581, 38575, 194487, 392263, 378932, 344490, 251366, 319743, 392907, 194698,
    365900, 194729, 225240, 394381, 155599, 265010, 9583, 265033]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, 1, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [267836, 38931, 285425, 260746, 34787, 293736, 94266, 204, 66344, 114834, 69941, 112098, 199221,
    205400, 28453, 147127, 298961, 45303, 103243, 452, 136258, 259579, 115632, 125523, 235266,
    95279, 42738, 266541, 79849, 79147, 279276, 150962, 268107, 188233, 272703, 312791, 196007,
    261033, 39543, 115761, 11432, 54035, 11780, 221099, 124959, 112606, 220471, 322770, 106965,
    35900, 70937, 80102, 287234, 1599, 125632, 269888, 29281, 11827, 11502, 161525, 169245, 82800,
    272528, 81004, 253900, 195367, 255686, 80662, 193550, 242017, 320450, 249730, 71359, 128843,
    372228, 104955, 15006, 40803, 143839, 273387, 239689, 278099, 212726, 4217, 376091, 73722,
    28646, 200569, 132352, 29105, 55351, 190509, 131282, 82758, 394239, 354220, 383588, 378932,
    218904, 274497, 394361, 237788, 228474, 319743, 341910, 354242, 155305, 225240, 348287,
    179805, 207739, 33699]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 3, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [102999, 100633, 34400, 285425, 27045, 204, 193335, 34739, 61664, 260746, 107, 287960, 169412,
    94266, 147127, 64038, 248849, 94566, 26999, 69941, 298961, 68269, 272335, 702, 535, 112098,
    45303, 103243, 103403, 287973, 293736, 125523, 199221, 95279, 115632, 10003, 42738, 266541,
    279276, 300184, 70780, 189311, 35900, 261033, 261017, 39521, 226554, 70983, 11432, 169245,
    272703, 128843, 190509, 272043, 287235, 1599, 125632, 260866, 125760, 28251, 39543, 115761,
    268107, 123529, 161525, 44103, 54035, 11570, 64809, 81004, 288062, 255686, 124945, 228144,
    112969, 272467, 177355, 317590, 160841, 2872, 71359, 13133, 116729, 273363, 212313, 343680,
    105425, 153233, 73722, 200569, 393426, 5609, 212665, 206782, 16010, 123836, 82758, 304969,
    105214, 55533, 153581, 325321, 378932, 393537, 394395, 237788, 241152, 354242, 225240, 247493,
    155599, 128349, 179801, 33699, 265010, 265033, 361173, 174697]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 1, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [49200, 3, 267836, 69686, 50, 37520, 100638, 27045, 27159, 204, 10207, 93971, 10213, 129143,
    66781, 93962, 78783, 45775, 298961, 235266, 38924, 103087, 69788, 150305, 279276, 157949,
    302491, 125120, 64579, 259579, 242107, 139833, 123061, 260746, 303758, 94266, 280969, 115632,
    34596, 79849, 11780, 94103, 103491, 260842, 287234, 115856, 79940, 158419, 37911, 115727,
    222184, 272467, 279605, 82114, 54430, 28467, 39390, 1599, 269888, 150768, 101570, 80393,
    95636, 28121, 112302, 161525, 205695, 115838, 71075, 79805, 205869, 169245, 150933, 249730,
    2077, 169673, 55639, 12428, 96440, 64995, 325266, 116355, 101407, 290148, 35604, 13133, 29744,
    3017, 162122, 143861, 239689, 163639, 327207, 3042, 170831, 140397, 261621, 255912, 126190,
    212028, 4217, 241307, 110169, 65481, 73722, 322770, 178373, 218432, 29105, 304913, 15886,
    83914, 206782, 47077, 177480, 82758, 304967, 237912, 360774, 377390, 330084, 155305, 89957,
    225240, 339210, 155396, 245856, 109129, 348285, 173885, 280876, 328971, 225374, 207739,
    165483, 349762]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [45163, 169396, 205400, 210, 49304, 66344, 103173, 128498, 266475, 150557, 163747, 39273, 12309,
    49579, 290991, 112373, 187436, 29689, 178000, 170241, 126114, 65161, 366188]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 7, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [78788, 26636, 205437, 10367, 34346, 124449, 360396, 210, 66344, 205400, 103173, 266475, 39273,
    80527, 115943, 187436, 29689, 2872, 178000, 46450, 65161, 360761, 354242, 360796, 245803]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 5, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [45163, 169396, 282303, 205400, 210, 277855, 299101, 360396, 103173, 124449, 115933, 39273,
    66328, 49579, 1112, 266475, 63684, 115943, 112373, 187436, 29689, 14884, 2872, 101384, 161905,
    178000, 126114, 187154, 360761, 275918, 245803, 377401]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 7, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [26628, 69921, 282303, 10367, 34346, 169396, 210, 124449, 360396, 39273, 247941, 103173, 53979,
    12309, 260954, 80527, 70716, 266475, 115943, 82928, 2872, 161905, 126214, 275918, 245803,
    247493]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 5, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [3, 102999, 34346, 50, 26628, 43855, 285425, 27045, 204, 26816, 10207, 10213, 26753, 161247,
    239548, 27159, 103087, 139833, 68306, 124449, 243495, 260746, 61664, 26741, 34596, 293736,
    94266, 298961, 112098, 254324, 27329, 125523, 10283, 199221, 331054, 26999, 123061, 147125,
    148676, 272335, 702, 210739, 100752, 69941, 247941, 69921, 260814, 45303, 103403, 10367,
    43676, 94660, 42738, 199548, 115632, 360396, 282303, 94837, 27214, 150305, 279276, 64946,
    103243, 95044, 79044, 79147, 70209, 266541, 236329, 11948, 312791, 452, 300184, 64579, 299011,
    109256, 158008, 70645, 236313, 100983, 53979, 80527, 115943, 128843, 108358, 39521, 209417,
    115856, 150768, 158093, 266475, 226554, 70983, 208816, 79805, 169245, 187045, 150933, 272703,
    136951, 193532, 272467, 315712, 82265, 260842, 160792, 70916, 261033, 112283, 48599, 1599,
    269888, 95359, 163835, 53887, 70716, 35111, 268107, 80393, 28125, 112302, 205695, 11432,
    208182, 44103, 54035, 68388, 28733, 357758, 205891, 84336, 288062, 124945, 38199, 136650,
    130440, 205739, 205942, 82928, 272480, 2872, 13133, 338097, 14917, 212028, 190509, 273593,
    62509, 72711, 103872, 103285, 294000, 35900, 43911, 28336, 1308, 290029, 28102, 125760,
    206228, 29281, 39543, 115761, 161525, 111863, 11076, 128738, 149933, 266676, 272528, 221099,
    188273, 81004, 143012, 3802, 255686, 45426, 130139, 375287, 180530, 82834, 193550, 242017,
    321432, 95578, 279605, 64995, 71359, 325266, 116355, 54430, 101407, 35604, 188141, 233715,
    304306, 17854, 273363, 239693, 17859, 312749, 303278, 31238, 17930, 3042, 116907, 273676,
    180973, 46450, 96841, 153233, 212726, 140397, 226678, 241266, 376091, 278173, 126214, 241307,
    110169, 65481, 73722, 149086, 131063, 250693, 261705, 200569, 212600, 393426, 5609, 46583,
    29104, 304913, 15884, 123794, 381379, 212665, 65234, 131282, 179947, 261820, 16010, 137537,
    136892, 97068, 16019, 291727, 273251, 82758, 84092, 103836, 73972, 105214, 55533, 62011,
    147570, 270858, 103481, 186747, 152118, 325321, 74232, 84315, 213082, 354220, 220584, 352189,
    341315, 86804, 218864, 367486, 218904, 57154, 274518, 237788, 303371, 319743, 202646, 241152,
    355019, 182800, 383304, 287568, 134036, 106507, 360774, 245803, 314060, 89949, 225240, 394406,
    90118, 22916, 245856, 176468, 292902, 289331, 280876, 346156, 328971, 225374, 276564, 33699,
    394424, 307643, 349762, 392881, 211375, 364263, 276752, 184867, 349873, 216292, 174697]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, 1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [49200, 267836, 69686, 93971, 205437, 45775, 78788, 287375, 242107, 27015, 125120, 302491,
    93962, 259579, 79849, 11780, 287234, 157949, 196007, 39390, 95636, 162122, 365455, 163639,
    327207, 255910, 223411, 4217, 65153, 322770, 83914, 206782, 50289, 155305, 348285, 238257,
    173885, 361871, 207739]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 3, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [49200, 267836, 93971, 205437, 248849, 45775, 287973, 287375, 302491, 27015, 26883, 128496,
    10003, 157945, 196007, 112513, 39390, 136446, 290984, 95636, 205839, 205869, 71316, 294484,
    4101, 273026, 151692, 365455, 327207, 212313, 343680, 105425, 261623, 223411, 73628, 206782,
    123836, 139147, 50289, 360812, 109129, 23099, 238259, 247493, 128349, 337259, 66052]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, 1, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [49200, 267836, 69686, 44733, 93971, 45775, 287973, 242107, 302491, 37520, 210, 39273, 94103,
    259579, 11780, 93962, 157949, 287234, 290984, 101570, 79940, 115727, 79849, 280969, 39390,
    260954, 82114, 161905, 290148, 112708, 4101, 162122, 329991, 163639, 327207, 261621, 255912,
    322770, 206782, 168033, 109129, 238257, 247493, 76655, 394447]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 3, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [49200, 69686, 93971, 287375, 79564, 163075, 287973, 27015, 175749, 10003, 128496, 260992,
    94768, 157949, 39390, 95279, 205869, 272043, 260954, 136446, 139355, 161504, 1441, 205839,
    266598, 161905, 290148, 228205, 294484, 4101, 15055, 84509, 72334, 143231, 273024, 329993,
    151692, 212313, 40236, 261623, 255910, 132707, 294984, 73991, 281100, 360812, 109129, 23099,
    238257, 66052, 285200, 281427, 361173, 38716, 77518]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, 1, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [3, 93899, 102999, 100633, 10003, 26636, 107766, 48479, 27159, 63111, 10159, 260719, 205588,
    243484, 157808, 161247, 34644, 26816, 103087, 52613, 161230, 208647, 169412, 26995, 108735,
    193350, 94353, 479, 359, 26741, 48502, 27015, 157945, 123092, 38849, 94320, 10367, 43676,
    205609, 287960, 79375, 64579, 210739, 187414, 260814, 300184, 266387, 34877, 49360, 94959,
    211463, 70019, 109486, 248849, 228031, 42778, 189481, 1034, 236313, 222456, 287347, 266541,
    317522, 235468, 360396, 287973, 211519, 199548, 37920, 236329, 11882, 288018, 39325, 284655,
    128545, 222528, 42659, 210926, 360383, 287375, 28543, 226554, 95279, 70645, 158008, 61706,
    129529, 42640, 294033, 28125, 35044, 35858, 112283, 48599, 290984, 158093, 1627, 266473,
    70983, 108368, 163777, 35834, 136446, 70879, 70706, 127399, 64946, 68388, 294000, 12325,
    125760, 12025, 70546, 205839, 187045, 272043, 39126, 38099, 45292, 163835, 1141, 39543,
    260842, 160792, 112513, 160800, 42721, 161504, 37946, 71676, 54319, 290113, 194055, 321348,
    116257, 222828, 169627, 211824, 5335, 82265, 346186, 301871, 369120, 221099, 382680, 189640,
    330336, 84336, 81004, 130121, 239618, 130440, 321432, 127738, 211753, 280976, 286828, 348624,
    36239, 81183, 378290, 35335, 197590, 2612, 104660, 223192, 344050, 84360, 48280, 201652, 2154,
    315712, 71359, 158562, 163141, 116729, 64809, 266676, 136519, 2323, 357758, 272703, 40576,
    2369, 299155, 272546, 5314, 136951, 3802, 348780, 292424, 180530, 218194, 82823, 112969,
    29469, 327168, 96245, 136650, 178073, 72803, 81154, 189289, 13706, 2707, 177329, 13800,
    116248, 49752, 2077, 341067, 299207, 39991, 82928, 2872, 127792, 81379, 164107, 360442,
    128843, 167308, 107426, 3042, 143308, 127312, 268678, 56335, 66552, 198712, 127482, 281033,
    116967, 66570, 212580, 131032, 131063, 279923, 4847, 170502, 67559, 387371, 83785, 83823,
    17259, 14586, 46583, 15884, 123794, 117850, 190490, 361659, 153458, 110316, 261820, 140519,
    84092, 85863, 62011, 85452, 117909, 30534, 285465, 103481, 55558, 340106, 330393, 240524,
    103872, 130277, 288062, 46732, 29384, 40620, 80655, 96226, 36112, 124945, 241214, 81769,
    270064, 266943, 127510, 2590, 360415, 284816, 147471, 15006, 137069, 273347, 280812, 167144,
    273026, 273052, 329993, 131758, 102027, 150089, 50700, 190078, 360492, 169993, 105425, 46450,
    348518, 125886, 65450, 242374, 96885, 299284, 50785, 241258, 112812, 255419, 255748, 40290,
    83544, 149086, 105711, 46515, 17119, 83670, 304347, 105717, 309126, 284896, 271611, 250693,
    170466, 189898, 55945, 193807, 167557, 393426, 15789, 181137, 98224, 334599, 212665, 350392,
    45571, 304956, 123836, 51140, 137537, 16019, 200625, 331337, 205816, 50304, 152959, 129519,
    73972, 54731, 14683, 144519, 132750, 44338, 63493, 141066, 153581, 38575, 303084, 153587,
    334612, 123517, 74241, 344226, 193562, 360505, 29911, 286968, 17854, 31179, 247185, 143214,
    178134, 95978, 151641, 131702, 43149, 221383, 239693, 17859, 159234, 72362, 256068, 357177,
    123738, 15157, 273059, 117662, 212313, 304417, 113165, 268671, 348071, 190392, 280143, 83420,
    83429, 140397, 40917, 5406, 254718, 311192, 4830, 50218, 144170, 209653, 132247, 143541,
    331722, 3500, 31606, 15765, 186606, 65675, 249785, 325062, 281697, 378139, 83954, 30366,
    103836, 62484, 85384, 29216, 335681, 126410, 30622, 5166, 137856, 86267, 18516, 198817, 98578,
    394454, 218682, 86331, 237240, 274021, 344306, 56631, 190981, 144917, 300801, 392855, 305215,
    341341, 327548]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [322939, 317899, 86458, 5824, 5855, 393556, 86804, 335918, 394473, 63855, 331919, 202031,
    394481, 242514, 270638, 267338, 269007, 334656, 350404, 344490, 357522, 148145, 305461, 19418,
    315289, 367486, 241496, 360210, 57152, 6590, 394503, 367500, 362696, 310827, 138003, 57223,
    138034, 394522, 382719, 102465, 118577, 331380, 332030, 394532, 394548, 394562, 237751,
    274530, 303352, 354811, 87273, 237788, 352360, 394587, 318033, 138078, 274581, 274595, 111977,
    394602, 208586, 20102, 325334, 211272, 254754, 32407, 213884, 365788, 182638, 327718, 323293,
    283154, 263404, 382748, 354439, 323320, 365869, 274703, 394614, 355019, 149654, 251541,
    296159, 6824, 394628, 196315, 388380, 194729, 134062, 287056, 118958, 187711, 263550, 74700,
    159624, 364239, 296344, 263641, 323526, 228546, 360575, 221292, 164867, 344868, 394653,
    323660, 256674, 394657, 360591, 346317, 7099, 253210, 394686, 183073, 344970, 352738, 176318,
    231362, 235569, 88791, 361474, 394695, 253675, 88800, 313830, 88870, 231503, 283631, 183518,
    291119, 306495, 361329, 306513, 21958, 114419, 360666, 112005, 257067, 58794, 360698, 377538,
    154725, 196968, 154746, 361761, 336314, 328185, 394715, 394722, 89214, 328255, 346411, 173174,
    33185, 120006, 264178, 354708, 360730, 59123, 279951, 110852, 394744, 7988, 75823, 394765,
    324034, 110867, 394774, 332798, 225088, 363197, 324093, 107645, 183930, 192489, 89585, 383154,
    394797, 227391, 394807, 332824, 215154, 283788, 257287, 378394, 360761, 360774, 324130,
    366099, 363261, 360796, 360812, 361277, 360858, 240060, 225240, 371440, 247465, 240081,
    238087, 394818, 179211, 351287, 128231, 301121, 343561, 309954, 114517, 8473, 285840, 285183,
    168051, 103955, 302822, 394846, 8578, 394852, 76545, 287605, 243040, 394866, 247493, 90438,
    394381, 360869, 240606, 394894, 192626, 269232, 238339, 264474, 392355, 386833, 242627,
    360896, 108193, 289528, 345483, 394910, 257467, 361020, 220976, 276355, 316863, 361033,
    394920, 215738, 376818, 9301, 361832, 393623, 311926, 388056, 346527, 203822, 23798, 301208,
    316963, 394930, 260451, 210415, 187585, 376833, 184596, 60191, 337259, 337272, 345617, 328971,
    165397, 328998, 225372, 292866, 225382, 333136, 377432, 342447, 388672, 343829, 333152,
    232328, 178911, 99800, 33725, 66078, 60470, 342475, 204151, 24150, 24187, 329012, 329056,
    385005, 265010, 45699, 211375, 24241, 359625, 378772, 276752, 378561, 361173, 361194, 336843,
    361209, 225634, 174697, 9916, 100061, 361216, 336848, 185023]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [48107, 34346, 50, 107, 34400, 157752, 63129, 196404, 285625, 193335, 26753, 220089, 42536, 535,
    180175, 123061, 26883, 445, 61664, 140001, 34739, 94837, 10487, 10411, 107781, 27206, 125197,
    702, 199659, 94849, 94566, 68269, 124449, 199499, 39154, 270567, 69921, 79044, 34583, 34938,
    317006, 95161, 48861, 100752, 49278, 38871, 45362, 11570, 115632, 34447, 112123, 272008,
    104263, 79206, 193371, 279276, 302495, 1716, 327126, 125656, 268076, 136320, 80501, 1520,
    189545, 108358, 368551, 95105, 142163, 129993, 101088, 158260, 64930, 266484, 161375, 247993,
    201025, 261033, 107070, 290029, 1159, 123529, 169226, 112302, 1196, 112321, 205695, 28703,
    271379, 147268, 272600, 159091, 12428, 82138, 340648, 180618, 304246, 268548, 100983, 35056,
    158219, 287235, 80527, 1608, 115761, 10951, 44805, 266598, 217928, 272512, 243140, 255686,
    228144, 136552, 1921, 30805, 130379, 226770, 71803, 199866, 340959, 65299, 304015, 325266,
    43065, 95844, 151461, 55740, 16677, 165992, 379435, 38400, 38439, 17211, 261765, 201381,
    50289, 302659, 181612, 68808, 294016, 260866, 1119, 95240, 12010, 108868, 44081, 109998,
    80393, 299011, 1238, 105266, 255659, 190326, 293226, 180430, 294145, 198556, 101198, 272467,
    109701, 317590, 112352, 35630, 81431, 46433, 143785, 300433, 292482, 137131, 294323, 82564,
    270029, 220559, 343680, 16648, 84601, 273678, 180973, 45531, 273402, 223398, 279637, 223411,
    101465, 15258, 212538, 195336, 144120, 286863, 218073, 200569, 364404, 344170, 273220, 113404,
    147518, 56053, 304605, 201363, 50264, 49011, 66858, 319357, 179393, 190474, 322644, 131243,
    170542, 171070, 152909, 109046, 255980, 256013, 41251, 331551, 16063, 187539, 270821, 294984,
    97163, 73991, 16188, 30499, 311685, 262248, 149388, 5647, 159581, 55575, 194366, 182009,
    315784, 86345, 126499, 149540, 393537, 244583, 376274, 32176, 333784, 351710, 374739, 394955,
    393827, 393481, 389589, 394395, 344773, 263267, 133810, 305803, 365764, 375648, 349073,
    256562, 283239, 381878, 219386, 313958, 332838, 275942, 394970, 22916, 245856, 238145, 110962,
    392382, 376796, 102819, 282273, 328845, 377745, 203922, 276510, 393975, 393300, 179801,
    276564, 394988, 33699, 343648, 361888, 24081, 297633, 156491, 108211, 265033, 156536, 186339]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [48143, 69629, 285608, 208157, 78788, 205400, 242107, 38763, 93971, 107872, 310732, 243161,
    331054, 66781, 61595, 311429, 199221, 27790, 311029, 45305, 211476, 48219, 26960, 69937,
    70759, 104547, 259579, 39581, 64448, 10475, 179225, 124616, 44105, 193474, 310124, 42513,
    109187, 293943, 49568, 189309, 247977, 35447, 111549, 68234, 199714, 44665, 101069, 109418,
    30887, 322225, 40309, 181533, 97079, 217532, 12122, 261017, 95331, 71060, 163794, 61722,
    95636, 272419, 150935, 193926, 143039, 81341, 177046, 220167, 235700, 209510, 194074, 128813,
    2964, 82296, 143230, 74468, 73530, 278198, 68752, 315107, 15849, 62393, 326871, 330361, 82759,
    84127, 218173, 143718, 149093, 325321, 393705, 194487, 392748, 331559, 142522, 148285, 306930,
    380752, 155599, 128351, 307442, 312568, 339421, 321331, 9598, 372375]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [285608, 78788, 48452, 242107, 26648, 93971, 199374, 38763, 340523, 243161, 48219, 68234, 61595,
    176931, 27790, 260737, 45305, 104547, 109187, 70759, 64448, 199420, 199221, 310124, 45775,
    10283, 26960, 44627, 124616, 115716, 28437, 45933, 268083, 35447, 330157, 42513, 196463,
    279560, 28065, 49568, 44665, 61722, 28544, 48618, 286170, 109418, 95703, 254922, 136656,
    220506, 220167, 235700, 241001, 319444, 83365, 15237, 68752, 218433, 337392, 97079, 111549,
    30700, 12122, 261017, 150861, 70827, 124517, 70638, 69225, 13520, 322225, 177046, 169263,
    189167, 322565, 212525, 83502, 292947, 73530, 326644, 41161, 236285, 315103, 153337, 131117,
    241397, 315107, 261434, 96039, 131226, 330361, 322661, 82759, 117896, 84127, 29211, 17645,
    97191, 149093, 152101, 197825, 57305, 393494, 331559, 389615, 148289, 367549, 380752, 66748,
    388608, 283961, 242262, 395007, 128351, 345502, 395022, 328794, 203783, 264792, 372375,
    156669, 91692]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [48143, 69629, 78788, 27045, 285425, 293736, 10207, 242107, 34596, 107826, 93971, 310732,
    107872, 112098, 272335, 199374, 311429, 331054, 61599, 69941, 199221, 254326, 147127, 243161,
    45775, 94266, 11329, 39583, 176931, 163075, 204, 10283, 298961, 70759, 95044, 48219, 303866,
    247977, 217532, 109256, 124616, 44103, 199714, 66479, 35900, 261017, 11432, 79805, 169245,
    28437, 193939, 81399, 325321, 28065, 189311, 139355, 95331, 279583, 71060, 1507, 101069,
    70837, 272419, 115716, 11095, 286170, 260907, 109418, 69225, 116061, 288087, 255870, 294140,
    81709, 81091, 205739, 81341, 220165, 235700, 209510, 54430, 128813, 82296, 273373, 218250,
    124717, 262050, 73509, 74468, 40309, 236285, 5611, 15849, 190509, 82758, 304969, 105214,
    55533, 96086, 248616, 143682, 167645, 194487, 392265, 197825, 392748, 41498, 145729, 327629,
    142522, 148285, 305915, 41597, 380752, 343573, 66052, 184867, 69304]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [40, 340523, 27045, 107826, 52699, 204, 112098, 293736, 199420, 68234, 69941, 94266, 298961,
    310124, 199221, 115553, 272335, 39583, 163075, 128496, 312154, 104547, 95044, 279562, 10283,
    70759, 45933, 303866, 247977, 44627, 109256, 128730, 1507, 330157, 81399, 282303, 35900,
    139355, 279583, 70837, 44767, 79805, 784, 196463, 322710, 220167, 200291, 42922, 42513, 28065,
    261017, 1093, 70827, 28102, 11432, 151053, 70638, 11076, 115716, 11095, 260906, 193939,
    288087, 254922, 177046, 279605, 220506, 2862, 164079, 201112, 54430, 112452, 112708, 82296,
    143230, 124717, 128899, 262050, 212525, 83502, 68747, 140903, 84995, 131117, 212395, 137494,
    68752, 315107, 105214, 143706, 50356, 152101, 158895, 325321, 287495, 376301, 392748, 41498,
    191214, 336035, 305915, 41597, 314060, 380752, 388608, 23320, 203783, 60578, 372375, 69304,
    156645, 156669]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [126913, 63950, 93949, 34346, 9955, 107, 157752, 63129, 48452, 193335, 303, 107826, 52699,
    310124, 78860, 279562, 26960, 64448, 104052, 150299, 38869, 293756, 111545, 199374, 26883,
    445, 94837, 34739, 42536, 340523, 107789, 111326, 53452, 112123, 458, 100752, 94768, 11021,
    199659, 100772, 42513, 175749, 104547, 11888, 783, 260737, 124449, 199420, 199221, 193371,
    94849, 80009, 535, 44627, 287209, 784, 124529, 803, 282344, 327126, 101039, 176931, 63588,
    128496, 42690, 45933, 94559, 27790, 287317, 1716, 37953, 95331, 44767, 161375, 28437, 279276,
    302495, 209417, 28520, 35084, 1608, 128730, 70827, 12010, 101088, 28544, 10951, 199738, 11126,
    261033, 158219, 107070, 1520, 112321, 70638, 260906, 138768, 14868, 104425, 28065, 64865,
    261017, 287235, 80513, 150768, 290029, 101012, 169226, 48618, 64930, 44805, 266484, 294279,
    255686, 378817, 1921, 272600, 196463, 220167, 82138, 81371, 44217, 83365, 12122, 368551,
    52811, 260866, 279583, 150861, 62098, 112302, 150987, 158292, 176007, 266598, 13421, 217928,
    188265, 140205, 223128, 268500, 13520, 228144, 30797, 254922, 130379, 55597, 211640, 50014,
    38223, 151392, 346541, 361620, 12822, 151427, 206351, 68583, 250287, 71707, 82025, 236520,
    63363, 272467, 12428, 220506, 340648, 164079, 189167, 43065, 113121, 126098, 149191, 16648,
    42922, 16685, 84625, 65426, 45531, 273402, 83502, 44297, 15237, 38439, 41161, 375458, 68752,
    261771, 126313, 38487, 147867, 17671, 50364, 131557, 158895, 316732, 30700, 108762, 294016,
    1119, 45389, 115761, 123529, 199770, 36016, 195268, 255659, 149049, 243140, 180430, 242017,
    45312, 193672, 28802, 185813, 116335, 317590, 82175, 199252, 112452, 112708, 268332, 241001,
    164138, 104926, 322565, 218233, 72285, 136775, 299510, 212214, 14401, 36468, 143230, 137131,
    116864, 190367, 85631, 229915, 327212, 304326, 218302, 143325, 236658, 125901, 212525, 149212,
    112797, 223398, 372254, 229950, 50890, 108423, 195876, 147745, 63432, 351650, 144122, 286863,
    218077, 132141, 188529, 294859, 147822, 131117, 152665, 200569, 364404, 301971, 85008, 241397,
    212395, 137494, 315107, 31631, 152827, 261753, 66858, 5611, 218433, 190474, 96039, 131226,
    29146, 109046, 15978, 31740, 181159, 256013, 55439, 330361, 341048, 117896, 147564, 38527,
    161031, 29211, 55535, 171258, 281100, 311685, 262248, 17645, 143682, 123458, 363971, 97191,
    227885, 152101, 74171, 163954, 118309, 141179, 182009, 315784, 18571, 393537, 373944, 171732,
    369713, 255104, 237665, 274390, 145576, 87174, 323173, 57305, 389589, 263130, 391247, 106188,
    20073, 331559, 395032, 389615, 148289, 365764, 44928, 197891, 375513, 383304, 352542, 393010,
    361452, 283363, 325967, 330464, 388459, 57987, 231038, 258735, 341778, 313637, 199015, 183799,
    203279, 296905, 374990, 234394, 376654, 275808, 257212, 22400, 328309, 313958, 297026, 332838,
    275942, 314060, 363274, 391868, 318503, 394970, 336380, 66748, 388608, 90553, 395054, 392382,
    195058, 282273, 257497, 393576, 385398, 328794, 203783, 207691, 328915, 23868, 215929, 340567,
    225396, 60383, 24081]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [48107, 285608, 50, 108707, 38763, 242107, 26648, 26753, 27255, 196404, 38820, 243161, 27206,
    34400, 45305, 68234, 123061, 317006, 220089, 290860, 163731, 114834, 69921, 109187, 293957,
    205547, 315696, 199499, 124616, 64694, 10487, 272000, 63280, 124517, 205695, 193926, 130304,
    217756, 169263, 38400, 98308, 97079, 312154, 95325, 147227, 80224, 108868, 1159, 61722,
    142806, 268083, 12643, 101198, 109701, 236567, 325266, 102045, 82564, 84601, 180973, 188348,
    165992, 212538, 221419, 105737, 304605, 179393, 171229, 170542, 393481, 240013, 344773,
    263267, 142516, 309624, 45013, 102819]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [40, 69622, 50, 78775, 26648, 108707, 27038, 301584, 69875, 205395, 69332, 26692, 35173, 114834,
    37583, 38820, 69819, 68234, 44576, 10659, 272289, 94661, 252755, 26852, 142076, 285627,
    109187, 70214, 312154, 115553, 108868, 48898, 142806, 281643, 351627, 150442, 268083, 2346,
    12643, 188303, 149149, 52964, 101198, 262350, 299071, 240976, 147227, 35980, 80361, 63280,
    123236, 80224, 79634, 79629, 150904, 124517, 284659, 14718, 193926, 44823, 29453, 286943,
    200950, 353862, 288109, 111416, 303995, 109701, 55670, 167121, 320701, 136801, 29965, 312972,
    262050, 188348, 40862, 273101, 185970, 38400, 3340, 266814, 110244, 84127, 4976, 347860,
    55574, 117333, 288485, 5802, 141234, 191138, 305477, 187225, 224655, 327895, 389072, 75672,
    225044, 330230, 243273, 68091]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [111268, 48107, 40, 50, 27038, 26753, 293736, 69622, 43570, 112098, 123061, 78775, 109256,
    95044, 285625, 10283, 68234, 37583, 142163, 35056, 125639, 108868, 281643, 205695, 11076,
    38152, 293226, 376059, 200048, 208852, 286943, 180973, 262050, 212538, 38400, 170485, 105214,
    68806, 287495, 149540, 392748, 351710, 283194, 327744, 381878]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [111268, 40, 68, 69622, 27038, 69736, 43570, 108707, 78775, 293736, 26753, 301584, 271397,
    129690, 37583, 193322, 338, 114834, 10487, 112098, 10659, 52579, 282303, 142076, 27940,
    179232, 130086, 12643, 149149, 112660, 43911, 95120, 270032, 35980, 70803, 80361, 63280,
    48898, 44081, 49713, 142806, 281643, 205695, 284659, 193926, 127014, 38152, 293226, 286943,
    205739, 200950, 1994, 111416, 143839, 189750, 325787, 84601, 180973, 262050, 286985, 40862,
    3150, 241276, 196193, 266814, 170485, 333764, 163264, 4976, 170577, 282622, 347860, 55574,
    68806, 117333, 358097, 349123, 296273, 309745, 389072]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [48107, 48143, 50, 34346, 157744, 34631, 27045, 285425, 293736, 193335, 196404, 26753, 10213,
    48887, 260264, 180175, 10487, 107789, 34938, 123061, 783, 107826, 140001, 34596, 61664, 204,
    112098, 199221, 94266, 688, 175749, 125523, 10283, 298961, 94566, 61599, 124449, 254326,
    147127, 94768, 272321, 199499, 69941, 79044, 70209, 94837, 79206, 39583, 176931, 34583,
    272008, 95044, 125656, 303866, 260992, 112168, 49270, 69921, 312791, 66357, 109256, 46122,
    115632, 163075, 100752, 247941, 44627, 79896, 247977, 48861, 282303, 128496, 217532, 193371,
    53979, 279276, 150737, 64940, 272365, 53887, 205695, 299011, 150935, 193939, 199714, 66479,
    70916, 261033, 261017, 80513, 95105, 142163, 206228, 189545, 112302, 205869, 266484, 28437,
    236429, 147268, 205739, 208888, 340959, 81399, 100983, 108358, 35900, 189311, 107070, 199241,
    139355, 27940, 95359, 290029, 1507, 129993, 196139, 35111, 115943, 1832, 1196, 79650, 208816,
    79805, 271379, 11076, 11103, 161375, 69225, 193905, 130293, 294140, 208852, 211742, 304180,
    198556, 272467, 176047, 13954, 220165, 209510, 304246, 241003, 268548, 189832, 322644, 273593,
    199983, 62509, 325321, 28065, 128714, 28095, 269888, 1093, 279583, 71060, 150768, 70837,
    49608, 11044, 11502, 80393, 158260, 112321, 11432, 167023, 285712, 29319, 255657, 293226,
    255686, 376059, 288087, 170699, 82834, 242017, 95578, 177046, 186684, 279605, 82138, 186912,
    55650, 180618, 65299, 304015, 54430, 112352, 43065, 112708, 200291, 4101, 82296, 273373,
    218250, 162140, 72349, 124717, 190054, 279345, 220559, 84601, 128899, 273678, 180973, 262050,
    15187, 125901, 137246, 233770, 53101, 73509, 83502, 362153, 129210, 126216, 278179, 65481,
    212538, 4774, 4798, 30201, 382930, 131113, 17211, 301995, 261434, 18054, 5611, 280163, 190509,
    170542, 278220, 381379, 65234, 152909, 15978, 250544, 82758, 304969, 187539, 270821, 294984,
    113512, 97163, 105214, 30472, 152971, 17591, 262248, 144536, 143682, 143706, 97187, 270858,
    5647, 112853, 152100, 68808, 194362, 84315, 167645, 133086, 315784, 144859, 395056, 149540,
    395086, 243406, 218864, 133529, 392748, 381763, 218904, 351710, 374739, 237717, 327629,
    344704, 394395, 211236, 344773, 224167, 148303, 222108, 57619, 283194, 305915, 383304, 381878,
    287568, 296195, 219386, 275942, 314060, 324272, 22916, 23099, 395100, 245929, 110962, 23320,
    349684, 346156, 203952, 276564, 377763, 66052, 197246, 372375, 69304, 281427, 77518]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [111268, 40, 107, 285625, 311429, 535, 11329, 270567, 104259, 34447, 10411, 452, 48219, 111549,
    209417, 1520, 158903, 44767, 44805, 176012, 266598, 1238, 272432, 188273, 212144, 125848,
    3087, 45531, 74468, 40309, 195336, 38439, 286863, 236285, 309034, 302659, 311685, 96086,
    248616, 392265, 237307, 197825, 341315, 18893, 145576, 241152, 311779]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [111268, 40, 27038, 107, 285625, 535, 34400, 270567, 34739, 34447, 63588, 104259, 43570, 104547,
    45933, 784, 260906, 111545, 1520, 44767, 266598, 42922, 16677, 45531, 97870, 212525, 38439,
    286863, 315103, 375458, 311685, 96086, 163954, 182009, 237301, 287497, 376301, 336035, 283239]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [111268, 27038, 107, 270567, 103243, 136392, 11329, 34447, 27329, 48219, 452, 94660, 148676,
    111549, 70759, 209417, 266598, 39390, 158903, 108868, 268469, 272419, 54035, 185746, 1238,
    136448, 107289, 270053, 272432, 188273, 3087, 97870, 218312, 195336, 236285, 28647, 309028,
    136877, 3431, 236921, 69062, 227835, 136892, 331551, 16108, 237301, 341315, 18893, 145576,
    145729, 360312, 274518, 303371, 382964, 241152]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [111268, 40, 27038, 10025, 107, 535, 11329, 34739, 104259, 68, 129690, 66381, 37583, 104547,
    784, 43570, 111549, 125639, 95120, 169226, 176012, 260906, 79821, 45933, 185746, 266598,
    136448, 270053, 272528, 188273, 189994, 42922, 3073, 97868, 286863, 315103, 136879, 375458,
    96086, 237301, 197825, 127143, 18893, 145445, 251527]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [111268, 48107, 40, 27038, 34346, 68, 69622, 285425, 180175, 293736, 193335, 107, 26753, 303,
    63129, 43570, 78775, 535, 199221, 279562, 340024, 10487, 268008, 66357, 109256, 111545,
    104259, 63588, 193371, 104547, 34739, 107789, 124449, 107826, 94454, 112098, 79821, 95044,
    61664, 45933, 784, 37583, 52811, 254351, 125639, 35084, 95120, 281643, 79650, 266484, 260906,
    255686, 189994, 242017, 205739, 100983, 108358, 28065, 268214, 195835, 261033, 261017, 80513,
    209417, 290029, 1520, 129997, 206228, 169226, 150987, 11076, 11103, 266598, 136448, 285712,
    69225, 29319, 369332, 180797, 293226, 376059, 81724, 170699, 254922, 222745, 55597, 272600,
    286943, 180973, 42922, 262050, 15187, 125901, 3073, 97868, 65078, 189832, 212525, 362153,
    129210, 108423, 286863, 315103, 188529, 131117, 375458, 147564, 105214, 55535, 96086, 170577,
    304657, 347860, 112853, 152101, 68806, 163954, 182009, 315784, 287497, 149540, 18893, 309474,
    234128, 213504, 376301, 392748, 369713, 274390, 351710, 383500, 197891, 283194, 336035,
    381878, 296195]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [34400, 157752, 285625, 34583, 50, 123061, 125656, 129690, 199420, 310124, 37953, 142163, 66381,
    53887, 150935, 268500, 294140, 30797, 211640, 16685, 212538, 381763, 41498, 171816, 393805]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [9955, 34448, 310124, 129690, 142076, 199420, 37953, 458, 142163, 80009, 66381, 150299, 80625,
    49713, 284659, 176007, 268500, 30797, 211640, 16685, 30234, 241397, 262984]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [157744, 94837, 312791, 34583, 50, 129690, 34448, 123061, 125656, 66381, 70209, 37953, 142163,
    53887, 1832, 49713, 299011, 185746, 150935, 270053, 294140, 304180, 273678, 197825, 381763,
    171798]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [9955, 34448, 312791, 310124, 129690, 567, 104377, 125656, 37953, 123061, 53913, 66381, 380,
    80625, 142163, 28208, 53887, 1164, 284659, 270053, 268500, 95708, 294140, 80672, 30797,
    211640, 278026, 30234, 365757, 381763, 171798, 393805]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (1, 0, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,7,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,5,8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,3,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,1,8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,7,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,5,8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,3,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,3,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,1,8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,1,4) (1,1,0) R02.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-1,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-3,8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (1,0,3) (7,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-5,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (1,0,3) (5,-7,8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-1,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-3,8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-1,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (1,0,3) (3,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-5,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-7,8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-3,4) (1,1,0) R02.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (1,0,3) (1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,7,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,5,8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,3,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,1,8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,7,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,5,8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,3,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,3,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,1,8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,1,4) (1,1,0) R02.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-1,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-3,8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-5,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-7,8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-1,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-3,8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-1,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (1,0,3) (-5,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-5,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (1,0,3) (-7,-7,8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (1,0,3) (-3,-3,4) (1,1,0) R02.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (1,0,3) (-1,-1,2) (1,1,0) R02.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (1,0,3) (0,0,1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo8.R02.PosZ
