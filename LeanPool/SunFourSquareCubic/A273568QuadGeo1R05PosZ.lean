/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R05Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R05.PosZ
/-- Packed bitset 0 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask0 : Nat := sunMask% [
  "f7fff7326ea3b26ea3726ea2326ea3g12/776fb2326faf3a6eef326fa2ff6eb2326fa2ffffff3feeaf326e",
  "ff3f6eaf36fea6777ff7f6fe66ef6eef666e66766ee666fe77g18/6e6e6f6e6e66ffffff777ff7ffffff6f",
  "ee6ff77ff7666e6g12/72a6af2a22eff622ef2322afe3b3bf3ffffffa22af2f22af22afeffa22af2f22afb",
  "222af2ffffff6feeff622af2223eff66fef6777ff7b2aa23b22e23faeabf322aa3g12/322a6b322b23ba2a",
  "2fbaafabf32a23f22af3ffffff3faa6f32aa2f766e6f36ba23777ff7222ab2a22ef2f22ba2b22aa2222aa2",
  "ffffff22aae2f22ab23b3bbf62faf2f22aa6g12/6feeefe66ee6362affffffff777fff26fa2ab73f3ffe2a",
  "2f362aea263a2affffff2e2a2a2f2a2b2f2a2ffffffff62aae262eaaffffff2fae2fe66e6e2e6a2f272aaa",
  "777g10/32f2f632e2f7b2aef633fafffffff6bfa2f632b2f6b2a2f632a2ff33a2fff2eafffffff6ffa2fff",
  "ffff6f2a2f676f6ff7g11/2ae2efaaa2afffffff3bbbffffffff3fb2af2af2afaaa2ff2aa2af6fe6ff2fea",
  "affffffffaa2ff6ae2af6aa2ff6ee6e7f7fff6f6eefab2f2febeaaf3f2aaf2b2f2fffffff2b2a2f6bfa3ff",
  "befaf2b2a2fff7eff2b2aafffffff2faa2fffffffafaaafabeaaf77fff7ffffffaafeaa63fa2272fab2f2f",
  "b2fffffffeefeee3ffb332afa2f6efe66f2faf2aafaabffffff2ffa2f23fa26ffffff2ffa22777ff7232ab",
  "2a3fe33efaabbffffffa32a32ffffff232f722b2a722b2a3f232a32fb2aff676ef6ffffff2faa3fe3fa322",
  "32a7ff3aaf2777ff73a2a22bf2e22722a72322aa2322aaafffffff2ab22322af23a3a2f322a62f22af2322",
  "aafffffff3faa2fb22a22322b2f3f2e22fffffffbfeaffffe3fffffffff7eeg14/37e2ff3fe2ffbff3ff77",
  "e6ff3fe2ff77g13/3ff3ff3ff3ff6ffffffff7fff7fbff32affeb2effe22b3feb2f3fe22g10/a6a7fe2abb",
  "fe2ffffffff3ffaffbfeaaffffffbffe6fe3fea2a7fe2fa3ff22f7fff7f27af6ffffff626ef2f36ef2626a",
  "f2ffffff22fff6ffffff2a6fff226af6fa6af2666effffffff2ffaff337bf3226fff226ff2777ff7ffffff",
  "b22f22722bf2322baf3aeb22ffffff322b22322f2f3a2b2ffffffffaabaaf22ba2ffffff7fefef322b223a",
  "2f2f362ba2777ff7f33f33b37f33626f32ffffff222f32ffffffaaafbaffffff2a2f3f222f72f32f32623f",
  "b2ffffff6faf3f222f32262fff222f32ffffffaafeefabfeafeafaefbafaafaafaafffffffbaffafaafaaf",
  "aafaaffffffffafaafaafaag13/aefaafaafaefbafafff77ff7ffffffe22f2e62af22722ba266ff66g12/7",
  "26b226a2b2ffffffff62b2f622bf2ffffff6fab2f722bf2faabaf622b22g108/"]

/-- Packed bitset 1 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask1 : Nat := sunMask% [
  "77fff7326ea3b26ea3726ea2326ea3g12/776fb2326faf3a6eef326fa2ff6eb2326fa2ffffff3feeaf326e",
  "ff3f6eaf36fea6777ff7f6fe66ef6eef666e66766ee666fe77g18/6e6e6f6e6e66ffffff777ff7ffffff6f",
  "ee6f777ff7666e6ffffffff7fff72a6af2a22eff622ef2322afe3b3bf3ffffff222af2f22af22afeff222a",
  "f2f22afb222af2ffffff6feeff622af2223eff66fef6777ff732aa23b22e23faeabf322aa3g12/322a6b32",
  "2b233a2a2fbaafabf32a23f22af3ffffff3faa6f32aa2f766e6f36ba23777ff7222ab2a22ef2f22ba2322a",
  "a2222aa2ffffff22aae2f22ab23b3bbf62faf2f22aa6g12/6feeef666ee6362affffffff777fff26fa2ab7",
  "3f3ffe2a2f362aea263a2affffff2e2a2a2f2a2b2f2a2ffffffff62aae262eaaffffff2fae2f666e6e2e6a",
  "2f272aaa777g10/32f2f632e2f7b2aef633fafffffff6bfa2f632b2f6b2a2f632a2ff33a2f7f2eafffffff",
  "6ffa2fffffff6f2a2f676f6ff7g11/2ae2efaaa2afffffff3bbbffffffff3fb2af2af2afaaa2ff2aa2af6f",
  "e6ff2feaaffffffffaa2ff6ae2af6aa2ff6ee6e7f7fff6f6eefab2f2febeaaf3f2aaf2b2f2fffffff2b2a2",
  "f6bfa3ffbefaf2b2a2fff7eff2b2aafffffff2faa2fffffffafaaafabeaaf77fff7ffffffaafeaa63fa227",
  "2fab2f2fb2fffffffeefeee3ffb332afa2f6efe66f2faf2aafaabffffff2ffa2f23fa26ffffff2ffa22777",
  "ff7232ab2a3fe33efaabbffffff232a32ffffff232f722b2a722b2a3f232a32fb2aff676ef6ffffff2faa3",
  "f63fa32232a7ff3aaf2777ff73a2a22bf2e22722a72322aa2322aaafffffff2ab22322af23a3a2f322a62f",
  "22af2322aafffffff3faa2f322a22322b2f3f2e22fffffffbfeaffffe3fffffffff7eeg14/37e2ff3fe2ff",
  "bff3ff77e6ff3fe2ff77g13/3ff3ff3ff3ff6ffffffff7fff7fbff32affeb2effe22b3feb2f3fe22g10/a6",
  "a7fe2abbfe2ffffffff3ffaffbfeaaffffffbffe6fe3fea2a7fe2fa3ff2277fff7f27af6ffffff626ef2f3",
  "6ef2626af2ffffff22fff6ffffff2a6fff226af6fa6af2666effffffff2ffaff337bf3226fff226ff2777f",
  "f7ffffffb22f22722bf2322baf3aeb22ffffff322b22322f2f3a2b2ffffffffaabaaf22ba2ffffff7fefef",
  "322b223a2f2f362ba2777ff7f33f33b37f33626f32ffffff222f32ffffffaaafbaffffff2a2f3f222f72f3",
  "2f32623fb2ffffff6faf3f222f32262fff222f32ffffffaafeefabfeafeafaefbafaafaafaafffffffbaff",
  "afaafaafaafaaffffffffafaafaafaag13/aefaafaafaefbafaff777ff7ffffffe22f2e62af22722ba266f",
  "f66g12/726b226a2b2ffffffff62b2f622bf2ffffff6fab2f722bf2faabaf622b22g108/"]

/-- Packed bitset 2 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask2 : Nat := sunMask% [
  "fffffff7fffff76fffff7ff77f7g21/776feg15/efffffefeg14/77fffffffeff7fff7g20/6fffff7g64/7",
  "7g125/7ffff7fff7bfbffffffbffbf3bfbg37/bbbfbffbbfbg12/3bbfffffffff77fff7g12/affeffff2ff",
  "2bb3ffbg19/77ff7g14/afaeg12/7g23/7g11/b7fffffffbff7ffbg41/bbfffffbbffffff3fffbfffffffb",
  "ffbbff7g222/7fffffeeffff6ffffffbffbf3bg20/effeg17/effffeg21/bfbaffabeaff7g11/bfffbffff",
  "bf37ffbfbg18/7ffff7g13/bfbfbbffbfbffffff3ffbbff3ffbfffffff3fffb3fffffff7fffff7ffffffbf",
  "fbg24/7f7g17/bg15/7fbg10/bbg23/6fafff7bf3fffbg20/766eg20/bffbbfffffff3ffbbfb37bbbfafba",
  "fbf7fb3fffffffffefffffebfffffffff7g25/eg14/bfeag20/3ffbffbffeg28/ef7g24/e7fe6g17/affff",
  "ebbg21/eag27/6ff2ff7ffbg39/bfbffefffffffffbg17/bffff2g20/3ffabbbg22/67f6g14/bbfafffffa",
  "ag12/b3bf3fbfbfafffbfaag20/effeg44/effffffffeg12/7fff7ffeffff6feff6g12/afffeffffffffbg",
  "22/eeffeg14/bffefffffeg19/bbffffbfffffff7fffffffffe72g33/766fe6g14/ebafffabfaffffff7fb",
  "fff73bbfbfffbaff22bbag108/"]

/-- Packed bitset 3 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask3 : Nat := sunMask% [
  "fffffff7fffff7g10/7g66/7g239/7g112/effeg68/7g23/7g12/7g10/7g59/7g253/eg54/effffeg24/eg",
  "32/7g66/7g29/7g70/7g37/efeg106/eg53/eg21/7ffffffffeg82/eg23/eg82/eg124/7g84/effffffffe",
  "g19/eg202/7g131/"]

/-- Packed bitset 4 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask4 : Nat := sunMask% [
  "fffffff7fffff76fffffffff7g24/77g17/efffffefeg14/77fffffffeg98/77g130/7ffffbg11/bffbfbg",
  "39/bfffffffbg12/bbg10/7ffff7g12/affefffffffffb3g22/77ff7g14/affeg12/7g36/7g13/bg41/bg1",
  "4/bg11/bffbg226/7fffffeeffffeg11/7g42/effffeg21/bfbefffbg16/bfffbfffffff7ffbg20/7ffff7",
  "g15/bfbbffbfbg16/bfffffff3ffff7g13/7g34/7g35/7g12/bg24/efag10/bg47/bbg10/bfffffbbbfffb",
  "g17/efffffebfffffffff7g42/eg21/3ffbffbffeg82/efbg21/eg34/7g57/bg17/bffff7g24/bbbg22/77",
  "f7g15/bfffffffbbg13/7ffffbfbfbfffbg71/eg21/7fff7ffeffff7ffff7g121/7g34/777ff7g15/bbfff",
  "bbfbffffff7fffff73bbfbfffbbffbfbg110/"]

/-- Packed bitset 5 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask5 : Nat := sunMask% [
  "g452/aff2g44/bg377/eg54/effffeg27/eg21/bffffff3g70/bg12/bg20/bg47/bg29/bg23/efaffffff3",
  "g71/bg11/bg15/ebg52/eg24/bfffffeg30/7g46/effffebbg22/ag27/eff2fffffbg44/eg32/ag20/bffa",
  "ffbg41/bfeffffffag20/bfaffffffag20/effeg44/eg38/eg120/eg57/efffbffaffffffffbfffffbffbf",
  "fffaffffffeg108/"]

/-- Packed bitset 6 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask6 : Nat := sunMask% [
  "fffffff7fffff7g77/7g36/eg207/bfbffffffbffbfbbfbg38/bbffffbbfbg13/bbg27/affeffffbff3g25",
  "/7fff7g14/afaeg48/b7g56/bg13/bfffbfffffffbfffbg232/eg59/eg26/bfbffffbg16/bfffbffffbf3f",
  "ffffbg23/7g15/bfbbffbffffffffbffbbffbffbg11/bffffffff7fffff7ffffffbffbg44/bg28/bbg23/e",
  "faffffff3g25/7g34/bffffff3ffbbfbffffffffbg10/efffffebg52/eag20/3ffbffbg31/ef7g25/7ff7g",
  "17/affffebbg22/bg76/bfbffefffffffffbg43/bffafbg23/7g18/bfffffffaag13/7ff7fffbfbfffffbg",
  "21/effeg44/eg200/7g15/bbfffbbfbffffffffbffffbbbfbffffbffbfbbg109/"]

/-- Packed bitset 7 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask7 : Nat := sunMask% [
  "f7ffff77fff7ff6ee7776eef777ff7g12/77fff7f7efefffffff77fff7ffeeff77ffefffffff7fffff7f7e",
  "ff7f7g19/e6fffffff76e6g41/7ffffffff77ff7g14/7fffff7f7g117/7ffffefffffe7ef7fafaff333bf3",
  "g12/767eff32bff3ffffffbbbffbffbafff2faf3ffffff3fbbff7efeff777fff3fbbf7ffffff66eff6eeee",
  "f6f3bbb3f3bff7g12/66efe6f2aff2ffffff73fff3ffaafeg12/7fffffeeeeee37bbfffffffff7fffff7ff",
  "7g14/7bbg18/7fbfbf7bg14/bbbff7g10/bfbf3fffffffbffb3fffbg221/7fffefefefefefeffbffbfff7g",
  "15/efff6fefff7g16/effff7eefffffffbfbf3fffffffbfbfbfbbffbf7g11/eefeefe7faf27ffbf3g12/ee",
  "feee3ffff3ffffff7ffff7fffafabefaabffffff3ffbbfffffeeffffff3ffbb7f7ffffe7fffeffffffefeb",
  "bbg19/7ef7eefef7ffffffff3bf3bfbebfff7fffeffffffbfbf3ffffffff3bb7ffbbbff777ffffeefeeff6",
  "ee6f33b73bbbbfbg13/6ef7632bg10/33f73ffffff323aafffffff3ffbfffe6e6e333bff3f3f37g10/efff",
  "feg10/7g18/e6fffff6ffffffff7ff7ffbfeaff77g19/7ff3ff7ffffffff7ffffffff7fffffffeffe2af7g",
  "22/efffeeg13/bffaffbfeaaffffffbfff7g11/7g14/6g17/37ff7g13/6fff6g13/77ff7fbebfag12/bffb",
  "fffffffff37fffbb7ff7777g10/e6ff6732ffe73g16/766f6632ef6g14/baffeff3fa6ffffff7fffff7eef",
  "6e3f3f3f7f3fb7g17/7666ffeg18/eeeffeg12/333ff3fbaffaf23g11/bfff6f6ffe373fff3b3ff7ffffff",
  "eeffefeffeeffafaefbbfbg15/effffaeffeg14/bfaafbffaag14/efefffffffffbfbg218/"]

/-- Packed bitset 8 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask8 : Nat := sunMask% [
  "g14/6effffeeg28/efeg15/eeffffffeg13/7f7fffff7g29/eg71/7g144/bffbffbfbg19/3fff3g15/bfff",
  "ffbfbg19/7ffff3ffbf7g12/effeffffbffbf3bg22/3bff3g14/affeg43/7g17/7fbg41/bg14/bg11/bffb",
  "g226/7fffffefffefeg11/7g21/eg20/eg16/bfffffffffbfbffffbffff7g20/bfb7ffbfbg18/3ffff3g15",
  "/bfbbffbfbfffffffffbbg13/3fffb7g11/efffffffffbfbg24/eg20/bg27/3fb7g18/effeffffffbfbg51",
  "/aag22/bffffffbg11/effffeg10/7g25/eg16/eag26/3ff7g28/efbf7g22/eg26/efbffffffbg48/77g44",
  "/eg12/bg17/bf7ff7g20/bfff73g22/33g18/bfffffffbg13/7fffff3f3fbf7fbfb7g20/eg47/affbffbg1",
  "1/bfff7fffff77ffff3fbff7fffffffeffeg14/bg22/ag20/eeffffeeg247/"]

/-- Packed bitset 9 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask9 : Nat := sunMask% [
  "g15/efffffeg20/7g26/eg20/7ffeg237/efffffffff7fafafffffbfbg12/77fffff3fff3g19/efafbffff",
  "ffbfffff7ffeffffffff3ffbf7fffffff7fffffffff7fbfffbf3g17/7fff7f3fff3g61/7g17/7fbg25/bg1",
  "5/bg14/bg11/bg239/effffffbg28/eg20/eg32/bbffff7g11/eefefffffafa7ffbfbg18/3ffff3g15/efb",
  "bffafbfffffffffbg14/3ffff7g23/bg19/7g53/3fbfffbfbg125/eg53/eg27/3g28/effefff7g22/eg28/",
  "bffffffbg30/7g17/7g45/eg12/bg12/7ffffbg24/bfffff3g16/77ffff33g40/7fffff3fffff7g23/eeg5",
  "1/bfeg16/7fffff7g30/efeffbffbg20/ag23/bffag27/bg220/"]

/-- Packed bitset 10 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask10 : Nat := sunMask% [
  "f7fffff7fff7g13/7g23/7g78/6f7g214/bffff3bf3g19/3bff3g14/bbfffffbfbg24/bffbf7g15/effffb",
  "ffbf7g23/3bffbg14/affeg18/efeeeeg19/7g17/7g44/bg13/bfffbfffffffbg229/7fffffffffeg13/7g",
  "21/eg20/eg14/bfbfffffffffbfbfffbbg25/bf3fffbf3g18/bffff3g15/bfbbffbfbffffffbffbbg13/bf",
  "ffb7fffffff7g14/bbg28/7g31/bg12/bbg16/eeffeff6fffff7f73g24/b3g22/bfffafffffffbg12/bfff",
  "fbfffbg16/eg10/7g40/bfeag26/bg31/e7ff7g22/eg21/bffffeabg56/7ff7g38/effeg12/bg17/bfffff",
  "ff7g17/2g27/bfeg17/bfffffffag15/ef6fbfbfbfffffbg21/effeg43/baffbg14/bfffffffffbfbfffbf",
  "fff7fffffffeffffeffeefffffffbbg22/eeg25/eeg14/efeg230/"]

/-- Packed bitset 11 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask11 : Nat := sunMask% [
  "g15/ef7fffeg47/eg23/eg35/eg201/efffffefefffafafff3fbf3g19/2fff3g15/efff6faf3g12/7efeg1",
  "1/bf7fffffff7g11/3fbfbf7g23/3fffbg15/bg27/7g11/7fffff7g65/7g10/bg11/bg246/bg49/efffffe",
  "g27/bffff7g11/eefeffeffafa7ffbf3g18/7ffff3g15/afabffafbfffffffffbfffffffefffffffffbf7f",
  "7fffff7g89/3fbfffbfbfffffffffefffffffff6f7fff7g24/7g23/76g23/7g25/eg53/efff7g23/3g11/7",
  "g16/effefef7g22/effffeg13/bfffffffefaffffffbg30/6g17/3fff7g41/eg12/bg18/bffff7g17/7fff",
  "ff7g65/7fffffbg29/66fffeg43/bfffef6g16/6ffffefffffffbfff7ffffffefffffeffefffafbffbffbg",
  "20/eeg25/eg15/efeg11/bg218/"]

/-- Packed bitset 12 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask12 : Nat := sunMask% [
  "ffffff5ff5ff4ffcf44ff4fcfff4f54ff4f6ffffffdff5f77ff5f4ffffff5ffff5fff4fc6ffeffcffcfcdf",
  "f7f56ff4fcfff7ff4ffffff7f5fdcff5fffffcf5f7f4f4c7fcf5g24/e7f4f4dffdfde7fff6d7f4f4ffffff",
  "dff5f5f7fffff7f7ffcff7f4ffffff5fffff5ff5f5fbf9f9f3f1f153f1fbffffffd7fdf5f3f3f357f5fdd3",
  "f5f113f1f173f1f53ff3f393f3f177f5f59ff9ff7ff7f53bf3f3cefdff6efcf442f0f822f2f3f3f4f2ffff",
  "ffc6f4fcf2f1f0aaf8fc93f5f1ffffff12f0f08ff0f193f1f166f4f45ff5ff2af3f293f5f9c6f5ffcef4f4",
  "d2f5f082f4f5eff4feffffffc6f4f4aafdf0f2f4f4ffffffcaf4f0faf6f08ff4f0d7f5f1e6f4f497fdffff",
  "ffff97f1f956f5ff4ef4fff6f2fa86f0f907f1fafffffff6f4fc26f5f946f4fcfffff92ef2ff26fafe1ff3",
  "f997f3ff76f6fe17f1ff8ef3f8f3f1f3ffffff4ef4f642f0f30af0f3g12/d7f4f626f1f202f8f617f5f302",
  "fff202f0f30ff1f293f1f3eeffff17f1ff0afff29bfff9cefdffcefcfecaf9fc8af8f98bf8ffffffffeefc",
  "fcaaf9f89bf9fddffdfdg12/8ffff99bf9fdeefcfc9ff9ff8ffbf813f9f146f5ffcefcfc52f8f82ff2f143",
  "f4f2ffffffcefdfc22f1f08af8fc57f5f546f4f48af8f82ff2f2d3fff366f4f4ffffff0af3f05ff3f3f7f7",
  "ff4efef6c2f2f202f2f3f3f2f2ffffffc6f6f622f7f202f2fff3f7f70bf2f20ff2f30ff2f2dffbf366f6f6",
  "ffffff0bf3f233ffff5ff5ff5ff5ff53f1ffffffff13f1ffffffffd7f5ff33f1ff13f1ff13f5ff9bf9ff13",
  "f5ff1ff1ff93f1fffffffff7f1ff1bf3ff57f5f546f5ff4ff4f446f4f4cefcfdeffefeffffffe6f6f667f5",
  "f446f4fe57f5ff46f5f446f4f54ff4f4ffffff66f6f457f5ff4ef7f413fff146f5ff4ff4f44ff0f002f0f1",
  "13f1f3ffffffdff5f522f1f012f0f513f5f102f0f05ffff54ff0f4d3f1f167f4f417ffff4ef7f493f3f3c7",
  "ffffcff4f6cbf0fa83f0ffabf2f2fffffffff6feabf9faa3f1f793f5ff93f0ff83f0f2cff0f69bf1ffe7ff",
  "ff97f1ff8ff3faf7f7f7f7f7ff6ff6f6ffffff23f2f703f0f2g12/abf9f803f0f433f7f303f1f0ffffff8f",
  "f8f893f1f9ffffff57f9ff0bf3f013f1f14fffff4ef4f442f0f0f2f0f10bf0f2ffffffc6f4f42af1f002f4",
"f413f5f1cafff80af4f0aff1f0dff5f566f6f637f7ff0af3f013f1f146f5ff6ef7f642f1f843f5f1g12/quadGeo1R05PosZ_c6",
  "f5f422f1f0faf3ff13f7f103f1f802f1f00ff1f0f3f3f366f5f417f1ff4ef7f413f1f1c7f5ff4ffcf452f0",
  "f006f0ff8bf8faffffffc6fff622f1f002f0f513fff3ffffff02f8f00ff0f293f5f176f4f5fffffffaf7f0",
  "g108/17fff1dffdffdff5f55ff1f117f1f193f5f7fffffffffdfd33f1f113fff757f5f5fbf1ff13fff11ff",
  "9f193f1f177f5f537f1ffdff7f5"]

/-- Packed bitset 13 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask13 : Nat := sunMask% [
  "g15/ef6fffefeg23/7g23/eg17/7fffefeg13/7ffffeg12/7fef6g30/e7g10/eg30/7g118/7bffffeeffff",
  "eefef66afafaf3fbf3g19/2fff2eag16/76faf2fffffffffbf36efef77ffffffbfbf7f3fffff7fffffffff",
  "7f3fff3f7fff7g13/7fff7fbfff3f3g15/7fffff3g11/7fffff7b7g11/7fffff6ffffeffeffffffffb7fbf",
  "bg18/a6fffbeg11/affaffe7fefeffffffbffbfffefefeb7g11/3g11/effff72feff7bfbg15/7ffff66fff",
  "f62ffff77ffff67fffffefbg11/bffeefffff7fffffbfffffbg10/eefeffeafffebbfbfbg18/affffabbg2",
  "8/bffbffeefeffbffffffffbff7bffff7ffffffffefefbfffb7ffff7g18/bffff3g12/7ffef6fffefag11/",
  "7g13/bffff7g11/eefefeeffafa7ffbf3g13/7fff726fff226fffffffff72ffafafffaf3fffffffffbff6e",
  "fef6fffffffffbf7f3g17/bfbg21/7ffffb3ffffb3fffffbg22/bg12/7fbfffbfbff77fffff6fffffffef6",
  "f7fef6g19/7fff77fffff76g10/77fff676feg15/efef677fffffffff773ffff67ffffeffef66ffef233ff",
  "f3g17/72ffff233ffff33fff333fefa7ffff7g11/36ffef637g11/3ffffefffffeffef6effefeb3g22/aff",
  "ffaf3fffff7ffffb3ffffaffefbffffffbg24/7fffff7g16/b3fbf7g24/e7fffff7fff7a3fbf2g12/bffff",
  "bfffffff7fffffbfff773g10/eeffff72fffff3g17/7ffff2affff22g10/ebfffffeg16/6effff3g12/bff",
  "ff6effffeeffff66fffef7fff7g30/33ffff23fffe26g16/6efff67g10/77bffffe7ffffeffef772faf6bf",
  "fbg15/7ffff26fff633ffff33fff7ffffff2ffef6g12/7efef7fffffffbfff7g108/77g15/7fffffff7fff",
  "7g18/33fff333fffff7fffffbffff77fff7g11/bffffff37fffffffff7"]

/-- Packed bitset 14 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask14 : Nat := sunMask% [
  "g15/efeg53/eg21/eg230/7g24/3fbfbg19/ag23/6fafbfffffffffbff7ffefffffffffbfbfffffffff7g1",
  "7/7g17/7fffffbg46/bg12/7fffff7g61/bfff7g154/eg35/effffeg33/bffeefeg20/7ffffffffeffffff",
  "ff7g44/efffffeg32/7g11/eefefeffffff7ffbfbg18/7g17/2ffafafffafbfffffffffbfffffffeffffff",
  "fffbfff7g41/7g53/7fffffbfbfff7g41/7ffff7g23/76g49/effffffff3bg22/7g17/3ffeff7g17/6ffef",
  "fb7g11/7ffffeg17/b3g22/effffeg12/b3fffffffeffffffffbg30/7g16/b7g40/e7fffeg25/7fffffbff",
  "ff7g89/7fffffbg23/eeg53/3fffe26g16/6ffffeg12/7fffffefffffeffeffffffffbffbg20/eeg43/eg1",
  "22/77g23/7g22/73g17/bffff7g24/7g10/"]

/-- Packed bitset 15 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask15 : Nat := sunMask% [
  "g71/eg21/efeg18/eg59/eg149/7fffffeg18/bfbfbg19/bffffeag31/bff6ffefffffffffbg100/bg26/e",
  "g53/ag17/bfffeg125/bg53/bg31/bffeffeg11/bffffffff7ffffffffefeffffff7g44/efeg36/7g12/ef",
  "efefffffffffbfbg18/7g17/3ffafag15/bg17/bfffbg47/bg11/bg41/bfbg73/eg36/7fffff6g10/effff",
  "ff3ffffbg18/7fffff3fffffbffffb7ffefag17/b6ffefebg12/bffffeffffffffeffffffffbbg22/effff",
  "efbg10/bbg16/bg50/bg39/bfffbg145/bffff6g53/3bfffffbfffeg18/6eg16/7bffffeg17/bffbg20/6f",
  "ffff7bffff3bg28/7g125/7g47/7bffff3bg33/bffffffbg11/"]

/-- Packed bitset 16 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask16 : Nat := sunMask% [
  "g33/6fefffffffff7g23/7feffffffeffefffff7ffeffefefff7g11/7ffeg50/7ffffffffeffffeg15/7g1",
  "1/7fffff7g14/7ff7g17/bfbg13/bffff7g12/bf3fbffffff7ff7ffbbffff7ff7g11/7fffff3ffefffff6f",
  "feg17/6fag18/effbfffff7g14/effefffff3ff6ff6fe7ff7g104/bg14/3g11/7g29/7g11/7g11/3g11/7f",
  "ffff3fffff7g15/bf3fffffffffefeffffffff3bg22/6fffff2ag10/6g11/6ff7ffbff7ffeefffffff7fff",
  "ag16/effefefffffffbfffbg25/bfbg20/effffffffbffeffefefffffffffbg15/efefeffffff7ffffbfff",
  "6feg18/bffffefffffffff6feffffff7ff6ffffffff7ff6fffffffffef7fffff7g13/effffffbffffbg15/",
  "7ff7g17/3ff6fbfffffffff6fffffffffefeg11/7ffbbg13/7g38/bbf7ffbbg23/bf7g11/bfffbf3fffff7",
  "fffeffff7g20/efefffffffff7ffffffffeefffefff7fffffffeffffff6ffeffffffff6ef6fefffffffef7",
  "ffbfffff6fffff6ffffeffffff3ffffbfffffbg12/7fffff3fffffbffffb2ffffaffffff6g10/b6ffffe3g",
  "12/bf3ffefffffeff6fefffffffbfffffbf3fafffffffff7ffebfffefffffffff7ffbbf3ffffffffeff6ff",
  "bbf3g17/3fffff7g11/7g17/7g15/bfffffbfbfffffffffbfffbg17/bg127/bffff7effff7ef7ffffffff7",
  "bfffbg19/bfffeffffffbbfffffbf7feffffff7ff7ffffffff7ef7ff3ff7fffef7fffff3ffeg41/efffffe",
  "ff3g20/eff7fffff7g128/bg14/7g15/bf7g14/7bffffbbfffffff7g21/bf7fb7ff7ffbg11/"]

/-- Packed bitset 17 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask17 : Nat := sunMask% [
  "g45/7g23/7feg21/efefff7g14/eg59/eg20/7g11/7g41/bg20/7g14/3g14/bfffff7ff7g20/eg26/6feg5",
  "1/bff6ff6fefff7g237/efeffffffff7g23/6fffff3bg10/eg20/7ffeefffffff7g33/bfffbg25/bg31/bf",
  "feffefefffffffffbg19/effffff7g46/eg84/7g17/7ff6g21/efeg11/7fffbg13/7g45/bg41/bf3g127/e",
  "ffffff3ffffbfffffbg12/7fffff3fffffbffffb7ffffag17/bffffffbg12/bf3ffeffffffff6fffffffff",
  "bfffffff3fafffffffff7ffeffffefffffffff7ffbbf3g14/bbf3g23/7g11/7g51/bfffbg145/bffff7fff",
  "fffff7ffffffff7g24/bg10/bbfffffbf7feg18/7efffffff7fffef7fffff7ffeg41/eg275/"]

/-- Packed bitset 18 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask18 : Nat := sunMask% [
  "g33/6fefffffffff7g23/7ffffffffeffefffff7fffffffefff7g11/7ffeg50/7ffffffffeg20/7g11/7ff",
  "fff7g51/bffff7g12/bf3ffffffff7ff7ffffffff7ff7g17/7ffeg26/6feg21/bg20/effefffff7ff6ff7f",
  "efff7g237/efeffffffff7g23/6fffff3bg10/eg20/7ffeefffffff7g25/efffffffbfffbg25/bfbg32/ef",
  "fffefffffffffbg19/effffff7ffffbfffffeg18/bg35/7g83/7ff6g21/eg13/7g122/7g314/7g45/bffff",
  "fbfbfffffffffbg154/7efffffff7ffffffff7g44/7ffffffff7ff7ffffffff7ef7fffff7fffff7fffff7f",
  "feg41/effffffff3g20/eff7fffff7g236/"]

/-- Packed bitset 19 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask19 : Nat := sunMask% [
  "47f4fd42f04122f22753f11933f3ffffffff0ff43147f10122f22f12ff03ffffff82f00116f0234ff4f5aa",
  "f2f712f00f9eff8986f0f16f66g14/dbb9d93b31f1ffffff0b3440ffffff0b2041g24/6f74f51af0440a20",
  "409fbfd92af040477ccfcf3c5f2a2e2f533d1f337fffffffff632e2f4a2d1f122c0f122f0fffffffa22c0f",
  "576c6f4f7cfffa2c1f122c0fbaaf8f02fc0f4764ffcaaff9aaaeffdbb9f9b331f1ffffff4324f16222f1f6",
  "64f5922ff3ffffff8220f71620f34f74f54e20fffa20ffdeeffdf2f0f1ffffff62a27f2222ff53315f77f5",
  "ffffffff03250fcaff8ffb315f1f2f1fffffff8a200f16202f5f75ff0a200f022f4fdeefcff2f00f5ff7df",
  "53f55133f737f7fd9177f5f5fffffff3f511f3f733ffffff13ff11ffffff97fd1ff7f5775ff5f71bf515ff",
  "ffff9bff9933f591g108/4f64cccaa8d83333bf5335113331f1ffffff4326004320080222001a2f00g24/0",
  "a2004222223baaf8802f28f4776ec423261afbaae533b397373f1ffffff033620ffffffcabba8g12/a6322",
  "0f776e6ffffff0a3224ffffff9abfa802f2f15f75ddf2f0422a32275331113bf1f1ffffff0f3424c2b0002",
  "3b222123ff0ffffffc230409eb8aaffffff1b391ff230049fbf8f02f040577fdd533f5133ff37733f11bbb",
  "ff9fffffffb3f13533f115f7f559bbfb9g12/173f33dffffd1bfffdfffffffbbf9913ff11ffffff4a2f402",
  "f2f66533f11g12/03ff0f42af10226f2fb22f22g12/162f225f7ff50a2f0cf22f01daaff88fff88fffeeff",
  "a384f72323f57311f3339ffffffff03360f42300f023f2f123f0fffffff82f00f1630ef6f75ff0a300f023",
  "01f9abfcf02ff0f77f6eeffffff23222777777733bff3ffffffafaeaa73333367e666332f2affffffa3232",
  "fffaaaa6f76ff2b2226ffffffbbafaeg12/523440ffffffdbbf993339f1ffffff13f40f5220f01f2f081f2",
  "f10ffffff9a2000166023ff7ffd9bb99dg12/12f008476fcc4f2f44afafae733f1133fff1fffffff32f004",
  "f6f44026f00162f00ffffff822f80162f22fffffd2a2f2646ef449fafaef2ff804fe4fc53bff123a2f653b",
  "ff1f3b3f3ffffff03ecf062a2f2ffffff12aff0ffffff82a0f0ffffffcff4f50ab0f402a8f09aaff802f0f",
  "04f74ed4a20422a2a665b315f3b31f1ffffff0f2d40ffffff4a20411a2f40ffffff8a20487f226a4f74f5f",
  "e20c4fa22669aafc80ff2404f64cc4e64f52a22267b31113b33f3ffffff0f25004e64443b73b31eaf00fff",
  "fffaa622f1e2f224ff4ff0a20840aa0009aaf888af8885775dd533151222226f33f113735ffffffff03260",
  "8ff60009aa888322ff0ffffff8220001620224f76f50f20242222229eaf8802f000"]

/-- Packed bitset 20 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask20 : Nat := sunMask% [
  "47f4fd42f04122f22753f11933f3ffffffff0ff43147f10122f22f12ff03ffffff82f00116f0234ff4f52a",
  "f2f712f00f9eff8906f0f16f66g14/dbb9d93b31f1ffffff0b3440ffffff0b2041g24/6f74f51af0440a20",
  "409fbfd92af040477ccf4f3c5f222e2f533d1f337fffffffff632e2f422d1f122c0f122f0fffffffa22c0f",
  "576c6f4f7cfffa2c1f122c0fbaaf8f02fc0f4764ffcaaff9aaaeffdbb9f93331f1ffffff4324f16222f1f6",
  "64f5122ff3ffffff8220f71620f34f74f54e20fff220ffdeeffdf2f0f1ffffff62227f2222ff53315f77f5",
  "ffffffff03250fcaff8ff3315f1f2f1fffffff82200f16202f5f75ff0a200f022f4fdeefcff2f00f57f7df",
  "53f55133f737f7f59177f5f5fffffff3f511f3f733ffffff13ff11ffffff97f51ff7f5775ff5f71bf515ff",
  "ffff9bff9933f591g108/4f64cccaa8d83333bf5335113331f1ffffff432600432008022200122f00g24/0",
  "a2004222223baaf8802f28f4776ec423261afbaae5333397373f1ffffff033620ffffffcabba8g12/a6322",
  "0f776e6ffffff0a3224ffffff9abfa802f2f15f75ddf2f04222322753311133f1f1ffffff0f34244230002",
  "33222123ff0ffffffc230409eb8aaffffff1b391ff230049fbf8f02f040577fdd533f5133ff37733f11bbb",
  "ff9fffffff33f13533f11577f559bbfb9g12/173f33dffffd1bfffdfffffffbbf9913ff11ffffff422f402",
  "f2f66533f11g12/03ff0f422f10226f2f322f22g12/162f225f7ff50a2f0cf22f01daaff88fff88fffeeff",
  "2304f72323f57311f3331ffffffff03360f42300f023f2f123f0fffffff82f00f1630ef6f75ff0a300f023",
  "01f9abfcf02ff0f77f6eeffffff232227777777333ff3ffffffafaeaa733333676666332f2affffffa3232",
  "fffaaaa6f76ff2b2226ffffffbbafaeg12/523440ffffffdbbf993331f1ffffff13f40f5220f01f2f081f2",
  "f10ffffff922000166023ff7ffd9bb99dg12/12f008476fcc4f2f44afafae733f1133fff1fffffff32f004",
  "f6f44026f00162f00ffffff822f80162f22fffffd2a2f26466f449fafaef2ff8047e4fc53bff123a2f653b",
  "ff1f3b3f3ffffff03e4f062a2f2ffffff12aff0ffffff82a0f0ffffff4ff4f50ab0f402a8f09aaff802f0f",
  "04f74ed4a20422a22665b315f3b31f1ffffff0f2540ffffff4a20411a2f40ffffff8a20487f226a4f74f5f",
  "e20c4fa22669aafc80ff2404f64cc4e64f52a22267b31113b33f3ffffff0f25004e64443b73b31e2f00fff",
  "fffaa622f1e2f224ff4ff0a20840a20009aaf888af8885775dd533151222226f33f113735ffffffff03260",
  "8ff60009aa888322ff0ffffff8220001620224f76f50f20242222229eaf8802f000"]

/-- Packed bitset 21 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask21 : Nat := sunMask% [
  "g11/7g10/dg18/dg28/dg23/dffffffdfffffdg21/ddffffffdg10/5g40/dg11/dddg248/bbg16/bfbg27/",
  "efeffffbg43/7ffff3ffffd9ffffdg12/91g27/ddffffdfffffdfffffff5g10/bffffff9g218/7fffff7ff",
  "fffbffffffbffff7bg10/bg30/efffffeg10/bg11/bffffffbfffffddg11/bffff9d3fffff1g10/bdg11/3",
  "g15/dddfff9bbg10/9fffff9g11/d9ff7fffff7fffffff3fff3f9bffbff9ffffffff7f5fffffffff7ffdg2",
  "0/bfbbg11/dg10/ddg17/effff6fffff33g16/1g11/7g42/9fffff9ffff98g15/e3fffffffff7dg12/1fff",
  "ffffff7f7g16/eeffffdfffffdg11/d9fffffcg29/77g16/bbffffffffee76g20/aaaaff7fffffbff7ffff",
  "ffffbfaeg14/7ff6g10/9bff7ff1g38/efceffedafff7fffffff9dg16/aaff6fefff7ff6ffffffff3ffbg2",
  "6/6g17/efccffeffaffffffffbfb7ffff7fffbfaeffff88g41/7g26/effcg26/bffcfffffcg110/6dcffff",
  "ff7ffff2g21/3f9fffffffff7ff3g14/efefffafaaffffffffbff5fff999ffff88fffbecg108/"]

/-- Packed bitset 22 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask22 : Nat := sunMask% [
  "g129/dg71/dfdg248/bg17/bg85/7g431/bffffff3fffff7g45/dg18/bg12/bg16/7fffbffffffffdg10/5",
  "g48/dg10/ddg22/7ffffff3g16/5g54/9fffff9ffff9g17/3g10/dg12/5g28/efffffdg17/dbfffffcg30/",
  "7g51/ebbg22/ag30/bfffff5g44/eg14/dg17/ag20/bffbg46/ccfffffag11/7ffff7fffbfaeffff88g68/",
  "eg32/cfffffcg146/bfdg27/efefffbfaaffffffffbffdfffdb9ffff88ffffecg108/"]

/-- Packed bitset 23 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask23 : Nat := sunMask% [
  "g11/7g10/dg47/dg36/dg21/ddg17/5g52/ddg249/bg17/bg29/efeg58/d9ffffdg12/9g28/ddffffdg31/",
  "dg254/bg30/eg16/bg11/bg32/3fffff3g10/bg12/3g22/bbg10/bfffffbg12/bg23/bg16/5g59/dg18/ef",
  "fffefffff73g16/1g54/9g10/99g15/eg11/dg12/1g28/eeffffdg17/d9fffffdg29/77g16/bg11/7g22/e",
  "abg22/bg18/6g10/bbfffff1g38/efeeffefeg11/bdg16/aag20/bffbg44/efcdffeffbg16/7fffbfbffff",
  "f8bg68/effdg26/bffffffffcg124/eg23/dg12/7g14/efefffefeg12/dfffddfffffdfffffecg108/"]

/-- Packed bitset 24 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask24 : Nat := sunMask% [
  "g129/dg71/dg250/bg17/bfbg89/dg17/d5g28/dg18/5g17/dg327/dg67/dg35/bg20/bg53/bg25/dg30/3",
  "g16/1g54/9fffff9ffff9g41/9g28/eg30/dg29/7g17/bg33/eeg22/bfbg30/bg50/eg32/bffeg20/bg46/",
  "ddffeg11/bfb7ffff7fffffbfffff99g41/7g26/eg32/dfffffdg148/9g35/bbg11/5fffdffffff99fffff",
  "dg108/"]

/-- Packed bitset 25 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask25 : Nat := sunMask% [
  "g11/7g440/bbg16/bfbg27/effffffbg53/ddffffdg12/d5g27/dg11/dfffffff5g17/dg224/7fffffbfff",
  "fffbg16/bg59/bffffffbfffffddg35/bg12/3g15/dfdfffbbbg10/9fffff9g12/bg74/bfbg23/dg29/b3g",
  "16/9g60/9ffff9g16/eg24/9fffffffff7g18/eg23/d9fffffdg30/7g16/bbg11/7g21/eg13/7g10/bg15/",
  "7g13/bbg44/efffffefbg29/bbffefffff7ff7g11/bg26/6g20/dffeg11/bfbg11/bfffff9bg41/7g26/eg",
  "29/bffdfffffdg119/7g28/dg12/7g14/efffffeg14/dfffddfffffddfffffdg108/"]

/-- Packed bitset 26 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask26 : Nat := sunMask% [
  "d7ffffdffdd7f7fff7f7fdfff7g10/dg12/7g16/dffdd5d7fff7g11/7dffddfffffffd7fff7ffeeg14/dff",
  "ddg13/dffedcffffffdfffddg36/dffddg122/76fffffeffffeeefffbf9fff37bf1ffffffffeef9fffffff",
  "66ff5g13/26af7f6f8f3fffffffff9fffefcfffffffdf2faf1ffffff6feeff77feff53f9df77g10/8fef9f",
  "fffffffbffdg13/cfe89ff6f8ffffffff5ffddfc6ffdfdfffdff7fbbfdfffffdffdd7f7fffff7fddff7g14",
  "/d9g24/bffddff7fff7ffffff9ffdd5ffffff9bfff9f3fff1g110/eg16/bffbbg12/efeebaffffffefeffa",
  "g30/bbfbbfeefeffffffffeffeff777fff4f7ef7effeffdbfbbb777ff7ffffff8fffb9ffffffcbffb9g12/",
  "e77ef5f7feffffffff1bfbb5ffffffbbffbd13fbf17g11/eefefffbfbbb3ffbf3ffffffaffebeffffff63f",
  "fb2g12/e3fbfabefabaffffff3bfbbff6fefeffffbf22faf2f77fdf5fffd777fff7fbff9bbbfff9g18/7f7",
  "fd5g18/77fff7g22/dg13/df6ffeff6ff6f37f93g16/9fffffff7a6fbg19/16ffb2ffffff1bfffdffffffd",
  "bfff9bfff98fffefffffcdf777effdfffff33fbffffffff8ffe9fffffff537fbg16/abf57f8ffffffff5bf",
  "b9f47fcdfbbffdf13ff9ff7g17/7ffffb3fff3fffffffffebfffffffe7fff6g12/b3fbbffffebaffffffbb",
  "fbf7ffffffbfffbg13/df7cdeffffffdfff9bbf7ff1ffffffbffe9fffffffdfef99g12/df6b90dffcfffff",
  "fff9ff99dg12/9fffb85f6fdfcf6fdfefefff7f7fbf3g15/dfffffffef6fbg13/cfefffffffbfffffff3ff",
  "fbf4fffffbfffbfffff9fffffff5ffff767fff757fff7f3fff3g37/3effcg17/767fffe9bfff913fff45ff",
  "dff4ffef66efef65bf9dfbffbf5ffffff9fffd8ffffffcaffd1g12/8ff8d87ffefag13/efefe9bfff98ffa",
  "f8dfeddf4ffdf76e6ff77f7dd7g12/dfffddffffff7f7ff7g12/ee6ffffefff7ffffff5ffddd5efddedfff",
  "ddceffdeg108/"]

/-- Packed bitset 27 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask27 : Nat := sunMask% [
  "f7fffffffff7f7fff7f7g57/7g11/7g236/7g11/eefffbfbfffbfbf3g20/6ff7g14/eefffffbf3g13/eg11",
  "/bfbg17/efff3fbg46/effffffbg43/7f7g63/7g11/7g236/7fffff7efffffffffbg49/efffffeg27/bg25",
  "/bfbfffbf3g23/3g21/bbbg10/bg16/bg15/7ffffffffbbg26/7g74/7f3fff3g52/bg20/bffffffffbg10/",
  "efffffeg53/eg27/bg85/ebbg22/bg15/7g20/3g38/eg18/bbg17/bfff7g17/7g29/6g17/efffffffbg23/",
  "bfffffbg14/7fff7g50/eg20/7g13/bg125/eeg35/7ff7g14/effffffff7g13/eg124/"]

/-- Packed bitset 28 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask28 : Nat := sunMask% [
  "g326/6fffffeffffeeefffbfbfff37bfbg19/66g16/76efff6fafbfffffffffbfffefefffffffffbfbg21/",
  "3fbfff7g23/bg23/7fbg29/bbg14/7g59/7g10/bg11/bg227/7f7fff7f7g10/bffff7f7g22/bffbg15/7ef",
  "ffffeffffffffbbffbg19/7g11/eefefffffbfb7ffbfbg18/67ffbag12/effffefffabafffffffffbbffff",
  "ffeffffbffffbfff77g10/7g10/bbg24/7g65/eg10/77g27/7g23/76fffeg39/effff7eg33/b7fbg16/eff",
  "f7g11/bffbffffffffbg11/7g23/7g22/effffeg13/7fffffffebaffffffbbg30/7g15/bf7g41/effeg12/",
  "bffbbg17/bg15/efff7fffff3g25/7fbg15/efffffffbg13/7fffffbfffbfffffbg13/efffff77fffff3ff",
  "fbg37/7effeg18/6ffffebffffffbffff7fffff6fffffeffeff7bfbffbffbg20/eeg16/effeg21/efeg230",
  "/"]

/-- Packed bitset 29 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask29 : Nat := sunMask% [
  "g11/7g59/7fffff7g83/dg164/eg11/eefffff9fffffbf9g11/dffffffff6ffdg15/efffffbfbg27/af9g2",
  "1/bg18/bg27/effffffag41/dg11/dg18/ddg27/dfffffff7g11/5g11/dfffffdg218/7fffff7ffffffeff",
  "fffbg18/bg27/7efffffeg53/bfbfffbf3g23/3g21/bbbg27/bfbff7g97/dg30/3g16/9g35/b3g23/9ffff",
  "9dg14/7eg24/9fffffffff7g24/bg17/dffffffdg47/bg12/7g21/eg13/7g10/bg15/7g14/bg26/eff9g14",
  "/effdg17/dg16/bbffffffff7g41/7g49/bfffff9g30/bg38/eg32/9fffffdg110/effffffff7g38/7ff7g",
  "14/6ffffffff7g138/"]

/-- Packed bitset 30 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask30 : Nat := sunMask% [
  "g326/7g11/eefffffbfffffbfbg11/bffffffff6g17/eefffffag17/eg11/ag23/bg53/bg29/bbg42/bg59",
  "/bg116/eg20/bg26/effbg39/eg11/effff7fffff7ffffffefffffffbg16/bg12/bg15/efffffeg24/bg22",
  "/efffffbfbfffbfbg10/bg11/bbg21/abg23/bffffbffff7g216/eg10/7eg11/bg22/7g86/bg10/bg34/eg",
  "40/7g31/bfffffffffefbbg14/eg37/bg51/7g49/bfffffbg30/bg38/eg32/bg330/"]

/-- Packed bitset 31 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask31 : Nat := sunMask% [
  "g11/7g10/bbg16/bbg29/7fffff7g16/bfffffbbfffffbg20/bdf9g14/b5f3g39/4fffffff5fff4fbffbff",
  "ffffcf9ffffffff7fffff3fffff7g17/3fbg45/7fffffffbg141/39dg15/bd9g27/6dffff6abfff7dffff2",
  "f9g11/dg29/dg17/d5g35/7g11/5g16/ddg219/7ffff7fffffbbfffffbb9fff7g10/bfb5g26/7g20/dffff",
  "ffffbffffffbfffff5dg34/dg29/5f5g16/9fffffbg10/bfbg20/bg53/3fbg23/dg18/7g10/b1g16/9g35/",
  "b7g10/9g12/9ffff9g15/bag24/9g28/6ffffbag22/bfdg30/7g16/bbg33/effff7fffff2ff7ffffffffbf",
  "bg15/7g13/b9fffdg40/edffff6fb7g27/9bbg123/bffffbffdfff7g13/7g26/eg12/4fffffffdfffff5ff",
  "bffdfff8fdg119/7fffbg22/3fb3g26/67ffff2fb7ffffffff2ff7fff7f7ffffbbg114/"]

/-- Packed bitset 32 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask32 : Nat := sunMask% [
  "g22/bbg16/bbg58/bbg27/dfdg57/dg11/cg250/3g17/bfbg45/bg43/dg17/d5g47/5g17/dg224/7g168/d",
  "fdg35/bg20/bg53/bfbg23/dg30/1g16/9g60/9ffff9g41/9g28/efffffeg22/bfdg47/bg34/effff7g17/",
  "bfbg30/9g44/efffffeg30/dfbg131/dg17/7g26/eg32/dfffdfdg148/b3g34/bg12/7g10/bbg114/"]

/-- Packed bitset 33 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask33 : Nat := sunMask% [
  "g11/7g28/bg30/7g28/bbg29/9g17/bg53/bg249/9g18/9g27/6dfffffbg12/9g59/d5g47/5g17/dg224/7",
  "g12/bfbg17/7g26/7g42/ddg64/df5g16/9g16/bfbg76/bg23/dg30/1g16/9g35/bg24/9ffff9g41/dg34/",
  "ag24/dg30/7g16/bbg33/eg13/7g10/bg15/7g14/9g44/efffffffbg28/bbbg131/dg17/7g26/eg20/dg11",
  "/dfffbfdg119/7g26/7ff3g26/6g20/7g11/bg114/"]

/-- Packed bitset 34 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask34 : Nat := sunMask% [
  "g23/bg16/bg53/bfffffbbg29/9g71/bg249/dg17/d9g45/6fdg59/ddg47/dg16/ddg219/7ffff7g168/5f",
  "dg33/bfbg76/bg23/dg30/9g16/9g60/9ffff9g41/dg28/7fffffag24/dg47/bg34/eg10/6g13/bg30/bg4",
  "4/edg35/9fbg131/dfff7g40/eg20/dg11/dfff9fdg324/"]

/-- Packed bitset 35 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask35 : Nat := sunMask% [
  "g40/bg30/7g22/bfffffbbfffffbg23/9g65/5fffffbg11/9ffffffff7fffff7fffff7g17/7g47/7ffffff",
  "fbg142/9g18/9g27/6dfffffabfffffffff6f9g59/d5g47/5g17/dg219/7ffff7g12/bfbfff7g12/bg136/",
  "5f5g16/dg16/bfbg100/dg18/7g11/3g16/dg36/7g23/bffffdg16/eg24/dg28/7fffffag24/dg47/bg34/",
  "eg10/6g13/bg30/9g44/eg36/9fbg131/dfff7g13/7g26/eg20/dfffff5fffffdfff8fdg119/7g26/7ff7g",
  "26/6g17/6ff7fffff7fffffbg114/"]

/-- Packed bitset 36 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask36 : Nat := sunMask% [
  "fff7fdg15/3fffff7g11/7bfffff91fffbbg16/7f7g21/9bfffffbbfff1f1g23/9g16/d5ffffffffefd1g3",
  "5/5g10/d9ffffd1ffffdfffffffffeefffffdg18/bfffffbfffeddg15/ecfffffeg17/dbfffffbffffc9ff",
  "f6g11/eefffff9f9fff3f1ffffffff77f1fffff3ff65f5g14/76f7fff2f7ffffffff6ffffff0fffffffdff",
  "f0f1fffffffffeg17/7g12/9fffffffff75dg15/6cfffff2bfffffffff6g18/19ffff7fffffdddfff7ffff",
  "fdf5fff7f5g10/d5fffff7g21/dfffff7g13/5g11/dfff7f5g218/7fffff7ffffffefffffbfbfff7f7g10/",
  "bbfffffffffbfbg14/77fffffeg13/7g10/bg10/5ddfffcf7ff7ef7fff9f9fffbf1g21/6b3g14/75f5fffe",
  "g10/7g13/9ffff1f1ff7fdfffffdg89/dg17/d7g11/3g16/9fffff93ffffbg23/b7g23/bffff9g15/7eg11",
  "/bg12/dfffffdfff7g18/7fffffag10/7g13/dg22/6f7fff7fffffff3g10/bfffffbbfff6f7g21/eg13/7g",
  "26/7g14/9fffff5fffffffff7bfffffffffefb9g14/eefdfffbbg12/dg15/1b9g110/e5fdfffff5g11/1ff",
  "f3f3g11/1fffffbg20/e7g19/dfffff5fffff9fff0f9g110/efffff7ff7fffff7ff7ff3g14/7ff3fffff7f",
  "f7ff3g14/6ffffffff7g17/7fffffbfffffbfffffffffddffffeg24/9bffff9bffeabbg14/ecfffffabfff",
  "ffffffeffffffabfffffdffff99f"]

/-- Packed bitset 37 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask37 : Nat := sunMask% [
  "g21/bg18/bg10/bbg18/7g21/bbfffffbbfffbfbg23/9g26/effbg35/dg17/9g256/9g10/ddg15/edfffff",
  "ag10/eg42/dg18/ddg27/dg19/5g11/dfffffdg224/7ffffffefffffbfbg16/bbfffffffffbfbg14/7ffff",
  "ffeg35/ddg47/b3g15/df5g33/bfbffffdg95/dg18/7g11/3g16/9g11/bg23/b7g23/bffff9g15/7eg11/b",
  "g12/dfffffffff7g24/ag24/dg47/bg12/7g21/eg13/7g41/9g26/efb9g14/effdffffbg28/dbbg131/dff",
  "fbg40/eg20/dfffff5fffffdfff8fdg119/7ffffffff7ff3g17/bffffffff7ff3g14/6ffffffff7g17/7g1",
  "20/"]

/-- Packed bitset 38 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask38 : Nat := sunMask% [
  "g21/bg29/bbg18/7g28/bbfffbf7g40/ddg10/d5g35/dg16/d5ffffdg10/eg24/bfffffbffffddg16/cfff",
  "ffeg17/dffffffbffffc9fff7g11/eefffff9g19/9ffffffffedfdg15/efffffag10/6ffffffcfffffffdf",
  "ffefdfffffffffeg42/dg16/efffffag10/eg18/bbg10/ddg12/7fffff5g10/ddfffff7g21/dg19/5g11/d",
  "fffff5g218/7fffff7ffffffefffffbfbfffff7g10/bbfffffffffbg23/eg13/7g10/bg22/efffffbfbfff",
  "ff3g22/b7g17/7fffeg10/7g13/bffffff7ff7fdfffffdg89/dg17/dg12/3g22/93ffffbg24/7g23/bffff",
  "9g15/7eg24/dfffffdfff7g35/7g13/dg22/ef7g11/3g10/bfffffbbfffff7g35/7g26/7g20/7g10/bffff",
  "fffffefbg15/effffffbbg28/bbg120/dg11/3fffff3g11/dfffffbg20/eg26/5fffff9fffcfdg110/eg14",
  "/7ff7ff3g17/bfffff7ff7ff7g14/eg26/7g21/dg31/bfffffbfffbg17/dfffffag32/"]

/-- Packed bitset 39 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask39 : Nat := sunMask% [
  "g21/bg18/bffffff3fffbbg18/7g28/bbfffff3g23/9g26/effbg35/5g17/1g94/bg161/9g11/dg15/6eff",
  "fffabfffffffff6g61/d5fffff7g53/dfffff5g224/7ffffffefffffbfbfff7g12/bg10/bfbg15/7fffffe",
  "g36/dffffefffffeg37/bg15/5f5g35/3g119/7g11/3g23/7g29/7g23/bffffdg15/7eg24/dg28/7g16/7g",
  "13/dg47/bffffffbg41/7g41/bg26/efbbg14/effffffbbg28/3bbg131/dfff7g13/5g26/e7g19/dfffff5",
  "fffffdfffcfdg119/7fffff7ff7ff3g14/7ff7fffff7fffffbg14/6g26/7g120/"]

/-- Packed bitset 40 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask40 : Nat := sunMask% [
  "fff7g36/bg10/bbg16/7g30/bbfff3f3g23/9g16/dg11/dg36/5g11/bffffd1g46/bffffddg16/cfffffeg",
  "17/dbg10/c9g118/eg40/7fdg16/efffffabfffffffff6g18/b9ffff7ffffffddg11/7fffff7g10/ddffff",
  "f7g21/dfffff7g25/dfff7f5g224/7g14/bfffff7g10/bg48/7g10/bg10/5g25/1g21/eg17/5f5fffeg10/",
  "7g20/3g118/dg12/bg23/3g29/7g23/bffffdg41/dfffffffff7g18/7g16/7g13/dg36/bg10/bffffffbff",
  "f6g37/7g26/7g31/bfffffffffefbg15/effffffbbg28/bbg112/5fdfffff5g11/1fffff3g11/dfffffbg2",
  "0/e7g25/5fffff9fffcfdg119/7ffffffff7ff3g26/7g17/eg26/7g11/bfffffffffdg36/9bffebbg15/ec",
  "g16/effffffabfffffdfffffff"]

/-- Packed bitset 41 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask41 : Nat := sunMask% [
  "90409fffffff8068f4ffffffd55755ff401282401ff1d551c240349171f1a2ef3a83c114a662f2fffffff0",
  "40119ac89c9f5338f0c014f040ff004010g12/115311ff4811004014f1ff11f35f15117115baeaba23e23f",
  "0f40f0ffffff004011104114b2f23af4c45412c01fffd03210f0f4fffffff5d755ffc01012c21151f511f2",
  "c01411fdd132e27ff3c01275c454ffffff10c01118e0149fd018f9c0145050ffe2e2b24044f4ffffffd153",
  "91ff4094f8c89851d599cacc9c5171916262b273e2b244c090ffffff626abff24094dc75dcf0c0f4f4421f",
  "2662f2444ff4ffffff555755ff627644475455f71f4e721497731bffffff4fd2154c421fffffff44421124",
  "4214955218f4c21472f27f00f0d000f2f4ffffff5ff755ffff51f0f851f1f555caf8dc11f155ffffff2bf0",
  "f024f050ffffff0ff05102f05c90fff8f0f154ffffff10cc5081c0f5ffffff11d35fffcfdf00c45451df55",
  "66c8f411f151a6e37203e0508ec8d8fffffff2e27388e05ff2f27bf1cf5490c4ff00c01a01c1feffffff11",
  "d31bffc11a66e67e59d51b4fc05e11f11b22e23af3c81e26e2ffffffff00cafb00c01efffffff0c21f3a7f",
  "7f2a66b22f6efeffffff7f7777ff66762ae63affffffeaeebf3bf733fffffffff676fe66baffffff2aff33",
  "2a663fba763affffff7777ffffffff76eaf6ffffff3f73b3ff62b2f663bfffffff7666b7bffbbbf6efb23f",
  "e2b27662b2ffffffb77bb3beeabef672baf6e2f6f1481f10f81f0049ffffffff195b1fff4a1fffffff51dd",
  "5ff2481f11795feaefbf8be8g20/00f8ff91581ff0c8fff44f5ff44f54446ff4ffffff555f55ff4f5cf44f",
  "5475df57464f5g15/cf54444f54g19/45f5cfccfdcf0c89f0050920048f6ffffff11f393ff429200409251",
  "ddd34a4096117fd3bbffbb53c09a044193ffffff1160930f409eb0509affffffb2f23f2a62322362f6ffff",
  "ff33ff33ff6232f2e2bf73f73b6262363373332f627233e2b226663fffffff226233g13/aeabe11405fa26",
  "f320040f4ffffff337333ff409411531151d55f42401599f999626236f3f2108cc898g12/0f401fd4545cf",
  "1d1151f591f1f591f1f59ffffffff9fdb1ffff91fff591f5fdd5f5f591f1ff91fbf7b3f1fdfff1f591ffff",
  "fff1f793f1f791f9f593fffd91f104c9f00f4900064fcffffff9377b1ff4490004c9fd1d5d35b55953377b",
  "32276bff3c494g18/004f949f5498f0c49418451f2a6f334c40f5ffffff9f5311ff401118cf1959d5114a5",
  "0975b71f12a62f30fcg15/084491086035995f19g114/15501f88c8f8104ff4fffffff55755ff4090004f1",
  "8dfdd9942401411711162623223c8100c4010ffffff004019004014905418f0c814"]

/-- Packed bitset 42 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask42 : Nat := sunMask% [
  "90401fffffff8060f4ffffffd55755ff401282401ff1d551c240349171f1a26f3283c114a66272fffffff0",
  "40119ac89c9f5338f0c014f040ff004010g12/115311ff4011004014f1ff11f35f15117115baeaba23e23f",
  "0f40f0ffffff004011104114b2f23af4c45412c01fffd03210f0f4fffffff5d755ffc01012c21151f511f2",
  "c01411f55132e27ff3c01275c454ffffff10c01110e0149fd018f1c0145050ff6262b24044f4ffffff5153",
  "91ff4094f8c89851d591cacc9c5171916262b273e2b2444090ffffff6262bff24094d475dcf0c0f4f4421f",
  "2662f2444ff4ffffff555755ff627644475455f71f467214177313ffffff0fd21504421fffffff04421124",
  "4214955218f4c21432f27f00f05000f2f4ffffff5ff755ffff51f0f051f1f555caf8dc11f155ffffff23f0",
  "f024f050ffffff0ff05102f05490fff8f0f154ffffff10c45001c0f5ffffff11d35fffcf5f00c45451df55",
  "66c0f411f15126e37203e0508ec8d8fffffff2e27300e05ff2f27bf1cf5410c4ff00c01a01c1feffffff11",
  "d31bffc11a66e67e51d51b4fc05e11f11b22e23af3c01e26e2ffffffff00c2fb00c01efffffff0c21f3a7f",
  "7f2a66322f66f6ffffff7f7777ff66762a6632ffffffeaeebf3b7733fffffffff676fe6632ffffff2aff33",
  "2a663fba763affffff7777ffffffff3662f6ffffff3f73b3ff62b2f663bfffffff7666b7bffbbbf66fb237",
  "e2b23662b2ffffff3773b3beeabeb672baf6e2f6f1481f10f81f0049ffffffff115b1fff4a1fffffff51dd",
  "5ff2481f11795faaefbf8be8g20/00f8ff91581ff0c8fff44f5ff44f54446ff4ffffff555f55ff4f54f44f",
  "5475df57464f5g15/cf54444f54g19/45f5cfccfdcf0409f0050920040f6ffffff11f393ff429200409251",
  "d5d3424096117fd3bbffbb13c092044193ffffff1160930f4096b0509affffff32f23f2262322362f6ffff",
  "ff337f33ff6232f2623f73f7336262363373332f627233e23226663fffffff226233g13/aeabe11405f226",
  "f320040f4ffffff337333ff401411531151d55f42401599f999226236f3f2108cc898g12/0f401fd4545cf",
  "1d1151f591f1f591f1f59ffffffff1f5b1fff791fff591f5fdd5f5f591f1ff91f3f7b3f1fdfff1f591ffff",
  "fff1f793f1f791f9f593fffd91f10449f00f4900064f4ffffff1377b1ff449000449f51d5d35355953377b",
  "32276bff3c494g18/004f949f5498f0c49418451f2a6f330c40f5ffffff1f5311ff4011184f1159d5114a5",
  "0171b71f12a62730fcg15/084411086035995f19g114/15501f88c8f8104ff4fffffff55755ff4010004f1",
  "0dfdd9942401411711122623223c010044010ffffff004011004014905418f0c014"]

/-- Packed bitset 43 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask43 : Nat := sunMask% [
  "g45/7g23/7g17/7g17/7fff766g39/7fffff7g17/7f7g15/7f7fffff7fff7fffffee6feg12/7ff6g11/7g1",
  "7/7g22/e2ff7ffeg11/3ffffe6ffbfffffffe6ff7b7fffefefff777g10/373fbg18/eefffeg18/66fafaff",
  "fffff37bfffe66ffff7ffff2e2fef7f3fffffffff7g11/7f7g15/7g25/3fffffbfffffffff7fffffff7fff",
  "ffffff7f3fff3f6ffeffeffe6f6g11/7g15/bf7ffeafffeg12/bbfffff7fefeffffffbff7fbeeffffb3fff",
  "ff2fffeffffff7feffff7efffffffff7ff3g15/7ffff66g16/efeefffefbfffffffff7f3ffeee6fff7g10/",
  "bbefffffffffefefffffffffbbfbfbg17/beffffeg30/bbfbffeeeefefffffffaeaff3b7fff7f6fffffeef",
  "effffff7f77g21/ag19/6fefefefaffffffbbfffffeeg15/7ff7fffffffffefefeffffff3ff3fbg18/76g1",
  "6/3ff2fafffafafffffff7fbfffefefefffffff6f2fef37g10/77fffffffffbbg17/3fffff3g47/37ffff3",
  "fbfff76fffff6g34/7ffff7g23/76g23/77fffffeffefbeaff6ffeff7f6efeffffff33f3fbg13/3fffb7bg",
  "16/7fe2fa67fffbfffffffffbfbef66feb3g11/3f2ffffffffe7f6ffffffffb3fffbg15/7fbe2fffeg12/b",
  "3f3ffaefeffffffffb3f3g21/766ffef6g15/b373fbg18/eag17/3f3fabffbfbg14/77fff77ffff3f3ff3f",
  "7fffffffff7f7fffffffffbg41/7fffff3g13/7fffffffffbf7g10/3efff6ffffffff7fffffffff3fffbg1",
  "3/bf7fb7bg17/3e7feg18/efeffebffffff7e7fe7bf7ff6fefff6eeeffffffffbff3g15/bffff6eg16/2fe",
  "g18/7ffffe6g122/377g11/7g10/77g21/73g17/3ffff3ffffbffffffff7ffbff7fffb37ffff3ffff"]

/-- Packed bitset 44 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask44 : Nat := sunMask% [
  "g110/6g213/7f7fffefefff777g10/37bfbg19/eg22/76fafbfffffff7fbfffe6efffffffffafbg15/7g11",
  "/7g17/7g41/7g23/7g11/7g52/bffffff7g10/bg11/bg121/efffffffffefeg33/effffeg30/bbfbffeeee",
  "g14/7f7fff7f7ffffffefeffffff7f7g42/efefffefeg30/7g12/efeffffffff7ffbfbg18/77g19/afafff",
  "afafffffff7fbfffffffefffffffefbfef77g10/77fffffffffbbg77/bfbg10/7g34/7ffff7g23/76g33/e",
  "g12/7ffeffffffff3ffbg20/7g20/aff7g14/bffeffeffbg12/7feg20/b3fffbg18/effffeg12/b3g16/bb",
  "g47/7g22/eg18/bfbfag31/bg16/7f7fffffffffbg71/bg13/efff6g18/3fffbg37/3effeg18/efeffebg1",
  "0/e7fffff6fffff6ffeffffffffbffbg20/eeg16/ag26/eg122/777g11/7g10/77g21/73g17/3ffff7g35/"]

/-- Packed bitset 45 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask45 : Nat := sunMask% [
  "g45/7g23/7g41/7g116/7ff6g53/2ff7ffeg11/bfffff7ffbg11/7fffffeg65/7ffafbfffffffbfbfffff6",
  "fffffffffbf3g242/7g23/7g26/bg11/bfffff7g15/bg10/eg35/eg38/bffeffefefffffffffbffffffff7",
  "g10/effffff7g46/eg36/7ff7fffffffffefeg32/7eg16/7ff6fffffeg15/efefffffffffef7fffbg23/bg",
  "23/bg53/bfbg50/7g23/7g34/efffbg20/3ffffbg18/7g17/7ff2fa7g14/bfbfff6febg12/bf3ffffffffe",
  "ff6ffffffffbbfffbg15/7ffebfffeg12/bbfbg14/bbfbg87/bfffbg31/bf3g111/bffff6ffffffff7ffff",
  "fffffbfffbg39/7feg18/effffebffffffff7fe7ff7ff6ffffffffeffffffffbg23/6g44/6g122/7g47/7b",
  "g22/7g16/bg13/bffff"]

/-- Packed bitset 46 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask46 : Nat := sunMask% [
  "g69/7g35/7g125/eg53/efffffeg29/effff7fffffefffff7g60/ag17/eg11/2g27/7g49/bg29/bfffff7f",
  "ffffffff7f7g57/7g29/3g114/eg82/bfffffefeg16/7fffff7ffffffffeffffffff7g44/efffffeg33/7f",
  "ffffffffefeg13/bg19/7g19/6fffffefeg13/efefefffffff6f2fef77g22/bg71/bfffff7g12/6g34/7g2",
  "9/6g33/efffeg11/eg53/7g39/7f6g11/6fffffffff3fffbg15/7fffffffeg13/7g17/bg91/7feg146/eg1",
  "2/7fffffffff3fffbg37/7e7feg23/eg11/efff7g89/eg123/77g22/77g22/bg17/7g35/3ffff"]

/-- Packed bitset 47 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask47 : Nat := sunMask% [
  "g69/7g161/6g29/7g23/6fffffeg34/7fffffeg66/ag10/7fffff6eg11/3g123/ef6g33/efffeg21/eg15/",
  "eg11/efffeffffffffefffffeg53/effffffbg16/eeg15/bg23/bfffbg17/bg37/bfffffefefefffffffbf",
  "bg10/7ffffffffeffffffff7g44/eg39/7g11/efeg31/eg19/6fffffeg15/efefefffffffef7fefb7g11/7",
  "g10/bg17/bfffffbg53/bfbg10/6g98/efffbg25/bg17/bg21/6feg17/bg19/bf3g11/6g13/bg17/bfefff",
  "eg31/bg71/bg25/bg27/bf3g125/7g29/7g22/e7feg20/effeffffffffeffefff7ffffeg83/eeg230/"]

/-- Packed bitset 48 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask48 : Nat := sunMask% [
  "g32/66fefffffffff77fffff7fffffffeeef7effe7g15/e6e7ffeeefeff77fffeef7fff7ffffff7g16/7g2",
  "9/77fffeeefeefeffffff6g10/77fffff7fffef6fffff7ff3bff7fffff7f3bf6g16/e2fffffffffbf77ffb",
  "ff7f7fffff3bf37ffbe2fffffeffffffffbbe27f7ff7ffbffeffffefff7fffffeg26/2feg12/effffffffb",
  "fb6ffffeffffffeff2g11/afffff6fefff7fffff3ffffff7g41/7fffff7ffffffbg16/7g11/7g133/7eeff",
  "fafeeffffffff3g23/6effff3ffffffee3ffafefffaffbfffffffffee6ffefe7fffef6ffffefffbg13/e7f",
  "effffffbbfffbg13/bf7fbefff7fbbf3fbabef7effeeffaff6ffffffffbfeaffeffefefffffffbf37fffff",
  "ff7f6fffbffffeffffff7f7fffff6ffeg18/7ffffbg28/7f7f6g15/7g14/effffffff7g23/7eg11/effff7",
  "ff6fffff6g15/efefffefefffffffffbg10/bb7g10/b7fffff7g10/bffffffff7fff7ffffbg41/bfbffff7",
  "f7ffe7fff7g19/eg15/6fff7g15/efffefff7g26/eg13/7fffffffeffffff7ffffbfff3fbg11/b7fffff3f",
  "fffbbffffb7ff2fbeg11/bffafbffffffbff6ffffffffbbffff6ff6ff2be6ffffffffbffffbffe2fefffff",
  "ffff77b6afffe3bfbff6fe67f3bfbfbag11/aaf27g19/7fff7fffff7ffff7ffffffff7ffffbg19/bfffffb",
  "fbfbfffffffbfffbfffbg14/7ff7fffff77ffbf3g116/6efffffff7g29/7ff7g11/7ff7ffffe7g20/6eeff",
  "efff7fffee7ffbfffffefef7fffeeffffffffbg20/77feffffffff3fbefeffbbg17/afe6fbg234/"]

/-- Packed bitset 49 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask49 : Nat := sunMask% [
  "g69/7g103/eg27/7g11/7g14/7ff6g17/3g35/2fffffeffffffffbffbfffff7ffbg17/eg26/6feg24/efff",
  "fefffffffffeg11/bfffff6fefffffffff3g233/effffffff7g23/6eg11/effffafffffag17/eg32/7ffff",
  "fffffbfffbg18/eg38/bffeffefefffffffbf3ffffffff7g10/effffff7g10/eg87/eg32/7eg11/effff7f",
  "f6fffffeg15/efeg15/bg23/bg35/bg41/bfbg14/7g35/6g23/eg59/7ffffbfff3g14/7g11/bffffb7ff2f",
  "bg15/bfbffffffbg12/bffffefffffeff6ffffffffbffffffff2fefffffffff7ffebfffeffffffeff6ffbb",
  "fbffag11/bbfbg35/7g33/bg17/bfffbg21/7g128/7ffffffff7g32/7g11/7ffffffff7g20/effffefffff",
  "ffff7ffffffffeg41/eg11/effffbg23/bg234/"]

/-- Packed bitset 50 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask50 : Nat := sunMask% [
  "g33/6g35/7g25/efff7g71/effeg42/bg31/eg15/bg17/bf3g14/bbffff7ff7g20/eg26/6feg21/bff7g26",
  "/bfffff7fefff7fffff3g61/bg168/affeffffffff7g23/6fffff3g11/ag20/7ffeffffffff7g25/efffff",
  "ffbfffbg15/7fffffffffbf3fbfbg25/bffeffffefffffffbf3g14/bffffeffffff7g10/eg23/bg30/7g65",
  "/7eg11/effff7ff6g21/eg121/bfffffffffeg95/eg269/bfffffbfbfffffffffbg154/7efffffff7g29/7",
  "g14/7ffffffff7g20/6efffffff7fffef7ffffffffeg41/effffffff3g29/7g236/"]

/-- Packed bitset 51 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask51 : Nat := sunMask% [
  "g69/7g16/7g11/7g106/eg25/6g17/3g11/7g23/6fffffeg38/eg26/3g38/eff2g17/efefffffffff3g224",
  "/7fefffefeeg32/6g17/efeffffffbg14/efeg29/effeffffffbbfffbg13/bfffbeg19/eeffeffeg14/eff",
  "efefffffffbfbffffffff7f7ffffffffeffffffff7g65/7g30/eg32/7eg16/7ff6fffff6g15/efeg28/7g1",
  "1/7g78/bg10/7g39/6g23/eg266/7g33/bg17/bfffbfffbg27/bf3g116/6ffffffff7g29/7ff7g19/e7g20",
  "/efeffeffffffffe7g10/efffffeeg32/eg17/bg22/bg234/"]

/-- Packed bitset 52 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask52 : Nat := sunMask% [
  "g33/6g26/eefffefff7g15/efffffefffeg73/efefeeg30/eg43/6g35/7g44/eg26/2g26/effffefffffff",
  "ff7g19/efffffffff3g230/effeg32/eg14/bffafffffbg17/eg32/7fefffffffbfffbg15/7ffeg20/efff",
  "ff7g14/effffefffffffbf3g125/eg33/eg11/efffffff6g21/eg497/bg17/bg163/7g29/7g17/7fffff7g",
  "20/effffefffffffff7g17/eg32/eg11/effffbg18/effffbg234/"]

/-- Packed bitset 53 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask53 : Nat := sunMask% [
  "g13/7fff7g19/3fd9ffffffffbfbbg14/7f7f5g13/bfff1fff9bdffffbbf1f1ddg37/97fd5f9ffd1fb5fd5",
  "g31/afff1fffffffbfffbfcffd5fffd9g10/eg24/9ffffdbffffddg16/cfffffeg17/dbfffffbffffc9fff",
  "5dffffeffeg29/9ffd7ffffcefcg15/6fefff2feffffffff6ffffff8fffffffdfff2fcf44fbfff6efff77g",
  "10/5g24/7fdg15/defffefabfffffffff6ffffdg13/b9ff6f7fffffdddf6f6g13/5fffffff5fdd5f5ffd5f",
  "efcdcg15/df5f7f6g15/efffffdfffdf4ffd4ffffffffccdfffeg24/5dfffffdfffccg17/cg23/cg124/7f",
  "ffff7ffefffffeffffffff7ff7g10/bbg29/6fffffeg11/3g10/bg10/7g10/eef6ffffffff7ff3g19/6eef",
  "7g14/e6f7f7f6f6ffffffff7ff3fefafefffffff6fff6f1599ffffddfff7g10/9dg16/3fffff3d9g39/9f9",
  "fff9ffdff5fdg10/4fdg32/7ffd7fe6g22/6fff6g28/def8c9dffffffffeeefffffffffbg11/9ffdffdddd",
  "ffbf9dg15/dffffefbfffffffffbeg10/9ffdffffffff2f3bg10/6fffffffff3fff3g10/bff3ffbbf6f6f6",
  "g13/7g17/ag30/7ffeg25/3f7b3fffffffaeebg14/7fff6fffbbg16/bfffffffff3f3bg110/94dfffffffc",
  "ff77fffffffff37ff3fffffff9fdfffbf7f3fb55f5g13/7c5fcg19/9fff4ffdff9fffcfcff55ffff6fffff",
  "f7f7ffffffff5ff5g11/9ffffffff50f7g14/cg17/6ff1fffaffffdfd9g116/d19fffccfefeeff6fffffff",
  "5dg10/5ff9bffdd9bf2e2b6g13/7eef6fef2beffffffffeffbf8f8b6fddfdfffffff"]

/-- Packed bitset 54 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask54 : Nat := sunMask% [
  "g52/bg16/7g30/bbfff3g125/eg24/bfffffbg22/efffffeg24/bffffebfff7fffffeffeg29/bffffffffe",
  "ffeg15/efefff2feffffffff6ffffffeg11/6feg75/bbg28/bbffff7g11/6g59/6g31/eg218/7fffff7fff",
  "fffffeg22/bg36/eg22/bg10/7g11/eg13/bg39/6fffff6feffffffff7g20/eff7g113/6g41/6g26/eg29/",
  "effeg11/eeg107/6g13/bg10/bfffffbbfffffeg65/eg28/bfffffffffefbg18/efffbbg28/3bg111/efff",
  "fffffefff7g13/bg17/bg20/e7feg23/efffffbfffefeg224/effeffeffeg22/bbffffffffefbeg14/efff",
  "ffffbeffffffffeffffffffeg12/"]

/-- Packed bitset 55 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask55 : Nat := sunMask% [
  "g69/7g15/bfffbg11/bfbf3g105/eg19/eg53/efffffeg40/eg60/efefff2g10/6ffffffeg11/3g77/bg29",
  "/bg15/ef6g33/efffeg21/eg15/eg11/efffeffffffffefffffeg78/eg130/7ffefffffeffffffff7g44/e",
  "g51/efeffffffff7g22/eg19/6fffff6g10/7ffffefefffffffffefffeg14/7g101/6g40/eg57/eg123/6f",
  "ffffffffbfffbg17/bfefffeg31/ag71/bg25/bg27/bf3g121/efff7g29/7g22/e7feg35/effffffffefff",
  "fff7g70/effffffeg230/"]

/-- Packed bitset 56 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask56 : Nat := sunMask% [
  "g51/bbg16/7g30/bbfff1fdg40/dffffffbffffdg36/dg11/bffffddfffdg42/bffffdg17/efffffeg17/d",
  "bfffffbffffc9g42/9ffffffffeeg17/efffff2g10/6ffffff8fffffffdfff6fdffefffffeg43/dg16/eff",
  "fffabfffffffffeg18/b9ffff7ffffffddg17/dg10/ddffffddg27/6g25/dfffffdg327/7g25/bg20/eeg1",
  "6/e6fffff6g10/7g139/dg95/dfffeg37/dg11/dg47/dg36/bg10/bfffffbbfff7g64/7g31/bfffffffffe",
  "ebg22/bbg28/bbg120/dg56/e7g31/dfffcfdfff5g25/dg11/9ffffffff71g34/7ffdfffbffffffdg123/e",
  "cg36/dfffeg17/eefffffeg10/effffffeffffffdfffffff"]

/-- Packed bitset 57 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask57 : Nat := sunMask% [
  "g37/bffbg11/bg16/7g31/bfbf3g45/bfffbg37/bfffbfffffffbfffbfeg50/bg22/efffffeg29/ebg12/e",
  "g29/bg11/eg15/efffff2g10/6ffffffeg11/6g10/7g66/bbg28/bbg54/eg21/6g31/effffffffeeg29/7g",
  "53/eg299/6fffff6g148/6g40/eg57/eg133/bfffbg16/bbfefffeg31/eg33/eg25/bffbbfffffffaffbg2",
  "2/bbg26/bfbbg120/eg33/7g22/e7g35/efeg41/bg44/7ffbg234/"]

/-- Packed bitset 58 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask58 : Nat := sunMask% [
  "g26/7g10/a6abg11/befffffffaeffaffe7g15/a6ffbffeffefffffafae3g10/7g17/7g10/a6fbefbffbbf",
  "bffbffffffffaefbaffeg16/bfffbffeffefbfffbfeeg16/ef6feg15/bfffaf2bffff7bffaffbefffffffb",
  "f7fffff7fffffefffffffffag15/efbfbbg40/abefff7g19/efffefffff2bfffffffff7fffff7efeffffff",
  "fff3g10/7fffff7g61/bg29/bg10/6fefff6g21/efefffffffffefffeg21/6g15/efefefffffffeg12/eef",
  "fffeeg23/6g22/e7ffffeffffffag10/effffffeg39/bffbbfffbfbg32/eefffffag10/effbfefefefffff",
  "ffbfbbg124/efeg31/eg12/effefff6fffff6g10/7ffffeeefeg26/7g54/eg46/eg17/7g22/eg289/7g21/",
  "bffbbfffffffbffbg22/bbg26/bf3bg118/efeff77g10/7g12/efffff7g16/77ffffe6g22/6ffefffffeff",
  "eg11/6ffffff7g10/7g14/bffffbbg14/6ffbg20/6ffbg234/"]

/-- Packed bitset 59 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask59 : Nat := sunMask% [
  "g26/7g42/7g15/b7ffbg13/bf3g105/eeg18/6g29/7g23/7fffffeg107/2g16/7eg11/3g10/7fffff7g102",
  "/7fffff6g37/eg21/eg40/efffffeeg59/bg263/eg33/eg19/6fffff6g10/7fffffeeg28/7g101/eg364/b",
  "g25/bg27/bf3g124/77g10/7g18/7g22/e6g22/6g11/eg11/effffff7g70/effbg234/"]

/-- Packed bitset 60 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask60 : Nat := sunMask% [
  "g37/bfbg21/bfffbfff7g15/bfffbg13/bg41/efffeg19/eeffeffeg76/afafffff7fffag11/bf7fffff7g",
  "15/ag61/ag25/efffffffff3g19/efffffffff3g10/7g215/eeg29/eg22/efffffeffffffbg10/eg46/bff",
  "fbg38/eeg16/effffffffefffffffbfbg159/eg12/effffff6g22/eg131/eg17/7g334/bfffbfffffffbg2",
  "5/bg27/bf3g136/7g18/7g16/77ffffe7g22/6ffeffffffffeg11/eg32/bg20/effbg20/eg237/"]

/-- Packed bitset 61 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask61 : Nat := sunMask% [
  "g26/7g11/7fbg28/7g16/7ffbg11/bfff3g105/eeg40/bf7fffff7fffag19/7fffffefffffffffag17/bfb",
  "g47/7g23/efffff2g10/7ffffffeg11/3g78/bg29/bg10/7g39/efffeg21/7g17/efffffffffeg12/eeg29",
  "/7g353/6fffff6g17/eg148/7g22/eg311/bffbbfffffffbg25/bbg26/bfbbg120/eg14/7g18/7g22/e7g3",
  "4/eg11/6g17/7g14/bg44/6g237/"]

/-- Packed bitset 62 in the quad geo1r05pos z certificate. -/
noncomputable def certificateQuadGeo1R05PosZMask62 : Nat := sunMask% [
  "g39/bbg48/bg11/bfff3g48/bbg20/eg20/bffeffffffffbfeeg40/bfbfffff7fffag19/7g15/ag17/bfbg",
  "41/bbg28/efffff3bg28/3g78/bg29/bg10/7g106/eeg65/bg317/6g22/eg149/7g334/bffbbfffffffbg2",
  "5/bbg26/bf3bg135/7g18/7g22/e7g34/eg11/7g32/bg44/7g237/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R05PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R05PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R05PosZMask2
private noncomputable def m5 : Nat := certificateQuadGeo1R05PosZMask3
private noncomputable def m6 : Nat := certificateQuadGeo1R05PosZMask4
private noncomputable def m7 : Nat := certificateQuadGeo1R05PosZMask5
private noncomputable def m8 : Nat := certificateQuadGeo1R05PosZMask6
private noncomputable def m9 : Nat := certificateQuadGeo1R05PosZMask7
private noncomputable def m10 : Nat := certificateQuadGeo1R05PosZMask8
private noncomputable def m11 : Nat := certificateQuadGeo1R05PosZMask9
private noncomputable def m12 : Nat := certificateQuadGeo1R05PosZMask10
private noncomputable def m13 : Nat := certificateQuadGeo1R05PosZMask11
private noncomputable def m14 : Nat := certificateQuadGeo1R05PosZMask12
private noncomputable def m15 : Nat := (sunMask% ["g2160/"])
private noncomputable def m16 : Nat := (sunMask% ["g2160/"])
private noncomputable def m17 : Nat := certificateQuadGeo1R05PosZMask13
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := (sunMask% ["g2160/"])
private noncomputable def m20 : Nat := certificateQuadGeo1R05PosZMask14
private noncomputable def m21 : Nat := certificateQuadGeo1R05PosZMask15
private noncomputable def m22 : Nat := certificateQuadGeo1R05PosZMask16
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := (sunMask% ["g2160/"])
private noncomputable def m25 : Nat := certificateQuadGeo1R05PosZMask17
private noncomputable def m26 : Nat := certificateQuadGeo1R05PosZMask18
private noncomputable def m27 : Nat := certificateQuadGeo1R05PosZMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo1R05PosZMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R05PosZMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R05PosZMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R05PosZMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R05PosZMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R05PosZMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R05PosZMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R05PosZMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R05PosZMask28
private noncomputable def m36 : Nat := certificateQuadGeo1R05PosZMask29
private noncomputable def m37 : Nat := certificateQuadGeo1R05PosZMask30
private noncomputable def m38 : Nat := certificateQuadGeo1R05PosZMask31
private noncomputable def m39 : Nat := certificateQuadGeo1R05PosZMask32
private noncomputable def m40 : Nat := certificateQuadGeo1R05PosZMask33
private noncomputable def m41 : Nat := certificateQuadGeo1R05PosZMask34
private noncomputable def m42 : Nat := certificateQuadGeo1R05PosZMask35
private noncomputable def m43 : Nat := certificateQuadGeo1R05PosZMask36
private noncomputable def m44 : Nat := certificateQuadGeo1R05PosZMask37
private noncomputable def m45 : Nat := certificateQuadGeo1R05PosZMask38
private noncomputable def m46 : Nat := certificateQuadGeo1R05PosZMask39
private noncomputable def m47 : Nat := certificateQuadGeo1R05PosZMask40
private noncomputable def m48 : Nat := certificateQuadGeo1R05PosZMask41
private noncomputable def m48c0 : Nat := certificateQuadGeo1R05PosZMask42
private noncomputable def m49 : Nat := certificateQuadGeo1R05PosZMask43
private noncomputable def m50 : Nat := certificateQuadGeo1R05PosZMask44
private noncomputable def m51 : Nat := certificateQuadGeo1R05PosZMask45
private noncomputable def m52 : Nat := certificateQuadGeo1R05PosZMask46
private noncomputable def m53 : Nat := certificateQuadGeo1R05PosZMask47
private noncomputable def m54 : Nat := certificateQuadGeo1R05PosZMask48
private noncomputable def m55 : Nat := certificateQuadGeo1R05PosZMask49
private noncomputable def m56 : Nat := certificateQuadGeo1R05PosZMask50
private noncomputable def m57 : Nat := certificateQuadGeo1R05PosZMask51
private noncomputable def m58 : Nat := certificateQuadGeo1R05PosZMask52
private noncomputable def m59 : Nat := certificateQuadGeo1R05PosZMask53
private noncomputable def m60 : Nat := certificateQuadGeo1R05PosZMask54
private noncomputable def m61 : Nat := certificateQuadGeo1R05PosZMask55
private noncomputable def m62 : Nat := certificateQuadGeo1R05PosZMask56
private noncomputable def m63 : Nat := certificateQuadGeo1R05PosZMask57
private noncomputable def m64 : Nat := certificateQuadGeo1R05PosZMask58
private noncomputable def m65 : Nat := certificateQuadGeo1R05PosZMask59
private noncomputable def m66 : Nat := certificateQuadGeo1R05PosZMask60
private noncomputable def m67 : Nat := certificateQuadGeo1R05PosZMask61
private noncomputable def m68 : Nat := certificateQuadGeo1R05PosZMask62

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [23497, 19404, 17081, 134142, 5538, 92219, 153162, 13783, 13686, 59591, 154592, 155354, 121232,
    134751, 295, 21613, 62780, 31524, 130772, 61054, 14048, 135007, 86119, 13831, 19562, 21926,
    25820, 92322, 51184, 19936, 19727, 22445, 5852, 62695, 34596, 137016, 5970, 1585, 136960,
    184683, 6265, 60500, 188875, 101489, 54684, 68611, 19761, 6617, 52538, 157453, 164698, 81196,
    63088, 38881, 50933, 77872, 137063, 96536, 113805, 14428, 72172, 52884, 6085, 26008, 6630,
    23624, 158040, 134307, 149281, 34169, 97511, 85011, 31305, 49316, 55978, 71815, 171869,
    183423, 137025, 168488, 66045, 56087, 150183, 78117, 47701, 5865, 17742, 189695, 25988, 97534,
    147862, 50433, 34482, 5998, 95218, 1270, 15507, 14113, 42088, 60605, 173540, 62145, 124203,
    1605, 67718, 52596, 39961, 135262, 191887, 86554, 34879, 96809, 149016, 76955, 54871, 86223,
    51629, 63206, 15126, 21773, 98693, 180239, 67729, 113951, 30158, 91338, 105454, 7712, 159452,
    187451, 40278, 145411, 136165, 25303, 51645, 122897, 144473, 125974, 127789, 168538, 9010,
    47849, 150544, 92701, 47037, 135866, 166747, 92835, 63931, 60740, 135692, 135704, 27452,
    20815, 94808, 98280, 105928, 41346, 54989, 155630, 20912, 73798, 87699, 195430, 48003, 149610,
    82493, 61578, 79052, 176877, 2314, 76766, 87431, 174790, 68787, 135118, 101742, 150474, 97787,
    9526, 41687, 95773, 109231, 21785, 168856, 47864, 127743, 35419, 49602, 23831, 9160, 141865,
    158376, 141258, 15267, 14806, 101811, 30228, 137327, 134452, 64060, 98738, 186728, 105712,
    63625, 99095, 164905, 72967, 145937, 96382, 87463, 134970, 53605, 91389, 153298, 47581, 48044,
    102418, 174049, 27283, 19161, 57224, 111862, 118215, 15966, 174106, 60141, 24795, 51520,
    86262, 47667, 95856, 82360, 93053, 35692, 35704, 41704, 9060, 146086, 81315, 9216, 30213,
    162133, 67290, 90662, 95329, 164725, 141925, 40852, 14857, 73523, 64274, 105775, 15925,
    158779, 27355, 9456, 42299, 109425, 171219, 206210, 217216, 163196, 64439, 64454, 201399,
    204263, 156016, 96477, 57649, 128275, 60238, 137776, 122063, 142196, 195891, 69716, 211176,
    116152, 184922, 189897, 137841, 219104, 177473, 210535, 9987, 10000, 132188, 181950, 156070,
    190762, 99316, 203549, 169258, 211874, 213853, 189920, 180389, 109458, 178648, 124325, 93424,
    181236, 169357, 43037, 151274, 204629, 57764, 206226, 183329, 125135, 103576, 116496, 57832,
    186142, 151341, 93529, 123262, 119312, 91183, 74940, 112993, 83772, 75023, 221308, 160521,
    44311, 177755, 187886, 37431, 113041, 115413, 107433, 180636, 142916, 202455, 44410, 89127,
    158967, 221327, 213690, 37629, 201650, 44560, 187911, 161397, 133172, 94305, 167425, 123714,
    204486, 213998, 138677, 121929, 214021, 104286, 147068, 172805, 11962, 184200, 214034, 16531,
    109830, 216748, 95624, 96219, 79742, 107727, 159307, 207078, 136552, 200794, 118560, 211448,
    12170, 178258, 214071, 130199, 24974, 152325, 75504, 197725, 188692, 155212, 172942, 113115,
    211491, 176535, 95177, 123933, 187929, 89479, 45054, 206151, 45086, 75839, 184277, 152479,
    48976, 127861, 23898, 189403, 201116, 140015, 115199, 179112, 65231, 160882, 108116, 68351,
    12703, 214148, 192894, 124039, 171021, 65325, 68401, 126720, 213701, 171454, 221333, 111368,
    188250, 147669, 13022, 32388, 179271, 29457, 89884, 212852, 164556, 171566, 207799, 134042,
    110577, 174377, 214841, 221359, 183304, 175416, 221360, 198649, 65769, 202424, 70622, 101054,
    124446, 136828, 212889, 212188]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [32423, 199625, 198686, 65803, 171514, 62358, 153030, 108742, 168335, 175430, 59493, 113711,
    103272, 38696, 17061, 101185]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [5502]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5502]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [19390, 5530, 5516, 17109, 158143, 57, 46008, 31461, 94608, 30723, 77909, 21905, 33701, 60432,
    31566, 25191, 31064, 191, 5657, 96622, 101213, 371, 70716, 97317, 50849, 46049, 33908, 86542,
    29850, 17711, 5718, 33869, 76645, 20061, 23578, 65924, 148963, 19428, 71377, 39726, 148954,
    39353, 31949, 180222, 96850, 39142, 141195, 14400, 71997, 134230, 71932, 34344, 477, 68636,
    178408, 175543, 6039, 34357, 150086, 80686, 153253, 5952, 19639, 49337, 91580, 185988, 47155,
    24342, 1159, 22035, 22587, 19750, 6457, 170710, 67227, 14198, 19788, 61244, 20087, 54706,
    102005, 91616, 144455, 67904, 97623, 15536, 153220, 105403, 47752, 50573, 15641, 102174,
    141950, 32806, 13971, 67760, 18027, 46736, 148440, 55881, 86501, 21598, 81804, 33410, 115537,
    49794, 162939, 217052, 150528, 203760, 115923, 122928, 153851, 56502, 122299, 20973, 155704,
    193434, 137394, 8932, 8212, 31904, 1233, 13940, 35034, 39037, 155027, 136572, 134271, 161794,
    101504, 40550, 131406, 63367, 63847, 24596, 87531, 202939, 82263, 121871, 163125, 159611,
    174864, 149576, 2677, 21679, 82404, 41382, 8757, 56524, 115712, 90672, 128163, 137548, 98859,
    47131, 64317, 114706, 73589, 8162, 64328, 97854, 120156, 111895, 55084, 30452, 24131, 60781,
    57549, 9818, 130446, 221385, 190634, 194435, 207517, 208589, 37535, 147052, 149991, 205863,
    5013, 212085, 28845, 178986, 180672, 123777, 5319, 187227, 171637, 30566, 217926, 78685,
    113348, 147506, 189414, 160876, 45216, 21466, 143318, 76200, 145279, 118679, 214793, 215125,
    71350, 76300, 76320, 76350, 45920]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54011, 30712, 18672, 60427, 22290, 126843, 46124, 29753, 22416, 142, 19529, 46078, 96879, 5794,
    72182, 38845, 39605, 62858, 39100, 153766, 145285, 2585, 66530, 40949, 13155]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R05.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo1R05PosZ_c6` for the quad geo1r05pos z case. -/
noncomputable def quadGeo1R05PosZ_c6 : List Nat :=
  [60427, 150011, 126843, 22416, 50808, 46124, 5785, 72182, 39297, 142, 33829, 19514, 76557,
    19542, 62858, 39100, 168419, 2479, 38835, 110339, 19881, 32018, 159393, 9112, 2585, 68552,
    164883, 20885, 13871, 97567, 49366, 49686, 80234, 176049, 7427, 72619, 130567, 213389, 206257,
    112036, 68009, 155792, 163167, 66530, 48095, 86844, 40949, 75079, 144634, 181091, 24910,
    48894, 65161, 113483, 213152, 84816]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 5, 8) (1, 1, 0)
  quadGeo1R05PosZ_c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [38, 30712, 21953, 31245, 18672, 161531, 17154, 31637, 22290, 29753, 33829, 136069, 22416,
    19529, 76557, 39450, 96879, 38871, 46306, 130137, 57003, 2479, 9112, 3084, 39100, 14144,
    72498, 165631, 167844, 176049, 213385, 120950, 56798, 119671, 112036, 2585, 30047, 95575,
    20884, 120267, 128981, 144634, 83792, 44641, 194919, 113483]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [18672, 161531, 150011, 126843, 22416, 23794, 22290, 46124, 319, 39297, 19514, 46306, 54061,
    81784, 110339, 96073, 2479, 134240, 130924, 39605, 136069, 14144, 6982, 122249, 176049,
    159393, 67874, 68009, 38871, 72014, 213389, 120950, 206257, 9112, 112036, 115776, 126085,
    95575, 27234, 20885, 9430, 75079, 125594, 202643, 143301, 213152, 13155, 139141]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [5530, 5516, 158143, 55385, 57, 46008, 31566, 103371, 111231, 49280, 77909, 5603, 23794, 94608,
    126843, 21905, 25191, 101213, 76645, 33955, 122153, 72014, 17711, 54061, 71543, 6369, 39297,
    65924, 19881, 96850, 21982, 22003, 168419, 119563, 87241, 183468, 180222, 97567, 101280,
    21598, 166425, 153220, 78141, 68636, 14198, 110339, 81804, 33410, 71997, 20061, 5952, 118098,
    22591, 49337, 178408, 87173, 47155, 17991, 22035, 101261, 39816, 170710, 80234, 47752, 49794,
    122249, 50573, 176049, 1518, 24304, 130845, 80686, 49366, 92077, 15641, 63367, 98250, 213389,
    203760, 47983, 35034, 46736, 148440, 103751, 115600, 67757, 26202, 104780, 97761, 159393,
    24574, 180243, 67874, 115923, 73279, 150594, 9112, 112036, 68009, 68552, 60056, 98781, 137526,
    27234, 64204, 98859, 137394, 191978, 150086, 32806, 134271, 67830, 130567, 188287, 82152,
    159588, 206257, 24602, 118779, 202943, 47083, 51726, 53546, 136042, 2180, 214708, 15347,
    144514, 20973, 18262, 102343, 137548, 41478, 87824, 47131, 68605, 20401, 193434, 155725,
    64328, 93020, 36269, 48095, 86844, 87777, 82703, 204118, 9870, 220153, 214296, 175818, 116304,
    183901, 221398, 173913, 198262, 193297, 116586, 75079, 181091, 221423, 205863, 32335, 187023,
    191237, 156775, 21409, 205123, 44903, 133606, 185691, 86988, 180755, 78685, 117607, 50226,
    138947, 147507, 189414, 120600, 202647, 121474, 65344, 145279, 45554, 221438, 16870, 214408,
    25102, 168786, 148323, 76320, 193024, 90003, 59520]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [19390, 17109, 30727, 50808, 130728, 33701, 142, 97317, 72182, 5657, 33908, 5785, 31064, 70716,
    19514, 76557, 38835, 39142, 19542, 62858, 39353, 371, 5718, 86542, 34357, 39726, 52826, 14400,
    50849, 19428, 25539, 31904, 19639, 154623, 6457, 39485, 185984, 54706, 177253, 6039, 67904,
    1159, 13971, 147808, 67760, 136572, 19788, 97623, 24217, 95521, 32018, 64317, 23107, 13871,
    17390, 23578, 6871, 39395, 55881, 148954, 86501, 15536, 72619, 143719, 174864, 149576, 51842,
    163167, 141950, 56502, 56524, 66530, 2925, 112116, 111895, 77513, 60781, 119240, 122068,
    42516, 130446, 221385, 136513, 190634, 110710, 213674, 37535, 149991, 28845, 180672, 48894,
    115452, 217926, 160876, 143318, 218785, 167665, 45920]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [33656, 13524, 50295, 17109, 18796, 151, 33701, 130728, 142, 19514, 96622, 5718, 39726, 52826,
    33822, 19428, 25539, 39690, 34357, 130742, 166355, 6457, 24217, 13871, 105202, 1032, 39395,
    97623, 122891, 49754, 177253, 61982, 32018, 121803, 64317, 23106, 82504, 56023, 97640, 25207,
    136572, 70763, 150257, 1630, 26536, 95521, 131406, 54887, 60729, 57340, 87560, 57171, 73500,
    149586, 200827, 47091, 8863, 66540, 2925, 161584, 20992, 77513, 3290, 60781, 57459, 119240,
    126292, 130446, 190634, 213725, 133207, 149991, 28845, 191192, 5086, 115452, 48897, 167665]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [19390, 161531, 17109, 60432, 33701, 31064, 97317, 5657, 136069, 70716, 33908, 150031, 96622,
    319, 134240, 29850, 33869, 50849, 39142, 130742, 105200, 22448, 39353, 134230, 71932, 86542,
    150147, 14400, 55522, 34357, 1159, 13971, 147808, 148954, 52897, 6457, 96073, 87205, 49754,
    54706, 32525, 46049, 19428, 23578, 19639, 154533, 130924, 97623, 32018, 34898, 131406, 193270,
    64317, 6039, 25207, 18001, 18027, 55881, 19788, 185988, 130541, 161838, 40550, 162939, 111813,
    87805, 115776, 149576, 95575, 141950, 40833, 56502, 56524, 90672, 128163, 23107, 82504, 60781,
    122068, 130446, 221385, 136513, 190634, 180376, 145717, 83869, 37535, 62324, 149991, 28845,
    30566, 217926, 75734, 177951, 160876, 45216, 143301, 143318, 124115]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [33656, 13524, 19390, 17109, 55646, 151, 150031, 187372, 130742, 186108, 33822, 25539, 21627,
    168982, 52826, 96622, 87205, 319, 105202, 166355, 94717, 96073, 32018, 31904, 25896, 29861,
    25207, 154533, 29880, 46871, 78012, 124286, 56023, 97640, 33292, 13971, 120857, 31748, 150257,
    95521, 34898, 131406, 193270, 162939, 111813, 60729, 87560, 57171, 56502, 73500, 149586,
    47091, 61294, 8863, 23107, 82504, 136513, 213725, 218360, 28845, 120470, 5086, 115452, 48897,
    217926, 177951, 16953, 195138]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [13524, 33656, 61775, 17081, 55385, 23794, 21905, 49280, 92219, 5613, 103371, 111231, 77911,
    33776, 60995, 31315, 59591, 33822, 97308, 61865, 55646, 13781, 101203, 96622, 25539, 34067,
    6115, 39290, 111485, 52826, 181612, 168419, 101280, 60874, 165624, 25724, 71543, 101261,
    111415, 6265, 79119, 97567, 105202, 96930, 111460, 33976, 168488, 31307, 150257, 78141, 54061,
    150103, 53370, 198850, 79027, 71699, 97623, 17392, 19927, 134955, 6630, 103751, 97511, 92322,
    150086, 1032, 34526, 34660, 5865, 6482, 134859, 61207, 137016, 130845, 56023, 47701, 70763,
    78117, 17390, 60548, 80686, 68787, 105264, 26117, 90490, 207599, 1487, 86554, 30144, 101742,
    7712, 77234, 118869, 187451, 122897, 32914, 18117, 114747, 102221, 24304, 154370, 141895,
    20401, 68157, 176879, 158088, 20992, 87314, 137127, 62075, 199076, 98549, 147880, 165374,
    129928, 7653, 111731, 150445, 141758, 26316, 201380, 26328, 98021, 189725, 51600, 96982,
    26599, 198129, 26348, 120931, 98105, 9499, 72773, 137115, 191752, 20620, 180243, 191283,
    15138, 130567, 122224, 67874, 82152, 63868, 161849, 150544, 67937, 78419, 9216, 175589, 73346,
    32668, 96352, 140363, 36097, 2719, 135741, 64060, 106000, 189740, 8067, 47091, 105775, 92996,
    155721, 130301, 181017, 170847, 61552, 22182, 67480, 23106, 73634, 77513, 2308, 68178, 181651,
    77525, 8977, 77197, 144440, 79297, 8241, 51304, 86560, 126982, 34879, 159429, 62705, 148028,
    15217, 159588, 109202, 150722, 115863, 137299, 148699, 164860, 9060, 81315, 153835, 64019,
    61523, 161194, 63580, 186646, 90662, 206515, 35595, 24509, 41443, 137351, 98898, 131611,
    67345, 68605, 79048, 24795, 57285, 95864, 87777, 137240, 53105, 125965, 166434, 55595, 149586,
    24035, 137367, 174049, 8876, 57224, 2925, 93020, 91722, 54448, 42079, 202945, 150939, 216563,
    215503, 146112, 42291, 184734, 131901, 196862, 131909, 171219, 149672, 143829, 161914, 204284,
    175818, 51990, 174009, 106259, 126329, 132236, 156070, 48214, 127500, 43037, 128337, 102712,
    48262, 10225, 198584, 213725, 205218, 16129, 122390, 10311, 27989, 99671, 83103, 158329,
    53859, 214507, 116586, 198280, 138223, 71317, 114363, 151380, 151396, 57939, 55258, 36679,
    106804, 191514, 142485, 216225, 88611, 132667, 86894, 134933, 198299, 203350, 186032, 134625,
    79664, 186095, 156476, 200175, 123556, 213372, 199991, 4804, 4845, 133060, 188777, 191828,
    50160, 156548, 154990, 107326, 157877, 37309, 121913, 212079, 75030, 129013, 75079, 181101,
    167355, 133207, 204484, 96681, 37781, 77665, 110419, 194101, 193112, 138724, 37851, 215701,
    58745, 221452, 192274, 84170, 118592, 140474, 29112, 185691, 113191, 115452, 48897, 84251,
    182572, 12344, 89491, 158010, 38029, 115172, 140965, 75846, 200368, 29207, 181137, 75923,
    144654, 38187, 133747, 189344, 212579, 65077, 50226, 23898, 70270, 138931, 147507, 120600,
    180854, 177987, 202647, 66786, 207358, 214577, 29226, 108295, 103112, 157064, 67166, 67378,
    168218, 52979, 128051, 59316, 200434, 45471, 139831, 215945, 38506, 183216, 29391, 216160,
    84760, 216182, 103620, 183712, 13218, 165879, 201151, 49034, 206039, 153519, 164603, 84806,
    13307, 25102, 198649, 70564, 70607, 70622, 115216, 204777, 212188, 168786, 148333, 192992,
    186447, 89904, 182907, 168309, 182912, 108742, 62517, 214432, 90003, 140310, 199739, 65870]
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, -1, 2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private noncomputable def c15 : List Nat := [5502]
private theorem eq15 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [5502]
private theorem eq16 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23497, 134142, 19404, 5530, 158143, 18796, 94608, 126843, 130742, 151, 86119, 157462, 121232,
    17711, 187372, 155354, 122153, 33955, 23984, 101489, 166355, 54684, 587, 39297, 158040,
    134307, 97534, 71997, 94717, 149281, 80234, 183468, 19881, 17991, 85011, 186098, 29784, 52884,
    22591, 113775, 72153, 29880, 33410, 81196, 29861, 19727, 17742, 137025, 14428, 110339, 25207,
    30124, 113805, 104780, 213389, 118215, 139966, 19817, 49651, 14113, 1238, 33292, 21982, 1095,
    38910, 53219, 49366, 5952, 1585, 47225, 49794, 66172, 128377, 176049, 7385, 47803, 144373,
    110653, 40238, 159393, 34908, 24574, 131406, 103804, 63206, 78012, 98250, 200141, 112198,
    139368, 203760, 135866, 60729, 64204, 64274, 155069, 51963, 150183, 47155, 22445, 30811,
    50933, 130541, 95521, 91336, 148675, 77991, 136165, 25316, 15675, 21773, 144473, 125974, 9010,
    80015, 66289, 24610, 95819, 14806, 57340, 52678, 30213, 118899, 67290, 73500, 20973, 137548,
    131809, 56922, 55003, 124286, 87824, 8863, 47131, 77474, 9430, 96918, 2241, 191978, 61578,
    166707, 61591, 82504, 27355, 216830, 202965, 212413, 93220, 146143, 42544, 69776, 109512,
    132407, 183329, 132430, 151341, 18423, 196957, 196009, 21285, 218360, 83772, 205841, 143037,
    110994, 32335, 120470, 109830, 178258, 44903, 18575, 86988, 184277, 79837, 170360, 152479,
    214107, 167528, 213629, 134042, 152921, 124597, 221360, 113649, 104505, 136828, 121711,
    104533, 76389, 195175, 193024, 153128]
private theorem eq17 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [5502]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [5502]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [60416, 13599, 5516, 57, 17109, 31566, 150031, 21627, 153162, 153759, 14048, 168982, 72294,
    135007, 136428, 55978, 25988, 61980, 32018, 154592, 319, 96850, 22035, 35034, 67618, 52596,
    109160, 25896, 76766, 171928, 189695, 183423, 39388, 31748, 145019, 127789, 61294, 137394,
    15966, 21926, 22030, 49271, 78153, 24325, 97640, 51184, 34482, 155403, 5947, 46736, 144836,
    148353, 191887, 1518, 81939, 27062, 144460, 63367, 188287, 168538, 20647, 27214, 137334,
    200827, 48044, 155683, 181720, 64328, 174106, 162304, 78474, 36326, 214296, 178584, 173913,
    169357, 168440, 22533, 134614, 121929, 44955, 207799, 167659, 183304, 202424, 16953, 199703,
    195138, 91559]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [49214, 13599, 60416, 21525, 49180, 57, 136428, 153759, 21627, 111233, 29773, 168982, 1248,
    55978, 39395, 171928, 17316, 84982, 25896, 186155, 6813, 39388, 61980, 109160, 34741, 67684,
    39739, 122883, 148353, 128434, 62103, 103940, 145019, 22030, 46433, 24325, 97640, 25606,
    39064, 148998, 144836, 119480, 23615, 180237, 153884, 131258, 122979, 119172, 59949, 35358,
    148042, 166627, 121888, 51423, 200827, 27495, 20980, 162304, 52577, 36326, 3021, 142106,
    171739, 163211, 214296, 184980, 178584, 169357, 44955, 29142, 124404, 212300]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [23497, 13599, 49214, 60416, 21525, 49180, 13728, 22546, 18796, 187372, 151, 33955, 134181,
    126879, 94608, 135013, 31561, 17316, 55756, 136428, 153759, 29773, 17711, 21627, 31265,
    136438, 200007, 84966, 14520, 24192, 1248, 94717, 38960, 62837, 167845, 39739, 141705, 84982,
    71558, 39395, 186155, 72153, 80234, 39368, 6813, 39388, 29880, 33410, 183468, 1580, 39338,
    144401, 186098, 140032, 46433, 19817, 1238, 25606, 25207, 33521, 34649, 145330, 1095, 39064,
    34741, 29930, 62980, 148998, 22591, 67684, 110339, 128434, 62103, 148675, 145831, 78153,
    61296, 62931, 113775, 178417, 148353, 46890, 7385, 110643, 7414, 82045, 131258, 119172, 95817,
    166627, 57340, 52678, 73371, 51423, 77474, 109162, 20980, 49972, 27355, 98961, 22030, 47155,
    53219, 30811, 5952, 6084, 119480, 130541, 163053, 91336, 47803, 1513, 166385, 34908, 145875,
    35198, 134753, 159390, 135315, 25316, 63034, 125974, 98250, 59949, 35358, 9515, 200141,
    141979, 148042, 139368, 67964, 36384, 77350, 60729, 60012, 102255, 73389, 79405, 148737,
    82403, 71412, 41983, 26518, 18282, 66570, 96918, 52878, 162304, 52577, 166707, 56960, 82504,
    106038, 49623, 3021, 41624, 57459, 142106, 93220, 171739, 149655, 9938, 69776, 177502, 210455,
    67131, 218671, 21285, 37265, 218360, 83772, 143037, 110994, 32335, 204440, 218386, 37812,
    216276, 156838, 44955, 84224, 140994, 94604, 59237, 152662, 214686, 108327, 52743, 125268,
    207811, 219646, 53173, 201938, 76389, 212300, 153556]
private theorem eq22 : m14 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [5502]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [5502]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [19404, 5545, 33670, 111233, 25423, 330, 157462, 319, 55659, 25896, 5744, 25587, 34596, 79182,
    168982, 71948, 5734, 97640, 171928, 23984, 6467, 103940, 40238, 53453, 99082, 171162, 78468,
    29792, 50891, 150183, 14113, 24325, 38910, 52884, 1215, 61142, 144836, 40438, 180237, 95521,
    144373, 159393, 7447, 102180, 115234, 34970, 112198, 36434, 24610, 79389, 101811, 32148,
    30851, 55003, 42212, 205550, 155943, 178584, 132277, 175018, 18423, 58468, 185576, 96508,
    29142, 86988, 77732, 162419, 214984, 13385]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [25140, 31498, 5545, 38727, 33670, 330, 25423, 190, 23528, 319, 103302, 126843, 25896, 54600,
    55659, 13640, 53094, 1215, 79182, 34320, 61142, 576, 78974, 53453, 14925, 50891, 5734, 993,
    79132, 6467, 40434, 180237, 102180, 115238, 34970, 101811, 32148, 171162, 194296, 60529,
    68171, 178584, 175018, 58468, 189481, 214984, 153073]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [17109, 5530, 57, 46019, 61775, 94608, 85, 22550, 153162, 60432, 96622, 31566, 33681, 157462,
    46212, 14048, 55718, 71948, 72014, 76645, 136069, 38871, 71997, 319, 180208, 32495, 134240,
    134230, 31315, 86542, 150086, 81188, 17392, 29861, 19925, 34482, 70775, 134293, 5865, 19639,
    6269, 199054, 47155, 39119, 96850, 38910, 31726, 54684, 17742, 5952, 39037, 95641, 127405,
    108865, 477, 114787, 60500, 54585, 165801, 565, 166355, 76586, 53285, 17488, 20061, 97448,
    39773, 32806, 13971, 14520, 49337, 72135, 195212, 6723, 80686, 95275, 189691, 170710, 39605,
    31904, 25207, 105243, 6617, 52519, 185984, 67618, 46736, 14221, 19784, 14363, 154533, 34328,
    993, 147808, 130924, 122769, 96073, 14135, 6630, 134271, 31971, 31748, 7021, 56583, 122642,
    97761, 98124, 51645, 72649, 15651, 153903, 17864, 130567, 67233, 2336, 31989, 54706, 115600,
    67737, 171938, 2479, 50573, 1518, 1848, 98082, 131406, 14765, 87508, 68803, 98699, 40300,
    15157, 162939, 67874, 101676, 26268, 96309, 145976, 14628, 78283, 26172, 150457, 155557,
    98600, 22923, 61431, 46871, 34875, 196642, 34898, 122668, 136155, 193270, 73180, 169051,
    20243, 203760, 155531, 87640, 82263, 129866, 159019, 60037, 183472, 96272, 2690, 53035, 21679,
    73589, 90840, 153349, 9430, 137394, 36226, 20430, 17682, 30431, 204212, 56224, 155581, 98638,
    90130, 177264, 176049, 98076, 145019, 72753, 135323, 77955, 9526, 168538, 47849, 150544,
    109202, 47430, 111813, 8456, 69137, 9112, 35431, 174862, 141258, 85121, 93075, 136042, 32714,
    73763, 150809, 35579, 2194, 150850, 121368, 41507, 60086, 103346, 47587, 149610, 131611,
    131630, 64328, 61570, 23107, 91722, 176086, 86244, 78474, 68178, 51255, 61417, 61989, 129542,
    211913, 200141, 148042, 165661, 135866, 112281, 148756, 161164, 95575, 164725, 63702, 27234,
    95711, 155630, 90982, 2219, 56502, 73798, 20973, 73507, 51923, 137382, 73554, 73575, 131589,
    57420, 155725, 66577, 115322, 2241, 120148, 61593, 51542, 95856, 22697, 24610, 7991, 61966,
    131805, 68092, 102343, 64204, 73859, 68605, 66573, 15966, 57285, 168949, 9659, 142086, 216830,
    181746, 145119, 82705, 163211, 207149, 126242, 192290, 146147, 82788, 112306, 157620, 157637,
    9870, 198157, 137775, 69716, 64566, 116152, 64589, 186428, 189897, 53708, 214723, 116218,
    194243, 204133, 128544, 189919, 156108, 93424, 214749, 32296, 196501, 48239, 202808, 221471,
    221480, 204629, 57764, 197344, 30533, 175018, 203111, 43190, 123279, 22533, 3905, 85682,
    145536, 16265, 184088, 130166, 163554, 74043, 163589, 125518, 209929, 154439, 170637, 126542,
    151582, 128786, 190654, 50056, 80842, 164967, 176214, 33069, 177000, 180017, 136470, 116847,
    160175, 10885, 179479, 91058, 60291, 112863, 77622, 83682, 104211, 4784, 125683, 28696,
    211816, 91425, 154810, 112940, 11514, 151954, 176319, 74940, 151992, 216325, 115155, 90398,
    180636, 129042, 122473, 48728, 213091, 62324, 161659, 81381, 133322, 121444, 24888, 154472,
    123777, 159307, 21409, 117356, 105073, 211438, 194919, 171394, 130199, 89342, 215733, 103032,
    213105, 172979, 29029, 216022, 170189, 211491, 155224, 103085, 118606, 219271, 75619, 30566,
    48913, 217926, 86484, 75734, 206151, 221495, 173153, 75808, 140994, 58961, 177951, 89612,
    219404, 156897, 59089, 205960, 65048, 70233, 12559, 196280, 190386, 180854, 202643, 115199,
    216529, 179112, 193926, 45245, 154526, 21455, 148650, 21466, 199455, 202911, 133874, 103112]
private theorem eq27c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [201969, 167617, 89698, 212165, 152709, 45471, 220729, 139831, 89730, 76200, 145279, 147656,
    174722, 147707, 32388, 213276, 23395, 118739, 215125, 110577, 153519, 45745, 183304, 13307,
    65749, 174384, 147768, 201897, 164665, 181287, 212889, 170539, 124115, 76320, 29606, 84902,
    211626, 168335, 67404, 45922, 153557]
private theorem eq27c450 : m27c0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 1, 2) (1, 1, 0) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [134824, 38, 5538, 22416, 19390, 46008, 134142, 5516, 158143, 17154, 135007, 110614, 18775,
    71932, 21905, 33869, 30723, 33701, 25191, 77909, 13781, 153720, 97317, 134215, 13831, 33908,
    31524, 81624, 22290, 220, 101213, 65873, 70716, 17711, 52884, 153253, 47701, 140087, 157453,
    96558, 22035, 148954, 87241, 15507, 65924, 71815, 34281, 29753, 29822, 34344, 71377, 34067,
    18904, 22003, 136960, 188875, 81804, 56087, 6039, 92322, 14144, 23578, 22448, 30819, 25235,
    67227, 21598, 66045, 65987, 47037, 95218, 1233, 35012, 135073, 14428, 52538, 19802, 40047,
    20003, 164836, 137613, 92835, 119671, 20815, 20884, 78117, 67904, 39133, 49316, 6016, 165631,
    68787, 57003, 162604, 91251, 122828, 91338, 15641, 15205, 24602, 95773, 202939, 163125,
    159611, 112036, 95464, 3084, 174864, 162261, 27214, 126085, 192425, 144515, 13940, 35034,
    39142, 155027, 18001, 76766, 148440, 67820, 68876, 165204, 54845, 131321, 176670, 35161,
    24574, 67042, 153921, 63367, 20269, 63847, 35349, 143733, 41687, 164860, 145395, 91745,
    127743, 36468, 36072, 125865, 15267, 157519, 73420, 81704, 41346, 120984, 164795, 141925,
    141950, 131549, 169123, 181812, 203052, 221385, 190762, 166930, 157726, 212956, 166947,
    129981, 78998, 149757, 78543, 219040, 128807, 145598, 128981, 130108, 202455, 160652, 149991,
    176778, 178986, 180680, 154117, 206861, 189414, 202219, 160876, 160882, 143301, 179172, 65304,
    84607, 162564, 32400]
private theorem eq28 : m27 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [18672, 30712, 371, 21953, 17295, 295, 55897, 141521, 162171, 153766, 92219, 134167, 115, 62780,
    17651, 13874, 19529, 76445, 18767, 53362, 49843, 17220, 21572, 39100, 6457, 68679, 91580,
    86501, 115537, 96879, 30158, 122936, 191, 51075, 168480, 78945, 7625, 34851, 148028, 63875,
    120950, 78209, 2570, 2585, 135704, 60781, 9818, 66707, 167082, 83792, 123764, 171433]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [18672, 85620, 13855, 59591, 21953, 141521, 62780, 68636, 23794, 92219, 119506, 183065, 19404,
    150011, 135041, 124203, 168480, 79276, 30158, 81262, 49366, 5970, 1585, 6457, 86501, 20087,
    51280, 7644, 105454, 26237, 137464, 148028, 15225, 87805, 35419, 91361, 42287, 60781, 130438,
    213514, 106733, 143872, 151541, 167019, 213934, 207517, 94305, 205123, 171433, 127861, 143318,
    179136]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [18672, 50287, 153137, 30712, 144081, 21953, 17507, 139281, 295, 76445, 144166, 18767, 5762,
    153766, 141067, 60995, 21572, 17651, 118836, 25587, 39013, 17220, 5927, 68679, 86501, 79276,
    80307, 56242, 49843, 73731, 13874, 115, 191, 24324, 55445, 25916, 162171, 115537, 96879,
    78945, 7625, 40550, 40587, 23951, 120052, 105894, 30276, 197145, 150925, 106733, 143872,
    167082]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [50287, 153137, 25402, 13855, 17507, 76445, 18767, 62780, 60995, 39013, 118836, 126849, 24232,
    139281, 21572, 17450, 24324, 68641, 56242, 115, 25896, 5927, 68679, 39516, 78945, 79278,
    49843, 105894, 150925, 39045, 134279, 25724, 46659, 7625, 62114, 40587, 21773, 137464, 120052,
    105874, 30276, 18237, 197145, 162586, 211048, 213514, 106733, 143872, 205123, 171433, 143256,
    170929]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [5538, 19390, 5516, 158143, 134142, 23505, 153137, 25402, 19404, 21905, 111231, 23718, 13855,
    101213, 130742, 85620, 145735, 5603, 55693, 23794, 33776, 13781, 29753, 150031, 141649, 32525,
    77909, 29822, 13831, 33955, 19562, 29850, 17711, 6039, 140087, 59583, 150183, 54615, 188875,
    18904, 186108, 62780, 91312, 54541, 55819, 34067, 21627, 65924, 71815, 113805, 78924, 31305,
    19881, 14113, 97640, 17744, 134307, 33410, 78141, 849, 25896, 55978, 22035, 87241, 42088,
    66172, 91251, 191887, 91338, 105454, 7726, 21773, 78012, 5927, 49366, 50933, 155027, 50533,
    158040, 14603, 154315, 144440, 122828, 20003, 124207, 159393, 105479, 24585, 144473, 125974,
    93020, 118215, 130301, 109160, 65987, 14961, 50474, 135755, 165204, 54845, 24574, 35837,
    15191, 147921, 24602, 95773, 112036, 68009, 56825, 15267, 8624, 99082, 131549, 18303, 61294,
    137548, 155069, 96576, 8224, 60588, 130541, 148353, 77197, 199076, 140736, 73129, 165370,
    80259, 136132, 40271, 187451, 19110, 144486, 131690, 9060, 21785, 202943, 121871, 87805,
    36468, 8515, 150781, 125865, 30213, 195259, 27214, 15306, 54947, 24509, 64131, 97037, 141950,
    73480, 162586, 79493, 41443, 18262, 166137, 105552, 171169, 48011, 8863, 47131, 193434, 30452,
    42287, 106100, 61831, 181760, 175818, 128249, 3521, 64786, 128337, 10268, 151295, 57832,
    18423, 213737, 116542, 159972, 145717, 123296, 114370, 106733, 143872, 78998, 88464, 219040,
    154037, 123402, 167877, 145598, 36984, 96025, 206650, 16424, 142720, 104949, 123601, 151872,
    206548, 192142, 100169, 80956, 160476, 37238, 218360, 210054, 187886, 202455, 78889, 120470,
    182420, 152306, 195777, 113191, 100641, 158010, 176585, 29142, 38029, 113293, 171433, 170360,
    154879, 133747, 167528, 120600, 143256, 210781, 173370, 179285, 206039, 193163, 171514, 89924,
    199703, 195138, 195175, 193024, 45965, 153128]
private theorem eq33 : m27 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [134824, 23497, 22416, 17081, 50287, 110614, 22290, 25191, 50849, 46008, 60699, 148963, 97317,
    153720, 92219, 135007, 22003, 39297, 17569, 122153, 21598, 126843, 59591, 33908, 49316,
    135073, 68641, 14428, 110339, 95218, 92322, 52884, 153253, 54061, 18027, 22591, 67227, 80234,
    97511, 15641, 81262, 153921, 9010, 78117, 17991, 23578, 5970, 35034, 1585, 39142, 18001,
    149281, 85011, 87431, 68787, 40047, 30144, 114082, 97787, 180243, 148028, 164860, 159611,
    20815, 60056, 2677, 173581, 141925, 73523, 27283, 15925, 57224, 114706, 115740, 166770,
    221385, 190762, 121013, 94305, 24974, 140015, 13022, 196699, 148323]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [23497, 13599, 17081, 55385, 110614, 46008, 55646, 126843, 151, 130772, 21926, 187372, 168419,
    25539, 372, 39297, 52826, 25988, 122153, 101489, 94717, 80234, 85011, 56023, 52884, 5947,
    14428, 110339, 183468, 150257, 15641, 59591, 33822, 60995, 135007, 95222, 130845, 19817,
    72294, 1585, 148440, 97511, 30144, 178317, 119207, 22030, 49271, 97567, 33292, 54061, 17991,
    60676, 35034, 76766, 22591, 149281, 87431, 68787, 135202, 97787, 129946, 180243, 63367,
    125041, 131789, 150925, 73500, 47091, 124286, 27283, 15925, 8876, 57224, 214296, 190762,
    214910, 200037, 169357, 75079, 44903, 115452, 38003, 184277, 49034, 124597, 202424, 16953,
    202274, 148323]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [134824, 38, 22416, 50287, 13771, 135007, 46008, 110614, 372, 134215, 220, 18775, 76445, 19582,
    60995, 153720, 22003, 22290, 33869, 91581, 97317, 34307, 118836, 18767, 21572, 17450, 68641,
    46659, 71615, 95222, 92322, 153253, 6016, 39142, 136567, 67227, 56242, 129946, 2677, 142025,
    20884, 49271, 78117, 62406, 13940, 96558, 35012, 59667, 5947, 60676, 35034, 76766, 148440,
    135073, 162171, 126849, 87431, 68787, 167866, 68876, 7625, 40587, 114123, 15641, 97787,
    153921, 143733, 60728, 105874, 9123, 174864, 36072, 131789, 150925, 166770, 221385, 166930,
    166947, 163856, 140221, 206570, 138947, 140015, 38307, 170929, 191689]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [134824, 23497, 38, 13599, 50287, 22416, 110614, 18775, 55646, 55385, 220, 153720, 151, 19582,
    372, 143, 39297, 53203, 39788, 68641, 72281, 60995, 148440, 110339, 174801, 153835, 19817,
    46531, 54061, 1585, 6016, 150073, 136567, 14561, 167866, 68876, 40587, 56242, 128388, 15626,
    155543, 8498, 164872, 131789, 150925, 87990, 71289, 154838, 170929]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [134824, 38, 5538, 22416, 19390, 30712, 5516, 46008, 49180, 25402, 17154, 153137, 50287, 71932,
    220, 110614, 81624, 115, 77911, 13771, 29822, 60995, 153720, 61865, 5762, 46168, 17507, 22290,
    31524, 18775, 76445, 18767, 65873, 139281, 39013, 137080, 153253, 15507, 22035, 71814, 97317,
    21572, 25587, 53203, 68641, 68679, 92322, 25896, 60676, 155027, 126849, 24232, 34281, 23794,
    118836, 24324, 113844, 35012, 5927, 6591, 136446, 67227, 51135, 134279, 148440, 193256, 78945,
    51205, 80307, 56242, 118869, 129946, 79381, 20884, 17711, 95222, 6039, 78117, 55445, 39133,
    49366, 6016, 39142, 30819, 46659, 65987, 180237, 7625, 131321, 20003, 90498, 145411, 183746,
    17820, 105368, 7086, 23951, 67046, 49843, 35265, 41043, 9034, 95773, 105894, 162261, 126085,
    192425, 131549, 13940, 39045, 1015, 34344, 46306, 5947, 35034, 162171, 154315, 62124, 102109,
    86554, 46702, 35805, 154265, 7100, 153921, 21773, 15205, 35349, 143733, 131677, 120052, 60728,
    118779, 9056, 145395, 20696, 105874, 9123, 87805, 61905, 163125, 95464, 115776, 36072, 9215,
    157519, 8022, 195259, 2113, 120984, 164795, 144515, 162586, 203052, 151104, 221385, 151191,
    211048, 166930, 143872, 166947, 128807, 127599, 128981, 197470, 215882, 130108, 202455,
    176778, 120531, 161428, 154117, 81087, 208978, 140221, 206861, 140015, 38307, 143256, 206901,
    219542, 29414, 220559, 162564, 32400, 117819]
private theorem eq38 : m27 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [21953, 134142, 144166, 158143, 33701, 134215, 13781, 135007, 25191, 144081, 141067, 295, 51184,
    153766, 17651, 21905, 191, 33908, 17391, 165631, 18904, 65924, 188875, 19802, 162604, 13874,
    134165, 1233, 14144, 1070, 67820, 165204, 91251, 15065, 7644, 40550, 101742, 188908, 113833,
    202939, 73731, 27214, 141925, 119294, 91183, 133137, 148247]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 7, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [23505, 134142, 33701, 17450, 158143, 372, 19404, 136960, 21905, 25447, 32525, 79091, 188875,
    34067, 18904, 65924, 19802, 20269, 112036, 13874, 33908, 49271, 46531, 165631, 72281, 40047,
    167866, 165204, 91251, 153939, 63367, 131690, 105862, 202939, 127743, 36468, 27214, 145598,
    91183, 133137]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 5, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [55390, 23505, 13592, 17450, 158143, 372, 51184, 144081, 25447, 1070, 136960, 33701, 295, 17391,
    34019, 14102, 20269, 126832, 13874, 134165, 141067, 33908, 49271, 14144, 59667, 33239, 52552,
    72238, 162227, 72281, 167866, 165204, 15065, 56389, 115646, 166460, 153939, 113833, 59766,
    82159, 112176, 7983, 131690, 127743, 27214, 105732, 148247]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 7, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23505, 17450, 32525, 19404, 372, 111231, 86140, 755, 25447, 79091, 134165, 141067, 295, 80207,
    18904, 49437, 31850, 49271, 34354, 17391, 33294, 130817, 72281, 167866, 40271, 115646, 115648,
    153917, 153939, 59766, 63390, 63396, 159587, 105862, 202939, 145598, 95042, 75227, 118959]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 5, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [134824, 38, 23505, 25402, 153137, 22416, 46009, 49180, 50287, 5516, 19404, 220, 183763, 80637,
    80207, 110614, 60995, 372, 17450, 19582, 111231, 18775, 32525, 77911, 13771, 29822, 17300,
    25447, 153720, 139266, 118836, 18767, 62780, 53300, 29753, 46531, 126849, 53203, 18904, 55819,
    49437, 23794, 79091, 30819, 162171, 136446, 68641, 49271, 155403, 59667, 96055, 72281, 77179,
    15507, 1296, 60676, 6016, 130817, 46659, 164872, 18856, 1032, 5925, 49366, 135073, 65987,
    129946, 115648, 78012, 131690, 79389, 6039, 25896, 25849, 34344, 80535, 180237, 144440, 7625,
    35111, 125965, 127007, 141829, 56242, 50480, 15626, 159393, 40271, 118869, 23951, 7100,
    105862, 20884, 95222, 19817, 34354, 13940, 33294, 39133, 5947, 150073, 18001, 148440, 174818,
    50474, 7535, 14561, 167866, 68876, 67847, 60905, 122828, 87401, 8272, 102109, 20003, 35161,
    40997, 134378, 72736, 18117, 14794, 15126, 21773, 144473, 15191, 41657, 63396, 9034, 147921,
    60728, 9056, 20696, 109252, 202939, 87805, 174864, 8498, 131789, 32721, 18237, 158316, 162586,
    79493, 9902, 87990, 151104, 128249, 209075, 177487, 126309, 210560, 69930, 143872, 212956,
    191551, 187117, 188373, 145598, 36984, 163669, 202553, 205771, 206650, 163856, 37234, 180609,
    75176, 37621, 194101, 208964, 208978, 133747, 50230, 120600, 38307, 143256, 120608, 221513,
    133918, 135578, 121510, 147623, 220968, 76126, 215945, 29377, 216160, 124417, 170929]
private theorem eq43 : m27 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, 1, 4) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [17154, 134142, 5538, 158143, 19390, 17507, 81624, 23718, 22290, 97317, 76445, 21572, 92322,
    39013, 34281, 31524, 155027, 87241, 78117, 22035, 24232, 78945, 95773, 17711, 24324, 35012,
    35034, 39142, 25724, 188875, 67227, 154315, 131321, 17820, 19110, 153921, 72849, 118779,
    145395, 9123, 36468, 131549, 221385, 211048, 166930, 139468, 166947, 128981, 197470, 205841,
    176778, 172848, 170360, 140015, 118959]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 3, 8) (1, 1, 0) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [134142, 85620, 153729, 23718, 33749, 39297, 76445, 153759, 34307, 5603, 39788, 140087, 101401,
    153761, 13709, 894, 155027, 25724, 95446, 6515, 13783, 101534, 5906, 62919, 34394, 87241,
    154315, 125974, 49651, 1238, 956, 30805, 50933, 72153, 105837, 135755, 26328, 103955, 124674,
    144460, 72849, 22994, 36468, 73319, 2031, 79468, 110681, 31164, 175818, 163333, 71289, 91024,
    88464, 165738, 156611, 187886, 221522, 173705, 170360, 209020]
private theorem eq45 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, 1, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [17154, 5538, 17507, 33715, 46168, 5762, 61865, 46136, 81624, 33749, 168463, 76445, 92322,
    34281, 21572, 39013, 155027, 755, 31524, 22035, 101401, 2031, 19496, 78117, 33268, 87167,
    35012, 25724, 86140, 24232, 6515, 137080, 7969, 95773, 2815, 17711, 956, 55445, 5906, 35034,
    39142, 67227, 31850, 78945, 154315, 207599, 86554, 7043, 17820, 153921, 72849, 63390, 118779,
    145395, 9123, 61905, 131549, 31164, 211048, 139468, 128981, 197470, 176337, 75227, 107615,
    173705, 200264, 164517, 118959]
private theorem eq46 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 3, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [17154, 38710, 22310, 13728, 23718, 33749, 76445, 755, 330, 101534, 39013, 86140, 39788, 23741,
    939, 894, 50933, 6515, 137080, 2031, 19496, 13709, 33268, 87167, 62919, 72505, 24224, 31850,
    154315, 26328, 207599, 82538, 1238, 956, 101543, 5906, 67669, 131026, 135755, 78945, 80290,
    141756, 125850, 7051, 124674, 52650, 23672, 72849, 7969, 61905, 140401, 1960, 51419, 79468,
    51484, 31164, 88090, 163333, 211048, 78522, 216734, 151931, 156611, 75227, 173705, 189345,
    52299, 138946, 210781, 200264, 209020]
private theorem eq47 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, 1, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [19404, 60416, 55385, 153137, 23505, 53195, 25423, 18796, 94608, 46212, 85616, 25447, 55646,
    17711, 29792, 187372, 134181, 143, 60995, 139281, 130742, 319, 86542, 150031, 849, 1238,
    24325, 72294, 39119, 130819, 5952, 22030, 95222, 97640, 33292, 5925, 79182, 22591, 30760,
    21627, 76580, 39788, 31293, 168982, 477, 54541, 47155, 21982, 34526, 50933, 71377, 153759,
    108884, 49417, 155426, 17598, 55823, 200363, 149848, 103687, 96055, 195212, 78924, 39496,
    25896, 39297, 166355, 6515, 81899, 110339, 147862, 61219, 81800, 85011, 17390, 22441, 56114,
    140327, 72153, 80234, 90815, 56173, 34179, 53300, 67618, 19817, 29880, 164698, 54084, 186108,
    49271, 119480, 94692, 186155, 155403, 76786, 154315, 26275, 86623, 129928, 176824, 125965,
    8313, 40271, 20620, 178470, 122224, 141719, 40434, 135755, 103532, 22710, 149863, 111731,
    53105, 97984, 26308, 90130, 163053, 174801, 110653, 7414, 40997, 131258, 134753, 103804,
    122979, 7827, 119172, 70867, 15651, 27062, 144460, 191283, 73162, 53045, 20098, 56224, 102109,
    34875, 98076, 7712, 128388, 159393, 145019, 34898, 7447, 25316, 15138, 53458, 73243, 131690,
    113977, 81319, 18187, 57340, 71843, 102279, 119936, 63625, 179385, 110681, 73500, 102322,
    195428, 41964, 120009, 171169, 131630, 109160, 98470, 124292, 86244, 31989, 26268, 166526,
    124210, 55552, 149981, 193270, 191752, 36364, 62705, 20647, 115745, 112198, 139368, 15750,
    203760, 109013, 141611, 147921, 120048, 77350, 168857, 56813, 112242, 9562, 69181, 68009,
    143773, 57103, 20828, 61966, 79389, 79405, 63580, 174843, 24026, 120966, 125041, 131789,
    94808, 131560, 162584, 101894, 139417, 155069, 36226, 205550, 134528, 2241, 20980, 49972,
    36597, 30431, 169073, 96576, 98961, 2335, 168949, 8224, 41624, 42079, 166385, 9515, 148042,
    15738, 124740, 87805, 23018, 9160, 68925, 129610, 1960, 186718, 212989, 96352, 2719, 63553,
    148737, 79446, 148756, 54947, 18237, 51842, 22895, 3239, 2213, 47587, 8863, 139439, 57420,
    162304, 61552, 79048, 53631, 57287, 93025, 155740, 175983, 166707, 73642, 36326, 105313,
    20243, 109252, 2146, 31130, 63698, 158755, 102381, 137548, 47123, 77471, 77474, 149647,
    126233, 69469, 106100, 142106, 93220, 97076, 180324, 197195, 206210, 219088, 166415, 102561,
    197237, 110926, 31164, 69776, 64683, 88145, 128544, 184964, 110732, 178584, 3521, 213853,
    163333, 184997, 204197, 204335, 151243, 214749, 178664, 16061, 71289, 215663, 186255, 194436,
    215183, 10128, 204937, 202808, 126418, 168440, 217130, 126432, 128294, 175829, 10311, 175018,
    192533, 83095, 18423, 83110, 156185, 213737, 193661, 3894, 67512, 10566, 55270, 95015, 10603,
    191492, 106876, 215817, 154439, 78535, 206994, 160002, 48478, 60814, 85292, 164967, 214763,
    132651, 145598, 142607, 58128, 116853, 174515, 205616, 4405, 138430, 211132, 80430, 195193,
    142651, 140685, 145219, 127182, 175048, 213975, 188128, 11030, 11098, 28511, 188839, 148386,
    214514, 54335, 58198, 107123, 50134, 112825, 58251, 177722, 80612, 142720, 128969, 125709,
    199991, 112886, 123601, 74743, 158909, 187340, 218360, 11625, 83772, 128999, 75021, 168675,
    138606, 44284, 209333, 209583, 180609, 152012, 210035, 58468, 4901, 161754, 156671, 4927,
    218991, 143968, 167385, 78889, 183641, 152148, 94293, 176388, 37621, 211397, 107530, 177813,
    85588, 110991, 96681, 182420, 190900, 172805, 194101, 105042, 191213, 121444, 184234, 96508,
    58759, 208885, 192284, 84170, 124480, 29112]
private theorem eq48c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [195777, 84249, 38003, 44998, 29142, 38029, 89505, 100698, 86988, 124404, 23873, 100756, 200393,
    81124, 79813, 79837, 154879, 214105, 213629, 190376, 50230, 23898, 190386, 121960, 201757,
    189403, 117635, 108073, 45245, 21455, 12670, 68351, 59188, 125245, 144792, 143328, 152576,
    212805, 171021, 213697, 168768, 188022, 59237, 103114, 141446, 77732, 206031, 201998, 125268,
    79876, 160975, 89708, 121510, 139030, 76126, 215945, 129389, 29377, 196615, 117756, 152721,
    45554, 143521, 214400, 147687, 108448, 30665, 162575, 29457, 214797, 23395, 84733, 212852,
    205476, 127694, 183281, 84760, 29524, 167659, 165879, 49034, 206039, 206581, 124597, 13307,
    199610, 13343, 136828, 89904, 84878, 192369, 199659, 193016, 108789, 195175, 119031, 71372,
    45922, 214875, 108835, 103272, 191737, 202249]
private theorem eq48c450 : m48c0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -1, 2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -1, 2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [23497, 17081, 55401, 25402, 13599, 17111, 5516, 5522, 77909, 21905, 5603, 33955, 111231, 23794,
    97308, 151, 29753, 33776, 17342, 13783, 145735, 32525, 101203, 38871, 5744, 96622, 33822,
    30832, 161555, 52826, 181612, 59591, 108865, 71948, 29784, 25539, 96930, 17742, 136438, 31524,
    86115, 62780, 5947, 122153, 131121, 87241, 134955, 171100, 31305, 19881, 150257, 71997,
    134240, 20061, 17392, 19925, 19639, 6482, 96073, 185984, 61980, 29861, 30811, 49366, 94717,
    14561, 56023, 25207, 1032, 50533, 113805, 97534, 33410, 183468, 1605, 42088, 108981, 15016,
    66172, 35122, 77234, 115234, 24304, 99082, 76657, 130845, 34354, 96850, 1585, 39037, 134307,
    130541, 148353, 91336, 176049, 162510, 125974, 130567, 121888, 67290, 51923, 15385, 47091,
    61294, 124286, 174049, 181017, 60529, 49623, 56044, 60548, 78141, 67847, 207591, 86554, 30144,
    1848, 98124, 18117, 47000, 73180, 169051, 183797, 148028, 200141, 161849, 109202, 66289,
    78419, 60729, 24610, 9060, 95819, 153835, 41881, 20375, 206515, 35579, 8067, 24509, 95329,
    9282, 73480, 73798, 73507, 137334, 24726, 110507, 68605, 155725, 96918, 17682, 139966, 120148,
    61593, 27355, 55090, 202965, 146112, 163211, 27677, 42544, 175818, 214910, 64786, 32296,
    109512, 16129, 151341, 22533, 21285, 107326, 190179, 172769, 44903, 113191, 115452, 100641,
    158010, 16747, 38393, 189440, 201983, 157125, 129373, 139831, 38506, 145277, 52778, 89805,
    60399, 13312, 221360, 70622, 202274, 117959, 148323, 195138, 140310]
private theorem eq49 : m48 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -1, 4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [134142, 57, 153162, 31566, 158143, 60432, 103371, 168419, 14048, 29832, 29773, 136069, 31748,
    19562, 956, 55978, 95275, 165624, 17488, 97511, 97567, 22035, 154533, 188875, 189691, 130924,
    158040, 97623, 111255, 150183, 54684, 165801, 111415, 149281, 39739, 191887, 128377, 178317,
    103346, 118215, 78474, 49651, 76766, 46736, 71543, 6630, 6803, 68787, 90490, 50573, 97761,
    1518, 180243, 63034, 98250, 118779, 15267, 27214, 41443, 8876, 181720, 23106, 2308, 216830,
    214296, 10074, 93424, 213668, 169357, 221471, 27989, 75079, 213105, 44955, 48897, 86484,
    184277, 103620, 110577, 183304, 199703]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -1, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [33656, 49214, 33670, 13728, 55659, 49180, 103371, 25483, 84966, 5734, 139311, 17316, 50891,
    165624, 330, 29773, 956, 119574, 92219, 31265, 150183, 97567, 105202, 55978, 23984, 54684,
    34394, 6873, 111415, 67684, 119603, 128377, 51423, 118135, 50858, 150086, 25606, 53219, 1215,
    6630, 6803, 39388, 68787, 141829, 101742, 131391, 153884, 102180, 188287, 176102, 125987,
    186697, 128145, 32668, 64019, 41443, 18282, 103346, 23106, 153376, 78468, 181651, 171739,
    195912, 184980, 209231, 27989, 124350, 75079, 44955, 48897, 80140, 173322, 59316, 212300,
    91559]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -3, 8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [134824, 57, 13728, 110614, 60432, 55756, 220, 153162, 31566, 29822, 103371, 29850, 6174,
    136069, 14048, 29773, 17450, 5734, 53203, 31748, 330, 29832, 95275, 6723, 19562, 154533,
    188875, 199054, 189691, 137080, 31265, 150183, 956, 55978, 34394, 148440, 165801, 130924,
    111253, 61250, 193399, 191887, 7051, 15267, 13709, 54684, 13971, 25849, 894, 60676, 6016,
    136567, 46736, 6630, 167866, 177250, 56583, 141829, 105454, 50480, 97761, 1518, 15626, 72649,
    180243, 15126, 63034, 15157, 98250, 164872, 17877, 155630, 49891, 19159, 174082, 216830,
    57464, 220634, 207149, 195912, 93424, 221471, 217915, 140667, 152830, 183304, 124115]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, -1, 8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [134824, 49214, 13728, 110610, 220, 5545, 92219, 46182, 55756, 6174, 190, 18767, 5734, 60432,
    29832, 29773, 165624, 330, 31265, 111253, 49180, 17316, 55659, 50858, 17450, 13709, 130924,
    97623, 137080, 124176, 25567, 25587, 67669, 34394, 71543, 61250, 177250, 956, 894, 1215,
    95275, 154533, 136002, 148440, 111415, 7176, 56583, 97761, 7051, 102180, 125987, 186697,
    128145, 51419, 17877, 141895, 55569, 166110, 159557, 155073, 191765, 57464, 171739, 195912,
    184980, 172112, 172174, 67131, 220694]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, -3, 8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [23497, 17081, 5545, 49214, 55401, 13599, 33670, 49180, 77909, 151, 17316, 101203, 13783, 33955,
    92219, 5613, 96622, 55659, 17342, 190, 13728, 32525, 55756, 19466, 5777, 59591, 29773, 330,
    46182, 31265, 180222, 71948, 29832, 31524, 5734, 181612, 62799, 124167, 137080, 131121, 33822,
    38856, 52826, 62397, 6704, 87241, 126879, 165624, 136960, 171100, 185984, 111253, 141705,
    34125, 97623, 32610, 50858, 86115, 118987, 6482, 79984, 150257, 25587, 96930, 33521, 1580,
    62980, 1215, 34140, 67684, 61171, 94717, 6813, 183468, 78141, 62101, 50891, 20061, 61296,
    136002, 144836, 101997, 180237, 128434, 97915, 78153, 56023, 77179, 25207, 1032, 79037, 61207,
    42088, 66172, 7385, 103940, 141895, 61523, 184888, 101811, 153376, 97692, 130845, 34354, 1095,
    34660, 30811, 38960, 124176, 7176, 130541, 91610, 62055, 148353, 62075, 86554, 101742, 149016,
    120931, 102180, 35198, 9499, 30935, 32914, 18117, 24304, 130567, 67233, 23087, 51423, 64019,
    35595, 150712, 68171, 78468, 76879, 71699, 34394, 60488, 60548, 111415, 6467, 61250, 91336,
    47801, 1513, 145831, 77234, 115238, 63034, 34970, 102221, 72659, 125974, 81985, 67874, 148028,
    51676, 125987, 66288, 78429, 36434, 35955, 22991, 2626, 73343, 63532, 128145, 153835, 63612,
    206515, 40752, 131530, 8738, 91388, 41466, 18282, 124286, 173902, 174049, 155073, 126207,
    66570, 155721, 170847, 67484, 118135, 60529, 32982, 49623, 64357, 171739, 149655, 181908,
    195912, 42544, 184980, 134871, 219377, 172112, 172174, 99343, 128629, 213668, 67131, 66737,
    138151, 93476, 99671, 53859, 21285, 107326, 21307, 44300, 204440, 214021, 37812, 44955, 18597,
    48897, 125614, 94538, 173169, 80140, 167558, 110056, 23310, 200105, 133843, 164415, 214957,
    183655, 164440, 38393, 162419, 173322, 31207, 52979, 149230, 52778, 65683, 67180, 118066]
private theorem eq54 : m48 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -3, 4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [33656, 13524, 5516, 21905, 38871, 29753, 111231, 103371, 5744, 139311, 39388, 31305, 145330,
    161555, 30832, 24192, 39368, 23794, 46433, 14251, 171928, 121724, 136438, 17392, 23984, 50533,
    29861, 19925, 53219, 894, 34596, 148998, 71543, 101261, 6630, 103751, 33410, 68787, 15016,
    135262, 53453, 81983, 63206, 47000, 164860, 186697, 24610, 73346, 73389, 148723, 73798, 23106,
    27355, 181651, 71460, 27989, 10451, 190179, 62299, 75079, 215701, 113191, 59316, 212300]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -5, 8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [33656, 25140, 13524, 31490, 21525, 21905, 23794, 55728, 34201, 33802, 145330, 61142, 39388,
    54600, 39263, 24192, 39368, 103371, 25539, 46433, 34649, 39064, 171866, 113775, 33410, 73371,
    23528, 13640, 19927, 34741, 894, 148998, 103751, 19984, 78974, 53453, 122897, 27054, 47000,
    40678, 59949, 67964, 73346, 73389, 71412, 23106, 106046, 181649, 9456, 208506, 10451, 115133,
    75079, 215701, 208957, 29218, 175739, 59316, 207811, 189481, 139841, 201938, 161088]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-1, -7, 8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25140, 17111, 25402, 5516, 31490, 21905, 136494, 54181, 38871, 29753, 220, 111231, 17450,
    33776, 5744, 50305, 6174, 19653, 145735, 55728, 46598, 30832, 97534, 13709, 25567, 17481,
    130924, 50533, 15016, 76657, 96850, 894, 34596, 67669, 49366, 5947, 92349, 26244, 40626,
    47000, 2194, 73798, 23106, 35679, 151341, 192240]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, -5, 8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [33656, 25140, 161531, 13524, 31490, 5516, 220, 38871, 55439, 5744, 55728, 25567, 50305, 6174,
    39388, 54600, 39368, 18700, 46433, 14251, 121724, 50533, 34201, 103371, 111231, 145330, 61142,
    148338, 23528, 145735, 894, 67669, 92349, 26244, 19984, 161838, 193397, 78974, 53453, 81983,
    47000, 73798, 23106, 35679, 99459, 10451, 203431, 59316, 189481]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, -7, 8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [134824, 5530, 5516, 25402, 46009, 17109, 49180, 18775, 110614, 77909, 118836, 33681, 220,
    38871, 55756, 97329, 71948, 33749, 25567, 29753, 29822, 5744, 145735, 55718, 17450, 86115,
    180208, 136069, 32525, 60432, 18767, 19582, 13728, 23794, 31265, 111231, 72000, 96622, 134240,
    13709, 101534, 14048, 330, 5734, 76645, 6723, 62780, 894, 30819, 385, 153761, 139266, 137080,
    31748, 70775, 17742, 60548, 162171, 49366, 154533, 126849, 53203, 565, 20061, 5906, 147808,
    5947, 1215, 19639, 95275, 148440, 6174, 72281, 140069, 956, 96850, 67669, 34394, 6425, 122153,
    199054, 19784, 31850, 31971, 34354, 77179, 25849, 62919, 6016, 6210, 136446, 50533, 14363,
    34307, 22506, 87401, 18117, 49242, 1032, 59667, 22739, 130924, 14561, 148353, 180237, 35111,
    155581, 141829, 97761, 7051, 14794, 2031, 164872, 49891, 114236, 87167, 39037, 49437, 6792,
    130541, 167866, 108981, 54706, 177250, 56995, 105434, 145976, 98565, 61989, 98600, 193397,
    35165, 153903, 183797, 9526, 148028, 63396, 146058, 111813, 36434, 9056, 174864, 95817,
    121888, 96272, 51419, 67290, 150809, 2194, 68092, 51933, 163111, 104693, 153608, 76657, 81188,
    29869, 25207, 34482, 50474, 1605, 7535, 67847, 189664, 60905, 144440, 211913, 62114, 40173,
    127007, 207599, 50480, 148370, 40626, 153884, 115238, 73180, 130567, 77955, 8349, 150544,
    49858, 2514, 114184, 143719, 8498, 17877, 55569, 35579, 51823, 95329, 72967, 80828, 54979,
    141277, 150848, 79493, 73798, 166137, 8784, 73859, 180133, 19159, 174082, 68605, 57464,
    196866, 42544, 151104, 126309, 180389, 69930, 93424, 121013, 171604, 109512, 143872, 191551,
    74135, 50056, 28248, 165738, 127598, 163665, 174698, 189072, 177000, 136472, 165746, 93813,
    194651, 169669, 37234, 175874, 142917, 75176, 220383, 152358, 177951, 167492, 208978, 154858,
    133747, 155264, 201969, 152686, 140667, 214973, 124417, 170929, 147707, 117797, 193163, 13312,
    185928, 220939, 170539]
private theorem eq59 : m48 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, -1, 4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [23497, 38, 13599, 22416, 33955, 5603, 153162, 57, 29784, 151, 165801, 87241, 185984, 52519,
    23718, 13783, 183763, 46531, 56044, 68641, 13971, 18001, 111253, 65987, 174790, 29977, 161849,
    9034, 155531, 155543, 20696, 73319, 153835, 155630, 207149, 221522]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, -1, 8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [23497, 5545, 13599, 136494, 49214, 55401, 33955, 17081, 17342, 5613, 13783, 151, 190, 29773,
    46182, 55728, 17316, 165624, 131121, 87241, 55659, 38828, 29832, 185984, 50858, 130845, 14383,
    111253, 101987, 7176, 40417, 35122, 101742, 29977, 9079, 206515, 64131, 131282, 173902,
    174049, 191765, 171739, 21285, 67378, 183687]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, -3, 8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [38, 13599, 50287, 46019, 38710, 57, 31507, 23741, 18700, 38777, 30773, 183763, 24224, 19857,
    22310, 153720, 33268, 165801, 153162, 190, 80637, 54684, 13971, 18904, 68641, 87241, 62543,
    19496, 46531, 80516, 131026, 65987, 40159, 35891, 73319, 38828, 150088, 13940, 101543, 76879,
    70825, 150073, 80535, 18001, 174790, 96309, 98630, 131351, 177264, 29977, 155531, 7969,
    202943, 82263, 9169, 82538, 21679, 8642, 88090, 91813, 3736, 216734, 205771, 75227, 221522]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, -1, 8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [23497, 5545, 13599, 136494, 49214, 38710, 33955, 5603, 17342, 18700, 31490, 190, 151, 30773,
    55728, 46182, 23520, 46531, 68641, 14259, 55659, 97692, 13940, 23925, 31624, 131026, 38828,
    50858, 47698, 30805, 5890, 70825, 111253, 101987, 40417, 29977, 35891, 98758, 64131, 82340,
    48044, 173902, 174049, 191765, 75227, 221522, 100475, 118715]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, -3, 8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [23497, 134824, 49214, 25402, 13599, 5545, 31490, 25140, 136494, 18700, 5516, 110610, 77909,
    5613, 151, 54181, 49180, 33955, 17316, 220, 38871, 55659, 29713, 13728, 190, 55756, 17342,
    17450, 111231, 46182, 25567, 32525, 31265, 18767, 55728, 60432, 126879, 23520, 14251, 196,
    6174, 119563, 86115, 165624, 33776, 19582, 13709, 31624, 50533, 137080, 111253, 50858, 101263,
    154485, 145735, 5906, 59667, 973, 5947, 1215, 17635, 62101, 19496, 97692, 61296, 70922, 77179,
    33521, 13960, 894, 67669, 34394, 97623, 180237, 66172, 20178, 55718, 78153, 1032, 1580, 61250,
    26244, 92489, 101676, 101987, 62055, 177250, 56583, 67847, 97913, 47801, 27014, 40626, 141895,
    61523, 101809, 136188, 35579, 141277, 18282, 173902, 76657, 130845, 105200, 96850, 25849,
    62919, 6467, 1327, 108981, 19984, 91610, 193397, 35165, 1848, 145831, 26391, 119770, 111949,
    7051, 102180, 30935, 29977, 47000, 73180, 40678, 81985, 63366, 125987, 146058, 9060, 9079,
    77380, 143719, 180308, 95817, 36508, 51419, 166110, 35594, 2194, 64131, 104816, 153958, 92756,
    68092, 131282, 73798, 114236, 166137, 134483, 177322, 171739, 197289, 172112, 172174, 128582,
    146420, 67131, 132425, 37389, 175874, 144341, 201983, 214973, 149216, 118684, 52778, 118715,
    117797, 65683]
private theorem eq64 : m48 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-3, -3, 4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [17081, 17111, 46009, 55401, 29753, 13783, 5744, 38828, 59591, 55771, 131121, 33822, 71948,
    5530, 96622, 50891, 96930, 70775, 49366, 19639, 39241, 42088, 40417, 15016, 105434, 86554,
    24304, 121888, 150809, 206515, 72967, 124286, 181908, 42544, 67382, 183687, 189481, 161021]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, -5, 8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 20 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [55401, 38710, 29753, 33670, 13783, 55439, 23719, 54600, 131121, 59591, 6482, 50891, 5777,
    62980, 39241, 65992, 193041, 124176, 42088, 86554, 128145, 33822, 25207, 96930, 30811, 161838,
    78974, 81983, 135147, 66288, 98756, 86232, 42329, 206275, 107326, 214021, 203431]
private theorem eq66 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-5, -7, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [17111, 46009, 38710, 18775, 13783, 29753, 38828, 29822, 21612, 571, 111495, 23794, 76641,
    70775, 39241, 105434, 5530, 49242, 68520, 25203, 23925, 49366, 79132, 19639, 49722, 131026,
    40417, 15016, 169013, 135147, 150809, 98758, 72967, 42329, 181908, 42552, 88043, 151104,
    62310]
private theorem eq67 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, -5, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [17111, 46009, 38710, 18775, 29753, 38828, 530, 130986, 23719, 21612, 54600, 55771, 111495,
    23794, 30773, 33822, 70775, 6482, 49722, 174752, 65992, 193041, 197921, 5530, 68520, 25203,
    1073, 13972, 47698, 23925, 79132, 40417, 105434, 169013, 135147, 98756, 72967, 118115, 42329,
    102712, 62310, 203431, 67382, 183687]
private theorem eq68 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 5, 5) (-7, -7, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,3,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,1,4) (1,1,0) R05.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,7,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,5,8) (1,1,0) R05.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,3,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,3,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,1,8) (1,1,0) R05.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,1,4) (1,1,0) R05.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,-1,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,-3,4) (1,1,0) R05.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,-1,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,-3,8) (1,1,0) R05.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,-1,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (2,5,5) (3,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,-5,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,-7,8) (1,1,0) R05.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,-3,4) (1,1,0) R05.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 19 dirs17 dirs19 (2,5,5) (1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,7,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,5,8) (1,1,0) R05.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,3,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,1,8) (1,1,0) R05.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,7,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,5,8) (1,1,0) R05.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,3,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,3,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,1,8) (1,1,0) R05.union m43 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,1,4) (1,1,0) R05.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,-1,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,-3,8) (1,1,0) R05.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,-5,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,-7,8) (1,1,0) R05.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,-1,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,-3,8) (1,1,0) R05.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,-1,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 19 dirs17 dirs19 (2,5,5) (-5,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,-5,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (2,5,5) (-7,-7,8) (1,1,0) R05.union m64 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 19 dirs17 dirs19 (2,5,5) (-3,-3,4) (1,1,0) R05.union m48 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 19 dirs17 dirs19 (2,5,5) (-1,-1,2) (1,1,0) R05.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 19 dirs17 dirs19 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 19 dirs17 dirs19 (2,5,5) (0,0,1) (1,1,0) R05.union 0 :=
  done0

end Sun273568.Quad.Geo1.R05.PosZ
