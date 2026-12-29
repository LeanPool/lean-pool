/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R08Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R08.PosY
/-- Packed bitset 0 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask0 : Nat := sunMask% [
  "beaaaaaeaaffffffffeaaaafaabaaabfbbbbbbfffbbaaaaag12/baafaaeafaaaafbbafaaaaeaaaabbaffbb",
  "bbeeeeeeffffffff99999f99g10/9b9fffffff9fd999bffbbb9f9999df99d9ffddfd9fd999bffbfbbf999f",
  "ff9ddf9f9bb9ff9999df9b99ffffff98c9f888d8f8ffffff88caff8ce8f89dd9f999d9fb99ccf8c8ccf9f8",
  "dffca8c8f8eafafaefcbffa8cff888c9f8fcc8f8g13/bbbbb99d9f9ffffff9f9b9fffffff9ddb9b9999fb9",
  "999f9fffffff999b9b99999ffffffbf999ffdfdddddffddfd9999dd9b99fffffff88888g12/888a8f89a88",
  "8fd999b88fcaa988888ca8898ffffffccccccfefeeeafa98fa8a8c8c88998fcf888eaaaaaffffff9f88c88",
  "f88f9ffffffcf8acf8fe8c89f99d9af88eabfaaeacf88f8ff99f98f88f8affaeaaf89cfaf88e88ff9d8ffa",
  "cc8cf8acfffffffdcffcfccfffefffffffcffcfcefdfeddfddfeefffeffffffccfddefefdeeg12/efffcff",
  "cfdefcdfddeffffefccffceffffff988a8fa888f8ffffffd8ca8f88aa889d99999999fb988888f8c898f8a",
  "8a8fffffffafafaafabafa889fca88998fc888g13/d8ff8ccc8fffffffffc88fafd8af88ffbfbbf88faed8",
  "8f98c88f98f88faaeaaffbeaffaaef8fffe88fe8c88f98fc8f88c88f88g116/efefafabfaffffffefefefa",
  "fabafbfbfbfbfbfbfffefeeefabbaffabaaafefaafffbaabfbbbfafabeeafbbfaffafaaefabaaffffff9ab",
  "facc899fcffffff88bb8f88b9fc9dd99dccdfefd8998cc8999cf899ec8f9b8cfbfbfeaf998fac9def88b99",
  "cfffffffbfbaeffffffdccccc8c88f8ffffff9c9acg19/9c8df8cc88d8ffffff8c88d8aefaeaaf89cfac8f",
  "f88d99d8fd99d9fc8ac8fffffff88c8fcc8cffffffff8f8e8fcceccffd9f9f8a8eaf9afc8fe88c9ff89caf",
  "ffffffaffeafefedcff8accffffffffcac8g121/dcfcefcfccffffffffccceffccecefddddffecceefdddd",
  "ffeeeffffcccefefeeefeefeefefcdffecccffcefdffffddffccceefffffffbafeabeeeeffffffffabaeaf",
  "aaaefbffbfbbaaafabbaaeabffeefffaafabaaaeefaafeabafafaffeafefffffffffbfbbeaaeabffffff9a",
  "888f8afcffffffffcecfcfceecef9f999f8aa9af9e9a8fcac89ffa88af8ac88faffaafbf8f8faa8fdf8aff",
  "9fff888feaafafffffff9988888b8fffffffff8f8f8f89a8889f99998988aab9fc89c9f99af98fa8cdfcdc",
  "abfaaaaf898fa988c8898998fd888ac99a8cffffffd8a88888f8f8fffffff88acf8ca8c89d99998898aabc",
  "8888f8a898fcc8a8889888aafaaaafa98fb8f8c8888998fc8898dd9b99ffffff"]

/-- Packed bitset 1 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask1 : Nat := sunMask% [
  "g110/9f99fffdg11/bffffffff9fd99dbfffbf9f9f9ffffbfbffffff9ff99dbffbfbg10/dfffffffffdffd",
  "g12/9cfff999fdf9ffffffaafeff8cfdf9bffffbffffff9fecfbefeffbfffffff9cffdeefeffffffffbbdf",
  "f9fffffffcfcfdg18/99f9fdg24/99ffffbf99f9g34/ddfffffffddfdddf9b9bfffffffaafabg12/aabeaf",
  "abfaabfffbbfbaffafbabaabeaeafbffffffefeeeffefeefffffffbbfbfbfffffffefeefefababffffff9f",
  "efc99ff9f9fffffffffbfffff8e9bff9d9ffffffbfeaebefeafbffffff9fe8fdaffbebffffffaff9e9ffff",
  "ffffedcddffbdg26/effffcefdffddfddffeg10/eg47/cfffdffffffffaafaff9f9fdfffffffafaafc8fa8",
  "9ffffffd9fffff8c889feeabbg24/eae9fdfffffffccccg13/dfffadddg26/bbfcffefdc9fb9g22/afffff",
  "fffedfebffffffffdfefef9ffbg116/efefbffbfbg10/efafffafbfbfbfbfffbfffefefefabbbffffffefe",
  "feffffbbfffffffafefefffffffffefefefafag25/bfbbaf8bf9fddfddddffffffdfddcdfbbbbfffffffcf",
  "df8ffffbffffffffafddg17/baffffffffcdfddfdf9f9fffffffebaeg20/c9df9g13/dffddfefafbffffff",
  "fedff9fffffffdffddg13/a8f8fddfdffffffffbfbeafdcfccfff9f9f9bffbf9afc8ffaafbg17/bfffffff",
  "faeccffffffffeefeg121/dcffffdg11/eefeffcffcefddddffffffffddddffeeg10/effeefeffeeffffff",
  "feedcg10/ddffcfdfefffffffbaffabg13/bbfbfaafefbffffffbaffag19/bbffffeaffaffffffffeefeg1",
  "5/affbfffffffaafffdffdffffffffeeffffcffcffdf9dfffaffffdf9affeaebffffffffcffdfffffbffff",
  "ffffeacg11/ecffffbg225/"]

/-- Packed bitset 2 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask2 : Nat := sunMask% [
  "g110/dg50/bg17/bg20/dffdg12/ddffffddfdfdfffffffffeffcefdfdg36/eeg23/cfffdg18/9bfdg72/d",
  "fffffffffdfdfffbfbg115/9fffcf9ffdf9g15/dedbffdd9g12/effefbg12/affffbffffffafffe9g10/cd",
  "g45/ddg181/dfffaffdg26/bbfeffeg38/edffbffffffffdfefffbg123/bg15/efefffefbfffffffffbfff",
  "ffffeffffbg24/eg15/efffffag29/effffffdffdfddg14/bg27/afdg19/affffffffcdfdffdg11/efeg45",
  "/eg26/dg14/ecfdfddfdg11/effdefddfff9f9g14/affbg26/affdffffffffeeg124/effffdg12/efeffdf",
  "fdeffddg16/eg29/edg19/efffffffbaffag31/baffag26/ag30/ag11/efffdffdfffffffffeffffcffdff",
  "df9dfffag11/aeg27/eacg243/"]

/-- Packed bitset 3 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask3 : Nat := sunMask% [
  "fffffbg24/bfbffbg31/bffffffbg20/bg14/9f99g24/bfdd9fbfffbfffffffffbffbffdffdffffffbffff",
  "bbfddffffbfdfffffffffdffdg12/dfcffddfddfdg12/cffdfdg18/efefffffdffdffffffefffffefcg20/",
  "dg13/bbfbb9bddfdg24/bbbg17/ddb9g12/bf9dfffffdddg11/bffbg10/bafabg18/abffafffbfbfabffag",
  "31/afbfefbbbffbg11/bffafefffffffdfffcb9ffdfbg15/debbfffdbfffeffffffffeffefbfffdfbfffff",
  "feffeeffffdffaffdebg10/cbg31/eg11/dfddffeg19/dg158/daffadg28/bbfabg27/ebffefeffffffa9f",
  "e9fffffffcdfefffbg121/efbg15/efafffafbfffffbfbfbfffffffefffbbffbfbbg12/bfffffefffeg11/",
  "ebffbfaffffffffbbfag19/abfffddddfddg14/bg16/bffffaf9dffbf9g19/affffffffcdfcfbdddffffff",
  "fffefeg44/aeffffafddeg15/dg16/c8f8fddddg11/eefdffdcfffbfbfbaaeaffffffffabebffefceg10/e",
  "affffffffafccffffffffeefeg122/efffffffdfffffffffefefffffdfffdfffffffefffffffffefffffef",
  "cg21/efcg17/eg12/abg30/eaffag14/aafabffffffeafeafafag20/bfeaeafffffffdfcfff9g12/effffc",
  "ffdff9f9dg14/eaeefffa9cffffffffbfffffbf9fffaa8g11/dffffeag225/"]

/-- Packed bitset 4 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask4 : Nat := sunMask% [
  "fffffbg61/bffffffbg20/bg14/df9g25/bfdd9g21/dfffffffffbfffffffdfffffbg245/bfbbg18/abffb",
  "fffbfbfbg37/bfffbbbffbg11/bg139/eg11/dffdffeg178/dfffeg32/abg27/eg12/b9ff9fffffffcffeg",
  "125/eg17/efafffafffffffbfbfffffffffefffbbffffbbg34/ebg14/bfbg25/dfdffdg31/bffffff9fffb",
  "f9g31/eg61/aeg42/bfag31/bbbg10/efebffffeeg20/ag376/efffffbfbg15/efeeffffbeg16/bfffffag",
  "243/"]

/-- Packed bitset 5 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask5 : Nat := sunMask% [
  "g110/df9g27/dd9fffffbfffffffffbffbffdffdg11/bg10/dfffffffffdffdg12/dfffffdffdfdg12/cff",
  "dfdg26/dffdg35/dg13/bffbf9bfdfdg44/ddfdg22/ddg14/bg10/bafag19/efffefffbfbfbbffag57/afe",
  "fffffffdfffdf9ffdg17/dffbfffdg13/effefffffdffffffffeg11/ag15/dg46/ddg181/daffeg29/bbfa",
  "g41/adffbffffffffdfefffbg123/bg15/efefffefbfffffbfffbfffffffeffffbfffffbg18/efffeg11/e",
  "fffffaffffffffbbfag19/effffddfdffdg14/bg16/bg10/bfdg19/affffffffcdfcfbdfdfffffffffefeg",
  "44/aeg41/e8f8fddfdg11/eefdffdcfffbfbg14/effbffffdg21/affcffffffffeefeg122/eg17/effffff",
  "fdfffdg17/efffffffcg21/eg19/eg116/dfcfff9g12/effffcffdff9f9dg14/eaeeffff9cffffffffbg11",
  "/aacg16/eeg225/"]

/-- Packed bitset 6 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask6 : Nat := sunMask% [
  "g67/bffffffbg35/9f9g29/bg15/bffbffdffdg14/dfffffbfdfffffffffdg15/dfdfffdffdfdg12/cffdf",
  "dg26/dffdg14/cg20/dg14/bfbfdffffdg24/bfbg17/dffdg22/ddg25/bbfbg19/efffffffbfbfabg70/df",
  "ffdf9ffdg17/dffbfffdg13/effffffffdg20/ag15/dg32/eg11/dffdffeg19/dg158/dfffeg29/bbffbg3",
  "1/efffffffff9ffbg10/eg143/efefffefbfffffbg22/bg34/eg14/bbfbg24/ddfdffdg14/bg16/bg10/bf",
  "9g28/cdfcfbg59/aeffffffdfeg15/dg16/cbf8fddfdg11/eefdffdcffffffffeeeeffffffffefebffffdg",
  "12/affffffffaffcfffffffffefeg337/dfdfff9g17/cffdff9f9dg14/efeeffff9cg16/9fffaf8g243/"]

/-- Packed bitset 7 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask7 : Nat := sunMask% [
  "fffffff94f8f99df9fabefafafcf8fddff9f09ff8f2b7fag13/395f9fffffff1f5fbfcd6fef29ffcf0f4ff",
  "f3b6fafcddfcfffffff1d22f009f2f2abafff0d2ff15933f12bfef22b26f23f22f0ffffff2922f0ffffff1",
  "f33ff4d66f4292ff04f62f06b23f24d76f4ffffffddcccffd54dfef66effd44ef5d55df4dffcfff66ef5d6",
  "4cg19/5f55ff4d4ccf5d4fcffd54ff6f6fefcddccfffffff1904810954b5af26af090481ffffff89fc89g3",
  "0/df15bf4d54c50904a1894ff12b37a36f7ee7g114/190ff0097ff0ab2fff190fc1591fdf8fffca2b2ff25",
  "dg10/290fc0ffffff1f1fff4fffc60bffc0094ff02b2fe2ff7fe7ffffff1f00828fd092ffffff1f20f35f3",
  "1970ff0823f3fa21f00c2g20/11bfffffff9f11932f6ff22f23a2cf5cc6ffffff5f54dc2b5898ab32affff",
  "fff7b19990bf0c8fb73aefb10c8ffffffab128fffffff1f1fff6f54ccg12/2f33aa4f54ccffffffbdf082f",
  "df092eff6efffffff7df1930df0c2aff6b21df2c2g18/5ff5ff4df4c60df1820df0f22ff7a24df4c6fffff",
  "f1d00a06f72b2af22af4d64e5df99b90df4a82f66a2g12/2f00f4ffffff1ff1ffcd54ed8d88a81d51f52f3",
  "3a24d54e4ffffff7ff6f62bf3b2ffffffabffbb7ff3b3ebffba2ff6a23bf2e2ffffff2bf2a2ffffff3ff3b",
  "f6ff6f7fbf2a2effefe2bffa27ff6e6ffffff9908f0895190ab22ff8b88a9fd1991a9f0a0af2aa2f900c0f",
  "fffffb91080ffffffdf55ffcd44c4892180894fffaba3a2ef5fc4fffffffbfae2f959f1fbaafffffffffb1",
  "df1f9f8e0fbfbe7fbfae2g20/1ffffd4ce4f908e0f959f1fb2be2ffffe6ffffff3911bf39709fbb62af391",
  "48f79939f3ff08ffbffaff91fdfffffff39088g10/3bf7d44cfffffffb9fcff3b23ag13/1d11f10d70d0af",
  "aaaf8f888d5f11910ff08f2ffaa61f01f0ffffff2d0080g12/cdcfcc0d0fc08dc8f82f23a64d54c4ffffff",
  "fb2fb6fbffb2ab6faf2fffa37bbfb32bffa22b2ff23b2fe2ffffff2b2fafffffffff3fbf6f6ff62b2fa22b",
  "fff22b2fa27f7fe7ffffff5d45c4495190bb3faf6d45c5591591fffffffbf3a2ff41c0ffffff290980g12/",
  "4d45c48989880941f8ffffff5d55c4ffffff3bf0f36f54d5ab62ef3b00817b11f32bf6a32b22e73f22e3ff",
  "ffffef44cfffffff3f11bf6f6fc5ffffff2b60f1ffffff6f54cg116/96184f95090abf2af2b62a35ff5d58",
  "9f880ab62f2ff40c0ffffff296080ffffff1f71ffcdcccc5951d1fb62f6ab63f24d55c4"]

/-- Packed bitset 8 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask8 : Nat := sunMask% [
  "fffffff94f8f99df9fabefafafcf8fddff9f09ff8f2b7fag13/395f9fffffff1f5fbfcd6fef29ffcf0f4ff",
  "f3b6fafcddfcfffffff1d22f009f2f2abafff0d2ff15933f12bfef22b26f23f22f0ffffff2922f0ffffff1",
  "f33ff4d66f4292ff04f62f06b23f24d76f4ffffffddcccffd54dfef66effd44ef5d55df4dffcfff66ef5d6",
  "4cg19/5f55ff4d4ccf5d4fcffd54ff6f6fefcddccfffffff1904810954b5af26af090481ffffff89fc89g3",
  "0/df15bf4d54c50904a1894ff12b37a36f7ee7g114/190ff0097ff0ab2fff190fc1591fdf8fffca2b2ff25",
  "dg10/290fc0ffffff1f1fff4fffc60bffc0094ff02b2fe2ff7fe7ffffff1f00820fd092ffffff1f20f35f3",
  "1970ff0823f3fa21f00c2g20/11bfffffff9f11932f6ff22f23a2cf5cc6ffffff5f54dc2b5898ab32affff",
  "fff7b19990bf0c8fb73aefb10c8ffffffab128fffffff1f1fff6f54ccg12/2f33aa4f54ccffffff3df082f",
  "df092eff6efffffff7df1930df0c22ff6b21df2c2g18/5ff5ff4df4c60df1820df0f22ff7a24df4c6fffff",
  "f1d00a06f72b2af22af4d64e5df99b90df4a82f66a2g12/2f00f4ffffff1ff1ffcd54ed8d88a81d51f52f3",
  "3a24d54e4ffffff7ff6f62bf3b2ffffffabffbb7ff3b3ebffba2ff6a23bf2e2ffffff2bf2a2ffffff3ff3b",
  "f6ff6f7fbf2a2effefe2bffa27ff6e6ffffff9908f0895190ab22ff8b88a9fd1991a9f0a0af2aa2f900c0f",
  "fffffb91080ffffffdf55ffcd44c4892180894fffaba3a2ef5fc4fffffffbfae2f959f1fbaafffffffffb1",
  "df1f9f8e0fbfbe7fbfae2g20/1ffffd4ce4f908e0f959f1fb2be2ffffe6ffffff3911bf39709fbb62af391",
  "48f79939f3ff08f7bffaff91fdfffffff39088g10/3bf7d44cfffffffb9fcff3b23ag13/1d11f10d70d0af",
  "aaaf8f888d5f11910ff08f2ffaa61f01f0ffffff2d0080g12/cdcfcc0d0fc08dc8f82f23a64d54c4ffffff",
  "fb2fb6fbffb2ab6faf2fffa37bbfb32bffa22b2ff23b2fe2ffffff2b2fafffffffff3fbf6f6ff62b2fa22b",
  "fff22b2fa27f7fe7ffffff5d45c4495190bb3faf6d45c5591591fffffffbf3a2ff41c0ffffff290980g12/",
  "4d45c48989880941f8ffffff5d55c4ffffff3bf0f36f54d5ab62ef3b00817b11f32bf6a32b22e73f22e3ff",
  "ffffef44cfffffff3f11bf6f6fc5ffffff2b60f1ffffff6f54cg116/96184f95090abf2af2b62a35ff5d50",
  "9f880ab62f2ff40c0ffffff296080ffffff1f71ffcdcccc5951d1fb62f6ab63f24d55c4"]

/-- Packed bitset 9 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask9 : Nat := sunMask% [
  "g114/7ffff7fffff7fbbfff6ffff7fb73f7ffffffeb2fffff22f6ffffff6bf2g14/7f77f7ffffffffe7f7f",
  "fffff6ff6fefffffffdffdfff54fffff6effff6ff5d55g10/66ffdfefcg38/dd5ff6f6fffeddccffffffff",
  "bf7dfff55ffffffff7ff7g50/dfdfdfffffffffdfffbbffff7g119/39ffffff7ff4ab7fff3bffe77b5ffff",
  "fffff2b6ff65dg11/94fc4g12/4fffc6ffffffffefff3b7fffffffe7ffffff7ffff7ffddf6ffffff7ff7f7",
  "5f75f7ffffff7ffff65fffe6g41/7ffffffefdfc6g11/dffdcffebffag20/bfbg32/effeeg15/bbafeffee",
  "ffffffffdf3fffff4f6g12/7ff3bfffffffaff6b69dfbg27/df4e6fffffffff5f72ff7a6fffff7ffffff3d",
  "f3b5fff6feffbaaf7ff6e7df9bbdffffff6f66f6g12/2f66f6g12/cf5feffffffffdd7f52f33aeedd7e4ff",
  "ffff7ff7fffff7f6ffffffabffbf7fffb7ffffff6ff6e6bbfaefffffff6ff6e6g12/6ff7f7g12/2bffa67f",
  "f6e6g14/ddfcffffffbbfeafffddfdffffffefeeeefb8dccfffffffbdc8eg12/cfecfcg12/abafaeefffeg",
  "12/7fffffffbbafffffffffbfff5fffffffbfbf7fffee6g26/6cf4ffffffffdff5ff2befffffe6ffffff3f",
  "f3bfff7cffbf72bfbff6ff7f93bg11/bfff1g11/4cg14/7f64g11/dff3f23bg13/3ff3f5ff77f5bffbbfbf",
  "ffbf7f11b5ffffff7ffff77f55f5ffffffbfdb9dg14/dfddg12/bfbfbf7ff5d5fffffffbffbfffffffabff",
  "ef2fffaf7bbfbfffffff7fffff7b3fffffffff2bffag31/2bbfafffffefffffff7df7f5ffd5fcff3fbf6ff",
  "7e77915b5g14/41e5ffffff3959b5g12/7d55f5fffffffdeffdffffff7dd5e5ffffff7ffbf7ffffffeb7af",
  "f7bfaf7g12/6b3af77f2af7ffffffef4dg29/df5ffffff7ffdg218/"]

/-- Packed bitset 10 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask10 : Nat := sunMask% [
  "g128/bg21/efbffffffeffffffffeffeg51/dffdg10/eeg21/eeffffeg40/ddfffefefffffffeffffffffb",
  "g72/dg11/dffffbg146/efffdfffffffffefeffeg14/efeeg26/eg13/eg31/dffdg72/eg12/dffffffefff",
  "ag20/bg56/bfffffeffffffffdg34/effffeg48/effffeg13/dfffdffffffffbg11/bffdg11/eg17/eg25/",
  "ddfffffbffeg30/ag17/effeeefffeffffffffeffeeeg34/affffeeg25/bbffafffddfdffffffffefeeffe",
  "ffeg10/aeg15/dg15/bafaeffffeg21/beg13/dg15/efeg29/dffffffffdfffffafefffffeg11/bg10/eff",
  "fffeffff9g13/bfffbg30/dg11/dg140/efffffefffeg35/eg31/efffefffffeg21/bfbfeg35/bbffbg41/",
  "eg28/eg17/effffefffffffffeg32/dg230/"]

/-- Packed bitset 11 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask11 : Nat := sunMask% [
  "g132/eg28/effffffeffeg51/dffdg10/eefffffffffdg11/eeffffefcg38/ddfffefeg89/dg153/eg13/d",
  "g11/effeg14/efeg41/eg103/efffeeg11/dffffffefffeg77/efefffeg46/efeg48/efffeeg13/dfffdg7",
  "9/ddffdg36/eg21/eeffffeg43/efffeefffeeg28/eg16/eefeffeffefffffffffefeg30/efeffeg41/dg1",
  "6/eeg29/dffffffffdffdffefefffffeeg21/efffffeffffdg30/eg170/efffefefffeg31/efffeg31/eff",
  "fefffffeg25/efffeg77/eg46/effffefffffffffeg263/"]

/-- Packed bitset 12 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask12 : Nat := sunMask% [
  "g114/7ffff7fffff7g15/7f7ffffffff7ffffff6f6fffffffff7g28/e7ffffffff7ff7feg14/76g11/6ff5",
  "f57g10/66ffffefcg39/d7g23/7dg13/7ff7g54/dg19/7g127/7fffff7g11/7fffffffff7f6ff6g14/7ff7",
  "g16/d7g12/7fffffffffeg15/dffefffffffff7f77ff7f7g70/e6g11/dg10/bg22/bg53/bbg49/bfffbfbg",
  "47/3fffbeg16/bffffffeffbfaf7fffe7g14/6ff6g14/7ff7g14/5g15/3fffbfffffeg10/7fffff7f6ffff",
  "ffbg10/7fffffffff6f6bffaeg28/7f7g12/bffffffff7eg25/bffeg16/eefeffeffeg42/bffffeg26/beg",
  "23/bfffffeeg39/dffffffbffffffefffffff3ff3bfff7effff7fbfbff6ff7f93g12/bg15/7g17/77g14/3",
  "ff3bg13/3ff3fffff7ffbffbbfffffff7f17g14/7f57ffffffffbffbbg15/dfdg13/bfffbf7ff7g24/ef7f",
  "ffef7g17/7f7g45/7g20/7fdfff7fcff3ffffff7ffff17g16/53fdffffffff7bg16/57g23/7g11/bg17/bg",
  "17/affffeg273/"]

/-- Packed bitset 13 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask13 : Nat := sunMask% [
  "g308/dg11/dfdg11/dg67/dfffdg139/bg11/bg29/dg13/dfddg12/dg13/eg13/eg54/eg65/dffffffefff",
  "ag77/bfffffeg97/efffaeg26/befffffeg73/effdg27/eg23/bffeg48/effffeeg28/eefffdffdg14/8ff",
  "cffffffffdfdg13/dg17/efffeeffffeg21/beg29/eg40/dfffffffefffffeg11/bfffffffbfffbffffeff",
  "ff9fbg15/9g11/dg171/afffffefffefffffbg29/bg31/efffag27/bfffeg35/bg31/eg36/eg28/ag11/dg",
  "261/"]

/-- Packed bitset 14 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask14 : Nat := sunMask% [
  "g114/bffffffff3f3afffffaffff3fffff3ffffffaff7f2bffff2ffffffeff6g11/3ffffffffbffff7fff3",
  "fbeffbf6eff6feg14/54dfef66efff76ef5f5fdfffffffff67ffffefcg19/7ff5ffff5fff7ffffffff5ffe",
  "fffeg16/7g11/7g53/7ffff5fdf7ff7g146/ef7fffffffff5f5fdfffffff7f6ff6g14/eff7ffffff7fffff",
  "ffffd7fffff6fffffd7ffff7ff7feg15/dd9fffffffff36ff7g45/bfffffffbff7bfffffffefffefcf5ccg",
  "16/abeffbfag22/baeg51/bafffffeg10/3bbfff3b7g24/afffbe3ffff7g27/7f77ff3f7fff3fa2ff7a6g1",
  "2/3fffbfffffbaafafaf6f7fe7g12/2f6ff2g12/6feff6g14/dffdefffaafffffd2fffaf4f5fe4ffffffff",
  "f7f7fff3b2ffffffbffffbfffff3ffffffaff7b2fffff2g18/bff3fffff7f7fff2b6fffffeaffff6fff6f6",
  "g14/77f6g17/7ffffffef6ff7ffeff6fffffffff6f6fffffffff7ffff7ff7g12/eff7f6g20/d9f9ffag14/",
  "3fffffffffbf7ffffe6g26/7df7ffffe2fffff9fffbe7ffffe6ffffff3ff3bfff7effbfeabfbf36ffffdg1",
  "3/bg13/7ffeg11/3bfff75g11/dff3ff3bg13/7ff7f7fff0d0efefafafbaaf7fdfd1g14/8ff0ffffffefee",
  "eg15/dfddg12/affbafefd5d4g18/afffaf3fffa37ffff3g12/7fbff2ffffff6fffeg11/bfffffff2fffa6",
  "fffffa2fffb77fffeg16/9b8ff3fbfff7fefff5ffbfffffffffbbbffefe9ffffffffefeg15/5dg11/dfdff",
  "ffffffddeg15/dcddbfffffbffbabg12/efffefffefebffffffeffeefffffffbff9bg16/bfbffffffefddc",
  "g217/"]

/-- Packed bitset 15 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask15 : Nat := sunMask% [
  "g123/7ffefffffeffff7g15/7f6fffff6ffffffeff6g29/7ffeffff6g20/77ffeff6effff6ff7f7g11/67f",
  "fffefeg40/7ffefffeg87/5fdg151/eg11/7f5fffffffff7f6ff6g14/eff7g16/d7g12/7ffff7ffffeg16/",
  "ddg10/6ff7g65/efffefefffeg23/eg23/eeg52/efffffeg10/7fffff7f7g63/7f7fffffffff7ff7fffeg1",
  "3/7g17/7ffff7g12/7f7ff7g12/7ffff7g14/dg26/7fffffffff7fffff7f7g17/7g11/6g33/7g13/eeffff",
  "6fff6f6g14/77f7g17/7ffffffff6ff7ffeff6fffffffff6f6g17/7g12/effff6g41/7g11/7ffffe6g26/7",
  "df7g11/dffffe7ffffe6ffffff7ff7ffff7ffffffefffff6ffffdg30/eg17/dg11/dfffff7g14/7ff7f7ff",
  "f7d5g14/dffdg14/dff5g26/dfddg21/7f7g24/7fffe77ffff7g12/7ffff6ffffff6fffeg30/e6ffff7fff",
  "feg16/dfdff7fffffffefff5g17/efeg27/5dg13/dg10/eg15/dffdg32/eg51/eg221/"]

/-- Packed bitset 16 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask16 : Nat := sunMask% [
  "g168/eg41/eg19/7g11/7fffff7g11/6fffffefeg19/7fffffff7g19/eg87/5g259/dg79/efffefcfdfcg1",
  "57/7g139/dg123/eg25/7g29/efffffeg71/dg125/dg81/7fffffffffdg13/7fdfdg15/cfffffffffefffe",
  "g15/dfdg13/efffefefdfdg25/7fffff7g17/7g11/6g35/6g31/7fffff7g23/efeg27/5g25/eg15/dg87/e",
  "fdg219/"]

/-- Packed bitset 17 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask17 : Nat := sunMask% [
  "g171/eg58/7eg10/7fff7f7g11/6fffffffeg19/7fffffff7fff7g103/5fdf7g163/7g11/7g27/7g23/7ff",
  "fffffffeg15/dg11/bg75/dfdfcg21/bg135/bg35/7g29/3g17/7f7g17/6g17/eg17/dg149/7g107/dg99/",
  "7fffffff7eg10/7fffffdg30/eg32/7g17/7ffffffffeffffffffbfbfff7g19/9g29/dg51/3fffff7g17/7",
  "fbfffffffff7fffeg31/3g31/7fffff7g53/5g23/dg18/effbg27/efffffeg10/eefffffffbg31/dfcg217",
  "/"]

/-- Packed bitset 18 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask18 : Nat := sunMask% [
  "g123/7f7g11/7g15/7f6fffff6fffffffff7g11/7g17/7g11/7feg14/76g10/76ff5f5g11/67ffffefcg19",
  "/7ff7g17/7g23/7g72/dg153/7g11/7fffffffff7f6ff6g17/7ffffff7fffffffffd7g12/7ffff7ffffeg1",
  "5/dg12/7ff7g71/dfdfcg16/bffffffbg22/bg53/bbg24/7g24/bfffbfbg47/3fffbeg12/3fffbffffffef",
  "fbfbf7fffe7g12/7f6ff6g12/7ffff7g14/dg15/7fffffffffeg10/7f7fff3f6g17/7ffffffbff7b6g24/b",
  "ff3fffff7f7g12/bffff6fff7g16/77f6g17/7g17/6fffffffff7f7fffffffff7ffff7ff7g15/7f6g20/db",
  "ffffbg24/bffffffeg46/bffffffefffffff3ff3bfff7effbfffbfbf36ffffdg13/bg13/7g35/3ff3bg13/",
  "7ff7f7fff3f5ffffffbfbfff7fdff5g14/dff5g26/dfddg21/7d5g24/7fffef7g17/7g11/7g35/7g26/bfc",
  "ff3fffff7fffff5g12/bffffeg29/5g42/eg11/bg22/eg24/bg17/bg10/dg219/"]

/-- Packed bitset 19 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask19 : Nat := sunMask% [
  "ffffffffefeg11/bfffffag15/7g19/bg15/7fffffffefff7fffffffbg22/7g29/eg29/7g17/7g28/76g10",
  "/76ffff57g10/66ffffffcg22/7ffff5fffffffefff56g10/dg11/66efff5ff5g62/57d5fffee5ff4fffff",
  "f7f7ff7fe7g122/7ff4ff3fffff3ff7ff7g11/2ff6g14/9fddg16/d7ffffffff7ffffffff6ff7fe7ffffff",
  "ff77ffffdg12/7fffff7g53/7dg10/7ffff7g18/bffffbfbg22/bg34/dfddg15/bbg18/7fffff7g71/7g10",
  "/bg15/7fbfff7ffeff3fbfff6fe7g14/6ff6g32/dffdffffaeff7g11/7feg10/7f7fff3f6g15/7b7ffffff",
  "fff6f6ffffeeg21/3bffff7f7fff2a6g11/6ffffefffffffff6ff7ff77f6ffffffffbffffffff7g14/7ff6",
  "g21/7ffff7ff7g15/7f6g20/dbffffbg11/7g12/bffffffeg39/5ffffffbffffffefffffffff73bfff7eff",
  "ff7fbfff36afffdbbg29/bg15/77g11/efffff3bg15/77fffff6fcffffbfffeeefff77bdg14/3ffdffffff",
  "ffbf9dg16/ddg22/ccg17/6ffffbfffffa7ffffb7g14/3ff6ffffffffbfbg18/7g16/b6g14/77fffff3fdf",
  "f3fffff67ffff57fdfffffffff3feff5g11/9ffdg14/57g10/4g11/5ffdfffffffffefffffeg11/bbg23/e",
  "fffffffffdfdg10/bg16/eag10/dfcg217/"]

/-- Packed bitset 20 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask20 : Nat := sunMask% [
  "g201/7g28/76g10/76ffff57g10/66g47/6g23/6eg71/dffffeeg141/7fffff7g11/7g11/6ff6g34/d7g17",
  "/6ffffeg10/7ffffdg18/7g53/7g35/bffffffbg22/bg53/bbg18/7g77/7g28/bffffffeffbfbfff6ff7g1",
  "4/6ff6g32/dffdffffbeg27/7f7fff3f6g15/7b7fffffffff6f6ffffeg28/7f7fff2a6g11/6ffffeg27/bf",
  "fffffff7g17/6g26/7ff7g15/7f6g20/dbg29/bffffffeg53/eg10/3bfff7effffffbfff36ffffdfbg45/7",
  "7g11/efffff3bg16/7fffff6ffffffbffffeefff77bg29/dg17/dg23/dg23/bfffffa7ffffb7g17/7g46/b",
  "7g21/bfdff3fffff6fffff5ffdfffffffffbg16/dg17/5g11/eg11/dffdfffffffffefffffeg11/bg34/dg",
  "30/ag10/dg219/"]

/-- Packed bitset 21 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask21 : Nat := sunMask% [
  "g153/eg76/7eg10/7fffff7g11/7effffffcg27/5g11/7eg94/5fdg165/7g11/7ff6g35/7ffffffff7ffff",
  "ffff6ffffeg15/dg73/dg34/bffffbfbg22/bg54/bg24/7g71/7g28/bffffffeffffffff7ff7g14/7ff6g3",
  "2/dfffffffbfff7g26/7fffbf6g16/b7g17/eg29/7ffffb6g29/7ff7g20/7g17/7g26/7ff7g38/dbg16/7g",
  "59/7ffffffbg22/7eg10/7fffffdg60/eg29/efeg32/bg56/eg29/7fffff7g14/bff6g29/7g17/7g21/bff",
  "ff3fffff7fffff5g12/bffffdg29/5g11/6g11/dg12/efffffeg36/eg51/dfcg217/"]

/-- Packed bitset 22 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask22 : Nat := sunMask% [
  "g153/eg76/7eg10/7effff7g11/7eg34/5fffffffefff7eg31/7g64/dffffee7g140/7ff7ff7g23/7ff7g3",
  "5/7ffffffff7ffffffff7ffffeg124/bffffbfbg22/bg54/bg18/7g77/7g28/bfff7ffeff7fffff6ff7g14",
  "/7ff6g40/beff7g26/7fffbf6g16/b7g16/eeg29/7ffffa6g16/eg12/7g23/7g17/7g26/7ff7g17/7g20/d",
  "bg16/7g19/eg39/7ffffffbffffffeg15/7eg10/7eefffdg60/eg29/efeg89/eg17/7g10/e7ffffbg18/7g",
  "29/7g39/bffff3fffff6g18/bfeg32/7g11/6g24/efffffeg36/efffffffffdfdg27/eg11/dfcg217/"]

/-- Packed bitset 23 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask23 : Nat := sunMask% [
  "ffffffffefeg11/bfffffeg35/bg15/7fffffffeg11/bg129/77g10/77ffff57g10/66g46/d6g24/efffff",
  "f5g64/ddfffee5fffffffff7f7ffffe7g122/7ff5ff3fffff7ff7g14/6ff7g14/dfddg16/d7ffffffff7ff",
  "ffffff7ff7fe7g123/bffffffbg22/bg54/bg18/7g77/7g26/7fbfff7ffeff3fbfff6fe7g14/6ff6g35/df",
  "fffaeff7g24/7f7fff3f7g15/7b7fffffffff6f7ffffeg28/7f7fff2a7g16/efffffffff6ff7g23/7g17/7",
  "g26/7ff7g15/7f7g20/dbg36/eg39/5g13/efffffffff73ffff7fffff7fbfff77ffffdbbg45/77g11/efff",
  "ffbbg16/7g12/bfffffeffff7bg29/9g17/dg23/cg18/7ffffbfffffe7fffff7g17/7ffffffffbfbg51/77",
  "fffff3ffff3fffff67ffffdffdfffffffff3g16/9ffdg14/57g10/cg11/dffdfffffffffeg52/dfdg28/eg",
  "10/dfdg217/"]

/-- Packed bitset 24 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask24 : Nat := sunMask% [
  "ffffffffcfcg11/bg39/5f9g15/7fffffffefff4fffffffafffdfcg123/76g10/77ffff57g58/56g10/dfd",
  "g11/cffff6g11/7g54/dffffeeg10/7effffeeg117/4fffff7ff4ff7fffff7ff7ff7g29/5fd5g16/d7ffff",
  "ffff6fffffffe6ff7fe7g117/7ffff7bfffff7bg41/9g15/77g17/3bfffd7ddg11/7g10/eg66/7g10/ag15",
  "/7fb7fffff6ff2fafff6fe7g32/5ff7g14/7ffdffffeeff7fffffffa6ff5fe5fffffffff7f7fff3f6g15/3",
  "f7g15/afeg27/7f7fff6e6g10/effff6efffffffff5ef5g14/9feffffff5g17/4ffffffff17d5g14/77d5f",
  "fffffff6ffffff7e6ff5fc4g10/efff5bffffaeg10/9g18/eeg39/5fffffffefffffefffffffff73bfff7a",
  "ffff7fbfff57dfff93bg27/5fdg15/77dg10/efffff3bg16/3fffff2ffffffafffffcffff3bg16/3g12/9g",
  "17/dfffffeffffefffff3affff6cg18/7ffffafffffa7ffffb7g16/e7ffffffffbfbg23/eg11/afff7g11/",
  "47fdff53fcff3fffff47ffff17fdg15/3fcffffffff9ffdg14/57fdfffffcffcg11/57fdfffffffff2ffff",
  "76f7ff66ffff93f7ff13f7g15/ef7ffffffff57g29/6g230/"]

/-- Packed bitset 25 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask25 : Nat := sunMask% [
  "ffffffffdfdg11/bg39/5f9g15/7g11/4fffffffafffdfdg123/76g10/77ffff57g58/d6g10/dfdg11/cff",
  "ffeg11/7g54/dg16/7effffeeg117/dffffffff4g11/7g32/dfd5g17/7ffffffffeffffffff7ffffe7g130",
  "/bg76/bbg18/7g88/ag17/bffffffeffbfafffefeg33/dg38/effffeg10/7f7fff7f6g15/3f7g15/ag29/7",
  "f7g16/effff6eg29/effffffdg17/cffffffff9fddg34/eeffdfccg10/efff5fffffbeg10/9g18/eeg39/5",
  "g13/eg10/bbffffeffffffbfffffffff9bbg27/dfdg17/dg10/eg23/3fffff6ffffffafffffeffff3bg16/",
  "bg12/9g17/dg10/efffff7affff6eg18/7g10/e7ffffb7g16/e7ffffffffbfbg35/ag15/57fdff57fcffbf",
  "ffff77fffff7fdg15/3fdg11/dg14/7ffdffffffffeg11/57fdfffffffffeg11/eg10/9g18/eg41/eg230/"]

/-- Packed bitset 26 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask26 : Nat := sunMask% [
  "g230/76g10/77ffff57g58/56g10/dg13/cg71/dffffeeg10/7ffffffeg123/7ff4ff7fffff7ff7ff7g29/",
  "5fddg16/d7ffffffff7ffffffff7ffffe7g130/bg76/bbg18/7g10/eg66/7g10/bg17/bffffffeffafafff",
  "efe7g32/7g17/7fffffffeeff7g11/dfeg10/7f7fff7f6g15/7f7g15/eg29/7f7fff6e6g16/eg27/bfefff",
  "fff7g17/6ffffffff37g16/7ff7g15/7f6g20/dfffffag31/eg39/5g13/eg10/3ffff7effff7fbfff77fff",
  "fd3bg45/77g11/efffff3bg16/3fffff6ffffffafffffeffff7bg16/7g12/9g17/dg23/dg18/7ffffeffff",
  "fa7ffffb7g17/7ffffffffbfbg35/bg16/7fdfff7fcff3fffff67ffff57fdg15/7fdffffffff9ffdg14/57",
  "g10/eg11/dffdfffffffffafffffeg11/bg23/eg10/dg30/eg230/"]

/-- Packed bitset 27 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask27 : Nat := sunMask% [
  "ffffffffefeg11/bg39/7fbg15/7fffffffefff7fffffffbg129/77g10/77ffff57g58/d6g10/dg13/cg71",
  "/dffffeeg17/eg126/5g11/7g32/dfddg16/d7ffffffffeffffffff7ffffe7g130/bg96/7g10/eg66/7g10",
  "/bg17/bffffffeffbfafffefeg33/dg25/eeg16/eg10/7f7fff7f7g15/7f7g15/eg29/7f7fff6e7g16/eff",
  "fffffff5ff5g16/effffff5g17/5g26/7fd5g15/7f7g26/bg31/eg39/5g13/eg10/bg22/dbbg29/dg17/dg",
  "10/efffffbbg16/3g12/afffffeffff7bg29/9g17/dg16/7ffffffcg18/7ffffafffffe7ffffb7g17/7fff",
  "fffffbfbg35/bg15/57fdfff7ffff3fffff67fffffffdg15/7fcffffffff9ffdg14/57fffffffcffcg11/5",
  "ffdfffffffffeg41/eg41/eg230/"]

/-- Packed bitset 28 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask28 : Nat := sunMask% [
  "ffffffffcfcg11/bg39/5f9g15/7fffffffefff4fffffffafffdfdg123/77g76/deg10/dg13/eg71/dffff",
  "eg11/7efffffeg117/eg55/dg27/efffffffefffffeg123/7fffffffbg41/9g15/77g22/dg14/7g77/7g10",
  "/ag17/bffffffeffffafffffeg59/eeg11/effffeg12/7fff7f7g33/ag29/7f7fff6eg11/efffffeg27/df",
  "eg24/5ffffffff1fddg14/77d5g15/7e7ffdfc5g10/efff7g36/eeg39/5g13/eg10/bbg53/dg17/dg10/eg",
  "23/bg12/afffffcg22/bg12/dg17/dg10/efffff3afffffcg18/7g10/e7g22/e7ffffffffbfbg35/afff7g",
  "11/5ffdff57g10/eg24/3fcffffffff9ffdg14/77fdfffffcffcg11/5ffdfffffffffeg16/dg24/eg41/eg",
  "230/"]

/-- Packed bitset 29 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask29 : Nat := sunMask% [
  "998f8ff988d9fffffffbbfbbffffff899d8fabbaabg14/ccfdd99999g12/8bccc9ffffffffcdcfc98c89c9",
  "8c89d88f8g14/bbfbbffffffc89999eaaaafffffffeaaaebff88f8cf8889c8f8c8ffffffcaeec8fffffffc",
  "cccffcccccc8ac88988faf988888fffffffaaeafcccdecaabbaabaaaaag14/88ff89888888988ag19/ccec",
  "f888f98c88dc9fb8f8f8a8d88ffffffafaeaafafd8cffffffeeeeeeffffffaafefaffccf88fcf8feedccef",
  "fffff8acfc8fffffffecfcf8a8c88eaaeaa988f8f889888ffffffaaafba89898fca9b8faaaaaaffffffbbb",
  "bbbfffff8cdccccf99889g20/dddfa88a88c88ec899cf8f8988caffffffabaeaa8989a8a9f988abaaaafff",
  "fffabeaaaffa9f999888889f888ffffff8fcde8fffffffdcdcf998888fb8c89ff8fffaf8fd8ffffffafaff",
  "abfafd9bf9dddefeffeffffffafbffeff9fffff8fdfaf9dd9ffffffafcddbffffffffefdfafddf8ffffff9",
  "8afaf88888dffffffafbeabcccdcdffffffaaababffffffaaababfff8fd8998a9g12/8accf9fffffffcecc",
  "f888899ccfdcdfacf8ff8cffaffffffbfffbbffffff88ff8abaefabffffffbbffbbffcffaffffff99dfcaf",
  "ffffffacfcfffffffffcfcf88cfceeacf8a9cffaffc98a8ffffffbfbeaadcddec8f9da8aebafaffffffbfb",
  "bbbfff9f98d9eae8c98a9ffffffffddf9fffffffcdcef8cf8b8cc9ca8f9ffbf89f8aaffffffaafeaa89ffa",
  "a8cf9fabbffbbffffffaafaaafff8fa89f8aaccfcfeffffff8afceafffffffcffef99f8aff8fcaabbafag1",
  "3/afaeaa899b88f9d988efeeeeffffffabaaaaff98f8998c88f9988fffffff8fcccffffffffdcccfabeaaa",
  "c98d88dcdfcf8c9f8cffffffaebeae8c99fc8c9d8ceefeeeffffffeebaafffdafcffffff8c99bcffffffae",
  "dcccfffffffddddfffffffef9c8e9e8f8fd99d9fffffffaaaeafcccdcfa89d8feeeeefffffffaaafaffffd",
  "ffcddccff89d8ffffffffaeccffffffffeefefffffffc88c8g110/c8faf8f8c9cffffffaeaffe8c9d8c8c9",
  "f8caeaeafffffffeeefaeff8cfcfdae8cecdcecffffff9ecccg13/ae9c8fdc8c8cbaafafeeeeeefffffffb",
  "bfbbaabbeaeeffeeaafaag15/aafeabfaaaaabaaaffffffaaeeeafffffffeefefffffffeabeaad98fff8c8",
  "888ffffffaaaeea8f8988889d98aaaaaaffffffaaaeaaff98f889898f8fd889ffffff8accccfffffffcfcc",
  "f888888g114/bfafafafffbfffffffefafafafafafafbfafafafffffffffafafafffafffafffafafbfafff",
  "ffffag13/efefafafafefafaf"]

/-- Packed bitset 30 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask30 : Nat := sunMask% [
  "bfffffffbff9g50/9fd9g28/dfffdfddfb9fdff9ff9g30/bfbffbfffffffffbffbffdffdffdf99d9fdd9ff",
  "fffffbffddfffffffddg10/9bf9fdfffffdfddfdg12/cffdfdg26/cfffefcfcdg26/cfffdfcfdfffcfdffb",
  "ffafdffdfdfffffffffeeffffdcdffffffeeefefffffffeefeffffccfdafcf8feffccfffffffeaffcdffff",
  "fffeefeffeeeeffeafffd9ff9g19/cdffcfdf9f9fabefag19/efefcdfdffcdg22/dffdcfcdf98fff9fffdf",
  "9ffdfbg15/dfdbffdd9ffaeffffffffefeefbffbdf9bfaffbbffdd9ffffffafcff9g10/dfdfddddff8ffff",
  "fffffbffffbg18/bffddfeg11/eg17/affddg11/dbg10/dg122/affeffddg22/dffbbfag21/bffffffd9ff",
  "effffffffadg11/dfefdddffffag13/dg11/efffffdfffffdfffffeg29/dg29/dg12/bf9fffbg11/efcfff",
  "ef9ffffbbfffbg18/bffffefcg11/efffeg11/efdfffeffffffffbffag16/eefcdfffdfddfddg14/bfffff",
  "ffffbf9f8df9fcffffffffafdg18/eeffddfdfdcffcf9d9g10/efeffcdfdffffffffeffeefffffffeebeff",
  "fffeffffffffaeg23/ddg11/9fdfbeffcfddfdfffffffffefeefddfdcfff9ddffeeeeffffffffeaffffffd",
  "ffffdfcff8fdcffffffffaffdffffffffeefeffffffff88fdg110/effefffddfdfffffffefffffdfdcdfdd",
  "fddffefefffffffffefffffccfdffefcdfffdfdfffffffecg17/dccffccg111/ddffff9dg11/efeffcffdf",
  "f9d9ddg13/eeeefbff9dfbafffdf9fffdbffffffaacg10/dffdfdccg225/"]

/-- Packed bitset 31 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask31 : Nat := sunMask% [
  "g94/dfffdfdg11/9g35/bg12/bffdg13/dbg10/dfffffffffdg15/dfffffdfddfdg12/cffdfdg26/dg35/c",
  "g16/bffafdffdfdfffffffffeeg13/eeffeg15/dcfdffffffefffcffffffffeffcdfffffffeffeffefeeff",
  "fffffdbff9g19/dfffcfdfdf9fabefag53/dfffefefffffffdfffdf9ffdg17/dg11/eg17/dg12/dfffffff",
  "ag15/dfdffddg18/bg18/bffddg31/bfffdg11/dbg10/dg125/eg29/bbg34/efffffffffdg11/dfefdfdg1",
  "8/dg11/efffffdfffffdfffffeg59/dg14/dg15/efcfffefdfffffffffbg18/bg18/efffeg11/efdfffeff",
  "ffffffbffag17/efffffffffdfdg32/bg10/bfdg19/efffffffdcffcfbg17/cdfdg21/efeg14/aeg23/ddg",
  "16/effcfddfdg11/eefddfdcffffffffeeefffffffffefffffffdg12/cffffffffaffdffffffffeefeg122",
  "/effffffddfffffffffeg18/efefffffffffefffffccg21/ecg17/dccg115/dfffff9g17/cffdff9fddg16",
  "/eeffffddg20/afcg17/eg225/"]

/-- Packed bitset 32 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask32 : Nat := sunMask% [
  "g62/dfddg28/dfffdfddg10/bg45/bg57/dfffffdfddfdg12/cffdfdg26/dfffffdffdg26/dg16/bffafdf",
  "fdg47/effffffffeffccfffffffeeffcffffffffeffeffefeeffffffff9ff9g19/cdffcfdf9f9g25/efffe",
  "dfdffcdg22/dfffefefffffffdfffdf9ffdg17/dfdbffdddg15/efffffdfdbffffffffdddffffffag15/df",
  "dffddg13/bg23/bffddg31/bffddg146/affeffddg25/bg31/d9ffeffffffffadg11/dfefdddg18/dg11/e",
  "fffffdfffffdg35/dg29/dg12/bfbg15/efefffefbg33/eg13/eg15/efffffeffffffffbg20/efcdfffdfd",
  "dfddg14/bfffffffffbfdf8ff9fdffffffffbfdg19/efffffffdeffcfffdg10/efeg44/eeg24/dg16/effd",
  "fddfdg11/effddfddfff9ddg14/eaffffffdg11/ddffffffffaffdffffffffeeg124/effffffddffffffff",
  "fefffffdfdcffddfdg21/dcffffffeg14/edg17/dccg115/dfffffdg12/effffcffdffdf9dg15/eeeffff9",
  "dffefffffdg11/eacg16/eeg225/"]

/-- Packed bitset 33 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask33 : Nat := sunMask% [
  "g11/dg50/9fdg29/dfffffddff9fdg115/dfddfdg12/cffdfdg26/efffefcffdg26/dfffdfffdfffcfdg28",
  "/dg29/effffffffefffefffffffeaffcffffffffeffeffefeeffeg34/df9g29/efcdg28/dfffffefff8fff",
  "ffffff9g22/dg26/bfffbfag15/afeg15/dfffddffag36/dg32/eg15/dg11/dg155/bg35/efffffffffdg1",
  "1/dfffdg20/dg17/dfffffdg65/dg14/9fffbg11/efcfffefdg33/eg13/eg17/dfffeg29/efedfffffddg1",
  "7/bfffffffffbf9f9g13/afdg19/efffdfdfffffffdg12/efeffeg24/ebefffffeffffffffeeg24/dg11/9",
  "fffffffffddfdg14/ddfddfff9dg15/eag11/dfdg14/affdffffffffeeg10/9ffdg128/eg30/efffffeeff",
  "ffefdg14/ecg18/cdffccg118/dg11/efefffffdfffdddg15/eeeg272/"]

/-- Packed bitset 34 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask34 : Nat := sunMask% [
  "g11/dg82/dfffffddffdfdg115/dfddfdg12/cffdfdg26/cfffeg31/cfffdfffdfffdfdg22/eeffffdcg27",
  "/ddffffffffefffeffffffffaffcffffffffeffeffefeeffeg34/dfdf9g35/eg23/dfffffcdg12/9ffdg17",
  "/dg29/dffbg17/ag15/dfdffddg18/bg21/ddg31/bg15/dbg10/dg155/bbg34/eg25/dg125/dg15/efcfff",
  "efdffffbg23/bffffffeg29/dfffeg29/effffffffddfdg25/bfffbffbfeffffffffbfdg18/eeffddfdfff",
  "ffffbg12/efeffcffdg20/eefeg14/aeg24/dg21/ddfdg14/ddfdcg20/eeffffffdfffffffffaffeffffff",
  "ffaffdffffffffeefeffffffff8cfdg117/ddg46/dg23/dg18/ddffdg118/9dg11/efeffcffdffdfddg15/",
  "eeeffffddffffffffbg11/bacg15/dcg226/"]

/-- Packed bitset 35 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask35 : Nat := sunMask% [
  "bfcfefffdfddg18/bf9g29/dfddg12/afefefffffffffdfdfefefefff9fcfffbg17/bg29/bfffffbg47/bf",
  "ffdcffefddddddfffffffffeefccfdfdg27/effcdccddddfdg21/cdecfeeeffffcdfcffb9f8f9bdd9g14/b",
  "fd8g22/efffffeffffffffeedccfffffffeaffcffffffffedfcfeabfaffafeaff98f8ff9ffdfffffffabbf",
  "bfffffffdbg17/bffbfffffffcdefcffddfcg23/dfebafeff99fcf99cfcf99ddfffffffffbffff8bfdedbb",
  "fdfdg13/beeffffefff99ccddcdfdcfffffffafffeffffffffdcdeffbfffffbfeeg34/dg32/effddg23/dg",
  "14/abfafd9dd9dfffffffffeafccfdcdg19/effbffffeg20/eag17/abebffcfdcfffff8ffddg25/bg17/bg",
  "13/ddffcffffffffedfcfffffffffdfdfeefffffeffaffcfffffdddfdffffffffbefffefdfdff9dfdg14/b",
  "g10/ddefffcdcfdg11/dfffffffcdcfffeffffff9cfffbffbfbbffbffffffffefeefabffafbg18/affffff",
  "feffeffeeffefeffffffffaag14/effbfeaffafeaffbag21/89ffadfddffdg13/bafbffffeff9fcc8fffdc",
  "cfffffffafcg17/eeefff9fcfdedfefdffffdfffffffefeeg26/ebefffffeffffffffeeddffffffffeeffe",
  "dffffffffdg11/9def9e8f9fdddd9fffffffbabebfdcfddffd9dbg14/aafbffffffffddcdffddddfffffff",
  "faefdffffffffeg11/9fd9g110/cdfffbfdf9fffffffaeffffacfdcfbd9fbg14/effbfffbefffdfe8fefdc",
  "efffffffbedg15/effeaffc9e8g20/bbfbfaaffeg27/afffabffafeeffeffffffffaefeffffffffeefefff",
  "fffffbbfafd98fffddfdffffffffeafeffcffdfdd99dg15/aaeffffbeffcdcfffffddffffffffeaeg12/cg",
  "124/bfbfbfffbfffffffffbfffbfffbfbfffbg15/bfbfffffffbfffbg13/bg19/bfffffbfff"]

/-- Packed bitset 36 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask36 : Nat := sunMask% [
  "bg61/dfdg13/bg15/dg15/bg47/bg57/dfffffdffdfdg12/cefdfdg32/cfddg25/edg17/9fbf9bfdg69/bf",
  "fdg26/9af9g25/dbg28/cfefcfffffeg23/dfffefeg13/9ffdg14/cffdedbffdfdg15/effffffffbffeg14",
  "/afffeg10/deg46/dg186/affdg26/bg35/effffffffedg11/dffffeg31/efffffdfffffdg29/efffffeg2",
  "3/dg20/bg17/efffefbg29/efffeg13/ag15/efffffeg31/cffffdffdffdg13/bbfffffffff9fdf8g13/af",
  "dg19/efffffffdedfefdg12/efeg44/eeg24/dg16/ecfdfddfdg11/effdcfddfff9fbg14/aafbg26/affdf",
  "fffffffeg125/cdg16/efffffffdcffddg16/efffffffefffffeeg14/edg19/eg31/eeg30/afffbfffbfee",
  "ffeg20/eefeg13/dfcfffdffdfffffffffefeffcffdffdb9dg15/aeeffffbeg20/eaeg12/dg230/"]

/-- Packed bitset 37 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask37 : Nat := sunMask% [
  "g222/ddfddg10/eefccfdg63/cdg21/9bfddg81/dfffffbfbg121/9ffdg17/deffffdg17/eg10/ceddg12/",
  "efffefffffffffeg48/dg80/d9fdfdg10/ag55/eg36/dg26/bg44/edfefffffffffdfffeg18/dfdfdfffff",
  "fffbefffeffffff9dfdg14/bg12/eg27/dddfffeg34/efffeg31/efffeg13/eg21/ag31/dfffffffdffdg1",
  "3/bag11/dd8g13/efcg17/efeg18/dfffffffefeg27/efeg27/efffdffffffffdg21/ddfdbffffffffefef",
  "fdcfdffff9fbg14/aag28/eeg10/eg134/dfffffffeeffffefffcffddg16/eg14/eg14/edg15/efffeg26/",
  "bbfbfeeg34/bbffbg52/dffffffffeefefffffdg21/aeg42/dg230/"]

/-- Packed bitset 38 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask38 : Nat := sunMask% [
  "g10/dg51/dfdg27/dg11/dfdg115/dffddg13/cffdg64/dfffefffffffdfdfffffff9bff9g40/eg30/dfff",
  "fffffeffffeaffaffefeeg115/99g11/bg11/bg29/bg30/effffbffffffffeg34/dg80/dffdfdfffffffff",
  "eag77/bffefdeg35/bg68/effeg10/dfdfffffffffeg11/dfdg69/cg26/efffeg20/bg47/bffaffffeeg25",
  "/dfffefffdffdg13/bag11/dd9g15/dg19/efffdfcg20/efeg27/efeg40/dg13/efffffffdffdffffffffb",
  "fffffdffddfff9g17/ag11/dddg17/dg151/aeffffefffcffdffbg14/eg11/dffbg31/efffaffcdfdg23/b",
  "feeffeg31/bbffbg26/eeg24/dfffffffffafefffffdfffb9dg15/aag175/bg49/bfffbg43/"]

/-- Packed bitset 39 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask39 : Nat := sunMask% [
  "ffffffffdffdg50/dfddg12/bg15/dfffffffffdfdg115/dfddfdg12/cffdg32/cfcfddg26/dg11/dfdfff",
  "ffff9bffbg16/dg23/efffffeffffffffeeffefffffffeaffcffffffffeffeffeffeffeg34/dg21/bfffff",
  "ffcfefcg29/dfffffefffdfffffffff9g17/dg31/efffbfeg15/ag13/eg48/dg32/eg27/dg19/d9ddbdg12",
  "/ddfddg23/bg26/bg62/bg35/effffffffeg23/eg13/dfdg15/dfffffdfdg78/bfffbg13/efffeg35/eg13",
  "/eg21/eg31/cdfffffddffdg13/bbfffffffff9fdf9fffffefffffffafdg19/efffdfdfffffffdg12/efeg",
  "27/ebefffffeffffffffeeg24/dg11/dfffffffffddfdg14/dcfddfff9dg15/aag11/dfdg14/aefdffffff",
  "ffeg14/dg119/bffffffffefffffdfdcffd9fbg17/bfffbeffffff8g14/edg18/eeffedfdg116/dfdfffff",
  "ffffefefffffdfff99dg15/aaeffffbg36/dg230/"]

/-- Packed bitset 40 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask40 : Nat := sunMask% [
  "ffffffffdfddg48/dfdf9dg12/9ffffdffffffffdfffdfff9fdfdfddg114/dfdddg13/cfddg64/deffcfff",
  "dfcfcdcfffffff9fff9g37/bffeg26/9bffdffffffffeffffcafe8feefeefffffff9f9fdg19/dg17/bfbff",
  "fffffffdfffdg39/dfdfffffff9fbfdg13/dffffffbffbg25/bbbfbg13/9g13/efffdfffccffefeg115/bf",
  "bfbg37/bfbfffffffff99f9bg13/bg23/dffdfdg34/bg13/bg47/efffeefeffeg11/bdg10/efdfffeeffff",
  "bdg12/bg11/dg35/cffffecfffedffffffbff9bg13/edffeefff9g14/bbfafefffffffdfdg33/9ffeffffc",
  "eg25/cddfcfffd9bdg13/babffffffff999d9dg12/9fffdffffffffdfcffeffeefcfcfcdg10/bffffffffe",
  "fefffeddffff9dbg14/efag40/dg12/eefffffffdffdbg13/dedddfff9dbg25/dfdddg14/bffdffffffffe",
  "g142/efffffefdfcfffffbg15/eg11/bf9g13/bg21/afffcfdg25/eeffeeg30/bbg16/bbg11/eeg24/dfff",
  "ffffffefeffffddfff99dg15/afefeg39/cg230/"]

/-- Packed bitset 41 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask41 : Nat := sunMask% [
  "g11/dg50/dfdg13/bg21/dfffdfdg115/dfddg14/cffdg64/dfffdfffdfffdfdfffffff9fffbg37/bffeg2",
  "6/dbffdffffffffefffffeffeffefeg50/bg15/dg39/dfffffffff9fbg15/dg35/bfbg15/9g13/efffdfff",
  "ddg122/bfbg49/dfffbg40/dg36/bg83/bdg10/efdfffefffffbdg12/bg11/dg35/dg17/bffdbg13/edffe",
  "ffffdg63/dffeffffcg27/dffefffdg16/bag11/9f9g26/dfdfffffeefffdfdg20/efefffeg23/efeg40/d",
  "g21/dffdg14/defddfff9dg28/dfdg14/bffdffffffffeg152/dg21/eg11/bf9g39/dg120/dfffffffffef",
  "efffffdfff9ddg15/afeg41/dg230/"]

/-- Packed bitset 42 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask42 : Nat := sunMask% [
  "ffffffffdfdg49/dfdf9g27/dg11/dfdg115/dfdddg13/cffdg64/deg10/dfdfffffff9fffdg37/bffeg30",
  "/dg13/efffeffffeeg115/9g17/dg35/bg31/eg13/eg214/dg102/eeffffeg11/bdg10/efdfffeg19/bg11",
  "/dg35/effffeffffeg25/effffeg18/bffeg48/effffeeg25/cfffefffdffdg26/9dddg30/efffefffdfcg",
  "22/eg10/9g18/eg40/dg13/efffffffdffdg14/dffddfff9g29/dddg17/dg151/efffffefffcfffffbg27/",
  "bfbg35/afffdfdg25/eg35/bg31/eg24/dg11/efffffdffff9dg17/eg41/eg230/"]

/-- Packed bitset 43 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask43 : Nat := sunMask% [
  "g10/dg51/df9g27/dfffffffbfffdfdg201/deg10/dfdg52/eg30/dg17/efffffeg209/efffffeg173/bg1",
  "43/eg215/efffffeg27/dfeg33/9fdg17/dg17/efffdfcg52/eg40/dg13/eg11/bg51/dfdg17/dg195/bfb",
  "g35/bg166/eg41/eg230/"]

/-- Packed bitset 44 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask44 : Nat := sunMask% [
  "g62/df9g35/dfffdfdg115/dfddg14/cffdg64/dfffffffdfffdfdg49/bffeg27/bffdffffffffefffffef",
  "eeffefeg10/dg39/bfbg13/dg49/9fbg15/dg71/dfffdg175/9fffbg265/bffdg14/edg74/effffcg30/cg",
  "21/bg11/9f9g34/effffdfdg20/efefffefdg21/efeg40/dg12/effffffffdffdg14/defddg33/dfdg14/b",
  "ffdffffffffeg186/bfbg160/dfffffffffefefffffdg21/efeg272/"]

/-- Packed bitset 45 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask45 : Nat := sunMask% [
  "fffffffdfdfdg50/9fdg13/bbg14/dffdffddfddddg115/dfddfdg12/cffdedg30/cfcg29/cfffdfffdfff",
  "cfdg22/eeffefdg20/ag11/dfffdfefffefffffffcaffcffffffffefffffefeeffefeffffffff9f9ffdg18",
  "/df9g15/bfbg11/cfdg29/dfffffcdffcfffffffff99g16/dffffdg26/afffbfafffbbffbfffffff8feg15",
  "/dfffddffeg31/ddfffdfdg12/eg17/eg13/dfdfffffffffefdg19/999dfdg12/ddfdddg18/bfbffffffff",
  "f9fffbg13/bg63/bg35/efffffffffdg15/dg125/ddg11/effefcdffefddg25/eff9fffffeefeffffffffe",
  "g17/ddfeeg29/effdffcffddg17/aeg10/9f9ffbfeafffffffffcg18/eeffdcddfffffff9fdg10/efeffee",
  "fdg20/eefefffffeffffffffaeffbfffffffffdg11/dg21/ddfdg14/dcfddfff9dg15/eeg11/dfdffag11/",
  "bffdffffffffeeg10/cccdg165/bfffffbf9g15/dg18/dffffddg117/dfdfffffffffefefffffdddfdddfd",
  "g13/eeeg45/cg226/"]

/-- Packed bitset 46 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask46 : Nat := sunMask% [
  "fffffffdfdg68/bbg14/dffdffdfffdfdg115/dfddfdg12/cffdfdg30/efeg29/cfffffffdfffcfdg22/ee",
  "ffffdg38/efffeffffffffaffcffffffffefffffefeeffeg10/dfdg85/dfffffcdg12/9g17/dffffdg30/b",
  "feg15/afeg15/dfffddffeg32/dg18/eg17/eg15/dg11/dg191/eg25/dg125/dg15/efefffeg28/effffff",
  "ffeffeg26/dffeeg29/effdffeg35/bg15/dg22/ddfdfffffffbg12/efeffeffdg20/eefefffffefffffff",
  "faeg24/dg21/ddfdg14/ddfdg22/eg16/ag11/bffdffffffffeeg10/ccfdg189/dg18/dffffdg118/dfdff",
  "fffffffefefffffdg21/eeeg45/cg226/"]

/-- Packed bitset 47 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask47 : Nat := sunMask% [
  "g11/dg50/dfdg13/bg15/dfffffddffdfdg115/dfddfdg12/cffdfdg32/dg29/dfffdfffdfffcfdg28/dg2",
  "0/bg17/efffeffffffffaffcffffffffefffffefeeffefeg13/dg18/df9g15/bfbg13/dg29/dfffffedffc",
  "fffffffff9g17/dffffdg30/bfbg15/8feg15/dfffddffeg117/bfbg15/ddfdddg18/bfbfffffffffbfffb",
  "g13/bg63/bg35/efffffffffdg15/dg125/dg17/cfffefdg35/effeffffffffeg17/dffeeg29/effdffcff",
  "ddg17/ag11/9f9fffffefffffffffcg18/eefffcfdfffffffdg12/efefffffdg21/efeg14/eeg24/dg21/d",
  "ffdg14/dffddfffddg28/dfdffeg11/bffdffffffffeeg185/bf9g15/dg18/dffffdg120/dfffffffffefe",
  "fffffdfffdddg15/eeeg272/"]

/-- Packed bitset 48 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask48 : Nat := sunMask% [
  "fffffffffdg52/dfdg14/bg14/dffdffdfffdfdg115/dfddfdg12/cffdfdg62/dfffffffdfffdfdg49/bg3",
  "0/bffdg16/eeffffeffffffffbf9g39/bfbg11/dfdg36/dg12/9g17/dffffdg66/dfffddg120/bfbg15/dd",
  "fdddg18/bfbfffffffff9fffbg139/dg143/cdg34/dfffffeefeg26/ddfeeg35/cg21/bg11/9f9g39/dfdg",
  "20/efefffefdg21/efeg15/eg24/dg21/dffdg14/defddg33/dfdffeg11/bffdffffffffeg186/bfbg170/",
  "efefffffdfdg19/efeg272/"]

/-- Packed bitset 49 in the quad geo1r08pos y certificate. -/
noncomputable def certificateQuadGeo1R08PosYMask49 : Nat := sunMask% [
  "fffffffffdg52/dfdg13/bbg14/dffdffdfffdfdg115/dfddfdg12/cffdfdg62/dfffffffdfffdfdg22/ee",
  "ffffdg20/ag15/dg14/bffcg16/eeffffeffffffffbfdg39/bg13/dg31/dfffffcdg12/9g17/dffffdg30/",
  "bfffffbbg10/8g17/dfffddg120/bg17/ddfdfdg18/bg11/bfffbg13/bg99/eg25/dg143/cdg34/bfffffe",
  "efeg26/ddfeeg29/efffffeg33/df9ffbg36/dfdfffffffbg12/efefffffdg20/eefeg14/aeg24/dg21/df",
  "fdg14/dffdg34/dfdffag11/bffdffffffffeg11/eg347/efefffffdg21/efeg272/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R08PosYMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R08PosYMask1
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := (sunMask% ["g2160/"])
private noncomputable def m8 : Nat := certificateQuadGeo1R08PosYMask2
private noncomputable def m9 : Nat := certificateQuadGeo1R08PosYMask3
private noncomputable def m10 : Nat := certificateQuadGeo1R08PosYMask4
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R08PosYMask5
private noncomputable def m13 : Nat := certificateQuadGeo1R08PosYMask6
private noncomputable def m14 : Nat := (sunMask% ["g2160/"])
private noncomputable def m15 : Nat := certificateQuadGeo1R08PosYMask7
private noncomputable def m15c0 : Nat := certificateQuadGeo1R08PosYMask8
private noncomputable def m16 : Nat := certificateQuadGeo1R08PosYMask9
private noncomputable def m17 : Nat := certificateQuadGeo1R08PosYMask10
private noncomputable def m18 : Nat := certificateQuadGeo1R08PosYMask11
private noncomputable def m19 : Nat := certificateQuadGeo1R08PosYMask12
private noncomputable def m20 : Nat := certificateQuadGeo1R08PosYMask13
private noncomputable def m21 : Nat := certificateQuadGeo1R08PosYMask14
private noncomputable def m22 : Nat := certificateQuadGeo1R08PosYMask15
private noncomputable def m23 : Nat := certificateQuadGeo1R08PosYMask16
private noncomputable def m24 : Nat := certificateQuadGeo1R08PosYMask17
private noncomputable def m25 : Nat := certificateQuadGeo1R08PosYMask18
private noncomputable def m26 : Nat := certificateQuadGeo1R08PosYMask19
private noncomputable def m27 : Nat := certificateQuadGeo1R08PosYMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R08PosYMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R08PosYMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R08PosYMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R08PosYMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R08PosYMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R08PosYMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R08PosYMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R08PosYMask28
private noncomputable def m36 : Nat := certificateQuadGeo1R08PosYMask29
private noncomputable def m37 : Nat := certificateQuadGeo1R08PosYMask30
private noncomputable def m38 : Nat := certificateQuadGeo1R08PosYMask31
private noncomputable def m39 : Nat := certificateQuadGeo1R08PosYMask32
private noncomputable def m40 : Nat := certificateQuadGeo1R08PosYMask33
private noncomputable def m41 : Nat := certificateQuadGeo1R08PosYMask34
private noncomputable def m42 : Nat := certificateQuadGeo1R08PosYMask35
private noncomputable def m43 : Nat := certificateQuadGeo1R08PosYMask36
private noncomputable def m44 : Nat := certificateQuadGeo1R08PosYMask37
private noncomputable def m45 : Nat := certificateQuadGeo1R08PosYMask38
private noncomputable def m46 : Nat := certificateQuadGeo1R08PosYMask39
private noncomputable def m47 : Nat := certificateQuadGeo1R08PosYMask40
private noncomputable def m48 : Nat := certificateQuadGeo1R08PosYMask41
private noncomputable def m49 : Nat := certificateQuadGeo1R08PosYMask42
private noncomputable def m50 : Nat := certificateQuadGeo1R08PosYMask43
private noncomputable def m51 : Nat := certificateQuadGeo1R08PosYMask44
private noncomputable def m52 : Nat := certificateQuadGeo1R08PosYMask45
private noncomputable def m53 : Nat := certificateQuadGeo1R08PosYMask46
private noncomputable def m54 : Nat := certificateQuadGeo1R08PosYMask47
private noncomputable def m55 : Nat := certificateQuadGeo1R08PosYMask48
private noncomputable def m56 : Nat := certificateQuadGeo1R08PosYMask49

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [7, 17096, 38719, 19375, 5563, 54185, 38774, 25181, 49238, 5651, 49641, 55418, 25431, 76447,
    46185, 49254, 33863, 50853, 46068, 110173, 329, 21615, 55764, 21932, 141057, 13822, 141668,
    55739, 22101, 130749, 852, 14242, 196811, 25906, 23823, 54530, 21624, 72146, 149293, 130785,
    25899, 34537, 50921, 39144, 6399, 22460, 31603, 529, 46360, 39197, 24358, 19815, 38885, 52812,
    53245, 72255, 54556, 78915, 797, 127882, 85830, 22608, 6180, 87183, 191956, 119537, 198855,
    53130, 14284, 105229, 25945, 101469, 22168, 72111, 1268, 34387, 155373, 22144, 34663, 54039,
    118964, 72282, 86993, 49362, 1239, 34646, 67586, 40342, 68723, 111657, 96980, 114088, 50589,
    46920, 87429, 87296, 96270, 22497, 147832, 125912, 22913, 85116, 41633, 30171, 53261, 124970,
    1528, 82011, 40633, 121805, 94782, 49744, 40373, 40426, 87343, 39940, 101697, 54729, 54835,
    35768, 24409, 15635, 137286, 24422, 87022, 97886, 81482, 143636, 22706, 87350, 87420, 56243,
    15207, 86805, 51694, 20698, 35951, 114189, 23041, 72934, 57137, 56893, 41233, 178488, 54933,
    86777, 24691, 17895, 31109, 73434, 148071, 73466, 165447, 87628, 73036, 18249, 64229, 27287,
    51546, 153796, 7928, 8424, 109240, 87535, 1908, 66228, 135682, 32130, 20748, 145451, 24494,
    180315, 153809, 149554, 18186, 121358, 18194, 63575, 36217, 35608, 30056, 8088, 51478, 15370,
    18301, 128173, 24759, 166594, 131607, 77974, 57251, 82098, 20986, 158066, 124288, 80056,
    73103, 181645, 86260, 154715, 144215, 87779, 55094, 41619, 42077, 94792, 87632, 90152, 54906,
    35426, 92849, 176843, 20805, 103992, 87562, 36527, 101595, 87577, 68977, 63607, 8042, 206513,
    77114, 77433, 86224, 90194, 41461, 87813, 49941, 93126, 52928, 51513, 161236, 73084, 24133,
    207725, 82667, 131882, 42326, 53688, 204184, 150996, 142142, 214263, 87923, 151070, 137733,
    223061, 71133, 55123, 88106, 198174, 204141, 193095, 197298, 82941, 27844, 64727, 215528,
    88163, 158100, 88179, 206312, 88201, 54279, 88223, 214737, 99489, 222078, 204941, 217384,
    183950, 166001, 199216, 88334, 43158, 207984, 10330, 172293, 198711, 88422, 121047, 106732,
    93565, 79600, 156270, 148119, 168630, 166966, 88499, 88518, 213219, 118305, 4079, 88576,
    151634, 28286, 88629, 18441, 163685, 135451, 16351, 136868, 88687, 190825, 88691, 28398,
    88716, 198315, 148548, 198928, 52150, 74348, 124839, 43782, 88767, 126625, 132927, 160331,
    215752, 52192, 88858, 88864, 44012, 11275, 185336, 202183, 44057, 88917, 192732, 88937, 37107,
    162148, 169917, 88960, 11439, 88995, 89011, 83755, 80982, 89085, 107336, 89094, 215880,
    182314, 21353, 21386, 89125, 123683, 124531, 75209, 89142, 83912, 152177, 81037, 89177,
    136308, 37750, 75326, 84048, 185591, 23849, 5145, 89257, 12001, 165283, 95616, 84108, 102978,
    222222, 53980, 135522, 147165, 166257, 165060, 78643, 220074, 85721, 205381, 158481, 211470,
    89328, 23866, 89365, 75520, 89391, 209368, 118582, 118604, 190363, 12302, 167487, 86442,
    86467, 84250, 89503, 152414, 50764, 18617, 45100, 212134, 94581, 138915, 80153, 55363, 223083]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5490]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5490]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [5550, 55384, 49163, 5504, 17125, 21530, 50275, 17258, 134221, 19523, 17206, 5604, 77930, 19461,
    71900, 274, 23962, 345, 33872, 130776, 6819, 62987, 148477, 6782, 17980, 53226, 95479, 80181,
    67918, 62694, 154542, 185982, 39732, 39375, 86138, 193422, 59865, 164685, 79135, 115493,
    90025, 91584, 14353, 39391, 19935, 6004, 195794, 130926, 130870, 51257, 86766, 31803, 23564,
    30888, 110183, 32693, 91576, 6623, 19665, 122777, 6791, 91615, 98644, 78294, 92480, 7153,
    40073, 20522, 7587, 109197, 78311, 47820, 95555, 80380, 53091, 54682, 5908, 56059, 94728,
    7183, 130538, 91651, 79194, 78350, 40188, 26216, 121841, 176123, 47867, 9129, 27480, 79442,
    40763, 26840, 40848, 41982, 113924, 146027, 134487, 134510, 139943, 57240, 20436, 21978,
    144484, 9519, 69132, 82202, 2549, 2589, 9582, 35469, 36055, 175585, 164865, 154276, 82556,
    36533, 2088, 20374, 186641, 78023, 15338, 78991, 127827, 85168, 47992, 102380, 41992, 98400,
    55013, 8859, 79541, 153360, 194295, 73610, 86246, 24821, 24050, 35706, 212427, 82838, 57730,
    184952, 120214, 192457, 42587, 42607, 91818, 99297, 137996, 128670, 16154, 21168, 22240,
    93539, 91919, 159137, 176168, 200512, 178389, 200849, 182180, 36967, 138431, 199006, 160219,
    52166, 213972, 136783, 83596, 104946, 211812, 94095, 185479, 180086, 86365, 152019, 92182,
    91143, 213089, 75184, 75258, 94341, 83992, 179358, 188459, 197964, 24927, 222648, 44771,
    94464, 85734, 94506, 129213, 182595, 173138, 38039]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [5490]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5490]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [5490]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [19382, 13551, 46002, 17107, 21957, 52498, 38739, 22081, 119, 17709, 21547, 19541, 61214, 50821,
    13748, 14054, 25986, 54213, 46636, 81771, 153198, 21574, 25559, 86540, 51036, 5891, 47171,
    471, 72549, 134283, 130814, 23591, 49326, 154619, 49401, 62679, 97499, 19914, 176660, 114113,
    20583, 8124, 130836, 81820, 19637, 51114, 34148, 29964, 7274, 198017, 85925, 95759, 27126,
    174874, 61496, 56821, 87067, 190596, 57361, 35556, 47900, 128485, 120002, 124280, 106045,
    69771, 127481, 119308, 91870, 222865, 48363, 173639, 43261, 74787, 158942, 48606, 75159,
    33177, 75792]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [5546, 55384, 46002, 19382, 17107, 49163, 21957, 50275, 17258, 19523, 17206, 22081, 29755,
    38739, 134221, 86540, 77931, 5750, 81771, 52498, 19461, 345, 50821, 46275, 81169, 14054,
    38896, 95479, 154619, 25922, 54806, 46481, 25787, 17350, 134283, 164685, 62694, 79135, 54213,
    471, 72131, 120914, 195794, 167826, 108968, 46202, 5884, 49380, 80181, 62679, 86138, 24272,
    17642, 17980, 59865, 111419, 23990, 97602, 130926, 91584, 19665, 51036, 130814, 39758, 49326,
    19637, 51114, 34148, 39568, 8998, 86766, 159040, 49401, 51257, 86572, 134430, 121630, 78311,
    41001, 80370, 67918, 54682, 5908, 17985, 6623, 122777, 56131, 187393, 92480, 97867, 104574,
    7183, 40073, 49804, 7587, 20138, 109197, 198017, 163069, 194030, 47820, 20583, 9519, 40732,
    9164, 207831, 40761, 128485, 141265, 61551, 86246, 1071, 47171, 97499, 92516, 51556, 124709,
    50553, 150418, 79194, 176660, 50569, 69128, 9025, 163003, 82202, 82080, 85925, 9129, 112238,
    47883, 2549, 35969, 22992, 2589, 61496, 56821, 162608, 23080, 2088, 87067, 190596, 179388,
    57361, 140418, 126185, 20963, 153308, 120002, 47992, 102391, 124280, 98400, 61808, 194295,
    18340, 78493, 202486, 82838, 122049, 149716, 120214, 69771, 127481, 119308, 16020, 136641,
    3649, 116347, 222139, 178695, 132350, 222865, 214333, 22240, 178389, 55317, 36967, 33054,
    96031, 52166, 43775, 74675, 185479, 74837, 48606, 91097, 180086, 91143, 86956, 122098, 28775,
    75159, 149342, 123760, 44681, 148256, 165790, 222648, 220532, 94506, 198392, 117537, 45028,
    182595, 75779]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [17151, 33674, 17155, 158135, 49168, 153575, 46218, 49184, 134152, 5678, 31269, 5716, 32483,
    147810, 55903, 39834, 91651, 21547, 19424, 34604, 22726, 34232, 52484, 47703, 50426, 38985,
    1284, 15511, 35623, 31543, 13750, 124667, 987, 39056, 23934, 29926, 26070, 185982, 13990,
    188760, 50997, 6791, 68797, 130538, 40131, 112196, 1902, 15323, 8124, 41992, 194462, 132314,
    212962, 37032, 52135, 83837, 85590, 107710, 33177, 90742, 100657]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5490]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [21530, 17151, 119, 17709, 13748, 140033, 71900, 148477, 119154, 5604, 274, 124666, 21547,
    46260, 33872, 25559, 31783, 34604, 19914, 81932, 19541, 23591, 91651, 114113, 40848, 41982,
    25546, 185982, 6314, 6791, 62566, 130538, 19999, 29964, 161122, 27126, 174874, 186641, 47902,
    8124, 40841, 41992, 192457, 174010, 91818, 190749, 16154, 212962, 163707, 199006, 83596,
    85590, 33177, 113105]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [17151, 49168, 134152, 5738, 119, 17709, 31269, 97288, 140033, 23804, 52484, 119154, 5604,
    13748, 22726, 51093, 55903, 39834, 7036, 46260, 55758, 5829, 34604, 19914, 85875, 81932,
    31543, 23744, 55790, 19541, 987, 14150, 34573, 23591, 50418, 15511, 72398, 124667, 51196,
    19622, 188760, 6314, 161778, 62566, 108983, 19999, 29964, 124232, 63862, 112196, 27126,
    163021, 166120, 47902, 15323, 8124, 174010, 194462, 16154, 212962, 37032, 212011, 85590,
    100657]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [5490]
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [52467, 5504, 136482, 55384, 13551, 17186, 25401, 49205, 38737, 24163, 17206, 5590, 22551,
    55436, 54187, 52498, 33730, 25431, 71900, 49254, 5772, 71930, 130776, 46185, 5795, 71964,
    141057, 13869, 71990, 19541, 71939, 21574, 50853, 25559, 14121, 72092, 6819, 55459, 72111,
    55981, 34646, 878, 14284, 19733, 21970, 91319, 25914, 95479, 120846, 206489, 72031, 62694,
    95236, 145763, 130836, 80273, 30804, 85968, 72131, 14011, 25805, 53091, 22001, 25922, 76673,
    110191, 194033, 145335, 60865, 61344, 24211, 20052, 54039, 90479, 6481, 135963, 78919, 80235,
    39111, 97566, 46328, 54556, 6657, 26030, 39732, 147869, 119483, 19665, 6308, 198855, 72330,
    18949, 72282, 96706, 72165, 25222, 189693, 177213, 72377, 81887, 8986, 165166, 72442, 40239,
    24420, 86798, 95301, 54702, 168503, 96315, 104760, 72489, 72425, 36343, 1618, 66122, 111726,
    72518, 141742, 72399, 72716, 72538, 147913, 57043, 80791, 72743, 72630, 159387, 72778, 98206,
    7135, 56692, 155533, 41812, 73353, 52685, 15825, 17894, 73036, 63833, 8208, 87425, 82026,
    178443, 134363, 87410, 50569, 32762, 102177, 67857, 26440, 26474, 73157, 24307, 73171, 111767,
    78375, 195832, 112219, 72896, 149554, 150769, 73340, 41801, 2679, 73372, 73744, 72934, 64004,
    55582, 148744, 32788, 73408, 8051, 179544, 78023, 15849, 72981, 143799, 173840, 73440, 96369,
    73466, 15353, 27237, 73487, 73055, 73071, 8176, 63796, 80056, 73084, 73103, 51968, 73610,
    73637, 71057, 21693, 90824, 78493, 137153, 125377, 143636, 68759, 7851, 72809, 15668, 17856,
    72828, 69111, 62171, 148052, 24625, 131436, 146065, 9191, 154702, 73733, 121885, 199822, 2043,
    93087, 153838, 2753, 20374, 73772, 9270, 92733, 26874, 32185, 114238, 166142, 73536, 49941,
    8148, 73861, 15408, 163112, 193426, 118212, 15964, 22200, 36301, 24802, 73648, 40492, 24583,
    92863, 95745, 2560, 20026, 63527, 15792, 71037, 73797, 103348, 73844, 98895, 73884, 73894,
    139943, 166594, 183528, 149622, 9676, 159677, 203867, 157573, 95407, 223069, 3435, 186562,
    220982, 149444, 165842, 64573, 127468, 87981, 119258, 99224, 55167, 198174, 132189, 110707,
    110723, 217753, 3595, 161938, 197842, 197863, 192465, 158564, 94976, 93386, 21141, 215571,
    151287, 116487, 88348, 168358, 91872, 16177, 214496, 43236, 216786, 138192, 202078, 172310,
    145544, 57999, 106839, 74025, 74044, 116690, 146648, 4055, 213549, 80596, 4088, 74170, 93702,
    116775, 74229, 86513, 138427, 148548, 93855, 206664, 74348, 4497, 142699, 102804, 4609, 74378,
    205645, 74409, 16372, 74422, 74432, 107117, 214926, 74533, 114433, 132998, 109695, 169813,
    16429, 21248, 74723, 11321, 95069, 158923, 74815, 74819, 100140, 48613, 74892, 24860, 156592,
    74917, 74933, 75029, 44251, 221310, 58459, 75045, 83781, 75072, 152062, 163928, 115153, 75129,
    95148, 149038, 122450, 75145, 204004, 81006, 75184, 75209, 133173, 154456, 75274, 138661,
    28878, 75356, 190914, 75369, 75391, 75404, 136324, 179944, 84065, 197541, 215086, 89301,
    24927, 103015, 16623, 75455, 75514, 44904, 222893, 209659, 75599, 75615, 107895, 222850, 5356,
    95206, 89467, 45012, 75770, 75792, 12369, 100763, 189313, 75946, 66780, 70328, 70347, 52339,
    84635, 208375, 143448, 204091, 100861, 76076, 160977, 76096, 139848, 76143, 76169, 29435,
    29464, 141473, 13075, 173781, 76281, 196423, 76309, 198813, 170557, 29587, 45834, 76357,
    76377, 221556, 154915, 157408]
private theorem eq15c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat := [89995,13432,180984,214868,188110]
private theorem eq15c450 : m15c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [49163, 17082, 5550, 13568, 21530, 17125, 114679, 111216, 274, 17317, 46068, 19523, 111236, 345,
    50806, 33787, 49238, 5651, 21567, 130749, 61068, 5604, 77930, 153198, 130814, 6833, 67918,
    14242, 34738, 140055, 6782, 34087, 103649, 49408, 52901, 139293, 130521, 62033, 1577, 32693,
    128365, 53226, 62987, 49357, 62637, 149006, 71531, 54593, 46636, 6791, 19914, 147784, 23564,
    14374, 81846, 91576, 49500, 79114, 18833, 39375, 6004, 191956, 122776, 193422, 14969, 92480,
    47198, 67816, 91615, 85860, 14675, 26216, 128455, 47366, 150081, 79135, 208712, 97499, 6340,
    773, 54132, 79221, 8240, 7381, 35785, 196643, 145661, 78294, 72585, 81961, 30014, 15663, 2088,
    79481, 93118, 194295, 22185, 25899, 79203, 6325, 39391, 57010, 20127, 191298, 85116, 76972,
    1528, 54867, 47820, 145884, 72762, 78005, 95538, 78390, 176121, 105882, 2549, 2624, 79391,
    79452, 63607, 118896, 131268, 78991, 3293, 77158, 92581, 40073, 21731, 79194, 49841, 15207,
    40707, 128132, 1908, 93067, 24494, 51391, 145912, 95803, 8560, 41190, 98716, 81327, 164865,
    82556, 109104, 35556, 206513, 153847, 47900, 105750, 54985, 150913, 40829, 79514, 41982,
    113924, 114283, 79558, 51235, 68126, 191972, 24823, 23126, 106045, 203712, 93206, 82689,
    127245, 198154, 174954, 87984, 191114, 213836, 42587, 104093, 206312, 103570, 83084, 110233,
    43261, 169479, 159137, 142492, 106980, 144777, 212221, 116858, 144597, 211734, 43729, 198928,
    93862, 136719, 203230, 178922, 185479, 140300, 28815, 200783, 84005, 184196, 94419, 85721,
    81083, 94498, 110276, 220677, 78691, 79818, 117640, 147524, 119408, 193896, 211540, 79875,
    157159, 219645, 118671, 148936, 79916, 79932, 220349, 84726, 25382, 185939, 153042, 79968,
    25114, 79087, 215441, 118065]
private theorem eq16 : m15 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [15, 19375, 38719, 21957, 55418, 55676, 25181, 17258, 18760, 53198, 110462, 76536, 144093,
    22460, 126878, 187374, 22608, 50837, 22101, 50388, 86766, 38824, 329, 55739, 19815, 46360,
    101469, 39215, 86993, 38885, 113729, 21624, 52521, 80697, 49791, 77228, 55555, 78311, 131394,
    9129, 55764, 150177, 54682, 49679, 67586, 49362, 80181, 61337, 49744, 20522, 40633, 15643,
    121805, 144484, 153796, 153809, 23064, 20805, 9587, 57137, 20338, 121267, 63659, 26840,
    127827, 64229, 55013, 27316, 15500, 35680, 82707, 71636, 177415, 99297, 43158, 61657, 110946,
    223096, 93904, 12287]
private theorem eq17 : m16 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [15, 54001, 25161, 38719, 55676, 97313, 55418, 33746, 76483, 110462, 53198, 23823, 94640, 25442,
    33960, 820, 17433, 76506, 49679, 38971, 49509, 124187, 54682, 13983, 113729, 51157, 49791,
    54643, 134402, 67586, 72208, 49744, 14554, 2393, 15039, 92556, 145969, 76809, 111960, 9587,
    30292, 63659, 26840, 101958, 217699, 99281, 99297, 151200, 223096, 204392]
private theorem eq18 : m16 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [32, 144119, 25161, 49287, 55676, 5706, 50837, 13688, 17961, 14054, 329, 53198, 25181, 110462,
    76483, 17433, 38824, 39170, 72337, 13780, 72001, 76521, 183463, 18760, 49679, 38971, 5637,
    5776, 50388, 94640, 134862, 134402, 67586, 15534, 165629, 39281, 200008, 753, 9057, 30037,
    820, 49362, 24515, 77887, 80697, 15630, 137149, 111960, 77305, 144484, 8380, 145396, 20338,
    127827, 68184, 49266, 924, 14137, 13983, 17465, 1027, 5945, 72208, 50947, 14554, 40436,
    158498, 2393, 15039, 49791, 76809, 76905, 14703, 2463, 76947, 77228, 77023, 81990, 92677,
    77956, 94787, 23064, 197922, 144513, 98316, 110527, 77494, 27333, 155988, 163269, 43344, 4460,
    142925, 94389, 96041, 80080, 12323, 75891, 89592, 38501, 77798, 184360, 45819, 139236]
private theorem eq19 : m16 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [15, 32, 19384, 19375, 25161, 21957, 49287, 38711, 55676, 55418, 140018, 5706, 119, 144093,
    22608, 72001, 126878, 187374, 22460, 14054, 38971, 76661, 23591, 38824, 5776, 15534, 34148,
    753, 86766, 25442, 17722, 19815, 54682, 1594, 50947, 186146, 22170, 2393, 15039, 47280, 20522,
    76905, 3034, 76947, 78311, 144484, 153796, 27443, 61496, 20805, 63659, 92919, 52874, 27316,
    68184, 155988, 189790, 71636, 210523, 177415, 42607, 99297, 61657, 33009, 213219, 4460,
    142925, 152163, 21417, 80153]
private theorem eq20 : m16 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [32, 17082, 5550, 17125, 55676, 81627, 55643, 13688, 19523, 38761, 114679, 46068, 49219, 111232,
    33960, 50837, 5706, 76483, 76506, 234, 86114, 33787, 53198, 121745, 32516, 18760, 5651, 17433,
    153198, 274, 25442, 76521, 78138, 49679, 17465, 1027, 50388, 110201, 72337, 21567, 150081,
    159369, 52901, 183463, 49266, 924, 24322, 34738, 62684, 46772, 94640, 773, 77888, 820, 67586,
    54593, 51053, 33577, 65933, 39821, 80716, 1241, 34387, 147784, 39187, 46636, 96531, 49500,
    85860, 54643, 17387, 994, 38971, 62987, 6004, 23579, 1208, 77887, 131005, 208712, 49791,
    14703, 6028, 39281, 91576, 80697, 39391, 111252, 92480, 191934, 119793, 178516, 128455, 47366,
    137149, 9057, 46294, 62637, 134862, 55451, 76848, 14242, 134402, 1577, 1594, 72208, 30911,
    6340, 14554, 101992, 54132, 101680, 47278, 110776, 57010, 145969, 92453, 76809, 40973, 56488,
    104809, 46959, 72585, 72762, 15143, 40001, 105503, 59783, 77956, 78390, 128132, 145396, 51391,
    164865, 82556, 63537, 161163, 118896, 131268, 154410, 144513, 162299, 22185, 27333, 77158,
    25899, 13983, 92581, 42087, 15039, 40073, 105610, 17790, 76972, 9492, 77264, 52662, 47023,
    78005, 81990, 63369, 92677, 15719, 73186, 94787, 139361, 95467, 9539, 93067, 24494, 23064,
    9587, 51768, 56886, 8042, 77094, 47900, 197922, 26840, 93116, 137227, 150913, 18328, 168567,
    36602, 77494, 15974, 106045, 109367, 110873, 190711, 109418, 137640, 217699, 93206, 157590,
    219436, 151022, 112318, 114319, 198154, 174954, 9889, 183855, 219948, 151200, 206312, 95941,
    10415, 116551, 67362, 114977, 43344, 198928, 93862, 170877, 107301, 95082, 81358, 21280,
    86336, 142910, 212469, 37447, 113048, 11724, 142925, 222269, 175157, 140300, 135931, 214013,
    80080, 81083, 12323, 115453, 48900, 48912, 110272, 78227, 75875, 217271, 220677, 147524,
    193896, 212785, 16794, 157159, 78246, 77798, 84726, 200309, 117990, 108764, 118065]
private theorem eq21 : m15 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [54001, 49163, 17317, 97313, 110462, 21530, 46175, 13880, 77930, 345, 23823, 14374, 6782, 49408,
    17759, 124187, 34087, 91615, 111685, 101786, 15663, 34963, 78114, 130814, 23564, 94710, 54515,
    8240, 35222, 30014, 81734, 40707, 131825, 40732, 109228, 95803, 81327, 81338, 122171, 79387,
    82689, 42587, 3834, 207684, 144597, 175677, 185475, 89592, 119408, 59266, 157104, 76159,
    152764, 220405, 79932, 25382, 185939, 29572]
private theorem eq22 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [54001, 20, 45992, 89, 97313, 78898, 55699, 49163, 94611, 46175, 77930, 23823, 94629, 5637,
    56020, 79989, 76905, 22301, 79026, 91615, 78955, 899, 78154, 22438, 23537, 39034, 94689, 631,
    59874, 7605, 77023, 35222, 18153, 154375, 162075, 95344, 79578, 86280, 97130, 106335, 3834,
    175677, 152764, 195573, 29572, 143592]
private theorem eq23 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20, 134141, 55402, 144119, 21963, 25161, 89, 94611, 46175, 39170, 19918, 46151, 300, 97684,
    14319, 92136, 94629, 5637, 6745, 165629, 137070, 76905, 78124, 56020, 76867, 79026, 130548,
    49410, 181607, 33307, 26410, 46467, 22438, 24378, 17482, 597, 87172, 81241, 157454, 7605,
    161730, 163044, 40631, 101784, 77023, 81274, 15663, 154375, 162075, 153847, 104006, 103914,
    41590, 86280, 185004, 178639, 182625, 152764, 195573, 220405, 25382, 139236]
private theorem eq24 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [49163, 144119, 13568, 25161, 49287, 89, 139293, 14054, 13780, 17317, 25181, 329, 77930, 5637,
    38824, 130749, 72001, 39170, 31257, 947, 76867, 165629, 34087, 49408, 24182, 39375, 78955,
    49238, 5776, 67918, 130814, 76905, 161730, 163044, 76922, 101786, 15663, 111960, 77305, 14137,
    34573, 137015, 191956, 59874, 2463, 35785, 54867, 77023, 30014, 77066, 154375, 40707, 131825,
    8380, 162075, 2624, 95803, 8560, 153847, 40829, 3293, 82689, 183894, 184196, 89592, 29480,
    195573, 25382, 185939, 139236]
private theorem eq25 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [134820, 32, 5550, 13568, 25161, 17082, 55676, 89, 5706, 121745, 49287, 13688, 46097, 33960,
    32516, 50836, 81627, 114679, 46142, 25462, 76483, 38824, 329, 139293, 76506, 25472, 14054,
    49238, 72001, 33787, 39170, 5637, 50898, 31257, 110201, 86114, 76447, 34386, 128365, 72337,
    76716, 13780, 177189, 34087, 24272, 76867, 14319, 101308, 17387, 87165, 14242, 17465, 773,
    25442, 54643, 6745, 134402, 34738, 62987, 1594, 101262, 753, 49266, 150081, 1241, 113842, 947,
    49679, 1027, 38971, 6028, 72208, 50947, 80697, 2393, 47278, 85860, 15630, 77305, 25899, 62637,
    1577, 38990, 147784, 23564, 208712, 2345, 191934, 54132, 15039, 90655, 191298, 161730, 14703,
    163044, 111960, 77956, 41051, 131825, 8380, 73683, 8560, 79391, 148977, 144513, 14137, 46467,
    820, 67586, 137015, 15534, 94640, 60883, 14554, 42087, 87296, 110776, 61981, 57010, 7235,
    97909, 78955, 8240, 192187, 125662, 92453, 76905, 2463, 76922, 166383, 76947, 77228, 56488,
    104809, 119793, 178516, 128455, 40667, 77023, 77264, 32905, 30014, 15663, 52664, 26680, 47015,
    77066, 7870, 105503, 81990, 70891, 7141, 15715, 94787, 145396, 9078, 162075, 9148, 9539,
    20311, 93067, 95803, 164865, 103993, 51768, 63537, 155799, 41305, 77094, 153847, 157524,
    137227, 98316, 106111, 181775, 97114, 126283, 217494, 206312, 126386, 54279, 222788, 110935,
    16222, 151547, 4460, 198928, 93862, 142925, 194793, 149054, 220519, 94389, 123744, 178974,
    81083, 217271, 147524, 77738, 157159, 38501, 188037, 77798, 195573]
private theorem eq26 : m15 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [17125, 5776, 17961, 153198, 21530, 49219, 17337, 274, 77888, 77930, 52901, 5945, 49408, 18760,
    33577, 183059, 597, 14675, 80741, 9057, 130814, 23591, 137149, 46294, 924, 62033, 23579,
    24515, 87275, 115513, 46636, 50986, 157454, 101680, 158498, 78358, 72585, 72762, 81961, 40001,
    78005, 63369, 92677, 139361, 109104, 47900, 40829, 82689, 219436, 112318, 83841, 140300,
    38478, 78773, 84726]
private theorem eq27 : m26 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [134141, 54029, 17125, 94611, 46151, 274, 300, 5651, 53198, 49219, 121, 153198, 49410, 33577,
    39821, 6761, 6476, 96531, 94629, 18760, 14229, 994, 23579, 1208, 121725, 597, 87172, 26410,
    137149, 81305, 9057, 924, 78154, 56020, 24378, 14405, 157454, 111252, 101680, 7605, 72618,
    101784, 40001, 78005, 92677, 120100, 95729, 92867, 36094, 109304, 47900, 110873, 174114,
    112318, 197254, 184125, 175157, 23854, 193896, 220405, 84726, 200309]
private theorem eq28 : m26 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [134141, 54029, 17125, 46151, 5776, 300, 17337, 274, 49219, 121, 85761, 49410, 5945, 6761,
    183059, 23608, 597, 63, 103670, 161, 18760, 46294, 14229, 994, 22438, 23591, 67675, 150077,
    6476, 87172, 26410, 137149, 81305, 924, 56020, 24378, 24515, 120912, 121725, 157454, 111252,
    7605, 101784, 81961, 109062, 193186, 40001, 92677, 202141, 140753, 95729, 36094, 109304,
    197254, 28425, 184125, 23854, 107990]
private theorem eq29 : m26 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [5776, 63, 121, 17961, 21530, 17337, 6677, 17237, 5945, 554, 140018, 54221, 183059, 23608,
    14675, 97684, 130814, 23591, 6476, 150238, 81961, 109062, 35575, 5604, 14229, 33264, 24515,
    46636, 157454, 101680, 170735, 78358, 7381, 1828, 7397, 150502, 202475, 68835, 193186, 202141,
    35908, 60720, 95729, 36094, 161201, 47900, 137530, 40829, 112318, 28425, 83841, 182393, 23854,
    200484, 78254, 12956]
private theorem eq30 : m26 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [134820, 32, 5550, 13568, 63, 140018, 25161, 19384, 17082, 21530, 55676, 17237, 49287, 5776,
    17961, 50836, 5706, 329, 17337, 72001, 121745, 14054, 139293, 38824, 5637, 153198, 103297,
    77930, 34087, 128365, 72337, 177189, 17385, 62987, 5945, 54221, 25442, 87165, 60487, 147784,
    15534, 1594, 50947, 14182, 101262, 34023, 193422, 5604, 22031, 34738, 23591, 38971, 23564,
    183059, 753, 49266, 62637, 130814, 820, 87275, 24272, 46636, 773, 14675, 110320, 101613,
    137227, 24515, 191934, 54132, 15039, 47280, 161804, 161730, 14703, 3034, 7381, 15630, 15635,
    202475, 72762, 30014, 111960, 144484, 41051, 105882, 27443, 144808, 8560, 35556, 35575, 47900,
    150913, 40829, 14137, 134402, 60883, 2393, 20522, 8240, 192187, 76905, 2463, 78358, 76947,
    76972, 81261, 41009, 31379, 77023, 81961, 7823, 47366, 20208, 15663, 7141, 202141, 128132,
    20672, 159601, 174874, 61496, 165405, 95803, 125416, 92919, 82594, 155988, 189790, 127245,
    112318, 126283, 177415, 194390, 104093, 162084, 197285, 21859, 126386, 213677, 110935, 169501,
    4416, 4460, 198942, 93862, 136719, 28425, 11068, 116997, 188846, 11126, 142925, 152163,
    149054, 175196, 217271, 77738, 143406, 12886, 200267, 157159, 162668, 148936, 78773, 25072,
    84726, 215106]
private theorem eq31 : m15 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [49163, 13688, 50806, 78905, 13715, 6373, 33787, 114679, 111216, 119, 79135, 6783, 135085,
    78943, 19815, 14242, 14411, 92480, 78953, 114865, 20805, 2861, 68500, 17980, 25899, 5994,
    149006, 32645, 40436, 49800, 153796, 40706, 2549, 36527, 82298, 82689, 97114, 82908, 138020,
    78992, 146592, 213219, 43729, 211268, 200783, 12873, 38500, 218793, 12956]
private theorem eq32 : m31 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [17125, 13688, 76483, 274, 39170, 33787, 111216, 50898, 114679, 49408, 110201, 54643, 25234,
    24265, 85860, 31257, 25899, 1241, 14242, 1577, 208712, 163044, 77305, 77956, 148977, 144513,
    150081, 6745, 24322, 34386, 6028, 30911, 80697, 92480, 14554, 40436, 49791, 61981, 191298,
    92453, 76922, 128455, 78005, 105503, 63369, 94787, 40706, 145396, 73683, 93067, 51768, 41305,
    82689, 219436, 43729, 28815, 182393, 94389, 123758, 147524, 38501, 29480]
private theorem eq33 : m31 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [13688, 78905, 13715, 39170, 6373, 76447, 33787, 54643, 46467, 114679, 50898, 136962, 161, 554,
    6783, 25234, 110201, 6677, 85860, 121, 31257, 853, 14242, 72208, 6476, 23608, 78953, 163044,
    109062, 60720, 8693, 144513, 62408, 6745, 5994, 1577, 34386, 1283, 6028, 24265, 30911, 87296,
    2337, 92453, 168514, 76922, 77956, 94787, 40706, 73683, 93067, 51768, 161201, 41305, 77094,
    148977, 78943, 97114, 174451, 222788, 182393, 94395, 123758, 12873, 38501, 12956, 117813]
private theorem eq34 : m31 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [5532, 78905, 13688, 13715, 140033, 17350, 50898, 111216, 6373, 79135, 554, 119, 136436, 13740,
    31520, 853, 6476, 6677, 19815, 55480, 130871, 111758, 98660, 60720, 114865, 20805, 8693, 161,
    68500, 17980, 6745, 5994, 1283, 72126, 24265, 49800, 78953, 168514, 8311, 7119, 24476, 200929,
    40706, 73683, 73289, 121325, 161201, 148977, 178507, 97114, 222788, 146592, 213219, 11024,
    37569, 201810, 12873, 38500, 16837]
private theorem eq35 : m31 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 49163, 21530, 19382, 38711, 55384, 19375, 17258, 81765, 17206, 5604, 33397, 55410, 17709,
    46260, 19461, 124666, 110175, 19541, 141057, 329, 25559, 46070, 38824, 29788, 29737, 59604,
    22031, 17980, 31783, 130814, 19935, 1076, 19733, 62987, 62694, 49362, 60487, 79135, 19637,
    54530, 81788, 24358, 34023, 19815, 21978, 95479, 6401, 92308, 81904, 148477, 129880, 54213,
    115493, 95293, 76661, 80181, 80273, 54674, 23591, 54039, 195794, 52521, 14261, 92073, 103287,
    80233, 91584, 81846, 191956, 6623, 161773, 72328, 81833, 81900, 17653, 86993, 170708, 14196,
    135053, 17771, 80716, 19914, 81820, 97499, 34148, 149293, 96706, 6314, 54708, 40073, 21731,
    22499, 86766, 46922, 82009, 78311, 20556, 7418, 24420, 55542, 52602, 54132, 101697, 49800,
    178443, 8984, 131245, 7369, 124970, 114113, 72489, 92516, 82026, 161804, 7587, 20138, 191873,
    7381, 81932, 14750, 15643, 141225, 178321, 96907, 87022, 153796, 150561, 62171, 82168, 82176,
    119822, 91345, 82202, 82080, 20328, 8560, 124259, 15792, 54927, 35556, 140418, 157487, 54975,
    40800, 18291, 8859, 82096, 194295, 18340, 20986, 161236, 27316, 183528, 82505, 68184, 106045,
    78493, 128405, 29964, 202141, 144484, 35908, 82378, 73240, 7973, 111992, 122696, 66228, 3129,
    82528, 66356, 61496, 20805, 103992, 2679, 82556, 101819, 20374, 82298, 82310, 47902, 124773,
    22870, 80344, 2861, 92254, 115900, 141265, 30364, 87630, 79497, 20934, 41982, 64263, 73894,
    82473, 166594, 131607, 82489, 193426, 79578, 52874, 150708, 23124, 17923, 8236, 3014, 24133,
    119831, 9164, 79387, 175585, 73353, 41228, 101595, 15827, 2753, 87067, 53409, 51804, 206513,
    31109, 101878, 64240, 79541, 82585, 24821, 53644, 9666, 82614, 82667, 195849, 57468, 97069,
    69464, 21039, 93196, 9727, 82707, 82729, 96442, 155956, 206212, 82755, 71451, 71636, 127245,
    82798, 82803, 169230, 112367, 128285, 149716, 82889, 165842, 82908, 9908, 210523, 177415,
    181898, 184952, 222337, 120214, 189893, 127481, 42587, 174010, 178553, 110531, 178569, 190749,
    219387, 10085, 187592, 94973, 151204, 189938, 3649, 109460, 189953, 129661, 82995, 138020,
    142317, 21859, 207090, 83008, 215172, 127495, 222139, 53802, 115255, 199216, 192498, 222865,
    153415, 116487, 61657, 83027, 83084, 16154, 16181, 21168, 203122, 205668, 185117, 169479,
    216786, 121026, 174509, 172333, 43299, 16257, 10570, 169501, 91030, 213219, 4002, 83283,
    216583, 178389, 80596, 183362, 162722, 201559, 28271, 83369, 221655, 10733, 36967, 209795,
    193236, 207240, 163707, 83418, 10864, 4387, 83449, 80427, 198942, 52166, 77610, 172526,
    196538, 205645, 218571, 83517, 219814, 118383, 83545, 54329, 28624, 83596, 74675, 78566,
    143937, 83651, 83670, 83690, 83708, 11363, 85709, 185479, 37246, 80965, 75029, 215766, 58430,
    144302, 83781, 113037, 92182, 152103, 58513, 83846, 28775, 21386, 124531, 140529, 133173,
    208141, 220519, 179842, 83992, 84005, 175196, 179358, 84073, 78623, 177163, 84108, 84112,
    200050, 44718, 107694, 148256, 21417, 165611, 78643, 18503, 75520, 173090, 29093, 94506,
    198392, 129243, 107938, 110276, 110003, 84297, 84314, 80153, 16751, 84351]
private theorem eq36 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 2, 1) (1, 0, 1) c36 =
  m36 := by decide +kernel
private noncomputable def c37 : List Nat :=
  [46012, 50275, 17151, 5546, 21957, 22081, 97288, 49641, 19523, 52498, 119, 19600, 54187, 55739,
    29755, 141668, 50905, 76536, 25181, 126878, 5680, 13748, 55764, 5750, 13822, 25520, 345,
    187374, 144093, 50821, 31520, 39144, 119154, 81169, 5874, 90468, 13660, 1268, 34606, 131064,
    154619, 78164, 21626, 17350, 150238, 134283, 39758, 471, 188760, 119537, 21641, 53366, 122777,
    46683, 78915, 31681, 54806, 46360, 85830, 130926, 19903, 85875, 84969, 67918, 5829, 86138,
    167834, 198855, 19861, 19786, 86185, 124232, 14054, 25898, 22460, 49380, 87183, 19673, 86153,
    72282, 39568, 71930, 46481, 5908, 53130, 62566, 22168, 96270, 122816, 80738, 42110, 53261,
    26216, 194030, 135682, 26841, 50921, 34663, 15520, 92480, 7183, 108983, 8998, 135291, 198025,
    35768, 125488, 27405, 92849, 2549, 207831, 23041, 18186, 178488, 99105, 77433, 73032, 20905,
    20922, 47992, 52928, 86246, 80370, 6047, 34642, 61275, 87343, 20522, 7274, 20127, 114066,
    176660, 47820, 20583, 183122, 129591, 85925, 20698, 162075, 90183, 124736, 9129, 112238,
    47883, 27126, 68011, 149554, 95803, 126050, 158194, 101830, 190596, 86777, 145643, 128485,
    190698, 126154, 86224, 20963, 41480, 102401, 60105, 86260, 77501, 36321, 42067, 161899,
    149444, 64632, 197219, 69771, 174666, 104093, 191015, 222064, 132350, 123222, 10368, 22240,
    219476, 60645, 28108, 4071, 58055, 18463, 33054, 96031, 83478, 162517, 86332, 130057, 123615,
    16469, 91104, 86364, 197902, 11711, 86382, 75159, 28789, 85590, 53980, 147165, 89317, 85721,
    214069, 12302, 167487, 86442, 86465, 113213, 188793]
private theorem eq37 : m36 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 4, 3) (1, 0, 1) c37 =
  m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [17107, 17096, 23515, 140033, 5738, 23744, 31269, 22101, 130749, 86540, 130785, 1071, 34387,
    86585, 119553, 147832, 21932, 77931, 72111, 196811, 76741, 50418, 62935, 23990, 51114, 34232,
    26565, 72398, 128173, 77860, 13983, 15511, 101469, 101312, 81482, 36348, 87535, 34537, 18031,
    149844, 52919, 134430, 30171, 163069, 86630, 40732, 20770, 36055, 8042, 27287, 158066, 69693,
    88179, 116347, 214333, 205166, 173639, 217305, 43258, 194558, 212011, 169810, 58400, 182312,
    100657, 75792, 85462, 38120]
private theorem eq38 : m37 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 8, 7) (1, 0, 1) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [17096, 17082, 13568, 21567, 86540, 6819, 130749, 46636, 25431, 85968, 54556, 39375, 153198,
    77931, 130785, 25906, 91576, 147832, 22101, 59865, 34387, 23990, 101469, 119552, 79203,
    128173, 21615, 38885, 72111, 23564, 124986, 32693, 24272, 23787, 81482, 34822, 24675, 33863,
    53091, 51114, 135110, 143636, 191937, 54729, 85116, 30171, 163069, 15207, 87535, 95759, 26718,
    36055, 8042, 27287, 158066, 20436, 41619, 197842, 88179, 214333, 145544, 159137, 61707,
    211833]
private theorem eq39 : m37 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 8, 5) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [136482, 17086, 38775, 140018, 13568, 17722, 110159, 5706, 5738, 6819, 34087, 110608, 46308,
    46636, 130749, 5776, 62637, 85968, 87255, 77860, 153198, 84985, 25805, 94658, 101469, 79203,
    26565, 87122, 77930, 130836, 13983, 76741, 1283, 23564, 150077, 130871, 80690, 147832, 62112,
    54761, 144808, 49238, 25546, 62935, 177213, 52919, 23787, 56341, 130538, 20102, 8240, 41009,
    78402, 95759, 68555, 166645, 137333, 101944, 158066, 60119, 186187, 27573, 94927, 42562,
    177485, 197842, 145544, 4031, 146821, 11151, 202575, 107521, 215098]
private theorem eq40 : m37 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 8, 5) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [136482, 17082, 38775, 140018, 23515, 53189, 133, 140033, 5706, 5738, 86540, 21652, 5562, 46308,
    153198, 92324, 76741, 25805, 119553, 26565, 21932, 72111, 50418, 1283, 79203, 77860, 77931,
    95230, 5994, 13983, 62935, 150077, 124986, 51114, 76628, 86601, 95678, 72398, 47804, 36348,
    84985, 25546, 14137, 52919, 49509, 7507, 135110, 126926, 163069, 41294, 77094, 137333, 60119,
    186187, 42562, 218998, 172281, 214333, 205166, 93510, 173639, 43258, 28350, 11151, 123530,
    169810, 58400, 38120]
private theorem eq41 : m37 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 8, 7) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [17082, 50275, 13568, 21957, 38737, 19523, 49641, 110608, 21567, 54185, 110159, 345, 52498,
    97309, 77930, 25431, 13748, 187374, 141668, 144093, 76536, 25546, 14242, 22608, 21626, 85968,
    24272, 84969, 1268, 95236, 46636, 126878, 71930, 6819, 46308, 6782, 34087, 78919, 25899, 878,
    25906, 155035, 46360, 32693, 39732, 22101, 130836, 147784, 23564, 22460, 39568, 39375, 49238,
    130749, 21574, 91576, 130926, 119552, 177213, 6481, 81887, 167834, 198855, 79203, 72282,
    193422, 39391, 19999, 153198, 19665, 84998, 96724, 59620, 23787, 92480, 20522, 168503, 15591,
    26216, 137286, 53091, 22168, 56341, 87296, 7183, 20127, 14675, 85116, 98644, 121780, 47820,
    92849, 2549, 36055, 24675, 87122, 78023, 85168, 40848, 73797, 87701, 137333, 47992, 64229,
    101944, 57251, 87499, 41619, 62033, 34646, 34663, 46328, 130538, 79194, 41633, 72442, 167989,
    32762, 139352, 115752, 148052, 9129, 95759, 22798, 174874, 149554, 95803, 199822, 41801,
    190596, 186641, 92733, 86777, 63659, 124789, 135102, 26874, 150913, 9343, 40829, 73036, 85673,
    18249, 20963, 92960, 102380, 57240, 68126, 158076, 103905, 73923, 24050, 95862, 36321, 27573,
    114312, 94927, 87981, 197219, 102574, 192457, 104093, 177468, 197842, 88179, 209906, 116430,
    91870, 43158, 121047, 151400, 145544, 140157, 106777, 159137, 106839, 74044, 119390, 213549,
    74179, 86106, 85804, 188398, 222047, 93855, 93862, 43747, 222603, 83478, 146821, 178922,
    218168, 208765, 161344, 162218, 169986, 129037, 86956, 107521, 177074, 81037, 86969, 190317,
    199379, 166257, 197964, 85721, 103015, 111025, 220532, 85734, 133596, 12302, 113213, 115465,
    223083]
private theorem eq42 : m36 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 4, 1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [17096, 46012, 38774, 22081, 5651, 119, 5550, 25181, 55764, 33863, 86540, 55739, 25520, 29755,
    274, 97288, 13660, 31520, 87183, 119537, 81169, 51036, 134283, 5994, 38885, 72314, 101469,
    53366, 150204, 80738, 130785, 59865, 34606, 54595, 122777, 54556, 72549, 13869, 46481, 34387,
    15520, 39144, 154542, 471, 154619, 54659, 6791, 108983, 91615, 7274, 8998, 20583, 27405,
    139943, 20436, 21932, 14054, 164685, 25222, 110183, 51114, 135110, 143636, 54729, 135291,
    35768, 94782, 27126, 68011, 135682, 153809, 23041, 27480, 178488, 68977, 68996, 145643,
    128485, 60105, 27287, 70910, 55094, 149444, 64632, 69771, 58055, 52220, 75159, 147165]
private theorem eq43 : m42 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 8, 3) (1, 0, 1) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [136482, 17096, 52467, 13551, 17125, 119, 5504, 5550, 22551, 5651, 25181, 55764, 145335, 5795,
    274, 55981, 55739, 1577, 852, 5994, 38885, 14182, 22001, 131394, 71990, 130785, 62637, 54593,
    113729, 87183, 47198, 130776, 34387, 25805, 101469, 208712, 6791, 6657, 49744, 91615, 8240,
    54729, 191298, 36343, 41198, 139943, 191972, 22185, 80380, 71939, 34738, 25222, 54556, 1618,
    34843, 76972, 121805, 40707, 72896, 1908, 153809, 23041, 68977, 173840, 127827, 73526, 149444,
    42607, 132239, 158564, 88243, 43236, 43261, 172422, 136783, 212704, 147165, 44771, 23866]
private theorem eq44 : m42 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, 8, 1) (1, 0, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [136482, 52467, 13551, 55676, 49287, 5590, 119, 5504, 22551, 61068, 5795, 274, 5750, 55981,
    5772, 31520, 5706, 25520, 17722, 22001, 145335, 14182, 25805, 80738, 25442, 17350, 110191,
    29755, 25222, 1594, 54593, 54556, 19903, 36343, 14054, 13869, 71990, 20054, 13983, 15520,
    61076, 6645, 6791, 72377, 15039, 111726, 8240, 86798, 144808, 92919, 47965, 87039, 139943,
    191972, 140018, 71939, 5776, 130776, 5994, 34738, 26030, 60883, 47280, 14656, 76905, 34843,
    76972, 57043, 40706, 41190, 155632, 114283, 22185, 80380, 90824, 155988, 189790, 149444,
    42607, 191015, 222629, 205742, 43261, 146592, 217773, 93702, 86513]
private theorem eq45 : m42 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 8, 1) (1, 0, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [136482, 38775, 17151, 5590, 22081, 97288, 119, 5637, 5680, 131064, 5546, 50905, 5750, 55739,
    17722, 13660, 31520, 81169, 78164, 29755, 25442, 25520, 14182, 5772, 55764, 84985, 471,
    119154, 87183, 119537, 80738, 62637, 34606, 54595, 6572, 101469, 19903, 22757, 140018, 5706,
    14054, 5776, 5994, 1283, 15520, 25805, 130871, 27405, 144808, 46539, 62418, 13983, 25222,
    154619, 108983, 20102, 91680, 15039, 8998, 76905, 54761, 198025, 125488, 40706, 90183, 56804,
    27126, 68011, 68555, 27443, 23041, 166645, 35575, 145643, 20905, 102401, 60105, 149444, 69771,
    42562, 174666, 191015, 43117, 10368, 146592]
private theorem eq46 : m42 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 8, 3) (1, 0, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [52467, 17086, 136482, 13568, 140018, 5504, 19523, 55676, 22081, 49287, 54185, 119, 63, 5590,
    5546, 5706, 5795, 5637, 145739, 144, 52498, 5772, 17722, 77930, 50836, 25442, 71930, 31520,
    5750, 130776, 20054, 22001, 153198, 150027, 25520, 853, 84969, 5776, 25546, 130836, 1594,
    14182, 22608, 49254, 13748, 84985, 134402, 34087, 72126, 25805, 29755, 17350, 71939, 5994,
    13983, 25273, 14054, 71990, 55981, 130871, 60883, 110320, 6819, 145335, 34606, 1283, 25222,
    22460, 85968, 6476, 84998, 96724, 39732, 15039, 80738, 26216, 46308, 147784, 23564, 183059,
    76628, 177213, 6645, 162878, 79203, 121780, 2043, 878, 62637, 15520, 130926, 72165, 2393,
    20522, 111726, 168503, 14675, 76905, 198025, 76947, 144808, 8693, 101613, 8725, 92919, 85168,
    73036, 20905, 73487, 155632, 8778, 137333, 92960, 101944, 85199, 34381, 46636, 19673, 6703,
    14411, 8240, 14656, 111960, 40706, 195832, 20672, 114865, 95803, 41801, 134449, 92733, 143799,
    73797, 155057, 73884, 51235, 90838, 180295, 36301, 82594, 9663, 155988, 149444, 104093,
    197842, 21141, 126386, 191015, 222629, 116430, 198593, 106706, 145544, 106839, 146592, 154445,
    156314, 146648, 93702, 188398, 83478, 210741, 208765, 87142, 142925, 205095, 86956, 107521,
    86969, 37792, 220662, 18521, 133596]
private theorem eq47 : m36 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 4, 1) (1, 0, 1) c47 =
  m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [17151, 187374, 131064, 50275, 21957, 62849, 345, 13660, 97288, 78164, 126878, 5680, 1268,
    95236, 471, 39391, 81169, 5829, 54595, 6363, 77860, 94658, 19903, 78915, 86185, 15591, 85673,
    5738, 76741, 119154, 72282, 39568, 80690, 22168, 62112, 47820, 78333, 78402, 162075, 90183,
    9129, 2549, 190596, 8752, 103905, 35643, 87499, 87981, 102574, 213549, 85804, 160200, 130057,
    166257, 197964, 113213]
private theorem eq48 : m47 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 8, 3) (1, 0, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 13551, 17433, 38737, 187374, 21957, 345, 25431, 126878, 17337, 14242, 95236, 13869, 86798,
    38971, 110191, 61076, 19903, 72282, 753, 78919, 773, 193422, 92480, 36343, 191972, 72001,
    34738, 25914, 119483, 6180, 22170, 55532, 41633, 2549, 199822, 85791, 190596, 103905, 82689,
    64384, 189790, 220982, 87981, 205742, 33009, 217773, 213549, 85804, 86513, 152163]
private theorem eq49 : m47 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 8, 1) (1, 0, 1) c49 =
  m49 := by decide +kernel
private theorem sp49 : fastSparse 18 20 m49 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [134820, 32, 5532, 25161, 54029, 46036, 13551, 5562, 21957, 33730, 38737, 50898, 13673, 133,
    17337, 5829, 137015, 50947, 110191, 55480, 24272, 773, 111758, 140033, 25914, 119483, 72282,
    753, 78919, 193422, 14969, 8311, 36343, 86798, 41051, 199822, 41812, 178507, 8752, 189790,
    213549, 213571]
private theorem eq50 : m47 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 8, 1) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [5532, 5562, 17433, 33863, 17151, 54029, 46036, 187374, 131064, 345, 13660, 50285, 21957, 97288,
    62849, 133, 33730, 5680, 25898, 5829, 471, 1828, 34738, 150077, 54595, 188760, 6367, 86185,
    86798, 119066, 5738, 61076, 119154, 22168, 85871, 21750, 90183, 9116, 9129, 2549, 8672, 8752,
    15446, 2908, 2926, 103905, 35643, 220982, 85804, 160200]
private theorem eq51 : m47 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 8, 3) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [17086, 136482, 5562, 140018, 50285, 13568, 17151, 5546, 38775, 21957, 22081, 19523, 97288, 133,
    5637, 110159, 5590, 119, 54185, 33863, 17722, 5706, 13660, 13748, 52498, 5680, 345, 187374,
    29755, 49238, 5772, 5776, 5738, 84985, 5750, 62849, 34087, 22001, 50821, 131064, 1268, 34606,
    21652, 126878, 33793, 17350, 81169, 62637, 154619, 188760, 119154, 150238, 46636, 84969, 853,
    25898, 5994, 5829, 76741, 62935, 150077, 471, 130871, 13822, 6047, 46308, 1594, 130926,
    122777, 80690, 86185, 15590, 14054, 31681, 34642, 13983, 85830, 25805, 19673, 177213, 19861,
    79203, 22757, 85871, 14675, 77860, 153198, 150027, 62033, 878, 1283, 15520, 22460, 19786,
    19903, 22168, 92769, 51556, 91680, 111726, 8240, 80738, 79194, 198025, 47804, 97771, 36348,
    41009, 41131, 27405, 2549, 68555, 144808, 18190, 101613, 20905, 137333, 92960, 60119, 76628,
    39568, 7507, 7183, 108983, 20110, 124720, 15039, 20123, 168503, 126926, 73110, 85116, 47820,
    35895, 183122, 20672, 162075, 90183, 9129, 92849, 95759, 27126, 145451, 20780, 8579, 190596,
    20357, 41294, 86777, 135102, 143799, 73032, 20922, 8752, 8778, 26905, 41480, 101944, 60105,
    139425, 15948, 103905, 35643, 186187, 149444, 87981, 42562, 174664, 218998, 177485, 10024,
    137944, 10368, 93510, 145544, 60641, 154445, 207002, 4031, 85804, 160200, 102804, 11151,
    130057, 160442, 179808, 107521, 215098, 18521, 12302, 113213]
private theorem eq52 : m36 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, 4, 3) (1, 0, 1) c52 =
  m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [46012, 5532, 53189, 23515, 50905, 55739, 25663, 313, 55764, 49380, 119537, 13866, 141668,
    92324, 46360, 21626, 72398, 163069, 135682, 25181, 134283, 14137, 136909, 21645, 95678, 87343,
    26216, 119060, 9116, 2589, 59820, 2908, 2227, 21091, 130633, 3845, 10698, 185497, 124911]
private theorem eq53 : m52 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [63, 110608, 145739, 5504, 55739, 49287, 90468, 7578, 110320, 25546, 49380, 56341, 71930,
    130836, 134402, 23564, 85968, 21641, 85673, 2227, 87499, 77930, 134283, 6819, 162878, 23787,
    21712, 26216, 95803, 41801, 102244, 73487, 85212, 104093, 197842, 156314, 86106, 83478,
    202575, 185648, 86403]
private theorem eq54 : m52 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, 8, 5) (1, 0, 1) c54 =
  m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [5532, 46036, 110608, 145739, 17433, 63, 33730, 130776, 119568, 5504, 313, 7578, 110324, 21536,
    72126, 13866, 130836, 6819, 23564, 6784, 56341, 21712, 8267, 1828, 55676, 49287, 144, 77930,
    34381, 134402, 19622, 85968, 6645, 162878, 6367, 26531, 47755, 26216, 9116, 95803, 8672,
    73487, 59820, 2908, 220982, 10698, 156314, 10713, 96017, 185648]
private theorem eq55 : m52 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 8, 5) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [5532, 46036, 23515, 145739, 63, 33730, 119568, 313, 25663, 90468, 7578, 110324, 72126, 31647,
    5504, 13866, 130836, 49380, 6784, 26531, 21712, 72398, 2227, 49287, 25181, 92324, 134402,
    19622, 21641, 162878, 6363, 95678, 8267, 9116, 23071, 95803, 146094, 59820, 2908, 85212,
    142151, 10698, 61707, 10713, 96017]
private theorem eq56 : m52 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, 8, 7) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,4,3) (1,0,1) R08.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,4,1) (1,0,1) R08.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,4,1) (1,0,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,4,3) (1,0,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,2,-1) (1,0,1) R08.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,2,-1) (1,0,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 19 dirs17 dirs19 (4,0,4) (0,1,0) (1,0,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo1.R08.PosY
