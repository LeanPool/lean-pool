/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R01Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R01.PosZ
/-- Packed bitset 0 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask0 : Nat := sunMask% [
  "62af7f77ff7faaafff1fbfdf0aefffffffff57ff5f02af5f82af5g13/0fffff16af5f0faf5fcfef5f9abf5",
  "f53bf5f22afff922f3866ef54aaafbb0fff90566ff4feefdc06ff10422f10822f10g12/0f6ff4962f5f022",
  "f30ffffff1a7f102b2f10222ff6022f30666f54g12/422ff0feeffe173f1f032f10f22f10g12/1f7ff59ea",
  "fdf022f104f6f761f3ff0133f11f22ff222ff31e66f54aaef982fff90337ff3feefdf36ef102a6ff0e66f5",
  "4g14/6ff4377f5f226ff06f6f563aff10236f14226ff20a2f31ee6f54aaef980f3ff80a2ff0feefdc4e6f5",
  "42a6f30aa2f10g12/1feff41e2f5f1b3f11ffffff3aff320baf14aaaffa577f75777f559bbf991f3f95933",
  "ff1ffffdd173ff1133f11d77g15/1f7ff5173f5f733f3ffffffffb7f11333fb3ffffff222fbafe6fdc8aef",
  "da0fafd8162ff8ffffdd062f98022f9a922f98g12/1f6ffc16afdfffffffff6fdf1a3f9c032f9c2f3ffe03",
  "2f34676f54fbafbeff2f94132ff4ffefdf072f1fffffff832f14g12/0f6ffc17afdf033f944f6f561b3f1f",
  "032f54f3fff7062ff0efeffc8baff80ffff0222ffafeeffc062ff0026ff0aa2g15/0f6ff4fe2fff466ffc4",
  "fefff5e7ff4133ff1g12/667f748abfd80f3f9046fff6feffdc467f54223f1ff77f54g12/3f7ffd163fdf1",
  "33ff96f7f763a3f32ffffff333ff3f22f70fffffffaaffa0f2fd0062ff1fffffd0f2f50122f50f22f72g12",
  "/1f7ff5beafdf8bafdf4f6ff61b3f51032f50ffffff9b3f31ff7f559bff9fff7fdd9bfff1ffffdd9fbf1f9",
  "bbf91g18/9f7ff59fff5f9b3f13df7f57df7f759b3f11bb3ff7ff2fb06fef548aaf980f2f98f22ff2feeff",
  "cffffff122f94g18/0f6ff5173f5f022f104f6f561f3f14032f1f233ff28feff8eeeffe8aaf98afafbaaaa",
  "ff8feefdc9fbf99afaff88aafd8g12/8feffc9eafdf8aaf98ffefde9abff88faf98aaaffaffffffefffdc9",
  "bbf9f8fbf98cfbff8ffffdcffffdccfffdccfffdcg12/8ffffc9fbfdf8bbf9acfffde9fbfff8fbff9abfff",
  "affffff7f6f55faafbbffffff122ff1ffffff162f11566ff5922f11g12/9feffd172f5f122f115f6f7ffff",
  "fff9faf9bfffffff22ffa766fdc9bbfd91f2fd8132ff8feffdc573fddffffffb22fdcg12/1f6ffc162fdf1",
  "6ffd8df6fdf1a3fd8132fda32affa032f38fe7f548aef980ffff10a2ff0feeffc062f10a22f328aaf1g13/",
  "1f7ff5972f5f022f1fffffff1b3ff1676f76aaaffafaeffaffffffaaeffa8fefd88afff9ffffdfceefd88a",
  "efd8g18/8feffc9effdf8aefd8dfffff9fffd88befd8afeffaf63f32667f548abfb90f3f90c23ff0feffdd",
  "063f12423f11823f12g12/8f7ffc167f5f323f3f4f7f56ffffff273f32223ff2822f30e66f548aef98ff6f",
  "90932ff0ffffff8ebf9cefef5f822f14g12/8feffc966f5fe66f56cf6f569f3f10f33f11aa2ff2abafb8ef",
  "effcbbff98afafb8abafffffefdcefefdcfffffffbef98g12/afeffcbfafdfbbbf99efeffeffffffbbff9f",
  "afaffa133f31ffffff9bbf99ff7fd5133ff1ffffdd973f1df73f1g19/1f7ff5173f5f333f73df7f571b3f1",
  "1ffffff33bff7526ff4f66f5cffffff1f2f90ffffffffefdf1f2f1f122f10f22f10g12/1f6ff4162f5f566",
  "f5c5f6f5fffffff1f3f11322ff2ff3fb0ff7fd4ffffdcff3f91ff3ff0ffffdcffbfd1ff7f90ffbfd0g14/7",
  "ff4ff3fdfff3f90ffffd6g17/38aafb8f7ff558aaf980fff9002fff0feeffc262f33022f10822f30g12/0f",
  "effc16af5f026f10cfff561a7f10432f10222ff2fffffff76ff5aaafff8f2ff0f22ff2feeffc862ff2822f",
  "f0ce6ff4g14/7ff4f62fff82fff0ef6ff69f3fffffffffa2afff4f6f7f666f7f8aaf9f0f2f9f022ffffeef",
  "df062f1f026f1fa22f3g13/0f6fff3e2f5f322f1f4f6f5f1a3f1f032fff22ffff0a2f306e6f54dbff9d4f2",
  "f91ea2ff2feeffe0e2f120a6f10faaf10g12/0f6ff49e2f5f0aff10ffffff1a3f10fbbf11fa2ff2ffffff7",
  "f7ff5fbbfbb1ffff3333ff3ffffdd173fb3ffffff973g15/9ffffd173fdf173fd35f7fd79bbff9333f99ff",
  "ffff"]

/-- Packed bitset 1 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask1 : Nat := sunMask% [
  "22af7f77ff5faaafff1fbfdf02afffffffff17bf5f02af5f82af5g13/0fffff16af5f0faf5f4fef5f1abf5",
  "f13bf5f22afff122f30666f54aaafbb0fff90566ff4feefdc06ff10022f10822f10g12/0f6ff4162f5f022",
  "f10ffffff1a3f10032f10222ff2022f30666f54g12/022ff0feeffe173f1f032f10f22f10g12/1f7ff59ea",
  "fdf022f104f6f561f3ff0133f11f22ff222ff31666f54aaef982fff90337ff3feefdf366f10226ff0e66f5",
  "4g14/6ff4377f5f226ff06f6f563a7f10236f10226ff20a2f316e6f548aaf980f3ff00a2ff0feefdc4e6f5",
  "40a2f108a2f10g12/1f6ff41e2f5f1b3f11ffffff3aff320b2f10aaaffa577f75777f559bbf991f3f91133",
  "ff1ffffdd173ff1133f11d77g15/1f7ff5173f5f333f3ffffffffb3f11333f33ffffff222fbaf66fdc8aaf",
  "980f2f98122ff8ffffdd062f98022f9a922f98g12/1f6ffc162fdfffffffff6fdf1a3f98032f982f3ffa03",
  "2f34676f54fbafbeff2f94132ff4ffefdf072f1fffffff832f14g12/0f6ff4172f5f033f144f6f561b3f1f",
  "032f14f3fff7022ff0efeffc8baff80ffff0222ff2feeffc062ff0022ff0a22g15/0f6ff4f62fff466ff44",
  "f6fff5e7ff4133ff1g12/667f548abf980f3f9046fff4feffdc467f54023f1ff77f54g12/1f7ff5163f5f1",
  "33ff16f7f763a3f32ffffff333ff3f22f70fffffffaaffa0f2fd0022ff1fffffd0f2f50122f50f22f72g12",
  "/1f7ff59eafdf8bafdf4f6ff61b3f51032f50ffffff9b3f31ff7f559bbf9fff7fd59bfff1ffffdd9f3f1f9",
  "b3f11g18/9f7ff59fff5f9b3f13df7f57df7f559b3f11bb3ff3ff2f306f6f548aaf980f2f90f22ff0feeff",
  "cffffff122f10g18/0f6ff5173f5f022f104f6f561f3f10032f1f233ff28faff8eeeffe8aaf98afafba8aa",
  "ff8feefdc9fbf998faff88aaf98g12/8feffc9eafdf8aaf98ffefde9abff88faf98aaaffaffffffefffdc9",
  "bbf9f8fbf988bbff8ffffdcffffdccfffdccfffdcg12/8ffffc9fbfdf8bbf9acfffde9fbfff8fbff9abfff",
  "affffff7f6f55faafbbffffff122ff1ffffff162f11566ff5922f11g12/9feffd172f5f122f115f6f5ffff",
  "fff9faf9bfffffff22ffa766fdc9bbfd91f2fd8132ff8feffdc173fd9ffffff922fd8g12/1f6ffc162fdf1",
  "2ffd85f6fdf1a3fd8132fda322ffa032f30f67f548aaf980ffff1022ff0feefdc062f10222f32822f1g13/",
  "1f7ff5172f5f022f1fffffff1b3ff1676f76aaaffafaeff8ffffffaaeffa8fefd88afff9ffffdf8eefd88a",
  "efd8g18/8feffc9effdf8aefd8dfffff9fffd88befd8afeffaf23f32667f548abf990f3f90023ff0feffdd",
  "063f12023f11823f12g12/0f7ff4163f5f323f3f4f7f56ffffff233f32223ff2822f30e66f548aaf98ff2f",
  "90932ff0ffffff8ebf98cf6f5f822f10g12/8feffc962f5fc66f56cf6f569f3f10f33f11a22ff2abafb8ef",
  "efdcbbff98afaf98abafffffefdcefefdcfffffffbaf98g12/afeffcbfafdfbbbf99efefdeffffffbbff9b",
  "afaffa133f31ffffff9bbf99ff7fd5133ff1ffffdd173f11f33f1g19/1f7ff5173f5f333f335f7f571b3f1",
  "1ffffff333ff3122ff0766f54ffffff1f2f90ffffffffefdf1f2f1f122f10f22f10g12/1f6ff4162f5f566",
  "f545f6f5fffffff1f3f11322ff2ff3fb0ff7fd4ffffdcff3f91ff3ff0ffffdcff3f91ff3f90ff3f90g14/7",
  "ff4ff3fdfff3f90ff7fd6g17/38aafb877ff558aaf980fff9002fff0feeffc262f33022f10822f10g12/0f",
  "6ff4162f5f022f104fff561a3f10032f10222ff2fffffff76ff5aaafff8f2ff0f22ff2feeffc862ff2822f",
  "f0c66ff4g14/7ff4f62fff82fff0ef6ff69f3fffffffffa22fff4f6f7f666f5f8aaf9f0f2f9f022ffffeef",
  "df062f1f022f1fa22f3g13/0f6fff162f5f122f1f4f6f5f1a3f1f032fff22ffff0a2f306e6f549bbf990f2",
  "f912a2ff2feeffe0e2f120a2f10fa2f10g12/0f6ff41e2f5f0aff10ffffff1a3f10fb3f11fa2ff2ffffff7",
  "77fd5fbbfbb1ffff1333ff3ffffdd173f93ffffff933g15/9ffffd173fdf133f935f7fd79bbff9133f91ff",
  "ffff"]

/-- Packed bitset 2 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask2 : Nat := sunMask% [
  "g217/efffff6g60/7g17/6fffff3ffff7fffffe7fffefffffff6fffffffffeg13/efffffeg29/6fffff7ff",
  "fffffff7f6fffffffff7f6fff6f6fff6fafffeg25/eg33/bfffffff6g15/bfffff6g19/7g29/bg27/bg25/",
  "7fff7f7g10/e3ffffeg12/bg17/bg29/7g17/7fffff3ffff7ffffff7fff6fffffefeg11/bg17/affffffff",
  "feg17/6f6g15/7fefffffbfffefeg11/bg35/bg75/eeg12/bg10/eg34/3f7ffff67g15/3g11/bfffffff3g",
  "15/afbg45/bf7ffffeg23/77g11/bg35/bg87/eg47/bg23/bg11/6g23/bfbg17/bg27/bg23/bfbffffffff",
  "fbg23/afbg27/eg17/eg29/efffffag11/7g77/7g41/bg107/ag47/bg35/ag23/eg49/effffeg40/777g29",
  "/bg34/77g21/777fffb77g40/ebg27/bfefffffeg11/eg21/efag17/bg17/eg27/efefffffeg27/bg71/3f",
  "7g33/77g70/3g17/7g11/7fffff3g25/bg17/bg70/eg30/effffeeg34/6g24/effff77g10/7g29/ebg34/7",
  "g16/bfbg10/6ffff6f6g15/afbg11/eg33/3f7fffff6g11/7fff3f7fff6f6fff3ffffffe2g15/efbg17/ag",
  "27/6f6ffffeeg15/bf3g10/e6fffffffff7g11/bg47/bffffff7g10/7f7g11/7fffffffff"]

/-- Packed bitset 3 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask3 : Nat := sunMask% [
  "g223/6g100/eg17/eg65/7g17/6fffff6g89/bg83/bg48/eg89/7g76/7g17/7g204/7g100/bffffffeg208",
  "/bg23/bg11/eg23/bg47/bg23/bg35/ag29/eg17/eg29/efffffag11/7g227/bg83/bg23/eg95/77g65/7g",
  "22/77g47/eg28/bg215/3g35/77g70/3g17/7g17/3g186/7g41/7g29/eg35/7g29/6ffff7g17/ag47/3g23",
  "/3fffff6fffffbg23/eg47/eg23/bg125/"]

/-- Packed bitset 4 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask4 : Nat := sunMask% [
  "g217/efffff6g84/bg15/eg17/eg65/7g17/7fffff6fag29/eg41/eg99/bg43/bg17/bg71/bg15/7ffffff",
  "feg11/bg47/eg154/eg23/eg41/eg36/bg15/eg47/bffffffeg36/bg171/bg35/eg131/eg29/eg17/eg35/",
  "ag11/7g227/bg83/bg258/eg28/bfffffffeg35/eg65/efffffeg99/bg35/77g70/bg35/3g25/bg88/eg30",
  "/effffeg35/6g41/7g29/eg35/7g18/bg10/6ffff6feg15/afbg45/bg35/bg23/efbg45/effffffeg18/bg",
  "10/eg10/7g77/7g23/"]

/-- Packed bitset 5 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask5 : Nat := sunMask% [
  "g223/6g100/eg17/eg83/efffff6fffffeg83/bg132/eg100/6g47/eg35/7g138/eg23/eg41/6g107/eg23",
  "2/bg11/eg23/bg71/bg35/ag29/eg47/efffffag239/bg83/bg23/eg95/77g65/7g22/7g48/eg281/7g88/",
  "7g11/7fffffbg186/7g41/7g65/7g29/6ffff7g95/6g101/bg90/7g34/"]

/-- Packed bitset 6 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask6 : Nat := sunMask% [
  "g223/6g60/7g17/6g10/7g10/efffffffefffffffffeg13/efffffeg29/eg29/efffffffff6fafffeg67/6",
  "g15/bfffff7g49/bg53/7fff7f7g10/e3ffffeg12/bg17/bg47/7fffff3ffff7ffffff7fff7fffffffeg11",
  "/bg17/ag53/bfffffeg47/bg76/eg23/eg36/7ffff67g35/3g15/afbg47/7ffffeg36/bg35/bg159/bg11/",
  "eg23/bfbg17/bg51/bfbg33/afbg27/eg47/efffffag11/7g77/7g149/bg83/bg73/effffeg179/eg30/ef",
  "ffffeg33/efag17/bg17/eg29/efffffeg27/bg73/7g33/77g88/7g11/7fffff3g25/bg17/bg70/eg30/ef",
  "fffeeg34/6g24/effff7g11/7g29/eg35/7g18/bg10/6ffff6f6g17/bg11/eg35/7fffff6g11/7fffff7ff",
  "f6fffffbg23/efbg17/bg29/7g23/7g11/7g76/7g34/"]

/-- Packed bitset 7 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask7 : Nat := sunMask% [
  "g217/abffbfffffdg14/2ff9g13/3bffffeg18/7ff7feeg17/bffff7fff5ffffffe6fff7f77ff5ffffffef",
  "ffff7f7ffffefffffefffffe7g23/7ff577ffff777ff77f7fffffffff77fff77f7ff7af2ff3g18/2f2ffbf",
  "fefffefefffff6ffbg18/bfeff73f6g21/7g22/7g12/bf7ffbffffffffbffbg24/bfffff3f7fffffbg15/7",
  "f7ff7fffffff23ffffefffdffffffffbffbff7g11/bff9f23ffbfag23/7g12/7ffffbbffff77ffdff3fffb",
  "3ffff7f6ff5ffffffffafff3f3fffffefffbfafffffffffbbg16/bfeffdbfffff333g10/bffffffeffdf3f",
  "ff7efaff3eg11/effffbeffffbg14/6ff9eag16/ef6ff7feeffffffffdg14/7ff5g13/eg16/effffffeg11",
  "/abg21/bf7fff7e7fff333ffbg18/bbbffff3bff3g12/bfbfffbffff9g11/dff3ff9fbfffbg12/bf7ff5bf",
  "ffffbbbg16/77ff5ffffffbbbffbg29/dffbffffffff9g18/bffffdffffffbbbffbg17/dbg10/7fffffdg1",
  "1/bfffffbfeg34/bffffd3fffff33fff17g17/6ffff3afeffbg12/efefffafaff9ffefffffbff9ffeffdbf",
  "fffbg12/affffdfeg18/bfffffffffabeffbg11/dffffffefffffffbffbfffffdg11/deg17/effffdbffff",
  "ffbbffbg12/efffffabfffbffffff7ffff7g24/bg35/3g10/37g34/dffffffbfeffbbf6ff9fefffffffffd",
  "ffffffbg19/effdbf7g11/7g11/6fffffffffbbfffbfefff5ffffffaffffb2ffff9g13/eg22/bffff5ffff",
  "ffbg12/bg10/abfffbfeg22/effffdffffffeg10/dg18/efeffdfeg22/eg120/eaffbf6eff7g14/bffbfff",
  "fffbeffffffefffbeg16/bffffff7eg26/7ffbffbebaffbefeffdffffffffaffbg12/efeffdfffffffbfff",
  "bg12/efeffdffefffbbbff9g18/ag29/3fbff9ffffffbfbg32/d3fffff33bff3ffffffffbfffffffff77ff",
  "f7fffff7fffffdffffffbffffbg12/bg16/bg12/bg11/7ffffdg12/7ffffd3fffffff3ff3ff7ff5fffffff",
  "fbffbff3ff9fffffdffbffdff7ffbfffffbg14/7ff5ffffffffbff1g23/3aafffbg12/affffb6ffffdffef",
  "fdfeaffbfeeg21/afefff76fffffffff3g12/efeffdaeaffbffffffffefffffffffafaffbg11/deeffffff",
  "fff9feg23/eeffffffffdffffffffbg10/aafffef6g15/afafffff6fffffffffafaffffb6g21/afeffffff",
  "fff333fff7f7ffffbffff67ffff23g10/6e7ffdffffffefbffbfffffffeffffbfbffbfa7ff9g20/7ffdbff",
  "fff3bfffbfffffffbbg10/afffbg11/5g23/dg35/df7fffff7fff7g13/7fffdffffff"]

/-- Packed bitset 8 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask8 : Nat := sunMask% [
  "g217/eg42/bg47/bffff7g18/7g77/7g17/7fffffag29/efffffefffffeg29/6g142/63g17/bg17/bffffe",
  "g42/7fffffbffff7ffffff7g23/bg17/ag167/7g16/eg23/eg42/7ffff73g23/bfffffbg17/bg23/bg35/b",
  "g29/bg35/bg41/bg323/bg166/eg66/eg118/eg221/eeg28/effffffeg29/eg35/efffffeg29/eg35/eg26",
  "9/bg17/bg101/effffeafffffeg53/efffffbg40/eg54/bg10/ebfffff6g17/bg58/7bg22/7g11/e7g11/b",
  "g17/bffffeg48/bg10/eg83/7g28/"]

/-- Packed bitset 9 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask9 : Nat := sunMask% [
  "g217/bg95/7g335/2g41/2fffffag47/7g11/7g77/7g77/ag89/eg11/ag35/3g23/bfffffbg47/bg29/bg1",
  "67/eg47/bg383/eg185/eg215/eg35/eg11/eg107/bg29/bg107/bg539/3g23/3g209/7g10/"]

/-- Packed bitset 10 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask10 : Nat := sunMask% [
  "g284/7g23/bffff7g10/eg17/eg89/efbg21/afafffffeg41/6g71/bg59/7g10/63g17/bg17/bg34/7g12/",
  "7fffffbffff7ffffff7g41/eg59/eg107/7g40/eg36/7ffffe7g27/bfffffffbg15/bfbfffbg43/7g28/77",
  "g11/bg35/bg63/bg36/eg70/eg29/bfbg21/bg43/bfffffffffbg23/efffffffbg21/eg47/efffffag89/7",
  "g47/bffffffeg16/bg19/eg29/eg27/afffffeg77/affffffeg22/eg43/effffeg168/bg10/eg10/bg25/e",
  "g33/efag17/bg17/eg29/efffffeg27/ag29/bfbg75/77g106/3g25/bfffffbg11/bg70/eg30/effffeeg2",
  "9/effff6g24/eg27/afbg16/eg54/bg10/eg22/afbfffffeg59/7fffffffffefffff3g25/bg17/bg29/7g1",
  "47/"]

/-- Packed bitset 11 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask11 : Nat := sunMask% [
  "g217/bfffbg37/3g53/7fff5fffffffeg29/efffffefffffeg69/7g131/bg79/ag21/bg17/9fafffbfeg41",
  "/bg129/7g17/bfffffbg17/bfbg51/5g37/eg47/3g29/bg47/bg29/bg17/7g11/bfffbg29/dg11/9g31/bg",
  "33/7g17/bfffffbfeg47/7fff3g53/dg11/dg101/dg47/bg23/bg139/eg77/bfffbg23/9g13/eg65/eg27/",
  "dg17/dg169/efffbg23/bfffffffeg11/eg51/7fffffffbfffbg17/bg17/dfffffffbfffbg25/bfff9g53/",
  "bg49/3fff3g23/7fffff7g17/bg29/bg29/dg17/dg11/bg17/bfffffbfffffdfffffdfffffbg35/9g23/bf",
  "bfffbg23/dfffffffefffbfeg39/7g17/dg29/bg11/dg11/9g215/9g35/bg23/bg83/7g13/7fffdffffff"]

/-- Packed bitset 12 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask12 : Nat := sunMask% [
  "66g22/aeg16/26ffffeg24/6g16/bfffff7fffffb6g10/66g10/2ffffffefffffefffff7ffff66ffffeg24",
  "/7g16/3fffff6fffffb7g11/6g17/eg17/7g59/7ffffefffffeeg10/afffffbg17/eg59/aeffff6fffffeg",
  "11/2fffffag17/ag47/bfffff7fffffbg12/7g16/bg12/7g58/7g11/66fffffeg10/2g23/beg29/eg16/7f",
  "ffffefffffafffff6fffff6g41/eg35/7fffffbg17/7g17/7g23/77g40/7g30/6g23/eg41/eg35/eg22/ae",
  "g16/3g47/3g59/bg59/bg11/eg18/efffffeg10/bg30/7g16/3fffffefffffeg23/bfffffbg65/bg35/ag2",
  "9/eg47/efffffag11/7g17/bg17/7g41/7g47/bg65/bg18/7g22/eg17/a7g46/bg11/ag23/afffffaeg47/",
  "eg22/efffffbg161/eg24/7g28/aeffffeg17/bg83/afffff77g22/bg18/7g46/bg12/7g22/3g23/b6g29/",
  "7g10/7g11/7ffffff6g154/27g29/7g16/3fffff6fffffbg12/7g17/eg17/6g29/7g29/6ffff6g47/eg47/",
  "6fffffbfffffefffff6g11/6g23/2g47/3g54/7g35/7g34/"]

/-- Packed bitset 13 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask13 : Nat := sunMask% [
  "f6g101/6g10/eg41/eg47/eg18/6g100/effffffeg10/eg83/eeffff6g95/7g119/eefffffeg10/eg77/ef",
  "ffffefffff6g47/eg174/6g23/eg77/eg22/eg197/eg95/eg227/7g335/eg77/eg222/effffeg108/7g101",
  "/7g335/7g95/6ffff7g95/6g227/"]

/-- Packed bitset 14 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask14 : Nat := sunMask% [
  "f6g71/6g29/eg10/eg41/eg47/eg18/6g100/effffffeg10/bfffffbg77/aeffff6fffffeg17/ag65/bg12",
  "6/efffffeg100/6fffffeg41/eg174/eg23/eg41/eg35/eg22/bg197/eg66/7g16/bg11/eg23/bfffffbg6",
  "5/bg35/bg29/eg47/eg17/7g77/7g47/bg107/eg77/ag23/bg54/eg22/efffffbg221/eg101/ag108/7g22",
  "/7g65/7g204/7g137/eg100/eg17/6g11/7g197/"]

/-- Packed bitset 15 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask15 : Nat := sunMask% [
  "66g46/eg47/7ffffffeg10/66g10/7g12/efffff7g10/eg41/7fffffeg18/6g100/effffffeg95/effff6g",
  "17/7g77/7g18/7g88/7g11/eefffffeg100/6g47/eg174/6g23/eg77/eg220/eg323/7g413/eg222/effff",
  "eg318/eg202/7fffff6g114/effff7g95/6g29/7g126/7g70/"]

/-- Packed bitset 16 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask16 : Nat := sunMask% [
  "66g22/eeg16/77ffffeg65/6g11/7g29/eg47/eg18/6g100/effffffeg94/efffff6g17/7fffffeg90/7g1",
  "00/eefffffeg100/6fffff7g41/eg174/6g23/eg77/eg23/eg16/7g179/eg18/efffffeg70/eg227/7g77/",
  "7g155/eg77/eg30/eg70/eg227/eg101/eg371/77g46/7fffffeg215/eg17/6g83/7g125/"]

/-- Packed bitset 17 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask17 : Nat := sunMask% [
  "66ef7g13/1fbfdf0fefffffffff5fff5f47af5fa6af7g20/6bf5fffffffdfff5fdfbf5fdfbfdfbfafffbf6",
  "f3f6fef77ffffff1fff925f6ffeffefffffffff6f6f32af6f72g14/6ff6ff7f5g15/7f13afef9ag12/efef",
  "feg19/eefff37bffff77ffff66ffag14/7fffffbg11/effe7f3ff9bfbff9ffffffaeffbffeefffffffffbf",
  "ff98bffffbfeefdfbeef98aeffffeeeffeg14/effcffffdg11/defffff9afefbeafeffa2fbff3ff7f7ffff",
  "fffff3ffa2f2fffffffff6fff76afefbaff7f76g17/7ff2g19/33bfbfbg13/77ff77g12/9f3ff9fffffd1f",
  "bfff373f31g20/7ff5f73f7g17/31bfbfbbfffffff62fbafeeg11/afd8ff2fffffffdfffaf98feaf9af62f",
  "fag14/effff6afdfffffffff7fdfff7fddffafffff3fff6fff7f6f6f76ffffffff6ff65f7fffffefff4fef",
  "5fffffffef7f76g17/cffefdg17/dfdfefdfffffff773g15/5ffff17ffffbfffffd57fff15f7ff5ff3g23/",
  "3fffffffff5fffff5f7ff5dfbff9g13/eg10/3f7ff3fffffffeffff6ffff7fffffff7g18/7ffffeg28/3f3",
  "ffffe2f7ag12/9f2fdf9f6ffbffffffcfef569f2f52f6af72g14/7ff7feafdfffffffdfeffeffffffcfffd",
  "effffffffbffbg16/ddg11/dbfbf9f9fbf99g23/dg12/dfffdfdffffd9fbf99bg11/effffeg10/98fffffa",
  "fefffdffffff9ffff6g23/df7ff5g11/de5fff15ffffff2ffff2g18/bfbfbbbfbffbffffff9fbf99ffbff9",
  "bfbffbg17/dffbg13/dfdfbff9ffffffbfbffbffffffeffffeffffff9fbf99ffbff8ffffddffffdccfffdc",
  "eg22/cffffdfffffffdfffdfffffff8fbff9fffffaffffff7f7g17/2fffffffff9faf9fff6fffff6g17/ef",
  "ffffbfdfffffff7f6fffffffff9faf9g12/effeffeg12/9fbffdffffdddfbfddffffffffaffeg14/effcff",
  "afdfffffffdfffdfdfffddbfaffeffffffafffbafffff6g11/50ffff8fffffd0fffdfaeffbfaeffbg18/df",
  "fffdg13/5ffff1effffeaffffaffeffag12/9ffff98ffffbffffffeefffa8eeff8g20/effffeg10/dg10/9",
  "affffbafeg112/62ff2ffff77ffffffff6ff49f3ff9ffffff9eff9cffffffb62f76g14/effcf66f5ffffff",
  "fff6f5eg12/bffff6affffag12/bfaff8g11/defeffcffffffffeffag14/effdffag11/efffffffffbffff",
  "fafaffag22/df7f3ffbffffdfdfbf9dg26/7ffdf73f5fffffffdf7f7fffff99ffffff7fbff7f66ff6ff6f7",
  "effffff9f2f90g10/dg14/76ff2g14/6ff6f73f5fffffffdf6f5fffffff9fbf99ff2fffff3ffaff7ffefff",
  "fffff3f9fff3ff8fffffdffbfd9ff7f99fffffbg14/7fffff3fdg11/deg17/bfebfbbf7ff7g13/0ffff9fe",
  "fffdf6fff3467f5faebfbg18/df6ff5fffffffdfffdf5f7f11cfbf992f3ff3ffffffffefffffffffbfaffa",
  "ffeffafeeffdbefffa9ffff9eeeffeg20/bg11/effedfbg11/afffffffff6f6g11/2fffffafffffeg11/6g",
  "23/6g15/5f6fffff3fffefeg15/6fff7eg14/3ffaffffff3fbfbb5f7f99ffbf3ag14/7ffdff3g15/7f7f7f",
  "ffffd9fffffaffffff7ffff7ffffff3ffff33fbffbffffdd77bfb3g29/dffffdfffffff5fffdfffffffbff",
  "f99ffffff"]

/-- Packed bitset 18 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask18 : Nat := sunMask% [
  "g114/efeg17/efffffefffffffffefffffag19/eg27/efeg52/7g24/7g17/efffffbg15/eefffffeeg23/e",
  "fffffffffeg25/eg29/efffffffff6fbg17/3fff2f2g15/ag31/6g59/7g11/bfff7g66/63ffffeg12/bfff",
  "ff7g11/bffffeg29/7g30/7fff7fffff7f6g11/6fff7f7g71/eg11/bg112/eg23/eg36/7ffffeg36/2g15/",
  "bf2fffbf6g15/bg25/7ffffeg36/bg35/bfffbg59/bg11/eg24/eg10/bg59/eg23/bfbfffbfbg11/bfffff",
  "ffffbg43/bfffffffffbg53/eg47/eg17/7g77/7g31/eg15/bg43/efffffeg23/eg33/6g17/ag59/ag23/b",
  "fffffag17/ag25/effffeg22/efffffbfeg137/bg21/bg24/7eg11/eg21/eg19/ag47/efffffeg11/eg15/",
  "afeg27/7f3g41/7fffff7g51/bg97/7g11/3fffff3g11/bg29/7g40/eg40/67g29/6g22/efffffbg23/bg7",
  "3/bg35/2fffffefffffeg35/7g17/6fffffffffefeg15/6g31/bfff7g25/7fffff7g141/"]

/-- Packed bitset 19 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask19 : Nat := sunMask% [
  "g132/7feg15/efefffaffffbg14/eg29/eg52/7g48/bffbg35/dfffffffefffffeffffeeg51/dg12/bffff",
  "3g14/bffb2f2fffffffffefffffaffffbg26/6g20/bg36/bffffbffffffffbffffffffbg47/bg14/bg17/b",
  "ff9ffbg11/bff9febffbfefffbg74/efff7f7g11/eg59/eg11/3g20/97ffffbg54/7g16/dg37/effffeg36",
  "/eg28/bfbfffffbffbg12/bfbfffbffffbg12/bf3ffbfffffbg14/7g41/bffbg32/bfffbffff9g47/dffff",
  "fdbg28/bfffffbg12/bg59/6ffff7g38/bff9fffffdbffffbg38/bff9ffffffbffffbg144/bfbg45/7g47/",
  "bfbffdg11/dg26/eg29/efffffffffbffffbg17/d2ffff9ffffffbfffffaeffffaeg52/affffbfffffbg12",
  "/bffff9affffbffffffeffffbaffff9g20/effffeg21/9efffffafeg112/7bff3g18/bfbffbffffffbeg10",
  "/beg23/7eg11/eg26/bg12/bfaff9g12/effffdg11/bg20/eg11/eg15/ag29/7fbffbffffffffbg56/9fff",
  "fff7fbff7ff7ff7g12/bfaff9g29/bg14/6g17/6g14/dff3g116/bg18/6ffffdfefffffefffbe67g28/6g2",
  "1/deffffdafbffbg18/bfeffbg13/efffbbffff9eeg36/efffffbg11/ag23/bg23/6g23/eg15/7f6fffffb",
  "g41/7fffffffffbfbffbff7ff9fffffbg20/7g32/bg18/bffffbg14/bffbg42/7g16/dffffff"]

/-- Packed bitset 20 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask20 : Nat := sunMask% [
  "66g16/3fffff2g18/7ffffag24/6g28/bg11/6g11/3ffff67f6fffffefffffffffeffff7efeg20/6ff7g20",
  "/7ffeg20/eg20/eg10/7ffffffeffeg32/effeg18/effffffeg15/cffffffffefffffffffeg28/cg24/efe",
  "fffafffff6ffff7ff7g11/3ffe2f2g15/ag28/7ff7g20/7g19/7g16/bf7ffffffffdffbfffb7fffdg61/ee",
  "ffefeg15/effbg11/bffffeg29/eg24/efffffffff6fffff7f7ffeffffffff6ff67f7g21/effffeg17/cg2",
  "6/efffffffff7g17/7ffff77g25/bg23/7fffffffff7fffff7ffff7g19/eg12/7g10/eg41/eg36/7ffeg12",
  "/bf3fffff6g15/bffff7ffag20/7g71/dffffffbg28/dg30/bg11/effffeg11/eg18/bg52/7ffffffaffff",
  "eg18/bfbfffbfbg21/bfbg51/bg23/bffffdg23/dg23/dg42/7g19/eg23/eg33/7g28/efffffeg12/bg13/",
  "bg14/eg20/eg23/eg32/5ag17/aeffffag22/dg30/affffeg18/bffffdag48/eg22/efffffbg133/effcff",
  "7g21/bfeffeg17/cf76g11/7ffeg12/bffff6g35/dg14/effeg17/dffeg11/eg15/bffffeg71/dg35/7g18",
  "/bf3ff6g29/eg17/6f77g11/7g17/7g11/7g11/7fffff3ffffffffdffbffffffffdg41/eg19/eg33/dffff",
  "ff67g27/df6g16/7ffff7efffffaf7ff7g31/eeffdg11/dffeg77/2fffffefffffeg53/6fffffffffefeg1",
  "5/6g83/7g16/eg23/7ffbffffffffdffbg32/dg36/"]

/-- Packed bitset 21 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask21 : Nat := sunMask% [
  "g18/1fffff2g18/7ffffeg24/eg16/dg11/bfffffbfffff6feff7ffffff1ffffe5feg15/effff6ag22/6g2",
  "6/effeg49/7g45/eg25/eeg14/cfffffffeefffffffffeeffffeg22/cg23/defeffeffffffbfffffff7g11",
  "/3ffe2f2g15/affffefffff6g17/7ff2g44/7g12/bg10/dbfbfffbffff5g23/dg23/dg20/eg17/ag11/bff",
  "ffffffeg26/ag20/dffeg17/effeffffffff6ffe5f7fffffeg20/6g17/cffeg23/eg27/7fffff7g49/3fff",
  "ffffff7fffff5f7ffdfffffdg37/eg41/eg28/7g23/9fffffdg17/9g25/7fffffbg56/dg11/dffbfff9fff",
  "fdg23/dg18/dffffdfffffdbg11/effffeg11/eg23/6g42/dg11/6ffff6g222/7g29/bfbg35/bfffffffff",
  "7g34/eg12/9fbg11/bg35/ag15/dffffdffeffeg29/d1g17/beffffbg41/7g10/ebffffeg18/9ffffd8g17",
  "/ceg29/eg21/defffffbg124/7g11/eg24/bffff6g17/cfe6g11/effeg17/6g20/affeg11/dg17/eg17/df",
  "fag11/eg15/bffffeg38/bg29/7ffdffbg11/7g15/7ffff7ffffffff6fffffffff9f2ffcg29/eg14/7ffeg",
  "14/6g14/dff7g118/7g16/2ffffffefffdffffff46ffffag22/dfeg16/7f7ffffffffd2f7ff7ffffffffef",
  "ffffffffbg12/eeffdffffffdffffdeg25/bg15/dfbg21/6f6g11/2fffffefffffeg35/7g17/6fffffbfff",
  "ffeg15/6ffffeg24/bg10/dfffffeg47/dfffffeffffff7ffff7ffffff3g19/bg32/dg29/dffffff"]

/-- Packed bitset 22 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask22 : Nat := sunMask% [
  "8af988aafaaa8af8f89bf9999ffc988afce88af989daf888caf898aafabbbafaaa8af8888af8899bf9f9ee",
  "feee8ef888bbf99d8ffb8a99f99d33f73351f3f199f9995ff5551ff1f1ffffff11f11999f111f1f11133fb",
  "b311f311b3f3f393f13177ff55ffffff31f1111ff313a2f108abfaaa22fffab9f99ffff4f828f048a0f118",
  "f3f3fbe4f44cf0f01922f62e32f22a22f6aa33f939eefcfc20f48a21f0086fff4ee4ffc466ff6664fff5ec",
  "ffcc6fff5464ff44f4ff467cff4efffffff4ff5566ff666cff4464ff4477ff5576ff4f66fffc65ff467fff",
  "57aff7f63ff7372ff6f6ffffae2ff63e3ff7666ff7263ff62efff6262fff37aff6263ff6262ff6263fff37",
  "fff6662ff6ae3ff73f2fff66ffffff3ff2331ff0f4fff9881ff4301ff0ff9ff98f1ff008ffffff1ff0913f",
  "f2623ff2363ff2221ff111fffffffff2183ff322fffffffff98ffffaaa8ff9f89ff9998fff9b9ff9df8ff9",
  "889ff8888ff899fff89daffaaa8ff88a8ff888fffffffffddd8ff888aff88f8ffa8ae6f7ff66f6f646f6f4",
  "eefffe4ff5f444f4f4f4f5f454f4fce4f4f4c4fff56ef6f644fff444f4f457f5f5eefefc44f4fd65f5f44f",
  "f6f6c4f110eafaaef0f0f0e8f9885ff41044f44444f544f2f22aeaf26240f01166f22640f00140f00073f1",
  "1177f5f540f00871f1114ff202a6ff73aaffebf2fff3ffffff3fff7722fffbe7fff7ffffffe2fff326ff73",
  "baffeb62ff67feff7733ff7367ff6723ff6ff3ff633fff7f91f15fb3f37fd1f1fff9f9df9ff75f91f17fd9",
  "f55f93ff5ff3f15ff1f15fbbfbff91f1ff91f55f93f15ff7f55fd1f15ff5f55ffffb5f80f10022f2aa44f5",
  "f5ccfdccffffff00f840f0f50410f008f0f20f00f011aafaab19f11140f00053f111fffddd54f44c21fc0f",
  "0ff20f84f1c022f32291f1f188f9882ff63298f8cf40f10412f08880f00000f03122f22240f10088f88893",
  "f15166f4c402f00f21f0014ff646ecfdcc22f22222f2f288fbf8bff51120f260f0f11010f00891f1f1f1f0",
  "11aafaaa01f02000f00013f111f6fc4415f119ffffffaffa8aafff2233ff33f8fff08afff81fff1f40ff40",
  "00ff0010ff0880ff1000ff1122ff2240ff0100ff0213ff11g12/21ff102fff3299fdbff3ffb333fff3fbff",
  "bb5ff57511f57593f53155f5fdd5ff7533f73333f73311f53111f531ffffff77f77711f5b931f53g13/22f",
  "22a00f0f888fb880ff41900ff4980f508f0f40880f00900f03966f66e44f44c20f04fffffffe6f44c00f94",
  "821f00a1ff33b88ff002af222fcf4f4a8fd880ff43019f15f18f10018f00f88f00408f0952af2726af2230",
  "9f0069ff1117ff5552bfa2a69f0060ff202f8ff88aaffafaafffb99ff998fffb8ddffccc8ff8898ff88ccf",
  "fcc88ff99aaffba98ff88f8ff889fff9beeffcc99ff9febffaa8fffaa91f91577f77711f1f1bbfbbbdffd9",
  "911f95111f13311f11fd1f91111f1913bf33fdbf9b91ff111f3f31177f7551fff1931f1111ff31380f1402",
  "2f26200f0f0ccfdec1ff5d1ffffff88f14030f04882f040ffffff22f26211f15144f44f1ff1f16ff66600f",
  "0482ff0480ff34fe8f7f022f66228f6f0aaffc82ff650f0f640e0ff4070f648a0f64020f67562f6622ff64",
  "42afe6233f75176f644ffffff23f644aff64affffff22ff2a00fff088ff8a2fff7208ff4201ff00f2ff2ff",
  "4ff4444ff752aff2644ff4c0fff0133ff3376ff4f31ff19ffffff0fff02f4fd64b6f622d0f0f098f9889ff",
  "cb991f17190f1a0ffffff90f00090f011baf22290f04090f000d7f555fef44fd4f5fcf1f1119ff603g108/",
  "88f10022f22200f0f1aafbaa0ff41000f46002f3205ff44c88f88844f61122f22a06f00000f4805ff55566",
  "f4fc44f44d2ff0880ff206fff9ffaffeaaaffafa8ff988fffe98dffdccbffbaa9ff9998fff88cff8d9afff",
  "aa8ff8af8ff8889ff9d9effcefcff88feffcccfffa8a80fffa2afafbf0f0fafbfdfb2ff6fa08f8fa22f1fa",
  "5cf4fffff5fe00f0fba2f2fa22fffa00f0fa13f1fb66f4fe00f0fa63f8fe0ffffafff9882ffa221ff1f1ff",
  "f9990ffc100fff403ff3ff5ff0888ff8f80ff2112fff22ffffff0ff0201ff1116ffc44aff32f2ff0800ff2",
  "02f1f19133ff333ff1ff99ff9bffffff13f55f51f91111f5fbd5f55511f191f7f77711f111ffffff3bf337",
  "7ffd5d11f15931f1191ff333"]

/-- Packed bitset 23 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask23 : Nat := sunMask% [
  "8af988aafaaa8af8f89bf9998ffc988af8c88af9899af8888af898aafabbaafaaa8af8888af8899bf9f9ee",
  "feee8af888bbf9998ffb8a99f99933f33311f1f199f9995ff5551ff1f1ffffff11f11991f111f1f11133f3",
  "3311f11133f3f313f11177ff55ffffff31f1111ff313a0f108aafaaa22fffab9f99ffff4f820f04820f118",
  "f3f3fbe4f44cf0f01922f22a22f22a22f22a33f119eefcfc20f00821f0086fff4ee4ff4466ff6664fff5ec",
  "ffcc6fff5464ff44f4ff4474ff4cfffffff4ff5566ff6664ff4464ff4477ff5566ff4f64fffc65ff447fff",
  "57aff7f63ff7372ff6f6ffffae2ff6362ff7662ff7263ff62efff6262fff372ff6262ff6262ff6263ff737",
  "fff6662ff62e3ff73f2fff26ffffff3ff2331ff0f0fff9881ff4101ff0ff9ff98f1ff008ffffff1ff0113f",
  "f2223ff2323ff2221ff111fffffffff0183ff322fffffffff98ffffaaa8ff8f89ff9998fff999ff9df8ff9",
  "889ff8888ff899fff899affaaa8ff8888ff888fffffffffddd8ff888aff88f8ffa8ae6f7ff66f6f644f4f4",
  "eefffe4ff5f444f4f4f4f5f454f4fcc4f4f444fff566f6f644fff444f4f457f5f5eefcfc44f4fd65f5f44f",
  "f6f6c0f110eafaaaf0f0f0c8f9884ff41044f44444f544f2f22ae2f22240f01162f22240f00140f00053f1",
  "1177f5f540f00871f1114ff202a2ff73aaffebf2fff3ffffff2fff7322fff366fff7ffffffa2fff322ff73",
  "aaffeb22ff63f6ff7733ff7366ff6722ff6ff3ff632fff7f91f15fb3f37f91f1fff9f9df9ff55f91f15f91",
  "f15f91ff5ff1f15ff1f15fbbfbff91f1ff91f15f93f15ff7f55f91f15ff5f55ffff35f80f10022f22244f4",
  "f5ccfdccffffff00f040f0f10010f008f0f00f00f011aafaab11f11100f00013f111fffddd44f44c21f00f",
  "0ff20f80f10022f22211f1f188f9882ff63288f8cf00f10010f00880f00000f01122f22200f10088f88813",
  "f11166f44400f00f21f0014ff646ccfdcc22f22222f2f288f9f81ff51100f040f0f11010f00891f1f1f0f0",
  "11aafaaa00f00000f00013f111f6f44411f119ffffff8ffa8aafff2233ff33f0fff088fff80fff1f00ff40",
  "00ff0010ff0880ff1000ff1122ff2200ff0100ff0013ff11g12/21ff102fff3299fdbff3f73333fff3bbff",
  "bb5ff57511f57111f53155f5fdd5ff7533f73333f73311f53111f531ffffff77f77711f53931f53g13/22f",
  "22a00f0f888f9880ff41900ff4900f108f0f00880f00900f01966f66e44f44c00f00fffffff66f44c00f10",
  "821f0081ff31b88ff002af222fcf4f488f9880ff41019f15f08f10018f00f88f00008f0112af2322af2230",
  "8f0001bf1117ff5552af22a29f0000ff202f8ff88aaffafaafffb99ff998fff98ccffcc88ff8898ff88ccf",
  "fcc88ff99aaffba88ff88f8ff889fff99eeffcc99ff9fabffaa8fff8a91f11177f77711f1f1bbfbbb9ffd9",
  "911f15111f11111f11f91f11111f11133f33f99f9991ff111f3f11177f5551fff1931f1111ff31380f1402",
  "2f26200f0f0ccfdcc1ff551ffffff00f14010f04880f040ffffff22f26211f15144f44f1ff1f16ff66600f",
  "0482ff0400ff34fa0f7f022f66220f6f0a8ffc82ff650f0f64020f74030f648a0f64020f65122f6622ff64",
  "022f66233f75166f644ffffff21f6402ff642ffffff22ff2200fff088ff882fff3200ff4000ff00f2ff2ff",
  "4ff4444ff5522ff2244ff440fff0133ff3366ff4f11ff19ffffff0fff02f4f544b2f22290f0f098f9889ff",
  "c9991f15190f100ffffff90f00090f011b2f22290f00090f000d7f555f6f44fd4f5fcf1f1119ff203g108/",
  "80f10022f22200f0f1aafbaa0ff41000f04000f1005ff44c88f88800f01122f22200f00000f0005ff55566",
  "f4f444f44d2ff0000ff202fff9ffaffaaaaffafa8ff988fffc98cffdccaffbaa9ff9998fff888ff899afff",
  "aa8ff88f8ff8889ff999effccf8ff88feffcccfffa8a80fffa22f2fbf0f0faf9f9fb2ff6fa00f0fa00f1fa",
  "54f4fffff5fe00f0fb22f2fa22fffa00f0fa13f1fb66f4fe00f0fa21f0fa0ffffafff9882ff2221ff1f1ff",
  "f9990ff4100fff403ff3ff1ff0088ff0f00ff0112fff22ffffff0ff0001ff1116ff4442ff32f2ff0000ff2",
  "02f1f11133ff331ff1ff99ff99ffffff11f15f11f11111f1f9d5f55511f11177f77711f111ffffff33f333",
  "7ff55511f11931f1111ff313"]

/-- Packed bitset 24 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask24 : Nat := sunMask% [
  "g112/dg23/77fffff3g10/5bfffffbffff53g22/7bffff7g11/53fffff7fffffag23/8fffff9g17/eg29/9",
  "fffffcfffffbfffff9fffffff6ffc7g16/ccffff77fefffff6ff46g16/5dfffffffeg11/7ff7fffff4ffff",
  "ffdf7ffe6fffff7fffff7g16/eeffff3effff67ffff6effff2eg10/77g34/bfffff3g36/3g16/3bg11/7g2",
  "2/bg11/bbffffbbg115/6g17/efffefffff7fefff7f6g11/efffefffff7fffffff7g11/7fffffffffcffff",
  "fdf7fffcfffffefeff12g13/afff8ffff32g17/efaffeg14/6g23/bff99ffff11g37/afffff7fff7ffffff",
  "fbfffbffff7ffffffff6g11/3g17/7ff67fffffff3ff7g14/bg20/5ff7ff5ffbffffffff5ffffffff7g11/",
  "bg17/7g122/ceg13/affd8fffff6faffeffffffff2fffafbffbbg13/7g11/3ffd9g10/9g17/dg18/dfffff",
  "dg10/ddg40/ddffffddffffddg35/cg11/9fffff8fffffefffffag29/bg23/ag28/77g28/3bg28/7fffffb",
  "fffffbg26/effeaffff1bfeff4bg13/effabffff3g29/5g11/8afffffbfeff6eg13/effffffff7cffff7ff",
  "fff57feff6ffeffefffffd5fffffffeg14/5fffff7g11/46fffffefefffeg17/dfffffdfffffdfffffffef",
  "ffcg19/eg33/eg115/2fff2g13/efffefffff3fffffffefff3f7fffffafffeg35/efbfffbfffffafffffff",
  "bfff2g17/8g17/cfffffffbfffag25/3fff9fffffcfffffff3fff5fffffeg19/affcaffff72faff4ff7ff4",
  "g17/75fffffff6g11/bfffbffff4fffffbg12/7ffff66g17/affffb9g10/e1fffffffbfffaffff9dffffff",
  "f7g11/7ff5dffffcg11/11g115/bffd7g13/affeeffff54fafffdffff65ffffcg11/55fffffff7g14/5dff",
  "fffcffffddfffffcg29/ag11/dffffefffff99ffffaag29/bg10/9fffffeefffffag19/bfffbfffffafbff",
  "fbf7fffag11/efffffbg19/3fffbfffffffbfffbfffffeg28/d9ffff3ag16/88g10/99g22/59ffffcdg17/",
  "ag31/7fffff7fff3g16/d1g28/ddfffff9f7ffd9fffff3"]

/-- Packed bitset 25 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask25 : Nat := sunMask% [
  "g329/7g95/7g11/7g319/7g77/7g33/7g43/ag51/5g37/eg47/3g29/bg47/bg29/bg167/eg47/bfffdg167",
  "/dg211/eg227/efffdg169/7fff7g31/eg11/eg99/dfffffffbg29/bfffdg13/bfffdg37/eg47/bg33/7g3",
  "5/dg41/dg17/dg145/eg111/dg11/dg139/3g11/bg63/dg157/7fffdffffff"]

/-- Packed bitset 26 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask26 : Nat := sunMask% [
  "g221/bg29/bg53/eg11/bg10/d7g16/ceg34/dg23/7g17/eg12/7g29/7g23/7g107/7g22/bg11/bg144/eg",
  "29/eg35/eg17/effff53g22/7g23/eg38/bff9ffffff7g64/7g41/67fffffffbg17/bg29/bffffffff5g20",
  "/bg140/dg17/defffffffbffeg14/bffbbg29/bg167/bg11/efffffag29/bg23/eg28/7g29/7bg70/eefff",
  "f3fffff6g17/bg47/aeg215/eg115/7fff3g17/eg25/bfffeg35/efbfffffffffafffffffbfff3g17/eg25",
  "/bfffag43/3fff7fffffeg19/bg11/bg47/bfffbg10/bg17/77g17/eg25/bffffffff9g20/7ff5g17/1bg1",
  "33/bg11/bg27/7g187/bg47/3g11/bg44/3g17/ag11/9g23/5g83/d7g37/7ffdffffff7"]

/-- Packed bitset 27 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask27 : Nat := sunMask% [
  "g137/7g16/7bfffffbg28/7g30/bg89/bg13/7ffd7g16/dffffffffefffffeffdg38/7g17/7fff7fffff7f",
  "ffff7g40/bg47/bfffff3g36/3g16/3bg34/bg11/bbffffbbg115/7g27/7g49/7g17/7g33/bfffffbg19/a",
  "g50/13g37/eg47/3g29/3ff7g35/dff7ff7ffbg29/bg17/7g122/dg17/dbfffff7feg47/3fffbg10/9g162",
  "/bg11/bg29/bg23/bg29/7g70/bg36/bfeg75/bffff7g38/eff7ffeg32/5g17/77g49/eg173/7fff3g23/3",
  "fffffffeg11/eg59/bfffbg17/bg25/bfffbg25/bfffbg13/bg39/3g49/bfffbg10/bg12/7fffff7g17/bg",
  "29/bg28/5g17/1bg115/bffdg24/7feg99/bg23/bfffffbg133/3g11/bg62/bg35/5g66/bg53/bf7ffdbff",
  "ffff"]

/-- Packed bitset 28 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask28 : Nat := sunMask% [
  "g112/dg41/7bfffffbffffd3g22/7bg29/bg29/bg53/efffffbg13/7ffd7g16/cefffffffeffffffffeg17",
  "/5g20/7ff7g14/7ffeg12/7g16/eefffffeffff67ffffefffff2eg10/77g34/bfffff3g36/3g16/3bg11/7",
  "g22/bg11/bbg121/7g17/efffefffff7fefffffeg11/efffefffff7g19/7fffffffffefffffff7g14/5g24",
  "/ag19/effeg38/bff9bffff13g64/7g42/7fffffffbg38/dffffffffbffffffff5g20/bg140/dg17/dffff",
  "ff6feffeg12/afbffbbg28/dg168/bfffffbfffffefffffag29/bg23/ag29/7g112/6g17/bfffff3g41/ag",
  "216/eg115/3fff3g13/efffefffff3fffffffeg11/afffeg37/bfffbg13/bfff3g17/eg17/efffffffbfff",
  "ag35/efffffff3fff7fffffeg29/afbffffffffeg38/bfffbg10/bg17/7g18/efffffbg19/bffffffff9g4",
  "1/13g115/bfff7g13/efffffffff7fag27/7g71/eg16/efffffbbffffaag29/bg10/9fffffeefffffag29/",
  "ag11/ag37/3fffbfffffffbfffbfffffeg52/bg11/9g23/5g56/7fffffffffbg16/d3g35/bf7ffdbfffff3"]

/-- Packed bitset 29 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask29 : Nat := sunMask% [
  "g111/bdg10/7f7g10/dg16/bfbffff73fffbf3fffbf3fffffffffbf7ffff7bg21/3f7fff3fbg21/7fffff3",
  "fbfffbfffffbfffff7eg10/7fffff3g13/bg11/bfffffbfffffff5ffd5g16/ccffffdff7fff6f7g21/df7f",
  "feffdg14/7ff7g11/5ffcfffffdffffff7g21/73fffff77g10/bffff73ffffff7ffff3g10/7f7g16/bffff",
  "f3g24/6ffffeeffff3g17/aag11/7ffff63g16/3g11/bbffff6eg115/7f7fffffffff7f7f4fffffefff7ff",
  "f7f7f6f7fffffffffcf7f7f6fffff5fff7f6f7g11/7f7fdfffffcfdfffdf7fff6fffffefdf355g21/75ff7",
  "f7e6g15/76ffffbf7f7f3fffff3g15/7f7fdf9ff99f3fff3g10/73g22/7g36/bg11/7g22/67ffff7ffdffd",
  "ffffffff5f7fffdfffffff75g10/7fffffffff7f77g14/7fbfff5f7ffffffdffff7fffdg13/b5g110/7f7f",
  "ffffffff7f7ffffffeffff7fffffbeg10/bfaf3f7b3fffffffff3a2fffffffbfbfefff7fbf7f7fefffffff",
  "7fff7g131/dfffffdg11/ag11/afffffag11/eg11/efffffbg17/afffffeg28/7ffffff7g11/dffff7g22/",
  "7g19/dg34/eg11/6g11/affff7bg10/76ffff7g17/7g12/affff33g326/3fbf3g11/efffffefff7fffffff",
  "ffbf7fffffbfbfbf7f6fffffff7f7fff7f3fff7f7fffff7fffff7fffbfffbfffffafff3g17/7f5fbffccg2",
  "5/bf762fffff7f7f7fefff7fffbg15/cfffffff3ff46fff77eg31/bfffbfbg21/dffffaefdfffffffffdfb",
  "fffbfffffffdffb9g10/bff7ff7g12/efffffeffffbg20/bfffffffffbffff2g32/3ff33ffffeg110/9f3f",
  "5fffffff5f7fffbg11/3fff7fffbfffffffffbfffffffff7fff3fff7f3fff7f7f5fff7fdf7f7fdg15/bfff",
  "ffbg18/ccg15/bfffffbb9ffffaafffff9ffffeefffffffffbfcffffdbg10/9fffffeefffb9ef1g17/bg11",
  "/bfbfff3f3g11/7g11/bfff7g11/3f7fffffffff9fffffbg25/7g12/3g10/3fffffbag17/3g10/3fffff75",
  "g22/37ff7f7f3fffffffff7g15/7f77g12/bf7f777fffff1f7f777g15/7g12/d9f5ff5bfff777"]

/-- Packed bitset 30 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask30 : Nat := sunMask% [
  "g112/dg42/bfffffbfffff3g17/7ffff7g24/7fffffbg29/bg59/bfffffbfffffff7ffd7g16/ceg11/7f7g",
  "44/7ff7g14/cg12/7g29/7g23/7g17/7g58/3g17/eeg11/7g22/bg11/bbffffeeg115/7g21/eg11/7f7fff",
  "ffffffefffffefffff7g19/7fffffffffefdg15/efdff57g22/7g23/effffff7g25/7fffff9ff9bfffffbg",
  "83/7g22/effffffffdg17/dg218/eg11/eg14/bffbbg29/bg179/eg59/eg28/7g101/eg11/6g17/bg47/ag",
  "332/7fff3g17/eg25/bfffeg37/bfffbfffffag25/bfffeg25/bfffafffff7g37/bfffffffffeg79/bfffb",
  "g10/bg17/7g18/eg25/bg50/bbg133/bg15/7g23/7g17/7fffffff7g167/7g41/3g11/9g44/3g80/7g95/d",
  "ffdfffffff"]

/-- Packed bitset 31 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask31 : Nat := sunMask% [
  "g111/bdg10/7f7g27/bffffff77fffbf7g17/7g27/3f7fffbfbg27/bfbfffbfffffbffffffeg42/bg16/dg",
  "17/ccg11/ef7g44/7ff7g57/7g23/7g15/7f7g47/6ffffeeffff3g17/eeg11/7g22/7g11/bbg135/7f5fff",
  "ffefff7fffff7fef7fffffffffcfffff6fffff7g19/7f7fffffffefffffdg11/efdffdg23/7ffffff7g16/",
  "6ffffff7g29/df9ff99g17/bg22/7g48/7g34/dg22/7g11/7g12/7g16/bfffff7g11/7g17/bg132/eg11/e",
  "g12/afbffbg180/dfffffdg11/eg11/eg88/7g46/7g54/eg23/afffffbg34/7g17/33g342/efffffefff7g",
  "11/7g13/6g19/7f7g11/7g17/7g21/bfffcg25/bfff6fffff7g45/7feg94/bg30/efffffeg25/bg179/5f7",
  "fffbg15/7fffbg19/7g15/7f7fff7fdf7f7fdg15/bg111/9g17/bg17/3f3g39/7f7fffffffff9g44/3g10/",
  "3ffffffeg34/7g23/37g16/7g17/7g15/7g55/7ff"]

/-- Packed bitset 32 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask32 : Nat := sunMask% [
  "g112/dg12/7g29/bffff77fffff3g17/7ffff7bg23/7g109/dffdg17/ceg13/7g44/7g14/5ffeg42/7g23/",
  "7g65/7g10/3g17/bbg11/7g22/bg11/bbffff7g128/7fffffffffeg13/7fffffffffefffff6fffff7fffff",
  "ff7g11/7fffffffffefdfffff7g11/dffdg23/7fffffe7g16/6g38/9ff9bfffff3g83/7g23/7fffffffdg1",
  "1/5fffffdg29/7ff7g14/7fffff5g155/7ffffffffeg11/eg12/af3ffb7g31/7g11/7fff7g250/7g101/eg",
  "11/6g17/bg47/afffff3g342/efffffeg29/6g13/7fffff7g51/7ffffceg25/bff66g19/bg15/efffffff3",
  "ff77ffff7eg67/dg11/bfffbfffffffdffbg30/eg31/bg47/3ff33g115/dg11/5fffffbg15/7g13/bfffff",
  "ffff7fffffff7fffffffff7fffffff7g45/eg23/bffffag29/dbg10/9fffffefffffbeg19/bg17/7g41/3g",
  "11/9g44/3g17/eg59/7ffffffbg47/7fffff3g35/bfffffbfffff7"]

/-- Packed bitset 33 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask33 : Nat := sunMask% [
  "g112/dg212/dg35/7g23/7g176/efffff3g17/eg17/6g17/7g170/7g29/7g11/7g32/dg47/eg38/bff9g41",
  "/7g308/7ffffffffeg11/eg14/3g14/effffffffbg11/7g290/7g77/eg23/afffffbg11/6g41/3g392/7ff",
  "fff7g53/bffcg26/bff6ffffffff7g11/bg32/7g65/affdg23/dffbg11/bg50/bg14/2g152/dg11/5fffff",
  "bg29/bg17/7g17/7g44/dg29/ag11/eg29/9g11/9ffdg17/bg17/7g29/7g11/7g11/9g44/3g17/eg17/3g4",
  "1/7g35/7g17/7g11/7g41/7f"]

/-- Packed bitset 34 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask34 : Nat := sunMask% [
  "g18/9fff9bbffffaffffebceffabdfffafeeffbebfffbffffffffefffffeffff9ffffbefffeedfff9bbfff",
  "bfbffffe9fff9g13/9fff9b5ffff7g12/1fff3bbfff37ffff5g18/3dfff33g54/eefffff7fffff7ffffe6f",
  "ffff7g11/7fffff6fffef7ffffeffffe7g21/dff6ff67fffffffeffceffffffe6ff7ff6ff66ffff6ffffff",
  "ff7ff5ffffffffeg11/7fff77fff4fffffffefffeeffffffbfffff7fff77g10/ae2ffffebfff676fffe6bf",
  "ffaeffff667fff7g19/3fff37ffffff7fffbfbfffbg13/7fff77g10/bf9ffff3bfffffdfffbf3fff3bffff",
  "ff5g22/3dfffbbg10/3bbfffbbg16/eeg10/9bg22/aaffffbfffff9g18/ag16/dg19/7ffff6g11/e5ffff7",
  "g11/65ffffefffff6dg22/e5ffff7ffffff5g17/dfffffeeg16/7ffffae6ff77f6ff56ffffffeeff7f57ff",
  "1ffffffff6fffffefff2ffffff7fffff57ff5fffffbbg36/eefffbe7fff7fffffff6ffff77g11/6fffffef",
  "fff77fff3g17/b7fff7f9g21/dfdg11/dfff5f97fffff7ff7ff7ff5ffffffff7fffff7ffff97ffdfffffdg",
  "127/9ffffb6fff66fffffffeffbafffff2beffefffffff37fffag19/7fffffefffa97ff7fffffee5fff3ff",
  "fffff6fff66g216/9fffbg31/9fffbf5g11/bfffbg25/7g11/bfffbg13/66ff6eg12/1ffffba6ff6ba6ff1",
  "fffffffa6ff2f37ff3g14/eg10/efff4f57ff5bbfffaabfffbb9fff9befff6ffffffffefffb0ffff2bfff7",
  "f1eff02bfff2faeff263fff9ffffffffefffffffff69fff1fffffff7fff3fefffee2fff22ffff9beeffeff",
  "fffff9fff9b8ffffaffffffceffaa9fffaaffffffbfffbffffffffefffffefffabfff9befffceg10/aaaff",
  "fag113/db76ff76ffffffdefffe1ffff3ffffff9effcaffffffb6fff6g13/7fffff6ffff3ffff37fff6ef7",
  "ffdbffffff3fff6fffffff67fff6g11/afffffff7fff3effffaffffffaffff6g23/ab7fff37ffffeffffff",
  "bfffffaffffaffffff66ff6efffffffeffea6ffff2ffff7fe7ff66g10/6677ff7ffffffff7fffffffffb77",
  "fff3ffff6ff7ff7bffffff6fff73fffffff6ff7fffffff9eff9affffffbfff7g13/bfffaf97ff1ffffffff",
  "6g10/d7ff57ffff4g11/bbbfff27g108/9ffffb66g16/0ffff3a6fffb8efff35fffffaeffff57g11/6ffff",
  "f6fff3dffff76fffff57ffffeffffb2ffff7ffffffeffffeffffffbffffag12/bffffa9ffffbaffffeg23/",
  "abffffbffffffdfffffeffffefffffaffffff6g16/bfffffaefffff2ffffa5g11/3g23/1fffff6fffff5g1",
  "0/eg12/6fff6g13/2fffffafff6f3fffffffffbfffffff1fff9g19/1fff5g13/afffef2fff2fffffdb7fff",
  "f7ffffffbffffbfffffff7ff7f57ff53fffffff7ff7717ffdg19/3ffff7ffff5f77fffbbffffb3fff73"]

/-- Packed bitset 35 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask35 : Nat := sunMask% [
  "g108/dg17/dffffb5ffff7g16/3bffff77g24/dfff33g108/effffeg22/dg18/efffffffefffffefffeg37",
  "/7fff77fff5g12/eg29/e6ffffeffffffeffffeffffbeffff76g40/bfffffbg31/dffff3ffffffdfffffff",
  "ff3bg34/bg11/bbffffbbg137/e5ffff7g23/6g24/5g11/dg17/dg23/7ffffag18/eeff7g20/eg10/7ffff",
  "fdfffdfffffbbg37/eg17/7g23/effff77fffbg18/7g41/dfffdfd7fffff7ff7g20/7ffffdg160/afffff2",
  "g17/ag30/dg11/dfffbg313/7g15/bg31/dffffffeg17/effbg35/dg11/beffffffdfffdg14/effff4ffff",
  "eg18/eeg28/dfffdg18/eeffffefffffbg12/dffffbcffffbffffffcefffedffffag25/eg27/beg118/bg1",
  "3/efffe7ffff3fffffffefffefffffff6fff6g19/6g10/7fff7eg12/7g28/ag12/effffeg11/eg29/bg18/",
  "effffeg19/efffe6ffff2ffffffeg41/77fff3ffff7ffffffbffffff6ffff7g23/ag64/5g11/bbg114/dff",
  "ffbg18/4ffff3fefffffffffbdg30/6g10/eg16/beg28/ag18/dffffbeffffeg29/bg47/bfffffag12/dg3",
  "5/7g22/eg30/6g21/bg31/5fff5g19/eg46/bfffffff7g28/7ffff7ffffdffffffbfffffbffffff"]

/-- Packed bitset 36 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask36 : Nat := sunMask% [
  "g108/dfffdg19/dg17/dfff7fffff7fffff5g19/dfff7g109/efffff7g21/dg26/efffff6ff6g17/5fffff",
  "fffeg11/7g20/eg31/efffffffffefffffefffffafffff6fffff7g31/7fffbfffffbg61/5g23/dfffbg11/",
  "3g145/dg29/dg23/5g11/5g48/eg16/eeff7fffffbg41/bg85/7g23/7fffffdg23/dg11/dfffdfd7fffff7",
  "ff7fffff5ffffffff7fffff7ffffdg168/eg11/7g23/7g10/dg11/dfffbg233/bg53/bg25/7g15/bg41/ef",
  "ffff1g11/bfffff3g25/efffff5fffffffffbfffffbfffffdg14/eg20/dfffffeffeffefffffdffffffffe",
  "g14/dg17/efffffeg25/cg11/ceg29/efffffeg28/eg132/eg17/eg11/6g17/7fffff6g10/7ffffff7g10/",
  "7g41/eg11/eg30/7ffff7g42/effffeg11/e7ff6g13/7fff7ffffffff7g23/7ff7fffffffefff7g59/3fff",
  "fffff6g32/bfffffeg109/dg23/cffffffeg10/dfffffeeffff5g12/6fffff6ffffdfffffeffffff7g10/e",
  "g47/dfffffeg95/7fffffdg11/7g23/7g11/dg41/eg11/7g21/9g19/5fff5g19/6fff7g55/5fffdg19/7g2",
  "3/7fffff"]

/-- Packed bitset 37 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask37 : Nat := sunMask% [
  "g18/dfffffbg17/dg30/eg16/dfffffbfffffbfffff9g17/dfffff5g17/3fffffbg90/efffff7fffff7fff",
  "ff7g17/7fffffeg10/eg30/eg11/eg11/efffff6g58/eg11/bfffff7g17/2g11/6fffffbg53/bg35/9g11/",
  "dfffff3g53/bg143/5g65/dg41/7ffffffeg58/7g48/effffe7g11/7g17/7fffffeg28/7g29/dg11/dffff",
  "f9ffffff7g172/eg83/dg11/eg221/9g35/9g47/7g11/bg18/eg16/9ffffffeg58/dfffffbfffffbfffff9",
  "g18/effff1g17/bfffffbg41/7g11/bg12/eg10/dfffff8g11/ceffff9g30/eg28/ag119/76g10/deg16/9",
  "g11/b7g23/eg10/7g17/7g11/eg29/eg77/67g11/effff6g11/eg30/7g34/eg12/6g10/deg28/bg18/7g15",
  "5/7g16/0ffffffefffffeffff5fffffbg18/7fffffeg10/eg17/2g41/bfffff9g47/dg23/6g35/5g41/6ff",
  "fffdg23/6g17/eg11/3g65/ag11/7g30/7g58/bg11/"]

/-- Packed bitset 38 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask38 : Nat := sunMask% [
  "g108/9fffdg13/dfffffdg17/bg35/dg113/eg27/dg25/e6fffff6ff7g26/eg11/7g16/eg11/bg23/ag11/",
  "6fffffbfffbg47/bfbfffbg49/3g35/dfffbg11/3g145/dg17/5g35/5g11/dg48/6fffff6ff7g11/7g47/b",
  "g43/eg41/7g23/7fff7g50/7g23/7g142/bg18/eg10/beg46/9g11/dfffbfffffffeg221/bfffbg79/7g15",
  "/bg38/efffff7ff5fffffffb7ffbg31/efffff57ffffbfffbfbfffbg20/eg26/bfffffbg14/eg14/9g11/b",
  "g11/bfffff9g13/dfffffbg11/dfffff9fffbg31/bfff9g17/bfbg131/deg16/deg11/7g23/6ffff7fffff",
  "7g17/7g41/eg42/7ffff7g42/effffeg27/7g14/7g11/7g11/7ff7fffffffefff7g31/bg17/bfffbg14/6g",
  "32/bg115/9g23/8fffffa6ffffeeffff5fffffbg18/6fffff6ffffdfffff6ffffff7g10/2g83/bg11/dg59",
  "/5g35/5fffff7fffffdg41/ag11/7g41/1fff5g19/2fff3fffffdg47/7g25/3g17/bfffffffff7f"]

/-- Packed bitset 39 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask39 : Nat := sunMask% [
  "g108/99f9dfffffffdfffffffffdfdffddg13/bff9ffdbf9ffffffffbbfbfffdffdffbfbff9bg31/dfffff",
  "fffeg17/7ff7ffeffffffff7ffeff5ffffffff7ff7ff7ff7ff6ff7fffffdffeffdff6fffff6ff5ffffffff",
  "fdg10/75g16/77fffff7g17/7ffff77g10/7ffffff7g16/75g22/6fffffffffafafff3fffffeffff76f3ff",
  "72ffff7ff2fffffafff2fffff6feff7ff7fff7fffffff6fffff3ff7ff2fff6g29/3g13/3fffbfffffff5ff",
  "fff7fff7f7fff7f7fffff5fff3g11/3f7g131/4ff7ffffffffcff5ff6ff7fffffdff7ff5fffff5ffcfffff",
  "eff7ff7fffff7ff7ff5ff5ffffffff4fffff6g14/bg23/73ff7f7eff7f76fffffffeff3ffe3fffff7ffffe",
  "ff36ffffffff3ff3fffffffebffaff7f3g38/7g23/7g11/6fff6fffffff7fff7fffffff6fff6fffffff7ff",
  "f7ff9g11/5f5fff9fffffff7fffbfbfffdfdfffffffff3fffff3fffffbfffffbf3fff5f7g11/5fff5fffff",
  "5f5fffffbg113/dffffffffd5f5ffb9ffafaff77fbffbef45f56f3ff3afe5f5ff47ffffaffbef61f1efc9f",
  "bff9ff57f6ff5ff63ffaf65f5fffff76g217/bg11/77fffffbffbffffdff33f7fffffdff7ff5fff5ffff33",
  "ffff3fff3fffffff71g10/77f7ff71ffbffffdg30/afffffff2fffeffff55ffff72f9ff1ffafffff6ff76f",
  "fff54feffbffffffffeff5ff4fffffaff3ff1ff33ff9g11/dfffffdffffffffbffbfffffdffdfffffaff9f",
  "ffffbfffffbfffffbffeffdffffffffbffffffffbffaffbffffffff8ffbffdg13/b9ff9f9fffbfffffffdd",
  "ffdfbfffbfddffffbfffffbfffbffdffdfffffff9fff9fffffffd9ff9ffbffff9fffbg121/ddfdffddffff",
  "dff5ffffffffddfdff7ff5ffd7f7g14/77f5ff55ffff7ff7ff7ff7fff5ffff7ff7ff5g20/7ffffffcffff7",
  "5fffffffedffeffff76fe1f7ffffffff67f76f7ff75f6bfffff3f75f77g10/63f7fffff77g20/9ffefefff",
  "7f7bffff75ff6fffff6fffffff67ffff7bffef65ffffeffffff3g10/75ff7fffffffefff7g29/bff3g17/3",
  "fffff3ffffffff2ff3g23/7fffff3g118/9df9ffffffff45f5ffbbffffaff7ff23f7ffefffff7ff7ff89f9",
  "ff47ffff2ff3ff67f5ffc3f7ffdffdff67f5fff5ffff2ff1ff2ff3fffffbg18/9fffff9g16/bff8fffffcf",
  "ffffeg11/cffbffffffdfffffffcfff9g10/b9ffdg11/7f5fffbg10/3bfbffffffff7ff5g14/bffbff33g1",
  "0/53f5fffff5ffd9ffff73ffff7fffffffffdfffffffdffdffffffffafff3g10/7fffffdfffff9ffffffff",
  "afff2fffffffcff7ff9ff53fefffffefffffbffdffaff36fffffdfffffff7fffff9g26/dffdffdff1fffff",
  "ffff7f3fff5fffffff3ffffffffdffffff7f3ffdff3fff7f"]

/-- Packed bitset 40 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask40 : Nat := sunMask% [
  "g108/dfffdg17/dfdfffdg49/dg65/eg29/7g17/efffff7g48/7fffff7g41/7g17/7g32/efefff3fffffef",
  "ffff6g121/7g11/7g15/bg11/3g175/dg11/7g11/5g11/5g45/7ff7ffeg13/efffffeg11/eg24/bffbg67/",
  "7g11/6g11/7fff7g19/7fff7ffbg11/7fffffbg29/3g23/7g23/7g140/eg11/eg38/bg334/7fffff7g51/e",
  "fffff5g13/eg35/5g15/bg391/77fffff7ffff7fffff7ffffff7g10/7g41/eg11/ebg23/bg10/7g12/3g34",
  "/efff7ffbffff77ff6g13/6g11/6g12/bg11/7ff7g11/7g29/bg20/bg47/3g118/dg11/77fffffbffffeff",
  "ffff3ffffeg11/ebffff4g11/67fffff3ffffdfffff6ffffff7g10/eg53/eg45/9g11/bg67/7g11/5g11/d",
  "g41/efff3g49/dfff7g23/7g55/5g11/7g11/7g23/7fff7f"]

/-- Packed bitset 41 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask41 : Nat := sunMask% [
  "g108/9fffdg17/dg26/bg28/dg65/eg23/7fffff7g17/eg24/dg77/7g40/efffffffffefffff3fffffeg19",
  "/efffffefff2fffff6g31/afff7g229/7g53/7g11/5g11/dg51/eg13/eg17/efffeg20/bffbg67/7g11/6f",
  "ff6g31/7fff7g230/7ffffffffefefffffffffeg14/7g10/afffefe7ffeffbg250/bg11/7g41/7fffffbg2",
  "3/7g45/eg11/eg11/eg13/6fff6g37/5g395/77fffff7ffff7fffff7g17/7g54/bg10/67ffffffff7g35/7",
  "g29/7fffffff77ffffffffeg13/7bffef6g24/dg14/7g50/bg14/2g151/9dg10/65ffffbbffffeg23/ebff",
  "ff7fffff2ffffff7fffff3ffffdfffff6ffffffdg10/ag27/dg25/afffffefffffeg21/dg11/9g11/9ffdg",
  "17/bg40/bfffff37g10/57g10/d9g10/7g29/efff3g35/bg13/dg27/7g19/bg35/7g11/7g11/7g29/"]

/-- Packed bitset 42 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask42 : Nat := sunMask% [
  "g108/9fffdg17/dfdfffdg13/bg17/bg17/dg59/7fffffeg23/7g23/eg35/7g107/7fffffffffafafff3ff",
  "fffefffffefbfffag13/afff2g31/bg239/5g11/dfffff6g11/7g11/dfffffeg17/5g11/5g71/eg39/bg43",
  "/7g71/7fff7g229/dfffffffffag13/cfffefffffag31/dg15/bg11/eg217/bg11/7fffffffffbfffffff3",
  "g23/bfffff3fff3g19/7g45/eg11/efffff5g13/bfffff6fff6g19/efffff5fffffbfffffbfffbg41/dfff",
  "ffag47/bg11/afffffdg13/bfff9g13/dfffffbfffbfffffffbfffffbfffbg17/dfffffffdfff9fffffffb",
  "fffbg121/dfffffdg17/dg41/7fffff7g17/7g41/eg47/7g11/eg33/efffff7f7fffff7fff7g13/efffff7",
  "fffeg25/7fff7fffffffefff7g29/bg35/2g151/9g11/dg11/afffffafffffeg11/bfffffcfffffeg17/df",
  "ffffeg45/bg25/bg11/eg33/9g11/bg43/7g17/bg17/5g11/dg41/afff3g31/afffag13/dfff7g19/afff6",
  "fffffdfffffff7fffffbg35/bg23/7g17/bg11/"]

/-- Packed bitset 43 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask43 : Nat := sunMask% [
  "g108/9ff9dg17/dg28/9g26/dg41/eg23/eg14/7g20/6ff7ffffffffeg35/7g59/7g47/6fffffffffafeff",
  "fbfffffefffffefffffefffffff2fffffafffffffffefeg17/eg11/2g233/4g14/7fffff7g11/dfffff5ff",
  "efffffeff7ff7fffff7ff7ff5g11/cg83/eg23/eg71/7g11/6fffeg23/efffffff7g32/7fffffbg41/7g11",
  "/5g150/afeg11/efffeg13/eg11/efffffeg11/eg21/eg217/bg11/7g20/7g20/bfffffbg11/7g11/7ff7g",
  "54/efffffdfffffeg13/6g11/eg14/dg389/dg89/7g23/7g11/7ff7fffff6g71/7fffffffffeg13/7fffff",
  "6fffffeg63/bg298/bg24/bg19/9fffffefffffeg11/cffbg14/efff9g11/bg46/dg14/bfffff7g11/5fff",
  "fffff7ffdg11/7fffffffffdg19/efffbg16/dfffff9ffffffffag11/eff7ffdfffffeg17/bfffeg19/9g3",
  "5/3g11/7g11/7ffffffffdg20/"]

/-- Packed bitset 44 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask44 : Nat := sunMask% [
  "64fef5eefeffffffff14faf504faf5aefaffffffff05fff78ffbfd55fff50ffaf586faf50g11/44fff5acf",
  "afd95fafd3ffaf7941cf4662af7ffffff1408f42408f40608fff73bf7a62ff60f09ff55ddf5040cf496faf",
  "40f2ff6ffffff446ff44d08f48508feg12/662efefffffffe2afe44f8fc262afef73bff266fff0f09fc151",
  "bfd8c9ffc86fbfccfbffeffffffcccffcffffffc54cfc6f6efe060ff47f3ff7ffffff55fff4040ff6060ff",
  "4f73ff7445ff40f0fff1d1ff5263ff6f7fff40f2ff6g12/8c8ffca72ffe2ffff70c2cf46e2af6ffffff1c2",
  "8f4ffffff0ef8f4fffbf78c2ff4ff29f4fd7df50c29fc8efbf50f3ff6fffffffcefff0c2af48df8fc2f6af",
  "6445df4f73bf6ffffff9419f40459f40619f4ffbbff861ff40f1bf5155bf7ffffff86fbf58f3ff6ffffff4",
  "f7ffc0c39f48539fcfffbf6aeaefeeeaafeffffffbefffe8c88fc8e8ffcffbbff9c8ffc8fa9fc9d99fdecf",
  "cfc8efafc8faffeg12/cccdfcfd88feffffff058cf4772af6ffffff5508f4450cf6272af6f73bf7050ff40",
  "f1ffc5519f78d88fc87faf48f2ff7ffffff555ff50d28f5c54cffffffff448cff762af6ffffff762af6450",
  "ff6c608f7f7fbf7cccffe4f09ff5519f7440ff6cefafeff2ff6ffffff444ff64c28f6c508ff6f6af6040cf",
  "4662af6fffffff408f40c08f48ef8fcf77ff7240ff4g12/0408f497fbf58faffefffffff44ff48c88fc8f0",
  "ffc2f6ef60c1cf4f72afeffffff15f8f5544cf40608f4f73ff7050ff40f8fff1519f704f8f49efaf48faff",
  "effffff555ff56e6ef68d8ffcfffffff45ff4e63bf6ffffffd43bf4ffffffaebbfcf73bff8c1ff48f1bf49",
  "d9bfd861bff86fbf48f3ff6ffffffc45ff58c5bf4851bfcbffbf6ffffffefaaf6ffffff9488f4a6aff6868",
  "8f4ffffff848ff4fffffff5ddf58488f48efaf49fbff7g12/9fd9f5ffffffaffef6ffffff7f3bffffffff3",
  "f3bff3f3bffff3bffff3bff3f1ffd1f19fd9df9fd1d59fd9ffbfd1f3fffffffff5d5fff1f9ffd9ffffd3f7",
  "bff1f1ff7777ff7ffffff151bf55f1ff59f99fdf73bf7551ff55f5df51519f51519f597fbf51f3ff7fffff",
  "f555ff51f19f5951ffdff7bf7ff0df46f2af7g12/8429f4fffffff73ff7f44ff40f19f41519f50408f48ef",
  "afc0faff6ffffff4c4ffc0cf8f48f28fc2f6af69d8cfcffaafeg12/9d89fd9ff8fdffbbff9d8fffffbbfe9",
  "df9ff9dc8fc9ffaff9faffeffffffddeffc9d88fcbfaefebfeafef40ef4g13/44ef4840af40f0af4ffbfff",
  "068ff40f0bf4f55ff51dfbf5d7fbf58faffeg12/0c0af48d8afc2f6ff6151df5feaaffffffff140cf40408",
  "f446ccf4f73ff7040fff0f09ff1519f50408f686faf50f3ff7ffffff444ff42c08f48508fe3f6affff0dfc",
  "ff2bfeffffffff0bfdff09feff8bfdff3bffff0ffcff89fcff3bffff09fcfffbfcff2ffeffffffffcg17/6",
  "bffa42ff6f63af6fffffff408f48408f48ff8f4fffbf7ffffff8f09f4ffffffa63af686faf48f2ff6fffff",
  "fc44ff48f88fcffffffaffaf68c8cfcg19/ef8fc9eb8fcffbbff8c8ffcffabfe9d99fdcccefc8efafc8faf",
  "feffffffcceffdffffff8d88fcbfeafe5d1df57f3ff7fffffffd19f7ffffff7f3bf7ff3bf75dfff55f1df5",
  "dd19ffdd99fddffbf55f3ff7ffffff5f5ff5ddf9ffffffff7f7ff7140cf4762af6ffffff1428f47ffaf717",
  "39fdffffff9c0ff4ff09f61519f7766af696faf61f3ff7ffffff554ff4fc88fc9f08fc3f6af6f64cfc662a",
  "feffffff1448fc2488fc0648fcf7bbff340ffc0f09fc159dfdc4fcfc86fafe1f3ffeffffff444ffc4e4cfc",
  "ffffff2f6afef55ff7g18/151bf7371bf7fffbff159fff1f1bf7555ff7151bf797fbff1f3ff7ffffff5f5f",
  "f71d1bf79f1bffbg11/efaffeffffff9efffcffffff8ecdfcffbbffcccffc8fcffffdddfd8ecbfc8efbfc9",
  "fbg15/cc99fc9d9ffdafebfe050cf4672af6fffffff508f50508f60748f4f77ff7754ff42f89f4bdb9ff05",
  "08ff97faf40f2ff6fffffff54ff4fd88fd8508fcffffff2ffef666fef6ffffff54fcf404f8f606f8f4f7fb",
  "f704fff40ff9f415f9f5c4f8f4c7faf40ffff6ffffff44ffff0cfff485f8fc2ffaf6fffffffeaff6ffffff",
  "372ff6140ff4164ff4f73ff7f44ff41f0ff455fff5140ffff6fff4ff2ffeffffff54fff5ffffff9ffffc7f",
  "6ff6"]

/-- Packed bitset 45 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask45 : Nat := sunMask% [
  "44fef5eefaffffffff14faf504faf58efafdf7ffff05fff58ffbfd55fff50ffaf586faf50ffff7ffffff44",
  "fff58cfafd95fafd3ffaf7041cf4662af7ffffff1408f40408f40608fff73bf7262ff60f09ff555df50408",
  "f496faf40f2ff6ffffff444ff40d08f48508fcg12/662afefffffff62afe04f8fc262afef73bff262fff0f",
  "09fc1519fd8c9ffc86fbfc8fbffeffffffcccffcffffffc54cfc6f6efe040ff4773ff7ffffff55fff4040f",
  "f4060ff4f73ff7445ff40f0fff151ff5263ff6f7fff40f2ff6g12/8c8ffca72ffe2ffff70c2cf46e2af6ff",
  "ffff1c28f4ffffff0ef8f4fffbf70c2ff4ff29f4fd7df50c29f48efbf50f3ff6fffffffcefff0c28f48df8",
  "fc2f6af6445df4f73bf6ffffff1419f40419f40619f4ffbbff041ff40f19f51519f5ffffff86fbf50f3ff6",
  "ffffff4f5ff40c19f48519fcfffbf6aeaefeeeaafeffffffbefffe8c88fc8e8ffcffbbff8c8ffc8f89fc9d",
  "99fdccfcfc8efafc8faffeg12/cccdfcfd88fcffffff050cf4672af6ffffff1508f40508f4272af6f73bf7",
  "050ff40f1ff41519f58d88fc87faf40f2ff7ffffff555ff50d08f5c54cffffffff440cff662af6ffffff76",
  "2af6450ff64608f7f7fbf7cccffe4f09ff5519f7440ff6cefafeff2ff6ffffff444ff64c08f6c508ff6f6a",
  "f6040cf4662af6fffffff408f40408f48ef8fcf77ff7040ff4g12/0408f497fbf58faffefffffff44ff48c",
  "88fc8f0ffc2f6af6041cf4f72af6ffffff15f8f5444cf40608f4f73bf7050ff40f0fff1519f504f8f496fa",
  "f48faffeffffff555ff56e6ef6850ffcfffffff45ff4e63bf6ffffff941bf4ffffff8e9bfcf73bff841ff4",
  "8f1bf49d9bfd841bff86fbf48f3ff6ffffffc45ff58c1bf4851bfcbffbf6ffffffefaaf6ffffff9488f4a6",
  "aff68688f4ffffff848ff4fffffff5ddf58488f486faf49fbff7g12/9f99f5ffffffaffaf6ffffff7f3bff",
  "ffffff3f3bff3f3bffff3bffff3bff1d1ffd1f19fd1df9fd1d19fd9ffbfd1f3fffffffff5d5fff1f1ffd9f",
  "fffd3f7bff1f1ff5777ff7ffffff1519f51f1ff59f99fdf73bf7151ff55f5df51519f51519f597fbf51f3f",
  "f7ffffff555ff51f19f5951ffdff7bf7ff0df46f2af7g12/0409f4fffffff73ff7f40ff40f19f41519f504",
  "08f48efafc0f2ff6ffffff444ff40cf8f48f08fc2f6af69d8cfcffaafeg12/9d89fd9ff8fdffbbff9d8fff",
  "ffbbfe9df9fd9d88fc9ffaff9faffeffffffddcffc9d88fcbfaafebfeafef40ef4g13/44ef4040af40f0af",
  "4ffbfff040ff40f0bf4f55ff515fbf597fbf58faffeg12/0c0af48d8afc2f6ff6151df5eeaaffffffff140",
  "8f40408f4464cf4f73ff7040fff0f09ff1519f50408f486faf50f3ff7ffffff444ff40c08f48508fc3f6af",
  "fff0dfcff2bfeffffffff09fdff09fcff09fdff3bffff0ffcff09fcff3bffff09fcfffbfcff2ffefffffff",
  "fcg17/6bff840ff4e63af6fffffff408f48408f48ff8f4fffbf7ffffff8f09f4ffffffa63af686faf48f2f",
  "f6ffffffc44ff48f88fcffffffaffaf68c8cfcg19/cf8fc8e98fcffbbff8c8ffcffabfe9d99fdccccfc8ef",
  "afc8faffeffffffcccffdffffff8d88fcbfeafe5d1df57f3bf7fffffffd19f5ffffff7f3bf7ff3bf75dfff",
  "55f19f55d19ffdd99fddffbf55f3ff7ffffff5f5ff5dd99ffffffff7f7bf7140cf4762af6ffffff1408f43",
  "ffaf71719f5ffffff140ff4ff09f41519f5362af696faf41f3ff7ffffff554ff4fc88fc9f08fc3f6af6f44",
  "cfc662afeffffff1408fc0408fc0608fcf73bff040ffc0f09fc1519fd44fcfc86fafc1f3ffeffffff444ff",
  "c4c4cfcffffff2f6afef51ff7g18/151bf7171bf7ffbbff151fff1f1bf7555ff7151bf797fbf71f3ff7fff",
  "fff5f5ff71d1bf79f1bffbg11/efabfeffffff9cfffcffffff8e89fcffbbffcccffc8f8ffffdddfd8c89fc",
  "8efbfc9fbg15/8c99fc9d9ffdafebfe050cf4672af6fffffff508f50508f40708f4f77ff7454ff40f09f49",
  "d99fd0508ff97faf40f2ff6fffffff54ff4fd88fd8508fcffffff2ffef666faf6ffffff54fcf404f8f406f",
  "8f4f7fbf704fff40ff9f415f9f504f8f487faf40ffff6ffffff44ffff0cfff485f8fc2ffaf6fffffff62ff",
  "6ffffff372ff6140ff4160ff4f73ff7f44ff41f0ff455fff5140ffff6fff4ff2ff6ffffff54fff5ffffff9",
  "ffffc7f6ff6"]

/-- Packed bitset 46 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask46 : Nat := sunMask% [
  "66g16/7fffff46g16/57g23/6g16/d6ffffefffffdg17/66g10/7fffff66fffffefffff7fffff7ffff4g18",
  "/eg16/deffff6fffffcg18/6g29/7g29/7g40/eg23/eeg22/eg53/efffff6fffff6g11/7g77/dfffffefff",
  "ff66fffff7g16/d7g22/4g18/7g16/5fffff7fffffeg18/eg23/eg10/dg47/eg17/6fffff7g17/5g17/5ff",
  "fff4g35/dfffffefffffdg11/7fffff77g16/7g17/dfffff5g35/57g29/6g17/eg17/7g41/eg23/eg22/5e",
  "g16/7g41/5g11/dg53/dg53/dg17/eg17/eg17/dg59/eg23/7g29/5g35/5fffff7g59/dfffffdg47/dg17/",
  "7g17/dg12/7fffff7g23/eg16/7fffff7fffffcg35/dg59/dg24/7g22/cg17/57g52/cg35/4eg41/eg16/d",
  "fffff6fffffcg143/d6g22/cg18/eg17/6ffffeg11/efffffeeg23/eg16/dg42/eg10/dg11/7g47/dg35/5",
  "g41/7g48/eg16/57g172/57ffff5g18/7g16/dfffff7g48/eg35/eg40/7fffff6g17/4g23/6g47/cg11/6g",
  "17/7g65/dfffff6g24/eg17/6g17/7g23/eg17/6g22/"]

/-- Packed bitset 47 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask47 : Nat := sunMask% [
  "66g16/7g66/7ffffeg23/66g10/7g12/efffff7g10/eg41/7fffffeg18/6g29/7g178/6g17/7g89/77ffff",
  "f7g107/eg82/eg17/6g47/eg41/eg17/7ffffff7g77/7g29/6g322/eg323/7g210/7g196/6fffffeg204/7",
  "g130/7g192/7g220/7g48/eg124/eg59/eg89/6g102/7g22/"]

/-- Packed bitset 48 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask48 : Nat := sunMask% [
  "66g16/7fffffeeg16/77g70/6g11/7g29/eg41/7g24/6g29/7g178/6fffffeg11/7g89/77fffff7g107/eg",
  "100/6g41/7fffffeg59/7ffffff7g76/7g30/6g142/7g41/7g137/eg95/eg227/7g30/7fffff7g40/7g132",
  "/7g22/eg18/7g88/eeg64/7fffffeg335/7g83/7g282/7g46/7g131/6g89/eg101/7g125/"]

/-- Packed bitset 49 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask49 : Nat := sunMask% [
  "f6g83/6g28/7g11/7g71/7g24/6g29/7g178/6g17/7g89/77fffff7g40/7g35/7fffff7g125/6g89/eg17/",
  "7ffffff7g40/7g35/77g29/6g322/eg323/7g77/7g132/7g40/7g390/eg83/eg22/7g192/7g178/7g41/7g",
  "233/eg89/6g24/eg77/6g22/"]

/-- Packed bitset 50 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask50 : Nat := sunMask% [
  "f6g65/6g17/7g28/7g11/7g71/7g24/7g29/7g29/7g148/6fffff7g11/7g90/7fffff7g208/6fffff7g35/",
  "5g53/dg11/7ffffff7g34/dfffffdg35/57g29/6g142/7g41/5g65/dg71/eg95/eg23/7g29/dg41/7g59/d",
  "fffffdg47/dg17/7g60/eg16/7g11/dg120/7g40/dg132/eg196/eg53/eg90/eg22/7g83/5g287/dg18/7g",
  "16/dfffff7g131/6g41/eg149/7g102/7g22/"]

/-- Packed bitset 51 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask51 : Nat := sunMask% [
  "66fef7g12/56fef52efaf5affaffffffff0ffff78ffbfdg13/6fafdg12/dffff5bffbfdbffafdbffaffdff",
  "cf66feef7ffffff5f4ef66f4cf6g11/7af7ff68f49g17/afeff6ff6g12/5f59f7ffc8feg13/7g11/eg10/6",
  "feffff7g10/cfcffeg13/7fffffffffeffffffcffffcg18/eefffcg17/cafaffeae8fffffbfffefdfffaf8",
  "g20/cg18/bf9ffdafaffeafffff6ffeff6f6ef6ffffff7f6efeffffff2ffaf7fffff7affffeff6ff6g15/b",
  "f7ff3g15/bffbf7fffbfffffffff65df4f7fff7fffffff65ff4f759f5ff19f5fffbfffffff4ff1bf5g13/6",
  "fbf5fffff7g11/cfffff5ffbbfefffbfeffffffeeeeg14/ce8cfc8ffffdffbfff9f9ffcg19/efefcffaffe",
  "g12/dfddfdff8cffffffff4fcffdfffefeffffffff6efe5f5df76f6effffffff4ffff4ff5ffcg17/4ffeg1",
  "5/dffdfdffccffffffff57fdfff7fff7ffffff777ff757ffffd719f7f7fbf7dfdfffdf19g17/bffff3ff7f",
  "fffff5f5ff75f7df7ff9fffff7bffffffff7f7ff7fffffff65ff6fefffecefffdf7fff7g29/dfffffeg12/",
  "df9ffdef9ffcff7ff75f5dffff6fffffffff57fdff57fdff0ffbffffbfff0f1fffffag18/bffffbfffffff",
  "ff5f5fff7f7fffaf8g11/7fffff7ff7ffffffff7ff5ffffffbfbbfdffbbff9fbffdg21/bf5ff3ff7g12/df",
  "7ff5bfbbffbffbffffffffeffffeg11/6fffff69ff9f5g11/4g21/bfdfffff7g12/9ff9f5ffffffeffff6f",
  "fffff7f7fffffffff7fffff3f3bffff3bffffbbffff1ffd9f99fdg15/bffff3g11/5fff1f9ffdffffffbff",
  "bg20/dfdffdff9ffd9f99fdffffffdfdffddfddfdg17/dffbfffffffffdfdffdffffffbf9ffdfffbffffff",
  "ff7f7g15/9f6g10/7bfffff5fffff19g15/efaffffbfffffffff4f4fffffffffafa8ffff7bffffdffdg18/",
  "9f99fddff9fdffbg11/bbg22/bfffffffffdfffff9f99fdbfbfffbffbfff75ef4g13/64ef59f4af43f6af7",
  "ffffff9fdff69ffbf4g13/7fbf5ffeffeg12/3f7bffffffffbf7ff7f7ddfdfefeffffffff57fdfd26fafef",
  "6cffff7bfff0f9g22/6faffffbfffffffff4fcffc3f99fdaf88febffbffff5ffcff7ffeffffffffdfffff9",
  "9feff9bfdffbfffff1ffcfff9fcg15/bfcfffffeffffffffdg17/7bfff66ff6ff7ef6fffffffe4ff6g15/b",
  "ffffffff9f09f4g13/efafcff6ff6g11/49f99fdffffffbffaf6g30/bfb9fdfffbffefdffcfffbg15/efaf",
  "cffbffeffffffefeffdffffffff99ffbffefe5f5g17/5ff7ffffff7f3ff7ffbfffffffffdf1ff5g17/5ffb",
  "ff7ffffff5f5ff5dg16/7f64ff4ffeeffffffffd66ef4ffffff9739ffffffff9f9ffcff2ff6g13/6faf6ff",
  "3ff7ffffffdf6g17/7af6g110/5ff7g18/171ff7775fffffffff1fdfff9f9g16/7fffffffff7ffffff5fff",
  "f75fdfffff9fffbg11/efeg21/eecdfdffbbffcfdffdcfcg18/bffffbg15/df99ffffffffaffbffffffff6",
  "f7eg10/5cfdaf99fecfddfdffffffff5ffcg23/cffbffeffffffff5fffff9bffeffefeg12/6ffff6g17/6g",
  "11/7fffff5fffff4g23/6g12/7ffff7fffffcaffff6g11/7ffffff777ff79f9fffd75ffff7bff7ff5ff7df",
  "5ff5g17/dg17/5ffffffbffffdff7ff7"]

/-- Packed bitset 52 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask52 : Nat := sunMask% [
  "66g16/5ffffffeg16/4fffffcg18/6g16/dg29/6g11/7ffff77feg14/7effff6cf6g20/eff6g20/7ffeg16",
  "/7g29/7g15/eg13/7g40/eg22/dg18/efffffefeg20/eg24/efefffefffff6fffffef7ffeffffff7f7g21/",
  "effffeff6ff6g20/3g20/7g13/77ff7f7g17/7fffffffffdg11/dff7g16/7g27/7g19/eg16/debffffffff",
  "dffbfffdffffeg60/6feffffffffeg12/5g17/4ffff4ff7ffcg17/effeg23/efffffffff7ffffff7g16/7g",
  "16/7ffffffff3g23/3fffffffff5fffff7ffff7g20/7g11/7ff7feg15/7g62/7ff7g18/5fffff57g16/5ff",
  "fffffag23/bfffffffff5f7g23/7fffff7g11/7g14/dffffffdg28/7g23/7g18/eg16/7g23/7g54/eg31/b",
  "g21/dfbg23/bg51/dffffdg18/dffffddffffdg30/dg29/7f7g15/dg25/7g33/5f7g11/eg33/dg13/bg35/",
  "bfffffffffdg25/7ffeg17/5dfeg20/6dffffcg20/eg34/7g22/6eg12/bg28/6ffffffbfffffffff5feffe",
  "7fffffefeg20/eg14/bffffffffdffbffffffffcfffffeg50/7g23/7g27/df6ffcg13/efffeff6g14/eg17",
  "/eg74/bg11/eg41/7ff7g14/bg32/7ffbfffffffffdf7g20/7g18/df7ff7g23/eff3ff7g13/efff6ff3fff",
  "ffffffdf6g17/7ffeg150/5fffffdfbg16/7g16/dfffff7g52/dffbffffffffdffeg23/bg39/6g79/7ffff",
  "fffffeg52/7fffff7fffff4g36/7ffff7g11/6g23/7ffbg10/7bff7g66/"]

/-- Packed bitset 53 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask53 : Nat := sunMask% [
  "g18/7ffffffeg16/4fffff8g18/7g16/dg11/bg11/dfffff6feff7ffffff5fffff7f6g15/affff78f7g23/",
  "6g17/7ff7g49/7g29/7g16/eg65/efffffeg22/cg20/bfffafbffeeg13/7ff7ffffffff6g20/7affffeff7",
  "ff6g17/7ff3g20/7g23/7g14/7ffffffffdg11/5g23/5g23/7ffbg17/eg15/dfafffdffffdffbfffdg31/b",
  "g23/bfffffffffdg10/effffffff6fff5f7g15/4ffff4ff7ffcg17/4ffeg40/7fff7ffffff7fffff77g11/",
  "7fff7ffffffff3g23/3g15/7f7ff7ffbg34/eg78/7g21/dfffffd7g16/8fffffffbg33/df7fffff7fffeg1",
  "9/7g26/dffffff9ffffdg23/5g20/7ff7bfbg15/eg23/dffffdg35/dg30/eg227/7f7g17/6g23/7g33/6f6",
  "fffffffffbg35/9fbffffffffdffbg11/bg23/bfffffffffdfffffffbfffbfbg33/9g17/bfffff9g22/dff",
  "fffeg37/eg10/5fffff26g11/7bfff4g24/7ffffffbfffffffff4feffeffbfffeffffeg125/6ffffffff7g",
  "27/9f3ff4g20/7ffeg11/effbg14/6g35/dg35/dffbffeffffffefeg20/eg20/7g17/bg11/7ff5g17/5ffb",
  "fffffffffdf7g20/7ffffffffefffffffffdf6g29/7g16/7fff6ff3g11/6g17/7ff7g132/37g16/1fffff9",
  "fbg16/7g16/dfffff7fffffffbg15/efeg26/dg12/cg25/bg17/bg21/6f7g11/7fffffbfffdg55/7fffffb",
  "g21/6ffff6g29/7fffff7fffff4g23/eg17/7fffffdfffff6g11/7ffffff7fffffbfbg10/7bff7ffffffdg",
  "22/dg24/bffffdffffff"]

/-- Packed bitset 54 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask54 : Nat := sunMask% [
  "g114/7ffff7ffffff5fffff7g16/7fffff7g29/7g12/7ffff7g19/7g29/7g29/7fffffffffeg35/dg102/e",
  "fffffeffff6g30/effffefffff6g41/7g13/6fffcf7g17/7fffffffffdg11/efffffdg13/eg21/eg42/eg1",
  "0/dg11/eg60/6ffffdg18/5g17/4ffff4fffffcg17/6g36/77fffff7fff7g12/7g16/7g35/7g17/7g37/eg",
  "51/eg23/dfffff7g24/5g17/6g41/5g34/7g30/dg28/7fffff7g17/7g18/eg95/eg23/7g71/7g35/dg16/d",
  "ffffffdffffddffffdg30/dg16/dg12/7g17/dg12/7g46/7g28/dg18/dg10/dg48/dg28/4g18/dg17/dfff",
  "f6dffff4g13/7fffffffffeg31/7g22/6eg41/6g16/dfffff7g28/eg23/dg11/cfffffcg23/eg78/dg101/",
  "effffcg23/efffffeg30/7g52/5g17/7fffff7ffffff5ffff7g17/7g18/dg28/dg19/efff7g35/7g132/5g",
  "17/5fffffdg18/7fffffffff7ffffffdffff77g131/6g17/eg10/dg35/efffffeg71/7fffff7fffff4g23/",
  "eg12/7ffff7g11/6g48/dg52/dffffff"]

/-- Packed bitset 55 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask55 : Nat := sunMask% [
  "g126/5fdfff7ffff7g12/effff7g29/7g17/7g42/7ffffff7g29/7g16/dffffdg23/cg36/efdfffff9g41/",
  "bfffffffffeg40/7ffffffeffffefffff7g41/7g17/dg13/7dffff7dffdff9ffdg11/dff9ffdg80/dfffff",
  "fffdffffffdfdg53/dfffffffffdfcg21/5fdfff7g11/4ffff4ffdffdg17/6g26/dg33/77fffff7fffff7g",
  "12/bg47/bg34/eg72/dffdffffffdfdg15/57ffff57ffffdg11/4f9fffffbg33/5fdg53/bfffffffffdfbf",
  "fdg29/7g17/7g42/dffffdg66/eg131/dfdfffffbfffff9ffdg48/dfdg11/9ffdg30/dg19/dfffffdg33/6",
  "feg23/dffdg18/df9ffffffffdg48/dfffffffbfffffbg11/dffdg14/dfffdfdffcg12/dfdfffdffffdg23",
  "/eg32/dg21/76fffef7dffff7ffff6fbg22/6g16/5fdffd7fbfffffbg119/effeg14/dg27/df9ff5g23/6g",
  "11/cffbg14/6g35/dffffffefdffdg36/efeffdffffffff9g11/dg17/dfffffffff7fbg15/df9ff5g17/7g",
  "12/5g22/7fecffdg12/d7g10/d7g10/dfdffdg19/efff7g35/7g110/dg21/5f9fff7fdfffffffff5fdfffd",
  "f9g16/7fffffffff7ffffff5ffff77fffffff9g41/dffdg12/dfdg41/bfffffffffeg25/dfffff9ffedfdf",
  "fdg11/eg23/eg14/dg50/6g23/dg23/7g23/deffff6g18/77ffffdf9ffff7dg15/dfdff7g35/5g11/dffff",
  "f7"]

/-- Packed bitset 56 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask56 : Nat := sunMask% [
  "g222/77g29/7g15/dg13/6fffecffffeffffffdg11/cg16/dg29/dg72/6fffff7ffff7ffffff7g16/5g17/",
  "dg18/6ffff6g12/7ffff7fffffdeffff7f7fffcf7g27/dg17/dg23/eg11/efefffffffffcfffffeg11/eg2",
  "3/dg36/dg17/effffefffffeffffff6ffff57g34/7g29/6dg17/6fffffdg11/7g10/6g23/7fffff7ffffff",
  "7g22/efffff6ffffff6ffff6effff6ffffffeffff6f7fffff6g69/efffffff7fffefefffffffffcfffff6g",
  "48/5g23/dg11/5g71/dg65/eg95/eg23/7g29/5ffffdg18/7g11/5fffff7g52/dg12/dffffdg18/dg11/dg",
  "11/dffffdg54/7g23/dg11/6g11/dg16/dg29/dg77/cg42/5ffffdg13/7ffffdffffeg13/efffeg13/7g29",
  "/7fff7fffff7g25/6g17/efffefffff7g47/dg17/dg126/cg11/cfffffeg11/eg77/cffffeffffffeeg22/",
  "7ffff5g29/7g17/dg17/77ffff7ffffffdg54/7fffdg35/7dffff7g29/7ffffffeefffeg23/dg31/efffeg",
  "12/defffeeefffeg60/7g18/7fffffffff7g36/eg41/dg18/effffdg22/effffffeffffef7fff4g29/5g12",
  "/7ffffdg13/7fff76ffff6fffffff7fff6ffffffdffffcffffff6ffff6g35/7ffffff5ffffdg17/6cffffe",
  "ffffffcfffff6ffff6cffffefffffefffffffeg23/7fffdg31/eg17/6g10/dffffdffffff"]

/-- Packed bitset 57 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask57 : Nat := sunMask% [
  "g223/7g29/7g29/6g148/6g17/7g83/eg12/7g208/6fffff7g89/dg11/7g47/7g35/7g30/6g148/dg35/dg",
  "257/7g29/5g35/5fffff7g65/dg47/dg95/7g11/dg186/7g107/eg232/dfffffeg11/eg90/eg161/7g82/e",
  "eg59/eg22/eg65/7g126/eg136/dg11/eg89/6g24/eg59/eg17/6g22/"]

/-- Packed bitset 58 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask58 : Nat := sunMask% [
  "g223/7g29/7g29/6fffefffffeg65/dg72/eg10/7g23/5g17/dg41/7fffffdfffffff7fffcf7g27/dg17/d",
  "g35/efefffffffffcfffffeg35/dg54/effffefffffeffffff6ffff57g64/6g18/efffffdg11/7g10/7g23",
  "/7fffff7ffffff7g28/7g17/7g19/6g69/eg13/eg15/6g48/dg35/dg137/eg95/eg23/7g29/5ffffdg30/5",
  "fffff7g52/dg12/dffffdg42/dffffdg90/7g11/dg16/dg29/dg77/cg42/5ffffdg13/7fffffffffeg31/7",
  "g29/7fff7fffff7g25/6g17/efffffffff7g47/dg17/dg138/cfffffeg11/eg82/effffffeeg22/7ffff5g",
  "29/7g17/dg17/7fffff7ffffffdg54/7g39/7fffff7g205/7fffffffff7g97/eg75/dg12/7ffffdg23/eg1",
  "1/eg11/effffff6ffff6g35/7g11/dg17/6fffffeffffffdfffff6g10/efffffefffffffeg23/7g35/eg17",
  "/6g15/dffffff"]

/-- Packed bitset 59 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask59 : Nat := sunMask% [
  "g283/eg220/eg29/eg12/7g83/eg88/dg35/6g95/dg11/7g47/7g35/6g17/eg12/6g148/dg35/dg137/eg1",
  "19/7g29/5g23/7g11/5fffff7g65/dg23/dg23/dg83/dg11/7g11/dg186/7ffffdg102/eg220/cg11/cg17",
  "/eg77/cg11/eeg161/7g40/dg41/eeg59/eg22/eeg64/7g215/7g23/7g23/dg11/eg47/5g23/cg11/dffff",
  "f6fffffcg18/eg23/7g35/eg17/6g22/"]

/-- Packed bitset 60 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask60 : Nat := sunMask% [
  "g223/7g29/7g29/7g148/eg10/7g41/dg23/7g35/dg47/dg47/dg78/dg35/6ffff5g35/7g29/7g36/7g47/",
  "7g35/eg17/effffff7fffff6g93/dg54/dg35/dg137/eg119/7g29/7g23/7g11/5g203/dg11/7g28/dg107",
  "/dg42/7g18/7ffffdg36/7g29/7fffffffff7g25/6g93/dg126/dg11/cg95/dg11/eeg27/7g65/7fffff7g",
  "61/7g39/7dg257/eg95/eg53/7ffffdg13/7ffff7g12/7g15/dffffff6ffff7g42/5ffffdg18/dg11/dg30",
  "/eg23/7g35/eg17/6g15/dffffff"]

/-- Packed bitset 61 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask61 : Nat := sunMask% [
  "g223/7g17/5fffdfffffff7ffff7g17/ccdffce7fffedffffeffffffddfffdg18/7fcff57g11/75ffffff9",
  "ff6g12/7fdfff7fdg11/bffff7fff77feff6g14/affeg12/dcffffefaff6ffffffddg10/dffff5fffff7cf",
  "fffcfffff5ffffffccfffcdfffffdfbff7fffffffcefffffbff7fdg11/4fffcf7bg10/5fffff4dffcff9ff",
  "dg11/effdffdg13/eg21/cfebffefdfffdfffffeffffffffeg23/dffdffffffdfdffeg17/dcffffedg17/e",
  "feffeg12/5fcff4g20/dff67ffff7fffff74fdff4g18/cffff6dfeff7g12/eg17/76effffeaffeg13/7fff",
  "ef7fffff7ffffeffffe7g11/eeeffeeeffffffaffeffffffefeffeeeefffffffffeffffef5dffdffbg10/7",
  "fffffcfffdg14/9ff4g19/7fff7ffeffeg13/eaffffffffdffffffdddffff7ag16/7g16/4f9fff5fdfffff",
  "ffffdg11/dfafffffffff5ddg10/dg18/bfffffffffdg13/bffff7ffffdf9ff6dfdff7g12/dffffeffbff7",
  "g17/6g11/effffffefeg21/dg31/cfffcg35/eg13/bfffffffff7fffffffbg11/bfffffdffd7g12/ddffdd",
  "fffff7fbfffffffff5ddfff7g17/5fdff7g12/dfdfffffbff7ff9ffdfffff75f9ff57ffff7g13/7ffff5fb",
  "fffffffff5ddff7g11/dffffffffefffffbg28/7ffffffdfffffdfffffffffcc8fffcfffffdfbfffffffff",
  "6fcg15/efffffdddffdg20/9ffffffffdffbg21/dddffdffffffdfbfffffffffdfffffffbg16/ccffdg13/",
  "ddfffff9ffcffbfffffffffdf9fffdffffdffffffddfffddfffffdfaffeg13/eaffeg12/55dg22/7fff7f7",
  "dff5ffbff76fbfff5fdg11/cfffe6ffff5ffff7ffffff57dff57fbff7g14/cffcffaffeffffffffdfffffd",
  "ffeffbffdffbfffff9ffcffdffdffffffff8ffdffffffffaffeffffffffcg23/efffffbg11/dfffffffffd",
  "g17/dfdfffffffffefbfffffffffdg11/cfffffefbg45/dffffdffffffcf9ffdg12/cccffdcfffffffbfff",
  "ffffffeeeg14/dffffff7ddff57fbff7fffffffddfffffffff7fbff7g14/dff5ffffffdd9ffdfffff77fbf",
  "f7ffffff5g24/7dff5f6eff7ffffffd7fffffffff7d7g12/dffdg19/efff7dg13/dffdffeg124/7g24/bff",
  "f7g11/7fbg22/7ffff7fbff7g12/7g25/ag29/bg22/eeffffeffffffbg16/ebg21/67bffeg13/59ffedfdf",
  "fdf7g10/7fdffdffffffcddfffdfffffffbffefffffff5dg10/dfffdffffff7ffff6g19/dfff65ffff5g11",
  "/65ffff5ffffffccfffcffffff5ffff7ffffff4cffff6efffffdffffeffffeg11/7fffffff7ffffff9fff7",
  "7ffffffbfffffffff5fdff5ffffffffbffff7fff7g13/5fff5g11/dffffff"]

/-- Packed bitset 62 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask62 : Nat := sunMask% [
  "g253/7g29/7fffefffffeffffffdg118/eg47/7g59/7g13/6fffcg29/dg17/dg13/eg21/efefffffffffdf",
  "ffffeg35/dg59/eg12/7ffffdg35/75ffff5g23/6g36/7g47/7g136/eg13/efffffffffdg48/7fffff5g35",
  "/5g41/dg18/7ffffdg34/7g17/7g114/eg23/7g28/d7g35/5fffff7g35/dg23/dffffdg36/dg16/dg43/7g",
  "46/7g28/dg29/dg48/dg28/dg36/dfffffdffffdg23/eg13/efffeg13/7g29/7fff7fffff7g25/6fffffff",
  "ff7g17/7g47/dg11/dfffffdg138/cg65/dffffdg36/eeg22/7ffff5g29/7g17/dg17/7fffff7ffffff5g4",
  "1/dg12/7g15/dg23/7g145/7g40/7g24/7fffffffff7g173/dg17/dg23/eg77/75ffffdg30/cfffff7g16/",
  "eg31/7g16/5ffffdg31/7g15/dffffff"]

/-- Packed bitset 63 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask63 : Nat := sunMask% [
  "g253/7g23/cg48/eg16/dffffffdg17/dfffffdg41/ag124/5g17/7fffff5dfffff9g17/dg46/dg54/dg65",
  "/eg106/7g23/7fffff7fffff7g71/ddg22/cg65/eag16/ddg22/7g18/9g100/7g216/bg23/dg23/dg53/bg",
  "11/bg65/eg34/7ffffffdfffffdg10/ecg46/ddg23/9g11/bg22/dg47/dg17/dg41/dg29/eg17/ddg22/7f",
  "ffff7dg11/bg17/eg29/bg17/dg23/dfffffbfffffbfffffdfffffdg11/9g23/dg23/eg17/dg29/dg11/bg",
  "29/bg59/dg16/ccg23/eg22/ddg16/ddg11/bg17/dg10/d9g46/7dg16/7g11/7g12/dg47/eg124/7g24/bg",
  "17/bg125/eg28/ebg41/9g35/dg23/dg155/9g11/bg11/dg57/"]

/-- Packed bitset 64 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask64 : Nat := sunMask% [
  "g223/7g29/7g23/efffcfffffeg17/dg113/eg47/5g17/dg55/6fffcg19/7fffffffffdg17/dg35/efefff",
  "ffffffdfffffeg113/5g23/7fffff7fffff7g29/6g47/eg77/eg17/ef7g27/dg61/efffffffffdg151/7g5",
  "7/7g185/dg263/dg29/dg29/dg47/dg23/dg23/dg11/dg71/7f7fff5fffff7g47/dfffff7g47/dg17/dg27",
  "5/7fffff7g23/7g35/7g43/7fff7g17/7f7g39/7g145/7g167/eg53/7fffeg13/7fffffffffdg17/dg31/7",
  "g15/dg11/6g47/dfffffffefffdg19/eg53/7g53/7fffdg11/dffffff"]

/-- Packed bitset 65 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask65 : Nat := sunMask% [
  "g241/5g11/7g23/cg23/dg41/5g89/eg59/eg47/4g17/5fffff4g65/eg341/dg89/eg161/7g431/7g23/dg",
  "155/dg17/dg41/dg431/dg65/dg41/dg47/7g17/7g11/7g185/7g197/eg185/cg23/cg130/"]

/-- Packed bitset 66 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask66 : Nat := sunMask% [
  "15119f55555f55dd5f35191fb5111f15919f15173f9f193f9d999f151f1f9d9f9f15911f15111fd5555f1f",
  "51dfddb99f17111f77777f99b99fcccceff8888f99888f88988fffffff8f8f8fafaaaf99999fa88fcf9c8c",
  "8fdccfcf8888cfcccddf8fc8cfc8888fffffffeeaaff56ceff55d7ff46ceff74cfffffffff7eefff44dfff",
  "cfeefffffffff4cfffcccefff7eeff64e6ffd5d7ffcffefffcc6ff4cf6ff6ee6ff32088f75755f20880f75",
  "464ff4544f2222af22222faf082f71119ff00f0fec888f20000f20800f66644f2f404fe8888f20100feeaf",
  "af76ffef666f6f32afff722f2fa23f2ff22faf222f2f2f2faf777fff262f6faeafaf222f2f222fff676f6f",
  "2f6f6f6a2faf22bf2f773f7ffff19fff555fffb91f1f991f9f111f1f119f9ffb9f1fd9ff9f999f1f1f9fff",
  "ffff1f111f1f511f5f555f1f515f5ff11f1f111fffbbbfffffffcfcc4f8f890fffffff8f100f9ff19f8fff",
  "0f8f0c2fff119f8f2f0f8f888fcf444fcf6c4fcf464fffffffcf44cfff184fffffff5f6fefcfecef4fecff",
  "ff646fcf746f6f64efcf66ef4f7c6fff75ff4f6f6fcfecff4f646fcf646f5f646f4f66ffcffcef4f756fff",
  "666f7223ff6666fff2aaffffffffe372fff262ff6222ff6f2aff7333ff62afffeeaaff6222ff6322ff6666",
  "ffefeaff6a62ff663fffe6f2ff54108f5d555ff0980f72322ffcdfcf50188f41120fff1f2fd9f99f445fff",
  "cc9c9f44556fc4544f44746f6f72ff48100f40512f773f3f1100ff45444f01a90f11200f81f00f81008f89",
  "fa8f0f0c2f5111bff32f2f9f888f09600f65c44f454e4f0f404f69600f4d545fefaaafffffff44544f009c",
  "0f10900ff0102f1010af0092ff0f982f1111df001f0fffffff40f20f22322f66766f8fdccf48500f00129f",
  "76322f99fdbffccdffccccefbaaeffaabfaf9c8caf88aeafafaeaffdddffcccfffffffff888caf888cafcc",
  "ccefffffffc8fcaf889dafeeeeef5f44ffccccff0088ff1008ff8010ff0000ff2002ff8ff8ff151ffff10f",
  "ff8c88ff0040ff2080ff4444ff4f4cff4808g14/7333bf44444ff8880f988f8f80100ff0088f40064fdf88",
  "af111fdf444f4f8c888f00000f08040f55555f5f515fffffff8a988ff6223f12038f4444cf008c0f10000f",
  "84110f20208f91f31f4f4c6f11119f988f8f9c8a8f11111f20008f44444f2f626f48800f04f00f66232f10",
  "008f44554f00880ff0f04f80100ff020af00021fffffff3333bf22afafac888f20000f89888f55d55f0ff0",
  "4f48f03fa2322fffbbbf98fa8fdcfecff8fa8ffcfa8f9cfaffb9faaf98fe8f9ffaeff9fb9fb8ff8f9cfa8f",
  "98faaf98ff8fddffdffffadffafaafb8fa8ffefaaf11008f44444f22886f11111faf322f0404cf00062f0f",
  "082f5555df008f0fafaaaf00012f06000f44544f0f604f4f110f22b22f663f2g110/226bfd6446f90880f9",
  "0000fffffff90058f988e8f9f9d3f91119fb00f0fbeaaaf90000f90020fd5444f9fc06ff8888fb23faff7f",
  "22fffffff4454ff22aefff222fff4f4ff0800ff0142ff4f4eff1151ff000fffccccff0f80ff2232ff4564f",
  "f0f40ffffffffc898ffe6f2ff710fef44466f40ae6f50026fe0126f7002fff0026f4f0a6f5513ff410f6fc",
  "c8aef45467f4f226f64466f5f526f4c226fffffffe6226f10028f44464fffffff14020fc0120f11028ffff",
  "fff8f8baf3337bf000f0f8f8f8f22f22f888a8f44464f0ff2cf4f120f00120f6f666f98a89feeeeef88898",
  "fb8889f88f88f88cc8f888a9fbf99bfdddddf888f8ffc88cf8f888fbd9d9fcdfccf8fc8cfc8888f8f98ffe",
  "eaaeff111ff55f5ff1199ff3333ff9111ff3111ffbb33ff1f1dff9999ff55dfff9fd9fff111ff9111ff555",
  "dff1f55ff7d55ff99f9ff7733fff8898fccccff88898fbaaaaf88dfafa8889f8cfaafffffff99d9ffcfff8",
  "fcdeccfffffff88888ffeeeef8fcccfc8988f889a8fefbabfff119f4f445f0f884f1f1f1faf110fcfffcf0",
  "f02ff0f083fff999f8f8f8f8f888f0f040fffffff4f44ff0f404f4f010f5ff4cf6f223f105fff45df5f00d",
  "f0fff7fafa3ff2f445f8f015f1f4f5f6ffddfbff05f0f8cdf8f005f0f445fff545f4f0f5fff6c7f1f005f0",
  "f667f2fffff9f5f557f3f9b1f1f11ff9f999fdf55dfbf33bfff197f1f119f5f5f5f9f9b9f1f111f1ff51f5",
  "f55ffff515f7f333f3ff11f7ff73f"]

/-- Packed bitset 67 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask67 : Nat := sunMask% [
  "15119f55555f55dd5f15111f95111f15119f15131f1f193f9d999f151f1f9d9f9f15111f15111f55555f1f",
  "515fdd999f15111f77777f99999fcccccff8888f98888f88988fffffff8f8f8fafaaaf99999f888f8f8c88",
  "8fcccfcf88888fcccddf8fc8cfc8888fffffffeeaaff54c6ff55d7ff44ceff54cfffffffff66efff44cfff",
  "4fcefffffffff4cfffcccefff6e6ff44c6ff55d7ff4ff6fffcc6ff44f6ff66e6ff30008f75555f20880f74",
  "444ff4544f2222af22222f2f082f31119ff00f0fac888f20000f20000f64444f2f404fe8888f20100feeaf",
  "af76ffef666f6f22afff322f2fa23f2ff22faf222f2f2f2f2f777fff222f2faeafaf222f2f222fff666f6f",
  "2f6f6f6a2f2f223f2f773f3ffff19fff555fff991f1f111f9f111f1f119f9ffb9f1f19ff9f999f1f1f1fff",
  "ffff1f111f1f111f5f555f1f515f5ff11f1f111fffbbbfffffffcf444f8f890fffffff8f100f9ff19f8fff",
  "0f8f082fff119f8f0f0f8f888fcf444fcf444fcf444fffffffcf444fff100fffffff5f6fefcfecef4fecff",
  "ff646fcf746f4f64ef4f666f4f6c6fff75ff4f6f6fcfecff4f646f4f646f4f646f4f64ffcffcef4f756fff",
  "666f7223ff6666fff2aaffffffffe232fff222ff6222ff6f2aff7333ff622fffeeaaff6222ff6222ff6666",
  "ffefeaff6a22ff623fff66f2ff50108f55555ff0980f72322ffcdfcf40108f40120fff1f2fd9f99f445fff",
  "cc989f44554f44544f44544f6f72ff48100f40110f773f3f1100ff45444f01890f11000f81f00f01008f89",
  "fa8f0f082f11119ff32f2f8d888f01000f45444f45444f0f404f49000f45545fefaaafffffff44544f0098",
  "0f10100ff0100f00108f0012ff0f182f11119f001f0fffffff00f00f22322f66766f8fd8cf48100f00101f",
  "66322f99fdbffccdffccccefbaaeffaabfaf888caf888eafafaeafddddffcccfffffffff888caf888cafcc",
  "ccefffffffc8fcaf889dafeeeeef5f44ffccccff0088ff1000ff8010ff0000ff0002ff0ff8ff111ffff00f",
  "ff8c88ff0000ff0000ff4444ff4f44ff4800g14/3333bf44444ff0880f988f8f80100ff0008f00020f8f88",
  "af111f9f444f4f8c888f00000f00000f55555f1f515fffffff88988ff6223f10018f44444f00880f10000f",
  "80110f00008f11f31f4f4c6f11119f888f8f8c888f11111f00000f44444f2f626f48000f00f00f66232f10",
  "008f44454f00880ff0f00f80100ff0008f00021fffffff3333bf222f2f8c888f00000f88888f55555f0ff0",
  "4f48f01f22322fffbbbf98fa8fdcfecff8fa8ff8fa8f98faff98fa8f98fa8f9ffaaff9fb9f98ff8f9cfa8f",
  "98fa8f98ff8fddffdffffadffafaaf98fa8ffefaaf10008f44444f00880f11111faf322f00008f00020f0f",
  "082f5555df000f0fafaaaf00010f00000f44444f0f404f4f010f22322f663f2g110/222bfd4444f90880f9",
  "0000fffffff90018f988a8f9f193f91119f900f0fbeaaaf90000f90000fd4444f9f404ff8888fb23f2ff6f",
  "22fffffff4444ff22aafff222fff4f4ff0000ff0002ff4f4cff1111ff000fffccccff0f00ff2222ff4444f",
  "f0f40ffffffff8898ff66f2ff500fef44466f408a6f50026fc0126f4002fff0026f4f0a6f5113ff400f6fc",
  "c8aef44467f4f026f44466f4f426f48026fffffff66226f10028f44464fffffff10020f80120f00028ffff",
  "fff8f8baf3333bf000f0f8f8f8f22f22f888a8f44464f0ff24f4f120f00120f6f666f98889feeeeef88898",
  "f98889f88f88f88888f888a9f9f99bfdddddf888f8ffc888f8f888f99999fccfccf8fc8cfc8888f8f98ffe",
  "eaaaff111ff55f5ff1199ff3333ff9111ff1111ff3333ff1f19ff9999ff555fff9f99fff111ff1111ff555",
  "5ff1f51ff5d55ff99f9ff7733fff8898fccccff88898fbaaaaf889f8f88889f88fa8fffffff9999ff8fff8",
  "fcccccfffffff88888feeeeef8fc8cfc8988f88988fefbabfff119f4f445f0f880f1f0f1f8f110fcfffcf0",
  "f02ff0f083fff999f8f8f8f8f888f0f000fffffff4f44ff0f404f4f010f4ff44f6f223f105fff445f5f00d",
  "f0fff7f2fa2ff2f005f8f005f1f4f5f6ff9df9ff05f0f8cdf8f005f0f445fff445f4f0f5fff485f1f005f0",
  "f667f2fffff9f5f555f1f991f1f11ff9f999f5f55df3f333fff193f1f119f5f5f5f9f999f1f111f1ff11f5",
  "f55ffff515f7f333f1ff11f7ff33f"]

/-- Packed bitset 68 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask68 : Nat := sunMask% [
  "g12/dffdff777dffbff5ff37d5ffffd7ffdf5fff9fd9ffffffff9fdffff7fffff7g10/df7fffdffdffbfd9",
  "ff7f77ff9ff9g11/affdfecff8fdcg14/afefff9fd9ffffffffbfccffffcg51/eefffff6g10/7eefff77dg",
  "21/eecffff7fffff6g10/effeffffdg15/bfffff77ffffaef8ff77fefffffffff66aff76eeffef5g22/74f",
  "fff6g18/ddffaefaffeg11/ef6fffbfffffff6fffaf7fffff6fffffffffafefffff7fffffffffafefffff7",
  "g27/ag19/77fffff9fffffdffff55g22/d9g16/5g30/bg14/efeeffag11/cfdcffbffdffdfffff9fcfffff",
  "fdffffffffbfddffffcg21/dfddffffdcffffffffdfffffefeeffeffeffff66ffdf75ff6f67ffdfe6ff4f7",
  "fffff75ffffffffcfecg26/dffdffeffdg11/bfff6e6fffefag11/6fff666ff76fefffffffff773fffffff",
  "ffeeg10/7g16/7f77ffffffffeff2g15/effff76fffffefffffeffff77g23/efffff67ffffeg22/efffff7",
  "f7fff9fd9ff7ff6ffcff9ff5764ffdff4ff8740ffdffeff0f4ffff7dfffffffff9ff8ffff6ffff7g10/4f4",
  "4ff7f77ffeffcg14/6676ffcefcff56f4ffffffff56f8ff56d6ff8fdg22/7g16/dfddffdf55ffaedaff7ff",
  "2ff9ffdffffffffdffdffffffffafffff9ffdg56/dffdffffffffeg221/9fdfff6f66g14/ce5fffffffffd",
  "7f7ffff4ffff75dffffffff9efefff75ffffeg10/6f66ffffffffaffcffff77g110/9g12/efafffefeff9e",
  "ffffbffaffffffffbffffffffbffffffff9efbfffefffffeg31/bff9fdfff66ffffaeffff57ffffafffff1",
  "7cfff56dfff0fcg15/bfeffff6cffff6g10/4fefff7fdfffaeffff6g120/6feff9ef8ffdff5g14/dffefff",
  "fffff9759ffffffffbeeafffffffff6g10/dfe4ffffddg11/2ffffffff6676ffeefeffff66ffffffff7e66",
  "fffffeff6f4ffff757ffffffffeecfffffdffffeg10/6fcefffffffffedefffff6ffffffff6e6fffffffff",
  "5f6fffffffff7f5ffffecg11/5fffffffffdecfffff5g15/5f5fffdg11/ef7fffffdbffe66effffffffd66",
  "fffffffff9753ffffffff8fcfffb77fffffffffcfcffff6fffffeg10/cff6fffffffffedbffef76g112/d9",
  "ff77f7ffdffdffffffff9f55ff3755ffffffff1f5fff9fd9ffffffffdfd9fff75ffff7g10/5ff5ffff55ff",
  "ffffff7f73ffffdbffefefff8efbfffeeeffffffffaecafffefeffffffffdfdfffffffffcfeg21/cfceffd",
  "fdfffeedffffffaffffffff6ff6ff8ff9g11/dffcfffff5ff6ff4g17/8ffag20/4ff4ff5ff7g20/6fffffc",
  "g11/afffff4f5fff7fffffff5fffffdfffffffff8g31/7fffafffff6g11/7f7fffffffff5f7fff9fdfffdf",
  "5g15/df5fffffffffdfdfffff5g17/5fff7f7fffbg11/"]

/-- Packed bitset 69 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask69 : Nat := sunMask% [
  "g24/bg17/dfffffbg18/7g16/dfffffdfffffbg11/9g17/dfffffcg17/afffffbg78/eg10/7efffff7g29/",
  "7fffffeg10/eg60/7ffffeg53/eg53/ag53/bg143/cfffffbg11/9g47/dg17/dfffffeg17/dfffff6g11/4",
  "g47/dg24/7g23/6fffff7g11/7g40/7g36/efffffefffffefffff7g29/7fffffeg28/7fffff9g17/dfffff",
  "dg17/8ffffff7g34/dg11/eg18/7g29/7ffff9g41/dfffffdfffffbg11/9g29/9g59/dg11/eg227/7g77/7",
  "g11/bg138/effff9fffffbg11/bg72/eg10/dfffffaffffff7fffff7ffff0g24/7fffffeg10/4g17/7g120",
  "/6g10/dg29/b7g23/eg40/6eg22/7g11/6ffffff7g23/eg10/7g29/7g23/7g83/e6g10/deg10/9g17/b7g1",
  "7/7g16/eg17/eg120/7g16/9fffff37g10/1fffffbg18/7g16/5g29/eg24/eg58/dg23/6g23/cg11/7g41/",
  "5g29/6g17/ag71/bfffff6g29/9fffffdg65/bg11/"]

/-- Packed bitset 70 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask70 : Nat := sunMask% [
  "g108/9ffbg20/dg17/bfffffbg11/bg77/7g29/eg23/effeg41/efffffffff6fefff6g55/dg38/ag17/bg1",
  "7/ag35/bg143/cg35/bffdg35/cffffffffdg23/dffdff6g11/5g47/dffdfffffdg11/bg27/6feff76g23/",
  "eg11/7g16/7g119/7g26/dfffffdg21/7g13/9fffffffff7g13/dg11/dg26/defdfffffffffefafff7g46/",
  "dffdffdffdffaeffff7fffffdffdg89/dffffffffeg221/dg35/d7g11/7g10/9g23/7g11/bffdg135/eg47",
  "/eg40/9g17/dfffffafffff77ffff56ffff1g17/bffffff6fffff6g10/4g12/effff6g131/dffdg14/dg36",
  "/6g19/dg35/eg20/7ffffff7g11/eg11/eg10/7ffefffffffffefeg38/7g30/eg40/eg24/eg10/b7g16/b7",
  "g10/effffff6g16/eg17/eg116/9g20/9ffdffbg11/dfffffbg11/dff9g20/dffffffffdg17/bg17/eg38/",
  "cg26/effdg47/eg11/5g17/8ffag20/4ffcg44/ag35/ag35/bfffffeg65/dg35/bg11/"]

/-- Packed bitset 71 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask71 : Nat := sunMask% [
  "g108/bg19/eeffffdcg14/afefffbfdfffffffffbfccg63/eg17/7g22/eedffff7g16/eg23/bg17/77feg2",
  "0/ef5g22/7g24/ddffbffbffeg25/6g21/afefffff7fffffffffag35/bg145/dcffbg11/bfcg18/dg28/dd",
  "ffffddg28/6effff7dff7f7fffffffff6f7fffff7g42/dfffffdg11/bg27/77ffff7g12/7g10/eeg29/7ff",
  "fffffffeffag104/7f7fffbffbg14/77g22/2f7ffff7g10/bffbg20/7f7fffff7g34/7fdg15/7ffffbg49/",
  "7dg11/bg95/dffffffffeg247/5g17/4fffff5fffffffffbg35/bffdg135/efeffbeffffbffbg26/bfffff",
  "feg40/bfdg21/bfffffffdffff7ffff2fcg22/6g16/7fffffffdfffffffff7g163/5g41/ddg11/ag32/7g1",
  "1/6f4ffff77fffffffffeecg21/6feg11/dffffffeg22/7fffffffff7f7g17/5g11/dg21/7f7g23/dg16/6",
  "6g10/77fffffffffefcffff77g16/6g16/eg17/ef7eg112/dg21/bf5fff377fffffffff3fdfffbfdg16/7g",
  "16/7fffffffdg34/eg12/dg27/efeg29/dfffffdffffffbg29/dg14/6g17/affag20/7g47/bg19/5fffffd",
  "fffffffffeg31/7g33/7f7fffbfdg23/5g11/dg45/"]

/-- Packed bitset 72 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask72 : Nat := sunMask% [
  "g108/bffbg11/afffffeffbffeg14/bg17/bffeg104/eg23/eg38/dff77feg15/7g55/dg26/bg29/bg17/a",
  "g35/ag131/ag47/bffdg35/cg23/efffff6fffff5fffff7fffff7ff7g50/dffeffdg11/bg11/ag15/6f6ff",
  "f7g23/eg11/7g19/7g110/efffff7ffffffffbg11/bfff7f7fffff7fffffbg15/7g13/bfffffffff7g13/7",
  "fffff7g29/cfffffdg11/8fffff7g47/dfffffdffafffff7ffffffffdg11/dg77/dffffffffeg246/eg11/",
  "7g22/bg12/eg22/bffdg116/bg14/afffefeffbeffffbffbffffffffbg17/bffffffefffffeg34/bg11/af",
  "ffff77ffffbg12/7ffff3g17/bffffff6fffff6g10/7g12/effff7g128/cg57/6g13/7fffffdg26/effeg1",
  "4/7ef6ffffffff7ffffff7g23/eg10/7ffefffffffffefeg26/7g11/7g30/eg40/eg24/6g11/7g17/7g17/",
  "6fffffeg10/eg12/effffeg143/37g10/3g24/7fffff7g10/7g35/affbg44/eg23/eg38/9g14/eg11/7g17",
  "/affag20/6ffeg32/eg11/bfffffeg29/eg35/bg29/7fffffbg83/"]

/-- Packed bitset 73 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask73 : Nat := sunMask% [
  "g108/99fb9g13/bdff9fdfff9g13/bffbbffffbffbfffff9dfffffdffdffbfbffddffdg37/eg23/eg23/ef",
  "feffffffff6ff6ffffffffeffeffffffff6ff6g12/dfffffff7cffff7fffcffffffffef6effef7effffceg",
  "14/cfcffffffff7ff6cffeg11/effcf7df5g20/3fffffffffafefffafffffbf6fffef3fffafffffff2fffe",
  "fafffafefffefefffff7fffefffffff6fffff2g131/ag11/cffdg17/cg14/affcffefffffeffeffeffefff",
  "fffffeffffffffcg20/4fffffffffefcff4effff6effff7ff5ffcfffff5ff6fffffeffeff7fffeffff6ff5",
  "ff4ff4ff6ffcfffef6g12/bg11/eg17/effffeeg16/eafffffeffffeg11/eeg10/eag20/bg13/7fffaffff",
  "fef7fffffefffeg13/7fffffffffbf6fffefefffefefffefffffff6fffaf6fffff7fffbff9g11/dfffff9f",
  "ffffff5fffbfbfffdfffffffdfffbfffffbfffffffdfffbfffffdf7fffdfffffff1fffdfffffdf5g20/5ff",
  "fff9fff8ffff4effffaaf4ff7g11/5g14/7fffdffff2af6ff6ef8ffccf5fffcf2fffff7fffafdg11/ccfff",
  "ffaffffefffafffffbfccffefffffbffdfdffeeg10/e8g10/cffcg12/bfe8fdffeeffeg221/bfffffff2ef",
  "fff7affafcff5cf2af6afdff7df5ffeefd9f5ffbaffaf9ffeaf39ffdf68f78f5ff7dffff6ef6affaf6cf5f",
  "f6fffag110/9g11/cfffffcg11/bffbffdffdfffffeff9fffffaffaffffffffaffeffdffcffdffffffffdf",
  "faffaffaffffffffaf9bff9fffffff2effff19ff9fefffef7fffff4cffef5fffefddffff2affafbfffbf3c",
  "ffef6effaf4fffcf4fffcf4fff8ffaffff6effag122/cfffffcg17/cfffffffdg27/cfffffff4fffffffff",
  "cfffffeg22/6eg13/6ffeaf6ffedffff7ffefff9f7fffffffffcffff7fffff6affffedf7ff7ffeffffffff",
  "eafeg26/78ffeffff6ef7bf7g11/aeffff3ffffffeffcfaef6dffffeffaef6ef6effffeef6cffefffffffe",
  "eg22/beffefefffafbbffbfffffffbfffafbbffffbbffbfefffefaaffffeeffafffffffafffffefffeffaf",
  "fffefffeg110/dfbffffffffdfffffbbffffdffdffbbfbffffffff9ffdffd9f9ffffffff9ff9fffffffffb",
  "fbffdffdff9ffdfffdffffb9f9g11/bffffffff8fffffbfffbfffffbg19/9fffffefffffcg11/cffafffff",
  "effcffeffcfffbffffeffffffbffffbg18/9fffffbfffffefffffff5ffcffffffffbfffbf9ffcaf3fffeff",
  "fffff5ff4ff5ff6cfdfffbf7fffff7ffffffbg22/efffafffffffcdffdffffffffdfffffeffafacffaffff",
  "fffccffffdfffdfefffffecffffb9ffffffffafffffdfffffff3fffff1fffffffffdg16/9fffff9g11/bff",
  "3fffdfffffff7ffffffff9dfffffff3ff9ffffffff"]

/-- Packed bitset 74 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask74 : Nat := sunMask% [
  "g108/9ffbg20/dg17/bffbfffffbffffffffbg17/dg65/eg47/effeg32/7g86/dg20/bg11/eg11/6fffffb",
  "g11/afffffag17/7g17/ag251/dff5fffff7fffff7ff5ffcfffff5ffeg23/5ff4ffffffffdg71/eg83/7ff",
  "fffeg41/eg23/7g32/5fffffbg53/5g11/dg20/dg20/afffff7g11/7g26/6ff6ffdffdffdfffffafffff7f",
  "ffffdg11/dg23/cg14/dffeg23/cffcg20/eg248/5ff3ff7g17/5ffbfffffbg26/7g11/dg224/9g11/3fff",
  "ffdg11/7fffff5fffff5g11/bfffffbg17/7g23/7g158/dg35/4g38/7g17/effeffeffffffffefffff7g26",
  "/eff7ff7ffeffffffffeffeg38/7g59/7g11/eg35/bg17/bfffffbfffffeg23/eg17/eg116/bffffffffdg",
  "11/dffdffbg17/dff9g11/bg14/dffdffdffdffffffffbff9g11/bffffffffdg35/dfffffefffffeg29/dg",
  "59/5ffcg14/bffeg14/5ff5ff5ff6g44/eg35/ag17/dg17/bg29/dg32/dg26/7ffffffffdg11/9ffffffff"]

/-- Packed bitset 75 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask75 : Nat := sunMask% [
  "g108/9ffb9g17/9g28/bffffffffbg59/eg59/6ff7ffffffffeg14/7g80/7g23/7g23/7fffffffffafffff",
  "bg11/efffffefffffff2fffffafffffefffefefffff7fffeg13/3g239/4g14/7fffff7fffff7ff7ffdffff",
  "f5ff6g11/7ffffffff7ff5fffff4g11/7g65/eg11/eg63/efffffff7g23/7g11/6fffeg31/7g140/7fffff",
  "bfffff7g26/7g11/6g27/bfdg11/dg27/eg13/eg11/eg11/dg23/efffeg229/7g17/7ff7ffffffff7fffff",
  "fff5g14/7fffff7g14/7g14/7g153/dfffffeg23/eg35/ag262/dg89/7ffeg35/7fffff6fffffeg51/eg23",
  "/eg19/6fffffefffffffffeg53/bg307/cg35/9g11/eg11/eg33/bffffbg18/9fffffbg13/7ffdg14/bfff",
  "ff7fffefffffff5fffffdff7g14/7g33/bg31/ag11/efffffdfffffeg11/bfffffffffefffffdfffffff7f",
  "ffff9g26/dg20/3fffdfffffff7ffffffffdffffffff7ff9ffffffff"]

/-- Packed bitset 76 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask76 : Nat := sunMask% [
  "g108/bffbg38/bffbfffffbffffffffbg59/eg47/effeffffffff6g11/effeg32/7fffff7g18/ef7fffffe",
  "g26/7g24/dfdg20/bg47/ag11/eg23/ag131/eg50/dffffffffeg26/cg41/6fffff7ff7ffcfffff7g87/ef",
  "ffffeg23/eg29/eg46/7g41/eg23/efffff7g125/7g20/afffff7g47/dffffffffag107/efffffeg260/7g",
  "11/7g15/dg149/dg17/cg29/dfffffeg11/eg23/eg16/bg11/2fffff7dg10/7ffffffcffff7ffffffdffff",
  "eeffffbffffffcffff6eg10/7g12/effff6g132/dg25/dg45/cg28/6g17/eef6fffdffff7ffeg15/dg10/6",
  "g14/efffffffffefeg26/7dg10/7g36/dg23/cg10/eg65/effffffeffffeeg10/eg12/effffeg233/ag47/",
  "eg11/eg11/effeg62/7ffcg14/bffeg23/eg80/ag11/eg23/bg29/7g68/dg11/9ffffffff"]

/-- Packed bitset 77 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask77 : Nat := sunMask% [
  "g108/9ffbg15/dg31/bffffffffbg59/eg59/6ff6ffffffffeffeg38/7g20/7g32/7ff7g21/dfdg62/efff",
  "ffag11/eg23/bg239/7g26/7fffffcfffff7ff7g20/6ff7ff4ff5ffeg21/bg59/eg76/7g41/efffffeg23/",
  "7g140/7g11/7g11/7g26/6ff6ffag23/dg11/eg41/eg23/dg23/eg240/eg19/7ff7ffffffff7fffeg11/df",
  "fff7ef7ff5ff7g242/9bg10/efffff7dg22/7fffffddffff6affffbffffffcfffffeffff4fffff5g12/bff",
  "ff6g132/dg61/4g53/7ffeeg13/eg26/6fffffedf7fffffefffffffffbg29/dg55/eff6efffffffeg80/ef",
  "fffffeffffeeg10/eg17/eg233/eg35/dg11/eg11/eg77/7ffcg14/bg20/dfffffeg21/bg47/dg10/aeg10",
  "/ceffffdfffffeg11/b9g22/7fffff5g32/bg11/bg14/7ffffffff9g11/9ffffffff"]

/-- Packed bitset 78 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask78 : Nat := sunMask% [
  "g111/bg10/caffffdfffffdag10/cfffffeeg16/deg22/efffffcag11/eg17/efffddg10/eeffff5g23/cg",
  "11/6g17/ee6g15/748g15/5f7ffff7g17/4cfff51g22/6g18/88fffd99fffffffff6g12/effff77g10/6ff",
  "fff7efffffeffff77g10/eg11/eg12/7ffffe3fffffbfffff3g125/eg11/dcg16/cg18/dg28/ddffffddg1",
  "0/eg11/eeg10/74ffff76ffffe6ffff7cffff77g41/cfffffdfffffffff6e3g10/bag15/662fff7ffffffe",
  "effff33fffffffffefefffffffff7g12/effffe67ffffbffffff2ffff5g17/7g17/9fffff1g17/9g29/9ff",
  "fffdfffff3ffff776g10/abfff7f7fff7f6ffffeafffffeffff3efff7g13/afffffffff7g12/7fffff62g1",
  "1/eg17/cfff7d5g15/7d2ffffd8fff757g34/dfffff51g11/ag16/dcg28/eeg47/dfffffdfffffeg22/5ff",
  "fff7fffff1fffff9g11/3g11/dg23/5g24/bg28/bbg10/bfffffbg11/bbg34/bbffffbbffff73g15/dddff",
  "f45g10/5f7ffff6ffff51bfffffffffc9bfffffffffeg25/9g117/cfeg11/afffdfffffefafffffag15/dg",
  "11/dg11/eg17/eg17/debg10/aag11/3ffffa6fff5bfffff2afff577g10/bafffffffffeg18/3fffffbbff",
  "ff3g113/66g10/b9fffd5g11/87g10/9dffff5g10/ebafffffffffeg18/88g11/3g16/aeg15/ef2fff5f2f",
  "fff4efff553fffffffffddg10/6g12/eg12/dfffff2fffd4g16/d5g11/3g17/1g10/c9g23/7ffffcag11/3",
  "ffff44g16/57ffffefffff7cg11/cffff77g41/5ffffddfffff7g112/77g22/73g11/bfffffbfffffbg22/",
  "7g18/7g29/8bg15/ecffffeg48/cffffe9bffff9fffffbbg16/99g10/11g16/5cffff9bg10/9ag22/5g17/",
  "b3g16/dfffff7g10/e5ffffddfffff5ffffddg10/cdg29/7ffffddg29/55ffff99fffff7ffffbg11/5g11/",
  "dg23/5fffff77fffff9ffffffff"]

/-- Packed bitset 79 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask79 : Nat := sunMask% [
  "g128/dfffffdeg16/eg18/eg81/7g23/cg65/5g24/dfffffdg41/c8g15/eg42/eg16/eg29/eg150/dcg16/",
  "cg18/dg28/ddffffddg10/eg24/dg65/cfffffdfffffffffeebg27/7fbfff7g13/bfffffffffeg24/effff",
  "eeg17/dg95/dg12/eg15/7fffff7feg35/ag28/eeg51/7ffffffdg41/dg65/eg48/dg34/dg11/dg29/dg23",
  "/dg132/bg33/7ffffffefffffdbfffffffffcdg36/9g117/cfeg15/dfffffefefffffbg27/dg29/eg17/df",
  "bg33/7ffffffeg173/eg17/dg29/dg12/ag28/d8g58/cg16/ddg23/eg12/dfffffffffddg16/ddg29/dg10",
  "/ddg28/dg17/ecg16/7g11/7g12/cg196/7g114/dg58/edbffffdg36/dg35/ag105/cg35/dg30/dfffffdg",
  "23/dg57/"]

/-- Packed bitset 80 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask80 : Nat := sunMask% [
  "g111/bg10/cbffffdfffffdeg34/deg59/eg76/eg18/ag15/7f7g22/5g47/c8fffdd9fffffffffeg12/eff",
  "ff77g10/7fffff7ffffffeffff77g10/eg29/eg12/7g125/eg11/dcg16/cg18/dg34/ddg10/eg11/eeg10/",
  "74fffff7ffffe6ffff7fffff77g41/cfffffdfffffffffeebg11/ag17/7fff7g12/73fffffffffefeg27/e",
  "f7g16/dg35/dg59/dfffff7g126/cfffffdg17/6g53/5g58/eg83/5fffff7fffffdfffffdg23/dg23/5g13",
  "2/bg15/dddffff5g10/7f7ffff6ffffffbg11/bg153/dg13/afffdg13/bg27/dg47/deg11/eg22/5ffffff",
  "effff7g169/eg11/9fffdg24/dfffff7g41/c8g47/7fffdffffff5g16/ddg36/dfffffffffdcg16/d5g11/",
  "7g17/7g35/7ffffceg11/7ffffccg16/57g10/7g12/cffff77g46/ddg209/7g29/cbg16/dffffeg48/cfff",
  "fedbffffdg24/9g11/dg35/ag76/5g11/5g16/cdg29/7ffffddg29/55ffffddfffff7g16/7g11/dg23/5ff",
  "fff77fffff9ffffffff"]

/-- Packed bitset 81 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask81 : Nat := sunMask% [
  "g253/7g23/cg48/eg16/5g72/ag16/eg59/eg264/eg107/eg89/eg268/7g216/bg214/7g23/dbg154/dg17",
  "/dg41/dg83/7g180/eg29/bg29/bg29/bg52/7g23/dg65/dg12/bg28/dbg28/dbg16/eeg16/7g11/7g209/",
  "7bg172/ebg41/bg142/cg35/dg36/bg11/bg69/"]

/-- Packed bitset 82 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask82 : Nat := sunMask% [
  "g231/eg76/e6g16/cag17/7g23/eg46/effffdf9g28/7g29/7g35/7g17/7g125/eg48/dg35/dg10/eg11/e",
  "g23/eg71/ebg11/bg34/73g11/eg29/7g16/dg35/dg53/dg11/7g132/dg17/6fffffcffff77g40/75g28/d",
  "eg29/eg82/5fffff7g11/dg23/dg23/7g132/bg15/dddg15/df7g10/7bg10/dg154/dg13/afffdg29/dg11",
  "/dg60/eg22/dg11/dg168/eeg11/9fffdg30/7g10/efag28/d8g51/dg11/dg11/ddg36/dfffffffffdcg16",
  "/d5g29/7g35/7ffffceg16/ecg16/d7g29/7g41/5ffffdffffff7g203/7g29/ebg70/effffefbg29/9g11/",
  "5g17/cg17/ag81/dg23/cg35/dg118/"]

/-- Packed bitset 83 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask83 : Nat := sunMask% [
  "g111/bdfffffffffcfdfffceffffdfdg16/bg10/efefffdeffffefdfffffffffcfdfffefcg21/ceg41/eg2",
  "2/eg11/dffffffeffffe6g15/baacfffffffffefdffff6eg14/e67effffaeg29/cffeffcffffffffccffff",
  "999fffebfeffeffefffffffffaffffe6fefff3ffffefffffe6fefffffefff7ffffe2feffebfeffffffffef",
  "fffff6fefff7ffffe6ffffbbfffff3g125/eg11/55g17/cffff77ffff6ffffffcg16/c6g10/76ffffddg10",
  "/eg11/effffffceffffdg10/eefffffceg21/efeg10/cg11/cfffffdfffffffffaabg10/bg16/efffffe6f",
  "fffffbffff33g11/efffffffffbfffffef7fffffbfffaf3fffffffffeffffffdfcg16/7efffffdfffffdff",
  "fdfcfffffeg15/dg13/cfffffefffffffffdfffffdg138/deffff5g11/6g11/7g24/effff6effffccffff5",
  "g12/eg22/effffbg11/effffffeg24/eg27/bg29/5fffff5g11/5g11/bfffffbfffffdfffff7g11/7fffff",
  "7fffff5g124/effeg14/ccdefff5fdg10/7dfffffeffff7fffeffefffdfeffd7fdfffffffff45cffffffff",
  "eeg10/e7feg110/bfbg15/efeeg11/eg10/aeffbfffffaffeffffbfffaffeffeffdg10/adffffffffbffff",
  "ffffeff9afcfffffffffeffffdg14/dffceg10/dfffffaffefffbfeffeafeffeffcfffffcfffffdg14/ebf",
  "eg110/efeg10/dffffdg25/dffff7fffff7g24/4fffff7fffcccg28/bg16/dfffffddg22/ddfffffbffffb",
  "ffffff75fffffdfffffffffb9dg22/effffd46eg26/d33ffffafeffffffffdffffffffeffe7fefff7eeffc",
  "62g10/3ffffccfdg14/d6fefffdfdffdffeg11/efff7fffff7fffffffeffeffeffeffcffeffefffffcfff5",
  "ffffddfffffffeg218/ecfefffffffff8ffffeeeefffdg10/efeeg17/efffffeg14/eeeefffeeeffadafff",
  "f9bg35/5dfffffcg10/cg12/effffaefffffcg10/cfffffecg20/8g20/effffffffcffcffdffdffffffffd",
  "g11/cffeffffffffeffffffffdffffffffdfffff9g14/dfffffffff9fffff55ffff9ddfffffdg15/33g10/",
  "dbffff3fdfffffffff77ffff79dfff77fffff9ffffffff"]

/-- Packed bitset 84 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask84 : Nat := sunMask% [
  "g111/bg10/cfffffeeffffdg29/efffffdeffffeg17/eg89/eg23/eg16/bfbg17/6g16/e7fffffeg46/cff",
  "ff9d9g22/efffff6fffff7ffffeg18/7ffffefffffeg11/eg17/efffffbffffff7g125/eg11/ddg17/cg10",
  "/effffffdg29/effffddg22/eg23/eg70/bfbg27/eg18/73g11/eg27/af7g251/dg17/6g11/7g35/cfffff",
  "5g59/eg297/cedffff5g12/7g11/7fffeg35/eeg10/eg113/bg17/efeg27/bfffffag11/afffffeg35/bg1",
  "2/effffdg18/eg10/dfffffag12/effffeg29/eg131/dg36/7g34/cccg75/ddg10/bg23/bfdg27/d66g28/",
  "73ffffeg10/dg18/7efffceeg10/7g23/6g29/7fffff7g10/efffffeg252/dg11/cfffffeg65/efffffdff",
  "fffdg36/7g17/cg41/eg51/eg17/dg11/cg35/9g31/5ffffdg23/7g11/dbg22/7dfffff7fffff9ffffffff"]

/-- Packed bitset 85 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask85 : Nat := sunMask% [
  "g111/bg149/eg65/bg17/7g75/df9g39/eg29/eg11/eg169/7g17/cfffff7g11/eg17/6g135/bg29/eg47/",
  "eg265/dfffff5g23/7g29/6fffffcg41/eg321/cg19/7g11/7fffeg11/dg13/7g21/eg221/bg17/dg29/df",
  "ffffag17/eg29/eg131/dg61/4g99/bfffffff5fffffdfffffffffbfdg27/df6g27/df3g15/dg11/efffff",
  "ffeg87/efffffeg271/eg17/eg41/efffffeg47/7g17/cg35/cfffffeg21/bg29/eg17/dg11/eg11/eg23/",
  "9g31/5g29/bg29/7fffff9g11/9ffffffff"]

/-- Packed bitset 86 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask86 : Nat := sunMask% [
  "g111/bg10/cfffffdfffffdg36/effffeg17/eg89/eg24/7g15/beag10/effffff7g23/eg46/dffff9d9ff",
  "fefffffeg12/efffff7fffff7ffffeffffffeg11/7g10/eg24/7g10/bffffff7g125/eg11/77g17/cg17/d",
  "g28/77ffffddg10/eg11/eg23/eg29/eg40/eebg27/effffffeg11/73g11/eg29/3fffffffffeffffffdg3",
  "5/dg53/dfffffdg138/dg17/6g11/7g41/5g59/eg88/7g59/7g148/dddg17/7g11/7g10/dg154/bg47/bg7",
  "2/eg23/eg10/dg18/eg34/eg115/eg15/dg30/7g41/ddg75/ddg36/dg22/effffd5g28/d7g35/7ffffdg17",
  "/ecg16/d7g29/7g41/5ffffddg226/eg89/bfbg59/cg93/eg29/cg35/9g118/"]

/-- Packed bitset 87 in the quad geo3r01pos z certificate. -/
noncomputable def certificateQuadGeo3R01PosZMask87 : Nat := sunMask% [
  "g111/bdfffffffffefdfffeeffffffdg27/efefffffffffeg17/efcg21/dg42/eg22/eg40/bfbg10/effff",
  "ff6g16/effffffeg51/999ffffbg17/efffff6fffff3ffffeffffff7fefffffefff7fffffafeffeffeg21/",
  "7g11/bfffff7g125/eg11/77g17/cffff77ffff6ffffffeg34/ddg22/eg23/eg29/efeg40/bg27/effffff",
  "7g11/33g11/eg39/effffffdfdg16/7ffffffdfffffdfffdfdg57/dg138/dfffff5g23/7g35/ccg17/eg46",
  "/eg24/eg63/7g11/7g11/bfffffbg178/dfdffff5g12/7g11/7g167/bg17/eg12/eg11/eg23/efffffdg11",
  "/dg17/eg15/eg19/dfffeg10/dfffffaffefffbfefffefeg17/dg14/ebfeg128/dg30/7fffff7g150/dg22",
  "/effffd6g28/d3g35/7feg39/6g13/eg11/efff7fffff7g10/effeg17/eg17/eg236/eg20/eg17/eg29/eg",
  "46/7ffffffcg10/cg18/eg22/ecg20/9g29/cffcg14/dg11/effeg32/9g118/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R01PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R01PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R01PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R01PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R01PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R01PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R01PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R01PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R01PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R01PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R01PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R01PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R01PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R01PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R01PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R01PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R01PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R01PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R01PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R01PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R01PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R01PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R01PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R01PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R01PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R01PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R01PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R01PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R01PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R01PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R01PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R01PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R01PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R01PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R01PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R01PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R01PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R01PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R01PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R01PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R01PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R01PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R01PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R01PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R01PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R01PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R01PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R01PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R01PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R01PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R01PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R01PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R01PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R01PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R01PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R01PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R01PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R01PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R01PosZMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R01PosZMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R01PosZMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R01PosZMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R01PosZMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R01PosZMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R01PosZMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R01PosZMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R01PosZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R01PosZMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R01PosZMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R01PosZMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R01PosZMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R01PosZMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R01PosZMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R01PosZMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R01PosZMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R01PosZMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R01PosZMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R01PosZMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R01PosZMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R01PosZMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R01PosZMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R01PosZMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R01PosZMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R01PosZMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R01PosZMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R01PosZMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R01PosZMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R01PosZMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [69881, 25275, 8098, 228151, 69909, 94135, 154021, 115820, 118157, 45684, 25576, 70017, 166038,
    31679, 266582, 28398, 47614, 51745, 130974, 100220, 51770, 145167, 272, 27433, 8291, 31704,
    51651, 203177, 20533, 118593, 184050, 8541, 79303, 118533, 150866, 154550, 245805, 136061,
    175171, 51992, 197443, 116028, 166073, 193246, 258821, 74799, 184927, 206560, 85311, 203249,
    45948, 1181, 1014, 27694, 21158, 9188, 76854, 9562, 217576, 203393, 48556, 120356, 203336,
    21685, 1493, 175196, 1001, 145679, 203357, 9149, 1681, 108593, 216875, 165468, 228872, 95192,
    36565, 33199, 9941, 110001, 1545, 110368, 45976, 96062, 52772, 59859, 104525, 50825, 142667,
    76905, 241860, 116811, 95991, 207816, 204121, 266602, 74762, 20980, 174722, 70607, 91509,
    93082, 231801, 247962, 9230, 29429, 47217, 21432, 9603, 28924, 216258, 184948, 219289, 110272,
    154783, 120277, 198703, 168832, 9823, 198767, 52567, 198656, 118214, 100617, 203371, 169535,
    136094, 2241, 122407, 61974, 206630, 118286, 119095, 77508, 266614, 71918, 61541, 10606,
    48862, 70703, 224498, 131165, 169217, 145995, 218964, 96338, 244432, 165511, 46057, 245914,
    146129, 2398, 151499, 207409, 37235, 219439, 61115, 2419, 3554, 152119, 29600, 10190, 131481,
    104703, 138547, 224450, 72690, 112114, 217707, 163432, 97026, 105000, 142580, 83938, 203672,
    12989, 131791, 11634, 60690, 93543, 154375, 207361, 266628, 198873, 259498, 1940, 84849,
    32481, 22966, 166613, 21730, 1745, 60895, 204963, 109438, 189735, 104626, 198974, 3282, 53162,
    77447, 11701, 204473, 79701, 196397, 36217, 193465, 11719, 95636, 29243, 3371, 91540, 171987,
    92576, 266651, 10531, 23127, 10648, 166677, 62040, 185405, 96930, 172414, 116540, 23411,
    169063, 131498, 86015, 124908, 111020, 194291, 266667, 109594, 181022, 175457, 119201, 112258,
    12171, 208289, 151626, 62537, 72852, 77655, 4343, 97469, 158674, 5049, 168431, 266676, 130013,
    266697, 132006, 61813, 257286, 199746, 27636, 101011, 12838, 102178, 55608, 224697, 132031,
    11626, 77802, 55703, 55725, 61864, 31976, 141303, 124152, 168372, 1963, 60543, 75203, 13022,
    27610, 240213, 110871, 171978, 41204, 173752, 166173, 214285, 11732, 22363, 102795, 199501,
    123180, 96391, 86396, 105024, 80904, 158526, 111472, 199241, 131641, 53801, 41307, 13807,
    186044, 219392, 3796, 3815, 206113, 53889, 124750, 237817, 266715, 61634, 40862, 205797,
    116666, 218714, 207434, 152473, 128379, 13518, 246283, 12541, 175802, 62716, 151688, 97473,
    199677, 168891, 27950, 36036, 34370, 204207, 203456, 86111, 207731, 142562, 63541, 12820,
    41549, 29979, 63995, 73062, 12874, 5107, 14042, 56108, 55690, 83957, 122059, 151799, 198033,
    205021, 152011, 266723, 80870, 198093, 147492, 13028, 146850, 111369, 128428, 172392, 116614,
    218494, 188490, 138662, 97258, 147589, 207340, 111147, 81106, 102148, 151667, 144699, 81136,
    105328, 23624, 266744, 266761, 108044, 55670, 155384, 224713, 141709, 229641, 132152, 125027,
    14154, 205180, 158984, 244059, 23780, 175915, 266768, 82080, 186221, 266796, 219172, 266802,
    97996, 222233, 266827, 5482, 266834, 47531, 266859, 266868, 106168, 84215, 65410, 228454,
    266886, 14930, 23954, 266901, 266921, 266937, 191851, 220145, 46562, 233150, 204237, 154248,
    188651, 47547, 5827, 139699, 34573, 157090, 209256, 170104, 174220, 170125, 170138, 144262,
    266954, 266971, 106539, 266980, 172904, 112741, 194747, 216597, 172927, 266999, 236007,
    267014, 66264, 267029, 267043, 267065, 267078, 186678]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [267103, 73614, 88354, 231093, 186779, 267113, 267135, 186827, 267140, 220259, 113030, 220330,
    267164, 267177, 248440, 267188, 267209, 267231, 267232, 140097, 250526, 266126, 267255,
    267274, 267295, 261396, 267307, 267312, 267333, 16387, 136153, 267349, 267371, 7110, 31208,
    113693, 267382, 226596, 161006, 170738, 262341, 182688, 126524, 267404, 56966, 267413, 73804,
    251049, 113873, 170862, 170870, 189475, 161234, 190901, 267437, 16715, 57130, 267455, 201594,
    57307, 136905, 161525, 231233, 231250, 201754, 7641, 267467, 207750, 267476, 210128, 168320,
    44400, 267491, 203977, 17185, 207772, 223280, 114634, 234104, 129767, 177667, 267509, 195754,
    38299, 244522, 221053, 267521, 267536, 170999, 171012, 157307, 267559, 68367, 228736, 212047,
    149813, 222314, 267579, 267587, 17682, 44816, 141085, 267605, 156052, 267628, 267644, 267655,
    267668, 267690, 187923, 202261, 267699, 267721, 202326, 252244, 119649, 171251, 92666, 267733,
    101890, 68658, 228757, 267754, 90493, 167729, 127348, 252067, 251440, 267771, 202480, 247475,
    247504, 95584, 267787, 267795, 258617, 81770, 267809, 267830, 267849, 207876, 244326, 69316,
    207620, 45197, 267869, 216098, 49325, 216122, 196172, 19221, 213873, 227688, 216136, 222138,
    267882, 222148, 267892, 267904, 107165, 171598, 249127, 150328, 190439, 46940, 267925, 190476,
    150430, 253220, 210980, 207660, 203018, 204066, 267945, 267967, 99968, 45477, 121631, 80204,
    256525, 267971, 267996, 268010, 268025, 203096, 268037, 171773, 153955, 58906, 268051, 241611,
    268069]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 20088, 49892, 49430, 28282, 27249, 28288, 58931, 25526, 35518, 25461, 203152, 145124,
    198459, 203184, 198464, 92703, 691, 95805, 198524, 203213, 203219, 75912, 79830, 70450, 51951,
    35919, 157546, 25488, 399, 70076, 25601, 31822, 35880, 50805, 247936, 25837, 8704, 189000,
    32878, 8481, 102336, 82897, 82281, 59198, 156826, 76884, 81923, 207313, 309, 27443, 8574,
    59410, 80263, 145563, 22181, 102384, 59076, 110364, 33287, 198653, 1670, 74743, 1374, 905,
    52280, 247980, 108852, 139014, 22739, 104131, 245997, 52360, 50887, 39665, 96255, 35941,
    82452, 116079, 3116, 204129, 1656, 119838, 70515, 29146, 145946, 156451, 168148, 206707,
    72406, 218697, 94199, 192749, 48623, 47456, 40160, 96304, 91566, 146198, 94654, 147508,
    204188, 124632, 268087, 107943, 185412, 37659, 61746, 33004, 79755, 199433, 203317, 21336,
    52372, 9677, 82917, 70901, 9060, 50925, 71693, 26345, 110307, 9124, 131122, 100600, 52671,
    25862, 151787, 22196, 60745, 77421, 32501, 35691, 137218, 82476, 175409, 2188, 203555, 74948,
    23050, 129861, 207394, 40159, 30203, 49606, 48840, 131588, 249295, 10214, 35698, 53626, 29628,
    55810, 163531, 239502, 105265, 40292, 135468, 35270, 158409, 72886, 199352, 158795, 169427,
    199724, 203654, 203445, 156488, 48712, 116705, 122222, 4491, 11572, 63629, 118394, 203480,
    268107, 35782, 207505, 203700, 73333, 155534, 204209, 200663, 141919, 200735, 203770, 106565,
    134425, 153433, 201847, 195719, 126965, 204005, 81679, 202111, 206929, 255664, 266199, 7943,
    266260, 215810, 268125, 202830, 268131, 244552, 268153, 248114, 197930, 162889, 268169,
    115583, 180239, 115625, 19818, 162921, 268187, 135280]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [51547, 51840, 70589, 27362, 49484, 48539, 71007, 92310, 52685, 95268, 20414, 47116, 75843,
    192764, 60023, 21358, 25641, 118175, 85473, 50159, 129955, 248108, 85678, 100582, 97658,
    174003, 63608, 199416, 63723, 203753, 203787, 101199, 215648, 268202, 104051, 268210, 248080,
    115660, 204081]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27240, 74550, 109792, 664, 25934, 35562, 59064, 9734, 51840, 206501, 70589, 32269, 92310,
    184393, 84838, 84908, 182271, 2434, 82231, 20414, 192764, 26054, 198776, 25641, 118161,
    141231, 85473, 60708, 198911, 207838, 204149, 248108, 181732, 26669, 145033, 124513, 97658,
    63608, 199416, 63723, 268236, 42271, 203787, 215648, 104051, 268252, 268210, 115660]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [51547, 204097, 248209, 48333, 51840, 8867, 27362, 48539, 92310, 228188, 52685, 45811, 95268,
    59777, 4681, 75843, 245979, 60023, 118161, 77128, 28743, 85473, 207165, 240192, 50159, 74932,
    129955, 183767, 97658, 199420, 63723, 101199, 268257, 248080]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [204097, 35562, 228188, 206501, 51840, 70589, 49484, 27362, 192764, 52407, 84838, 926, 60708,
    83546, 166531, 40798, 63411, 120805, 4681, 75843, 121687, 118161, 141231, 28743, 74841, 50159,
    49598, 207838, 129955, 248145, 26669, 199105, 193505, 40334, 124513, 199420, 268282, 126979,
    265066, 268298, 227808, 268210]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [20088, 49892, 75785, 58931, 25461, 35562, 145124, 198459, 35518, 25478, 25526, 51815, 82231,
    198464, 85103, 59039, 32269, 51606, 203223, 70450, 198524, 212079, 59076, 51951, 691, 203151,
    664, 59396, 25374, 184393, 309, 154320, 50805, 189000, 75903, 32878, 8495, 399, 25934, 214143,
    123602, 36424, 206501, 47167, 8574, 82897, 75032, 104131, 192764, 84838, 205992, 22151,
    171950, 22181, 151787, 9734, 48095, 27360, 102903, 81927, 70589, 79683, 168126, 118619,
    130999, 137054, 70199, 141190, 110364, 21110, 213636, 198815, 145563, 166057, 131029, 70515,
    9925, 26054, 50925, 52633, 102840, 141231, 1670, 74841, 48427, 216331, 247980, 91566, 108852,
    33287, 104602, 198653, 198628, 70933, 8928, 71693, 70948, 228316, 91357, 100600, 28885, 70857,
    52280, 2188, 3443, 142900, 207394, 182271, 259580, 248108, 96304, 146298, 163531, 222380,
    139014, 112495, 158140, 29991, 39665, 80263, 70868, 184477, 79211, 1127, 26345, 8977, 102825,
    116079, 3116, 1656, 168148, 206707, 60708, 50159, 168455, 138513, 83447, 40440, 82476, 207838,
    268305, 203578, 10137, 2379, 175627, 136102, 199171, 80609, 26669, 152153, 123643, 82298,
    124632, 268322, 55810, 91441, 53696, 78031, 172067, 54824, 129385, 244593, 40798, 193505,
    199340, 204344, 61746, 158111, 143493, 207468, 22039, 48712, 71169, 63596, 146632, 79755,
    199416, 48722, 50887, 96255, 27670, 48505, 9060, 35902, 9124, 203500, 120638, 77421, 71773,
    32501, 154858, 198911, 4795, 60552, 124027, 198940, 175409, 222193, 124253, 11018, 10347,
    158187, 151440, 53375, 11104, 76245, 61067, 168298, 222713, 74948, 23050, 129861, 246351,
    168990, 155233, 30203, 10579, 49606, 48840, 35698, 10698, 173883, 75452, 119154, 219605,
    118714, 163555, 268344, 199836, 97021, 62130, 219645, 208276, 11410, 112179, 163451, 157955,
    111455, 169313, 54783, 175643, 214231, 37007, 29350, 62456, 49002, 40292, 145033, 158409,
    4986, 206585, 205809, 2849, 4312, 82042, 163723, 199352, 185412, 37659, 221781, 63481, 72985,
    199682, 169427, 154168, 96708, 199724, 203654, 112503, 203445, 169648, 96802, 74995, 199771,
    211969, 87164, 11601, 116742, 83916, 203480, 124115, 176228, 78423, 268236, 207505, 200478,
    159653, 159668, 159686, 176425, 169893, 73333, 200513, 200585, 170004, 148363, 141919, 268367,
    193717, 200774, 203770, 106565, 268378, 200836, 221928, 205390, 222266, 130052, 56301, 231773,
    226576, 89130, 268386, 268414, 177539, 134425, 201821, 126979, 149483, 201909, 17272, 204005,
    221083, 201968, 222093, 89950, 44597, 227110, 202111, 206929, 234232, 7933, 266197, 7943,
    141100, 156095, 127270, 106594, 202339, 216774, 90372, 268419, 213998, 207643, 268433, 202838,
    19165, 268298, 216154, 227808, 101986, 244552, 165336, 268463, 268252, 268471, 268487, 268505,
    79093, 118139]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 204273, 49430, 27249, 20315, 76676, 115781, 25601, 8704, 92703, 95805, 70528, 203213,
    75912, 47116, 59198, 74743, 82281, 84908, 92310, 59064, 27443, 28833, 35941, 77128, 145946,
    72205, 70076, 20414, 71209, 21679, 27555, 168283, 198685, 82452, 131122, 104214, 52821, 52671,
    216883, 86230, 47456, 239502, 78212, 155295, 124513, 22739, 158795, 152568, 156488, 148284,
    268517, 153433, 205651, 17213, 207786, 268153, 202938]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26, 51548, 204273, 76676, 49484, 25601, 20105, 26313, 70174, 109785, 27376, 28833, 47116,
    207702, 39395, 52821, 59887, 102164, 92310, 59064, 20414, 145946, 154697, 154940, 147210,
    148286, 207863, 202067, 202938]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 28282, 28288, 49430, 20105, 204097, 203152, 75810, 203192, 95805, 203213, 228188, 79830,
    26313, 8704, 157546, 92703, 35880, 249731, 75912, 25601, 38807, 74743, 27443, 20414, 49484,
    25837, 59198, 35941, 1890, 28743, 82281, 145946, 218697, 70076, 131122, 118161, 52671, 22196,
    72406, 60745, 94199, 35691, 72552, 86131, 83546, 199195, 214206, 40159, 26210, 131588, 53626,
    239502, 63411, 34345, 124513, 158795, 11572, 72382, 176388, 153433, 195719, 126965, 7820,
    268153, 197930]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [51548, 204273, 20105, 35146, 192675, 76676, 20867, 228188, 59198, 59064, 49484, 25837, 27441,
    48370, 174845, 70174, 94501, 39576, 53123, 1890, 59887, 165803, 228267, 203213, 36379, 207702,
    71067, 84877, 59601, 1576, 130483, 85499, 268538, 77942, 1809, 77088, 180651, 121429, 77988,
    207852, 259531, 154940, 62060, 268558, 86321, 131613, 91604, 96414, 185168, 104748, 219054,
    147210, 170730, 268560, 170918, 16620, 173218, 268576, 98939, 197930]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 51547, 20088, 49892, 49430, 28282, 204097, 203192, 58931, 203152, 75810, 92703, 145124,
    48489, 8867, 27333, 51840, 35880, 95805, 31822, 203213, 59244, 399, 228188, 25837, 247936,
    75912, 59410, 75843, 248209, 49484, 8481, 27362, 48539, 35919, 104131, 59184, 102384, 9003,
    59587, 1568, 95268, 25862, 74743, 166061, 232558, 4681, 23703, 199420, 33287, 59626, 8962,
    218179, 145563, 28743, 246197, 192749, 26252, 96323, 219581, 112495, 22038, 152568, 248764,
    120805, 29991, 124846, 165562, 61853, 21336, 245997, 50887, 96251, 52372, 249180, 50925,
    71693, 26345, 71220, 9124, 52633, 118161, 100600, 204129, 22196, 145946, 207165, 50159, 60745,
    102858, 60503, 218697, 1975, 199142, 82476, 151408, 48623, 2188, 129955, 2219, 175627, 151276,
    236585, 223378, 72637, 248145, 247980, 252503, 166531, 91566, 146198, 94654, 154967, 30203,
    72663, 167188, 131588, 224365, 10718, 55802, 55810, 74969, 169431, 183767, 136135, 203654,
    111924, 112503, 199367, 109492, 246173, 48712, 93529, 216919, 174003, 147375, 11572, 94738,
    118394, 4734, 73333, 268597, 246544, 170022, 268622, 268632, 142750, 139672, 159912, 268641,
    148428, 203770, 206929, 268659, 268257, 19567, 183466, 197930, 150551, 248554, 115625, 162921,
    150668, 36115]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [47941, 28288, 76687, 70214, 74662, 198464, 26032, 299, 79629, 48333, 48370, 79830, 35518,
    189000, 223954, 77128, 81923, 926, 8574, 738, 102336, 95254, 198653, 60023, 80263, 52508,
    1670, 156826, 29113, 70515, 156451, 137218, 218739, 120505, 156488, 73077, 203480, 101199,
    248114, 180239]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [28288, 51951, 70214, 26032, 74662, 230865, 92366, 79830, 154334, 189000, 102336, 35518, 223954,
    80263, 1670, 38807, 22181, 81923, 239914, 29941, 73077, 70076, 8574, 245979, 110364, 192764,
    92384, 198653, 39665, 8928, 128304, 84838, 119838, 70515, 168148, 83546, 203555, 214206,
    40155, 110812, 26669, 26210, 108848, 268087, 33004, 156488, 93821, 83916, 203480, 268677,
    202111, 255664, 249758, 162889, 180239, 19818]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47941, 28288, 27249, 76687, 103, 32348, 248630, 48370, 79629, 48333, 299, 77128, 48427, 154334,
    738, 95254, 198649, 80262, 123882, 156826, 29113, 9458, 70515, 156435, 137218, 190609, 26152,
    197088, 156488, 224963, 268692, 249708, 180239]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [47941, 27315, 76687, 192675, 92366, 230865, 223954, 48370, 102336, 299, 35518, 154334, 38807,
    22181, 81923, 70515, 35186, 116215, 198649, 80263, 109965, 8928, 8977, 102825, 228316, 59601,
    29113, 84838, 156435, 158140, 102165, 158729, 224963, 93821, 77782, 37779, 73077, 203480,
    268677, 268706, 268731]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [28282, 58931, 49430, 35562, 204097, 92366, 203152, 25374, 123596, 228188, 95805, 203213,
    203151, 25478, 51951, 203223, 192675, 70450, 47167, 154320, 75912, 32878, 664, 51904, 26313,
    59396, 75032, 28511, 244405, 8977, 230867, 223954, 222164, 247936, 141190, 228198, 84838,
    145449, 28743, 25837, 123602, 59601, 50887, 80263, 53123, 1890, 1576, 3116, 22181, 206501,
    76869, 109887, 92384, 223834, 118161, 92725, 240489, 95823, 104131, 8481, 104602, 70868,
    109965, 168748, 211916, 166057, 131031, 49484, 110364, 192764, 102825, 35941, 221577, 81923,
    95942, 59184, 21336, 93389, 198649, 8928, 1656, 241880, 214154, 235549, 100308, 228279,
    118619, 52280, 108848, 52360, 102840, 91357, 38807, 28613, 221560, 228267, 70515, 35186,
    83447, 116441, 142900, 146198, 231825, 224365, 137840, 232558, 29991, 245979, 184477, 26054,
    71220, 204129, 239914, 50159, 154858, 192749, 268305, 85643, 95529, 83546, 203578, 207394,
    94654, 55810, 146298, 96323, 53696, 224573, 219645, 96414, 54824, 175643, 224818, 146632,
    83916, 4681, 23703, 199420, 48505, 59716, 70969, 60745, 102852, 218697, 35691, 151871, 40440,
    124027, 72552, 198940, 207838, 40010, 128321, 222193, 242030, 135360, 151440, 53375, 121429,
    257712, 144104, 39930, 2211, 246225, 168990, 10579, 167188, 53626, 26252, 55802, 239379,
    230260, 75452, 86321, 131613, 158225, 175448, 268344, 97021, 71542, 72712, 63151, 37007,
    62167, 97125, 92877, 158059, 29792, 221620, 240818, 124376, 221633, 129385, 63411, 193505,
    222380, 175365, 117413, 139014, 112495, 22038, 203654, 112503, 248764, 71169, 29941, 120805,
    93821, 118382, 37779, 22943, 94738, 72382, 14056, 4734, 77364, 131089, 219326, 83409, 1975,
    71773, 248341, 146722, 124008, 4795, 60552, 4819, 37195, 143065, 40033, 158187, 83506, 33638,
    207094, 207344, 268743, 91432, 110674, 71304, 168298, 34023, 168467, 30203, 26210, 10164,
    10214, 172334, 55839, 194109, 55883, 163451, 54783, 135435, 32955, 167298, 37018, 165868,
    158351, 94693, 55054, 80718, 62300, 138714, 199107, 63366, 62456, 268764, 124472, 50266,
    141626, 35270, 158409, 83239, 63917, 175711, 34345, 40334, 130809, 223090, 158140, 136135,
    246173, 256300, 216919, 122222, 147375, 239942, 4599, 199401, 50339, 208639, 203480, 124115,
    4748, 268781, 268798, 109027, 125064, 268800, 200081, 268824, 97980, 225585, 220009, 220023,
    132711, 268845, 268859, 207505, 176388, 268867, 233045, 148363, 257993, 142750, 159912,
    160052, 268677, 268378, 268885, 265642, 125690, 231763, 181601, 268898, 242826, 240318, 6995,
    170694, 135614, 170734, 251008, 268921, 170918, 16642, 114007, 233912, 114111, 161439, 57446,
    153433, 268941, 17148, 50623, 201821, 24687, 195719, 126979, 243208, 223306, 149518, 268956,
    90264, 268971, 90372, 243496, 119666, 268419, 74211, 227365, 38486, 268979, 269007, 268298,
    196188, 227808, 268153, 214031, 101584, 183466, 197930, 123413, 162921, 36115, 269016, 268185]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26, 20088, 49892, 198459, 25526, 203192, 145124, 25382, 198516, 92703, 691, 82231, 27333,
    70214, 157546, 82897, 27362, 82281, 59076, 102336, 74743, 35518, 70100, 51840, 35880, 145563,
    205992, 189000, 8574, 248209, 59626, 70589, 180375, 213636, 50925, 116079, 52633, 52671,
    110034, 224192, 60708, 214206, 399, 33287, 154798, 26345, 9124, 131122, 116129, 141231,
    100600, 102384, 74841, 145946, 77421, 94199, 82476, 48623, 175409, 107618, 86837, 129861,
    246351, 182271, 110812, 247980, 48840, 131588, 124632, 135468, 144573, 82042, 185412, 37659,
    61746, 169431, 154168, 203445, 48712, 11572, 79755, 118394, 147916, 250124, 268236, 73333,
    200513, 148284, 268597, 246544, 200663, 268622, 139672, 141919, 268367, 268641, 203770,
    134425, 201847, 126965, 149483, 201909, 202111, 206929, 166427, 255727, 268659, 207643,
    244552, 268463]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [20088, 75785, 49892, 20105, 145124, 198459, 25526, 35867, 82231, 35146, 35518, 198464, 138003,
    115847, 691, 51606, 59076, 75803, 75903, 82897, 204290, 70100, 48370, 214143, 269028, 181515,
    116129, 9734, 130999, 205992, 70199, 36424, 213636, 70818, 168126, 180375, 259580, 248108,
    108562, 8574, 1127, 26345, 145471, 171950, 9124, 228316, 141231, 59887, 70589, 130483, 79955,
    243896, 85824, 175627, 110534, 199171, 110812, 269053, 244593, 4312, 116215, 48722, 33287,
    21349, 39665, 52372, 10053, 49559, 151084, 60708, 168455, 77421, 253947, 82476, 182009, 85867,
    10137, 110741, 129861, 246351, 80609, 247980, 247994, 48840, 124632, 217308, 11410, 112179,
    29350, 26893, 269065, 205809, 2849, 179034, 199340, 82042, 61746, 83294, 154168, 199724,
    253835, 48712, 49090, 87164, 11601, 269085, 232856, 269101, 268236, 148086, 191741, 73333,
    200513, 164430, 141919, 269106, 122703, 226576, 268414, 17273, 260244, 202111, 166427, 141100,
    156095, 127270, 106594, 268433, 234638, 101986]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20088, 20148, 49892, 27333, 145124, 25382, 51606, 35518, 20304, 691, 25783, 228174, 91137,
    135844, 45712, 123725, 203192, 92703, 204533, 157546, 299, 48370, 115888, 27362, 95860,
    229172, 25862, 74743, 70180, 142163, 128304, 51840, 9003, 52519, 248209, 213636, 36605, 26345,
    145471, 59626, 33973, 145563, 269130, 130483, 36528, 180375, 108562, 75843, 399, 138209,
    52671, 71700, 20898, 198737, 239361, 110034, 224192, 151350, 48623, 175409, 131588, 40595,
    130443, 40925, 12518, 4616, 33287, 82916, 60372, 49559, 47357, 9124, 92492, 70948, 131122,
    228316, 151230, 151084, 100600, 145002, 216240, 9458, 156435, 258736, 60503, 77421, 141462,
    61230, 29503, 254048, 203539, 223979, 137311, 165849, 151276, 246337, 236585, 23080, 229532,
    248145, 247980, 184460, 269053, 157941, 55896, 269141, 62130, 111455, 62151, 245123, 239452,
    135468, 146404, 138782, 203453, 199367, 48712, 93529, 49090, 11572, 77782, 118394, 231525,
    97954, 269158, 225563, 14787, 181200, 256479, 250145, 73333, 148284, 268597, 246544, 106401,
    268622, 139672, 268706, 170346, 68151, 126965, 149483, 17273, 269175, 239774, 207643, 101458,
    244552, 115625, 120263, 268731, 150729]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [20088, 20148, 25526, 138003, 27333, 115847, 25382, 145124, 123725, 35518, 109762, 35867, 92703,
    115798, 121679, 25783, 75903, 8687, 52025, 157538, 70397, 47980, 70180, 33493, 100248, 59076,
    142163, 921, 115879, 48370, 115888, 145471, 59646, 9157, 130483, 181515, 70100, 20867, 59279,
    116129, 33969, 141231, 145002, 180375, 100625, 268080, 4616, 8574, 1127, 70589, 79955, 243896,
    60708, 51192, 223979, 124632, 130443, 269141, 104988, 269065, 144573, 82042, 240586, 77782,
    108562, 21349, 138209, 82916, 60372, 49559, 36605, 198813, 70948, 228316, 71700, 257325,
    237499, 138903, 145771, 144614, 33792, 203539, 3340, 53427, 85824, 86837, 54461, 246351,
    80609, 23080, 22404, 247994, 54672, 11913, 231453, 111419, 165774, 132048, 185168, 111455,
    245123, 26893, 199340, 204344, 199367, 169502, 49090, 21632, 11572, 183783, 11601, 79754,
    118394, 61843, 269158, 65278, 106401, 268622, 164430, 122703, 66381, 43851, 43977, 17273,
    202111, 215799, 269199, 127207, 216774, 269201, 269227, 79017, 234638, 180239, 19818, 120263,
    268731]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [51548, 35867, 85103, 80361, 123596, 154023, 198464, 211141, 192675, 25478, 145153, 25488,
    70100, 75903, 20588, 26313, 59076, 154334, 130974, 48370, 28340, 141190, 75032, 116014, 20705,
    51904, 49484, 8574, 36638, 20867, 94174, 109828, 198537, 8481, 70174, 59279, 52025, 121679,
    115973, 75835, 206562, 36424, 59343, 35600, 100248, 214141, 51963, 9053, 121698, 150930,
    59306, 222339, 196962, 217555, 47191, 193246, 168832, 203363, 104606, 91321, 8991, 151787,
    174845, 166057, 49559, 221577, 204121, 76158, 1088, 33599, 96255, 93352, 145449, 22181, 33573,
    221549, 9613, 131089, 222691, 230820, 100304, 70515, 52280, 145665, 10053, 198628, 59716,
    91357, 77051, 165468, 214154, 128988, 116044, 35186, 154783, 1656, 216867, 76905, 39576,
    27414, 116129, 9317, 118214, 26345, 36565, 203249, 53123, 141231, 95516, 40394, 269244,
    269261, 179014, 71253, 138527, 60552, 51194, 61924, 144614, 205017, 77088, 211224, 265514,
    85867, 204175, 136080, 207852, 2255, 74948, 30103, 53521, 246225, 10137, 142900, 2419, 173966,
    54519, 3571, 10552, 110953, 249295, 91283, 36876, 269273, 104703, 60681, 266628, 50159,
    141303, 83403, 104609, 83417, 154858, 124008, 109438, 207824, 204713, 75211, 86164, 181905,
    268305, 85643, 204456, 93593, 154885, 213655, 158187, 196379, 146059, 33699, 83506, 135360,
    207094, 29525, 72607, 144104, 3369, 11096, 54386, 61319, 85824, 63071, 266405, 61067, 222713,
    156760, 145839, 2338, 234929, 203578, 154697, 77508, 135335, 168990, 53044, 258780, 241935,
    26669, 10579, 199203, 231825, 102079, 169299, 108848, 146298, 108618, 36929, 102883, 268558,
    199514, 204785, 219054, 188339, 175338, 87280, 55999, 219484, 169427, 147238, 79743, 87164,
    11601, 30645, 32588, 60708, 31976, 83447, 40440, 124027, 246036, 86131, 182009, 221648,
    218964, 10308, 40010, 53154, 197074, 269282, 204477, 221720, 121429, 198093, 29243, 95529,
    168302, 151499, 80503, 185112, 61476, 80609, 219437, 55766, 222409, 74969, 75436, 31855,
    120706, 131613, 224450, 216342, 199491, 222416, 29314, 82506, 55865, 81975, 224573, 96414,
    185168, 157955, 169321, 269305, 29350, 185194, 92877, 83636, 83181, 91623, 216909, 12212,
    199654, 62257, 128363, 221633, 30451, 40258, 181027, 80938, 83715, 230512, 214355, 147571,
    22653, 163993, 221781, 147186, 259316, 111875, 86712, 245054, 91713, 199730, 71169, 158450,
    199756, 72315, 72347, 97721, 269325, 47818, 37142, 147414, 87385, 41814, 11626, 138872, 5160,
    269336, 188405, 203317, 55703, 26291, 269355, 40033, 38954, 26502, 157904, 75452, 86366,
    121517, 62076, 30277, 23411, 33820, 91604, 54783, 13788, 117028, 229370, 124314, 37007,
    183725, 184593, 158260, 12101, 41672, 78052, 37018, 37442, 136965, 158351, 222669, 55054,
    230714, 2694, 244019, 167246, 260418, 55299, 189960, 158620, 12335, 259614, 219507, 86624,
    269365, 12820, 123479, 146567, 56057, 182340, 112010, 32571, 73060, 199401, 132031, 22943,
    87172, 138891, 4681, 172651, 165566, 14056, 83365, 122059, 261260, 261389, 118712, 85982,
    172048, 3798, 13369, 174929, 143493, 154406, 184637, 97737, 131538, 30680, 32114, 218281,
    231845, 242286, 257027, 105488, 32592, 219740, 269383, 166811, 253580, 269403, 269419, 200029,
    237913, 105577, 269439, 269453, 200051, 269469, 101124, 216488, 144344, 237137, 87644, 92887,
    167407, 221886, 200127, 242352, 164197, 269481, 141825, 216526, 269490, 269505, 81310, 84071,
    5275, 105900, 269530, 191585, 159337, 164229, 269536, 249230, 132521, 105951, 221897, 105983]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [200337, 167502, 249556, 266886, 169873, 259459, 23954, 269562, 182541, 106337, 159839, 220140,
    148363, 143949, 132910, 27009, 184119, 269568, 200735, 34573, 109715, 269591, 269612, 160048,
    269106, 160088, 200736, 269625, 200760, 200775, 214980, 101865, 66001, 244116, 112743, 174987,
    122703, 221928, 262008, 205368, 33083, 220193, 205403, 267078, 246666, 226004, 66324, 88354,
    181615, 186796, 245017, 223989, 197767, 179615, 220269, 269636, 144821, 269652, 269670,
    269692, 269711, 164578, 269723, 269739, 245714, 269748, 160449, 248979, 43019, 269767, 196627,
    269787, 113054, 66518, 117520, 269805, 6316, 269809, 194975, 125957, 43280, 269830, 269855,
    50406, 219015, 113175, 249593, 226281, 269861, 50434, 269878, 192149, 246826, 248045, 43585,
    133650, 197821, 43671, 201303, 261296, 88773, 16170, 269902, 269917, 269935, 261312, 160671,
    133758, 222273, 88822, 177349, 173129, 32647, 259976, 126431, 261415, 7103, 136153, 28179,
    67333, 31206, 133839, 43989, 149170, 269941, 173146, 269957, 262341, 161036, 33117, 95771,
    269974, 269998, 270011, 89080, 270029, 187389, 270037, 262383, 242993, 270049, 166002, 209917,
    195409, 270071, 270080, 252491, 174491, 270099, 247181, 134084, 218073, 187457, 270119,
    270135, 270145, 201569, 270167, 16769, 270183, 222035, 16900, 57426, 187529, 161590, 44110,
    244203, 195615, 7479, 205616, 270206, 34757, 114397, 217421, 270220, 270232, 270253, 270262,
    119501, 270283, 270290, 270312, 270332, 270338, 89955, 221103, 270361, 270373, 270397, 259248,
    149703, 260284, 174554, 153672, 222314, 270409, 90186, 270425, 261375, 177893, 270445, 202174,
    44740, 268202, 74100, 57940, 195884, 270458, 157335, 270466, 270480, 270508, 215799, 268956,
    78825, 90264, 268971, 202199, 267605, 157389, 177976, 270523, 197436, 267655, 161933, 270529,
    270554, 270565, 127270, 127281, 202324, 184362, 270583, 68609, 270593, 90372, 202359, 230078,
    178042, 270614, 270636, 270640, 128810, 202470, 270664, 270683, 184806, 38486, 215891, 270691,
    167827, 259205, 270719, 162336, 167855, 268989, 267787, 262912, 58518, 247573, 270732, 270737,
    258617, 270759, 270769, 192452, 127639, 270789, 217649, 270806, 223896, 119977, 117967,
    270822, 202656, 270835, 196814, 24900, 270853, 153728, 270870, 178256, 69212, 150156, 202780,
    270888, 207611, 196096, 265373, 213915, 19492, 76624, 268252, 150353, 270908, 19575, 270927,
    90936, 270940, 190472, 211825, 268471, 150430, 222586, 183448, 174719, 270947, 178688, 223495,
    190492, 270961, 247868, 207681, 75744, 180239, 45477, 79093, 135192, 178761, 267981, 178772,
    150576, 150604, 270983, 183509, 270998, 190502, 269016, 271010, 183550, 271026, 271041]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [204273, 69881, 94135, 20105, 25273, 58931, 35182, 35566, 198459, 82201, 31679, 70017, 35146,
    51651, 189177, 51606, 76676, 69943, 25374, 47167, 82231, 32321, 109785, 184050, 309, 28511,
    59064, 109887, 207702, 29088, 51770, 403, 198424, 95804, 95815, 20676, 222164, 48404, 104131,
    223954, 85153, 136061, 123602, 45948, 198649, 8291, 70375, 207308, 21158, 171950, 211906,
    9424, 70199, 48722, 71067, 70948, 10015, 102825, 20980, 45958, 207723, 165803, 168126, 221560,
    207970, 194214, 165706, 213636, 976, 228316, 52772, 84838, 38807, 76854, 271063, 79683, 83022,
    52565, 1181, 102840, 48095, 59859, 48604, 131029, 11410, 9949, 29429, 48458, 110001, 71693,
    9124, 203500, 213076, 9925, 142525, 3206, 268538, 124091, 219605, 185143, 86015, 163679,
    221620, 208644, 246098, 63214, 158140, 245979, 94501, 110364, 39665, 80263, 28677, 184477,
    102903, 39889, 145545, 39870, 70933, 1545, 203357, 84877, 27718, 21424, 163208, 221612, 50183,
    204998, 135358, 77942, 11018, 203435, 173752, 166173, 80870, 257712, 53410, 94518, 157797,
    163382, 96134, 10606, 54588, 185094, 157667, 173883, 62060, 53700, 214307, 54729, 163432,
    97021, 208276, 112167, 80686, 163451, 158526, 2502, 117089, 271075, 13807, 29792, 117159,
    53885, 53889, 76299, 12541, 63481, 111912, 132006, 192764, 48556, 70868, 21679, 138214, 79211,
    46198, 9149, 3116, 137156, 154373, 198873, 248662, 32501, 82476, 198940, 145995, 222193,
    259547, 77964, 36217, 1809, 53375, 221668, 207344, 91432, 207384, 71827, 2188, 261082, 39930,
    83546, 151474, 266614, 146129, 182271, 71901, 155233, 152115, 154940, 61541, 71925, 181732,
    123643, 10698, 146960, 111369, 123180, 112112, 219722, 78031, 96399, 138565, 217707, 169063,
    172067, 194449, 219649, 131641, 158032, 119201, 232149, 218494, 104777, 194262, 185386, 37487,
    97473, 93770, 86643, 199701, 36036, 199716, 138838, 271100, 142346, 205180, 139216, 139251,
    23780, 186221, 97996, 222233, 159075, 208886, 142597, 221916, 266921, 182569, 222251, 265642,
    267029, 160281, 231763, 24262, 221955, 164613, 262190, 267177, 88569, 6327, 226576, 271109,
    113766, 260053, 73804, 209891, 268386, 271120, 161307, 89950, 179876, 271151, 153635, 252584,
    98939, 221133, 101286, 102511, 58317, 251440, 271166, 271179, 202480, 92219, 234396, 247585,
    202938, 271197, 107244, 69553, 49393, 203053]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20088, 20147, 75785, 27249, 8098, 28398, 47614, 35518, 212079, 175171, 138003, 59039, 115820,
    25601, 45684, 51745, 94355, 8350, 47116, 207816, 70857, 112495, 25461, 189000, 1014, 71209,
    52821, 198737, 28833, 20414, 110272, 52372, 27694, 52912, 206015, 120662, 124253, 193469,
    222209, 11879, 104748, 168891, 200836, 186678, 202067, 202339]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [81890, 25291, 25776, 94355, 25461, 20160, 35518, 28495, 70279, 49551, 138003, 213923, 28398,
    28862, 51666, 59039, 51886, 115781, 28833, 76695, 20532, 36449, 228266, 115798, 184393, 25601,
    116776, 92721, 39875, 91470, 75803, 28414, 171837, 85337, 70927, 75080, 52821, 60587, 222390,
    136100, 158209, 116962, 35339, 62130, 40964, 173476, 33431, 8725, 185042, 60011, 71209, 22149,
    52912, 9002, 145471, 151231, 59601, 222626, 271210, 206015, 185767, 218727, 128335, 72614,
    208151, 32847, 219445, 11879, 132048, 199840, 145910, 271217, 212254, 222548, 221108, 202339]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75785, 81890, 228151, 8098, 35518, 266582, 28398, 47614, 28493, 115820, 45684, 138003, 51886,
    20533, 79303, 115798, 51745, 171837, 60470, 52368, 1014, 27694, 207816, 222626, 70857, 55963,
    112495, 189000, 110272, 52912, 198767, 63143, 75803, 92384, 93389, 21349, 50887, 203336,
    22151, 223826, 198815, 21685, 151231, 1890, 59601, 118161, 185767, 3282, 128321, 124253, 3443,
    271243, 61115, 224365, 48862, 62040, 130416, 62130, 199569, 199854, 112258, 237817, 207468,
    168891, 271263, 251049, 170870, 202339, 267754, 247470]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [81890, 94355, 35518, 28495, 266582, 138003, 28398, 49551, 51886, 8409, 28862, 33431, 36449,
    122008, 28833, 115798, 171837, 60470, 92725, 26016, 101683, 116776, 222626, 39875, 60587,
    93389, 85337, 223826, 151192, 1890, 75080, 185767, 222390, 119105, 158209, 116962, 35339,
    63143, 13229, 40966, 75803, 8725, 92384, 60011, 21349, 22151, 8928, 145471, 151231, 59601,
    118161, 228279, 206015, 151871, 154870, 218727, 128335, 11077, 208151, 271276, 22474, 86321,
    116512, 61603, 103167, 94232, 132048, 104989, 102080, 112179, 142550, 223692, 13239, 145910,
    75587, 15055, 84511, 170870, 266177, 74161, 267754, 162366]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [204273, 38700, 25291, 20135, 20105, 115798, 94355, 35182, 35566, 198459, 32236, 69943, 213923,
    25776, 31679, 35146, 82201, 51666, 168011, 189177, 70143, 25374, 82231, 115781, 51886, 75803,
    28495, 49551, 59200, 100221, 26016, 104131, 29088, 82736, 223954, 70195, 8409, 51167, 28833,
    20532, 51858, 28414, 36397, 138003, 207702, 36449, 32321, 47167, 48404, 198424, 33431, 80388,
    28862, 193974, 403, 8350, 142190, 120329, 76671, 47964, 9949, 92721, 85258, 171837, 38753,
    123610, 71067, 9965, 207723, 32882, 10015, 59549, 120305, 116776, 211906, 207970, 33684, 1427,
    75080, 85569, 71702, 168126, 9424, 163208, 8725, 70375, 26054, 145471, 45958, 180767, 94501,
    60011, 60470, 1127, 20976, 21158, 203500, 151192, 85345, 9088, 33996, 48722, 166080, 165706,
    171950, 102840, 85620, 222626, 221560, 213076, 39875, 2155, 61333, 10606, 61132, 39001,
    180777, 158209, 219461, 111400, 234948, 163432, 91470, 103219, 41018, 85337, 21679, 101683,
    141257, 102901, 39870, 110001, 52914, 102825, 976, 1332, 223826, 82458, 228316, 84838, 137164,
    142521, 82476, 185767, 60585, 206021, 11018, 91432, 222390, 155233, 248108, 154940, 10531,
    271276, 204687, 22474, 154999, 123964, 36912, 116962, 13098, 97001, 94684, 103137, 104729,
    138017, 54729, 35339, 86889, 180975, 13835, 29806, 221620, 63214, 77575, 87273, 40964, 86072,
    93770, 40337, 111912, 112652, 192764, 39528, 39665, 48505, 47411, 9060, 59601, 27718, 91480,
    1591, 85599, 21424, 80831, 219297, 205944, 108820, 205917, 206015, 221612, 218727, 110441,
    50183, 128335, 77964, 173830, 151992, 52970, 1809, 155186, 11077, 188291, 94518, 83546,
    152046, 76245, 229116, 231320, 71411, 157797, 208151, 54588, 219445, 157667, 172334, 23241,
    53700, 166723, 116512, 208440, 96399, 22568, 172454, 172067, 219649, 142550, 29753, 223692,
    222653, 271293, 72065, 266083, 158032, 104777, 55028, 185386, 37487, 111036, 87257, 221761,
    77592, 46323, 80973, 208560, 40712, 211267, 194316, 119236, 4153, 199097, 120595, 152520,
    155045, 104202, 34370, 138838, 145910, 105379, 41063, 132173, 214700, 223842, 271303, 271324,
    15394, 242636, 271332, 223751, 128509, 228555, 43052, 166358, 271356, 187195, 260443, 195223,
    153295, 81570, 230798, 271373, 84511, 209887, 73804, 16620, 130842, 161307, 226753, 209988,
    222548, 114364, 210077, 258994, 89936, 266177, 98937, 171282, 221133, 202382, 179948, 251465,
    271179, 92211, 211715, 18523, 222882, 69070, 115249, 90700, 221258, 45051, 35428, 213973,
    222118, 99509, 271380, 24918, 150102, 222896, 118893, 244716, 202938, 178612, 210917, 45435,
    203053]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69881, 25273, 81890, 20160, 92361, 51606, 58931, 51651, 45701, 31753, 70279, 76676, 109887,
    36464, 236055, 222164, 136061, 38807, 52821, 76854, 9806, 20414, 8751, 45948, 70948, 3116,
    136100, 62130, 86905, 41366, 117159, 28511, 223820, 71209, 80263, 9677, 22149, 213636, 151231,
    52565, 154373, 143115, 204998, 39930, 32847, 123643, 173883, 219605, 214307, 169063, 163451,
    194449, 131641, 63481, 221955, 250482, 88569, 6323, 271109, 73784, 260053, 212254, 223886,
    221108, 49393]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [25273, 74550, 20160, 109762, 51783, 95486, 31753, 102383, 33416, 45701, 20414, 70279, 47138,
    109887, 181820, 173476, 229185, 36464, 52821, 165450, 207918, 212513, 52565, 8751, 157507,
    20676, 223820, 9669, 1418, 70436, 79683, 236055, 236939, 80579, 204998, 75383, 136100, 86905,
    79211, 102593, 213642, 198685, 1890, 52528, 9806, 32919, 185750, 143115, 2188, 235740, 61076,
    86251, 10565, 185791, 23295, 78031, 163455, 213686, 117159, 129795, 147117, 252750, 260507,
    171929, 22055, 30697, 87536, 105695, 222619, 186815, 139902, 221955, 271109, 260049, 212254,
    260115, 262765, 74161, 165162, 271402, 216012, 271420, 271428]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [69881, 25273, 81890, 109762, 115847, 70279, 45701, 95486, 8291, 115879, 32277, 229185, 52565,
    166036, 20511, 222164, 39240, 8751, 136061, 45948, 38807, 23443, 13229, 86905, 117159, 63481,
    28511, 80263, 49532, 39889, 151230, 76854, 32919, 154373, 166173, 257712, 2188, 39930, 51357,
    271442, 75383, 86251, 10565, 11238, 123643, 173883, 214307, 61603, 13130, 185143, 163455,
    194449, 142280, 131641, 91642, 72124, 260507, 86643, 171929, 241999, 75587, 271466, 105695,
    208886, 221955, 88569, 271109, 260053, 212254, 264852, 252584, 74161, 165162, 271402, 271428]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [29, 69881, 74550, 109762, 70279, 102383, 45701, 51928, 92347, 95486, 33455, 33416, 173476,
    27306, 70221, 20511, 70436, 145339, 86905, 28511, 39758, 49532, 100338, 52528, 80579, 75383,
    136100, 11238, 91642, 252750, 171929, 22055, 105695, 208886, 206287, 226768, 271480, 212254,
    261462, 264852, 165162, 180751, 271428]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [69881, 81890, 49430, 25273, 94135, 58931, 115847, 35182, 115798, 35562, 203152, 204097, 82201,
    31679, 92366, 118157, 47167, 138003, 35146, 266582, 166036, 75803, 231880, 49551, 39169,
    25374, 109762, 51886, 184050, 109887, 28511, 79303, 51951, 59184, 115879, 271498, 39240, 664,
    25837, 222164, 171837, 229185, 228198, 230867, 21158, 154013, 92725, 8291, 104131, 27692,
    223826, 123602, 9949, 118161, 110364, 71067, 71220, 70589, 213076, 223954, 92384, 165706,
    45948, 145471, 102840, 75080, 59859, 81923, 28954, 239906, 237499, 245979, 198649, 247962,
    1127, 203357, 27594, 20858, 52433, 221560, 228279, 116215, 93389, 80263, 184477, 1545, 20976,
    151230, 9338, 222626, 104626, 77364, 192764, 60470, 203336, 70868, 9230, 29429, 47217, 39889,
    102825, 203500, 151184, 21685, 1576, 38807, 207967, 169217, 185767, 145771, 271276, 123643,
    39001, 111312, 53889, 182355, 29991, 83938, 21349, 48556, 26054, 228316, 59601, 116811, 84838,
    52905, 154373, 100625, 261140, 193449, 91432, 244432, 2211, 157797, 151474, 119105, 271517,
    271525, 224365, 185094, 131481, 173883, 230260, 112114, 61603, 13130, 163432, 34121, 86404,
    105024, 163451, 245123, 11425, 105056, 97125, 72058, 71555, 112258, 54996, 221620, 55963,
    86072, 199701, 219420, 203456, 192908, 118382, 55608, 77782, 232353, 83916, 199416, 203480,
    124115, 33199, 109965, 154798, 48458, 8928, 1890, 9149, 71700, 76854, 138475, 32501, 166613,
    151871, 72552, 198940, 77942, 175275, 248285, 36217, 33792, 11077, 173752, 166173, 257712,
    169535, 116441, 207409, 231271, 23080, 247994, 111258, 21940, 167188, 82298, 40549, 146960,
    86321, 13047, 269053, 136776, 111369, 35339, 94232, 132048, 219645, 158526, 54825, 135435,
    63143, 13229, 131641, 266083, 158032, 119201, 13239, 208531, 80718, 30426, 72124, 97473,
    108044, 256300, 5069, 122222, 147375, 21632, 147388, 12874, 79754, 23701, 271547, 242289,
    186221, 230313, 268824, 14235, 14349, 159225, 205238, 142597, 242430, 271552, 268867, 191851,
    142750, 164430, 139660, 271575, 133352, 267295, 233699, 271595, 170694, 113569, 43977, 271612,
    161017, 271618, 271643, 170862, 161234, 114007, 161307, 258267, 267577, 17682, 210298, 156095,
    267628, 271651, 195983, 231680, 74161, 267754, 68810, 68889, 221208, 234396, 271675, 184267,
    271692, 190437, 247774, 210917, 243853, 207660, 99968, 268505, 135178, 69668, 271702, 268004,
    102312, 228097, 268025, 171773, 20038]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [47938, 20105, 8098, 228151, 198459, 35518, 70017, 82231, 45684, 28398, 51651, 326, 109785,
    203177, 95815, 29088, 269028, 69943, 70199, 20236, 108562, 101683, 228267, 51745, 75912,
    94501, 102903, 198815, 207308, 115820, 110272, 79211, 110001, 35941, 171950, 77824, 95944,
    85153, 39665, 21679, 28677, 213636, 1181, 52772, 50825, 52565, 248108, 152119, 62040, 217707,
    208276, 146632, 95138, 1001, 50887, 70948, 163208, 168455, 131297, 124253, 79701, 242028,
    94518, 252731, 146129, 271719, 61115, 71901, 10606, 53696, 214307, 78031, 96399, 116540,
    11410, 86015, 222653, 13807, 29792, 12171, 232149, 111912, 138838, 208239, 63989, 224697,
    55627, 131789, 11634, 268781, 268798, 23780, 266921, 182569, 193717, 221955, 271263, 271728,
    43851, 128631, 267382, 226576, 170870, 271120, 114111, 266246, 213235, 119649, 58317, 193674,
    267967]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [29, 47938, 20105, 198459, 28495, 326, 45684, 95815, 45772, 189177, 29088, 28561, 203177,
    109785, 36449, 26016, 269028, 69943, 70195, 8321, 95944, 51167, 1332, 20236, 94501, 207970,
    403, 102901, 171950, 77824, 48427, 20511, 21679, 101683, 110001, 976, 52567, 163208, 206015,
    3204, 107544, 96134, 62183, 29792, 158093, 40345, 4444, 49652, 146632, 3019, 48722, 28677,
    60372, 79211, 9965, 1181, 82458, 85345, 52772, 107534, 156440, 206393, 83167, 188291, 222390,
    75383, 248108, 11816, 10606, 10249, 131830, 208289, 188490, 40966, 111912, 138838, 145910,
    158474, 208239, 4586, 224697, 54175, 13745, 131789, 271755, 186251, 257950, 182569, 106401,
    193717, 221955, 267274, 136020, 265871, 130842, 251465, 165162, 99308, 18523, 193206, 267967,
    271771, 163032]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20088, 29, 28282, 8098, 224017, 203169, 75912, 33469, 32303, 20405, 45684, 184927, 47980,
    198813, 921, 51745, 108562, 35941, 59646, 50825, 231950, 146632, 8325, 1181, 171950, 1745,
    96338, 147357, 142580, 4444, 37779, 4734, 131791, 11634, 1001, 52360, 60372, 259498, 21730,
    242028, 33638, 188291, 46057, 152119, 94654, 22404, 10565, 102795, 55802, 268080, 40345,
    22038, 102461, 169502, 4599, 208400, 141709, 249305, 259160, 228361, 118394, 155472, 271789,
    109256, 154248, 106401, 132948, 202111, 269199, 156052, 267644, 74371, 214031, 173593, 193674,
    193206, 271802, 162921, 267967, 178825, 203096]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [29, 8098, 20105, 228151, 198459, 45772, 224017, 326, 27306, 28495, 20405, 188275, 28561, 29088,
    48045, 141171, 36449, 27470, 32303, 1332, 8325, 95486, 70221, 403, 51928, 101683, 102901,
    207970, 231950, 69943, 20511, 107534, 77824, 107544, 48722, 198813, 82458, 85345, 188291,
    222390, 55802, 62183, 158093, 55096, 40345, 147357, 4444, 138858, 4656, 33431, 51167, 60380,
    9965, 52466, 976, 35947, 207723, 76027, 59646, 48427, 168455, 168372, 242028, 193465, 116853,
    83167, 46057, 75383, 11816, 79385, 94654, 10606, 167275, 158474, 175587, 208399, 37779, 54175,
    41605, 41832, 42517, 87946, 182569, 106401, 51272, 191892, 191983, 271811, 136020, 201546,
    89207, 271830, 271840, 235526, 269199, 271856, 251465, 18523, 271887, 74371, 107216, 193206,
    162921]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [29, 25291, 20135, 20105, 35182, 115798, 35562, 115847, 198459, 69943, 75803, 28334, 82201,
    27306, 92979, 45772, 168011, 70143, 234884, 28495, 76671, 51167, 33431, 8321, 115879, 70221,
    49551, 505, 109762, 26016, 20511, 95486, 92347, 36397, 403, 51858, 138003, 36449, 59184,
    48045, 47954, 28511, 29088, 51928, 28561, 141171, 115993, 130376, 20738, 107534, 102703,
    48427, 230867, 93303, 236921, 48358, 664, 188275, 171837, 81927, 9897, 25598, 95138, 142190,
    9056, 85345, 231950, 95944, 8725, 26054, 60136, 52433, 237499, 9949, 236549, 207967, 77824,
    28954, 239906, 92384, 60470, 9965, 93397, 145471, 1332, 1591, 222626, 8291, 77364, 39889,
    35947, 207723, 85620, 221560, 207970, 180767, 11263, 48505, 100338, 82458, 75080, 213076,
    173752, 3398, 61333, 11797, 23070, 61541, 157667, 180777, 72058, 62183, 103219, 53893, 2768,
    83336, 4444, 49652, 55608, 60372, 101683, 1127, 49532, 8928, 110001, 223826, 76027, 151192,
    1890, 59601, 71700, 253947, 185767, 110441, 261140, 3297, 173830, 3339, 173920, 10423, 241913,
    61076, 271888, 229097, 54440, 75383, 155233, 11816, 107544, 271525, 10565, 10606, 21940,
    204687, 185094, 54597, 102807, 83616, 97198, 175652, 185386, 22587, 37553, 244764, 175673,
    4153, 40966, 86072, 40345, 155047, 86663, 208341, 257286, 192908, 252519, 77357, 235600, 2971,
    54175, 3019, 41832, 260744, 5125, 13745, 12930, 105480, 228292, 138214, 109965, 29429, 52914,
    976, 61865, 108820, 205917, 206015, 151871, 3204, 95293, 3282, 128335, 60950, 129711, 10325,
    248285, 40053, 223907, 33792, 193465, 11077, 83167, 137086, 188291, 222390, 54403, 84955,
    154919, 11791, 229116, 40507, 214083, 157797, 231271, 271276, 111234, 247994, 131481, 10249,
    172334, 173883, 185791, 123964, 266083, 91642, 206113, 55096, 175481, 86993, 138946, 105183,
    221761, 119236, 147117, 146457, 34353, 12591, 112470, 40993, 122180, 104202, 271906, 111912,
    241999, 41063, 167275, 158474, 21632, 208399, 64009, 138858, 271930, 182355, 29991, 124846,
    5146, 105695, 14239, 271324, 14349, 106401, 271939, 271967, 125451, 15205, 73441, 191892,
    193717, 191983, 271968, 271811, 128509, 250418, 139981, 261187, 43052, 125933, 27062, 265704,
    271990, 24344, 272008, 260443, 170571, 213754, 81570, 88833, 170619, 262325, 160721, 257135,
    67239, 56823, 73703, 155820, 136020, 265871, 272024, 201546, 130842, 226768, 209988, 272045,
    161576, 114364, 188796, 89936, 264807, 90006, 272052, 149722, 34819, 266177, 261345, 44660,
    261462, 264852, 157312, 271840, 17682, 7958, 235534, 271856, 44891, 251465, 272072, 262821,
    104400, 272086, 173356, 180751, 245773, 69070, 210670, 272110, 272120, 272136, 213973, 272145,
    222118, 271380, 118893, 162612, 178613, 74371, 193206, 128047, 210995, 99968, 268507, 135178,
    69668, 271702, 228046, 272174, 272178, 163013, 271771, 228097, 178865, 25216]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [69881, 47938, 94135, 25273, 32236, 203152, 94355, 20405, 31679, 20236, 47167, 203177, 104131,
    115781, 25837, 189177, 109887, 25374, 634, 48404, 21095, 70195, 223954, 92788, 71067, 82736,
    70375, 110364, 171950, 166036, 184050, 268, 85337, 70868, 116776, 48458, 45948, 21158, 45958,
    228316, 9088, 70589, 80831, 271517, 123643, 221620, 182154, 53885, 245979, 94501, 48556,
    80263, 247962, 102901, 47411, 165706, 102825, 203500, 118161, 84838, 137164, 32501, 198886,
    142521, 60585, 77942, 91432, 257712, 2155, 152046, 248108, 96134, 40549, 39001, 131641,
    158093, 63481, 112652, 145910, 208239, 122222, 207020, 118382, 63608, 83938, 112694, 155384,
    55690, 31050, 161307, 222548, 272203, 210917, 45435, 19990]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [69881, 74550, 32236, 94355, 203152, 82231, 203177, 102383, 20198, 104131, 47167, 33416, 115781,
    51666, 70195, 82736, 189177, 45701, 25374, 154037, 33455, 173476, 20524, 165450, 634, 48404,
    70339, 70589, 156440, 21095, 70375, 52044, 110279, 116776, 52577, 9088, 163208, 184050, 85337,
    141257, 52600, 212080, 21158, 128304, 52528, 39875, 121637, 80831, 205944, 212109, 61132,
    96380, 13835, 173524, 112652, 100707, 22890, 94501, 9669, 102901, 47411, 165706, 20976,
    137820, 228316, 102840, 84838, 137164, 263722, 156850, 272217, 60585, 208139, 155186, 91432,
    235740, 248108, 96134, 104237, 154999, 86905, 100880, 221620, 182154, 154133, 145910, 208239,
    259644, 62891, 207020, 118382, 63989, 41792, 199416, 225219, 272234, 31050, 272247, 200785,
    140004, 173056, 212254, 222548, 180553, 260947, 260366, 262810, 262846, 32196, 210917, 45435,
    234737, 153904, 211105]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [69881, 74538, 49430, 94135, 203152, 20198, 31679, 204097, 47167, 109887, 92366, 33416, 20405,
    25374, 115858, 129593, 166038, 47701, 110364, 30017, 92788, 33455, 110279, 45948, 4656, 21204,
    203336, 70868, 102901, 22953, 48458, 165706, 102825, 228316, 9338, 85876, 271517, 230348,
    224365, 232334, 245979, 48722, 198649, 21349, 247962, 145405, 71220, 59646, 52337, 1576,
    48564, 84838, 192827, 156850, 83126, 198886, 145705, 175202, 198940, 77942, 116853, 91432,
    257712, 151474, 119105, 104237, 96380, 86281, 131641, 100880, 237650, 208239, 175587, 118382,
    37779, 83938, 4715, 139660, 159912, 272247, 271575, 233699, 149133, 241654, 267577, 210322,
    184267, 162921, 272260]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25357, 74538, 49430, 39158, 94135, 74550, 32236, 207918, 115781, 203177, 20198, 50755, 94355,
    32308, 35544, 173476, 20277, 20524, 82231, 20462, 154037, 118533, 76750, 109887, 47146, 33416,
    82736, 129593, 27354, 20405, 52186, 165450, 224072, 70339, 85337, 123856, 166038, 231903,
    110279, 52577, 22953, 52600, 212080, 145405, 52528, 38816, 259644, 232334, 9669, 141257,
    102901, 59646, 118175, 48564, 30017, 137164, 156850, 272217, 145705, 175202, 60585, 77942,
    212109, 242028, 257712, 235740, 271517, 61132, 96380, 40549, 221620, 193819, 80745, 146352,
    129796, 175550, 86756, 175587, 207020, 152646, 259657, 63664, 41792, 272283, 112694, 4715,
    225219, 272303, 200674, 214932, 130075, 194171, 259859, 144869, 179732, 184330, 255219,
    180553, 164965, 99438, 211119]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [20088, 28282, 58931, 20148, 49430, 203126, 39177, 27333, 166036, 123725, 123596, 20304, 154023,
    79182, 272311, 76687, 92703, 123743, 272, 299, 95805, 154334, 51745, 75912, 48370, 48489, 162,
    203192, 70180, 115888, 192675, 59244, 31894, 109828, 157507, 223820, 109900, 173671, 144413,
    190978, 585, 157538, 163144, 193246, 230865, 184927, 249732, 25934, 39486, 228224, 91357,
    52508, 52407, 70695, 9151, 28613, 28743, 240489, 28651, 221584, 120277, 93389, 198649, 71220,
    52772, 157613, 52360, 168846, 27692, 52912, 228316, 204121, 50825, 239914, 166061, 100304,
    9230, 82916, 60372, 91321, 96207, 1576, 128304, 118161, 1493, 28776, 219269, 116154, 9458,
    96028, 95192, 116362, 25883, 272331, 102758, 231801, 228872, 33973, 46228, 48091, 207816,
    21038, 156435, 245979, 33199, 77364, 92384, 70969, 203379, 193253, 241880, 60050, 77021,
    145665, 224158, 120356, 138209, 154798, 1206, 60222, 224190, 204129, 116215, 100600, 223834,
    10820, 60799, 48623, 128335, 147470, 141366, 53232, 118342, 268743, 29525, 11719, 137311,
    206743, 22367, 21166, 151350, 32481, 60543, 124008, 96366, 222193, 180630, 10378, 53330,
    83506, 242030, 147472, 53375, 207344, 171978, 91432, 223979, 54371, 199219, 241621, 169050,
    120028, 146960, 104675, 199107, 111650, 23571, 111667, 97433, 105299, 240586, 152473, 120805,
    199401, 37779, 63036, 61843, 124574, 72390, 60722, 60745, 168372, 272346, 61940, 29558,
    224303, 54403, 2219, 229112, 32516, 51349, 46042, 46293, 54442, 151474, 47441, 61974, 185112,
    23080, 189900, 248107, 231472, 146198, 206792, 271525, 48822, 10579, 72663, 29600, 167188,
    53637, 38816, 186022, 10718, 229554, 102079, 71475, 53088, 96323, 172043, 23365, 11960, 29718,
    163587, 55896, 165774, 269141, 104988, 54790, 167327, 158368, 101819, 111043, 143824, 232240,
    62394, 193852, 105267, 12409, 152399, 185938, 272362, 117357, 111147, 132077, 40334, 146422,
    72946, 144573, 136364, 272376, 124823, 76069, 224963, 11572, 252519, 62903, 101011, 102178,
    29979, 2971, 124846, 4681, 199432, 4726, 4748, 102858, 63071, 76043, 237596, 154697, 86837,
    151276, 131334, 151499, 217252, 61989, 71914, 119001, 11817, 79385, 120518, 10190, 166677,
    53626, 26690, 230260, 86335, 272394, 11331, 130443, 136794, 231499, 163432, 241403, 63151,
    63822, 124392, 86954, 2712, 224664, 230512, 2768, 131903, 55366, 55381, 194429, 241969,
    214504, 224828, 142925, 104822, 138737, 97393, 175711, 34345, 40925, 158795, 163993, 12541,
    105328, 224924, 62716, 257738, 82517, 81155, 145882, 76335, 204193, 203470, 40382, 199730,
    29941, 13604, 123475, 87132, 5085, 4587, 63995, 56066, 14042, 77802, 23703, 63003, 37860,
    118394, 189200, 189308, 271442, 34023, 157930, 229532, 169541, 63077, 168467, 147510, 231453,
    169556, 97013, 172066, 131498, 34147, 117034, 141575, 204879, 111607, 185819, 105243, 129021,
    138712, 152297, 266744, 266761, 72985, 97473, 34353, 102461, 174025, 199384, 4599, 122668,
    14069, 231525, 221799, 272408, 231845, 34427, 268784, 272423, 93868, 237851, 87452, 237859,
    272444, 272453, 244059, 269419, 244069, 200025, 237913, 186205, 64308, 237120, 272465, 97980,
    225393, 51249, 249521, 256546, 272482, 272506, 246504, 225527, 272516, 47531, 14787, 109683,
    257589, 148018, 143904, 181200, 42316, 132709, 268859, 203700, 257458, 250145, 272538, 253862,
    148191, 169929, 196550, 256965, 233045, 153023, 91917, 272548, 182573, 204237, 225787, 228467,
    106401, 268622, 87956, 142750, 272568, 272589, 33069, 253724, 272594]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [225833, 272612, 148428, 272632, 268683, 5995, 172882, 218858, 268706, 266980, 225899, 56184,
    272650, 233297, 268885, 231751, 137030, 160242, 186667, 272660, 222251, 84282, 209353, 139835,
    245233, 272674, 88321, 228520, 231773, 66352, 181601, 242780, 272688, 66554, 6491, 272718,
    207043, 207056, 176836, 129544, 226299, 6666, 6743, 272724, 264340, 272749, 133501, 192225,
    272759, 201141, 177071, 148515, 197284, 177219, 148695, 148719, 198258, 140352, 24493, 254904,
    272780, 272785, 148902, 148917, 203921, 16158, 235662, 272806, 175050, 149044, 244491, 272826,
    272834, 67267, 226484, 195314, 272861, 272870, 267349, 267371, 272884, 174373, 272909, 88977,
    113676, 272914, 272936, 272958, 195578, 272965, 272984, 243122, 272997, 259369, 270232,
    273021, 243163, 140887, 273038, 270312, 273041, 114528, 255295, 153433, 187642, 121108,
    239732, 153470, 212406, 273062, 206916, 44387, 273086, 24687, 195719, 273096, 273106, 273124,
    273143, 17273, 269175, 195786, 261375, 273158, 273169, 266197, 268202, 273195, 273214, 141052,
    78841, 121224, 267668, 58023, 267690, 273220, 68546, 273242, 58203, 273258, 273269, 92666,
    273283, 38406, 99113, 18323, 127753, 205768, 135010, 273309, 221429, 273313, 35441, 196188,
    74277, 162698, 222138, 178441, 230189, 69403, 268131, 244552, 107181, 273335, 204055, 273348,
    74371, 69475, 210911, 243824, 92227, 183466, 273368, 273384, 207660, 173593, 197930, 81852,
    115682, 92682, 58770, 273402, 100074, 150668, 120263, 150683, 268731, 156381, 150729, 234825,
    157475, 268069]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [51547, 26, 69881, 47941, 94135, 25275, 203152, 203177, 8098, 204097, 27315, 47614, 154533,
    31704, 59410, 45684, 385, 649, 100220, 8831, 228188, 8541, 51854, 203213, 49484, 248209,
    27433, 8867, 27362, 247936, 25837, 59184, 75843, 48106, 32878, 108562, 8481, 109345, 1537,
    50917, 59626, 8962, 25862, 74743, 165468, 55608, 224685, 73062, 208639, 80262, 218194, 9003,
    59587, 156826, 76854, 74909, 104626, 242124, 253988, 184460, 71591, 111966, 158729, 246173,
    142580, 180315, 77782, 132031, 11644, 95254, 104602, 245997, 1045, 249180, 70889, 110368,
    1320, 59733, 21685, 95276, 75080, 22172, 198656, 100617, 32474, 173782, 154375, 50159, 157682,
    249782, 46271, 258736, 258765, 22966, 124213, 166613, 4795, 60895, 198940, 4819, 26152, 53162,
    53213, 136290, 213112, 223907, 23036, 158506, 166173, 94654, 71925, 169003, 204188, 10648,
    102795, 10214, 241384, 33734, 146209, 35981, 224551, 48862, 147238, 102165, 203654, 193750,
    112566, 112598, 112613, 199367, 248764, 48712, 93529, 61813, 169502, 155362, 239942, 50339,
    122059, 55711, 273408, 65582, 191851, 188651, 170022, 139672, 159912, 259355, 170125, 82546,
    231104, 273426, 25060, 258705, 273444, 150551, 115625, 162921, 267967, 273465, 121631, 271024,
    171773, 228843]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [49892, 27249, 28288, 28398, 51606, 79629, 245959, 8291, 32348, 93276, 51770, 29113, 93338,
    145167, 52131, 33287, 50887, 203336, 131115, 145563, 77128, 59859, 20898, 174722, 190609,
    128339, 197088, 74969, 146505, 199746, 164430, 258861, 273477]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [49892, 75810, 28398, 184050, 47167, 206560, 223955, 8291, 104145, 51770, 82191, 145167, 84838,
    71700, 20898, 81923, 35186, 110364, 33287, 203336, 118214, 8928, 203357, 102840, 59632, 59601,
    77128, 38807, 174722, 152568, 109492, 158813, 49100, 199746, 23684, 29991, 83938, 228361,
    266954, 268004, 268051]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [49892, 27249, 28398, 20583, 25735, 224017, 26033, 51770, 32348, 8291, 93276, 32679, 82191,
    185609, 223955, 29113, 35186, 52287, 59279, 52131, 104145, 33286, 50887, 203340, 9526, 52935,
    1181, 145563, 77128, 20898, 131352, 154946, 241426, 128339, 146505, 23684, 228361, 259459,
    164430, 100206]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27249, 526, 20583, 26033, 25735, 206560, 47167, 32679, 145167, 185609, 104145, 82191, 223955,
    33286, 52935, 84838, 71700, 216875, 35186, 12820, 23684, 20381, 59279, 1104, 203340, 247962,
    184477, 109965, 47217, 110001, 59601, 38807, 20898, 144335, 75148, 74883, 268310, 100625,
    37195, 228370, 85738, 122077, 237519, 181733, 80029, 146505, 49100, 37821, 228361, 258847,
    176488, 164430, 65819, 216670, 250881, 268004]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [25275, 8098, 94135, 35867, 203152, 47167, 204097, 32303, 118157, 203213, 100220, 228188,
    228174, 33431, 526, 228198, 184050, 20867, 92366, 145153, 35919, 27433, 52025, 481, 75032,
    8693, 26313, 36638, 222164, 59632, 206562, 223955, 244405, 248209, 115879, 203223, 38807,
    151192, 76854, 49484, 142163, 8928, 95254, 33286, 1545, 36605, 53123, 1890, 71700, 230820,
    28804, 116014, 47217, 110368, 203371, 217576, 47636, 95838, 108562, 59184, 110364, 21349,
    96251, 123798, 165464, 145437, 235549, 25837, 184477, 109965, 82452, 102840, 104487, 243896,
    35186, 8481, 48556, 203336, 70889, 59601, 52905, 145002, 203302, 108597, 921, 211916, 237499,
    219289, 100625, 1001, 102825, 45948, 84838, 9188, 20898, 81923, 203274, 243881, 154375,
    198940, 207824, 116853, 144104, 37334, 117361, 77782, 208639, 192764, 247962, 49559, 21685,
    198656, 216875, 50159, 4819, 145771, 104626, 37195, 51192, 203539, 206731, 39930, 94654,
    173883, 184460, 268080, 199491, 2833, 158666, 4313, 104847, 199340, 222380, 55608, 224685,
    73062, 37821, 169193, 93352, 9157, 21432, 60690, 1963, 166613, 216274, 4795, 74909, 53154,
    85643, 146095, 257712, 85867, 136080, 244432, 246225, 116441, 116452, 2398, 119105, 172001,
    219439, 82298, 10648, 102789, 241384, 231839, 131466, 23209, 224365, 86281, 172334, 136776,
    13122, 219645, 185168, 157988, 141540, 112231, 47788, 105156, 175338, 218003, 243909, 77601,
    131689, 243920, 124476, 40848, 205797, 26893, 158409, 146384, 269065, 23593, 22023, 102156,
    83294, 13518, 12518, 112598, 199367, 71591, 111966, 246173, 141663, 142580, 49100, 21632,
    12820, 64009, 50339, 22943, 83938, 72382, 55711, 29429, 123856, 32474, 60503, 74883, 32501,
    151871, 4846, 21769, 138275, 158187, 80870, 146850, 85824, 120456, 83546, 168298, 46057,
    266614, 207409, 231271, 80503, 37235, 241935, 37264, 22444, 33734, 55802, 131481, 10249,
    169299, 248692, 55810, 31851, 116955, 131609, 13047, 224450, 11913, 269053, 111371, 81975,
    175448, 36950, 86015, 80904, 158526, 13788, 135880, 245123, 79994, 181027, 33871, 50228, 4047,
    175550, 168509, 83211, 12365, 184204, 4986, 179034, 4334, 130602, 112566, 158813, 248764,
    246029, 216919, 169502, 121663, 239942, 232558, 94738, 55670, 203672, 228361, 131538, 55725,
    273499, 186221, 200081, 273512, 200260, 14535, 273534, 273538, 42229, 220009, 143923, 273554,
    23890, 98753, 191851, 237358, 188651, 159912, 132948, 269625, 82546, 273576, 172904, 170303,
    220201, 245227, 112850, 186678, 226028, 73614, 66381, 273596, 94846, 120886, 176926, 209545,
    140222, 6711, 148511, 148615, 273608, 252289, 66931, 273626, 273645, 43977, 273651, 220811,
    217423, 267476, 168320, 134475, 207762, 260235, 7890, 119599, 149943, 202288, 243496, 243510,
    231680, 267754, 273676, 127350, 162197, 267823, 268124, 101458, 273681, 135129, 273705,
    227808, 107165, 210980, 273714, 171706, 247864, 162921, 121631, 268004, 178869, 273739]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69881, 69909, 47941, 45684, 154533, 25783, 103, 82191, 70017, 52082, 25382, 203151, 45712,
    130469, 91137, 115820, 203177, 47614, 175179, 229172, 51770, 8291, 118593, 75843, 204533,
    104453, 25862, 74743, 20533, 123602, 110001, 385, 1158, 59626, 247936, 20980, 9003, 151230,
    237029, 75080, 3116, 156826, 166598, 82897, 110034, 273755, 104131, 27362, 51854, 110272,
    22181, 1374, 216240, 198737, 130483, 224192, 70515, 124213, 86114, 152119, 48862, 158208,
    86396, 62167, 116666, 55657, 36565, 9941, 80262, 26054, 145405, 203357, 145471, 47357, 110307,
    21381, 92492, 59733, 100617, 59859, 174722, 239361, 118619, 258736, 258765, 192749, 205021,
    254048, 213112, 36217, 166173, 168168, 118286, 245914, 207394, 246337, 248145, 10214, 29628,
    23198, 121495, 11311, 111341, 216349, 157941, 111455, 268764, 146404, 138782, 12435, 5049,
    266676, 12502, 223090, 199724, 203654, 48712, 93529, 61813, 93811, 29991, 122059, 109027,
    231546, 222233, 216575, 139672, 170104, 144262, 266954, 267014, 170346, 66264, 130052, 15526,
    149483, 202282, 68658, 253742, 167729, 251440, 207620, 107139, 273767, 25060, 258705, 150445,
    273444, 115625, 267967, 99968, 268051]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [69881, 69909, 74615, 109762, 45684, 115798, 25783, 154533, 82191, 115820, 138003, 35562, 47614,
    115847, 123758, 25382, 27470, 59374, 20780, 33469, 175171, 664, 20533, 108585, 20676, 8325,
    123602, 52280, 8291, 141190, 118593, 59716, 8991, 151230, 168362, 110034, 20405, 70450, 8574,
    116062, 141232, 20976, 166598, 118619, 268305, 108848, 55657, 59279, 52470, 221577, 32882,
    21100, 131801, 95529, 245914, 10565, 268344, 116540, 35339, 217707, 116666, 97469, 266676,
    29991, 104131, 110272, 36565, 9941, 70868, 26054, 203357, 21381, 203500, 3116, 22181, 214154,
    252460, 71733, 253947, 3265, 40033, 254062, 36217, 33792, 41204, 3340, 116871, 2338, 54461,
    207394, 80609, 112070, 146298, 75452, 224573, 228969, 207340, 62456, 193505, 138782, 111722,
    124945, 168431, 223090, 203654, 61813, 71169, 147375, 93811, 32571, 188390, 4656, 122059,
    11634, 30680, 273786, 208751, 239591, 273792, 164430, 65819, 144262, 266954, 66264, 216670,
    113606, 273822, 238614, 142110, 17148, 90186, 90264, 18175, 273767, 180239, 267967, 99968]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [51547, 69881, 47941, 198458, 74615, 203177, 154533, 25783, 217493, 47614, 52082, 35590, 45684,
    20583, 175179, 36528, 75843, 35672, 8325, 104145, 25862, 82191, 20405, 385, 649, 156826,
    230393, 185609, 59279, 247936, 9003, 166598, 21100, 1320, 143758, 237029, 95276, 1374, 198737,
    130483, 237519, 10565, 51854, 154783, 80262, 116062, 141232, 110307, 59733, 75080, 100617,
    25992, 109345, 258765, 131801, 124213, 93561, 191438, 122077, 254062, 123940, 41204, 169003,
    49606, 29628, 35981, 48862, 158208, 102883, 111341, 116540, 35339, 83610, 193829, 11443,
    147238, 199716, 146521, 93529, 61813, 32570, 122059, 231546, 222233, 273838, 125576, 170346,
    225956, 225990, 130052, 216670, 231104, 250942, 273426, 180330, 171213, 273853, 255789, 25060,
    227856, 258705, 150445, 273444, 228006, 115625, 123070, 267967, 271024, 273870, 228843]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [69881, 27240, 47941, 20104, 154533, 198458, 74615, 35562, 35590, 49467, 224017, 82191, 109762,
    115798, 52082, 103, 8325, 27306, 27470, 36528, 213923, 8291, 20405, 237470, 273877, 168362,
    141232, 230393, 123782, 60327, 20550, 82825, 21251, 237029, 166598, 181727, 259501, 265549,
    104131, 59279, 52470, 116062, 203357, 59733, 151327, 151230, 75080, 221577, 32882, 110034,
    9486, 21100, 40033, 122077, 135399, 206386, 158506, 222416, 54825, 268764, 1104, 1045, 60468,
    45811, 80262, 70868, 118214, 26054, 145405, 258765, 131801, 253947, 93561, 40010, 254062,
    33792, 123940, 138308, 60616, 10565, 247994, 166550, 29628, 191240, 35981, 75452, 268344,
    35339, 224573, 163451, 230272, 53728, 11443, 37007, 240285, 61715, 132082, 77335, 203453,
    146521, 253850, 93529, 93811, 4656, 41597, 269084, 273888, 208751, 109619, 98339, 273919,
    265621, 66264, 201121, 216670, 113597, 174398, 180330, 133863, 142110, 273932, 210377, 273853,
    183116, 171383, 25060, 227856, 180239, 123070, 273939]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [51547, 69881, 47941, 94135, 25275, 28288, 27249, 8098, 74615, 82191, 25460, 204097, 154533,
    198458, 203169, 224017, 47614, 52082, 100220, 217501, 228188, 228194, 27433, 32679, 20867,
    526, 32878, 175179, 27441, 51854, 20381, 49488, 8831, 649, 95172, 248209, 49484, 59377,
    185609, 35919, 59184, 104145, 36528, 35672, 8495, 145563, 231424, 28821, 35186, 25490, 51732,
    59279, 8867, 33286, 156826, 71700, 109345, 8325, 203340, 80262, 109965, 52935, 52671, 25862,
    921, 52264, 258765, 100629, 72034, 112231, 108562, 1001, 95254, 104606, 1104, 249180, 36605,
    35941, 143758, 82452, 198656, 52905, 77163, 20898, 144335, 151797, 207165, 154375, 50159,
    104609, 46271, 131801, 268310, 92561, 85713, 23143, 230994, 181733, 154946, 169003, 49606,
    241384, 184460, 48862, 103126, 83610, 193829, 11443, 80029, 32570, 224696, 228292, 60108,
    36564, 1045, 70889, 21364, 47333, 110307, 59733, 131122, 95276, 75080, 22172, 100617, 74743,
    1374, 145690, 32474, 249278, 49987, 60503, 77421, 1963, 94199, 124213, 93561, 4819, 166202,
    228370, 53213, 72571, 26181, 85742, 203539, 123940, 71925, 10164, 82298, 10648, 29628, 35981,
    128339, 158208, 111341, 85973, 96928, 216431, 81975, 23351, 175448, 224601, 175802, 147234,
    199716, 146505, 203453, 199367, 93529, 61813, 121663, 55482, 120816, 13644, 228361, 122059,
    214543, 268780, 266802, 273512, 222233, 259459, 188651, 176488, 164430, 65819, 139672, 159912,
    139694, 273960, 273578, 125553, 125576, 172904, 228500, 225990, 130052, 186678, 34702, 216670,
    250881, 231104, 261398, 56806, 261413, 238595, 82391, 273978, 228757, 231680, 25060, 174719,
    228928, 228006, 123070, 228046, 100180, 228843]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 203152, 247936, 93276, 385, 59410, 75843, 48106, 203213, 47111, 48722, 1388, 50917, 9248,
    55608, 27362, 9526, 247962, 110368, 29113, 76854, 39728, 26165, 136290, 94654, 217265, 204188,
    193750, 100699, 224685, 13770, 273408, 250209, 100206]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [203152, 35867, 203213, 230820, 385, 21100, 25837, 75843, 1014, 184477, 38807, 52287, 157682,
    37195, 10565, 86367, 13122, 142580, 55608, 27362, 110294, 110368, 116062, 76854, 25992, 75148,
    258736, 136290, 94223, 94654, 231839, 224448, 86015, 185168, 129168, 224685, 261675, 273499,
    200081, 273987, 112850, 274011]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 385, 21100, 75843, 25837, 48106, 21502, 47111, 1388, 50917, 92317, 70111, 27362, 70879,
    9526, 184477, 1432, 110382, 39728, 39919, 259501, 100647, 136290, 94654, 100699, 155362,
    13657, 224681, 13770, 108290, 139613, 250209, 273987, 228480, 238529, 267307, 228824, 228858,
    100206]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [75785, 25303, 118929, 52025, 74799, 35867, 8313, 60327, 385, 230820, 21100, 32668, 192632,
    47111, 38807, 38909, 53315, 191438, 35590, 70111, 184477, 205881, 1432, 49559, 110368, 116062,
    39728, 168149, 75148, 259501, 10565, 231839, 224382, 228900, 118712, 129168, 100699, 13657,
    224681, 13770, 108290, 274029, 139613, 273987, 238529, 90350, 273853, 228858]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [69881, 47941, 27240, 8098, 25460, 35867, 154533, 198458, 82191, 33431, 74615, 358, 35590,
    224017, 39198, 8254, 32668, 103, 228198, 20867, 217501, 235694, 8325, 526, 52082, 228174,
    8693, 52025, 32303, 145153, 192632, 51732, 95172, 185609, 35919, 27470, 59198, 51854, 74799,
    237470, 142163, 82825, 230820, 92366, 59279, 36528, 26313, 108562, 184477, 38807, 230393,
    71670, 151327, 71700, 145690, 60327, 93086, 75841, 102662, 145002, 123782, 129615, 32450,
    181727, 35190, 21100, 20550, 115879, 109965, 70679, 203502, 237029, 156826, 123796, 60164,
    20898, 165464, 49559, 52935, 116062, 1320, 102825, 95276, 25992, 93338, 46271, 258765, 100629,
    239402, 203340, 96251, 80262, 224117, 203357, 45948, 21381, 59601, 21396, 22172, 100617,
    76964, 921, 21304, 104609, 259501, 145771, 166202, 53213, 22306, 265549, 191438, 203539,
    116853, 219645, 112231, 111966, 158813, 77782, 192764, 33286, 1104, 21349, 52470, 31722,
    36605, 143758, 102840, 59632, 75080, 52905, 75148, 131801, 35691, 142250, 151832, 274035,
    4819, 46016, 206386, 33792, 158506, 53386, 128407, 206731, 60616, 94654, 230994, 181733,
    10565, 166550, 231839, 35981, 86281, 37334, 111296, 268080, 86367, 136776, 222416, 224573,
    185168, 228969, 11443, 2833, 30542, 4313, 151666, 175406, 122180, 71590, 231517, 93529, 21632,
    13677, 32570, 224681, 169193, 95254, 104606, 45811, 93352, 47333, 76103, 198813, 82431, 59733,
    109983, 32474, 60690, 49987, 94199, 93561, 154858, 60923, 221720, 72571, 26181, 10346, 27764,
    158187, 146095, 254062, 123940, 173920, 244432, 61066, 168298, 131564, 40507, 2398, 172001,
    29265, 22444, 10164, 29628, 131466, 224365, 224382, 55802, 10249, 173883, 158208, 118712,
    11913, 85973, 93611, 230888, 175448, 55883, 35339, 230272, 53728, 54825, 83610, 193829,
    224601, 179098, 137267, 206164, 145035, 26893, 179138, 269065, 158666, 179034, 147168, 138782,
    175346, 4334, 232261, 61715, 132082, 102156, 12435, 222380, 225069, 237558, 77335, 83294,
    23624, 244036, 13544, 147234, 224947, 199716, 203453, 112598, 199367, 146521, 104917, 147681,
    96819, 26274, 235600, 224986, 119271, 37821, 4656, 41597, 228361, 131538, 273888, 225143,
    273499, 64204, 231546, 237311, 237931, 200081, 109619, 222233, 225538, 98339, 42229, 239591,
    273554, 179529, 273838, 274029, 274054, 274070, 274088, 30996, 144810, 125576, 160194, 273919,
    228500, 170346, 66265, 225956, 112850, 226028, 201121, 43563, 274099, 43599, 201260, 242938,
    226305, 201383, 88820, 216670, 231104, 261396, 56806, 209801, 43932, 113597, 174398, 133863,
    229999, 226981, 244249, 7788, 207772, 126965, 244507, 162021, 273853, 31430, 231680, 227359,
    178052, 162792, 178599, 178613, 150340, 25060, 227856, 227944, 171706, 150517, 123070, 228071,
    185572, 273870, 100180, 228843, 273739]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [51547, 25275, 27249, 94135, 20104, 203152, 204097, 27315, 203177, 100220, 203213, 228188,
    32679, 75032, 175179, 59377, 47614, 258818, 649, 27433, 49488, 84838, 25862, 25490, 70111,
    49484, 25837, 8495, 53123, 82452, 76854, 35672, 169003, 241384, 20381, 110368, 110307, 1374,
    1963, 74883, 124213, 37195, 85742, 224538, 237519, 23143, 71925, 49606, 82298, 10648, 40562,
    23209, 216431, 13122, 80904, 129168, 175802, 61813, 22943, 273512, 188651, 172904, 130052,
    186678, 56285, 162197]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [29, 204272, 20104, 49467, 184050, 28389, 70450, 203213, 8495, 8313, 49484, 25837, 25488, 8291,
    156700, 20511, 50020, 22953, 53123, 1890, 203274, 180794, 9486, 228188, 82778, 211191, 21530,
    8928, 1545, 38876, 39706, 110034, 173805, 30037, 231821, 265514, 30103, 116452, 165530, 53024,
    29009, 274123, 274143, 124476, 40848, 12429, 241695, 193505, 96669, 46389, 104847, 169451,
    106074, 188651, 148507, 274145, 148615, 66973, 153251, 274161]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [51547, 204272, 94135, 28288, 70026, 28389, 141156, 49488, 59377, 47614, 100220, 20945, 92317,
    27433, 228188, 8495, 25862, 38909, 35672, 76928, 25490, 8313, 47111, 82452, 29113, 169003,
    22572, 20381, 70111, 71198, 21656, 166506, 75986, 35941, 110307, 207724, 96071, 1374, 1556,
    239922, 92561, 40471, 216431, 30277, 173998, 72034, 129168, 175802, 146505, 158729, 231739,
    273512, 225739, 172904, 274180, 229698, 66348, 150445]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [51547, 29, 204272, 28389, 25837, 49488, 20104, 75032, 20511, 109816, 76928, 92317, 75857,
    211191, 25698, 1556, 9486, 109493, 70111, 8313, 47111, 173805, 173752, 169003, 169451, 225739,
    226402, 231862, 150447]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [29, 35562, 224017, 166038, 33416, 118157, 39198, 234884, 184050, 33431, 145167, 123743, 8291,
    25509, 8325, 75032, 154320, 27441, 27470, 20405, 70221, 26313, 115879, 109887, 70320, 481,
    25837, 59279, 28511, 49551, 118533, 70450, 224072, 59184, 20511, 8574, 123758, 664, 27354,
    118564, 230867, 82825, 108585, 237468, 8670, 28561, 171827, 538, 59660, 120307, 213058, 8619,
    240466, 188275, 92374, 184927, 145665, 223826, 96255, 59646, 45976, 145690, 156700, 165464,
    26054, 52433, 80446, 243896, 228872, 27759, 104606, 48505, 151192, 71700, 206501, 108593,
    20898, 921, 222626, 60060, 123856, 205900, 80452, 60468, 168832, 224117, 45948, 9157, 81923,
    120445, 137997, 28954, 237499, 166061, 154798, 52905, 28776, 239906, 22953, 75879, 141232,
    59812, 116215, 75080, 82916, 228224, 1890, 116062, 60681, 83101, 45826, 249278, 124200,
    274200, 96366, 228894, 40010, 128321, 77942, 2064, 26181, 53246, 231821, 53330, 116853,
    257712, 60616, 155215, 3398, 54386, 95531, 116871, 11797, 259531, 234937, 29009, 229528,
    271517, 86251, 271276, 51213, 163399, 21940, 10249, 111310, 60690, 75148, 219326, 224514,
    146722, 109438, 207824, 145771, 100625, 32000, 104187, 107618, 261140, 40033, 13022, 221720,
    10346, 248285, 1797, 146095, 110886, 173752, 29525, 146814, 211216, 53427, 206731, 174857,
    39930, 168298, 237062, 145796, 48792, 229097, 61465, 54440, 23070, 116441, 77508, 231271,
    119105, 80594, 37235, 189914, 146890, 3571, 11206, 37272, 96304, 37290, 94654, 271525, 120518,
    10552, 40549, 231825, 229320, 26698, 131481, 102079, 173883, 181888, 268080, 158059, 242061,
    41697, 4910, 188354, 274143, 241695, 229440, 224907, 169431, 147234, 49652, 79741, 4656,
    41597, 32590, 4775, 221608, 26152, 51192, 158191, 33792, 242028, 33638, 193465, 11077, 171978,
    188291, 274211, 85867, 2211, 222713, 229116, 189308, 46042, 116452, 79385, 10565, 241621,
    191240, 40562, 243953, 131466, 257685, 86281, 37334, 61141, 86035, 78034, 34171, 167298,
    237650, 206113, 37490, 169618, 72124, 37525, 193483, 47788, 12288, 203607, 62373, 203628,
    46374, 37068, 137258, 243920, 244593, 224818, 77299, 199107, 239447, 143171, 124476, 26877,
    50270, 35270, 36027, 5016, 274232, 193505, 147176, 175346, 104847, 199340, 77335, 169411,
    244036, 151688, 248389, 46448, 222991, 41049, 138818, 207731, 224973, 175587, 21632, 22890,
    22906, 56057, 182340, 269321, 2971, 112025, 87367, 41832, 146679, 5127, 269340, 105480, 4715,
    228292, 4726, 75010, 85824, 274250, 84955, 157633, 75383, 180975, 221746, 53815, 266083,
    62238, 158093, 186057, 3858, 263807, 192864, 193372, 30469, 87273, 146341, 62324, 244764,
    4047, 129796, 175550, 83747, 83211, 206379, 12381, 40799, 131532, 26893, 78212, 63917, 4334,
    46389, 80781, 72946, 144693, 204939, 131739, 83294, 242082, 40993, 29941, 142566, 274260,
    152646, 55608, 112010, 152698, 64009, 180319, 41605, 124846, 72382, 138891, 79754, 23701,
    203672, 5160, 188405, 37156, 118394, 261260, 261389, 63176, 55383, 40303, 145033, 151649,
    156992, 155047, 122180, 192908, 103544, 124115, 245817, 271303, 144344, 218576, 274276,
    182373, 132262, 274288, 274306, 225297, 274327, 144766, 169741, 274343, 159169, 14349, 274356,
    172657, 188991, 73301, 274377, 225373, 231562, 263276, 186321, 14535, 274393, 192919, 269530,
    137435, 225383, 181138, 238050, 274402, 5399, 263969, 273548, 272506, 249332, 274430, 159489,
    167502, 274445, 249556, 274448, 246504, 274470, 14720, 274480, 225525, 274502]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [193867, 132656, 225606, 42229, 274519, 159595, 205327, 274541, 274545, 237210, 42457, 274574,
    65526, 274589, 155472, 271789, 27953, 274029, 65589, 245510, 182541, 155534, 274594, 159825,
    244635, 191833, 274054, 153023, 182569, 235232, 274608, 231584, 257997, 87956, 164430, 27009,
    170049, 159925, 170077, 272604, 125481, 30996, 160008, 274624, 268643, 274647, 191940, 269625,
    190135, 191983, 271811, 274662, 88415, 176711, 194856, 229809, 221978, 186846, 56438, 274682,
    274691, 274716, 271575, 133356, 267177, 274733, 240316, 81492, 140076, 274751, 267209, 274765,
    274771, 240888, 194944, 125957, 274790, 66592, 226256, 274800, 274822, 274838, 66677, 244146,
    271990, 6723, 274852, 264340, 177053, 80092, 153099, 274876, 274884, 195052, 274911, 43497,
    274922, 274935, 51514, 257386, 274945, 274966, 187120, 233580, 148787, 264430, 220464, 274976,
    155642, 274994, 258188, 43602, 242926, 275020, 275028, 275048, 249249, 170598, 260845, 155755,
    244491, 173129, 266126, 160756, 275064, 43851, 275080, 275099, 88933, 7029, 24549, 267307,
    187261, 226463, 275116, 275120, 271595, 275140, 155820, 272870, 190893, 273626, 272884,
    226534, 160889, 160908, 275162, 273645, 31192, 43977, 275169, 275197, 238614, 149174, 275203,
    133863, 187454, 134084, 275216, 275239, 89345, 182884, 258267, 275255, 95059, 201608, 275268,
    259064, 140790, 241654, 275294, 95095, 188726, 182957, 222968, 245940, 117780, 275301, 275319,
    275333, 164894, 243132, 275356, 122895, 275370, 16999, 114417, 258994, 177488, 275382, 89738,
    190210, 275397, 223779, 275418, 275438, 275453, 275466, 179779, 57757, 142110, 121110, 222053,
    157226, 80154, 230025, 260169, 244249, 44387, 168334, 17221, 201861, 273143, 258427, 243200,
    230042, 127027, 188796, 259436, 89936, 227046, 90006, 161796, 127087, 244528, 44599, 177758,
    275484, 275502, 266177, 275519, 68347, 261345, 44660, 153672, 266025, 79782, 266262, 134734,
    157331, 120174, 90244, 78839, 17796, 76610, 121224, 58046, 275524, 167800, 162228, 275537,
    183184, 270683, 58426, 99197, 259295, 227376, 167855, 99326, 99342, 244280, 127544, 247573,
    47926, 44941, 119977, 213856, 210670, 221233, 244303, 181438, 239823, 275555, 180036, 275576,
    122976, 275584, 38598, 34975, 241176, 207876, 79555, 79017, 275606, 79809, 99617, 243741,
    221391, 252402, 275628, 275646, 227634, 275660, 227692, 216136, 99720, 267882, 275674, 167962,
    256253, 109333, 239881, 248114, 273335, 150192, 275691, 74371, 243853, 99936, 178702, 190492,
    171706, 193206, 75744, 275697, 128047, 119756, 271702, 275725, 228046, 102018, 81852, 228070,
    102312, 239317, 19936, 178825, 228097, 269016, 228121, 178865, 273939]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [20088, 35107, 94135, 28280, 49430, 8098, 115798, 47103, 115847, 35867, 204097, 203152, 79182,
    35544, 47167, 123596, 92366, 109762, 49467, 272311, 154021, 27306, 207897, 94174, 25568,
    138003, 32303, 431, 192675, 116014, 36638, 31894, 526, 8481, 141190, 275739, 52025, 85145,
    49484, 204544, 150940, 244405, 203223, 206562, 70695, 173468, 47636, 48370, 108562, 203363,
    9149, 142163, 60380, 110368, 109965, 21530, 21685, 236549, 21100, 223955, 47217, 26345,
    102825, 91357, 151230, 168075, 77051, 216867, 214154, 9458, 35186, 245979, 203336, 247962,
    52470, 76027, 228316, 20859, 203302, 1088, 243881, 192764, 33286, 48556, 118214, 145471,
    33969, 1576, 222691, 59851, 96323, 33199, 77364, 92384, 198649, 21349, 10055, 184477, 29429,
    1545, 71220, 198813, 145441, 102840, 85616, 84838, 231950, 269261, 142250, 84936, 138529,
    185094, 146960, 146298, 2768, 77782, 37779, 185202, 93389, 70868, 49559, 8928, 203357, 116362,
    38807, 1656, 266628, 269244, 154858, 124008, 185767, 198940, 53154, 222193, 135360, 171987,
    154676, 266405, 46057, 185128, 146196, 108848, 22587, 21954, 105156, 97265, 111043, 243909,
    4069, 4970, 205797, 63419, 11474, 111667, 179034, 97393, 40885, 81128, 152473, 223090, 61728,
    224932, 40345, 241997, 204193, 141663, 184637, 224681, 37821, 208400, 29991, 4681, 228361,
    131538, 154783, 110364, 9230, 27692, 53123, 59601, 27739, 22181, 28743, 138475, 253947, 71253,
    35691, 166613, 169217, 86164, 147470, 36217, 207094, 207344, 144104, 30103, 246225, 154697,
    151276, 61476, 80609, 23080, 157818, 258780, 111258, 10164, 167188, 23209, 224365, 172334,
    124392, 63276, 260418, 166097, 143824, 33871, 232450, 63334, 78171, 22653, 129385, 138712,
    63366, 268764, 40848, 4312, 175711, 222380, 82042, 124945, 49641, 130602, 13510, 105328,
    102461, 246029, 147357, 71169, 169502, 121663, 4444, 32571, 73060, 63003, 14520, 14555,
    242473, 193546, 208989, 275754, 186462, 268859, 207505, 23872, 275773, 257935, 196548, 220140,
    233092, 204237, 106401, 125451, 274088, 269591, 15205, 148428, 272632, 200736, 268677, 101865,
    66055, 120886, 176762, 246826, 275789, 177080, 275802, 275811, 177219, 148719, 272824, 67267,
    233739, 275826, 174398, 272909, 270262, 119497, 210322, 273214, 90264, 141104, 149943, 270554,
    69066, 230151, 121316, 150088, 69212, 275841, 221359, 275866, 221392, 196188, 273705, 205864,
    183466, 273714, 180239, 115645, 121631]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [69881, 51548, 25275, 58931, 198464, 203184, 27433, 47980, 25374, 70100, 27333, 193246, 33469,
    203500, 52280, 272, 104131, 8991, 82452, 207967, 95192, 169193, 59076, 151327, 52508, 53088,
    104675, 5069, 120805, 147388, 83938, 55711, 61843, 124574, 9941, 1001, 52360, 60708, 71733,
    50159, 151350, 102858, 4795, 268305, 197074, 91432, 80503, 219437, 248107, 71475, 86072,
    108044, 71591, 147375, 232353, 55670, 122668, 249305, 259160, 122059, 203480, 23954, 237358,
    154248, 268622, 275883, 159912, 184379, 184119, 225833, 160088, 216670, 272861, 174373,
    273822, 150353, 270908, 101625, 173593, 123413, 99968]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [51548, 58931, 20104, 203126, 198458, 48045, 198464, 51783, 75803, 76750, 70100, 196962, 35600,
    36449, 45772, 115858, 29088, 75903, 25374, 39781, 20588, 51167, 59076, 51858, 505, 100338,
    102660, 231955, 207967, 20198, 70174, 30017, 102703, 102713, 45811, 39552, 35947, 203500,
    4795, 244583, 197074, 12247, 158620, 4153, 86072, 5069, 147388, 11601, 112043, 25478, 95486,
    9949, 1123, 49532, 8991, 198682, 27594, 82458, 52337, 93338, 61865, 31976, 50159, 60799,
    26502, 91432, 142900, 36862, 185112, 219437, 166677, 166550, 167275, 158450, 158474, 232334,
    87385, 87172, 3070, 83938, 254232, 65002, 275902, 23954, 98721, 159912, 184119, 43206, 275911,
    275921, 275937, 273822, 211511, 129285, 227275, 45435, 190472, 90980, 95625, 99968, 271010,
    183550, 183557]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [49891, 20104, 58931, 203126, 198458, 82191, 20304, 35590, 27333, 76687, 162, 51783, 109816,
    203192, 95830, 36449, 273877, 20198, 20550, 69981, 104131, 100338, 203274, 272, 27433, 50020,
    102662, 204621, 203502, 123725, 138209, 31722, 82452, 151327, 128304, 104489, 30017, 39264,
    71198, 21204, 1104, 52508, 237029, 1493, 1204, 95192, 259501, 151350, 12409, 232261, 240586,
    169193, 50755, 95254, 52360, 21381, 154601, 60799, 50039, 256618, 10378, 275958, 147472,
    22348, 120688, 131564, 32516, 219437, 166550, 63822, 208196, 62394, 77601, 237666, 2833,
    104830, 30542, 61715, 40334, 144573, 244780, 111895, 138809, 232190, 4650, 14036, 199432,
    61843, 124572, 200402, 143904, 5660, 268622, 184379, 140222, 261431, 201121, 272759, 275969,
    148695, 244210, 275998, 276001, 90186, 136198, 267823, 268124, 74277, 190472, 273384, 185572]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [51548, 49891, 20104, 198458, 76750, 51783, 27333, 95830, 48045, 198008, 36449, 35600, 203192,
    109816, 29088, 25553, 273877, 20198, 20546, 59072, 104489, 95486, 39781, 69981, 50020, 231955,
    51858, 102660, 151327, 93338, 30017, 70174, 71198, 100338, 52337, 128304, 1206, 154601,
    102713, 101703, 54597, 230478, 12246, 158620, 77601, 86072, 5069, 169193, 54202, 30645, 21204,
    9941, 45811, 49532, 31722, 39552, 35947, 52508, 1493, 174729, 102703, 61865, 259501, 60799,
    60552, 244583, 197074, 26502, 36862, 199176, 185819, 124759, 232240, 86663, 111895, 151735,
    138809, 232190, 167275, 63664, 3070, 199432, 55691, 124572, 254232, 164251, 65002, 106013,
    268622, 184119, 276026, 164489, 130075, 244210, 273195, 260366, 129285, 196042, 276042,
    247791, 190472, 99968, 185572]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [51548, 74538, 39158, 20104, 47103, 115847, 35867, 115798, 198458, 20198, 27306, 76671, 35544,
    75803, 47954, 48045, 165450, 20462, 211141, 28334, 76750, 95486, 25478, 59072, 20588, 141190,
    51928, 94174, 138003, 25553, 70174, 51167, 82796, 47146, 51858, 403, 109762, 8481, 29088,
    45772, 92979, 36638, 36449, 505, 35600, 115858, 130376, 115993, 70339, 107534, 93338, 102703,
    196962, 93303, 52025, 48358, 213528, 206562, 150940, 60136, 35190, 33455, 50755, 115951,
    47329, 39552, 104489, 207967, 59348, 49559, 214154, 1088, 9897, 60380, 77051, 216867, 213076,
    231950, 30017, 10055, 47217, 49532, 52838, 39781, 151230, 48564, 222691, 48370, 29429, 39893,
    198682, 82458, 85616, 165694, 231955, 243881, 61198, 101683, 93352, 26345, 35947, 236549,
    10820, 165720, 175202, 10996, 61924, 72607, 154697, 54519, 53889, 22587, 12246, 107842, 2772,
    5069, 37129, 4681, 30645, 9941, 9965, 52470, 100338, 8928, 53123, 27594, 145449, 203363,
    59601, 128304, 22181, 60708, 61865, 266628, 102713, 204446, 71253, 60799, 107574, 3204,
    185767, 60950, 204456, 276049, 10325, 219336, 26502, 3369, 173920, 266405, 135960, 154919,
    54416, 54458, 155233, 247994, 185094, 72058, 83616, 222669, 158584, 55096, 37553, 158597,
    105183, 193819, 154406, 40966, 86072, 40345, 86663, 232292, 257286, 184637, 252519, 211969,
    29404, 62931, 97721, 259657, 37140, 63664, 87385, 3070, 54202, 11626, 203317, 110279, 77364,
    110364, 52337, 1683, 124579, 269261, 253947, 189278, 131261, 151871, 154858, 124008, 60552,
    3282, 244583, 129711, 197074, 204477, 221698, 11018, 61918, 38954, 173830, 207094, 154676,
    137086, 10423, 136094, 54403, 50988, 61076, 36862, 185112, 61476, 85876, 80609, 223378,
    258780, 11816, 230348, 100533, 54597, 172334, 230478, 244000, 97198, 158280, 41344, 112291,
    163900, 143813, 260418, 230512, 46363, 4153, 154120, 81136, 62686, 128391, 143493, 86624,
    97499, 86678, 219422, 138809, 276067, 71169, 167275, 158474, 232334, 56043, 77782, 132031,
    185202, 112043, 272283, 14056, 14239, 223724, 276089, 237316, 276105, 272303, 200127, 176021,
    142396, 244087, 276117, 276128, 276153, 254232, 276167, 104289, 263924, 165582, 152861,
    159668, 23954, 200674, 106401, 132910, 184119, 176532, 271939, 200735, 271967, 125451, 274090,
    269591, 15205, 73441, 160048, 200736, 276026, 176697, 139981, 130075, 200913, 276188, 233509,
    43585, 197821, 43671, 276197, 262278, 261296, 88773, 261312, 81570, 170619, 259943, 262325,
    160721, 56823, 275921, 67267, 275937, 211519, 89034, 134124, 75703, 270183, 260089, 73945,
    137756, 255219, 114364, 89661, 260130, 276217, 149642, 266570, 44560, 149722, 34819, 237275,
    264852, 157312, 252366, 17670, 7958, 260366, 276233, 129285, 161933, 24806, 227275, 276253,
    69070, 99438, 69212, 99968, 135178, 69668, 272174, 272178, 271010, 276257, 183550, 183557,
    185572, 25216]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [20088, 25291, 94135, 49430, 204097, 69943, 79182, 203152, 92366, 116014, 47167, 80361, 70100,
    32303, 141171, 109848, 154023, 92788, 109965, 77824, 47701, 25598, 138214, 91357, 11601,
    198649, 21349, 28677, 39576, 102660, 203357, 102840, 27739, 168075, 59851, 269244, 205917,
    198940, 40053, 208399, 245979, 45811, 203336, 70868, 247962, 93397, 1545, 8991, 976, 21685,
    151084, 38807, 96284, 100749, 40440, 135360, 171987, 30103, 246225, 46057, 142900, 184554,
    224365, 157667, 151592, 156963, 224407, 36919, 124392, 97281, 214355, 141663, 232190, 158450,
    47818, 37779, 83938, 193546, 159912, 276277, 219015, 272824, 233699, 270262, 210322, 171180,
    115645, 162921, 276294]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [32236, 25291, 94135, 20135, 49430, 25303, 25357, 231903, 141156, 203192, 69943, 95138, 49810,
    20277, 82201, 154037, 32308, 51453, 35590, 70143, 173476, 109828, 28495, 92347, 116014, 80361,
    36337, 75835, 109848, 70100, 811, 168011, 198537, 20738, 39528, 131089, 154023, 207918,
    138214, 39576, 1257, 1264, 151084, 212513, 1217, 84849, 265581, 208399, 60100, 102660, 118232,
    93397, 110382, 8991, 77824, 269244, 10285, 100749, 86164, 212109, 235740, 30103, 246225,
    219437, 128269, 10232, 157667, 151592, 156963, 276312, 136965, 158351, 169089, 33848, 185386,
    243909, 206685, 41093, 158450, 146567, 47818, 271930, 119287, 87393, 260744, 13745, 105695,
    233182, 250418, 194171, 179732, 167000, 130842, 260610, 184330, 117828, 164965, 202642,
    272110, 239269, 210995]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [20088, 49891, 49430, 28280, 25357, 204097, 49810, 70100, 79182, 69981, 92366, 203192, 108562,
    141156, 49484, 198008, 116014, 32303, 52043, 20565, 70582, 20546, 223955, 47701, 21530, 36337,
    20790, 109965, 151327, 154021, 192675, 51725, 39528, 21349, 110057, 59681, 203357, 91335,
    70695, 91357, 27739, 21100, 269244, 142250, 34062, 2812, 243909, 191387, 245979, 93389, 33286,
    247962, 50020, 92530, 102660, 110368, 198813, 102840, 168075, 38807, 259501, 101703, 84936,
    86164, 172191, 30103, 246225, 46057, 53578, 128269, 10164, 10232, 123432, 224407, 124392,
    158620, 13544, 120797, 151735, 141663, 206685, 232190, 121663, 13657, 174025, 4587, 37779,
    119287, 276330, 87946, 233092, 65943, 176762, 244645, 79147]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [20088, 25303, 25357, 49810, 204097, 35590, 203192, 102654, 69943, 108562, 92366, 141156, 80361,
    179, 20546, 36337, 91124, 198008, 32303, 173476, 25598, 154037, 51453, 168011, 20565, 20738,
    52043, 174729, 70582, 21100, 20790, 637, 138214, 1264, 110057, 59681, 154601, 192675, 39528,
    1257, 118232, 110001, 70695, 212513, 85602, 110164, 1217, 10285, 100749, 235740, 34062,
    230377, 63834, 154133, 120797, 100706, 72347, 60100, 50020, 92530, 102660, 203357, 102825,
    110397, 33969, 168075, 38807, 259501, 96284, 101703, 154838, 212109, 46057, 151523, 128269,
    232122, 10232, 261595, 156963, 276312, 97281, 41416, 243909, 191387, 173524, 151735, 12762,
    141663, 206685, 232190, 265581, 224681, 87393, 14036, 263899, 263919, 209136, 87946, 233092,
    79493, 172833, 233168, 235855, 244645, 266130, 167000, 265871, 114325, 153601, 202642, 276294,
    228080, 276347, 79147]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [204272, 20088, 49430, 20104, 28280, 8098, 47103, 35871, 198458, 35544, 79182, 20304, 162,
    49467, 198008, 103, 28389, 20198, 32303, 92366, 35590, 79600, 109816, 192675, 51732, 36638,
    8313, 116014, 211191, 36449, 299, 51858, 189801, 100221, 95830, 33493, 20565, 244405, 108562,
    223955, 142163, 39264, 109900, 91357, 203336, 48370, 20790, 70695, 204621, 151327, 59905,
    235539, 20550, 45811, 21530, 21381, 60430, 198682, 91335, 33973, 102840, 185687, 231955,
    243881, 180794, 181727, 203357, 52337, 237029, 168075, 84838, 38807, 1493, 28743, 1204, 36751,
    32450, 276358, 102825, 52508, 123796, 93421, 93086, 9458, 61715, 77364, 60380, 198813, 59733,
    128304, 22172, 27739, 60164, 236549, 131386, 54599, 123436, 274123, 249187, 13343, 243909,
    232565, 158638, 206164, 40334, 188502, 158813, 21204, 192764, 33286, 1104, 247962, 50020,
    109965, 102662, 76119, 228316, 38876, 21396, 1576, 85616, 168776, 85599, 70961, 154601,
    101703, 60799, 154858, 185767, 175202, 3229, 50039, 151431, 154676, 130559, 229511, 94630,
    30103, 40507, 246225, 2355, 154697, 34023, 151276, 228330, 222413, 63822, 276370, 53927,
    121744, 2768, 27898, 120742, 2812, 77601, 237666, 2837, 12429, 33919, 179034, 175711, 232261,
    138998, 102156, 152473, 4408, 62716, 13544, 138809, 124823, 110279, 71198, 93389, 21349,
    184477, 31722, 27692, 36605, 91495, 22196, 168149, 10820, 151346, 173805, 142250, 169217,
    60923, 37195, 85643, 53213, 259547, 191438, 147472, 268743, 171987, 173920, 22348, 261082,
    244432, 30125, 46057, 231465, 243941, 2398, 207409, 53024, 23080, 22386, 146196, 206792,
    128261, 246247, 10164, 169050, 224365, 35981, 124392, 166097, 143824, 193819, 30510, 185799,
    204879, 96536, 208196, 138712, 142925, 111665, 104830, 30542, 242251, 186096, 242208, 146422,
    151666, 240586, 111732, 105328, 40978, 49035, 224932, 111895, 203445, 82517, 276394, 46538,
    225393, 208989, 257888, 106074, 256457, 5660, 98510, 242508, 98583, 276415, 250145, 225739,
    276428, 15024, 98749, 93936, 225820, 176762, 276436, 130695, 201121, 275969, 274099, 233586,
    24493, 265748, 43599, 173026, 164677, 276462, 244210, 44216, 264559, 179748, 270232, 57766,
    74039, 207762, 273124, 177656, 260235, 244522, 178210, 234439, 121316, 118907, 276477, 196188,
    74277, 115458, 115489, 230189, 244552, 107181, 244397, 190472, 273384]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [27240, 35107, 203126, 58931, 82191, 272311, 76687, 92703, 76748, 123725, 27333, 109762, 31894,
    70180, 431, 115847, 272, 150940, 1041, 10055, 52407, 9151, 21304, 222691, 231801, 4970,
    111966, 185609, 138209, 1681, 224190, 13510, 27306, 95254, 198649, 48556, 70868, 47217, 71670,
    8928, 110368, 71220, 53123, 145471, 203363, 203502, 198940, 48623, 22306, 276490, 10378,
    136080, 54403, 131564, 185094, 224736, 225023, 111043, 214504, 124449, 12409, 12435, 145882,
    231517, 257871, 225538, 268859, 148695, 254904, 275998]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [35107, 49810, 82191, 76750, 272311, 109762, 76687, 94174, 431, 59128, 20735, 25478, 29088,
    143481, 76928, 115847, 150940, 10055, 47636, 25553, 110057, 100338, 85602, 222691, 10234,
    39528, 48556, 26345, 53123, 145449, 203363, 175408, 244583, 135360, 185094, 63276, 123651,
    82042, 13510, 86663, 27306, 59348, 9514, 70868, 47217, 71670, 8928, 110368, 145471, 151230,
    59601, 203302, 269261, 71803, 232102, 136094, 61476, 241414, 173863, 172334, 230478, 63334,
    143585, 40848, 11474, 123463, 132082, 109473, 97468, 124945, 49641, 107998, 222461, 151735,
    166943, 268859, 23872, 148695, 38030, 261312, 27170, 69550]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [69881, 69906, 27240, 28288, 58931, 76687, 92703, 82191, 235694, 157538, 109762, 8254, 123725,
    49488, 27333, 272, 49810, 92317, 38863, 21304, 231801, 111966, 25460, 185609, 21656, 52407,
    1556, 224192, 76928, 70111, 1045, 138209, 9151, 1681, 122503, 131564, 185116, 244448, 230478,
    62518, 96669, 145882, 225538, 226402, 226981, 195719]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [35107, 74538, 25377, 49810, 25460, 69921, 82191, 76750, 20646, 94174, 109762, 204290, 76687,
    20735, 179, 8254, 431, 141156, 76928, 28406, 70181, 29088, 203275, 115847, 192632, 49488,
    110057, 85602, 47632, 46143, 27306, 76703, 150940, 39528, 26345, 21422, 1556, 175408, 244583,
    128405, 10234, 123651, 12435, 82042, 86661, 154037, 25478, 193427, 59348, 9514, 21656, 71668,
    8928, 145471, 59627, 151230, 1681, 222691, 242004, 22999, 79886, 232102, 136094, 276507,
    241414, 185094, 230478, 225009, 62518, 124945, 151735, 225538, 235855, 244645, 276512, 242949]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [204272, 84749, 74538, 39158, 20104, 115847, 49810, 47103, 35871, 198458, 25357, 20198, 204290,
    79182, 25377, 35544, 49467, 179, 165450, 198008, 20462, 35590, 141156, 32303, 431, 27306,
    76750, 94174, 8497, 95804, 25553, 108562, 36449, 36337, 223955, 20546, 59128, 76928, 95486,
    403, 70181, 76703, 82796, 109762, 211191, 29088, 79600, 92366, 189801, 20565, 25478, 183639,
    33525, 20735, 51858, 38863, 115951, 110248, 28334, 92989, 60380, 47632, 142171, 84800, 150940,
    39435, 49532, 21530, 198682, 60430, 79955, 8908, 121696, 110057, 80517, 231955, 235539, 25634,
    39840, 26345, 22183, 154601, 59905, 181727, 59348, 20790, 49559, 91335, 151230, 165694, 9514,
    10055, 50020, 52470, 59681, 39552, 198813, 145449, 70695, 33969, 80813, 45811, 145633, 39893,
    102825, 151327, 168075, 236549, 85602, 222691, 243881, 10285, 60799, 165720, 84936, 175408,
    10996, 53578, 46143, 107842, 211285, 117289, 242068, 152473, 86747, 71198, 39528, 100338,
    102660, 118232, 203357, 35947, 39781, 203363, 102840, 52337, 128304, 1683, 85599, 38807,
    259501, 269261, 60722, 173805, 204446, 154838, 131261, 83121, 71803, 244583, 173920, 230452,
    40507, 46057, 128269, 10232, 35981, 185094, 123432, 41672, 29782, 167246, 63834, 13343,
    243909, 77615, 123651, 96584, 107968, 63387, 104248, 50285, 41448, 82042, 111168, 4408, 49035,
    86064, 40345, 86661, 120797, 138809, 1104, 85337, 184477, 93352, 92530, 47333, 46185, 52838,
    39870, 8928, 76119, 70961, 151871, 72536, 175202, 3229, 242004, 37195, 172191, 50039, 197074,
    207193, 204477, 21810, 27764, 232102, 154676, 94630, 136094, 135960, 154919, 30125, 151523,
    61476, 53024, 151561, 1883, 241936, 34062, 230377, 230348, 100533, 241414, 222413, 230478,
    137325, 41656, 244000, 234978, 185917, 143813, 86553, 34300, 91650, 29849, 232401, 55096,
    224488, 22592, 276540, 260418, 166097, 193819, 30510, 96536, 4021, 158642, 143585, 2837,
    72201, 232489, 104830, 77704, 123463, 242208, 151666, 152455, 222461, 244780, 143074, 154404,
    97499, 146489, 97554, 86678, 111895, 151735, 81155, 14239, 139328, 237316, 82133, 242347,
    87690, 41965, 244833, 142396, 244087, 105860, 169767, 73287, 276117, 222477, 276394, 46530,
    254232, 235138, 244867, 65002, 106072, 147923, 164317, 225679, 242508, 159669, 225739, 87946,
    233092, 225820, 139981, 248979, 220364, 130075, 200896, 176762, 233509, 244645, 206463,
    276556, 24493, 38030, 233614, 66973, 43585, 261312, 137756, 89661, 203962, 67971, 220909,
    245734, 276565, 195802, 276589, 157271, 187830, 266570, 34819, 161854, 270806, 276253, 127788,
    239197, 245859]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [20088, 28280, 35107, 138003, 115798, 20646, 91124, 51167, 48370, 141190, 204544, 79588, 1204,
    154021, 70174, 85145, 244405, 109900, 59502, 91357, 84838, 63276, 41416, 120742, 72914, 13544,
    36638, 33286, 9965, 145471, 85616, 28743, 79926, 61159, 60708, 40394, 142250, 154858, 85643,
    53213, 26502, 266723, 95644, 246225, 151276, 146196, 124392, 46363, 22653, 237666, 63419,
    11474, 116681, 179038, 186096, 188502, 40978, 266458, 219422, 151304, 164251, 276603, 256457,
    23872, 276613, 235855, 276436, 265748, 262325, 244210, 44216, 99438, 234439, 27170, 276635]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [51548, 20088, 25303, 138003, 20646, 102654, 91124, 505, 47146, 25598, 51167, 80361, 75803,
    154037, 20588, 70174, 20837, 154346, 41416, 36638, 101683, 9965, 85519, 1217, 61159, 26502,
    128405, 33746, 46363, 246143, 71574, 151304, 164251, 165582, 276613, 230574, 200913, 235855,
    276649, 259943, 262325, 99438, 234439]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [20088, 28280, 35107, 69921, 47160, 103, 8098, 162, 91124, 79240, 20646, 28389, 116014, 27505,
    212502, 244405, 109900, 84838, 1556, 28743, 60303, 70111, 59502, 36605, 21381, 91357, 128405,
    41416, 120742, 87031, 12435, 36638, 245805, 60108, 33286, 21656, 71668, 145470, 237029, 1204,
    142250, 154858, 85643, 79886, 229511, 146196, 119034, 124392, 237666, 206164, 179034, 186096,
    146422, 13544, 93936, 235855, 276436, 24409, 265748, 245855, 242949, 244210, 255235, 44216,
    57762]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [28280, 25303, 69921, 138003, 326, 51167, 79240, 102654, 80361, 91124, 70111, 92339, 20646,
    116014, 184413, 154037, 27505, 204544, 1556, 168011, 231903, 212080, 1204, 150866, 33493,
    245805, 59502, 60100, 52699, 20837, 212502, 213546, 32450, 26502, 128405, 229511, 33746,
    41416, 102720, 31722, 53123, 207724, 237035, 79926, 1217, 60303, 60708, 40394, 189278, 72510,
    53213, 10325, 212109, 194247, 119034, 163900, 136962, 212183, 120742, 30542, 179038, 246143,
    266458, 71574, 151304, 237981, 276669, 164251, 276603, 264140, 23872, 276613, 265682, 235855,
    276436, 265744, 195598, 114303, 244210, 244730, 99438, 79032, 45265]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (0, 4, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,7,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,5,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,7,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,5,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,3,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,3,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,1,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,3,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,1,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,1,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,7,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,5,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,7,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,5,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,3,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,3,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,1,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,3,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,1,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,1,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,-1,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,-3,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,-1,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,-3,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-1,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,-5,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (0,4,4) (7,-7,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,-5,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (0,4,4) (5,-7,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-3,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-1,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-3,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-1,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-3,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-1,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-5,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (0,4,4) (3,-7,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-5,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-7,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-3,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,4,4) (1,-1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,7,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,5,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,7,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,5,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,3,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,3,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,1,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,3,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,1,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,1,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,7,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,5,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,7,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,5,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,3,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,3,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,1,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,3,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,1,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,1,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-1,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-3,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-1,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-3,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-1,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-5,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-7,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-5,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-7,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-3,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,-1,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,-3,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,-1,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,-3,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-1,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,-5,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (0,4,4) (-5,-7,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,-5,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (0,4,4) (-7,-7,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (0,4,4) (-3,-3,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (0,4,4) (-1,-1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,4,4) (0,0,1) (1,1,0) R01.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (0,4,4) (0,0,1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo3.R01.PosZ
