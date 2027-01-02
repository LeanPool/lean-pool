/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R02Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R02.NegZ
/-- Packed bitset 0 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask0 : Nat := sunMask% [
  "g108/1314ff465fff43bcff0214ffcfdcffffffff0294ff0f1cff33f7ff8e9fff9e9fffff7eff0216ffcfd",
  "cffcfdcffffffffcaffff531fff0119ff445dff509dff1119ff8f99ff001fff001bff2f3bff3ffbff0f1ff",
  "f989fffff3bff0019ffff5dff9fdfff4019ff423dff733ffff990fff6f6ff409cff0098ffffffff009fff1",
  "090ffffffffb3f3ff059fff989fffffbaff0190ff46dcffaffaff40d0ff53b1ff519fff1f10ffdfdcff5f9",
  "cff1f10ffdfdcffff1fff9f9cff1f18ff3ff3ff1f1fff9f9fffffffff1f10ffdfdcffdfd8ff7f32ff7f32f",
  "fff1g111/b114ffdd54ffd19fffff16ffbfbeff911fffd554ffff3cffb3f7ff951g12/effd574ffd75dff9",
  "fdcffd114ffd334ffd11fff071aff46deff469cfff418ffff9aff441fff8f1fff0f18fffffbff041g11/3a",
  "ff0418ffffffff8ff8ff4418ff6f38ff751fff2510fff454ff609fff2890ffaf98ff667fffffffff2f18ff",
  "bbfbff3f1g11/3affffffff665cffefdcff6010ff6230ff711fff89f8ffccdcffc89cff9999ff8f98ffeab",
  "fffffffffdfb9ffbbfbffccdfff999fffffffffc89cffcedcff8fd8ffc998ffcaf8ffdd9g112/9d8ffccdc",
  "ffc89eff8898ff8f98ff8f9fffaabbff8f98ffffffffaebg11/bbff88bbfffeddff8fd8ffc89cffffffffd",
  "99fffabbaffccdcffc89cg14/889fff88f8ffffffffbbfbffcc9fff989ffffffaff8898ffcedfff8fd8ffc",
  "9b8ffcab8ffd9ffff8f9affcfdeffcf9effff9aff8f9aff8f9fff8f9aff8f9affbfffff8f9g12/affffdef",
  "fcfdeff8fdaffcf9affcfbaffdf9fff29f0ff4f54ff489cff0891ffaf98ffffffff5c54ffffffff3ffbff0",
  "e1fff989fffff3aff4810ff4e5cffcfdfff4f10ff4a30ff599fff3910ff6454fff09cff2010ffafd8ff281",
  "fff2011ffaf98ff33f3ff241fffb89fffff3aff2010ff66fcffaffcff6012ffeaf8ff751fffffffff5555f",
  "f519dff1111ff9fb9ff111fff1111ff1f1fff33f3ff555fff999fffff3fff1111ffffffff9fdfff55f1ff7",
  "333ff511fff63f2ff6ef6ff6ffeg11/aff22ffff62ffff2ffeff33g10/bafffffffeff2af2ff76feffeffa",
  "ff6ff2ff6af2fff3g10/5d77ff53ffff1133ff9f9bff1d1fff1153ff9fffff33f3ff151fff999fffff7bff",
  "111fffffffffdfdfff5313fff377ffd99fff019fff445ffff09ffff0ffff8f9fff209fff111fff0f1fff37",
  "ffff1f5fff999fffff3g10/67fffaffffff01fff423fff555g112/555fff555fff59ffff51g10/d1ffff59",
  "9ffff19fffffbfff55ffffd9fffff3bffff77ffff5dfffffffff559fff731ffffffff4512ff44f6ff459ef",
  "f0ff2ff8f9fff041fff0412ff0f9aff37f3ff04ffffbdffffff3bff1553ffffffff8ffaff4412ff46b2ff5",
  "55fff011fffc45fff609ffff01fff9f9fff4f1fff889fff4f5ffff3ffff0f1fff999fffff3fff0f1ffff75",
  "fff8fdfff40fffff23fff511fff"]

/-- Packed bitset 1 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask1 : Nat := sunMask% [
  "g246/e4g10/eg41/bg18/3fffffddfffffffffeg18/6g17/7fffff5ffffffdg15/dfddffeffffff5ddffff",
  "ffffdddg30/dg23/3g35/9g128/bdg22/bfbg18/dfffffffffdg24/ddffffddffffdfffdfbffff7dfffffb",
  "ag23/bfffdg13/9fffffbg35/9fffcffffffbcfffdbg30/dfff7g48/dffffffdfffddg10/5dg220/9fbg20",
  "/9fd9ffbg11/bffbg34/ddff9ffbfffbddffffffffdfdg33/aag28/9f9g15/cfdg10/bfbffcfb9ffd9ffff",
  "bffag20/9g17/8ffag32/dfffff8ffafffffefffffaffdffffffbfag22/bbg27/effffd99g15/dfdcg11/9",
  "ffdab8ffd9ffffbffag20/bfffffag11/affffffff3g26/efffffbffffffffaffeff8g248/bfbfffbg24/7",
  "g35/7fffffbfffffbbg250/dg13/dfffffffffdg43/dg10/bfffffffffeg11/bfbg15/effffffff3ffffff",
  "ffbg23/effafffffefffffag57/7g41/6fffffeg10/"]

/-- Packed bitset 2 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask2 : Nat := sunMask% [
  "g246/e4g10/eg41/bg54/7g17/7fffff7ffffffdg21/eg50/dg23/3g35/9g128/bg23/bg61/dg11/bffff7",
  "dffffffbg23/bfffdg55/bg11/eg95/dg16/dg220/9fbg20/9ff9ffbg11/bffbg38/9ffbg14/dfdg65/bg3",
  "5/bffffbfffffffag83/ag11/effdffffffbfbg23/bg32/db9g34/bbfffd9ffffbg23/bfffffbg53/bg11/",
  "effeg279/7g41/bg257/dg23/dg209/7g47/eg10/"]

/-- Packed bitset 3 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask3 : Nat := sunMask% [
  "g246/ecg10/eg60/bfffffddg28/7g17/7g12/dg21/eg17/dddg30/dg23/7g164/bdg22/bfbg18/dg40/dg",
  "11/bffff7dffffffag23/bfffdg19/bg47/eg333/dg24/ddg142/bg35/bbfffbfffffffag95/affdg31/bb",
  "g32/d9dg34/abaffd9g354/bg76/bbg250/dg233/7g47/eg10/"]

/-- Packed bitset 4 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask4 : Nat := sunMask% [
  "g246/eg53/bg18/bg16/eg36/7fffff7ffffffdg15/dfdfffeg50/dg23/3g35/9g128/bg23/bg55/dfffff",
  "dfffffffffdfbffff7dfffffbg95/bg89/dg22/ddg220/9fbg20/9ff9g14/bffbg35/dffdg17/dfdg65/bg",
  "15/cfdg15/efbbffd9g113/bfbg23/bg32/d99g15/dg17/dbbbffd9ffffbg23/bg53/efffffbg11/eff8g2",
  "79/7g41/bg281/dg43/dg165/7g47/eg10/"]

/-- Packed bitset 5 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask5 : Nat := sunMask% [
  "g246/ecg52/bg18/bffffffdg28/6g17/7fffff5ffffffdg21/effffff5dfffffffffdddg30/dg59/9g128",
  "/bdg22/bfbg18/dg40/ddffffdfffffbffff7dfffffbg28/dg59/cffffffbfffffbg328/9fbg20/9fd9g14",
  "/bffbg38/9ffbfffbddg76/9g28/bfbffefbbfffbg113/bfbg22/bbg27/efffff99g30/9fffabafff9g55/",
  "7g41/efffffeg250/bg28/7g35/7fffffbg257/dg23/dg209/7g47/eg10/"]

/-- Packed bitset 6 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask6 : Nat := sunMask% [
  "g108/57f4ffffffffeffcffffffffcffefffffffffefcff4ffdfffff7ffffffffdeg10/76g10/dg17/57ff",
  "ff015g11/ddg15/81ffff3bfff2g17/989fffffffff26g10/dfdfffff1dffeefffffbbffffddg28/7g28/d",
  "cdfffffffff6g11/effffff5ddffffffff5ddfff1f10g11/effffffffdfdcffff5fffff9cff3f7ag26/3g1",
  "1/dfdfffff3affffbbg116/b5g12/dfffffffffbfbg11/55ffff7dfffff7g21/7g10/dfdffff51fffffbff",
  "fd71fffffdag11/cg10/dbfffddfffffdfffffd8fffffbg21/eg17/cdg123/a9fcffffffffefdcffffffff",
  "cf9cg14/dffffffbg10/99bfffffffffeeg10/cfdffffddcfffbfeg117/9f8g10/deffffffffaf98ffffff",
  "fffabfffefddg26/aeg10/effffffabcg16/bbffffffffefddg15/ddffffafbfffffffffbfbffffffff999",
  "fffffffffeeg17/bbbffefbbfffbg138/bbfffffffffc56g20/d8dfffffffff7g11/dffffffffbffffffff",
  "d9g126/ddffffffffbffbfff11ffff119ff9fdffffbf3ffffffff999g10/7g10/dfdffff5f9fffffffff71",
  "g135/bfbfffffbffff37g33/37g17/77g10/bbfff2g13/dfffffffffcf9fffff9fffffffffafdg15/9f9g2",
  "1/eg17/5g114/7f7g27/dfffff5fbfffff9fffffbg39/df9g16/bg12/effffffffbg13/3fff3ffafffff3f",
  "fffffffbg11/3g19/7ag15/7g24/dfffffdffffedg21/dfdg21/dfdg10/efffff7dfff"]

/-- Packed bitset 7 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask7 : Nat := sunMask% [
  "g132/dg14/dg20/dg41/dfffffebg29/cfffff7ffffeg30/7g12/dg16/bbffffddg28/7g29/edfffffffff",
  "eg11/effffff5ddffffffffdddg30/dg14/bffbg46/3bg122/bdg22/bfbg11/5g45/dfdfffff1g10/71fff",
  "fffag11/cg11/bfffdg19/bg39/cg125/bfeg11/dg10/9dg21/bg11/9bg10/eg12/dg10/bfeg117/dg24/d",
  "dg65/dg29/dg15/dfffffeg22/9bbg29/bbfffffbfffbg138/bbfffffffffd7g21/d8dg30/bffffffffd9g",
  "352/bfbg10/77g33/b7g17/77g10/bbfffbg23/df9g15/bg17/9f9g39/dg144/dfffff7fffffffdg64/bg1",
  "2/effffffffbg13/7g12/3g20/bg19/7eg51/eg59/eg10/"]

/-- Packed bitset 8 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask8 : Nat := sunMask% [
  "g123/cg21/efeff5ffffffff7ffffffffdg11/76g10/dg18/7g35/cfffff3g35/7g23/efffffbg64/deg10",
  "/eg11/effffffffdg38/dffdg14/3g50/bg146/bg59/dg18/7g19/cg11/bfffdg19/bg179/dffffffffcff",
  "cg21/bg10/99g10/eeg10/cffffffffcfffbfeg131/effffffffbff9fffffffffeg34/aeg10/effffffffc",
  "g51/afbg20/bbg11/eg19/bfffffbfffbg139/bfffffffffef6g21/ag31/bfffffffffbg352/bg47/37g29",
  "/bg28/cg17/ag17/9g23/eg17/7g144/dfffff7fbg11/bg41/bg29/effffffffbg17/7ffffffff3g20/3g7",
  "2/eg22/dg36/eg10/"]

/-- Packed bitset 9 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask9 : Nat := sunMask% [
  "g247/cg10/eg53/eefffffbg35/7g29/edg21/effffff5ddffffffffdddg18/eg11/cffff7g11/7g47/bg1",
  "47/bfbg57/dfdffff79fffffbffff7dg18/cg11/bfffdg19/bg39/cg355/effffffffbfd8g14/eg41/efff",
  "fffefcg29/dg35/bg10/9g29/bbffefbbfffbg138/bbg33/8dg30/bfffffffff9g352/bfbfffffbg58/7g1",
  "1/bg28/df9fffff9g11/dg15/df9g39/dg144/dg91/effffffffbg26/3ffffffffbg32/ag111/eg10/"]

/-- Packed bitset 10 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask10 : Nat := sunMask% [
  "g120/effcffffffffcffefffffffffefeff6g17/deg22/dg18/7g35/cfffff3g35/7g29/bg35/7g28/dcg1",
  "0/6g11/effffff5fdg29/effffffffdffcg14/7g197/bg48/7g10/dffffff5g11/7g19/cg11/bfffdg19/b",
  "g39/dg355/effffffffbff9fffffffffag34/aeg10/effffffffcg26/eg24/afbg11/bffffffffbbg10/ee",
  "g19/bffeffbfffbg149/efeg21/8g31/bfffffffffbg136/bffbfff1fffff3fbg11/3ffffffff99g11/7g1",
  "0/dg18/7g136/bg12/bg34/37g17/7g11/bg28/cg17/ag17/dg23/eg162/dfffff7fbg11/bg71/eg26/7ff",
  "ffffff3g20/3g20/ag51/eg65/7ffff"]

/-- Packed bitset 11 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask11 : Nat := sunMask% [
  "g229/dg10/9ffdffaaffffeefffffffbg57/bffffffbfffffffffc59g15/eg18/3fffff7dffff99fffffbf",
  "ffffffffdfdfffefffffc0dfffd3bfffd19g17/bg12/dffff3g11/3ffffff3g35/9ffffbfffffbbffffbg1",
  "11/b9g10/d5dfffffffffbfbg10/5ffffffbfffb3fffffddg23/ddffffddffd99fffdfbdfff1dfffbfbfff",
  "ffffffe7g17/73fffafffffag12/6g34/e7bfffef3g10/dg11/ddg41/dg23/dffffffdfffddffffffdfffd",
  "dg220/9fbffffffffedg10/9fddffffffffbffbffafbbfffffffffeg25/dffcfdffffbddg26/cd9g21/aef",
  "bffffffffbbfbffffdfffff9g27/ebbbffeabbffd9g115/bffffffffdf9g11/ddffffffffdg14/bffffdff",
  "fdf9fffff7fffffffffdfdg12/9ffdfb9ffff9fffbdbg10/d9g16/bffffeff3ffaffbffbfffffff5fffff9",
  "fffff3fffffffffefffffbfffffe09bffeafbfffd9g15/dd9fffffffffdffdffbb3fffbff7ffbf3ffffbf3",
  "fffdffff99dfffff3g15/9fdfffddf9fffb3bffdf9g124/7g10/bfbfffbf3fffb7f3ffffffffb3f3fff77g",
  "34/7fffff37g239/9g17/3ffff5g17/75fffff9fffffbg11/dg16/73dg116/bfbfffffffffefbg11/bffff",
  "fffffaeffffeffffff3g18/bg21/e2fffff2bfffffbfff"]

/-- Packed bitset 12 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask12 : Nat := sunMask% [
  "g246/eg72/bffffffbg46/bffffffdffff9g18/dfffeg12/bg61/3g35/9g128/bbg22/bfbg21/bbffffffd",
  "g23/dfffffdfffffffffdffffffbdfffffbg161/dg23/dg22/ddg220/9fbg20/bg17/bffbg35/dffdfdg77",
  "/dg42/bffd9g220/bg44/bffbg35/bg11/effbg250/bg29/7g40/bg325/dg158/eg54/eg10/"]

/-- Packed bitset 13 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask13 : Nat := sunMask% [
  "g246/aag71/bg16/eg36/7fffff7dfffffdg21/effffff5dfffffffffd5dg17/bg12/dffff7g11/7g42/df",
  "fffbg123/b9g24/bg21/b3ffffffdg29/ddffff9fffffbffff1dfffffbg29/bg59/bfffffbg334/9fbg20/",
  "9fddg14/bffbg38/dfdffffbddg28/bg33/bbfbffffdfffff9g28/bbbffffbbffd9g115/bg52/dfffdf9g3",
  "0/9ffffbbg53/bg47/bfffffbg248/bfbfffbf3g23/7g34/7fffffbg454/eg29/effffff7g41/6fffffeg1",
  "0/"]

/-- Packed bitset 14 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask14 : Nat := sunMask% [
  "g240/bfffffeg14/bg57/bg199/dg16/bg112/bg24/bg29/dg23/dfffffdfffffffffdffffffbdfffbg41/",
  "bg121/dg23/dg23/dg220/bfbg20/bg17/bffbg38/dfdg77/dg40/bfbffdbg220/bfbg42/bg53/bffff9g2",
  "45/bg22/bffffff7g40/bg306/dg18/dg116/bfbg23/bg15/effffffbg54/bfff"]

/-- Packed bitset 15 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask15 : Nat := sunMask% [
  "g240/bfffffafffffeffffffffbg57/bg139/dg16/3g42/dffffbg123/bbg24/bg17/bfffbfffffffdg23/",
  "ddffffddffdb9g10/bdg95/bg340/bfbg20/9ffdffffffffbfffffafbbg38/efdffffffdg50/ag11/bffbf",
  "fffdg34/bbbfffffbfffbg115/bg23/dg23/bffffffffdfffffff7g11/dg12/9g14/bfbg42/bffbfffffff",
  "7g11/3g23/bffffffbffff9g27/dffdfffbg19/3ffffffffdbffffff3g15/dfdfffdff9g10/9g137/bfffb",
  "fffffbg19/7g40/bg294/bg11/dg135/bfbg23/bfffffffffafffffeg47/ebg16/"]

/-- Packed bitset 16 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask16 : Nat := sunMask% [
  "g108/dffdffffffffc7fcffffffffdffdffffffffd6ffffeg17/deg22/cffdg15/7ffff9b99ffd75fffd79",
  "dffffffffbfbbfff21fffb7bbffbg25/3g17/dfffdf19ffeabffffbffffffddffffffffcedcg15/effffde",
  "dcg20/dedg21/effeffdfddg16/bbfffffdffffbeg11/cffff3fffffbfffff7g42/dffff3fffffbag116/b",
  "bfffffffdffd7dg11/beffffffffd7d4fffffffff7f7g32/dfdcffd39ffffbbefff3ffffff9bfffffffffe",
  "9cg10/9afffe9fffffdfffffdffffffbg39/e9cffffbg334/bd9ffffffffce9effffffff9f99ffffffffbe",
  "bfff8fdg23/bg15/cfdcfffabcg15/bbfffdfddffce9cg20/bef8g11/bfffffffffb9g21/dfddfffbb9ffe",
  "abafffbg112/bbf9ffffd5ffefdcg10/ddfffffffffe5cg11/bffffffffbb9fffff7g23/51ffeabafffbg1",
  "18/dff5g14/9ff9fffbffffbff7g11/3ffffffff9bg22/dfffffdff1fffffffffbg120/77fff7g10/bfbbf",
  "fff3fffb773ffbg18/bbg28/777fffffffffbffffdb9fffd75ffff69fffffffffdf9ffffaffffd71fffcf7",
  "ffff7g10/dfdfffff3g15/effffff2ffffeabffff77g118/7dffff79g17/dffff79fffff5g17/9fffff3g2",
  "9/bg11/bbfffffffff7feffffffffbfbffff63ffff73efffffffff7f3ffffffffbfffffff3g18/efff632f",
  "ffebg11/bffff7ffffe6bg11/bfffffbfffffbg10/7g12/bfffffbg15/efffffe6fffffebfffffffff"]

/-- Packed bitset 17 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask17 : Nat := sunMask% [
  "g230/9g16/a1g53/dfffffffffeabffffbffffffdg28/eg29/edg21/efffffffddg28/beg11/cffff7g11/",
  "7g42/dffffbfffffbag116/bbg12/dg11/bg12/7fffffffff7g36/ddfffb9fffffbffff3ffffffbg29/bg5",
  "8/ebfffffbg334/bf9g10/9effffffff9f99fffffffffeffffag41/cfdefffafcg16/bfffffffffef9eg21",
  "/efag22/9g28/bbbffefbafffbg113/bf9g33/efeg21/b9g30/9fffabafffbg136/bffbfffbfffffff7g20",
  "/9bg22/dffffffff9g146/bfbfffff3g58/7g11/bffffffbg11/9fffffffffdf9g33/dfdg35/bg154/7g19",
  "0/eg36/7g47/eg10/"]

/-- Packed bitset 18 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask18 : Nat := sunMask% [
  "g123/cffffffffdg12/6ffffeg17/deg22/cg18/7g18/dg16/21ffff7bfffbg43/dfffff9fffebbffffbg3",
  "5/efffffeg22/dedg21/efffffffddg29/eg11/cffff7g11/7g53/bbg130/dg11/bg10/7g46/dfdffff39f",
  "ffffbffff3g19/cg10/9bffff9g11/dg47/9cffffbg347/deffffffffbf99fffffffffebg45/efdfffffbc",
  "g267/e7eg21/bdg29/dbfffffffffbg136/9ffffffbfffffff7g20/9bg22/dg18/bg136/bfbbg33/bbg28/",
  "7g11/bg18/dfffffffffdf9g15/cf7g15/dfdg21/eg11/eg133/dg17/dffff7bfffff5g17/9g60/eg22/3g",
  "21/bg32/ag63/7g58/"]

/-- Packed bitset 19 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask19 : Nat := sunMask% [
  "g230/9fffffffffbfbffffa3g35/3g17/dfffffffffeafffffbg126/bg17/3g11/7g42/dg128/bbg10/dfd",
  "g11/bg10/7g11/7g36/ddffdb9g10/3g17/eg18/bg59/bg340/bf9fffffffffedfffffffff9f9fffffffff",
  "beffffag41/efdffffffdg16/bfffffffffde9g21/beg46/dfddfffbbbfffffbfffbg115/9g10/dg11/ddg",
  "40/7g23/d9fffffbg140/9ffdfffbffffbg23/9bg22/dfffffdff9fffffffffbg125/7g10/bfbfffff7fff",
  "b7g53/7g246/9g53/3g52/7g12/bffff63g16/7g18/3g22/7bbfffeg12/bg10/6g12/bg22/7g40/e6fffff",
  "eg10/"]

/-- Packed bitset 20 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask20 : Nat := sunMask% [
  "g216/9b9fffffffffdf9g16/a1fffbg49/dfffdf9fffebbffffbffffffddg27/efffffeg46/efffffdfddg",
  "28/bg17/3g11/7g53/bg117/bbg10/dfdg11/bg63/db9fffffbffffbg30/bfffffbg59/bg340/bf9g20/9g",
  "11/bg47/effdfffffdg244/dg11/ddfffffffffeg54/d3fffbbbfffbg136/9ffffffbffffbff7g44/dg18/",
  "bg121/7g14/bfbg15/bg48/7f7fffffffffbfffffb9ffff7ffffff9g11/dg17/7ffff7g47/bffffff7g118",
  "/7g24/dg65/bg35/bfffff3g59/b3ffffbg11/bg46/7g40/e7ffffffbfffffffff"]

/-- Packed bitset 21 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask21 : Nat := sunMask% [
  "b9f9ffc9f8ffccg10/89fffff8fbfffffaff88fffff9fbffffffffa8f8ff9dfbffaefffffffbffcffffff9",
  "f8ffa9f8fffbfaff55f5f5ffffffccfcff55fff544f4f4f4fff4f6f6fe44fff445f7f644f4f444f4f4ffff",
  "ff66fff6fffffc45fff455f4ffcdfcfcf6fff711fff540fff6dcfffff4fff544fff4f0fff4f2fff608fff6",
  "0ffff60g11/9ffffd66fff6fffffc55fff50ffff481fffcfaffff75fdfdffffffccfcff54fff444fcf5f6f",
  "ffff6fef674fff4c5ffff44fcfc44fff4ffffff66fff6fffefd67fff6c5fcf4cffdfdf7fff75ff5f55ff5f",
  "5fffeff5ffff55ff6f6fff6f4ffffff7ffff45ffff65ffff4fffdfdfff7f57ffff6fffefcffffff5ff6f5d",
  "ff4fcg114/13fff540fff4cffffff0fff422fff6f1fff5f6fff6f1fff409fff60ffff4f0fff4dffff566ff",
  "f6fffffc45fff401ffff8ffffcf2fff711f9ff51f8f4dcfcff10ffff10f8f4f0faf6f2fff610fff451fbf6",
  "f0f8ff54fcf5ffffff7efffffffefc55fff511f8f491f8fef2fafff3fbf7f2faf6fefffff2fff6f2faf6f2",
  "faf6f2faf6f2fff6f3fbf6fffaf6fffbf7f3fbf7fffffffffafff7fff6f3faf6f3fafef2faf733f3f7eafa",
  "feeefeff33fff622f2g14/22fff623f3f6ffffff22f2f6b3fff726fff6fffaff67ffff63f2fea3f2fef2f2",
  "f719f1f56cf0f4ccfcff18fff408f4f4faf2f6faf2f728fff40ff3f608f0f408f0f499f3ff2efff6fffafc",
  "5dfff409f8f4abf2fffaf3fff1f1f568f0fffcfeffb0fff435f1f5fffffffaf2f6ffffff21f3f620f4f621",
  "f0f4b1f3f526fff6fffafc65fff6f1f0f4a1f0fcf3fff733f3f762f2ffeefeff33fff7fffffff7f6fef2f2",
  "f6abfffe23f3f666f6f623f3f6b3f3f766fff6ffffff77fff663f2f6a3f2fff2f2f71ff1f558f0f4eefeff",
  "fcfff4fffffff8f2f4faf2f699fffd09fff628f0f6ffffff99f3f5fffffffffafc4dfff409f0f489f0fcfb",
  "f3f733f3f76ff2f7ffffffbafffeaafefef2f2f6f2f2f6f2fff623fbf622f2f622fefebff7f7fffffffffe",
  "fe67fff623f3f6fffffff2f2f7g108/91fff5c4f1f4ccfdffb2fff680f1f6f0f3f4f3f3f7ffffffc1f3fe8",
  "0f1f480f9f4f3f3f7b6fff6fffbfdc5fff4ffffffa3fffff3f3f7g108/9ff9ff6ff0f6cefcff50fff604f0",
  "f6g12/00fff601f3f600f2f640f0f691f3f726fff6fffafe45fff601f0f7c5f4fefafaff11f7f540f6f4fc",
  "fefff0fff400fef4f8fefcf2f6f600fff405f7f644f6f400f6f4fff7f526fff6fffefccdfffc01f6f481f7",
  "fcf6fff7g109/7f3f7f4f0f4fcfcfff4fff4f6f3f6f4f2f4f7f3f7fffff4f5f3f6f4f0f4f4f0f4f7f3f7f6",
  "fff6g11/4fdf8fcfdf8fcf7f2f791fbf7d0faf4fffeff10fff4f2fff4f0f2f4fffaf611fff491f3f61ff2f",
  "410f2f4g15/afc5dfff411f2f4f9f2fcf2f2ff77f1f54ef1f4cefdff56fff457f1f5fff3fcfefbfe46fff4",
  "47fff6fff9f457f1fdd7f7f5fffffffffbff47fff447f1f4c7f1fcf6f3f7"]

/-- Packed bitset 22 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask22 : Nat := sunMask% [
  "g120/effcffffffff4ff6f4f6fff7fefeff4ffff4fff7f7ffffffdg11/66fff6ffffffdffff45ff6ffffff",
  "fff7fff7fffffff8g23/afff7f3fff6fffff6fffff7g19/6fff6fffffff5g17/bg28/cffffdfffffffefff",
  "efffffeg12/dcg22/effffedffffdg18/dffdfffffeffffffff5ffefffff6ffffffff7g47/7ff6g128/dg1",
  "7/bffff7g11/7fffff7g25/7fff7ffffffdffff7ffffffbffffff7fff7g11/efffcg13/cfcfafffeg13/bf",
  "ffffffffcg11/eg19/afdg129/efeeffeffffffffaffeg14/7ffff7fbf7f7ffffffbbg10/66fff6ffffffe",
  "fffffeffefefbfefeg138/3ff9f5fffffffffefeg19/dg10/27fff7ffffff67fffffffefffffffff7g10/6",
  "af3ffeg18/7fffff3f3f6fffffffbf3f7ffffffbbg10/66fffeg12/7ff3f7effbfff3fff7g114/6ff2g14/",
  "affffefbf7f7faf2f6fffffffffbf7ffffffbag28/aff3fefffffffbg118/d5f1fffffdffffffffbff3fff",
  "1f7fff3fbfffffffffbf3ffffffff9dg10/b7g10/d5g17/7g118/7ffff7g30/dg18/9g10/37fff7ffffff7",
  "5fff75ff7f7fffffffbg10/40fff5g12/cffffef8g10/2ffff4fff7f7ffffff98g10/26fff6ffffffeffff",
  "efff7f4bbfffff7fff7g115/4f0f4g15/3f6fcfafdf7f3f7fffff5fffbfffffffffcg31/afcfffefef7fff",
  "7fffffffffaf7fffeg13/7fff2f7fffef77ffff7fff3ffffffffbg29/3ffff7g18/5efffffffdg11/5f5ff",
  "f7fdfefffeg11/7ffffffdg23/d7fff45ffff4fffffef7fff7"]

/-- Packed bitset 23 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask23 : Nat := sunMask% [
  "g247/afffff3g35/6g11/dg17/bg41/eg22/dcg22/eg38/effffffffdffeg14/7g50/eg146/bg48/7g22/b",
  "g26/cg15/dfffffeg13/bfffffffffcg178/affeg32/bg11/eeg10/effffffffefffffeg140/bff9g11/eg",
  "32/ag11/effffffffeg26/eg24/3f3g11/7ffffffffbbg10/66g19/3ffeffbfff3g136/bg12/ef6g11/bff",
  "ffffffbag31/3fffffffffbg127/dffffffffbffbfff5g19/3ffffffff9dg11/7g10/dg18/7g173/bg10/b",
  "7g19/7fffffffffbg28/cg17/3g17/dg23/eg11/bg150/cfffff7f7g53/eg29/eg23/eff7ffffffff3g93/",
  "eg46/dg18/7ffff"]

/-- Packed bitset 24 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask24 : Nat := sunMask% [
  "g223/eg23/efffff7fff6g31/6fff6fffffff7g46/dffffdfffffffefffeg18/deg22/effffedffffdg36/",
  "dffffffff7ffffffff7g197/bg71/bg22/efffcg13/dfffffffeg13/bfffffffffeg31/bfdg144/bg17/7f",
  "fffffff7g20/e6fffeffffffeffffffffefefffeg140/7ffffdfffffffffefeg30/27fff7ffffff67fffff",
  "ffeg20/effbffeg26/7f6fffffffff7ffffffffbg11/6ffffeg18/effbfffffff7g114/7g32/7f7g51/7g1",
  "49/7fffffffff7g35/7g11/7g136/7ffff7g30/dg18/bg10/bffff7ffffff77fff75ff7f7fffffffbg10/e",
  "bg16/dffffffbg10/3g17/dg23/effffeg17/7g139/efefffff7g53/efcg21/afffffeg23/eff7ffffffff",
  "3g38/3g23/7eg21/5fffffffefffeg42/dffff4fffff4fffffff7fff7"]

/-- Packed bitset 25 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask25 : Nat := sunMask% [
  "g123/cffffffffcffefffffffffefeff4g17/dg11/66g10/dg18/7g35/afffff3g35/7g29/bg28/eg12/eg",
  "22/dcg22/efffffdg32/effffffffdffeg14/7g197/bg59/dg38/cg15/dg19/bfffffffffcg31/ag137/ef",
  "fffffffaffeg21/bg10/bbg10/eeg10/effffffffefffbfeg140/bffbg44/2g11/effffffffeg254/ag12/",
  "ef6g11/bffffffffbag31/3fffffffffbg136/bffbfff9fffff3fbfffffffffbf3g20/b7g10/dg18/7g154",
  "/dg18/9g10/37g16/5ff7fffffffffbg28/cg17/3g17/dg23/eg162/dfffff7f3g11/bg71/eg23/eff7fff",
  "fffff3g38/7g54/eg22/dg23/dfffff5g12/7ffff"]

/-- Packed bitset 26 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask26 : Nat := sunMask% [
  "g251/7f7fff6fffff6g25/7fff6fffffff7g59/efffefffffeg36/efffffdg59/7g269/bg26/cg21/eg13/",
  "bg21/eg19/ag137/eg35/7g25/6ffffffeffffffffefefbfefeg153/efeg30/2ffff7ffffff6ffffffffeg",
  "261/bfffffef2f7fffffffffbg38/bff3fffffffffbg370/dg29/bffff7ffffff77fff75ff7f7fffffffbg",
  "35/bg10/3g41/eg11/bbg153/dfff3fffffffdfffbg43/eg27/eg23/eff7ffffffff3g38/3g54/efffeg42",
  "/dffff7dffff6fffffef7fff7"]

/-- Packed bitset 27 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask27 : Nat := sunMask% [
  "g342/dg18/efffefeg40/effffedfffffeg29/7g14/7ffffffff7g56/7g128/dg77/9fffffbg22/efffcg1",
  "5/bfffffefffefffffffbg23/eg19/bfffffafffbfafffffffffefag21/2fafff6g29/7g17/7fffffffbff",
  "fffafff2fag44/aag23/3fff7f6fff6ffffff67ffffeffefff3f6feg13/efafffffcg15/afffffefffffag",
  "23/bg25/afffbf2fffeg10/effaffffffffbg20/efeg25/7f3f767fff6ffffff67fffffff6ffa7f2feg153",
  "/7ffdg28/7g12/5ffff77ffff7fffffffff7ffffffff6ffeg21/efefff6f6f7feg25/7f7g13/7fff7eff7f",
  "7fffffff6feg332/7ffff7dfffff5g23/9ffffffbg17/7f7f7fffff7ffffff77fff75ff7f7fffffffbg35/",
  "bg10/1bg40/cg18/eg127/cg23/7g65/6g11/afefffeg17/6fffffeff7g41/7ffffe3ffffffff3fefff6ff",
  "ffffff7eg10/7g14/7fffefffeg27/7f7g12/dffff7fffff7f7fffefff7f7"]

/-- Packed bitset 28 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask28 : Nat := sunMask% [
  "g365/eg42/effffeg60/7g185/dg83/bg128/ag75/7g13/ag85/effffffeg14/efeg153/efeg30/67fff7f",
  "fffff67g10/affafeg228/7g32/7f7g396/7ffff7dg29/dg34/7ffffff77fff7g13/bg35/bg10/3bg40/eg",
  "146/dg23/7g77/afffffeg23/eff7g56/bg14/7eg25/7fffefffeg42/dffff7g11/efffff7"]

/-- Packed bitset 29 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask29 : Nat := sunMask% [
  "g342/dg77/eg29/7g23/7g185/dg83/bg128/ag75/7g13/bfffffag79/effffffeg16/eg13/eg29/efffff",
  "eg53/bfbfffeg10/effeg29/eg32/e7fff6ffffff67g10/effffeg203/7g15/7ffffffff6ffeg21/efefff",
  "6f6fffeg41/7fff7g13/6feg338/dfffffdg23/dg34/7g25/bg35/bg10/1bg59/eg127/cg23/7g65/6g11/",
  "eg29/eff7g56/bfffffefffffffffeg29/eg46/dffff7g11/efffff7"]

/-- Packed bitset 30 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask30 : Nat := sunMask% [
  "g342/dg22/eg48/dfffffeg29/7g23/7g185/dg83/bg304/6ffffffefffffeffefffbfefeg21/dg77/bfff",
  "ffbg14/effeffffffffbg20/efeg30/6ffff6ffffff6ffffffff6ffaffafeg228/6ffeg21/efefff6f6f7g",
  "48/eff7f7fffffff6feg337/7dfffff5g23/9g34/7ffffff77fff75ffff7fffffffbg46/3bg40/eg18/eg1",
  "51/7g65/6g13/eg30/7g46/e3g10/eg12/7eg25/7fffefffeg42/dffff7fffff7fffffefff7f7"]

/-- Packed bitset 31 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask31 : Nat := sunMask% [
  "g342/dg77/eg29/7g80/7g128/dg83/bg294/3fff7fffffeffffff67g11/bfefeg13/eg29/eg29/bg29/bf",
  "2fffeg10/effeg29/eg27/7ffff67fff6ffffff67g10/e7fefeg185/7g12/7ffff7g24/6ffeg21/efefff6",
  "f6g29/7g15/7fff7g13/7g340/dfffffdg30/bg17/7fff7fffff7g25/bg47/bg40/eg18/eg127/cg23/7g6",
  "5/6g13/eg89/eg13/eg29/eg33/7g12/dffff7fffffff7fffefffff7"]

/-- Packed bitset 32 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask32 : Nat := sunMask% [
  "g109/7f5g11/cfffffffffefdfffffffff6f6ffeg29/e6g10/effffff7f4fffffffff7ffffd7fff5e7fff6",
  "dg11/d7fff4f3fffdf7fff6afffff9ffff6g19/7fff7fffffcdffffd8fffffabfffefbfffffffdfdg18/de",
  "fcfdfefffffefefefffffcdg23/effffeffffffefffffdffdfdg12/dffff7g18/dffff6fffff5g11/7dfff",
  "f6g23/6fffffcg17/eg114/dg10/edg16/eg11/efffffe9bfffeg23/efffffeffffff9bffffbffffefbg13",
  "/efedffcffffffffdffbfcfffffffefffe9ffffcdffbg21/efffffffffcffffff9ff8fcbffffefffbg111/",
  "7f7f7effffefffeffffffffbef2g20/b3f3f6g18/effff6ffffffefffffeff6feabfafef7f7f7g111/5f7e",
  "ef6fffffeffffffffbff3f5fffffffff7f7fffffffbf3f7g18/eefff6fffffdeffffffff4f5abfafeg228/",
  "eff6f7g12/befffef2fff7f6f6f6ffffffb3fbf6g29/effffffaff3fefffffff3f3f7g115/7f7g14/97fff",
  "ffbfffff7f7ffffffffd3f3g20/b7g10/dg18/3f7g119/7f7g12/b7f3f7g12/bfffffb3f3f7g18/b7fff7g",
  "13/7f7f7fffffffbfbffd7fff5e6f6f6g12/defefefefffffefefe8ffff4d7f7f6g29/ceffffff7f6f4abf",
  "ffefffff7g111/7fffffefeg17/efffffdfff3fffffffcfffbfeg41/cfffafefff7g11/ef6fffeg13/7fff",
  "ff7fffaf6bffff6bff3f6g36/bff3f6fffffefffffffff7ffeeffffdffdffffffffd7f1f7fffffffffbfef",
  "fffffd7fff7g30/cfffffc7fff6effbfef7f3f7"]

/-- Packed bitset 33 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask33 : Nat := sunMask% [
  "g135/dfffffffff6ffffeg29/e6g10/eg18/7g35/3fffdf7fff6g11/7g19/7fff7g19/bfffffbg41/efefe",
  "g30/effffeffffffefffffdg41/dffffefffff5g11/7fffff7g23/6g150/dg124/cg21/bg21/eg19/ag362",
  "/bffbfdg42/effff7ffffffeffffffffef7g252/bffffefffffffef6f6fffffffffbf7g39/3fefffffffbf",
  "ff7g132/9ffffffbfffff7g13/3g20/b7g10/dg18/3g136/bg17/bg29/b7fff7g15/7f7fffffffbg28/dff",
  "ffefeg10/8ffff4fffff7g30/eg10/6ebfffefffff7g143/dfff3fffffffdfffbg47/efeg41/7fffef6fff",
  "ff6fff3g41/3f6fffffeg30/dg16/eg11/7g30/cfffffcffff6fffffef7fff7"]

/-- Packed bitset 34 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask34 : Nat := sunMask% [
  "g135/dfffffffffefeffeg29/e6g19/6fffffffff7g15/eg25/7fff6g11/6g19/7fff7g23/eg43/efffeff",
  "fffcg36/efffffdg41/dg203/dg36/bg46/bg238/eg12/bffag21/bfbf6g23/6ffffffefffffeffefefbfa",
  "feg120/eff6g14/bffbg44/effff6ffffffeffffffff6ffaffafeg228/eff6g14/bffffffafffff6f6f6ff",
  "fffffffbf6g36/aff3fffffffff3fbf7g335/7g30/bg29/bffff7g15/7f7fffffffbg46/affff4fffff6g3",
  "0/eg11/abfffefffff7g143/dfff3fffffffdfffbfeg41/efffafefff7g13/eg35/eg42/bffffefffffeg1",
  "2/eeffffdg14/dg13/eg11/7g30/cfffffeffff6fffffefff7f7"]

/-- Packed bitset 35 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask35 : Nat := sunMask% [
  "g133/efdfffffffff6ffffeg41/eg18/7ffffdfffffeffff6dg22/dfffff7g11/6g35/dffffffeg14/dg27",
  "/efffffefffeg42/efffffdffdg14/dg46/7g53/eg125/edg77/dbfffffffffeg47/efffffcg45/cfeffff",
  "feg354/bg14/7f7g11/7g30/effffffffcf7effefeg228/eff6g15/eg11/6g55/7fffffffffbf7g335/7f7",
  "g12/bg17/bg48/7f7f7fffffffbg10/e6fff6g13/eg16/affff4f7fff6g30/effffff7fff6ebfffefffff7",
  "g143/dg11/cfffffeg47/eg47/efffffeg47/eg18/eeg33/efffffff7fff7g30/efffffe7fff6fffffefff",
  "fff"]

/-- Packed bitset 36 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask36 : Nat := sunMask% [
  "g133/eg11/6f7ffeg29/e6g10/effffff7f6fffffffff7g136/deg11/efffefffffddg41/dg70/6g29/cg1",
  "43/edg28/effffff9g41/9bffffbg23/dg28/e9ffffcdg34/cffffffdffefebg130/eg12/beg22/b7fff6g",
  "30/efffffeffefefffefff7f7f7g117/6g29/7f7g11/7g29/dfffffffff6f7fffeg230/eff6g14/befffff",
  "afffff6fff6ffffffbffff7g39/7fffffffffbfff7g469/efffeaffffcfffff6g29/ceg11/abfffffffff7",
  "g143/dg11/cfffffeg51/7g49/ebg46/eg18/eeffffdg11/dg16/efffffff7fff7g30/cfffffe7fff6ffff",
  "fffff7f7"]

/-- Packed bitset 37 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask37 : Nat := sunMask% [
  "g120/effcff7ffffffefdfffefffcf7f7ffeefffc77fff6g18/66fff7fffffcf7fff677f6ffeffefcf6fff",
  "7g120/cefcffdffffddefcfffffffffefffefefffcdg41/dfffffcffffdg24/dffff55g22/cfffff6g17/7",
  "fffff6fffffeg12/dff7fcg121/efffecg11/bafffffbfffffffffefffffffbfffeg29/efffffe8bffff8f",
  "fffeg234/eefefffffff7bafeg20/73fff6g23/6ffffff67ffffebfefeabfefeg12/7efffefefffffffff5",
  "fbfcfffafeffffffffefffff7ffff6g13/bfffffffff6fffffc7ffff60bfef6abfefffeg13/efffffeffff",
  "fff7f7g13/7f7fffffff7fff6g13/7fff7f7fff6fffffdfffff6fff6fff7f6feg120/7g16/7g24/7ffff7g",
  "17/7g12/7ffff77ffff7fff7fffff7ffffffff6ffeffffffffbffffffefefffafefef6f7f7ffffff7bg19/",
  "7g20/eff7f7fffffff3fff7g335/ecfffffdffff7g19/bffff53fff6g13/7fff76ffff6fffffe47fff603f",
  "ff7c7fffefbg28/bbfffffffefff6f7ffaaffff7g35/eg146/cg19/cfff7fffffffcfffffeg35/efffffef",
  "ffefefff6fffffffffefffeffffff9ffffffafffffag10/dffffcdbg40/dbfffefbfffcg12/6effffcefff",
  "f7ffff75g10/efefffeffffff57fff7g15/7f7g12/4ffff767fff6f7f7fefff7f7"]

/-- Packed bitset 38 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask38 : Nat := sunMask% [
  "g347/dg13/efffefefffcg42/dfffffeg239/dg18/bg17/bg40/9fffffbg239/eefefffffff7g29/eg23/6",
  "ffffff67ffffeffefefffefeg39/eg59/efffffeg17/eg13/7g49/7fff6g15/6fffffefeg228/6ffeg21/e",
  "fefff6f7f7g48/eff7f7fffffff7fff7g336/dfffffdffff7g25/bg27/7ffffff57fff75ffff7fffffffbg",
  "46/aag40/eg166/dfff7fffffffdfffffeg41/efffffffff7g13/eg35/eg47/efffffeg12/6effffceffff",
  "fffff7g17/eg42/4ffff7fffff6fffffefff7f7"]

/-- Packed bitset 39 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask39 : Nat := sunMask% [
  "g347/dg17/eg54/eg110/7g147/bg64/bg250/7g60/67g13/eg15/efffffeg19/eg63/bfefffeg243/7g47",
  "/7g12/7ffff7g24/6ffeg21/efefffeg31/7g33/7fff7g335/eeg10/7g47/76g23/effffffbg47/bg40/eg",
  "146/cg89/6g13/eg102/eeffffeefffffffff7g13/efffeg29/7g12/effff7fffffff7fffffffff7"]

/-- Packed bitset 40 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask40 : Nat := sunMask% [
  "g123/cg21/7f7ffeg29/e7fffffffffcfffff6f7f6fffffffff7fff7g131/dfeg15/efeg52/eg82/7g11/e",
  "g139/efffeg13/afffffbfffffffffeg48/ebg245/efefffffff7fag58/efffffeffefefffeg15/efffefe",
  "fffffffffdfffffffffeg49/cfffff6fffffefffeg17/efffffeg23/7g31/7f7fffffffffdfffffffff6g2",
  "36/effeg15/efffffafefef6f7g53/7fffffffffbfff7g457/bfffffffefffefffffag40/eg166/cfff7g5",
  "5/efffffffff7g97/eg18/eefffffefffffffff7g11/efffffeg27/7f7g12/effff7e7fff6fffffffff7f7"]

/-- Packed bitset 41 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask41 : Nat := sunMask% [
  "g336/eg10/dg17/eg54/eg82/7g27/7g123/efffeeg18/bfffffffffeg47/eg257/7g60/e7g10/effeg15/",
  "efffeg21/eg55/6fffffffffeg247/7g47/7g17/7g24/effeg21/efefffeg65/7fff7g465/efffefffffbg",
  "40/eg220/eg15/7fffffffffeg23/eg82/eg16/7g17/eg29/7g12/effff7fffffff7fffffffff7"]

/-- Packed bitset 42 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask42 : Nat := sunMask% [
  "91f15f9085c0f20f6cffffff90054290f744d44554bf236ab2237af0ff4094f140900140fffffff28141d6",
  "ed44908948f10941g114/9f11518005c2840f68ffffff90054888f1c8a2a362ff337fa32ff2f843f0fffff",
  "f800541fffffff2f345f6cd44ffffffc10950f00fd09f1151ffffff8f0f68ffffff90054082f1509889c8f",
  "fffffa22f62f2414890f560800140fffffffb99d9efcf5c808149c10945f00350f13155ff25d4f03f78fff",
  "ffff025d0f8f150f03150ff237afffffff26150f0f158g13/2a159f6ff76f0a178f9aff8f8afd8g108/919",
  "1518085c2c88ff8fffffff0855080f140808962afa36aa2a362f2c14f90ff40e2a37afffffff39151f6cd4",
  "4988148df89c8f0c370ffffffa267f2a26f7bfffffff26773aff372a263f6affbfaa26373f26372ffffffa",
  "ff376fffffff36373e6ff76a3e37af36b72ff637ad9997f880dff880f6fffffff9f0d4f88f94f8f096fff6",
  "f6faefbefff4d4f9ff94f88f94ffffffffa094fcecd5f88894fd99d5ff80bg110/b3135d9115f5911f7dff",
  "ffff999dfd91f155911155bf337ffffffff151d5f1f1559999ddfffffff33377f7ff779bdfddd11d5ff11f",
  "5d915151ffffffc44f6dffffff90055fffffffb00143bf236ba22363f04351fff5458f0141fffffff22141",
  "e6cd55f0f149c10941f31351fbb9d9888dc8888fe8ffffff9cffc88fffc88889daffabeebaebefffc9cdf8",
  "f9c8cccdccfffffffb99d9cfcdec9999d9ebabeaf88bd8fff75dafffcaafff68fffffffff74caff348aff3",
  "48aff36aeff76efff35fbff359fff34afffffffff3f9efffccbff759efff4cfff3589111ff8f8ddc800f7c",
  "ffffffd4455480f1549c0154af2ffea22376f0c15491f1558101d4fffffff201d7c6cd56a8815cc30954f2",
  "fb5491355f9155df911g15/d9f9dfff337fbf737fb33f7ff3755f99ff5f9111dffffffff3515fd7dd7f919",
  "f7ff119fff1135f9931f1990df88d0f68ffffff990d5099f171bbb773bf236aab2362fd454499f9c889014",
  "0fffffffb1151cfcd44898148c90f4ff907f191315382f5c08f2f68ffffff90254090f1408ca9d8aff36aa",
  "2a362ff614f90f1438429c2fffffffba9c9c6fd4f80af48c57d44f023709f11f1c005c0901f68ffffff900",
  "540c0f1c0800140afabeaa22362ff514098fff8800140g12/c6cd64808148c54d44f02350g109/9f9fbd1f",
  "5d1d1ff7fffffffd1f5d1d1fff1d1f151fff77ff3f37bf5f1d1dff151d1f151fffffff3f151d7fd55dff17",
  "9d1f953f1f3d1911f51c555c4g12/d19551abffea899fe8af376aa33762ffffff93f540831743g12/d7dd5",
  "5ffffffc91d40f57754d5555598fdfaf00f68ffffff900540b0f340900140ffa3fab22362f14141b0f14cb",
  "3236afffffff2236fdecdc4b3a36ad50941f0f350bf37f3a627e3f67f6effffffb33f73fff76effffffaf2",
  "36aa223f3f26f62bbfbeaa22362fffffff22b63eeefeea2a36af32b72fa2372"]

/-- Packed bitset 43 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask43 : Nat := sunMask% [
  "91f15f9005c0b20f6cffffff90054290f744d44554bf236ab22372f0ff4090f140900140fffffff20141d6",
  "ed44908148f10941g114/9f11518005c2800f68ffffff90054080f140a22362ff337fa327f2f043f0fffff",
  "f800541fffffff2f345f6cd44ffffffc10950f00f509f1151ffffff8f0f68ffffff90054082f1509889c8f",
  "fffffa22f62f2414090f560800140fffffffb99d9efcf54808149c10945f00350f13155ff25d4f03f78fff",
  "ffff02550f0f150f03150ff237afffffff26150f0f150g13/22151f6ff76f0a178f9aff8f8afd8g108/919",
  "1518085c2888ff8fffffff0855080f140808162afa36aa2a362f2c14f90ff40a2a372fffffff39151f6cd4",
  "4908148df89c8f0c370ffffffa267f2a26f7bfffffff26773aff372a26376affbfaa26373f26372ffffffa",
  "ff376fffffff36373e6ff76a3e37af36b72ff637299197f880dff880f6fffffff9f0d4f88f94f8f096fff6",
  "f6faafbefff4d4f9ff94f88f94ffffffffa094fcecd5f88894fd91d5ff80bg110/b313559115f5911f7dff",
  "ffff999dfd91f155911155bf337ffffffff15155f1f1559999ddfffffff33377f7ff779bdfddd11d5ff11f",
  "55915151ffffffc44f6dffffff90055fffffffb00143bf236ba22363f04351fff5458f0141fffffff22141",
  "e6cd55f0f149c10941f31351fbb9d9888dc8888fe8ffffff98ffc88fffc88889daffabeebaebefffc9cdf8",
  "f9c8cccdccfffffffb99d9cfcdec9999d9ebabeaf88bd8fff75daff7caafff68fffffffff74caff348aff3",
  "48aff36aeff76efff35fbff359fff34afffffffff3f9efff4cbff759efff4cfff3589111ff8f8ddc800f7c",
  "ffffffd4455480f154900154af2ffea22376f0415491f155810154fffffff20157c6cd56a0815cc30954f2",
  "f35491355f9155df911f7g13/99f9dfbf337fbf737fb33f7ff3755f91ff5f91115ffffffff3515fd7dd7f9",
  "19f7ff119fff1135f9931f19905f0890f68ffffff99055099f171bb3773bf236aab2362fd454499f9c8890",
  "140fffffffb1151cfcd44898148c90f4ff907f191315382f5c08f2f68ffffff90254090f14088a9d8aff36",
  "aa22362ff614f90f143802142fffffffba9c9c6fd4f80af48c57d44f023709f11f18005c0901f68ffffff9",
  "0054080f140800140afabeaa22362ff514098fff8800140g12/c6cd64808148c54d44f02350g109/9f9fbd",
  "1f5d1d1ff7fffffffd1f551d1fff1d1f151fff77ff3f373f1f151dff151d1f151fffffff3f151d7fd55dff",
  "179d1f953f1f351911751c555c4g12/911551abffea899fe8af376aa33762ffffff93f540831743g12/d7d",
  "d55ffffffc11d40f57754d5555598fdfaf00f68ffffff900540b0f340900140bf23fab22362f14141b0f14",
  "4b32362fffffff2236fd6cd44b3a36ad50941f0f350bf37f3a227e3f67f6effffffb33f73fff766ffffffa",
  "f236aa223f3f26f62bbfbeaa22362fffffff22363eeefeea2a36af32b72f22372"]

/-- Packed bitset 44 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask44 : Nat := sunMask% [
  "99f9fffff7g14/bfbg15/bf73ffbbf3g17/bg21/9b9g129/d5dfffdg10/bfffffafffffefffffff7bfffbf",
  "fffff5g11/5dg16/dg10/9f9fff95g119/75fffdg13/dg16/3g16/dg19/dg10/bg10/dbg112/bf9fffffdg",
  "16/bdg14/afbfffabfbfffbdg11/bbg10/ddffffddffdb99ffdff9fffbdg11/7g21/afffffafffffafffff",
  "ag35/efffffeg13/7ffffdf9fffdddfffdg10/bfbfffabffffag11/affbffffdg27/efddffe99bfffffdff",
  "f99g219/d9f9g20/9ffdffffffffbfffffbfbbfffffffff9dg11/b9g16/ddfff9f9g10/dg16/dg10/9g11/",
  "ag11/bbfbffffdg11/ddg14/dfddfffbbbfffbfbfff9g112/9fbbffffdg15/dfffffefffffbfffffff3fff",
  "bffbffffdfff9fffffff77g10/5g11/9bg14/bdbffffdf7fffdg30/73ffbfffffff7ffffdg29/d9ffffffb",
  "fffd9fffdffffffd5dfffdg12/bdfffbg16/ebfbfffd5fffd9ffffff1g15/cfdfffcdf9ffd9fffff91ffff",
  "9f9fffff5g21/bg13/3g15/9fffffffdg11/dfffffdfffdfffffdfdfff9g30/bfffebffffbg11/bbfbg32/",
  "efffffeg234/dfffffddg22/bg17/bf7fffffffffbffffff37g27/9fdfffffffffdfdg22/bg17/bffffbfb",
  "ffffdffff9ffffffbbg17/dfffbbbfffdfffffdg53/bg10/bbg29/bg11/bffff"]

/-- Packed bitset 45 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask45 : Nat := sunMask% [
  "g225/dg14/bfffffeg72/bg121/dg34/3g47/bg11/bg261/bg68/dffffddg20/eg17/efffffffdg42/dfff",
  "fdg220/bf9g20/bg17/bfbbg10/dg29/dffffbfdg62/bbfbffffdg34/bbbfffbfbfffbg220/bfbg42/bg46",
  "/9ffffffbffff9fffdfffffffdg40/bg11/bg22/dfdfffdffffffbffffff9ffffbfbg57/bg41/bg30/bg21",
  "/bbfbg280/dg40/bg49/dg165/bg10/bg30/bg16/"]

/-- Packed bitset 46 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask46 : Nat := sunMask% [
  "g240/bfffffefffffeffffffffbg51/bfffffbg121/dg34/7g36/dg22/bg112/bfdfffffdg16/bg21/bfff",
  "ffffdg23/ddffffddffdb9g10/bg436/dbf9g20/bg11/bfffffbffbg22/bg17/dffffffdg50/ag11/bffbg",
  "32/dfddfffbbbfffbfbfffbg112/dffbffffdg21/eg20/bffffffff9fffffff7g11/dg11/dbg14/bfbg42/",
  "bffbfffffff7g35/bffffffbffffbfffdffffffffdg21/bg19/bffffffffdbg22/dfffffdff9fffbg11/bf",
  "ffffff7g21/bg29/bg41/bg30/bffffbffffbg11/bffbg303/bg36/bg207/bbg29/bg16/"]

/-- Packed bitset 47 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask47 : Nat := sunMask% [
  "99f9fffff7g14/bfbg15/bf73ffbff7g17/bg21/9b9g146/bfffffeg72/bg120/75fffdg30/7g16/dg30/b",
  "g11/bg227/7g33/bg66/dfffffddffffdg10/bfffffefffffbg11/ag42/ddg232/9f9g20/bg17/bffbffff",
  "fffff9dg11/b9g16/dffff9f9g62/bg20/dg14/dffdfffbbbfffbfbfffbg222/bg10/dg31/bg45/d9fffff",
  "fbffffbfffdffffffd5dfffdg47/9ffffff1g17/dfffcdf9ffd9ffffffbffffff9fffffdg51/9fffffffdg",
  "11/dfffffffffdfffffdfdg34/bg57/efffffeg234/dfffffdg43/7g16/b7g27/dfdg176/bbg29/bg16/"]

/-- Packed bitset 48 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask48 : Nat := sunMask% [
  "g246/eg66/bfbfffbg120/7dg34/7g172/bf9fffffdg80/db99fffffbg16/7g95/7g29/bg21/eg42/bbg10",
  "/bbg219/dbf9g41/bg10/dg11/bg17/ddfffffdg98/dffdfffbbbfffbfbfffbg115/bg26/eg62/bg16/bg4",
  "1/73g10/7g42/bffffbg11/5dg38/eg19/5g17/dfffcffdg10/7ffffbf9fffff5g35/bg15/bg19/dg52/bg",
  "57/efffffeg284/7fffffffffbffffff3g28/bg13/dg52/dffffbffffffbg18/dfffbbbg75/bg46/"]

/-- Packed bitset 49 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask49 : Nat := sunMask% [
  "9bfdffd6c5fffag10/bf2ffab2ffffd66ffebf67fbf6fffeg14/07fag11/bffedfed38ffaffeffbg114/9f",
  "9ddbcecff69fffefffffff9a8dceeaffebeeef6fff7f7faffff6ff7g11/0f53g10/47ffddffffffffebaff",
  "ffb3ff3ff9ddbffffffdfffeg13/aafffbbfafceffffffeeffeefbdddfdg19/9ddbefeffedb8febfbbg10/",
  "bbfdfffeddefag12/67f6fafff3f63f72ff677afffffffbfddffbff5bg14/ad5bg13/baffafbbffbg108/b",
  "bddfbcefdeedag11/2a57feeff6787ef62bff77bbfff77f3d57fb3ff7bfff77affffffff9d73ffffffdb8f",
  "6affafeaf7f773fffffff7fff7beg11/7ff73afff73af6ff6affffaafff77f7777g21/7f73ffffffefe77e",
  "fffffaff777bffbffffeefffbbg10/bfbfffeeffefbfbfffffefefaeffefffffffbfffffffffeg11/efefe",
  "fffefefefffbffffbbg219/bbfffbffffffdeg10/9b957fffffffbeaf73bff7fbfffff7fbf7g10/aff3fff",
  "fffffaf73efcdfffff57bebag10/bbffbfecdcf9ag10/9effcbafffebceafdbffffffbeg11/bffdfffcfcg",
  "13/dfcdefdbbddbfbbfebfbbg111/bfddffefcdffbg13/c5ffag11/bfffffbffffffff5ffbfffffff47g10",
  "/4g11/c5ffeg11/bbbffff7ffdfbbg17/bffffff3f7fbf777fb7fffff3777fbfff5fff37g12/7fffdg10/b",
  "fffffb377fffffffffddfeffffefffffff9bfd56bbff7fbfbf77fff76eafffeeff555f9bffdfff0766g12/",
  "cfcdcecff5feebaffffb37f7dbfdfbc6f5g14/9225f2bafffbceaffaaffffaaffff6ffffff93fffbff7ff6",
  "ffffffffadfbcffdffc3affafffffef337fbffffffe6e7e6bbg10/b23762eafff3e66f66afefeab7ff77ff",
  "77fffffffbg18/efffeeefefeaefefeefbbffbg118/d7g13/7ffdff7fff7f7ff57fffffff7ff7g11/7ffff",
  "f57g11/7g10/7ffffffff7fff7bbbffbd7ffceg18/bbffebffbfeabfffeebfff6effffff93ff5bff174bg2",
  "5/bbfeaffffffffddfffffffffag11/2154ff6fffff62feaffe7faf6ffeef3555ff3ff5fff276ag15/dcef",
  "3a7faffafebf7f77fbfbffff6efe7feffeffffffff3bf73ffff7fffffffbfef6fa6fff7ffffffbbfffbffa",
  "f62ffffffffaf63ffefeef7bf7bfbaffaffffff"]

/-- Packed bitset 50 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask50 : Nat := sunMask% [
  "g216/9fbdffdfdg15/bfbfffeaffffeeffffff7fffbg19/1g17/dg10/bfffffb3g120/dg34/7g36/dg22/b",
  "g112/bffffdffdg16/bg21/bg31/ddffffffffdb9g447/bbg22/bfbfffffffffbeffffbg25/bg15/efdfff",
  "fffdg15/bbfffffdffffeg22/eeg10/bg12/bffffffdg15/dfddfffbbffffbfffffbbg111/bffdffffddg2",
  "0/eg17/bg11/bfffffff7g11/5g11/d5g14/bbbg28/bg10/bfffffbg48/bffffffbg12/dg14/bfffffbbff",
  "ffbg11/bg11/9bg22/dg18/bffffdbfdffdff5g14/bfffffbaffffdeg10/bg11/9bg19/dffdffdg15/bg13",
  "/7g14/bfbg21/bg343/3g52/eg12/bffffeg36/3g23/b7g14/bfbg23/bg33/bfffffffbg39/"]

/-- Packed bitset 51 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask51 : Nat := sunMask% [
  "g434/bg78/dg16/bg117/bbdfffffffffdbg22/dg11/bg31/9fffffffffdbbfffffbg21/beg22/bfffffbf",
  "ffffbg41/eg341/bbg10/deg10/bg11/bfffffbg41/effdfffffdg236/efffffbg35/bg19/5g11/5g12/5g",
  "146/bbfffffbffffbg11/bg35/dg20/7ffdffdffe7f7g14/bg11/cfffffafffffbg32/dffdffdffcg12/7f",
  "7g11/7ffbbg10/bbbg15/bffffff7g53/bbg287/3g29/bg22/ag11/ebffffefffff7g11/7g18/7g22/3b7f",
  "fffbg11/bffff6fffffeg12/bg22/7g30/bg10/7ffffffbfffffffff"]

/-- Packed bitset 52 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask52 : Nat := sunMask% [
  "g222/eg29/eeg10/eg48/bfffffbg121/dfffeg17/afffffeg19/dfffbg19/dg15/bfffffbg113/bfdffff",
  "fffffeg42/ddg33/bbg119/7g29/bg21/eeg34/eg18/bbg220/bg35/eg30/bg17/dg22/bbfffffdffffeg2",
  "3/eg11/eg11/bffffffdg17/ddfffbbffffbfffffbbg117/efddg47/dg22/dg71/77g10/77g47/7g10/ddg",
  "38/eg11/dfffffff5g17/ddffeg13/77ffdbfdffdff5g21/affffdeg22/dbg19/dfffffdg17/7g28/bffff",
  "ag52/efffffeg239/dg24/bg28/dbffffff3g28/bg13/dfffffffffeg17/eg13/7fffeffffff55fffbffff",
  "ff3g18/dfffbbg12/7g51/eg11/bg46/"]

/-- Packed bitset 53 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask53 : Nat := sunMask% [
  "dbfdffdfc5fffeg12/2ffafaffffdeeffeg26/27fag11/bfffdfffbag340/bbfffffedfefeg12/6ff6fbff",
  "fffffffeffeg35/edg15/bbg119/ddfbfffffffeg22/cfeg53/efffffbffbfffffbg11/7g23/befeg51/ef",
  "effefffffbfff7fbg325/bfffbfffffffeg13/7g13/bg29/3g11/3eg10/bfbg232/efcdg16/e7g40/e7g10",
  "/cg11/eg231/dffdfbcef5g16/bffbfeffffceaffaeg25/7ff6ffffffffedfbffffffeffffafffffffff7f",
  "ffffffffeeffeg14/bffaffffffeeeffeefeg45/efeffafffffffbbffbg218/bffbdffffeg23/bffbffag2",
  "6/37fbg26/bffbffffffffddfffffffffeg13/7fffeg12/eg23/67g17/dfffbafffffbg16/eeff7g13/bff",
  "f3g50/efffffeffffffffbg12/"]

/-- Packed bitset 54 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask54 : Nat := sunMask% [
  "f9f9ffffb7fbfffffdffffffff37g16/7ffbffb7g16/dbfbfffffffbfdf9fffffff9b9g125/bfbfffffag1",
  "7/afffffeg17/efbg41/bfbg117/dfdfdff65f4fdfffcffffffff67f2fffff6ffffffff6ffeg13/dg18/ed",
  "f9fffffffdeffafdfff9ffeffdg109/bb9ffffcdg34/eg11/cg11/abg21/b89fffffbffffeg11/6ff3g13/",
  "bfff3fffff7g11/bffeff3fb6ff3g32/effffffff3ff6ffffdfffffd0ffffdg12/3g52/bffffffcffff98f",
  "fff9fffff92g112/bf3fffdfff5fdfffdfffffffbfffffffff7fffffffff7fffffffff9fff5fdf9fdfff9f",
  "dfffffffbg11/bfffdf9fffff9fffff9f9f9g41/bfffffff9dff9ffffffffbff9fffffffbfff9fffdfdf9f",
  "9f9fbfffbfbbffdffffffffaff9fffffcg11/ag17/eg13/dfff8ffedfcg11/dfffdfdf9bdf9fbfbfbfbfff",
  "dg116/eg17/eg17/eg23/e7g10/eg12/bg15/dbg10/dg30/77g15/dg24/dg10/dfbfffd77fff9bffffd0df",
  "efdfffefffffffbaff2fffff7g14/a7f2fffffffdf9faff09fag14/cdfff9f9fafdfffffd37f7ffb1fffff",
  "5f1fffffcfffffffbbffffffff6g17/6fffffffdf1ffff7df6fffffffbfdfffffffffdfffdfdfff5ffffff",
  "ffbdfffdcdfffdg11/baffefffffeg20/dg29/dffffbc9fefdfffffbg221/9bff9fdf5f5g38/b7f3ffffff",
  "fffdfdff37f3g25/9fff9fd7ff7fdfdg21/bag17/efffffbfffffcffffdffffffabfffffffffbffffffddf",
  "ffbabfffffffff9g15/bg13/bfff3fffffeg29/ag17/bg11/bfffff7ffffff"]

/-- Packed bitset 55 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask55 : Nat := sunMask% [
  "f9f9ffffb7g16/37g16/7ffffff7g17/bg21/9b9g347/5g16/67g16/6g16/dg30/effffdffffffeg227/6g",
  "83/eg11/6ffffdffffff8g17/bg59/dffff9g11/9ag220/9f9g51/9dg11/bg18/dfff9f9fffbg78/edg17/",
  "dfffffffffbfbfffbg222/bg83/dg12/bfffdg12/1dg16/ag59/cffffbf9g10/3ffffffbfffffdg51/dfff",
  "ffffdg11/dfffffffffdfffffdg18/cdg16/ag29/dg29/dfffffcdfffdg227/dg49/7g16/37g27/9ffffff",
  "7ffffffdg22/ag17/eg11/cg11/abg17/dffffabg122/"]

/-- Packed bitset 56 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask56 : Nat := sunMask% [
  "f9fdfffff7g16/37g16/7ffbffbg17/dffbg11/bfffffff9bg128/bfffffeg17/eg67/bg126/edf6fffffe",
  "ffffffff67f2fffff7ffffffffeffeg32/edfbg17/bffeg112/bfdg87/bag11/eg11/eff7g17/3g20/eff7",
  "fbfff3g32/effffffff3ff6g29/bg64/bag10/bag220/bfffbg41/bfffffff9dffbffffffffbffbg11/bff",
  "fdfffffdfbfbg18/eg20/bg38/edg17/dfffffffffbfffbfbg120/eg17/eg41/e7g10/eg28/dg42/77g40/",
  "dg18/7g10/ddfeg17/6g33/dffff5g17/cdfffdfdfefdffffff77f7fffdfffffdfffffffeg35/6g15/df6f",
  "ffffffffdfffffffffdfffffffff7g14/eg17/affeg62/effeg229/dg48/bg17/37fbg25/9fffbfffffffd",
  "fdg40/efffffbfffffdg11/ag18/dfffbag44/3g35/bg17/bg11/bfffff7ffffff"]

/-- Packed bitset 57 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask57 : Nat := sunMask% [
  "f9f9ffffb7g16/37g16/7fffffbg18/bg21/9b9g125/bg93/bfbg117/dfffffffdg16/67g16/eg52/dffff",
  "ffeg112/bfdg40/eg23/eg22/baffffffbffffeg11/eg16/bg24/eg41/eg11/6g11/bg17/bg77/eg112/bf",
  "bg21/bg37/9fffffbg21/bfffff9fffffdfffff9f9g51/9dg11/bg18/dfff9f9fffbg78/edg17/dfffffff",
  "ffbfbg268/7g41/dg16/df7ffffbfffff8g16/bg37/bg22/cffffbfbg10/77g11/dg53/9fffffdg11/dfff",
  "ffffffdg18/bdffffcdg15/bag29/dg29/dfffffc9fffdg227/dfffffff5g58/37g27/9fffffdg220/"]

/-- Packed bitset 58 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask58 : Nat := sunMask% [
  "fbfdfffff7g16/37g16/7ffbffbg17/dg10/bfdfbfffffffbbg134/eg17/eg67/bg119/dfdfffffdf6ffff",
  "feffffffff67f6fffff7ffffffffeffeg32/edg22/eg112/bbdg40/eg11/cg11/eg22/bag11/eg11/eff7g",
  "13/bg21/bffefffff7ff7g32/effffffff3ff6g29/bg52/bg17/bffffffeg114/7fffffff7g23/7g27/dg3",
  "3/dg126/eg56/bffedg17/dfffffffffbfffbg266/7g41/dg10/dffffff77g10/effeg17/6g35/eg20/eff",
  "ffffffeffffffff77f7ffbffffffdfffffffeg35/efffffffffdffff7dfefffffffbfdg34/cdg15/baffeg",
  "56/dfffffeffefdg227/9bffbfff5g58/37g27/9fffbg139/bg39/bg17/bg17/7ffffff"]

/-- Packed bitset 59 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask59 : Nat := sunMask% [
  "fbfdfffed5fffffffefffffffe37fffff7fdffffffff7ffbfebffafbfff9ffffffffddf8fffffffbd5f9ff",
  "fdfffbbg128/bfefffefeg11/afffefffffbfeg17/bg11/efffbfffffffeg17/bfffbg115/bf5ffffedf4f",
  "efffcffffffff67f2fffff1fe7ff2ffeffafffffffbfff1fffdg15/aedfdfffffffbfffbfbfffbg115/bbd",
  "fbfffffffefffdg17/dffaffbfffffbfffffffbdffffffffbfeg23/baffbff9ff9g15/7f7g13/a6g11/6ff",
  "ffffffbfe6ffbfb7ffbg20/eg11/effbfb7ff3ff77fffbffffffdg17/bg17/eg22/eg11/affffffcfffffe",
  "ffffb9g120/7fffffff5fffffdg15/7f5fffffffff7g17/5f5fffdg11/7g135/bbdfbffcffdfffffdg11/b",
  "fffff9ffaffbffffffffeg14/dffcdfdfffffffbddf9ffcdfdfbbffbfbbffbg230/ddg34/77ffff7fffff7",
  "g24/7ffffdg17/77g10/ddg19/7fff7fffffff7g21/dffff55f7ffffffffddffffddg10/5fffff77f7ffb5",
  "fbfef5fffffffcfffffffeaffafffffdfeaff8ffffffffaff2fffffffffdffff2df2ffffffffedf9g11/af",
  "f7ff5fff7fffffffffecdfcfffffdfffffffbaffefffffdfeeffeg14/dffdg26/cffcffeffeffdffdg224/",
  "9ffbfff5fcg14/b7fffffffbffbff8ff7ffaff3ffafffffffff5f9ff37fbg26/bff9ffffffffddffffffff",
  "feg11/af7fffff7g11/7ffff7fffff5g11/27g16/cdfffbafffff1ffffff7fffffffffefff7g13/bfffbg1",
  "7/afffffbfffff7fffffbg13/bfffbfffffefffffbfffff7ffffff"]

/-- Packed bitset 60 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask60 : Nat := sunMask% [
  "fbfdfffff7g16/bg17/7ffbfffffbg14/dffbg11/bfffffffbbg128/bfffffeg17/efffffbfeg17/bg15/b",
  "g25/bg119/bffffffedf6feg12/effefffff7fefffeffeffefffffffbfff7g20/edg15/bg119/bbdffffff",
  "fffeg42/dg34/bag26/7g35/bfffffbff7ffbg32/effffffff3ff7g29/bg59/efffffeg126/7g31/7fffff",
  "ffff7g17/5fffffdg154/cg20/bfffffbfffffbg26/cdg16/cdfffbbffbfbfffbg266/77g40/dg17/77g10",
  "/ddg53/dffff5dg16/ddg16/77f7fff5fbfff5g19/afffffffefffag11/2g15/df6fffffffffdg13/effff",
  "f7fff7g10/effeg14/bffefffffffefffeg47/effeffeg230/bffbg29/bfffffbg21/5fbff37fbg29/bfff",
  "ffffffdfffffffffeg31/7g10/5g11/27g16/cdfffbag12/7g31/bg35/bg17/bg11/bfffff7ffffff"]

/-- Packed bitset 61 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask61 : Nat := sunMask% [
  "fffdffffd5g16/37g16/7ffffffffbg17/affffffffd7fbfffdffffbg347/eff6g14/67f6g11/effeg35/e",
  "dg139/bg32/eg53/efffff9ffbg15/7f7g41/bg47/3fff7g221/7g41/7g23/dg514/77g35/7ffffdg132/5",
  "fffff5g31/eg11/7g15/df6ffffffffedg13/efffffffff7g328/9ffbfffffeg14/b7fffffffbffbffaff7",
  "g24/7fbg26/bffbffffffffddg23/7g17/7g23/7g17/dffffafffff5ffffff7g13/7g17/bg23/bg41/bfff",
  "ff7ffffff"]

/-- Packed bitset 62 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask62 : Nat := sunMask% [
  "fffdfffff7g16/37fffff7g10/7ffbffbffbg26/ddg10/bg134/eg17/efffffbg65/bg117/5ffffedf6g14",
  "/67f6fffff7ffffffffeffeg11/7g20/edg136/bdg52/dg35/eg26/7g35/bffefffff7ffbg20/eg11/efff",
  "fffff3ff7g222/7fffffff7g21/7f7g548/7g41/dg131/b5fffff5g43/6fffffffffdfffffdf6fffffffff",
  "dg13/eg20/cdfeg17/eg56/dfffffeffeg230/bffbfff5g16/b7fffffffbg27/dfbfff7g31/bfffffffffd",
  "g52/dg29/cdffffag44/bg35/bg23/efffffbfffff7ffffff"]

/-- Packed bitset 63 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask63 : Nat := sunMask% [
  "fffdfffff5fffffffeg17/dffffffff7ffbffbffbg17/effffffffd7g10/bg158/bg65/bg117/5fffffff6",
  "fffffcg17/dffffffffeffeg32/edg136/bg89/efffffdg20/7g35/bfffffbg47/3g225/7g13/dg17/dg54",
  "8/7fffff7g30/7ffffdg132/5fffff7fffffffeg17/dg14/bff7g15/df6g23/eg338/9ffbfff5g25/bffff",
  "ffff7ffbff7g18/7g31/9ffffffffddg46/7g18/7g17/dffffafffff5ffffff7g49/ag47/bfffff7ffffff"]

/-- Packed bitset 64 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask64 : Nat := sunMask% [
  "82053f46c45c8a8c9afff41932267afaac9f06051806041ff22f98g12/ef663a06c41f1286380f0cd8022f",
  "1a53171d93f71f6627f06644fcea8c987f1511eecddefeac986607506644df722f90g12/ef445466263f62",
  "04106f4df062241263ff10f31713g108/030530f644f48a8c98ff0415020410faaeba06051003043f062f9",
  "4g18/262fff0204100f0c58022412531711931793531535464f54ca8d9cffffff622fb6faad9c474556eaa",
  "fbg25/c6051fc2cd145f1d5dffffff630714d7575747457f6fe6ffcfecdf5f447f47445ffffddf47457f47",
  "4fff47ffdg13/cf445ff7445f47445f4f4c7ff764df47c65fd7575f9acdb8fecdfc8accf88f8f99fffffff",
  "aac98cecfdcffbd9f9fbf9dg12/8fce98eeaebf8a8c98af8cd88aac9acf8ed8bbbfbb26a7ff5755558e8c9",
  "84f4411060410ffacfa0605100e0c1f0f2f90g12/8ffc980e341fceac980f0c5fceac9a574610b71733faa",
  "f3fff7d5ffbbd9ffffc5ffa2c1ffaac9fff3d1ffa2c1ffa2f9g15/6cfffe6c5fffac1fff2c5ffe6d5ffb3f",
  "1ffb3f3f222732ef667eaefebbff763322a672ffbeba362f3ff22f3f222fb2g12/ef66762f263f3337332f",
  "2e72666676ebaebaf337b346f57546f55cceffdccff55dfffcdcfefcddffffff67f67f46fff4g12/cff455",
  "66ff5f46f4744ffc5446ffd64ff6f4d7f7d7f2377246f4f48a9cd80f1453361450fabff817155102145f02",
  "3fd0g12/8fd47046545f4214708f1e5f2a3452c31650939753g108/22f7f067f6d6bafebffff711f2f690f",
  "fff99f6f71022f61f22ff90g12/aff610f6f61f22f61f2ffef022f61267f756b3f753ffffff4644558acc9",
  "80f4c510ec410feec9806f550ffffff137f91g12/8f4418ff551ff24410cf4c540f641f4346109b5753465",
  "5f4ce7c54ffffff4f5475465454fefcdc6677f646545f467fd4g12/cfdcdc4f545f6676764f7f54e67f774",
  "7f754dfdfdg109/06053246f45f8eacd80f0f1f171551feac98068510061d1f8f3f90g12/8f441216041f0",
  "60410ffffff0626124f461097171bfffffff644548a8f988f2411262632ffffff06051082045ff22f90g12",
  "/ef667606059f0204100f0c50026412435610fb3f53028530f64454ca8ff82f0cf18a8c9afffcdc0625102",
  "2243f122f90g12/8f5c1fffffff0245100f0f70ffffff4306509f1713g110/15784f545cffffff8f04590f",
  "045cffacd80f05782f045f0f2fdcg12/8f645a0f245fffffff2f2f7a0f24da6f2ffa9f9fdf8a8df9ffffff",
  "8accd98f8cd98a9cf9faaeff8fcdd9fa8cdf8aefd9g12/cfccd9fffffffa9cdfffacd9caacdbcf8ed99b9f",
  "df0285324644568a8c9a8ff413028692faac9a0f055202041f232ff2g12/cf4456060f1f8bacda0f0cd326",
  "2412f726329f1713"]

/-- Packed bitset 65 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask65 : Nat := sunMask% [
  "2053f46445c8a8c9afff41932267afaac9f06051806041ff22f98g12/af663a06441f1206380f0c58022f1",
  "a53171d93f71f6627f06644f4ea8c987f1511eecddefeac9866075066445f722f90g12/ef445466263f620",
  "4106f4df062241263ff10f31713g108/030530f644f48a8c98ff0415020410faaeba06051003043f062f94",
  "g18/262fff0204100f0c50022412531711931713531535464754ca8d9cffffff622f36faad9c474556eaaf",
  "bg25/46051f4245145f1d55ffffff630714d7575747457f67667fcfecdf5f447f47445ffffddf47457f474",
  "fff47ffdg13/cf445ff7445f47445f4f4c7ff7645f47465fd7575f9acdb8fecdfc8accf88f8f99fffffffa",
  "ac98cecfdcffbd9f9fbf9dg12/8fce98aeaebf8a8c98af8cd88aac9acf8ed8bbbfbb2627ff5755558e8c98",
  "0f4411060410ffacfa06051006041f0f2f90g12/8ffc9806341f8eac980f0c5fceac9a574610b71733fa2f",
  "3fff7d5ffbbd9ffffc5ffa2c1ffaac9fff3d1ffa2c1ffa2f9g15/6cfffe6c5fff2c1fff2c5ffe6d5ffb3f1",
  "ffb3f3f2227326f6676aefebbff7633222672ffbeba362f3ff22f3f222fb2g12/ef66762f263f3337332f2",
  "e72666676ebaebaf3373346f57546f554ceffdc4ff555fffcdcfefcddffffff67f67f46fff4g12/cff4556",
  "6ff5f46f4744ffc5446ff5647f6f4d7f757f2377246f4f48a9cd80f1453361450fabff817155102145f023",
  "fd0g12/8f547046545f0214700f1e5f223452431650931753g108/22f7f067f656bafebffff711f2f610ff",
  "ff99f6f71022f61f22ff90g12/aff610f6f61f22f61f2ffef022f61267f756b3f753ffffff4644558acc98",
  "0f4451064410feec9806f550ffffff137f91g12/8f4410ff551ff244104f4c540f641f4346109357534655",
  "f4467454ffffff4f5475465454fefcdc6677f646545f467fd4g12/cfdcdc4f545f6676764f7f54667f7747",
  "f754dfdfdg109/06053246f45f8eacd80f0f1f171551feac9806051006151f073f90g12/8f441216041f06",
  "0410ffffff0626124f4610971713fffffff644548a8f980f2411262632ffffff06051002045ff22f90g12/",
  "ef667606051f0204100f0c50026412435610f33753020530f644548a8ff82f04f18a8c9afffcdc06251022",
  "243f122f90g12/8f541fffffff0245100f0f70ffffff4306509f1713g110/15784f545cffffff0f04590f0",
  "45cffacd80f05782f045f0f2fdcg12/8f645a0f245fffffff2f2f7a0f245a6f277a9f9fdf8a8df9ffffff8",
  "accd98f8cd98a9cf9faaeff8fcdd9fa8cdf8aefd9g12/8fccd9fffffffa9cdfffacd9caacdbcf8ed99b9fd",
  "f0205324644568a8c9a0ff413020612faac9a0f055202041f232ff2g12/cf4456060f1f8bacda0f0c53262",
  "412f726329f1713"]

/-- Packed bitset 66 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask66 : Nat := sunMask% [
  "93f5ffe7e7fffa9fffffffffb3affafaafff8685f8aeeg23/e7fac6efffff9ffdcfedfcc3affaffbffff3f",
  "7ffffb7f7fffffffabfbffff555fedfdeffbd9fe6975feeffdfffffbg19/e6ff7fff9d90efddfcf3b5ffeb",
  "fffaf3b733g108/9b9dbbffffffdedfdffffdfd9b9f99faafbb8e8d9cabcfffeeg24/efffffffffefeffef",
  "bafbbfbbfbbfbbfbfd7bf3feeeffefebf9fffffffffafbefebfbfffffffeeefbg25/c6ef5fffed14g12/ef",
  "afbeffffffffdf7fffffffdfffdfffffffdfdf5fffffffdfff7fdfdg23/dfffffffdfffdf5fdfdfffffffd",
  "g13/9fdfbbfefffe9adg16/eff9bcfcfdeffffdfbfffbg15/cf9aeeefffff8f9affffffdfefdeefaffaffb",
  "fbbfffffffff7f79fbfbfcff5559fafb8ffadfb8ff5149fffffag23/cfff5fffad98dffddfcfadfaffefba",
  "ffb73g109/bff733efeffebeg10/b3ef7affffffb6ef3ffaefbfa6g22/efff7fffff33effffee7e77eefef",
  "bef7f7b3dfff7feefffedeffffcffdddffffdcfefdddffffffefffffeeg20/dffeff5ffffdfceffddcffff",
  "ffeg10/7fbf7f3fef7f7fefffffff5fffffffffefffffff5f3fafffffeg21/1fefffffffdf1fffffffff5f",
  "3fbg118/bffffbfffffebaffbffffffffefffeffffbbfefffebbffbfeeg20/bffeffffffffbfeffffefbff",
  "bbfffffefbfffbffffffeeefffffdfffeffdffbecfdafeedffe6f5d6ffffffb7g18/cfdaffffffffcffaff",
  "ffffffe5dfebfffafbf7f3g216/97f5f3e6f7ff9fbfffffffff97bff9feedf9feaff88effffag19/eg11/a",
  "df0ffffffc7aff2ffeffbffb7fbffffffffe776bbbfbfeff777febf3ag12/aaeffff7ffbg15/e776f7g16/",
  "e7efb2effffefbbffbb39ff3f6e776fa9ffffffffdbbff9bffffdda6b732abefbff6ffbg15/df1ffffffff",
  "fcf50efcffcffffffebfffafff7f7g110/b77befff7effffffeff77f9f8fdcffadd9ff9df9afcfffag19/e",
  "75aefef5fffffffefeffeffffffefaffaffffffdfdg10/adfdfdffdddfa9ff9faafffdfcfdffacfdfbeg18",
  "/cfddg14/edddfbbddbffafffffffffb3b7bfeee7f7fedfdfcff5d7d28f9bfeeddf8ff5dabbdf9fa7g18/c",
  "7d6ceefdfffaddfdfcddfe7af92ffafbaffffff"]

/-- Packed bitset 67 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask67 : Nat := sunMask% [
  "dbfdfff7f7fffeg11/3fffffafffffeg31/7g14/dffdfff3g11/7f7g15/eg11/eg10/eeffffeg44/dg15/7",
  "g115/dffffffffdg18/effffeefffeffffffeeg34/effffeg101/cg17/eg114/9g10/edg28/effffffbg22",
  "/eg18/dg10/eg18/dg11/dg11/bffffebfffffag34/dffffffcffdfefffffeg331/bg11/eg35/eg21/5g11",
  "/5fffffffff5g236/eeg17/efffffefffffeg10/b7g43/7fffffffffbf7g661/eg57/7g31/eg19/eg11/ef",
  "ffffeg16/beg41/bg22/eefff7feg11/7g22/e7g21/6g18/e7fffefffffeffffff"]

/-- Packed bitset 68 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask68 : Nat := sunMask% [
  "f7f5ffe7f7fffeg10/b7g11/effffaeg25/7ffe6g10/eg18/7f7fffff7fffffffffeg11/eg11/effffeeg2",
  "8/e6g10/eg18/7g115/dfffffffffeg23/efffeg149/cg139/efffeg29/eg31/efffffffffeg65/ebfffff",
  "bg34/cfffffffffdfeg125/7effffefeg10/bbg22/bg23/eg10/7effffeeffffeeffffff7f7f7ffffffeef",
  "ffefeg17/eg10/eg46/effffffeg14/7f7fef7fffeg29/bg27/5fefffffffffdfffffffff5f7g234/eeg16",
  "/befffffefffffefffeg41/efffffffff7fffffffffbfff7g433/7fff7f6f7fefeg10/bbfffffffffdfeff",
  "feabg39/4effffcffffffeg10/7g111/7g31/dg33/7g19/eg127/7f7ffeffffffeg27/eg27/7f7g18/e7ff",
  "f6g12/"]

/-- Packed bitset 69 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask69 : Nat := sunMask% [
  "b3f5fff7e7g14/b3affafbffffffeffebg25/e7fbffffffff9ffdfffdfffbag231/bfbffbg18/bbbffbfbf",
  "ffbffaffeg42/efeffefbaffbg13/7bfffffeffeg14/affeg14/eg35/edfcg14/effeg114/bfdffbg30/ef",
  "cg32/bg20/eg14/bfffffffff7f7g23/bfffdffbfffffbg32/df9ffffffeffffafffffefff7g327/bf7f3g",
  "33/dfbg29/3fffffffffdfbg11/bg234/efeg17/eg12/dffffffffbg19/cg11/cg11/efffeffffffbg221/",
  "7f5f3e7f7g14/b7bffbffffffffaff8afffffbg19/eg11/adf8ffffffeffffafffffffff7g328/b7fbefff",
  "feg14/bffffffffbff9ff9efffffbg20/7fbg24/effffeffffffffdg22/bfffbg14/eg41/edfffbbffbffe",
  "g17/e7f7g13/3fffbg18/bg37/effffffffbffeffeffffff"]

/-- Packed bitset 70 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask70 : Nat := sunMask% [
  "f7f5ffe7f7g14/b7g16/ag26/7ffe7g13/dg17/7fffff7f7fffffffbg59/7fffffffff5fffdfdfbg13/7f7",
  "g149/eag48/bg11/bfffff7g40/eg29/e7fffffffffcg12/eg131/bg59/eg44/7ffbffffffff5f5fffffff",
  "ffdffffffffbfffffbg23/eg10/cfffdffeffffefffffffff7g115/7effffebg11/bg23/bg23/eg10/7eff",
  "ffeeffffeeffffffff7f7g21/dfdfffffffffdfdg51/dg21/bf7f7g15/7g49/7g156/bbg27/eg42/effffe",
  "g13/bg10/eg17/bg58/eg23/7g433/bg11/bg10/bbg58/eg11/eg122/7g17/7ffbg17/afffffbg20/7ffeg",
  "11/eg11/eg100/dg24/eff7g11/7f7g24/bg41/effffeg12/"]

/-- Packed bitset 71 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask71 : Nat := sunMask% [
  "fff5ff6ff6g23/cffffffffeg26/7ff6ffffffff7ff6fffff7fffff7ff7fffff7ff7ff7f5f7ffffebfeff7",
  "ffff5g15/7feefffff7g23/67fffffffff46ffff473f6ff67fffff3fff7g120/eefefffffffffeg15/eebg",
  "47/bg11/bffff7ffff77fffffeffdg26/eg29/effffffffdfcg12/6ff7g128/eg59/eeg10/efffffeg23/7",
  "ff7ffeffefffffff7g11/efffffeg30/6ffffffffefe7fffffeffefe7ffffffff7g122/eefefffffff7fag",
  "11/6g10/7g32/7f76fffffeffefeeffefff7f7f77ffdff7efffefefffffffffdfffffffffcfdg12/7g23/7",
  "g11/7ffff67ffff6fffeg13/7f6fefefefefffffff7fefffffffffcf7fffffbg27/5f6fffffffdfdffffff",
  "fffef6g120/7ff7f77ff6fffafefffffff7fag11/efffeeaffff7g35/6ffff66bfef6fff7fffbf7f7fffff",
  "f67f6ffffffff6ffff7fefffffefefef6f7g41/6fefffff76ff6g11/7f7g219/dff66f6ffeefcg15/efcfd",
  "fefffeg39/effffffff6ff6feg120/7ff7f5ffffffeg10/5fbfffffffefdfefffffaffff7g32/7f56ffff5",
  "ffffff6ff6fffffff7g111/5fdg29/cfff7ffffffff7g20/7ff7g11/7ffffefffffeg17/dfffffffag11/a",
  "fffffag11/ag45/dfbg11/bfffffff7ffeff6ffeafeffeffff7fffffffafffefff7feg27/7f7fffffffffe",
  "feeffff7e7f6f6f7f6fffff7f7"]

/-- Packed bitset 72 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask72 : Nat := sunMask% [
  "fffdffeg35/eg29/eg11/eg26/7fff7fffffffeg26/eg29/e7g17/7f6ffeffffff7g125/efefffffffffeg",
  "15/eeg107/eg40/eg204/eeg16/eg246/efefffffffffag58/efffffeffefeeffefff7f7f7fffffffefffe",
  "fefffffffffdfffffffffeg55/efffffefffeg13/7f7fefffffeg27/bg27/7f6fffffffffdfffffffffef7",
  "g234/e7f6g15/efffffefefffeg45/efffffffff7g13/7g457/bfffffffefffefffffbg40/eg11/eg122/7",
  "g31/dg33/7g19/eg129/7ffeff7fffefffffffff7g17/eg27/7f7g12/efffffe7fff6fffffffff7f7"]

/-- Packed bitset 73 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask73 : Nat := sunMask% [
  "ffffffeffeg62/eg11/eg28/7f7ffffeg59/eg16/6f7ffffeffffff7fff7g120/eefeg25/eg71/7ffffffe",
  "g86/7g128/eg60/eg16/eg245/eefefffffff7g60/efffffeffefeeffeg15/efffeg21/eg55/6fffff6fff",
  "eg227/7f7fff7fffbfffffffff7g19/bg45/7fffffffff7g14/eff6g13/7fffffffefefefeg52/eff7g13/",
  "7g435/7g33/efffffbg40/eg134/7g31/cg53/efffffeg43/eg184/"]

/-- Packed bitset 74 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask74 : Nat := sunMask% [
  "fff5ffeff6g23/eg35/7ffeg38/7f5fffffffbg69/5fffffdf3f7g13/7g149/eg49/bg11/bg19/dg56/eg1",
  "0/cg12/eg191/eg44/7g13/7g48/eg10/effffffeffefefffffffff7g194/efffffeffefeeffefff7f7g13",
  "/eg11/dfffffffffcfdg53/efffffffffeg17/eg33/bg49/eg135/bg27/eg42/effffeeffffeg18/e7f6g1",
  "3/7fffffffffeg49/efffffffff7g11/7f7g475/bg40/eg11/effeg119/7fdg29/dg77/dg83/dg21/7ffef",
  "f6g80/e7f6f6fffeffffffff"]

/-- Packed bitset 75 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask75 : Nat := sunMask% [
  "fff7fffff6g59/7ff6ffffffff7ffffffff7fffff7ff7ffffffff7ff7f5f7g40/7g23/6g10/4fffffe73f6",
  "ff67fffffffff7g149/eg49/bg11/bffff7fffff7ffffffffdg65/dfeg12/7ff7g188/eeg16/eg246/eg67",
  "/7ffefffffeffefeeffefff7f7g13/eg21/eg14/7g40/e7ffff6fffeg224/7ffff77ffffffag11/eg11/ef",
  "ffffbffff7g41/7ffff7g18/6ff6ffffffff6ffff7fffffffefefffeg43/6feffffff6ff6g13/7g219/dff",
  "66f6fffefdg15/efcfdfefffeg39/effffffff6ff6feg157/efffffbg40/eg134/5fdg29/dg12/7g23/7g1",
  "6/efffffeg17/dg25/eg184/"]

/-- Packed bitset 76 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask76 : Nat := sunMask% [
  "bff5ffffe5feff8ffaffffffbf2ffaffffffbfaffaff7fffff3g17/67fbfff7ffff87f8fffdffffafffff5",
  "ffdfffffffff7f7g20/dg11/dffffffdg23/7f7fff7ffffd5f5ffddfdg11/5fff7f7g108/bf37f3g14/7ff",
  "7bfbffbffffffefbffaff7fffff7g41/bffbff7ff7ff3ff3ff35ffffeff6ffaffcffffffff2ffeffaffdff",
  "fdfeffeg29/65ffffedfcg14/6ffeg114/bfdg11/efffffdg11/afffefeg27/efefffffeg17/efffffdfff",
  "ffbg12/7f7fffffdfffff5fffffffffdffaffdfffffdffbg32/df8fffdffeffffafffff4fff7f3g110/7ff",
  "3efe7fefffffbffffffffeffaffffffffefffff6fffff7g15/ef67f7ff7fffff77f3ffffffefeffeefeffe",
  "ff77f3fff7f7g11/dfffffdfffffffffdfdg33/dg17/dfdg17/7g221/7eg28/bfffffeg24/ag11/bg16/be",
  "ffff6fffff3g110/5ffffffdg23/dg10/5dffff7g18/dffff55fffff7g134/bff5f7eff7ffbfaffeef6g11",
  "/effdbffdfcff7dffffbg15/ef65f7ffffffff27f7ffffffeffffefffffffff7g110/bfbfffffeffffffff",
  "fefffffbg11/afbfffffefffbg17/bg11/bfeg15/efeg119/17fbeff5ffffffffef4fffbf8ffdffaffbff8",
  "df9ff4fffbf3g15/af77fbfff7g14/efefffefeg11/ddffffffffbfeff9efeffdfffff9ffefffaffff9g29",
  "/bg15/dfdffeffbefcffdg12/efe7feffffffeffff7ffeffaffeg11/7fffbf7g23/efffbg11/efeffaff6f",
  "f6ffffff"]

/-- Packed bitset 77 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask77 : Nat := sunMask% [
  "fff5fffff5ffffdg11/bg42/7fbffffffff97fffffdffffbg341/bfffffeff6g14/affefffffdfffdfeffe",
  "g35/edg16/effeg116/dg11/eg23/eg53/efffffdg18/7f7g21/dfffffdg41/dfffffdfffffffafffff5ff",
  "f7g251/dfdg33/dg37/7g441/dg23/dg47/7g137/5f7fff7ffffeg20/dfffdfcg26/edf7ffffffffag14/e",
  "fffffffff7g328/9ffbg20/bffffffffbff9df9g27/7fbg38/ddg10/eg72/dg10/cg17/eg20/bg65/bffef",
  "f6ffffff"]

/-- Packed bitset 78 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask78 : Nat := sunMask% [
  "fff5ffffe5ffff8fffffffffbfag11/ag30/7g10/97fffffdffffbfffffdg12/7f7g69/7fffff7f5ffddfd",
  "g15/7f7g110/bffbg18/bfbg11/bffeg50/bffbffffffffbg11/effeg14/eg17/eg29/e5ffffedfcg14/eg",
  "155/eg29/efffffeg17/efffffdg18/7g13/5fffffffffdg14/bg32/df8fffdffeffffafffffffff7f3g11",
  "3/3g20/eg11/efffffeg36/7f3ffffffefeffeefeffffff7f3g33/dfdg51/dfdg17/7g257/eg53/bg11/bg",
  "117/dg23/dg10/dg30/5fffff7g137/dffeff7ffffeg17/effdfffffeg26/eg11/eff7ffffffeffffeg122",
  "/bfffffefffffffffefffffbg13/bfffffeg35/eg15/eg121/97fbeg11/efdfffbfbfffffbffbffbffbffd",
  "fffbg20/7fbg24/eg13/dg11/efffffeffdffffffffeg56/dfffffbffcg15/eff7feg11/7g24/bg41/efff",
  "fag12/"]

/-- Packed bitset 79 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask79 : Nat := sunMask% [
  "fffdfffff5ffffdffeg26/7fffffbg29/97g10/bg342/5ffffeff6fffffdg14/effdffffffffeg36/dg16/",
  "6g149/ag59/efffffdg18/7f7fffffdg63/dfffffdfffffffafffff5fff7g235/dg17/dg33/dg37/7g441/",
  "dg34/7fffff7g168/5fffff7ffffeffeg14/effdffffffff7fffffbg18/df7ffffffffbg14/eg164/eg53/",
  "eg119/9ffffff5g22/bffbffffffff7fffff3g18/7fbg38/dg11/eg17/eg65/cg20/eg83/bfffff7ffffff"]

/-- Packed bitset 80 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask80 : Nat := sunMask% [
  "fff5fffff5feff9g54/7fffff7ffff97g10/bg233/b7f3g32/bg53/bffbg11/7fff5ffffeffeg27/dfeffe",
  "g29/e7fffffdg16/eg155/eg35/eg17/efffffdfffffbg12/7g13/7g71/afffffffff7f3g251/dg71/7g43",
  "4/dffffffdg34/ddg173/dfffff7ffffeffeg14/effdfffdfcfffdg23/7f7g23/eg122/bg35/bfffffeg53",
  "/eg119/97fbfff5g10/dg11/bffbff9df9ffdg24/7fbg38/dg14/bffeffdffffffffeg38/bg17/dfffffbf",
  "fcg18/7feg11/7g71/bg12/"]

/-- Packed bitset 81 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask81 : Nat := sunMask% [
  "ff45fffff4feff9g21/effffeff9fffff3g15/eff7ff7ff4ffff97fdffffff7f7fff7f5fffffffff7fb7f0",
  "6ffffeff8dfag18/ef8ffaffdfff7fbg21/7fa6ffffa6f07fddfc6fa6ff7ffffffff7f3g108/7ff7f3fff7",
  "feg11/7g12/efbffaffbfff7g35/efffffefb6f37g10/77f55ff6f6ffeffcdfeg56/77ffffcdfc7fdffdff",
  "ffff6f6g119/eg33/efcfffffbg23/efffffag17/efffffdg15/7ff7fffffffefffff3g11/beffffag24/e",
  "fffff7ffffffffefa6fffffeffefafffffffff7f7g110/6ffag26/bfffffag11/3g17/7fff7f2fffff37fb",
  "ef7fff6f67feefeeffff77ffffffff7ffffeg21/dfdg12/7g23/7g11/7ffdfdffffff7ffefffffff7fffff",
  "bg29/bfffffbg29/bfffffffffdfbfffffffffeg122/7ffff07g34/cffffff7g17/eg17/6ffff86ffff26g",
  "10/3ffffff6f66ffffffff6f6ff7ffffffffeg33/ef6g11/6ffeef7ffe6f66ffefefffff77ff7f5fffeffc",
  "ffffffff6f5g12/dffefffffffdfff7f7g15/efffff7f76ffff76ff6fffffef7fff6g121/edfe6ff6fffff",
  "dfeg14/effdfffdfcffffffff7g15/ef67g10/eef7ffffff6ff6feg122/afffffeeffffbfffeg19/afffff",
  "bg51/effeg118/15f97f77g22/bff9ff8df9ff9fff7f3g17/67fb7g13/7ffb7faffb7f6g11/cff9fffffff",
  "fcffbefcff9ffffffffefffefcfffffdg44/9fffffbffcg12/7f3eff6feg11/3g11/bg45/efafffffbeff6",
  "f2fffeffffffff"]

/-- Packed bitset 82 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask82 : Nat := sunMask% [
  "fff7fffff7ffff9g35/bg18/7g10/97ffffffff7fffffffdg11/b7f7g32/9g36/7fffffff5ffddfd7fb7ff",
  "7ffffffff7f3g113/bg32/bffag50/bffbg18/7g10/eg62/edfcg12/6feg155/cg29/efffffeg17/efffff",
  "dg15/7ff7fffffffefffff7g11/bg47/affffffeffffafffffffff7g115/bg32/eg42/7fbeg11/efefffff",
  "f7ffffffff7g26/dfdg51/dg19/7fffffbg35/bg29/bfffffffffdfbg173/eg42/effffaeffffag18/efef",
  "ffffffff6feff7ffffffffeg35/eg11/effeffffffffe7ffeffffffff7g221/dff6ff7fffffffeg14/effd",
  "fffdfcg26/eg11/eff7ffffff6ffffeg122/bfffffeg29/bg57/eg121/97fbg26/bffbff8df9ffdfffffbg",
  "17/e7fbg17/bffffffffeg11/dffbffffffffdffbefcg17/cg50/9fffffbffcg15/eff7g79/beffffag12/"]

/-- Packed bitset 83 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask83 : Nat := sunMask% [
  "fff7fffffeg59/7ff7ffffffff7ffffffff7fffff7g14/7f4g35/ag47/ceff6g13/3g111/7f3g17/7g17/a",
  "g51/7f37g10/7ffffff7ffffffffdg65/dfcfffffdffffff6g236/7g13/3g11/bfffffag39/efaffffffff",
  "fefafffffffff7g191/7fbeg11/effefffff7g13/eg72/7g14/efffffff7g221/27g34/eg42/6ffffa6g16",
  "/7ffffff6ff6ffffffff6ffff7g59/effffff6ff6ffeffffffff7g221/dfe6ff6fffffdg19/dfffdfcg39/",
  "effffffff6ff6feg339/5g31/9fffdf9g30/7g16/bfffffb7g16/9g83/9fffffbg120/"]

/-- Packed bitset 84 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask84 : Nat := sunMask% [
  "fff7fffffffeffbg35/bg15/eff7fffff7ffffb7fdg26/bffbg32/9g35/bg11/ddfdffbg14/bg111/7f3g3",
  "0/efbffag50/bffb7g10/7fff5ff6feffeg69/dfcg12/6feg153/eg31/efffffeg23/dg230/bg68/efffff",
  "f7fbg12/efeffffff7g37/dg51/dfdffffff7g10/7g257/eg24/eg22/bffffffeg121/dffffffdg34/dg30",
  "/7g20/7g122/dffeff7fffffffeg14/effdfffdfcg24/efe7g13/7ffffffeffffeg122/bg35/bg57/eg121",
  "/97ff7ff7g22/bffbff9df9ffdfffffbg18/7fbg17/bg20/dffbg11/bffdffdffffffffefffeg52/9fffff",
  "bffcg15/eff7feg11/3g11/bg47/bfffffbeffffag12/"]

/-- Packed bitset 85 in the quad geo2r02neg z certificate. -/
noncomputable def certificateQuadGeo2R02NegZMask85 : Nat := sunMask% [
  "fff7g65/7fffff6fffff7ffffffff7g22/2fffffeg24/eg38/eg11/dfdeffeg13/3g111/7f3fff7feg11/7",
  "g12/effffag51/6f37g10/7fff5ff7g74/dfc7g11/6g524/7fbg12/effefffff7g37/dg48/7ffdg19/7g22",
  "1/eg35/eg47/bg24/6ff6ffffffff6ffff7g59/effffff6ff6ffeffffffff7ffffffffeffeg26/eg38/6ff",
  "fffeff7fffffefffff6g122/dfe6ff6fffffffeg17/dfffdfcg39/effffffff6ff6feg129/eg86/effeg11",
  "9/7ff7g28/bfffdf9g47/bffffff7g16/bg11/bg18/eg52/9fffffbg18/eff7g25/bg47/bfffffbeffffaf",
  "ffeffffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R02NegZMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R02NegZMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R02NegZMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R02NegZMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R02NegZMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R02NegZMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R02NegZMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R02NegZMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R02NegZMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R02NegZMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R02NegZMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R02NegZMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R02NegZMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R02NegZMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R02NegZMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R02NegZMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R02NegZMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R02NegZMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R02NegZMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R02NegZMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R02NegZMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R02NegZMask21
private noncomputable def m23 : Nat := certificateQuadGeo2R02NegZMask22
private noncomputable def m24 : Nat := certificateQuadGeo2R02NegZMask23
private noncomputable def m25 : Nat := certificateQuadGeo2R02NegZMask24
private noncomputable def m26 : Nat := certificateQuadGeo2R02NegZMask25
private noncomputable def m27 : Nat := certificateQuadGeo2R02NegZMask26
private noncomputable def m28 : Nat := certificateQuadGeo2R02NegZMask27
private noncomputable def m29 : Nat := certificateQuadGeo2R02NegZMask28
private noncomputable def m30 : Nat := certificateQuadGeo2R02NegZMask29
private noncomputable def m31 : Nat := certificateQuadGeo2R02NegZMask30
private noncomputable def m32 : Nat := certificateQuadGeo2R02NegZMask31
private noncomputable def m33 : Nat := certificateQuadGeo2R02NegZMask32
private noncomputable def m34 : Nat := certificateQuadGeo2R02NegZMask33
private noncomputable def m35 : Nat := certificateQuadGeo2R02NegZMask34
private noncomputable def m36 : Nat := certificateQuadGeo2R02NegZMask35
private noncomputable def m37 : Nat := certificateQuadGeo2R02NegZMask36
private noncomputable def m38 : Nat := certificateQuadGeo2R02NegZMask37
private noncomputable def m39 : Nat := certificateQuadGeo2R02NegZMask38
private noncomputable def m40 : Nat := certificateQuadGeo2R02NegZMask39
private noncomputable def m41 : Nat := certificateQuadGeo2R02NegZMask40
private noncomputable def m42 : Nat := certificateQuadGeo2R02NegZMask41
private noncomputable def m43 : Nat := certificateQuadGeo2R02NegZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo2R02NegZMask43
private noncomputable def m44 : Nat := certificateQuadGeo2R02NegZMask44
private noncomputable def m45 : Nat := certificateQuadGeo2R02NegZMask45
private noncomputable def m46 : Nat := certificateQuadGeo2R02NegZMask46
private noncomputable def m47 : Nat := certificateQuadGeo2R02NegZMask47
private noncomputable def m48 : Nat := certificateQuadGeo2R02NegZMask48
private noncomputable def m49 : Nat := certificateQuadGeo2R02NegZMask49
private noncomputable def m50 : Nat := certificateQuadGeo2R02NegZMask50
private noncomputable def m51 : Nat := certificateQuadGeo2R02NegZMask51
private noncomputable def m52 : Nat := certificateQuadGeo2R02NegZMask52
private noncomputable def m53 : Nat := certificateQuadGeo2R02NegZMask53
private noncomputable def m54 : Nat := certificateQuadGeo2R02NegZMask54
private noncomputable def m55 : Nat := certificateQuadGeo2R02NegZMask55
private noncomputable def m56 : Nat := certificateQuadGeo2R02NegZMask56
private noncomputable def m57 : Nat := certificateQuadGeo2R02NegZMask57
private noncomputable def m58 : Nat := certificateQuadGeo2R02NegZMask58
private noncomputable def m59 : Nat := certificateQuadGeo2R02NegZMask59
private noncomputable def m60 : Nat := certificateQuadGeo2R02NegZMask60
private noncomputable def m61 : Nat := certificateQuadGeo2R02NegZMask61
private noncomputable def m62 : Nat := certificateQuadGeo2R02NegZMask62
private noncomputable def m63 : Nat := certificateQuadGeo2R02NegZMask63
private noncomputable def m64 : Nat := certificateQuadGeo2R02NegZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo2R02NegZMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R02NegZMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R02NegZMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R02NegZMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R02NegZMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R02NegZMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R02NegZMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R02NegZMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R02NegZMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R02NegZMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R02NegZMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R02NegZMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R02NegZMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R02NegZMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R02NegZMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R02NegZMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R02NegZMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R02NegZMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R02NegZMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R02NegZMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R02NegZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [16, 16801, 59117, 39780, 39815, 118208, 25045, 50322, 22481, 29349, 97488, 149837, 33971,
    64964, 65831, 192217, 258, 29370, 212463, 78322, 25255, 50386, 6971, 184556, 167694, 31889,
    173678, 17304, 149855, 22497, 25074, 68791, 22733, 6920, 135858, 97623, 22717, 158434, 7083,
    24087, 100753, 97913, 102115, 29419, 501, 229767, 170091, 151800, 50692, 22525, 100379,
    162938, 51405, 134178, 7603, 38565, 38609, 45159, 68020, 147512, 175263, 7430, 17664, 72971,
    137793, 43941, 201848, 86222, 18006, 22754, 65996, 24164, 24115, 45145, 38726, 175274, 128789,
    17694, 29556, 105838, 194707, 41160, 91862, 115182, 167237, 84503, 50876, 23196, 8045, 119193,
    30930, 87414, 59661, 160021, 184730, 30909, 100157, 164017, 7980, 86078, 64120, 113627, 18312,
    141823, 45008, 81429, 30960, 24215, 108556, 10905, 180934, 169475, 77240, 41325, 74077,
    140390, 141282, 99773, 31586, 68809, 18236, 188649, 2690, 162961, 121806, 212340, 118707,
    91900, 129574, 42456, 121847, 151915, 101050, 151949, 113312, 73804, 65116, 140439, 201898,
    45509, 149869, 219189, 180818, 47316, 151757, 47584, 195549, 109388, 47600, 101833, 225293,
    125724, 39106, 61916, 194780, 10431, 167888, 107839, 102571, 150588, 67046, 134813, 35626,
    176481, 74083, 71216, 121612, 106018, 122153, 169078, 2564, 19546, 62040, 60733, 101859,
    69385, 26356, 88307, 204018, 202015, 147447, 18996, 9110, 218676, 210726, 174314, 136862,
    146546, 46529, 142357, 8881, 108619, 125626, 97951, 201306, 96348, 185336, 53820, 66482,
    96716, 28983, 3384, 150008, 231873, 224162, 96871, 200133, 115627, 103069, 90080, 169031,
    185200, 185397, 228192, 26309, 3543, 41559, 19557, 157498, 109505, 216348, 109529, 53474,
    4120, 43885, 119937, 122241, 149950, 51928, 18495, 121124, 1431, 114319, 89805, 2760, 19137,
    222659, 24407, 38797, 3320, 32592, 160096, 118727, 217107, 217388, 61780, 125353, 31032,
    244599, 115765, 200250, 54542, 128861, 53351, 125937, 12632, 85251, 200320, 82944, 244616,
    165280, 207681, 210927, 135199, 207725, 222793, 210225, 210964, 122685, 143121, 219552,
    195874, 122811, 190858, 85357, 159246, 108628, 234135, 48219, 143619, 21106, 5343, 199349,
    158051, 99916, 244638, 225127, 110816, 196104, 21244, 196114, 244650, 118785, 97035, 223033,
    182656, 244667, 239689, 223040, 223062, 201830, 217176, 229437, 244686, 107470, 107686,
    223113, 223136, 163859, 221247, 224843, 106477, 226384, 112750, 21535, 215360, 166253, 212254,
    200473, 211810, 219890, 244695, 200837, 205004, 37541, 153717, 114071, 211877, 244706, 67636,
    244729, 113577, 223241, 223249, 195278, 189369, 139596, 139671, 244738, 181893, 236493,
    113704, 40822, 118195, 163886, 244764, 139790, 223285, 6625, 218984, 212101, 6713, 244779,
    167661, 6754, 148918, 97387, 238184, 68566, 215681, 223423, 41881, 183530, 87264, 197424,
    149018, 40749, 182172, 218908, 146358, 207189, 228811, 223472, 63704, 89438, 223513, 84069,
    58792, 231031, 218518, 105758, 67932, 16690, 223525, 244785]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [27934, 77895, 22216, 16821, 197474, 24002, 30859, 68772, 33547, 95801, 163653, 67953, 86130,
    167743, 135883, 22444, 77907, 91503, 127420, 59136, 31308, 220, 193035, 134049, 70691, 360,
    188287, 42326, 17011, 50469, 117529, 22745, 59353, 38528, 63938, 392, 187740, 40977, 16897,
    50905, 696, 34134, 7361, 137400, 40248, 26371, 528, 68349, 70974, 34098, 63966, 216256, 51213,
    59258, 45033, 40855, 23155, 7965, 17736, 72899, 17559, 229789, 43513, 25319, 175836, 167292,
    64443, 189715, 33745, 38898, 18414, 141783, 65875, 195331, 53779, 136932, 68163, 24299, 96003,
    45042, 120769, 61290, 65170, 18297, 86276, 200081, 157437, 225213, 3682, 121882, 53499, 51777,
    3275, 200964, 81938, 164974, 10274, 26247, 90123, 201786, 125814, 170557, 152095, 54230,
    96933, 65165, 22922, 7471, 31359, 96409, 97510, 223882, 119350, 184843, 118777, 78030, 125231,
    51526, 60885, 92048, 69442, 79934, 100833, 179153, 155795, 42481, 130309, 82400, 42712,
    105982, 34894, 208823, 61968, 19441, 217415, 149469, 42106, 125833, 134833, 54240, 130129,
    43861, 190243, 122441, 36103, 232089, 150406, 21047, 241828, 239367, 160905, 56055, 196056,
    42996, 224229, 199369, 123065, 200412, 56478, 216836, 23732, 237902, 30502, 199541, 123717,
    217228, 181732, 193992, 225017, 21671, 218548, 120316, 231620, 128529, 231673, 209123]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [22266, 24997, 100714, 50299, 59280, 86473, 108760, 445, 179848, 17141, 91885, 67082, 76893,
    17172, 29174, 90708, 78754, 18145, 8400, 10201, 2654, 176926, 22466, 50855, 1180, 7357,
    140284, 231303, 25990, 184881, 194052, 187836, 52160, 198758, 217476, 121644, 82146, 109991,
    142681, 158951, 56156, 56499, 104627]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22258, 24997, 44143, 100714, 17420, 255, 50299, 6815, 59280, 22329, 86473, 17141, 69395,
    189798, 67082, 45218, 8400, 176926, 45602, 184691, 50855, 1180, 25990, 91929, 51770, 52160,
    82146, 192805, 158951, 244815, 97743, 98890, 49186, 201574]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [22266, 22349, 100714, 41055, 95838, 108760, 445, 64950, 17172, 91885, 76893, 29174, 90708,
    8028, 78754, 128752, 77196, 194052, 150514, 26221, 62026, 2654, 372, 1782, 50855, 39866, 7357,
    8400, 231299, 145491, 217476, 122114, 121644, 155433, 32741, 21204, 171537, 56499, 166329,
    183472]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22349, 24997, 100714, 41055, 22329, 17096, 50299, 90708, 18145, 29174, 45602, 39866, 17929,
    8400, 128752, 25990, 3828, 224404, 155433, 50855, 1230, 1180, 28714, 91929, 86782, 121644,
    32741]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [77895, 44143, 16821, 6815, 22329, 22349, 95801, 24997, 114171, 163653, 167189, 167154, 67953,
    77907, 59136, 31308, 67971, 255, 42006, 134049, 120522, 42322, 16897, 50469, 188287, 187740,
    50299, 126794, 137400, 40853, 40977, 59410, 528, 22789, 69395, 59613, 126874, 91717, 65170,
    201856, 7361, 98918, 59258, 183037, 38898, 207060, 40612, 207355, 45602, 69018, 65875, 162277,
    73050, 51213, 18061, 1180, 43513, 18297, 185246, 65165, 22818, 26371, 33745, 45242, 98974,
    25319, 8029, 189798, 129418, 80777, 1559, 125486, 52160, 19273, 53779, 11310, 113873, 66232,
    42712, 90123, 78208, 43450, 17736, 61290, 1230, 195331, 119350, 25990, 91929, 157437, 113336,
    114456, 60885, 130263, 28135, 107261, 9737, 61486, 188328, 79934, 179858, 134273, 51770,
    32156, 179519, 74271, 92775, 3828, 10274, 214434, 3425, 26247, 208823, 201786, 224404, 212424,
    138260, 79074, 213017, 184691, 97510, 61324, 225668, 40003, 78030, 87702, 3682, 38928, 66357,
    127848, 78784, 46685, 96166, 42481, 141938, 218630, 82400, 92880, 105982, 85063, 170766,
    200211, 229294, 91461, 19441, 60594, 214765, 93029, 122162, 35670, 65612, 77990, 40700,
    198603, 213520, 228276, 126050, 190678, 83283, 192805, 158951, 62493, 88826, 244823, 110738,
    36979, 235350, 21190, 42996, 122888, 157046, 123065, 200412, 242373, 117038, 216867, 123717,
    94595, 115101, 98890, 135559, 15371, 186601, 180687, 166491, 198473, 203659, 161977, 128529,
    187077, 201574, 202955, 159990]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [33547, 197474, 38528, 167743, 29201, 24029, 91503, 206, 17420, 70691, 45033, 18414, 696, 50339,
    22444, 43393, 17183, 17141, 19573, 7965, 6979, 45218, 50905, 90703, 216260, 167292, 230370,
    122300, 23155, 17620, 29922, 43603, 200081, 98004, 64443, 164974, 125814, 117529, 392, 189715,
    86177, 45119, 17983, 902, 34183, 44656, 193632, 9165, 78921, 45713, 69442, 51777, 158550,
    20269, 149433, 217415, 53172, 125833, 54240, 151541, 125846, 80800, 43861, 209351, 200825,
    244815, 217152, 14303, 56478, 48646, 218548, 63594]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [44100, 169377, 33547, 221322, 16932, 17042, 136249, 102048, 50339, 120540, 127126, 6951, 45035,
    18916, 90703, 17183, 393, 76997, 45119, 120746, 60830, 193632, 98004, 185061, 43481, 86177,
    902, 184639, 29922, 200081, 8789, 184902, 51777, 217415, 53172, 84766, 35213, 151541, 80800,
    56478, 101428, 244839]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [169377, 22216, 33547, 24002, 27934, 68772, 221322, 360, 70691, 197474, 45033, 696, 68349,
    175836, 43393, 63938, 164190, 216256, 17929, 393, 189715, 90708, 129359, 34183, 8195, 68130,
    187764, 3275, 170557, 155433, 222452, 227117, 167292, 125231, 225213, 51777, 217415, 125833,
    43861, 231968, 56478, 237900, 218548, 120316, 231620]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [44100, 169377, 24002, 221322, 17042, 225591, 102048, 120540, 167183, 40529, 164190, 17983,
    45035, 136249, 70691, 17183, 393, 158899, 50625, 34183, 227117, 17929, 60830, 24801, 18214,
    8259, 43481, 902, 175844, 29922, 169894, 125534, 209322, 184902, 51777, 197806, 158550,
    173042, 53172, 65305, 80800, 26965, 30754]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [27934, 77895, 16821, 197474, 16850, 100714, 30859, 24002, 68772, 22349, 95801, 360, 64950,
    135883, 220, 70691, 91506, 50415, 91503, 188287, 372, 76893, 40523, 31773, 193035, 63938, 114,
    175797, 31221, 40248, 7965, 50905, 113152, 216256, 8336, 41055, 72811, 24557, 68349, 25319,
    129418, 17011, 23155, 26371, 72899, 7357, 124959, 84349, 7361, 187764, 45602, 164190, 45033,
    91717, 90708, 86168, 38898, 63966, 108836, 167292, 195331, 184678, 128752, 68840, 184580,
    33745, 1230, 141783, 222452, 157437, 79934, 195079, 113665, 62026, 29174, 41122, 200868,
    50855, 18414, 70974, 17559, 231299, 77196, 184948, 113336, 114456, 150514, 19724, 138095,
    26221, 42712, 35081, 193631, 173151, 35101, 90106, 217415, 137925, 125785, 60609, 170557,
    152095, 122083, 183590, 121644, 47639, 32344, 93427, 155433, 32741, 96003, 38588, 45100,
    31359, 9737, 164563, 192383, 197806, 121321, 53567, 109555, 98257, 219093, 151989, 155795,
    89834, 42481, 3275, 92462, 2438, 68173, 105982, 34894, 3499, 208823, 2536, 61968, 91469,
    90123, 217476, 214765, 88246, 125833, 11711, 54240, 130129, 43861, 217054, 188884, 93088,
    65612, 141324, 13074, 13100, 244852, 165489, 232089, 83451, 157813, 244868, 239367, 160905,
    56055, 171499, 56157, 171537, 122996, 224235, 200412, 153324, 56499, 123276, 30502, 224850,
    43233, 146126, 166329, 183472, 181732, 244885, 197214, 104752, 167614, 193992, 108007, 27657,
    105070, 163268, 231620, 30762, 197379, 89268, 220195, 205533]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22266, 33547, 22216, 63800, 63757, 187740, 22745, 42322, 137410, 95838, 6984, 163653, 141097,
    70312, 22444, 127420, 50469, 17736, 696, 137400, 38528, 167743, 17172, 120769, 78754, 91885,
    22603, 180872, 201786, 2654, 67953, 392, 65165, 189715, 1782, 45042, 65170, 8400, 99376,
    43636, 121882, 122114, 83366, 150406]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [33547, 22216, 22745, 187740, 22329, 31308, 42322, 163653, 127420, 24997, 59136, 50299, 77907,
    17096, 50469, 17736, 38528, 40853, 696, 528, 65170, 59613, 189715, 3682, 3828, 26247, 201786,
    125814, 67953, 126874, 392, 65165, 66130, 45042, 18061, 119350, 125231, 127848, 175973, 82609,
    83366, 150406, 56478, 219701, 123717]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22266, 33547, 63838, 22216, 63800, 79450, 63757, 170026, 6984, 95838, 22246, 141097, 70312,
    137410, 67953, 22444, 167743, 31261, 17172, 120769, 126874, 71004, 38528, 66130, 27971, 8400,
    26540, 22466, 189715, 1782, 18297, 98925, 41074, 99376, 225147, 105855, 184309, 2654, 82609,
    29768, 232924, 234987, 15533]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63838, 79450, 63757, 170026, 6984, 22246, 167743, 70312, 137410, 44350, 50469, 22329, 50299,
    71004, 227117, 120676, 17736, 41074, 126874, 225591, 22818, 66130, 27971, 917, 98934, 51560,
    26247, 31261, 102055, 22603, 45082, 65165, 183030, 18073, 189210, 52441, 225147, 11285, 52979,
    190318, 169919, 201786, 127175, 122114, 2654, 82609, 236195, 234987, 204788, 101428, 70178]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [27934, 77895, 197474, 44143, 6815, 79450, 22329, 24002, 22349, 95801, 24997, 31308, 77907,
    25115, 167154, 136249, 91503, 107654, 221322, 50469, 70691, 126794, 134049, 115028, 50299,
    188287, 31221, 126874, 63938, 40853, 6951, 59410, 175797, 216256, 129359, 59613, 28082,
    113152, 40620, 8336, 45033, 17929, 114292, 187764, 164190, 223574, 222452, 68130, 129418,
    17736, 90708, 38898, 155761, 84451, 227117, 167292, 119350, 51560, 79934, 197806, 42481, 3275,
    10238, 66232, 185246, 78208, 22818, 43450, 17722, 200868, 1230, 91677, 65962, 189210, 184948,
    114456, 125534, 9737, 209322, 52160, 158550, 74271, 92775, 3828, 149433, 159031, 142216,
    90123, 47635, 155433, 24801, 45602, 65165, 38588, 31994, 69018, 66667, 90923, 60830, 169894,
    60885, 164701, 182250, 19686, 29991, 102710, 138399, 84585, 130293, 96846, 176750, 214434,
    208823, 85063, 127685, 112405, 121621, 11711, 53450, 82609, 213017, 40700, 223810, 122441,
    223609, 207595, 69734, 190676, 13213, 83283, 184213, 223709, 55654, 153178, 32870, 21190,
    116810, 75369, 237900, 156923, 189002, 244896, 43233, 232593, 146126, 94595, 100251, 144476,
    144489, 200512, 6439, 218548, 154984, 37959, 30762, 161979, 239602, 223791, 230999]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [100714, 16821, 68772, 91506, 120522, 163653, 187740, 50415, 167189, 67953, 393, 42322, 44442,
    59136, 41055, 1180, 72899, 59258, 18061, 24557, 528, 68349, 31773, 43393, 26371, 7361, 7965,
    33745, 91717, 65170, 18414, 18297, 195331, 128752, 130263, 3682, 61486, 173042, 201786,
    224404, 31359, 63966, 229789, 25319, 150292, 78030, 157437, 127848, 32156, 113873, 42712,
    61968, 91469, 19441, 137925, 125789, 170557, 212424, 93029, 32344, 43861, 32741, 77990,
    160905, 143707, 244885, 220195]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [169377, 74, 16821, 102048, 163653, 67953, 120522, 255, 137400, 44442, 40977, 183037, 42322,
    59136, 393, 102177, 1180, 68349, 17183, 902, 18061, 528, 7361, 167189, 50625, 78185, 40529,
    45242, 78808, 65170, 158899, 8029, 189798, 26230, 53072, 18214, 175844, 229789, 195331,
    225668, 150292, 78030, 3682, 38928, 127848, 11310, 3425, 82400, 92880, 170766, 91461, 125789,
    224404, 127175, 26965, 228276, 36979, 115101, 98890, 180687, 209123]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30859, 16850, 16821, 63838, 68772, 91506, 44350, 6984, 50415, 44442, 70312, 72899, 40523, 7965,
    124959, 78185, 7361, 68349, 31773, 17010, 128752, 64950, 63852, 18073, 18414, 195331, 66812,
    201786, 127175, 29174, 18214, 41122, 33745, 50855, 31359, 7357, 25319, 157437, 92001, 19724,
    164563, 52103, 149353, 134327, 151525, 9796, 52979, 190318, 3499, 61982, 91469, 125785,
    170557, 31087, 93029, 32344, 32741, 188884, 141324, 135183, 13100, 165489, 83366, 160905,
    103954, 204788, 224850, 101428, 220205, 38344]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [74, 16850, 22278, 91506, 68772, 67953, 101927, 50415, 22452, 40977, 43393, 44251, 393, 102048,
    44442, 22789, 1180, 68349, 40529, 102177, 69403, 124959, 31773, 118274, 158899, 50625, 72810,
    78185, 214733, 128752, 101945, 902, 78800, 65170, 78635, 18073, 18414, 189780, 66812, 17010,
    18214, 8259, 45242, 98158, 136322, 150292, 162326, 92001, 164563, 149353, 19233, 151525,
    32053, 26230, 92880, 54091, 125789, 127175, 32741, 26965, 77990, 165488, 224149, 103954,
    204788, 101428, 222298, 104835, 197724, 126390, 89137, 230356]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [16805, 44100, 16873, 39780, 95793, 44143, 118208, 81, 115028, 136249, 114171, 102048, 22570,
    22789, 255, 221322, 40429, 167154, 25255, 212463, 40234, 196874, 67971, 137400, 40246, 127126,
    120540, 59381, 225591, 167189, 22602, 17183, 393, 31308, 126794, 59503, 89673, 126874, 59331,
    167183, 225613, 158899, 50625, 201947, 50751, 134149, 34051, 188780, 201856, 203945, 22771,
    134121, 69202, 179099, 141258, 40529, 81429, 97551, 179180, 119824, 17358, 34023, 162277,
    114292, 194707, 187372, 189798, 125025, 100414, 65962, 73088, 184728, 45035, 40306, 926,
    59661, 194016, 40620, 17654, 72971, 155761, 97510, 902, 1230, 244913, 167327, 72920, 78808,
    80777, 183037, 31994, 102177, 45145, 98974, 65986, 91625, 43481, 68412, 68422, 31496, 86197,
    8259, 1196, 50887, 22916, 38609, 175844, 60830, 19004, 198075, 160415, 125677, 32232, 114441,
    86782, 35626, 52378, 122393, 109529, 65165, 68840, 18061, 121124, 136569, 151976, 119551,
    2760, 91890, 18529, 221344, 101050, 189929, 2897, 9737, 182250, 92165, 73782, 201896, 99451,
    24640, 101726, 198211, 180818, 138399, 23084, 219209, 92392, 232904, 61623, 96296, 221370,
    101156, 117876, 128804, 3384, 73993, 147709, 125789, 185246, 221420, 24752, 170690, 134813,
    228192, 185049, 31083, 26315, 47635, 88279, 122216, 232868, 97962, 195595, 26965, 141282,
    69385, 4120, 47694, 125090, 149950, 119958, 73301, 180785, 60389, 149306, 147571, 164514,
    102370, 28135, 155343, 51770, 23335, 52160, 19790, 77232, 26106, 174497, 47331, 23471, 117828,
    20121, 115524, 78975, 19320, 20172, 109128, 221402, 109352, 159125, 196892, 109388, 74335,
    200239, 198927, 23537, 61186, 150588, 19481, 24474, 74077, 203928, 10597, 79493, 113061,
    134833, 26356, 88305, 73253, 2719, 38763, 28745, 210726, 92151, 66359, 113391, 113312, 31708,
    73804, 196921, 188573, 19280, 225624, 98299, 107295, 53596, 3788, 3828, 96820, 220815, 79473,
    62063, 79074, 47257, 77990, 185441, 221439, 152177, 54632, 241408, 119242, 103201, 244941,
    241997, 62237, 54789, 169430, 154825, 192711, 203638, 40692, 224045, 163455, 36154, 55185,
    231194, 142950, 13003, 195100, 74734, 190678, 13176, 171203, 206573, 219505, 192805, 221596,
    143025, 210265, 138906, 80104, 223709, 130998, 126191, 36641, 190858, 167513, 222519, 221637,
    139113, 181394, 116548, 202365, 232468, 147426, 209432, 241576, 244958, 79342, 197100, 158051,
    116954, 213745, 217176, 75333, 244974, 244977, 108451, 56573, 180406, 191204, 219724, 14550,
    104238, 161407, 21505, 221756, 208180, 126300, 6165, 75707, 148724, 221804, 229668, 37701,
    244738, 184131, 181914, 212036, 239670, 186713, 136503, 139733, 6589, 57543, 154105, 27657,
    128432, 186789, 218052, 83615, 186828, 63450, 27752, 242292, 160179, 221923, 245005, 133205,
    245010, 111805, 214128, 124291, 234303, 159057, 97387, 37959, 245035, 220730, 197734, 39640,
    245053, 21982, 87284, 209123, 172619, 200071, 230356, 126681, 162180, 159977, 67932, 39758,
    16766, 210710, 134022]
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [6815, 39815, 169377, 77895, 22349, 22329, 25053, 67953, 33971, 16897, 22497, 29370, 24997,
    50299, 16932, 6920, 6971, 44270, 65831, 40853, 17042, 59258, 163653, 40977, 6951, 17272,
    77907, 135858, 184556, 134049, 50469, 189642, 207060, 22481, 84459, 182937, 158434, 45242,
    7649, 50692, 78597, 136062, 42322, 119193, 69018, 528, 65875, 41152, 17722, 38898, 156594,
    43513, 207355, 137793, 17736, 188649, 229789, 51213, 169078, 18891, 43450, 68809, 1093, 87414,
    65170, 119794, 8045, 184639, 17769, 86222, 218676, 164701, 146703, 102710, 77260, 185020,
    114995, 20203, 92854, 52933, 22818, 200868, 91862, 45218, 1180, 72939, 61324, 189210, 119350,
    204018, 200149, 130168, 130263, 79934, 64457, 170349, 109070, 97951, 18625, 179519, 217356,
    73372, 84585, 151757, 51622, 9359, 46773, 222175, 74271, 92775, 160096, 130330, 46298, 31056,
    200250, 82525, 122162, 88256, 65612, 24299, 17694, 225668, 114305, 115340, 173012, 125502,
    35273, 38928, 188328, 194075, 184902, 138542, 174682, 73382, 92580, 61556, 96494, 9905, 46822,
    77286, 46155, 184511, 81845, 42261, 26778, 201786, 84766, 54542, 212424, 65309, 53450, 102657,
    222553, 229826, 197747, 188031, 207595, 135073, 83261, 83283, 158951, 62493, 118061, 36979,
    171571, 161198, 80241, 186309, 117038, 215368, 232592, 153684, 224947, 186601, 245058, 196378,
    139790, 180687, 6625, 166491, 15616, 213918, 197308, 203659, 223407, 166762, 233870, 166913,
    201574, 140187, 179704, 124621, 128734]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 16821, 68771, 258, 59136, 120522, 149837, 64964, 168395, 17308, 188287, 173678, 24115,
    1056, 59911, 68791, 22733, 60033, 7463, 154594, 193632, 98004, 180934, 141121, 184581, 100157,
    115182, 25319, 66693, 78030, 209322, 46629, 147585, 185217, 11513, 53172, 32351, 35670, 80800,
    219344, 199407, 91478]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [68771, 79450, 68980, 44455, 127333, 117529, 101927, 31414, 108760, 44251, 24125, 86342, 50940,
    168395, 98120, 168357, 50433, 68791, 101945, 65937, 76859, 61290, 169341, 189816, 65082,
    59911, 201284, 8968, 17963, 73136, 193632, 2787, 209322, 9771, 46629, 190102, 170574, 24029,
    22732, 79611, 184581, 7463, 18247, 115182, 210799, 173700, 114346, 66693, 125534, 98004,
    125641, 184805, 229805, 245085, 92841, 185217, 137934, 54100, 121037, 192625, 53172, 32351,
    80800, 165488, 230498, 220031, 245095, 76148, 197373, 172638, 91478, 80647]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 16821, 74, 258, 120522, 149855, 64964, 24087, 17304, 38565, 18214, 24115, 18247, 149837,
    44251, 68791, 22733, 210799, 78185, 29419, 501, 8109, 180934, 217189, 113627, 164190, 100157,
    115182, 30960, 29922, 66693, 162326, 78030, 193658, 125534, 209322, 158550, 87726, 53172,
    214765, 176481, 80800, 103962]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [16821, 23980, 68771, 74, 22278, 33536, 258, 67996, 44251, 79450, 24125, 112953, 50940, 84440,
    168357, 22538, 18214, 201284, 8109, 22733, 79611, 45200, 22631, 210799, 206411, 70730, 168416,
    108963, 26909, 78377, 78185, 113152, 189816, 66693, 195479, 172825, 121037, 192625, 32351,
    167480, 165488, 156880, 27848, 38372, 91478]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [22278, 6815, 23980, 169377, 79450, 74, 97475, 33536, 68771, 25053, 16897, 24997, 44455, 64010,
    40275, 98120, 50299, 101927, 68824, 16932, 6920, 184, 124851, 40853, 44251, 67996, 59262,
    6951, 44443, 40977, 24029, 59453, 63869, 68980, 22538, 17272, 22732, 50469, 163653, 90894,
    78597, 50940, 169341, 184556, 167692, 18891, 112953, 207060, 141798, 137734, 22890, 43513,
    201284, 42322, 24125, 134063, 17963, 101945, 1180, 25931, 44527, 189816, 18297, 184639, 51213,
    84440, 2787, 79611, 1093, 69018, 86342, 96031, 72939, 207355, 20203, 202043, 157328, 184691,
    7179, 45218, 45242, 18378, 178341, 229789, 25955, 66693, 125264, 64457, 46629, 174682, 172825,
    96466, 9359, 114995, 47024, 108963, 29850, 190102, 46298, 129006, 86593, 122162, 170574,
    78377, 26983, 68809, 45119, 45010, 1341, 164215, 17694, 79877, 114346, 119350, 45653, 141867,
    60915, 79934, 101986, 141933, 195479, 184902, 18625, 149262, 92356, 114374, 73382, 92580,
    77260, 222175, 87812, 81845, 42261, 168065, 54100, 185397, 121037, 192625, 52357, 209579,
    53385, 32351, 125410, 54608, 204156, 109825, 223640, 135073, 165407, 135149, 167480, 165488,
    156880, 186309, 230045, 224843, 235085, 210479, 230925, 208382, 15616, 49537, 230989, 37856,
    83855, 126559, 76383, 198188, 230992, 27846, 230350, 179704, 124621, 231053, 91478, 136532]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [22266, 67953, 39815, 22386, 108760, 65831, 77907, 77895, 65012, 22349, 44925, 50433, 84459,
    86222, 198754, 61290, 126820, 35654, 24299, 17722, 17736, 91855, 204018, 218676, 170349,
    109070, 71658, 229826, 147071, 20666, 117038, 180687, 6625, 245095]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22258, 67953, 22386, 77907, 65012, 44925, 17420, 176249, 128748, 50433, 18601, 198754, 29385,
    68784, 24318, 45200, 34501, 126820, 51226, 35837, 35654, 93398, 22682, 17736, 91855, 187721,
    80728, 29784, 218676, 154687, 70757, 109070, 145552, 71658, 10676, 67086, 71352, 150603,
    114957, 219919, 180687, 230280, 187275]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22329, 67953, 22386, 97895, 22349, 24108, 77907, 45200, 34501, 17722, 24318, 118674, 126820,
    189780, 8109, 109070, 160096, 26909, 88256, 17736, 91862, 91855, 91410, 170349, 195041,
    140390, 71352]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [22258, 22329, 22386, 97895, 24054, 17420, 176249, 95822, 68784, 18601, 29385, 24318, 45200,
    189780, 17768, 51226, 120890, 217320, 145552, 106073, 93398, 194258, 167776, 59790, 91855,
    118674, 187721, 126820, 154683, 182395, 26909, 195041, 10676, 112586, 71352, 27028, 109965,
    218069, 80608, 187275]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [22278, 6815, 79450, 39815, 77895, 197474, 22349, 74, 22329, 25053, 67953, 6920, 50299, 187315,
    29370, 101927, 149837, 63822, 258, 40977, 135858, 44251, 40853, 97488, 77907, 6951, 16913,
    158434, 22538, 134049, 188287, 189642, 107025, 201284, 22631, 182937, 72810, 222452, 22900,
    41160, 24125, 17664, 168416, 8109, 18214, 113152, 7870, 70730, 119794, 69018, 45200, 1180,
    128789, 69403, 78185, 189816, 119350, 162326, 79934, 208796, 185020, 42261, 108963, 26230,
    169078, 78208, 45602, 22818, 43450, 200868, 91862, 22754, 18073, 29922, 218676, 125534,
    179858, 158550, 217356, 69472, 151757, 86684, 114995, 74271, 92775, 245085, 160096, 169535,
    102571, 26909, 217189, 68809, 17722, 30930, 7624, 38898, 2690, 147630, 117743, 125486, 121847,
    107261, 35299, 213091, 180934, 18625, 87726, 19273, 222175, 184511, 226593, 54481, 130330,
    207430, 68182, 127175, 60594, 112405, 82525, 32353, 82609, 134899, 219263, 62180, 217533,
    245112, 4436, 207595, 228277, 69734, 130773, 165488, 165532, 118051, 245127, 185994, 103954,
    5343, 23743, 235085, 245149, 111434, 215368, 146126, 94595, 189369, 161710, 139776, 76033,
    166491, 141609, 213918, 245154, 97762, 148974, 27848, 141741, 222035, 76658]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [16821, 24002, 169377, 64964, 16897, 24997, 17042, 65831, 184556, 17010, 50469, 119193, 59258,
    16932, 22733, 17736, 160021, 112953, 68791, 188649, 115182, 78597, 207060, 22497, 227117, 501,
    38565, 50876, 45242, 65170, 29419, 17769, 86222, 71476, 10238, 164190, 30960, 72939, 18297,
    225668, 115340, 68464, 38928, 184902, 174682, 92580, 61556, 46773, 9905, 77286, 92854, 176481,
    122153, 11711, 88256, 222553, 229826, 158951, 224843, 232592, 203659]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22386, 169377, 33536, 22698, 17042, 16897, 17272, 25143, 22497, 24997, 22733, 59258, 17010,
    16932, 97895, 17736, 25931, 42322, 188649, 112957, 125081, 207060, 38489, 168357, 18891,
    78597, 101945, 1093, 45242, 7649, 86342, 229789, 72939, 189780, 193658, 174682, 179519, 51622,
    122162, 88256, 164215, 141798, 18297, 184639, 115340, 130168, 68464, 184902, 64457, 77260,
    9913, 87812, 81845, 52933, 217420, 192625, 54542, 195041, 122157, 125841, 78377, 65612,
    102657, 74401, 217883, 230989, 221203]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [24002, 28378, 27934, 22698, 33536, 24997, 91503, 25143, 17152, 50469, 70691, 168357, 22733,
    64964, 17010, 22481, 17736, 112957, 38565, 160021, 84451, 162927, 38489, 45082, 17497, 227117,
    29419, 501, 28082, 189780, 7965, 27971, 50868, 45242, 115182, 91677, 86342, 128752, 51704,
    44442, 113627, 164190, 112342, 65170, 71389, 29947, 159781, 92001, 108929, 68464, 60458,
    197806, 151525, 61556, 10238, 54542, 176481, 195041, 122153, 11711, 93427, 134866, 115950,
    12315, 182520, 219344, 235605, 226384, 218548, 124177, 30762, 140128]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [97475, 28378, 169377, 44118, 33536, 22698, 76860, 16998, 25143, 59180, 17010, 25931, 33603,
    101945, 162927, 112957, 78597, 227117, 38489, 44442, 189780, 95822, 17336, 91677, 86342,
    72939, 51704, 122162, 11711, 28074, 164190, 24318, 1093, 91855, 164215, 187721, 184639,
    125183, 71389, 29947, 125199, 119208, 100800, 92001, 64457, 151525, 87803, 80003, 9366, 9913,
    87814, 217420, 106792, 195041, 64560, 122157, 78377, 101863, 102657, 219344, 217881, 223180,
    189678, 219976, 238055, 218549, 230989, 30762, 140128, 210682]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [22278, 6815, 169377, 79450, 28378, 22386, 97475, 74, 33536, 22329, 25053, 67996, 95822, 40275,
    184, 44251, 22698, 25143, 101927, 6951, 167776, 29385, 33603, 38489, 124851, 22538, 106,
    107025, 16913, 167692, 101945, 222452, 169341, 22900, 201284, 97895, 112957, 28083, 125081,
    119794, 184639, 44443, 18891, 17963, 25931, 162919, 28473, 78597, 187721, 168416, 18214,
    17722, 24125, 45200, 7649, 84636, 69018, 141798, 189816, 210078, 72939, 189780, 65904, 86176,
    1093, 18236, 91862, 113152, 96031, 119350, 64457, 194258, 164901, 147855, 78208, 28074, 24318,
    91855, 86342, 44527, 137734, 120890, 115351, 119208, 154683, 217320, 217356, 73372, 69472,
    77260, 29805, 30994, 52633, 192551, 241511, 106073, 217420, 54091, 102575, 26909, 195041,
    122157, 32351, 125841, 2613, 78377, 3662, 26983, 213083, 71352, 7624, 7179, 164215, 7208,
    129517, 29947, 162326, 120935, 42565, 23291, 10855, 52001, 174578, 141867, 2145, 151757,
    114374, 73382, 80003, 222175, 9913, 90764, 87812, 114995, 42261, 108963, 175310, 182326,
    202041, 54100, 127175, 121037, 192625, 52357, 106792, 230852, 212424, 64560, 78502, 10676,
    65309, 115806, 74401, 54608, 27028, 229478, 227460, 204156, 235846, 69734, 130773, 109965,
    217648, 217670, 122685, 5055, 47888, 69931, 103954, 156880, 217883, 178793, 230925, 57347,
    208384, 65697, 219976, 37786, 218549, 49312, 218069, 49539, 240784, 230989, 126559, 124243,
    76383, 230281, 220744, 230350, 210682, 179704, 187275, 59016]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [68771, 23980, 59453, 17272, 22349, 6920, 59258, 16897, 68824, 67953, 16932, 50299, 77907,
    24108, 40977, 1180, 134049, 68980, 50940, 207060, 45242, 182937, 79611, 174682, 9359, 160096,
    122162, 170574, 24997, 158434, 22732, 68809, 188649, 18378, 60314, 115340, 79934, 195479,
    112405, 47233, 135073, 189678, 208382, 91478, 226289]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22258, 68771, 23980, 25036, 42313, 17272, 59453, 59258, 78202, 24054, 76860, 16897, 31197,
    59180, 98120, 40977, 68824, 1180, 50940, 184556, 68980, 44455, 68784, 178341, 51226, 18601,
    25075, 118460, 93398, 122162, 24997, 22732, 59790, 79611, 68809, 45242, 18378, 126820, 201328,
    220596, 96466, 112586, 189678, 208382]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [44118, 197474, 42313, 28898, 76860, 40414, 44455, 59180, 78202, 16998, 40977, 22349, 77907,
    17224, 78185, 29632, 1180, 22986, 158434, 149855, 43450, 38721, 60314, 78635, 91582, 208796,
    9359, 120489, 64975, 25075, 119198, 68809, 118274, 91677, 1811, 179858, 61037, 87803, 9366,
    206871, 20241, 112405, 93398, 122162, 11711, 112586, 219344, 162458, 33315, 124267, 140128]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [22258, 68771, 44118, 23980, 25036, 197474, 42313, 28898, 76860, 24054, 40414, 31197, 59180,
    78202, 24997, 44455, 98120, 120489, 68784, 178341, 158434, 68980, 17224, 60314, 78635, 126820,
    84536, 22682, 59790, 79611, 136057, 229789, 22986, 1811, 183255, 220596, 10177, 112405, 93398,
    86028, 148281, 195016, 33315]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [27934, 77895, 30859, 24002, 118208, 68772, 16850, 72354, 197474, 22481, 31773, 115028, 126874,
    70691, 50415, 31903, 70312, 167743, 179027, 70996, 59431, 63869, 78322, 17010, 225591, 22603,
    135883, 29368, 59353, 50449, 27963, 63938, 164190, 7965, 84459, 100414, 124959, 29419, 84349,
    172750, 183219, 22916, 18314, 45008, 66130, 78635, 118674, 45033, 1230, 163670, 44566, 7280,
    34150, 176592, 84353, 227378, 164033, 158899, 222452, 156577, 34563, 50692, 100383, 84325,
    68345, 115155, 113190, 8336, 34398, 17447, 28101, 115050, 27971, 134104, 91761, 73088, 81651,
    17640, 117561, 24164, 167267, 98925, 187764, 50868, 216256, 176614, 170125, 86078, 40612,
    238974, 24513, 18073, 69053, 29665, 167292, 77188, 71417, 162349, 2821, 184948, 114456,
    189210, 10854, 8819, 168833, 147643, 219164, 66812, 198745, 45490, 96429, 46031, 151525, 8956,
    223598, 206475, 69413, 73301, 2760, 66712, 184495, 182250, 32418, 194075, 164563, 149353,
    134327, 26547, 98257, 46656, 86267, 102710, 184791, 32053, 180482, 225624, 68397, 155499,
    155891, 26247, 9526, 85025, 216281, 175973, 210805, 106026, 10609, 32704, 121724, 103020,
    184463, 81665, 91435, 118777, 184469, 198797, 64231, 146546, 8868, 73328, 197806, 80865,
    218377, 61037, 34782, 78706, 18625, 35023, 137896, 151156, 114410, 81061, 46178, 86703, 89931,
    20233, 11285, 164613, 86571, 54454, 113650, 52979, 164998, 209598, 180011, 52326, 169039,
    122058, 41546, 217472, 112533, 10480, 35156, 175958, 61186, 152095, 134813, 35654, 107602,
    65269, 10574, 26309, 79493, 121644, 42116, 47639, 120385, 2719, 90923, 193086, 60374, 61496,
    219141, 108038, 9334, 107295, 29805, 101107, 26150, 53685, 26649, 79007, 32520, 115415, 80991,
    71489, 195521, 35471, 82343, 142387, 11225, 183020, 160417, 11236, 47024, 93272, 109128,
    20241, 115563, 127640, 26221, 167381, 115733, 193266, 35081, 125785, 121052, 113665, 74077,
    88246, 32344, 93427, 46318, 155433, 212934, 20460, 82609, 47257, 213017, 79901, 219189, 86684,
    142368, 172954, 204079, 152058, 101225, 130293, 35065, 163415, 168726, 173137, 109444, 122153,
    34930, 11774, 74164, 32741, 101863, 121698, 103102, 134876, 185441, 12128, 234882, 200741,
    204099, 54686, 74466, 245177, 219263, 62180, 245194, 77528, 109647, 192685, 109685, 219283,
    202100, 116043, 35951, 245212, 71802, 244194, 88478, 202139, 210946, 27096, 140568, 245223,
    90216, 165356, 115059, 245237, 155528, 169619, 83158, 245257, 236759, 135183, 13100, 142980,
    127227, 245278, 219471, 219478, 203875, 245291, 103629, 36605, 110269, 219573, 222468, 222823,
    195874, 157813, 122811, 244868, 219606, 5001, 237742, 47732, 131106, 139078, 143252, 216364,
    245310, 20924, 209411, 226436, 47870, 245319, 114745, 13863, 131205, 209436, 145924, 217819,
    158648, 143356, 131221, 218805, 114767, 159271, 231464, 224509, 181472, 5211, 193383, 114789,
    171415, 219670, 75174, 5252, 207833, 106164, 171499, 158733, 201427, 67373, 103912, 219692,
    169704, 161005, 183401, 163536, 245338, 171537, 234987, 43159, 94006, 131571, 245346, 199369,
    169757, 169994, 37155, 75277, 56482, 219701, 139339, 56499, 116954, 212580, 32954, 104132,
    126284, 128196, 131772, 204788, 155569, 223150, 173821, 222369, 212626, 104250, 161421,
    131871, 104305, 80404, 245368, 245384, 131999, 104372, 245405, 245422, 107488, 14860, 245149,
    150330, 219849, 101428, 37449, 43210, 49091, 166303, 39492, 43233, 146126, 245428, 180427,
    166329, 181732, 245447, 118404, 63239, 167614, 169244, 223249, 153801]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [161687, 140879, 40359, 156110, 173447, 219936, 212013, 172120, 40728, 212057, 57543, 218548,
    105070, 108665, 163268, 27675, 245464, 220090, 105093, 63399, 218052, 245485, 220108, 188190,
    205219, 67744, 76112, 101512, 242292, 188709, 101546, 133205, 245154, 245490, 166566, 87139,
    133285, 159350, 238583, 245517, 223339, 57967, 220170, 182857, 144914, 150418, 76247, 83801,
    57996, 15923, 239633, 174910, 230986, 137377, 223387, 23867, 199929, 197379, 220189, 89137,
    128516, 16250, 146302, 218224, 105564, 215727, 235703, 41881, 224291, 161979, 178208, 169885,
    21967, 230999, 245523, 245547, 220205, 21982, 85540, 162048, 202907, 156303, 201581]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 16801, 63757, 59117, 22246, 63838, 39815, 39776, 188287, 22349, 6984, 170026, 167694,
    102055, 97488, 192217, 258, 137410, 6971, 64964, 91503, 22717, 22497, 22419, 44350, 91506,
    65831, 25074, 64950, 212463, 40523, 118307, 40248, 169959, 63852, 173678, 68791, 41055,
    182995, 113152, 501, 137398, 98934, 25148, 65000, 7087, 245565, 127429, 8028, 41074, 7357,
    68020, 32005, 120676, 31261, 192270, 78752, 51405, 76893, 44251, 119193, 72899, 108836, 18020,
    188651, 31359, 917, 86168, 18414, 162938, 70987, 41160, 157437, 70610, 17722, 164017, 64120,
    84600, 50855, 96229, 18006, 30909, 97988, 79934, 106724, 3320, 113627, 29174, 183030, 68809,
    68840, 38588, 33745, 72920, 87414, 90708, 98160, 30960, 91677, 118707, 107233, 51558, 19096,
    53497, 170236, 46590, 108623, 84694, 74271, 68173, 159031, 224162, 125724, 96871, 92953,
    129006, 170557, 114441, 35626, 109505, 217054, 66637, 195595, 188884, 29768, 41122, 84503,
    7980, 34543, 45100, 137810, 25637, 1409, 223882, 78397, 125183, 109215, 9110, 164512, 160362,
    212128, 170312, 60915, 225147, 174013, 222659, 19724, 106557, 140439, 45962, 3275, 53820,
    184309, 120088, 28983, 164974, 3384, 147709, 61780, 10317, 20305, 127685, 115744, 90121,
    122114, 82531, 3556, 82110, 130129, 162371, 65612, 223709, 24878, 239367, 106146, 93764,
    93779, 228405, 56157, 168870, 110816, 143798, 143968, 37298, 245573, 6164, 229362, 208230,
    197214, 63168, 186544, 193992, 139596, 195011, 236493, 240781, 70178, 6777, 97381, 196713,
    89268, 239612]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [79450, 29131, 63800, 25045, 67953, 220, 100714, 22216, 360, 95838, 65814, 141097, 178295, 745,
    124842, 6920, 135858, 22466, 23155, 26371, 1782, 100172, 120791, 63966, 114, 45082, 45602,
    96013, 7463, 112342, 59661, 175263, 18996, 138095, 97951, 137925, 228192, 46335, 216348,
    88307, 160905, 215360, 219890, 219933, 211999, 15533]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [79450, 22329, 25045, 100714, 107654, 360, 50469, 31221, 141099, 227117, 50299, 59613, 745,
    29556, 6920, 135858, 183703, 40853, 151800, 175263, 17664, 8378, 151757, 50322, 45082, 18214,
    50556, 91862, 59661, 17559, 52441, 42456, 180934, 219093, 97951, 201306, 42481, 96846, 200133,
    169919, 87982, 167888, 137925, 127175, 214761, 109529, 160905, 21535, 215360, 100251, 219933,
    233758, 141595, 132972, 245593]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [29131, 63800, 100714, 22413, 95838, 85832, 227117, 7268, 17649, 141097, 33626, 22466, 183703,
    33708, 120791, 223569, 65894, 42359, 23155, 1782, 59613, 63966, 64159, 43532, 198203, 145710,
    121655, 45082, 96013, 7471, 112342, 979, 96054, 1872, 214795, 1744, 188673, 138095, 176479,
    87982, 137925, 176300, 99534, 86799, 46335, 29013, 216348, 18860, 145529, 93086, 88307,
    239380, 160905, 43116, 191123, 219933, 38088]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [79450, 40415, 25045, 31414, 59503, 31221, 141099, 22413, 227117, 127127, 33708, 17649, 50299,
    33626, 59613, 136249, 95838, 223569, 65894, 7940, 85832, 120835, 118274, 173980, 120791,
    65843, 8188, 51041, 121655, 45082, 96013, 24153, 112342, 59691, 96054, 22754, 151800, 60777,
    29947, 214795, 200133, 170757, 87982, 127175, 86799, 46335, 93086, 170714, 239380, 215360,
    153784, 239753, 43368, 111996]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [70303, 28378, 79450, 39815, 22349, 91503, 77907, 170026, 50299, 97488, 33964, 167692, 149837,
    22717, 59503, 40248, 158434, 188287, 6951, 25074, 78666, 120322, 63913, 64950, 40523, 89673,
    22795, 189685, 44350, 44199, 6971, 17152, 322, 44474, 136249, 76893, 227117, 501, 160021,
    182937, 187756, 59613, 44442, 258, 149855, 30960, 113152, 63852, 18214, 78185, 68020, 72889,
    38588, 119824, 117571, 45602, 50625, 685, 214733, 34477, 187328, 17215, 45082, 164017, 1196,
    87438, 17929, 97931, 120835, 64288, 8188, 179965, 118274, 30930, 68840, 22754, 31975, 108836,
    162930, 41160, 84447, 30909, 129418, 8109, 128752, 96281, 201896, 68791, 68809, 17722, 31994,
    84600, 1409, 78397, 71379, 29947, 51704, 137577, 200209, 51334, 34543, 141823, 50556, 91677,
    18006, 201284, 2690, 42558, 19096, 9737, 108929, 9204, 188673, 19724, 46590, 140439, 168037,
    19233, 84585, 218612, 212491, 125724, 20307, 82496, 200868, 87414, 117729, 119977, 60830,
    180849, 127776, 91900, 66727, 92001, 10905, 60915, 64424, 222659, 65116, 155150, 98948,
    121423, 151757, 61556, 182404, 175604, 188860, 89959, 3118, 11123, 176866, 147694, 42481,
    159031, 61780, 10317, 200133, 24436, 30145, 61982, 127685, 128861, 176481, 134630, 93054,
    165103, 52388, 31586, 100157, 117695, 184941, 125183, 173013, 64218, 66308, 42456, 155390,
    125534, 164533, 180934, 91913, 192549, 47371, 52640, 79648, 120053, 200954, 150053, 159585,
    130042, 96632, 47570, 195415, 46229, 214605, 2438, 175310, 73993, 46298, 96846, 118727, 96871,
    169919, 87982, 129006, 88203, 127175, 82470, 60609, 35626, 70456, 18790, 112567, 77107, 11711,
    82110, 32367, 97962, 24801, 84779, 82136, 119937, 103128, 54719, 182520, 199007, 150392,
    183844, 210934, 214480, 245614, 157679, 181231, 242905, 231382, 230440, 177207, 116302,
    217600, 71940, 55381, 245629, 207250, 128117, 165532, 184213, 83366, 211052, 220924, 223699,
    245637, 114777, 239294, 213115, 80190, 245658, 143439, 236195, 93779, 32870, 225127, 222976,
    143798, 93968, 123051, 5738, 226384, 104279, 227319, 111237, 230073, 229098, 14784, 245664,
    80494, 57076, 68522, 245686, 230183, 230615, 153784, 239753, 184376, 139596, 186625, 237992,
    195011, 236493, 154105, 218984, 211093, 141595, 124161, 6739, 6758, 49388, 87118, 197677,
    245711, 162668, 241812, 221184, 226157, 173522, 43368, 124372, 245593, 245723, 218256, 245736,
    141059, 200041, 201557, 22023, 189514, 63704, 187196]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [16, 16801, 59117, 63757, 25045, 6815, 63838, 22329, 141099, 22497, 91506, 137398, 25115, 64964,
    6984, 50469, 6920, 25255, 184556, 107654, 212463, 65831, 31221, 7087, 175263, 31261, 137410,
    40529, 7357, 182995, 117584, 194707, 40853, 188884, 134049, 29174, 192270, 64120, 90708,
    38898, 114292, 105838, 157437, 135858, 173678, 22818, 119193, 31359, 91862, 59661, 137827,
    137810, 18414, 128789, 9065, 164514, 160362, 174013, 106557, 108623, 201306, 185336, 53820,
    214434, 225293, 31087, 130129, 109505, 66637, 109529, 29768, 160905, 207890, 110816, 162838,
    156923, 195278, 181893, 15546, 196713]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 16805, 59117, 97475, 25045, 6815, 74, 44143, 63838, 22278, 22329, 64964, 141099, 6920,
    101927, 91506, 25255, 167164, 107654, 184556, 7083, 40853, 44251, 22452, 210086, 39780, 31221,
    221322, 22536, 40529, 7908, 128789, 31261, 134049, 212463, 69403, 155761, 17183, 78208, 59691,
    43905, 17664, 114292, 38489, 135858, 173678, 65165, 22818, 119193, 91862, 102177, 78800,
    162326, 140419, 164921, 73804, 108619, 184773, 185336, 225293, 107839, 52378, 29013, 109529,
    13213, 177287, 232923, 110301, 237142, 114081, 186606, 100105, 181914]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 16801, 59117, 40415, 63757, 25045, 63838, 141099, 91506, 22497, 64964, 127362, 6984, 22413,
    127119, 167164, 207329, 137398, 31414, 31221, 7087, 117584, 31261, 70610, 169959, 33626,
    120791, 151800, 17649, 70987, 65000, 44251, 137410, 173980, 25469, 7357, 100396, 51041,
    173678, 41055, 29174, 7940, 109215, 108619, 184773, 122114, 18860, 188884, 119193, 84503,
    192270, 64120, 31359, 917, 59691, 137837, 137810, 69395, 18414, 182995, 9065, 164512, 214795,
    225147, 174013, 151989, 41476, 234862, 170757, 159827, 115744, 31087, 86799, 121655, 109505,
    71350, 181354, 36495, 24878, 110816, 239945, 196713, 89268]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [16801, 40415, 97475, 33536, 63757, 74, 63838, 6815, 22329, 44143, 31261, 22278, 44455, 31187,
    22452, 184558, 141099, 127362, 44251, 50432, 65000, 95822, 112936, 39776, 137398, 25469,
    64329, 210086, 70618, 28898, 167164, 173980, 41144, 59691, 22536, 40331, 78800, 29628, 84650,
    45765, 92343, 38489, 107678, 69403, 529, 182995, 7940, 112855, 225147, 86329, 115505, 174497,
    32490, 183330, 107813, 173154, 170757, 78208, 18020, 69018, 38898, 137837, 162326, 9065,
    164514, 107242, 164921, 182383, 73804, 19182, 19899, 102522, 60548, 77281, 41476, 54481,
    61171, 31087, 127923, 71352, 54608, 225827, 13219, 236791, 36510, 79189, 138906, 232923,
    239945, 208155, 100105, 184131, 181914, 145073]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16801, 167724, 22216, 63757, 63838, 22246, 39776, 6984, 170026, 141099, 22349, 17247, 50432,
    192215, 258, 127127, 360, 169959, 173678, 65000, 17152, 95838, 22413, 25074, 40776, 40869,
    137398, 64950, 25148, 33626, 68791, 85832, 41055, 227117, 118307, 39883, 99324, 137734, 25524,
    182995, 59613, 187372, 108590, 51464, 44251, 28473, 33708, 78616, 97931, 31261, 38528, 164017,
    50640, 102110, 65894, 32005, 24087, 40523, 38588, 192270, 84600, 120791, 86168, 22631, 7357,
    50839, 31804, 84514, 78752, 41074, 149837, 18020, 84503, 917, 30960, 96054, 225613, 183703,
    69038, 68020, 8188, 51041, 34543, 72920, 7940, 97996, 198894, 70618, 120835, 118274, 173980,
    41142, 50855, 168803, 59691, 31975, 108836, 957, 33740, 174013, 222659, 92339, 100449, 147709,
    125724, 10317, 61899, 45082, 18178, 33745, 100153, 50556, 188651, 24153, 31357, 96409, 137820,
    91677, 163925, 78397, 23292, 225147, 52090, 170236, 84694, 115505, 92604, 61621, 172934,
    182404, 185371, 175310, 47140, 174067, 196952, 87923, 26816, 224162, 96871, 67025, 61982,
    87982, 114441, 145710, 180761, 183030, 17722, 31994, 141819, 90708, 137837, 1409, 223882,
    121137, 125183, 182362, 180849, 164512, 170312, 52023, 142099, 68617, 174643, 106626, 180947,
    45962, 19790, 164591, 121930, 145660, 184824, 53572, 61552, 102522, 114399, 154715, 211262,
    164747, 10996, 81834, 142167, 82266, 98349, 3275, 106051, 184309, 28983, 68173, 234862, 20307,
    209886, 98828, 159827, 115744, 126924, 185403, 82470, 112555, 10455, 86773, 82496, 176300,
    219240, 236366, 152246, 122520, 4679, 231382, 229302, 20590, 27206, 100325, 212149, 236443,
    239380, 93764, 108352, 236459, 168870, 42997, 143798, 227062, 181593, 223040, 206626, 111237,
    245750, 245774, 216641, 177851, 6164, 75701, 75805, 166336, 166372, 68522, 63168, 157067,
    192973, 186606, 153784, 239745, 181914, 132828, 236493, 141723, 235192, 16038, 79559, 234301,
    236310, 97381, 245784, 223741, 16258, 50009, 239790]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 29131, 39815, 63800, 40977, 105875, 6971, 22717, 22497, 29349, 22466, 65942, 156711, 29873,
    76893, 180707, 7087, 61771, 23155, 96013, 96229, 18006, 18414, 198203, 25637, 53497, 79934,
    108623, 106724, 3320, 159031, 26301, 129006, 29174, 65314, 72899, 60777, 77178, 107233,
    125286, 61780, 35626, 99534, 152501, 245629, 106146, 93779, 110773, 143968, 211568, 191123,
    89268]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [70303, 28378, 39815, 31414, 188287, 97488, 59503, 16949, 40248, 22497, 65942, 182937, 87438,
    136249, 18214, 214733, 201284, 33964, 44442, 7087, 25469, 156711, 198203, 108619, 63913,
    76893, 180707, 45602, 18414, 187756, 41189, 1872, 45667, 108929, 159031, 200133, 170757,
    127175, 127119, 29174, 7471, 65843, 18006, 22754, 60777, 119977, 29947, 81717, 9110, 60915,
    79934, 155150, 184773, 98948, 47371, 106769, 159823, 188850, 214605, 3320, 107804, 61780,
    200209, 90121, 106458, 129006, 35626, 205818, 245629, 93779, 186147, 143968, 227319, 230073,
    211702, 245664, 111996, 196713, 89268]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 100714, 38559, 63800, 6868, 105875, 16949, 168927, 29349, 65942, 156711, 214733, 29881,
    44442, 180707, 7087, 25469, 233214, 198203, 127119, 76893, 221325, 96013, 65843, 45135, 96229,
    45667, 182383, 108619, 3898, 61771, 200209, 35608, 91503, 86153, 7471, 7485, 50752, 60777,
    81717, 29959, 175294, 107233, 125286, 8541, 184773, 42483, 3321, 107804, 26301, 90121, 82531,
    99534, 152468, 152501, 93779, 32870, 143982, 211568, 132542, 184374, 70087, 111996, 196713]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [70289, 28378, 25036, 100714, 79685, 31414, 127362, 97488, 59503, 17216, 63800, 16949, 182937,
    179944, 87438, 80830, 6868, 156711, 214733, 201284, 136249, 167182, 44442, 180707, 65942,
    25469, 198203, 76893, 221325, 7485, 18006, 163291, 41189, 1872, 64424, 125286, 8541, 102737,
    127119, 38704, 7471, 41005, 86231, 60777, 81717, 9110, 175294, 1642, 182383, 155150, 184773,
    173772, 66852, 47371, 106769, 32490, 159823, 3898, 107804, 61771, 29881, 200209, 26301, 99534,
    152191, 205818, 152468, 152501, 107877, 75451, 48833, 184376, 70087, 111996]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [16801, 167724, 63757, 28378, 79450, 63800, 63838, 25036, 39776, 170026, 50432, 31414, 360,
    29470, 65000, 169959, 141099, 158434, 6868, 97488, 127362, 40869, 33964, 44251, 33626, 38514,
    192215, 31261, 137398, 44350, 16949, 135858, 22413, 136249, 127119, 29628, 149855, 44364,
    227117, 51462, 97931, 182937, 28473, 59514, 113152, 164243, 108590, 201284, 68791, 34028,
    87438, 76893, 38589, 50625, 685, 182995, 59613, 17216, 44442, 85832, 18020, 17497, 31804,
    78616, 180745, 63913, 30930, 173980, 59691, 214733, 51041, 70618, 149837, 118274, 41144,
    192270, 84600, 24153, 164137, 25469, 163925, 69038, 210086, 22536, 120789, 168803, 18006,
    78397, 33741, 92343, 188850, 173154, 170757, 31994, 50556, 31359, 108779, 137837, 91677,
    22754, 180849, 81717, 51704, 66727, 225147, 64424, 182383, 121002, 96281, 138107, 86329,
    84694, 155150, 184773, 98948, 115505, 102522, 114399, 100449, 66852, 106769, 32490, 164747,
    87923, 201355, 107813, 10317, 115744, 134630, 45082, 40331, 33745, 141823, 41017, 1409,
    117695, 41095, 8484, 29947, 42558, 182362, 127776, 9065, 9110, 164512, 173013, 188673, 19724,
    19790, 134673, 101724, 173772, 25807, 19266, 19899, 60548, 23471, 61621, 77281, 47371, 10996,
    106051, 200964, 174067, 136925, 82391, 190109, 130049, 234862, 183330, 96871, 200133, 61899,
    67025, 165045, 98828, 200209, 87982, 82470, 108680, 32321, 10497, 114441, 24462, 31087,
    176481, 175991, 152191, 103120, 205818, 54719, 182522, 199007, 152468, 27206, 245793, 169644,
    207250, 128117, 79189, 131146, 143284, 217807, 235986, 239403, 108387, 169733, 181580, 104291,
    230073, 245774, 208155, 56756, 62971, 245664, 68522, 63168, 153756, 157061, 181763, 239753,
    184376, 245812, 233718, 176099, 228712, 205247, 124217, 98706, 245824, 124372, 111996, 50001,
    208557, 16420, 192007, 245854]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [70303, 6984, 91506, 22717, 22497, 64964, 40248, 7083, 64329, 17247, 40776, 24087, 188287, 258,
    207329, 25075, 68840, 68020, 64443, 31187, 59503, 89673, 41055, 164017, 72920, 50855, 96054,
    7357, 41152, 97996, 182404, 159031, 18214, 41122, 84503, 34543, 96409, 30960, 31975, 174013,
    222659, 121930, 184824, 61556, 92604, 172934, 196952, 176750, 20307, 61982, 129006, 86773,
    128861, 231382, 71940, 184213, 93764, 93779, 236459, 186147, 32870, 111237, 200463, 236493,
    141723, 235192, 245870, 79559]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [40, 70303, 74, 33536, 44118, 17140, 22278, 6815, 44455, 16966, 486, 22717, 65131, 97475, 38489,
    64329, 184558, 89673, 7485, 28400, 31187, 38704, 96054, 45765, 73804, 53566, 159031, 169535,
    173171, 44822, 771, 107242, 150498, 174497, 93779, 210354, 165801, 111237, 200463, 230183,
    230615, 245870]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [40, 70303, 68, 33536, 22216, 6984, 16966, 25148, 486, 65131, 64329, 17247, 24087, 40776, 44961,
    7485, 163291, 68020, 50839, 30894, 89673, 221325, 41055, 50855, 96054, 7357, 84514, 118461,
    97996, 8541, 53566, 182404, 82444, 61982, 25524, 38704, 8432, 34543, 41005, 72920, 175294,
    45765, 170236, 164583, 121930, 86453, 172934, 102737, 196952, 236459, 111237, 48833]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [40, 68, 23980, 22216, 33536, 44118, 22278, 6815, 16966, 17247, 486, 30894, 17140, 38489,
    184558, 163291, 64329, 38704, 71016, 107931, 175256, 65131, 28400, 41055, 96054, 28661,
    107242, 8541, 53566, 17118, 25524, 8432, 44822, 167807, 65862, 84514, 771, 19038, 175294,
    45765, 172934, 165680, 93779, 165749, 210354, 165801, 111239, 48833, 230183, 235192, 245870]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [22278, 6815, 39780, 33536, 74, 97475, 187306, 79450, 28378, 38489, 22789, 158434, 97488, 25143,
    44251, 59383, 59180, 44455, 127119, 17216, 17291, 59353, 40234, 44442, 149855, 25075, 40275,
    167164, 63869, 40869, 17251, 22538, 101945, 18214, 18006, 69403, 162927, 158899, 44566, 28473,
    40331, 22916, 45008, 1186, 27971, 60314, 39866, 24125, 91862, 7534, 95866, 44549, 106532,
    33582, 172750, 203124, 17365, 661, 113152, 29419, 59691, 112957, 43905, 201856, 22775, 124990,
    42427, 176614, 22900, 125055, 44690, 44705, 78635, 24164, 233205, 44732, 108779, 136057,
    168416, 59725, 8188, 97931, 73088, 78800, 120665, 201284, 34398, 68422, 210086, 41152, 7237,
    91677, 189816, 64329, 117605, 217312, 102301, 169493, 86329, 217356, 69472, 66675, 84648,
    51704, 33741, 66727, 129849, 107242, 8819, 51542, 92001, 19096, 179858, 53566, 184773, 206475,
    2690, 108906, 40003, 125183, 71389, 29947, 149323, 42565, 65220, 207379, 125486, 169562,
    108929, 106655, 73804, 194753, 8881, 52503, 46044, 9359, 19307, 86629, 60574, 217388, 64531,
    97689, 108189, 29013, 97954, 47233, 211329, 32756, 117695, 162326, 203748, 149306, 127776,
    81717, 60862, 73757, 52441, 200170, 140412, 98231, 60885, 112855, 61496, 64424, 140419,
    141933, 120965, 99233, 96281, 87803, 73422, 164723, 9982, 189606, 188850, 78975, 46178,
    102551, 64243, 20241, 214605, 169507, 200913, 10218, 39070, 19376, 30145, 41506, 122058,
    102575, 47217, 10676, 190228, 2606, 157498, 209296, 10785, 185274, 77462, 176926, 69385,
    26983, 126928, 71352, 122241, 88305, 121724, 42558, 77153, 81182, 32437, 213091, 150934,
    24407, 19182, 29805, 54396, 183159, 115709, 200127, 73863, 130277, 73893, 141351, 10144,
    92760, 52789, 115725, 134783, 215867, 96348, 11285, 47100, 200964, 40099, 192442, 208849,
    9516, 175313, 106073, 118727, 35081, 35566, 26875, 157461, 217420, 54091, 194790, 90782,
    26909, 128861, 112405, 93416, 82525, 69240, 122157, 109529, 164901, 115806, 2897, 168985,
    140382, 192549, 174034, 187956, 93234, 195415, 41293, 182447, 127677, 54481, 142216, 106458,
    125789, 130102, 70458, 31087, 195041, 102944, 88000, 217519, 54608, 115888, 235846, 217567,
    54789, 85208, 219344, 177058, 203229, 148125, 223609, 190498, 227531, 185632, 69734, 145808,
    209655, 130773, 109965, 122499, 209927, 20576, 36236, 217573, 177238, 217593, 245879, 217600,
    217644, 130856, 23636, 135199, 169644, 207250, 217648, 245901, 13219, 165488, 217670, 217695,
    202293, 103629, 217727, 86935, 217740, 27260, 13481, 55684, 217759, 217775, 83542, 5069,
    93486, 143252, 216364, 143284, 202365, 118051, 47883, 242455, 217807, 13863, 217817, 216761,
    152975, 47982, 160817, 217837, 103826, 75143, 204459, 119494, 218840, 131341, 193381, 242283,
    222927, 217866, 80202, 169941, 160898, 93779, 201395, 167529, 69931, 163165, 210354, 169712,
    235605, 163544, 165801, 110816, 245908, 236395, 245932, 174100, 237142, 116810, 118785,
    245946, 182656, 245954, 245969, 123051, 235662, 107686, 245995, 217881, 246003, 23743, 123360,
    30519, 117033, 246019, 162612, 204843, 111201, 186376, 200463, 14718, 131965, 62971, 217916,
    163315, 153483, 228576, 246033, 118137, 246055, 182716, 56986, 104495, 117228, 212988, 246067,
    27526, 244506, 118168, 174850, 37541, 37556, 222296, 68522, 94694, 23771, 114081, 182742,
    153756, 107554, 194973, 246090, 200512, 6439, 230615, 111561, 153801, 239753, 195005, 208384,
    246110, 37743, 126496, 184131, 65697, 181914, 139713, 37750, 219976, 238055]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [139767, 105014, 175742, 132883, 218016, 230235, 6723, 49378, 98701, 220100, 218069, 33315,
    245870, 218123, 133263, 220937, 158196, 140060, 144849, 215503, 57847, 172273, 105224, 218140,
    218147, 49742, 237007, 49745, 239647, 58032, 246126, 161856, 41821, 124217, 124243, 43368,
    246140, 76457, 237499, 245593, 111996, 218186, 149760, 145110, 218224, 105560, 63544, 246158,
    218255, 174326, 218256, 192027, 168336, 169875, 114129, 218904, 21967, 145229, 232005, 140128,
    203056, 146376, 87286, 189514, 218277, 135801, 162121, 58802, 95689, 84098, 231053, 133930,
    234379, 167065, 124704, 16690, 226289, 114147, 187275, 154554, 196840, 50240, 149810]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [23959, 16850, 197474, 44143, 22329, 101927, 50299, 28898, 77907, 115028, 28424, 40248, 136249,
    89673, 97623, 167692, 126874, 188287, 6951, 22602, 120322, 78666, 6909, 95822, 33603, 22717,
    22483, 16998, 22657, 28175, 67971, 81322, 22452, 68066, 149837, 29385, 78185, 50625, 102177,
    182937, 180728, 59613, 221322, 17010, 225591, 175844, 222452, 17336, 164190, 119824, 227117,
    18269, 7624, 68020, 174427, 17722, 17497, 501, 50825, 65097, 231860, 17039, 118274, 18312,
    86197, 167267, 26390, 8109, 38603, 17640, 179129, 32004, 45082, 18236, 31994, 65962, 157039,
    40620, 119794, 91625, 175831, 189780, 17929, 65904, 69210, 198797, 91900, 17183, 45602, 65165,
    30930, 167260, 45357, 45765, 164563, 149355, 91913, 66812, 46149, 107678, 65336, 125159,
    50887, 100414, 18073, 216260, 218656, 167878, 119551, 119208, 164293, 216097, 159781, 107261,
    182250, 108038, 8956, 32053, 151757, 92392, 9387, 157443, 3984, 10804, 78208, 98974, 103020,
    184843, 38763, 151976, 129872, 113847, 121270, 9737, 8868, 164533, 180934, 46573, 29989,
    201896, 46031, 151525, 125677, 19280, 174497, 81225, 87814, 82224, 81061, 226593, 101174,
    82287, 102811, 35450, 81254, 42261, 169535, 92880, 185184, 2512, 41544, 234103, 134630, 52378,
    239712, 93054, 26965, 47257, 43481, 78397, 60830, 180849, 64231, 164921, 134327, 78785,
    158550, 45542, 23084, 18640, 109090, 107295, 23471, 206871, 77350, 79812, 100466, 198897,
    11842, 11868, 178373, 47537, 204079, 96666, 174049, 20233, 2438, 175310, 195549, 10274, 68182,
    173137, 218403, 88132, 11990, 88203, 127175, 217189, 106026, 121623, 113061, 127923, 128892,
    77107, 54230, 38862, 11711, 2613, 35246, 141282, 121708, 4143, 218688, 234882, 170878, 109647,
    199007, 157679, 72561, 218751, 31117, 126020, 225858, 71940, 142902, 207725, 246171, 169651,
    128117, 79201, 221596, 138910, 110269, 211052, 80104, 220924, 150181, 232923, 149500, 167513,
    226436, 199251, 218826, 55924, 110656, 157897, 241480, 213719, 131449, 153120, 219692, 161005,
    245336, 56358, 177564, 237323, 230680, 219724, 114929, 120269, 202527, 212626, 140844, 117086,
    198029, 227319, 194151, 207279, 14769, 104372, 14784, 202566, 199497, 117180, 161494, 56964,
    75646, 27536, 155708, 6383, 197724, 230183, 189371, 153784, 189678, 184376, 208401, 76033,
    154984, 124161, 220090, 83615, 76094, 208468, 133140, 87139, 205686, 220141, 199843, 186870,
    133415, 191858, 23867, 124267, 148974, 105682, 230356]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [44100, 16805, 16873, 30859, 95793, 77895, 24002, 39815, 44118, 27934, 22349, 102048, 31187,
    31308, 91503, 22698, 212463, 29368, 63822, 137400, 59331, 70691, 134049, 17152, 238974,
    118208, 16913, 258, 63948, 38565, 155761, 211152, 120489, 40853, 25255, 84459, 128789, 68791,
    200868, 34563, 84325, 17664, 114292, 31773, 127126, 126794, 183037, 43450, 68809, 50868, 1230,
    160021, 184941, 91435, 2760, 147571, 168833, 197806, 219209, 20172, 74077, 10609, 88279,
    31586, 200741, 62486, 195874, 110301, 194991, 195011, 100105, 141609, 188190]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [44100, 16805, 16873, 42313, 95793, 77895, 44118, 22349, 31187, 167189, 22698, 184558, 102048,
    187315, 76860, 40977, 31308, 212463, 137400, 63822, 25255, 255, 16913, 59335, 34023, 120489,
    78202, 38565, 81355, 187721, 72971, 41028, 134049, 64560, 40853, 24318, 44822, 68412, 69018,
    45200, 17654, 17664, 64457, 127126, 126794, 183037, 43450, 17994, 24155, 45145, 1230, 164215,
    86342, 155761, 87737, 136585, 147575, 102370, 155837, 129602, 125626, 219209, 19320, 20172,
    130330, 52357, 74077, 53289, 10597, 86028, 101863, 165506, 130998, 36641, 226557, 218052,
    230989, 210650, 124446, 222035]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [16805, 22247, 30859, 68772, 42313, 24002, 44118, 77895, 22349, 39815, 120489, 27934, 167743,
    141099, 17152, 137398, 31187, 70618, 70691, 17140, 163996, 64950, 29628, 118212, 184558,
    41017, 69053, 238974, 127362, 170026, 29368, 173980, 41144, 34563, 63948, 183219, 50868,
    112936, 1409, 2127, 219154, 31773, 51334, 84459, 81355, 207061, 31936, 1811, 184463, 162349,
    115505, 102522, 77281, 32490, 107813, 200133, 173154, 38704, 200868, 24153, 69018, 38898,
    41095, 184941, 2760, 60374, 155837, 197806, 45490, 125626, 19899, 184288, 130293, 183330,
    61171, 53984, 170757, 121644, 101863, 84779, 225827, 195874, 110301, 122811, 222485, 208155,
    181732, 195011, 98671, 172150, 179633, 27675, 6754, 147229]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [44100, 16805, 16873, 22247, 42313, 95793, 44118, 31187, 22698, 167189, 102048, 70618, 76860,
    59431, 167209, 29368, 31445, 184558, 206, 16913, 59335, 41028, 127370, 120489, 17247, 162,
    65055, 188780, 28675, 105829, 70691, 163996, 78202, 41144, 41017, 187721, 203416, 28661,
    127126, 97895, 24318, 31936, 147571, 168833, 121303, 64560, 190216, 112586, 183037, 44822,
    68412, 167327, 17994, 24153, 34563, 164215, 38721, 86342, 84459, 81355, 1811, 87737, 1827,
    2145, 155837, 125620, 138427, 77281, 146676, 184288, 164822, 70447, 119047, 10597, 121646,
    101863, 226557, 47888, 202630, 246183, 220050, 218052, 147229]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [44100, 16805, 42313, 16873, 40414, 44118, 44143, 118212, 6951, 22329, 76860, 28898, 40246,
    64975, 115028, 221322, 40429, 78202, 67971, 102048, 101927, 89673, 167189, 59467, 22698,
    16998, 255, 22602, 95822, 25255, 33603, 81387, 167692, 17247, 17336, 127126, 97895, 17183,
    81355, 50625, 222452, 184558, 91582, 50408, 163996, 59335, 100729, 127393, 22986, 17768,
    119824, 187721, 29632, 64289, 120489, 44822, 134121, 51220, 70691, 29385, 183037, 25931,
    65904, 38704, 164215, 38721, 18051, 86342, 84636, 28683, 40620, 69202, 64457, 127370, 45602,
    68412, 167260, 86197, 91855, 100414, 59793, 91625, 119350, 81728, 32240, 3788, 65165, 119198,
    8259, 24318, 7624, 1093, 18236, 168804, 45200, 175844, 98974, 23196, 18073, 25965, 167878,
    84664, 147575, 19038, 99451, 45493, 208798, 8956, 92392, 26106, 23471, 164765, 92775, 202041,
    169535, 74083, 53289, 64560, 78502, 10597, 86028, 54230, 78377, 141282, 99773, 28074, 31496,
    167327, 17994, 7208, 125159, 168897, 1811, 87737, 184843, 38763, 136585, 119551, 119208,
    115266, 101986, 45765, 121303, 134327, 91913, 19790, 84676, 129602, 125620, 102316, 19280,
    9381, 81225, 115005, 146676, 226593, 19320, 108963, 10177, 121980, 109388, 190102, 74335,
    101833, 11990, 93328, 52357, 61211, 212424, 112586, 93467, 62148, 229478, 204156, 70820,
    224026, 125936, 231086, 162458, 237657, 246205, 80104, 232923, 167513, 226557, 47888, 185992,
    158049, 202630, 189369, 218052, 49438, 76094, 203040, 95290, 126559, 23867, 230281, 111969,
    203082, 76625, 38356]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [197474, 22349, 95793, 22386, 63822, 67996, 40977, 16913, 31187, 78185, 77907, 182937, 194016,
    98765, 31308, 126794, 101967, 134049, 188780, 34023, 157202, 114292, 9737, 22570, 164190,
    118274, 45145, 1230, 65336, 44527, 60830, 52001, 102370, 28135, 61037, 23084, 174497, 206871,
    101156, 77350, 42261, 68182, 74077, 11711, 125841, 65309, 134899, 192711, 40692, 169651,
    160726, 162472, 152729, 161005, 230989]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [197474, 6835, 25036, 95793, 24997, 184, 22386, 23980, 67996, 24054, 167134, 31197, 7023, 98765,
    78722, 22682, 31308, 126794, 59790, 18891, 17963, 200696, 65055, 141798, 106, 17722, 118274,
    45119, 7177, 45145, 98158, 34023, 115351, 28135, 77232, 65543, 203928, 26315, 125841, 26356,
    40692, 36154, 148281, 152729, 42823, 230989]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [197474, 22247, 95793, 206, 97623, 16913, 31187, 167209, 78185, 173679, 632, 105829, 77907, 162,
    182937, 24054, 149837, 7861, 31936, 91790, 44364, 45082, 38603, 41144, 1259, 65055, 28661,
    17640, 70447, 118274, 7177, 34563, 98158, 137837, 65962, 17758, 188780, 1827, 1693, 164563,
    174497, 77281, 77350, 119047, 65543, 34914, 128870, 11711, 40692, 110269, 220924, 219692,
    169704, 97360]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [6835, 25036, 22386, 167209, 24054, 44364, 78185, 68432, 105829, 31197, 162, 22682, 632, 101967,
    65055, 7861, 51071, 91790, 59790, 17963, 182937, 141798, 151000, 117655, 78899, 70447, 85878,
    118274, 45111, 7177, 98158, 81483, 17758, 1827, 102343, 115351, 201140, 164293, 106676, 77350,
    119047, 65543, 128870, 18813, 190216, 203928, 10609, 26315, 125841, 157400, 109190, 152729,
    165628, 214008, 230989, 97360, 84171]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [16805, 40, 42313, 16850, 197474, 44118, 25036, 63800, 118212, 28898, 17140, 206, 67996, 486,
    163996, 17247, 31187, 28400, 115028, 126874, 70618, 50449, 28424, 70691, 162, 44426, 40431,
    184558, 120489, 16998, 167137, 126794, 167209, 149837, 59431, 112936, 225591, 85832, 78185,
    28014, 167267, 235522, 222452, 59613, 84349, 216256, 65131, 69126, 17183, 175256, 26390,
    29385, 7625, 81355, 182937, 501, 50825, 70996, 17010, 44364, 38704, 71016, 214733, 860,
    193453, 6909, 41144, 31994, 34563, 17497, 28661, 136249, 127362, 45082, 44822, 173980, 167260,
    7485, 137837, 41017, 29441, 65862, 238974, 63948, 98171, 65041, 100414, 2127, 91913, 198745,
    77281, 32490, 41546, 30930, 24153, 164215, 81651, 65336, 65962, 18073, 1811, 103020, 41095,
    149874, 198797, 19038, 162349, 107043, 129872, 168833, 121270, 164533, 66812, 80865, 46031,
    115505, 81225, 146676, 87923, 201355, 183330, 107813, 11365, 11399, 165045, 173154, 173171,
    101728, 93054, 183219, 118274, 1093, 50887, 25469, 119208, 164293, 9110, 129576, 121829,
    73496, 164698, 52023, 64231, 45765, 182383, 155837, 8868, 179490, 164563, 108038, 163744,
    19790, 125620, 78785, 102522, 174497, 23471, 46149, 69528, 106769, 170501, 129987, 77350,
    47024, 96683, 79035, 164969, 136917, 99055, 130057, 164822, 61171, 96871, 53984, 122320,
    218403, 170757, 10417, 38862, 43557, 71685, 3628, 145743, 26965, 101863, 99773, 164678,
    234882, 62148, 234907, 77528, 165137, 31117, 83035, 169600, 225827, 126020, 169619, 137030,
    110269, 211052, 143152, 36670, 20857, 228351, 108278, 165680, 246218, 158733, 153120, 103940,
    165749, 169704, 5499, 153239, 163580, 149520, 104430, 155700, 153719, 6375, 197714, 191474,
    230183, 246229, 179633, 124161, 245464, 220090, 235169, 156523, 235192, 242147, 235703,
    178208, 219042, 166874]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [167724, 23959, 24002, 68772, 63838, 50432, 27934, 77895, 30894, 167743, 29470, 89673, 164243,
    30859, 31773, 69053, 137398, 22717, 164137, 141099, 6868, 18020, 17758, 1409, 2760, 10854,
    164747, 159031, 169535, 192270, 44747, 73274, 45490, 200133, 109647, 199007, 72561, 236759,
    94006, 245485, 23867, 16250]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [23959, 76860, 22698, 89673, 167189, 102048, 167692, 59331, 69053, 169959, 145452, 167183, 6951,
    221322, 31445, 22603, 18236, 119824, 2787, 141099, 97623, 22717, 97895, 86197, 91855, 23196,
    17758, 187721, 40612, 32248, 169535, 2512, 28074, 164190, 167327, 175844, 1341, 125159,
    157039, 87737, 38763, 176786, 108604, 9387, 87814, 113420, 207430, 92884, 3928, 35134, 54230,
    140385, 47257, 72561, 236759, 167513, 246255, 122867, 94006, 181580, 117086, 14784, 76033,
    203040, 111875, 39579, 23867, 148974]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [167724, 24000, 22216, 23980, 68772, 63838, 27934, 77895, 30894, 29470, 169959, 16966, 50432,
    31773, 137398, 71027, 69053, 18020, 28515, 34028, 31804, 164243, 6868, 97895, 17758, 51041,
    164313, 10854, 45490, 44214, 25524, 8432, 192270, 50663, 69038, 194730, 44747, 1409, 19846,
    84694, 35134, 199007, 72575, 126037, 94006, 181580, 245485, 23867, 16250, 50001, 16420]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [167724, 23959, 24000, 68772, 23980, 76860, 30894, 50408, 29470, 69053, 164243, 169959, 145452,
    167183, 965, 164137, 71027, 72799, 119824, 265, 16966, 22717, 97895, 91855, 17758, 187721,
    194730, 164313, 10854, 180873, 32248, 87814, 82200, 2512, 25524, 18020, 8432, 23196, 125159,
    68009, 1409, 84664, 18527, 176786, 70353, 19846, 113420, 28581, 35134, 72561, 126037, 111875]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [16805, 40, 23980, 42313, 44118, 40414, 118212, 76860, 28898, 31187, 22329, 169959, 17140,
    221322, 40431, 173679, 67996, 17247, 127126, 163996, 22452, 24054, 167209, 22602, 145452,
    50449, 184558, 95822, 162, 50408, 44364, 17183, 97895, 78185, 81387, 162739, 64040, 70974,
    8432, 81355, 182937, 28012, 201848, 69126, 70691, 632, 84349, 167267, 860, 120489, 68980,
    86197, 40934, 39988, 64289, 91790, 167183, 33603, 44822, 7624, 167260, 65055, 84636, 72799,
    71016, 129359, 187721, 22986, 194730, 51220, 136249, 38704, 167327, 175844, 38721, 17758,
    119824, 65862, 97913, 101967, 28661, 17640, 23196, 125159, 31936, 32248, 93302, 127370, 45082,
    38603, 173982, 41144, 34563, 91855, 98171, 157039, 84825, 65904, 87737, 38763, 2123, 198744,
    92392, 81225, 129987, 101833, 11365, 34122, 118274, 43485, 1093, 17992, 1341, 164217, 65336,
    137837, 18051, 18073, 29441, 1811, 163682, 84664, 19038, 91913, 109560, 26106, 26116, 23471,
    87814, 170501, 77350, 2438, 113420, 79035, 79044, 201355, 107813, 3928, 113459, 2512, 10417,
    35134, 99773, 85878, 45602, 119198, 50957, 30930, 24153, 45200, 50883, 51915, 129821, 192475,
    115266, 1515, 164362, 9110, 18519, 176786, 108604, 113608, 101986, 45765, 164533, 179490,
    51813, 134327, 125620, 102316, 25807, 9387, 138427, 69528, 20150, 146676, 96683, 20185,
    108963, 10177, 202041, 74335, 164822, 183330, 92884, 167392, 11407, 122320, 173171, 53123,
    187894, 52338, 11487, 39186, 134835, 38862, 29736, 129775, 122371, 157400, 10804, 140385,
    234882, 27040, 62148, 130457, 165139, 160515, 125936, 85249, 12804, 177177, 72561, 246270,
    137030, 88677, 110261, 220924, 62486, 116376, 195874, 167513, 13798, 186142, 246255, 235598,
    234137, 240569, 246284, 158049, 165757, 177482, 122867, 181580, 144206, 230911, 117086, 14652,
    80406, 104430, 218332, 235150, 72230, 15617, 49438, 76094, 203040, 97360, 111875, 235204,
    246289, 148977, 146323, 162180, 223869, 141182, 246314]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [23959, 16850, 44143, 206, 6951, 115028, 97623, 167137, 167692, 167189, 19582, 59613, 26390,
    149837, 164190, 17497, 216260, 28424, 17010, 59335, 41017, 168943, 78899, 147571, 6909, 29385,
    24043, 17722, 86342, 180728, 192497, 106676, 73227, 32053, 174497, 77281, 169535, 11711,
    59431, 24318, 45111, 1259, 100414, 65962, 119350, 184843, 129872, 168833, 121270, 1693,
    164563, 46573, 80865, 19790, 19280, 149368, 46149, 115005, 20233, 3788, 3975, 165045, 218403,
    41546, 54230, 34930, 141282, 157679, 31117, 126020, 157726, 226557, 47888, 169704, 199497,
    191474, 39579, 23867, 38356]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [44100, 6835, 44143, 25036, 50469, 59755, 89673, 67971, 167189, 81, 22682, 19582, 168943,
    178437, 29385, 24043, 59335, 99555, 17963, 7177, 86342, 100414, 59793, 168897, 78899, 119350,
    25965, 147575, 81728, 235545, 3788, 169535, 54230, 24318, 31514, 25931, 223838, 1693, 60482,
    45493, 19280, 141282, 109190, 47888, 235617, 199497, 95290, 23867, 90545, 38356, 112228,
    84171]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [23957, 16850, 63800, 22386, 17057, 206, 70618, 115028, 70996, 97623, 25036, 167137, 34076,
    59613, 127446, 26390, 28400, 17497, 168943, 216260, 149837, 24086, 17010, 24043, 19582, 41017,
    78899, 29385, 265, 164137, 100414, 71027, 103020, 223838, 164313, 192497, 106676, 28581,
    59431, 18020, 45111, 68009, 118767, 41095, 73500, 168833, 121270, 1693, 80865, 19790, 19846,
    52546, 99555, 149368, 178445, 46149, 235545, 118546, 3975, 165045, 218403, 173154, 101728,
    109190, 235555, 126037, 211052, 145903, 169704, 149520, 235617, 153719, 191474, 189073]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [44102, 22386, 17079, 25036, 28400, 59755, 167137, 8231, 81, 19582, 17497, 168943, 178445,
    17010, 24043, 59335, 41017, 78899, 91766, 59431, 29385, 265, 7177, 1259, 25207, 59793, 41095,
    147571, 73227, 99555, 46149, 118546, 146460, 101927, 68381, 45111, 164137, 173956, 223838,
    164313, 168833, 1693, 80865, 105951, 45493, 19846, 149368, 115005, 235545, 42267, 3789,
    109190, 93467, 90246, 211054, 145903, 226557, 169704, 149520, 235617, 23867, 148974, 38358,
    112228]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 0, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,0,3) (7,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,0,3) (5,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,0,3) (3,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,0,3) (1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (1,0,3) (-5,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (1,0,3) (-7,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (1,0,3) (-3,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (1,0,3) (-1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo2.R02.NegZ
