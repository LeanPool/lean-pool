/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R01Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R01.PosZ
/-- Packed bitset 0 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask0 : Nat := sunMask% [
  "fbf7f02af5f02af5f8fafff92afff42af5f22af5ffabfff02af5f93ff5f5bbf7f8aafdf13bf5ff2ff5f66e",
  "f5f62af7f0aaf5f42ef5f9bffdf8aafdf1fbf110f2f30022f108fff98ffffff062f1402ff1fffffff022f3",
  "09aff9f5b2f3fcaffd80f2f30f23ff2023f5956ef54666f76426f10caef988aaf988f3f11ffffff566f54d",
  "fff9812af900a2f10222f11fbbfb9022fffa2ff1f5a3fbfcaafd91f3f11f3ff90133fd10aaf10022ff0066",
  "f12deffdcf22f142f7f11226f10baef98efefdcb2ef90626f12226f1ffaffb8f2ff10f2ff16faefbfaaeff",
  "9236f91f26f10226f50faef10226f13226f90ffffff336f110f3f510a2ff2ffffff8fbf98ffffd50a2f100",
  "b6f11fabfba0a2f358aff165a2f3f8aafd80f2f30fa2f102a2f512aef321b3f110a6f109bfff90e2f105f7",
  "f55fb3f11f33f119fff991bbf91133f11137f11fbffb9133f1193ff17dbbf3fbbbffb9bbf99f33f11fffff",
  "f33bf33933f11b37f119bff9d933f110f3f9fffffff0faf98afafb81aaf9f577fdf022f9dfabfb80f2f9c8",
  "aff9e5a2fbf8aaff8137f99fe2f9f0f2ff8f2ff98466fdcffffff8eef98133f99ffffff0baf14032f148fa",
  "f9f1faf94832f1fa32f37fbbfbc03ff148bff9e5b3f3f8bafdc23ff36f3ff14832f5403af14032f14436f9",
  "48bef9c032f142f3ff3f62ff1173ff18faffa56aff0ffffff02eff1fabfff222ff092fffffa2fffffffff8",
  "bfff8f66ff402aff002aff0226fff02fffffaeff8222ff0ff3f1f0a3f10f23fffcfffdc9aff98063f11033",
  "f15ffbfb8123f5093ff575b3f3f9affd8fbff10f27f11cfbfd802bf10063f14027f1f8aff989bbf990f3f5",
  "1022f50ffffffffafd8faafd8022fdf022ff1fabff80a2f5082ff565a2f7f8aafd8f32f50f22f704f2f500",
  "2aff0022f5012ffd08aefd8f22f7a9fbf11ffffffdb3f119fbf999bff91df7f559f3f11fbbff99b3f119bf",
  "f17db3f3f9bbfd99fbf9ffb3f119b3fd19bbf55ffffffbb7f339fff999b3ff11f3f11fa2f9402fff0cfeff",
  "f12aff0023f10062f31fbffb8ffffff82ff1f5b3f3faaaffa032f10f32f3fc66f5552af12222ff0ffffff8",
  "aef9f22af10ffbf998eaf98ffffff8fafb8ffffffaaafbabaaf99ffffff8aaf988affdfdfafbf9aafd98ba",
  "f98ffffff8aefd88aaf998aaf98ceefdcceefdc8bafba8fbf9b8fbf98cfffdc8fbf9cfbbfd88bbf988bff9",
  "bfbbfbf8fbf988bff9edbbfbfffffff9bbf99fbbf9acbbfdcfbbf98abbfbf8bff988bff989bbf98ffffff1",
  "22ffff26f15dfaf9916ff9f1f2f1116af11fbbfb9122ff192ff175faf3fffffff332f11f22f11126f5f12a",
  "f11122fb1f26f319aeff9122f1f3ffffff22fd8f62fff9fbfd992afd8122fd8132fdbfabff91f2fd892ffd",
  "e5a2fffffffff133fd8f23fd8ffffff12afd8122fd8566fdc9aefd852ffdc0f3ff1ffffff832f14afafba1",
  "2af98022f5f02ff11fabfbaffffff93ff175a2f3f8aafd8f32f10f67f54022ffff2af18466fd4026ff48ae",
  "f98022f1f8fffdf8befd8ceefdc8feff89aefd8aaeff88aefd9fafff8ffffff8affdedaefffffffff9fefd",
  "8faeffa8aefd8caefd8aaefd88aefd88aefd89bffd9ff3f318abf980f3f108fbf9812bfb0427f90023f33f",
  "fffff22ff1082ff165a7fbfffffff0b7f10f23f10333f5122bf18023f1002ff308aff98023f94af3ff3f22",
  "ff08f2f108fbfbad2af94c2ff908f2ff1fabffacfff5492ff16fa2f3faaffdf832f32fa2f9fa22f5f82bf1",
  "2ce6f54826ff88aef98822f90ffffdfabafb9abbf98afaf98bbaf98abaf98abbf99fbbfbfbbafb8abff9ef",
  "bafbffbaff8abaf98fbaf98ffffffabaf99abefb8abef98fbef98abafb83f3f33333f1113bf11dffffd13b",
  "f91577f75133f19ffbfb9133f1193ff175b3f3g14/bbf99ffffffd7ff55133f115f7f5d9fff99133f115f7",
  "f559aaf10122f12dfefdc92af901f2f10122f11fabffaffffff92ff16da2f3fbaaffag12/122f5256eff41",
  "22f10126f109bfff9fa2f11ff3f91ff7fb2ff3fd0ffffdcg10/dcff3f93ffbfb8ff3f90ffff9fff3fbfffb",
  "fd9ffff90ff7fd6ffbffeffbfd0ffffd6ffff91ffff99ffbf908f3f1f02ff10133f118faf985aafd0023f1",
  "002ff11feffff822ff082ff165a2fbfaaaffa032f11f22f1802ff50f6af90032f12126f10ceffdc822f108",
  "f3fffffffff93ffffcfaffe92aff1ffffff862ff1fbbff9c22ff082ffffda2fff8aaff8832ff0f62ff0a62",
  "ff3c2eff1866ff0826fff8eeff9862ff04f7fdf022f1f222f3fefefff1fefff032f5f66ff7ffabfbf062f1",
  "f92ff1f5a2f3f8aafdf032f1ffaaf9f622fff22af1f0f6f1f02ff1f8bef9f8aaf9f4f3f110a2f12ffffff8",
  "faf981aaf900e2f110a2f11ffffff0b2f108aff16da2f3f8abff80b6ff1fa2fb20a2f502faf324a2f102b6",
  "fb28fff984a2f90bf3fbf133fb1ffffd5ffffdf13bf95333f91fbffb3fbbfb91b3f9193ff975b3fbf9bbfd",
  "f13ffb1f33f91933fd113bf91533fd1137fd19bff9df33f91"]

/-- Packed bitset 1 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask1 : Nat := sunMask% [
  "fbf5f02af5f02af5f8fafdf12afdf02af5f02af5ffabfff02af5f93ff5f5bbf7f8aafdf13bf5ff2ff5f46e",
  "f5f22af7f02af5f02ef5f9bffdf8aafdf1f3f110f2f10022f108fff98ffffff022f1002ff1fffffff022f1",
  "08aff9e5a2f3f8affd80f2f10f22ff2022f5046ef54666f76026f108aef988aaf980f3f11ffffff466f548",
  "fff9812af90022f10022f11fbbfb9022fff82ff1f5a2f3f8aafd81f3f11f2ff10133f5102af10022ff0026",
  "f10ceffdcf22f102f7f11226f10aaef98efefdc32ef90226f10226f1ffaffb8f2ff10f2ff16faefbfaaeff",
  "8236f10f26f10226f50f2ef10226f10226f10ffffff226f100f3f110a2ff0ffffff8faf98ffffd50a2f100",
  "a2f11fabfb80a2f108aff165a2f3f8aafd80b2f10fa2f100a2f502aaf321b3f110a6f109bfff90a2f105f7",
  "f55f33f11f33f119fbf9913bf91133f11133f11fbffb9133f1193ff175b3f3fbbbffb9bbf99f33f11fffff",
  "f33bf33133f11137f119bff99133f110f3f9fffffff0f2f988faf9812af9f577fdf022f99fabfb80f2f988",
  "2ff9e5a2fbf8aaff8133f99f22f9f0f2ff8f2ff98466fdcffffff8aef98133f99ffffff032f14032f148fa",
  "f9f1faf94032f1f232f37fbbfbc03ff148bff9e5b3f3f8bafdc23ff36f3ff14032f5403af14032f14036f1",
  "48bef9c032f142f3ff3f22ff0133ff18faff812aff0ffffff022ff1fabfff022ff082fffffa2fffffffff8",
  "bfff8f66ff4022ff002aff0022fff02fffffaeff8022ff0ff3f1f023f10f23fffcfffdc9aff98023f10023",
  "f11ffbfb8023f1093ff175a3f3f8affd8f3ff10f23f108fbfd802bf10023f10027f1f8aff989bbf990f3f5",
  "1022f50ffffffffafd8faafd8022f5f022ff1fabff8022f5082ff565a2f7f8aafd8f32f50f22f500f2f500",
  "2aff0022f5002ff508aefd8f22f729f3f11ffffff9b3f119fbf999bff91df7f559b3f11fbbff99b3f119bf",
  "f17db3f3f9bbfd99fbf9ffb3f119b3f519bbf11ffffffbb7f339bff999b3ff10f3f11f22f1002fff0cfefd",
  "f12aff0022f10022f11fabfb8ffffff82ff1f5b3f3faaaffa032f10f22f1f466f5402af10022ff0ffffff8",
  "aef9f022f10ffbf998aaf98ffffff8faf98ffffffaaafba8aaf99ffffff8aaf988aff9fdfafbf8aafd88ba",
  "f98ffffff8aafd88aaf988aaf98ceefdcceefdc8aaf988fbf998fbf98cfffdc8fbf98fbbf988bbf988bbf9",
  "9fbbfbf8fbf988bff9edbbfbfffffff9bbf99fbbf988bbfd8fbbf98abbfbf8bff988bff988bbf98ffffff1",
  "22ffff22f119faf9912ff9f1f2f11122f11fbbfb9122ff192ff175f2f3fffffff132f11f22f11122f5f12a",
  "f11122f11f26f119aeff9122f1f3ffffff22fd8f22fff9fbfd912afd8122fd8122fd9fabff81f2fd892ffd",
  "e5a2fffffffff132fd8f22fd8ffffff12afd8122fd8566fdc9aefd812ffd80f3ff1ffffff022f10afafba1",
  "2af90022f1f02ff11fabfbaffffff93ff175a2f3f8aafd8f32f10f66f54022ffff2af10466f54026ff08ae",
  "f98022f1f8fffdf8aefd8ceefdc8fefd89aefd88aeff88aefd9fafff8ffffff8affdedaefffffffff8fefd",
  "8faefd88aefd88aefd88aefd88aefd88aefd89bffd9ff3f118abf980f3f108fbf9812bf90023f10023f11f",
  "fffff02ff1082ff165a3f3fffffff033f10f23f10133f5102bf10023f10027f108aff98023f10af3ff3f22",
  "ff08f2f108faf9892af9082ff108f2ff1fabff8cfff5482ff16fa2f3f8affdf832f10f22f1f822f5f82af1",
  "0c66f54826ff08aef98822f10ffffdfabaf98abaf98afaf98bbaf98abaf98abaf99fbbfbfabaf98abff9ef",
  "bafbffbaff8abaf98fbaf98ffffffabaf98abaf98abef98fbef98abaf983f3f33133f11133f11dfffdd13b",
  "f91577f55133f11fbbfb9133f1193ff175b3f3g14/bbf99ffffff57ff55133f115f7f559bff99133f115f7",
  "f55122f10122f10dfefdc12af901f2f10122f11fabffaffffff92ff165a2f3fbaaffag12/122f5056eff41",
  "22f10126f109bfff9f22f11ff3f91ff3fb2ff3f90ffffdcg10/dcff3f91ffbfb8ff3f90ffff9fff3fbfffb",
  "fd8ffff90ff7fd4ffbffaffbf90ffffd4ff7f90ffff99ff3f900f3f1f02ff10133f118faf9812af90022f1",
  "002ff11feffff022ff082ff165a2f3faaaffa032f10f22f1002ff50f2af10022f10026f10ceffdc022f108",
  "f3fffffffff93ffff8faff892aff0ffffff822ff1fbbff9822ff082ffffda2fff8aaff8832ff0f22ff0a22",
  "ff282aff0822ff0826fff8aeff8822ff04f7f5f022f1f222f3fefefff1fafff022f1f66ff7ffabfbf022f1",
  "f82ff1f5a2f3f8aafdf032f1ffaaf9f022fff02af1f0f2f1f02ff1f8aef9f8aaf9f0f3f110a2f10ffffff8",
  "faf981aaf900a2f100a2f11ffffff0a2f108aff165a2f3f8aaff80b2ff0fa2f320a2f502faf320a2f102a6",
  "f328fff980a2f103f3fbf133f91ffffd5ffffdd13bf91133f91f3ffb3fbbfb9133f9193ff975b3fbf9bbfd",
  "f13ff91f33f91133fd113bf91133f91137f919bff99f33f91"]

/-- Packed bitset 2 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask2 : Nat := sunMask% [
  "g253/76g10/7bg22/62ffff6ffffff7fffffag10/7ffffff3g17/7g11/2fff7fffffef6g23/7g29/efffff",
  "eg15/7f7g27/7fffffbfffff7g23/3f3g15/6g11/7f6fffbfeg11/2g21/af7g11/2fff7fffffff7fffff7f",
  "ffffffff3fbg21/7f3g29/7fffffffffbg11/bf7g11/3g29/bffff77g17/3ffffeffffff7fffffbffff7ff",
  "fffe3g35/3g15/6g13/bg21/eg19/bg17/2fffeg11/efffffffefff7fag10/77ffff7g12/bg22/7bg29/7f",
  "ffffbffff7g24/3g10/e7ffff77g33/763ffff7g10/bg13/7fffffffffag11/e77fffaeffffbfbffffffff",
  "fe67g21/b77g22/7ffffff7g10/7fffff6ffffffbfffe6g10/bfffffafffffff3fffbg83/bfbg15/bfffff",
  "bg11/7ffffffeffff3g11/3fffffbg24/effff7fffffbg41/aeg78/bg15/bfffffbg23/bfbfffffffffeff",
  "fffeg17/bfbg15/efbg35/bg21/ag17/7g23/3g53/3g23/bfffff3g35/bfbg47/bfffffffffbg29/7g11/b",
  "g11/3g35/7fffffbg17/3g17/efffffafffff2g17/efeg28/eg30/effffeffffffeffffeg40/7f7fffffff",
  "ff7g24/7fffff7ffff7f7g16/77fffff3fffb7g10/bfffffbfffffff7fffbg42/eg11/effffffeg16/eeff",
  "fffefffbeg10/bfffffffeg15/efffffag17/bg19/ag11/efffffag11/afffffffffbg11/ag11/efag10/7",
  "7ffff7g11/7ffff7g17/773ffff7ffff7f7g45/bfffffffbg15/7g11/bfffff3g53/3g17/bfffffbg61/bg",
  "17/bg17/bg29/bg10/eg18/bfffffbg10/eg11/effffffefffffaffff7effffeg11/7g12/7ffffeffffff3",
  "fffbg23/b7g23/6fffff6g17/7fffff6bfffffbg21/beffffbfbfffffffff6f6fff6f7fffffffff7fffff7",
  "f7g15/6f2fffffffff7f6fffbfffffffefffffafff7f3fffag11/efffffffefffffefffffffff6e6g21/7f",
  "7g15/6f2ffffeffffff7fffffbg11/2fff3fag27/6fffffbg23/37bfffbg24/7ffff7fffffbffffff7ffff",
  "f73fffbf3g15/b77g15/"]

/-- Packed bitset 3 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask3 : Nat := sunMask% [
  "g265/7g23/6fffff6g64/7g119/bfffff7g23/3g17/6g11/7fffffbg53/7g89/bg60/7g202/7g180/7g47/",
  "7g46/bg59/eeg16/bg11/bg83/bg23/bg23/bg17/bg24/eg10/bg41/aeg94/bfffffbg23/bg35/bg17/eg5",
  "9/ag41/3g53/3g23/bfffff7g35/bg59/bg41/bg47/7fffffbg17/3g29/7g17/eg119/7g36/7g10/7g29/b",
  "g17/bg11/bg42/eg11/eg76/ag17/bg59/bg77/7ffffff7g52/bg23/7g17/7g53/3g23/bg204/7g71/7g23",
  "/6fffff6g17/7g52/7fffff7g17/7g17/6g11/7fffffbg17/7g41/7g23/7g17/eg35/3g29/6g30/7g29/7g",
  "17/7g29/7g16/"]

/-- Packed bitset 4 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask4 : Nat := sunMask% [
  "g253/7g11/7g23/6affff6g23/7ffffffbg29/ag123/bfffff7g23/3fbg27/7fefffbfeg11/bg35/ag53/b",
  "g39/bg25/bg29/bffff7g18/bg17/bg11/bg35/bg71/bg17/ag23/efff7fag10/7fffff7g12/bg23/bg65/",
  "bg16/7g35/ebffff7g47/7g12/bg10/eg22/bg55/bfffeeg16/bg11/bg83/bfbg40/effffbg42/eg10/bg4",
  "1/aeg160/bfbg15/efbg57/ag41/3g53/3g23/bg41/bg49/bfffffffffbg41/bg47/7fffffbg17/3g29/3g",
  "19/eg59/eg11/eg153/bg42/eg42/efffbeg18/eg21/ag37/eg17/eg21/bg36/7fffff7g11/7ffff7g17/7",
  "fbffff7g52/bfffffffbg15/7g17/7g53/3g23/bg79/bg17/bg29/bg10/eg24/bg10/eg11/effffffeffff",
  "faffff7eg34/effffffbfffbg24/7g23/6fffff6g17/7fffff7bfffffbg21/beffffbfbfffffffff7fefff",
  "7g17/7g17/6fafffffffff7fefffbfffffffefffffffff7fbg23/efffffefffffffff7eg22/7g17/6fbfff",
  "feg12/bg11/bfff3fbg106/7fffff7g40/"]

/-- Packed bitset 5 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask5 : Nat := sunMask% [
  "g265/7g23/6fffff6g23/7g160/bfffff7g23/3g17/6g17/bg53/7g23/7g23/7g41/bg60/7g41/7g94/eg4",
  "1/eg23/7g12/7g41/7g119/eg53/7fffffeg17/7g22/b7g23/7g17/7fffff7g10/eeg16/bg11/bg83/bg23",
  "/bg11/7g11/3g11/7fffffbg24/eg52/aeg94/bfffffbg23/bg17/eg35/eg59/ag41/bg53/bg29/bg35/bg",
  "59/bg41/bg11/7g59/3g29/7g17/eg131/7g24/7fffff7g23/7g10/bg17/bg11/bg42/eg88/ag17/bg59/b",
  "g36/7g40/7ffffff7g52/bg41/3g53/3g23/bg204/7g71/7g23/6fffff6g17/7fffff7g29/eg16/7fffff7",
  "g17/7g17/6g17/bg17/7fffffag35/7g77/3g29/7g30/7g29/7g17/7fffff7g40/"]

/-- Packed bitset 6 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask6 : Nat := sunMask% [
  "g254/7g11/bg22/62ffff6ffffff7g16/7ffffff3g29/2g11/eg53/efffffeg51/bfffff7g23/3f3g29/6f",
  "ffbfeg11/2g35/6fff7fffffff7fffff7g11/bg21/7f3g29/7fffffffffbg25/bg29/bffff77g29/7fffff",
  "bg47/bg15/7g13/bg41/bg17/2g23/efff7fag10/77g17/bg23/bg29/7fffffbg29/3g11/7fffff7g34/63",
  "ffff7g47/7fffffeffffffbg10/67g21/b77g22/7g17/7fffff7ffffffbfffeeg16/afffffff3fffbg83/b",
  "fbg33/7ffffffeffff3g17/bg24/eg10/bg41/aeg78/bg15/bfffffbg23/bfbg33/bfbg15/efbg35/bg21/",
  "ag17/7g23/3g53/3g23/bg41/bfbg47/bfffffffffbg41/bg53/bg17/3g23/bfffff7g17/efeg28/eg30/e",
  "g11/eg153/bg42/eg18/eg17/efffffefffbeg40/ag17/bg19/ag11/efffffag11/afffffffffbg25/ag10",
  "/77g16/7g22/7f3ffff7ffffff7g45/bfffffffbg15/7g17/7g53/3g23/bg61/bg17/bg17/bg29/bg10/eg",
  "24/bg22/effffffefffffaffff7eg34/effffffbg28/7g23/6fffff6g17/7fffff7bfffffbg22/effffffb",
  "fffffffff7f6fff7f7g15/7f7g15/6f2g11/6fffbfffffffefffffffff7f3g23/efffffefffffffff7f7g2",
  "1/7f7g15/6fbg11/7fffffbg11/3fff3g29/6g60/7g17/7fffff73fffff3g33/"]

/-- Packed bitset 7 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask7 : Nat := sunMask% [
  "g245/dffffffff7ff5fffffffbfff1fafffff7g11/22ffff2ffffff7ffffbg11/7fff3ffbffbg14/6ff3ff",
  "ffffffaff5fffffd767g21/667ff7f7fffffffffdf7fff7f7fff7g13/7fff7ffffffeg10/dg20/7fffbfff",
  "fb7g22/72f2fffbg16/7afffff7f6fffbfaffbfffff7ff3g21/2f6ffbbffffbff2ff7ffffffff7fffff7g1",
  "1/bfffffffffbg10/bffbfffbffff7ffffffffbffbffffffff3fffffffffbffffbffffffbf7g11/bg20/df",
  "ffffffabffff77ffff3fffffabff9ffbffffbffffff7ffffbbffbfffffffebfffffbffbg23/bffbffdffff",
  "ffffeffff3fff5g18/b3bfffffbffdfbfff7bbffff7f7ffffbbg10/7fff5bfafffb7fffdfffffffbeffffb",
  "efff3faff5fffffff67ffff7g11/6bff1g13/abffffaaffbffffffff6fffffffffeffffff67ff5fffffff6",
  "fffdfffffff3fffffaefffef2ffdg13/2g16/2f3ffff7ffffffbffb763ffbf3fff77f7g17/7ffbffbfffae",
  "fffbffffff637fffaafffbbfbffffffffdf77g16/bbff9f37fffb3bfffffbffdfbbffbb3fff7ff7fffbbbf",
  "fff7fffff7fff3ffbffbf7fffbffffffbffff1bffffbff3fffbffff9fffffffbfff9fffffffbfff9ffffff",
  "ffbffffffffdfffffffbg11/bg15/bbfbffbfffffdfffffffbfffbffffffbfbffdbffff9feffff26fff1ff",
  "fffff2fff5ffffffb7fffffbfffdffffffaaffff7fffffbbfffb6ffff7f7ffffeg10/bg12/aeffffaffffd",
  "g36/bfbg16/eg10/bfaffbefefffffffffbffffbaffff9ffffffefeffdefefffafag32/dbbbffdfbfffffb",
  "bfffefbffbg26/bffbg11/9g12/abfffffffffdffffff7g23/3ffff7bg16/3fffff7g17/7fffff3bfffffb",
  "ffffbg11/3bg18/e6fffff6g10/efff9be2fffbfbffffeg10/bfffffff6g16/e3ffbffffffbffff9ffffff",
  "ff6ffdfeeffbfffffdfffff9ffffffbffff5g12/2fffffbbfffffafffbfffffffbfff77fffffbbffffffff",
  "f7fffffdbffffffefffdffffff6bfff5aafffb3g18/eeg14/deefffdfffffffeg10/eg19/effffeffffffe",
  "ffffeg27/dg120/bffffbffffffffeff3fffffff6fff7fffff7bfbffffebfffffffffb7fff7g13/7eff7ff",
  "ffffbfafffb6fffbffffffb7efffbfeffbbfag11/efffabfffdfffffffbfff9effffffbfffffbbffffbaff",
  "babffffffeffffbafffefefffffbffdffffffbffff9ffffffabeffdfbfffbffaffffffffbf7fffff3fff1f",
  "ffffff3bff977fff5fbg17/3ffff7g22/9g11/dffffff7ffffdbg10/5g12/3ffff3g11/17g16/bffffffbf",
  "fff7g11/bg12/bffffbfffffdffffff3ffff1bg25/7ff1g17/dffbg11/bg11/7fffffbffbfffff7ff7ff7f",
  "fbg20/5fffffbffbfffbfffff7effff3bfff1fffffffefffdaabfffbbfffffeffffeaafffa2fff7ffffffb",
  "baffb67fff7febff9bffffbf6fffbffffff33eff1eeffffffbff5bg24/ag10/bfbffffffffdebffffaafff",
  "fffefffffefffeffffffebfffffaffbeefff9ffffffefefffaeefffafaffdffffff776fff737g15/677fff",
  "f7g10/6f2fffbbffff7f6fffbbffff67efffffffffeffffff7g10/67fffffbefffbfafffffffff7e7g20/d",
  "2e3ffdg12/6bbfffebffffff7ffffbbffbfffffffe3ffbafbffffffffbg12/ag10/dg17/5g13/7fff7g11/",
  "dfffff7g23/7f7fff5fffffff7g15/dg12/"]

/-- Packed bitset 8 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask8 : Nat := sunMask% [
  "g254/7g34/73g28/7ffffffbg17/eg11/ag11/7g23/7g119/3g35/eg11/3g23/eg11/2g149/bffff77g17/",
  "bg17/bg11/bg35/bg71/bg17/ag17/efffffefffffag10/77ffff7g11/7bg23/bg28/77g10/7g11/7g12/3",
  "g16/7g18/bg16/63g29/7fffffbg16/7g12/bg29/bg41/bg17/bg119/bg142/eg180/bg203/eg65/bg23/e",
  "ffffeeg143/eg28/eg30/eg11/effffeg191/eg42/effffeg18/eg59/eg17/eg35/eg11/eg311/bg17/bg2",
  "9/bg10/eg24/bg10/efffffeag17/affff7ffffffbg10/7g12/effffeffffffbg83/bfffffbffffeg24/bg",
  "11/6ffff77g16/77g17/2g23/eg16/7g11/7ffffffefffffag11/7g23/7g35/bg11/3fffffbg112/7g40/"]

/-- Packed bitset 9 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask9 : Nat := sunMask% [
  "g307/bg437/afffff7g215/6g17/6g17/afffffag53/3fffffeg23/bg35/6g41/eg11/7g41/bfffffbg233",
  "/ag17/bg23/bg41/eg377/eg23/eg11/eg65/eg161/eg11/eg47/eg173/eg17/eg47/eg41/bg35/bg17/bg",
  "65/bg11/bg341/efffffbg11/efffffag11/efffffeg17/bfffff7g17/6g11/3fffffeg137/7fffffbg17/",
  "7g71/7g256/"]

/-- Packed bitset 10 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask10 : Nat := sunMask% [
  "g254/7g40/6ffffff7g23/bg17/7g11/ag87/eg35/bfffff7g23/3f7g29/6g17/3g23/6g11/2g11/7fffff",
  "7g11/bg23/bg29/3fffffffffbg13/7g11/bg29/bffff77g29/7g53/bg89/eg17/efffffefff7feg10/77f",
  "fff7g11/7bg23/bg11/7g17/7g35/3g16/7g34/763ffff7ffffff7g17/7fffffffffag13/7fffaeffffbfb",
  "g10/77g22/77g22/7g17/7g12/bg21/bfffffff3fffbg83/bfbg40/effffbg42/eg52/aeg94/bfffffbg23",
  "/bfbg33/bfbg15/efbg57/ag17/7g23/3g53/bg23/bg25/eg15/bfbg29/eg27/bg13/effffeeg21/bg71/b",
  "g23/afffff3g48/eg30/eg11/effffeg148/bg42/eg42/efffbeg12/eg27/ag37/eg11/efffffefffffeff",
  "fffbfffffffffbg13/eg11/ag10/7fffff7g11/7ffff77g23/7g52/bg41/7g53/bg85/bg35/bg29/bg10/e",
  "g24/bg10/eg11/eg12/effff7g30/effffeffffffbfffbg47/effffffeg24/bfffffbfffeg17/aeffffafb",
  "fffffffff7f6fff7f7g15/7f7g15/6f2g11/6g11/efffffffffeg25/efffbfafffffffff7f7g21/7f7g15/",
  "6fbg11/7g17/3fffag66/7g88/"]

/-- Packed bitset 11 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask11 : Nat := sunMask% [
  "g245/dg11/dg11/5g53/3fffffbg17/3g11/5fffffdfeg23/eg15/dg101/7g47/7g89/bg11/7g35/bg41/d",
  "fffffffbg17/afff9g41/bg23/bfffffdg47/dg47/dg31/7g17/7fff1g13/bfffffbg33/5fffffff7fffdg",
  "23/dg13/ag35/6g41/eg17/eg17/7g17/bfffff3g17/bg23/7g17/7g33/9g11/9fffffffbfff9g17/dg35/",
  "bfffffbfffffdg11/bg25/efffbfffffff7fff7g47/7g17/bg13/eg105/dg11/dg95/bg11/9g23/dg35/7g",
  "23/7g17/7fffff7g11/bg11/3g19/eg23/eg11/eg65/eg15/9g11/dg25/eg33/7fffffdg11/dg11/7fefff",
  "bg19/eg15/dfefffdfffffffeg47/eg27/dg137/bg11/7g13/eg29/7fff7g13/6g41/bfffdfffffffbfff9",
  "g19/bg33/dg11/9g11/dfffffbg13/7fffffbfff9fffffff7fffff7g51/9g11/dg11/dg11/5g29/1g29/7g",
  "29/bfffffdg41/9g89/dfffffbg13/eg21/dfag11/efffffeg23/7fff7fffff9fffffbf6fffbg11/3fefff",
  "ffffff5g47/dg41/bfffff9g227/bg11/bg23/dg31/7g15/dg29/7fffff5g23/dg12/"]

/-- Packed bitset 12 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask12 : Nat := sunMask% [
  "3fffff36ffffa6ffffaffffff7ffff77fffffefffffeffff26g22/7g11/76g17/7g10/aeffff7fffff3fff",
  "ffaeffffeg11/37fffffeg10/26g34/37fffffeffff7fffffe6g29/7g11/7g11/eg11/6fffff6g23/7ffff",
  "f7fffffeg17/efffffeffffbfffffbefffffeg10/bg18/eg22/bg17/beg10/bfffffbg11/bfffffbfffff3",
  "g23/3g17/3g17/bfffff2g17/afffff3fffffbg17/7g12/7ffffbfffff3fffff77g16/37g22/bffffff7g1",
  "0/bg11/b7g10/bfffffbg11/afffffefffff3fffff7g24/eg10/bfffff37g10/7g11/7g17/7g17/afffffa",
  "fffff3fffffbg17/2g17/bg17/bfffffafffff3fffffeg11/2g12/7fffff7g11/7g22/77g64/7g12/effff",
  "f6g35/6g29/7g23/6fffffeg10/7fffff36g22/37g11/eg11/6g17/7fffff7ffff7fffffeg11/bg12/efff",
  "fbg17/bg65/bg17/bg11/bfffff3ffffffeffffa6g10/bfffff37g23/7g16/2g12/6g10/3g12/eg16/bg11",
  "/bg53/bg11/bfffffbg23/bfffffbfffffbfffffeg35/ag53/ag23/3g23/3g53/3g11/bg17/3g23/bg11/b",
  "g17/bg23/bg17/bfffffbg35/b7ffffafffff37g29/7g10/bffffff7g10/37g10/7fffffeg11/7fffffbg1",
  "1/eeg10/bg12/efffffeg28/bg11/beffffeg18/effffbg125/bffffff6ffffafffffaffffff7fffff7g11",
  "/eg29/7g11/6ffffaeg10/a6g22/bfffffag11/bfffffbg41/ag17/bfffffbfffffbg17/bfffff37fffff7",
  "g10/bffffff7g17/7fffff7g40/3g23/7fffffbffffff6g10/b7ffff3ffffffefffffeg11/6g28/36g10/3",
  "ffffff6g142/7g11/ag11/37g34/bfffff27fffff7g22/bg11/ag30/7g11/eg11/6fffff6g17/7fffff7ff",
  "fff7g17/7fffffefffffeg10/3fffffafffffeg11/7g17/2g17/bfffff2g11/7fffffafffff3fffffag11/",
  "bfffff7fffff3g11/eg11/7g17/2g23/3g11/3fffffafffff7g17/6g30/7fffff7g23/7g17/7fffff7ffff",
  "f7g34/"]

/-- Packed bitset 13 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask13 : Nat := sunMask% [
  "g25/7fffff7g11/efffff7g53/7g11/eg16/eg89/eg42/7g23/7g29/7g35/eg47/eg82/7g41/7g41/eg29/",
  "7g23/7g23/7g83/eg155/7g41/eg23/6g12/7g41/7g119/7g53/6fffffeg41/7g11/eg29/7fffff7g10/eg",
  "149/7g11/eg59/6g12/7g23/eg256/7g77/7g179/7g59/7g29/7g17/eg30/eg239/eg88/eg59/eg54/7g41",
  "/7g154/7g228/7g71/7g23/7g23/7fffff7fffff7g23/efffffeg10/7fffffeg35/7g23/7g11/7fffffeg1",
  "1/eg17/7fffff7g65/7g11/7g60/7fffff7g41/7fffff7fffff7g34/"]

/-- Packed bitset 14 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask14 : Nat := sunMask% [
  "g25/7fffff7g11/efffff6g35/7g17/7g28/ag35/ag35/bg17/eg30/7g35/6fffff6g23/7g40/bg42/eg70",
  "/bfffffbfffff7g23/3g35/bg35/bg17/7g23/3g23/7g41/bg11/bg72/eg17/7g58/eg11/7g23/eg41/eg1",
  "1/eg11/7g12/7fffff7g35/7g83/6g35/6g53/6fffffeg17/7g22/b7g11/eg11/6g17/7fffff7g10/eg11/",
  "bg12/effffbg83/bg17/bg17/7g11/a6g10/bfffff3g41/6g12/7g23/eg94/bfffffbg23/bg53/ag77/7g2",
  "3/3g53/3g29/3g35/bg59/bg41/bg11/3g41/bg17/3g17/eg11/7fffffbg11/eeg10/bg18/eg40/bg29/bg",
  "125/bg42/eg46/beg10/bg29/ag17/bg41/eg17/bg11/bg24/7fffff7g17/7g17/7fffff7g88/bfffff3g5",
  "3/3g228/7g101/eg53/efffffeg10/7fffffeg17/7g17/2g17/bfffff6g11/7fffffag11/eg17/7fffff7g",
  "23/7g17/2g23/7g11/3g29/6g36/7g23/7g17/7fffff7fffff7g34/"]

/-- Packed bitset 15 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask15 : Nat := sunMask% [
  "7g12/effffeffffff7fffff7fffffefffffeffff77g22/7g30/7g10/efffff7fffff7fffffefffffeg12/7",
  "fffffeg10/77g34/77g16/eeg65/7g29/7fffff7g23/eg23/eg112/7g41/7g41/efffff7g23/7g23/7g23/",
  "7g203/eg35/7g41/efffff7g17/6g12/7g41/7g119/7g29/7g23/6fffffeg10/7g42/eg40/7fffffeg161/",
  "eeg17/7g40/eg12/6g23/eg256/7g251/efffff7g59/7g11/7fffffeg29/eeg23/eg71/eg148/eg24/eg41",
  "/effffeg41/eg59/eg180/eg11/7g11/eg46/76g10/7ffffff6g142/7g11/eg12/7g40/effffff7g34/eg4",
  "2/eg71/efffffeg10/7fffffefffffeg29/7g23/7g17/efffff7fffffeg17/7fffff7g41/7g35/7g11/7g5",
  "4/7g41/7fffff7g40/"]

/-- Packed bitset 16 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask16 : Nat := sunMask% [
  "7fffff7fffffefffffeffffff7ffff77fffffefffffeffff77g22/7g30/7g10/efffff7fffff7fffffefff",
  "ffeg11/7g17/7g35/7g17/eg66/7g29/7fffff7g77/eg82/7g23/7g41/eg17/eg29/7g47/77g29/7g58/eg",
  "113/eg35/7g41/eg23/6g12/7g17/7g23/7g119/7g53/6fffffeg40/77g11/eg29/7fffff7ffff7fffffeg",
  "24/eg136/eeg17/7g40/eg12/7g23/eg256/7g23/7g83/7g143/eg65/7g17/eg29/eeg23/eg245/eg88/eg",
  "59/eg53/7g138/7g11/efffffeg41/7g17/6g142/7g11/eg11/77g40/eg84/eg71/efffffeg10/7fffffef",
  "ffffeg11/7g17/7g23/6g11/7fffffeg11/eg17/7fffff7g11/eg11/7g17/7g23/7g11/7fffffeg23/6g36",
  "/7g41/7fffff7g40/"]

/-- Packed bitset 17 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask17 : Nat := sunMask% [
  "8fbfff5fff5f8fafdf8fefffd7ffff57bf5faeafdffebfff66ef7fffffdfffbf7fffefff7fbfffffffdf6f",
  "ef5g13/6fff7f9fffffafafdf1fff9b5f7f778f6f92cfff9affffff0fef1f0fff3fffffff2f6f36ffffdff",
  "f7fbffffffeffffffff7ff20f7f5fffeffeffffff6fff12cfefdeffffffaf3ff9fffffff76ffcfffff83fb",
  "ff93fbff966eg16/6ffffffbffffefffdfffffff7fffb3f3ffbg12/2f7ffafffffff7affcafff99feefddg",
  "12/bffff9eeef9bfffffffeffb8g10/defffffffeeffdefefffffef98afefdaffffdag18/bfef9f2ffff37",
  "f6ff6ffffffbfbfbffffff72fef372fef3fffbffaffaf37ffffffff2f3fffffffefffb2ff2f72ff2g17/6f",
  "fabffffb2f2f3f5f7ff5ff7f75f73fb19fffb93fbfb11fbf319fffbfffffb9773f37f7ff77ffbf3fffffff",
  "ffbfbbf73f3fffffffbfbfbbffffffbf7f3f9fffbfdfbfbfff3f9fffffffffaf9cffafb8ffbfdfffffdff7",
  "af9ffebfb8fffffffeffdffe6fbffeeffcf77fbbffff9ffffffafeff98g13/eef9af73f9dg12/cf7ff4cff",
  "fdf5fffd5cfffdfefef7ffffffceffffeffffdeg11/c6ffff6ffffdccf6f56cfefdcffffff6fefdfdfefde",
  "6f6f5ffffffff77ff5d7bfffdfbffb57bff1ffffff77ffffffbfff77bff3ffffffff3g14/bf77ff55fbff3",
  "dfbff9ffffff7g10/b7fbffdff3fff7e7ff7f67fffeg11/2eff7327bf7fffbffb363f7ff7ff7fff3f7g12/",
  "3ff7f73efffffaefffbffffff2f7fffaeffffbfbfffcfffd7d66ff6ffffffffafdaffffdf86efdf86fffff",
  "ebffaae2f7ff6ff56feafffdffffff76ff6f72f72cfaf52aeaffaffffffbfffd38feffaf62f7ebfbf99fff",
  "fffdfbf999fff9f9fffb9ffffff9fbfbg17/dfffffbfdffffdffffffffbfbb9fbfdbdfbffdffffffbfffbb",
  "ffff9f9ffffd3fff91fefffe86fff2cffffff7fff506ff110fff3fffffbcg10/5fffff3ffeffff6fffb2f7",
  "ff3fffff57dfff9ag12/8eff9ffeffdcffbfd9dfffddffffff9fbff9ffffffbfbfbbbfbf9g17/dfffbffff",
  "ffffdffbfbbffffff9fffff9fbf99g10/dddfffffbfbfbf8fff9bfffffeffffff8fbfdcffffff8fff99eg1",
  "1/afbfbafffffeffffbg15/bf9acfbfdeffbfb8ffffffbfff98afffbaffff9dffffff5fefffff7fdfdfaf9",
  "f1fff9f1fafff1fbf9fffbfbf3fafffffffdfffffbfffffffff2fbfffff9f1fffdfdfef9fffffffff6fbfb",
  "fffff3f2fffbfffffffefffffafff9fbfdd9fffddbfafff9fbfdfffffffbfaffefffffeffag19/dcffffff",
  "bfbg11/efdcffefdeffffff4ffff1ffffff8fff94afffba3fffff0effdfaeff9ffefffag10/d7feffbfdff",
  "ffcffffb2ffffd41ffffffeff98ffffff2ffff48eff9affffbf8g12/effff9feff8bffffbaeefff8efffff",
  "efffag13/eeg11/effeffefff8feffaceeff8g18/9ffffdg120/bf7ff3fe6ff6df2f90ffffffd7ffbdd7ff",
  "9f9faffffebffefffffff7ff57fe2f3ffffffff7ffb3ffbf9fbfaf5f9ebf9effffffbf6g23/effdafbffce",
  "feffcbffff9afffffag13/effffffffeffafffffeffcefaffaffaff8ffffffafaff9ffffffafeffcfffffa",
  "ffaffd7f3fb3777f55d7bf91fffffd77ff9157ff7f57ff1fffbfbff73f73f7ff57ff3g17/bf99ffffffdff",
  "fdg11/ddffff9bf73f15ffffffffef54d72f92dfefdf97ff919faf91b7ff1ffebg13/57feffbg19/9faf52",
  "deeffcg10/10bffffffeef1fff3f99ff7ffeff3ff9ffffdcg10/ddffbf9ffffffeffbfbaffffdfffbg13/b",
  "aff7fdfffbffeg16/9dffff9bffbf9e8f3f9ff6ff75ffffff8fff995fffdd06bf9f0eff1fffffffaebffbf",
  "effdffeffbffeffffeffffbffffff0fff57febfbbffffff3f7ff3ceffdff73f15afbg15/cfeffe9ffff9ff",
  "ffffceffffffbff9effffafefffffebfffdeeffcefaffeffaffcbfbffbcfeff9ffffffbfefffaeefff8eaf",
  "fc4f7fff5f6fffef6fffefefff1fffff4fffff6g11/2f2g11/2fffdfefff6f2fffffffff6f7fffafafffff",
  "ffff2fffffffefff8fafff4f3ffb5f7f5effffffafbfba5fbf990fff192fff3fffffff2fbf3effff5eff7f",
  "3ffffffc7f7ffbff3fba0f3f5fffbfbaffffff2f7fbaffffff4f3f9cbfffbf57g14/dfffffff37bffbffff",
  "bfffbfb93fbff3f7ffffffffbfdfffff7fffb3f7ffd5g18/bfffd9dfffdfffffb7"]

/-- Packed bitset 18 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask18 : Nat := sunMask% [
  "8fbfff5fff5f8fafdf8fafff97ffff57bf5faeafdffebfff66ef7fffffdfffbf7fffefff77bfffffffdf6f",
  "ef5g13/6fff7f9fffffafafdf1fff935f7f778f6f928fff9affffff0fef1f0fff3fffffff2f6f36ffffdff",
  "f7f3ffffffeffffffff7ff20f7f5fffeffeffffff6fff12cfefdeffffffaf3ff9fffffff76ffcfffff837b",
  "ff93fbff966eg16/6ffffffbffffefffdfffffff7fffb3f3ffbg12/2f7ffafffffff72ffcafff99feefddg",
  "12/bffff9eeef9bfffffffeffb8g10/defffffffeeffdefefffffef98afefdaffffdag18/bfef9f2ffff37",
  "f6ff6ffffffbfbfbffffff72faf372fef3fffbfbaff2f37ffffffff2f3fffffff6fffb2ff2f72ff2f7g15/",
  "6ff2bffffb2f2f3f5f7ff5ff7f75f73fb19fffb93fbfb117bf319fffbfffffb9373f37f7ff77ffbf3fffff",
  "ffffbfbbf73f3fffffffbfbfbbffffffbf7f3f9fffbf9fbfbfff3f9fffffffffaf9cffafb8ffbf9ff7ffdf",
  "f7af9ffebfb8fffffffeffdffe2fbffeeffcf77fbbffff9ffffffafeff98g13/eef9af73f9dg12/cf7ff4c",
  "fffdf5fffd5cfffdfefef7ffffffceffffeffffdeg11/c6ffff6ffffdccf6f56cfefdcffffff6f6fdfdfef",
  "de6f6f5ffffffff77ff5d73fffdfbffb57bff1ffffff77ffffffbfff773ff3ffffffff3g14/bf77ff55fbf",
  "f3dfbff9ffffff7g10/b773ff5ff3fff7e7f77f67fffeg11/26bf7327bf7fffbffb363f7ff7ff77ff3f7g1",
  "2/3f77f73efffffaefffbffffff2f7fffaeffffbfbfffcfffd7d66ff6ffffffffafdaffffdf86afdf86fff",
  "ffebffaae2f7ff6ff56feafffdffffff76ff6f72f72cf2f52aeaffaffffffbfffd38feffaf62f7ebfbf99f",
  "fffffdfbf999fff9f9fffb9ffffff9fbfbfffbg13/dfffffbfdffffdffffffffbfbb9fbfdb9fbffdffffff",
  "bfffbbffff9f9ffffd3fff91fefffe86fff2cffffff7fff506ff110fff3fffffbcg10/5fffff3ffeffff6f",
  "ffb2f7ff3fffff57dfff9ag12/8eff9ffeffdcffbf99dfffddffffff9fbff9ffffffbfbfbbbfbf9g17/dff",
  "fbffffffffdffbfbbffffff9fffff9fbf99g10/dddfffffbfbfbf8fbf9bfffffeffffff8fbf9cffffff8fb",
  "f99afffbfffffffafbfbafffffeffffbg15/bf9acfbfdeffbfb8ffffffbfff98afffbaffbf9dffffff5f6f",
  "ffff7fdfdfaf9f1fff9f1fafff1fbf9fffbfbf3f2fffffffdfffffbfffffffff2fbfffff9f1fffdf9faf9f",
  "ffffffff6fbfbfffff3f2fffbfffffffefffffafff9fbfdd9fffddbfafff9fbfdfffbfffbfaffefffffeff",
  "ag11/bfffffffdcffffffbfbg11/efdcffefdeffffff0ffff1ffffff8fff94afffba3fffbf0effdf2eff9f",
  "fefffag10/d7feffbfdffffcffffb2ffffd41ffffffeff98ffffff2ffff48eff9affffbf8g12/effff9fef",
  "f8bffffbaeefff8efffffefffag13/eeg11/effeffefff8feffaceeff8g18/9ffffdg120/bf3ff3f66ff69",
  "f2f90ffffffd7ffb5d7ff9f9faffffebffefffffff7ff57fe2f3ffffffff7ffb3ffbf9fbf2f5f9ebf9efff",
  "fffbf6g23/effdafbffcefeffcbffff9afffffag13/effffffffeffafffffeffcefaffaffaff8ffffffafa",
  "ff9ffffffafeffcfffffaffaffd7f3fb3777f55d7bf91fffffd77ff9157ff7f57bf1fffbfbff73f33f7ff5",
  "7ff3g17/bf99ffffffdfffdg11/ddffff9bf73f15ffffffffef54972f92dfefdf97bf919faf11b7ff1ffeb",
  "g13/57feffbg19/9f2f52deeffcffffffbfff10bffffffe2f1fff3f99ff7ffeff3ff9ffffdcg10/ddffbf9",
  "ffffffeffbfbaffffdfffbfbg11/baff7fdfffbffeg16/9dffff9bffbf9e8f3f9ff6ff75ffffff8fff995f",
  "ffd506bf1f06ff1fffffffaebffbfeffdffeffbffeffffefffbbffffff0fff57febfbbffffff3f7ff3ceff",
  "dff73f15afbg15/cfaffe9ffff9ffffffceffffffbff9effffafefffffebfffdeeffcefaffeffaffcbfbff",
  "bcfeff9ffffffbfefffaeefff8eaffc4f7fff5f6fffaf2fffefefff1fffff4fffff6fffffffbfff2f2g11/",
  "2fffdfefff6f2fffffffff6f7fffafafffffffff2fffffffefff8fafff4f3ffb5f7f5effffffafbfba1fbf",
  "990fff192fbf3fffffff2f3f3effff5eff3f3ffffffc7f7ffbff3fba0f3f5fffbfbaffffff2f7fbaffffff",
  "4f3f9cbfffbf57g14/dfffffff37bfb3ffffbfffbfb93fbff3f7fff7ffffbfdfffff77ffb3f7ffd5g18/bf",
  "ffd9dfffdfffffb7"]

/-- Packed bitset 19 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask19 : Nat := sunMask% [
  "g120/bg35/bg11/eg35/bg17/efffffffeg11/3g11/6g17/bg22/6g30/3g17/7g11/ag10/eeg59/eg15/ef",
  "eg33/bfffff7g23/3fffffbg13/ag11/6g17/3g23/6g11/6fff7f7fffff7fffff7g11/bfffffffffbg11/7",
  "f3g23/bfffff3fffffffffbg11/bf7g11/bfffff3g23/bg28/effffff7g10/7g17/eg24/3g89/6g17/efff",
  "ffefff7f6g10/77ffff7g11/7bg22/7bg11/7g17/7fffffbg29/bg11/7ffff67g34/63ffff7g53/effffff",
  "bg10/66g21/b7g11/efffffe2ffff6ffffffeg10/7efffff7fffefafffeeg10/bfffffffefffff2fffbfbg",
  "35/bg41/bfffbfbg15/bg11/bfffff7ffffffeffffa6g11/7ffff3fffffbg35/6g36/eg12/bg33/bfbg35/",
  "bfffffffffbfffffbg23/bfbg33/bg17/eg77/7g23/3fffffbg47/3g43/efffffeg15/bfbfffbfbg23/eg2",
  "7/bg13/efffffeg21/bg23/bg47/3g17/eg17/bg12/eg22/bffffffeg30/eg11/eg27/bg125/bg24/7g10/",
  "bfbffffeg11/7ffffffeg10/7ffffffbfffffefffbeg10/bfeg23/efffag17/bfffffbg13/eg11/efffffe",
  "fffefafffffbfffffffffbg11/afeg11/afffffbfff777ffff7g11/7ffff77g23/7ffffff7g53/bg39/bg4",
  "7/bg37/3g11/7g23/bg11/bg29/7fffffbg29/bfffbfbffffeg22/bfbfffbg18/eg16/eg11/3g17/bfffff",
  "feffffffbg51/effffffeg18/bfffffbfffffbfffeg11/bffffffeffffafbfffffffff7f6fffef7g15/7g1",
  "7/6f2g11/6fffffffff6fefffffffff6f7g15/efffffffefffbfafff7f3fff7f7g21/7g17/6fbg11/7ffff",
  "fffff7fffffff3fff2g29/6g36/7bg22/7g64/"]

/-- Packed bitset 20 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask20 : Nat := sunMask% [
  "g120/bffffbg11/bg12/6fffffbg13/eg32/bg18/6ffff3efeg14/dg11/dg11/9fffffff7g17/7g27/bffb",
  "ffbg26/affdfffffdg23/deeg15/dg23/dg11/deg35/bffffb7g23/2fffffbfffffffbffbg14/7g14/3ff3",
  "ff3g20/6ffbbfffffff2g11/7ffffffffbffffffffbfffffffffbg10/bg11/7g14/bffbffbg21/bf7g17/b",
  "g14/dffffffffbg11/bffffebff9fffffffeg33/bg23/bffbffdg17/dg11/dg17/dg23/dg30/7fefffffef",
  "ff7feg10/77g16/7bff9fffffff7ffffffbg17/7g14/bff7ff5g18/7g11/7fbffdg13/eg16/2ffff7f7fff",
  "fffbffff6bffff7g21/bfffffbg18/6fffffaeffffbfbg10/77g22/7ffffb7ffffffbffbff3ffff7fff7g1",
  "3/7ffffff7ff3ffbffbg12/bffff3ffffffff3fffbfbff9g11/9g11/bffffffbfbg44/bbfbffbg17/bffff",
  "ffbg17/affffbg12/3ffff7bg35/6ffff3g30/ag13/bg33/bfbg32/dffbffbffffffbg22/dffffffbfbg12",
  "9/7g23/3fffffbfbfffffbfffffbg23/bg33/bg40/dbfffffbfbg23/eg41/effdffeg14/9ffffffaffffdg",
  "12/6fffffbffffffefffbg11/7g11/dfffff3fffff5bg17/6ffff5aefffbffffffbg12/eg15/baeffffbff",
  "ffffefffbg26/efffffffffefeg27/bffffdg120/bffffbg30/bfbffffebg10/7ffffffeg10/7fff3fffff",
  "fbfag15/bg29/affffdg11/9ag19/eg11/efffffffffefaffbffbffdg18/afeffdfffffbffafffffbffbf7",
  "fffffffff9fffffff7ffff77fffff7g17/7g27/9g23/dg11/5g25/7fff9fffff5f7fffffebg14/7g24/bfa",
  "ffbg17/1ffffffffeg123/bfbffff7g21/daeg17/ebffffeg16/effffbffffffag17/3f7ff3eeffffff7ff",
  "5bfbg26/9g17/dfffffffeg12/effdefffffffbffdffbffbg18/aeefffafbffdffffff7f7g21/6g19/2g11",
  "/6fffffefff6fafffffffffeg17/6fffffffefffafafffffbfff7f7g21/2g19/bg11/7ffffffffdfffffbf",
  "f3ffbafbg15/2f7ffbg11/dg30/37g12/bff9ffbg21/7ffff3fffff5g18/bffff9g11/7"]

/-- Packed bitset 21 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask21 : Nat := sunMask% [
  "bfffff7fffffafffffaffffff7ffff77ffffaefffffeg28/7g11/7g29/efffff3fffff7f7fffafeffeeg11",
  "/3fffffag13/7ff7g17/eg12/3f7g15/effffeg14/3g10/76ffefffffcffbffffffffdffeg16/eg15/dfff",
  "ffff7g24/7g11/efffbffffffeeffdg17/dg13/efffdg11/effffffffeffdffefffffffffbg35/bfffff7f",
  "fff6g18/7ffff7bg13/bff7ffffffff7fffffffffefffffff3ff7g20/6ffeffffffff6fff7f7ffdff7ffdf",
  "77fffbffffdffbffd3fffffbg10/d773ffff7g18/bffff73g21/bf7g17/bg11/affeffaffeffbg20/dffff",
  "fffeg12/effcg17/eg19/efffefffffdg12/effff6eg10/dffffffefeffffffffdg11/eg11/cg14/7ff6g1",
  "4/efffffeffe6f6g10/77ff5f7bg10/7bffdg18/77bff7ffffffff7g51/7ffffdff3ffffe7ff7g26/bg10/",
  "73ffff7g53/eg18/effeffffffffaffeffffffb7g16/bf3ffff7fff6ffeg10/7fffff73fffffaff6g12/bf",
  "fff7ffeffeff6fffbfbffdg74/bfffbfbg32/dbg10/eaffff7g12/bffff7ag35/eg49/bg15/bg17/bfbg35",
  "/bfffffffffbg35/bg22/dg11/dg12/bg70/dffffff7feg11/efffffffff3fffffbg67/efffffffff7ffff",
  "fbfffffffefffffffffbfbffdfffffdbg31/eg41/effcffeffeg11/dffffffbffff7affffeg12/aeg21/7g",
  "11/cg11/73g17/effff4fefffeffffffbg12/effffbfeffdffffffbfffffaefffffeg30/efffffffffbfef",
  "feg150/bf7fffff6ffeff6ff6fffffff7fffdf7ffffbfeffffeg11/7fff7ff6g10/7g12/eg15/bf6g23/ef",
  "fdafbffefffffdfffffdbfffffbg22/effefffffeffcefafffffbg41/bfff7f7ffdffbff7fffffdg26/3ff",
  "7ffffffff7g53/7ff5g11/6f73ff6fffffff7ffffbffff7bffffffeg15/7g24/bfbff6g17/6fffffffefff",
  "fff3ffdff7ffeff3g20/dffbg41/7fffffbg20/dg14/bffff6fff5ffffffaffffdfffffd37ffffeeg17/eg",
  "16/eg29/bf7ff7feffffff7ff5g29/dfffffffeg17/eg12/efffffafffffbfffffbg17/effffeefffffeff",
  "fffffff7f6fffef7fffeg11/7fffffeg11/3f3g11/6fffffffff6fafffffffff7f7g15/afffffffefffefe",
  "fff7fffff7ffffeffffffaffffeffffff7fffffag11/3g10/eg11/c7g11/3g17/effffeffffff6ffffdg31",
  "/7g21/7f7g23/7fff7g23/dg11/7"]

/-- Packed bitset 22 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask22 : Nat := sunMask% [
  "8g17/8ffffff7ffff57ffffaefffffeg28/7g11/eg17/7g11/efffff1g17/cg11/0fffff0g34/eg11/6cg1",
  "7/6ffffeffeffeg20/effefffffcfffffdffffff67eg16/eg11/efffdg30/7g12/7efffeffffdg23/deeg1",
  "5/dg11/efffffffefffdffffffffeffeefeg33/2fffff7f7fffffffffbfbfffffffff7ffff7bfffffffbff",
  "fffbg11/7fffffffffeffff6ff6ff6ffeg17/6ffeffffff6f6fff7ffffdff7fffffffffbffffdffbfffbff",
  "ff5bg10/dg11/7g14/bfffff7g21/bf7g17/bg11/effeffbfffffbg11/afffffbffdg14/eg26/eg23/efff",
  "ffdg17/edg10/dffffffffeffffffffdg11/eg11/c7ffff6fffffefffffeg12/7fffffffeffe7f6g21/dfb",
  "ffff7bffdffffff77ffffffbffff7g12/7g39/7g11/7ffffdffbg10/eg16/6efff767ffffffbffff7bg26/",
  "7g24/6ffffffeg10/dfffffd77g11/bfffffffffd7ffff97g10/bf3ffff7g24/7fffdfbg15/bg12/77fffb",
  "fbffdg12/dg17/dg47/dfbg33/7ffff7ffffffafffffcg11/8ffff70g82/eg246/5g11/dg11/1fffff1fbf",
  "ffffbg29/bg63/dfbffdfffffdbfffff9fbg23/eg41/effcffeffeg11/5ffffffbfffffbffffeffffff1ef",
  "fffbeg21/7feffffdffffcfffff6ffffffdg17/3ffff5fefffeffffff8g12/effff9ffffcffffffaeffff8",
  "efffffeg30/effeffefffcfeffeg150/bffff7g11/eg11/dd7ffff9faffffebg10/7fffffeeg10/7fff7ff",
  "ffffffag15/bg29/affffeefeffcfffffdafffffag22/effefffffffffefaffeffeffeg29/effffff7f3ff",
  "7777g16/7ffff57ffff57ffffffbg10/7fff7ff7g52/7fff5g14/effedfeffff7fffd9ffff5b7fffffebg1",
  "4/7feg22/dg22/5fffffffeeg123/8f3ffff7g10/8ffffdfffffd06fffffeg17/efffffeg10/eg11/cg17/",
  "3f7ff7fefffff77ff5g29/dffffffceg17/efffffeffffdfeffdffag11/bg22/eefffefffff4f7fff5f7ff",
  "fefefffefefffffffff4fffff6g11/bf3g11/efffdfefff6f2fffffffffeg17/2fffffffefffefefff6fff",
  "ff7g11/affffeffffff6fffff2g11/bg10/eg11/c7g10/ecg17/2ffffeffffff6ffffcfffffff7g22/37g1",
  "2/bfffbfbffff7g16/7ffff7fffff7g23/dg11/7"]

/-- Packed bitset 23 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask23 : Nat := sunMask% [
  "8ffcf8fffddffeffcc8afaa8faffa98aff8c9bfddf9ef8fabbffbfffffffaaf8889afea8eafafa8ff888cf",
  "fcce8aff8f8bf89bbbf99b8af8faabffca9ff9d9ffffff9bff9911f393ffff3f13ff1135f57f9df9f977f7",
  "7f19f1f131f11199fdbd73f3f31ff1115ff11311fff9dbf99b1bff9111f313b9ffdbaff8c8ffffffecffcc",
  "20f288f8ff2bffffff21ff4facf8ffffffff20f0ff31f119b8fcaf62f2fafff0882ff00affffffa8f88a20",
  "f80c20f04a20ff48efffcc77ff5fffffffe4ffc4f4ff6564ff4666ff6ffffffd66ff6f65fff4fffffffcff",
  "ec77fff76fff44efff4664ff44edffce6fff446cff46f6ff66affeee7fff7fafffae2ff6f6ffff272fff26",
  "3ff77faffefeaff62fffffff3ff737bfffbf6ff6f6eff6262ff62f2fff26ffffff6ff6262ff7f62fff6f9f",
  "f8c8fff75f9fff881fff84ffff2f9fff001ff46fdff8f8fffeef1ff0f03ff00f9ffca87ff2f29fff885ff4",
  "ff3fff22dffcce3ff00f1ff006bfffc88ff9c8fffddf8fff88affeafffffefcffffc9ffdef9ff8f8affeaf",
  "cffcf8affbaeg12/8ff8888ff8fa8fff888ff88a8ff89a8ff88aafffc8fffcfc57f5ffccfffd44f6f4f6ff",
  "f7fcfffc44f4fffcfcfceefeff44fcff64f4f4fcfcfcffffffcffcfc4ff4f645fff4cdfcff65f4f444fff6",
  "65g10/57f55fd8ff8f48f280f0fff1ffffff40f44fccfff872f6af40f0f060f204dcffecf2f3f24ff0044f",
  "f00240ff40eafaaa50f080f0f42f60ff48afffebffffffaaffeba2ffe3f2ff672eff6366ff6faefffb36ff",
  "6f22fff323ff63baffeb62fff32fff6bffffeb22ff63faffef22ff6326ff7f23fff39ff9dfd7f55fffffff",
  "99ffdff1ff7fd1ff5f91fd5f9df9ffb3f77ff1f9fff1f1df99fdfff7f7ffbffb7f9ff15f91ff5fbbffff91",
  "f15fffffffb7ff7faff8c8f7f55f8fff8800f280f0ff2188ff8804f64fccfcfcfffffff5f6f4aaf8889afc",
  "a9ffffff3ff2a21ff00a46ff64ffffff40f000ffffff20ff50ffffff57f75f88ff8991f391f0ff6111ff11",
  "0ff44ffcf8fc22f6ff00f0f064f44c98fef862fff20ff2004ff44600ff00g12/04ff0230ffc0fffac95ff5",
  "5f99ffff00fa88fffff100ff0004f4ff8cf8fcaafeaf24f0ffffffffb9fdf9f2faf2ffffff0ff12e0fff00",
  "88f88a44f44444f46f2fff40g12/cfffcc08ff80f4ff6500ff0044ff4f8cfff826ff2f00fff024ff009fff",
  "a8ffffff1fff002fff2248ff228aff8f00ff0011ff1330ff409ffff957f57f99ffb955f7f5f1ff3113fff1",
  "9dfdff9dfdf933f73ff9f5f133f53399fdb973fff31ff5f1ffffff1bff31fdfdff11f53151fdfb33ff7bff",
  "ffffd7f55fffffff01f288f1ff2922ff2a11f55f8cf8f9ffffff01f0f9f8f008fffeaa62f2fafffffffff0",
  "0f11ff59aaf88a00f0088cfc8a3fff488ff8c85ff5df88ff8808f680f8ff3108ff022cf44f8cf8f87fff3f",
  "09f1f038f08098ffaf6ef6f61ff1111ff002feff4c8bfe8a08ff0408f4023bff719fffcfffffffecffcc88",
  "ff88ffffa9a8ff8c88ffcfaefffaaaffffb9fff9f8ffac98ffa8fffffecfff88cfffce88ff98fcffce88ff",
  "8998fffab9ffd9ffffff7ff77fffffff51f391f1ff3599ff99b3f77fddfff937f73f11f1f171f11199fdb9",
  "77f3f35fff551fff1311ff1199f99f15f51111f11331ff51aff8caffffff88ffe8fffffff8ff6120ffcf40",
  "fc4f8cf9fcffffff00f1ffaff8ccf8fcecf2f2f2ffffff0ff04f00ff40a8f8ca00f04000f04a20ff42g12/",
  "a8ffc8a8fee8f1ff7120ff4020fe4faefff822f66fa8feff30f740ffffffeafefa2ff6442fff4f20ff40a8",
  "feca24f64460f642f0ff4f8fffcaf7fffff8ff8800fff0f0ff2100ff0f00ff4f8cfff8fffffff0fff020ff",
  "f098ffacffffff0fff00fffffff0ff008fff8a40ff0000ff0220ff40fffffffff55f98ff8fd4f6cff0ff21",
  "d4ff54f0f54fbefaffb3f73f9ff8f0b2f8009cfcbaf2f2faffff009ff00a91fff098ff8ad0ff01f1f10fb0",
  "ff4g121/8ff8fff7f55f88ffff88fa88f0ff2100ff08f0f44f8ef8ffaefeaf22f6f262f0809afeac62f2f2",
  "8ff88f0ff10240ff00aafaaf22f32244f446f0ff40bffaefdffddfffff889ffea8ffffb9ffffff8fffcfaf",
  "f9f8efffaf8ff8f9affc88dffceceffafb8ff888bffbaa8fff888ff88aaffaaaaffaafffffffcffcfe57f5",
  "ff88fffa44f6fef8fffb46ffff00f4ff8cf8fa22f6ff00f0fa20f0fa98fcfa6ffafa9ff8fa4ff4fe88fffa",
  "f8f8fa02f0faf0f0fe20fffafff8c85fff5fffffff2ffaa2ffff230fff0f0ff46fcff8f82ff62f2ff6ffaf",
  "f000fffdb96ff3f22ff0000ff002efffaa8ff88a0ff0080ff0062fffc0bffbfbd7fd5fffffff95f7d1f5ff",
  "f511ff9933f77f9df9f933f77f11f1f931f19399fdb97bfff31ff511ffffffbbffbb99f9fb99f99911f113",
  "3bff73"]

/-- Packed bitset 24 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask24 : Nat := sunMask% [
  "8ff8f8fffddffeffcc8afa88faffa98aff889bfddf8ef8f8bbffbfffffffaaf8889afca8eafafa8ff888cf",
  "fcce8aff8f8af88b9bf9998af8faaaffc89ff9d9ffffff99ff9911f391ffff3f11ff1111f55f9df9f977f7",
  "7f11f1f131f11199fdb973f3f31ff1111ff11311fff199f99b11ff1111f113b9ffd9aff8c8ffffffecffcc",
  "20f288f0ff29ffffff20ff4facf8ffffffff20f0ff31f119b8fcaf62f2fafff0082ff00affffffa8f88a20",
  "f00820f00a20ff48efffcc77ff5fffffff64ffc4f4ff6564ff4466ff6ffdfffd66ff6f64fff4fffffffcff",
  "ec77fff76fff446fff4664ff44ecffce6fff4464ff46f6ff66affeee7fff7fafffae2ff6f6ffff272fff26",
  "3ff77faffefe2ff62fffffff3ff737bfffbf6ff6f62ff6262ff62f2fff26ffffff2ff6262ff6f62fff6f9f",
  "f8c8fff55f9fff881fff80ffff2f1fff001ff44f9ff8f8fffeef1ff0f03ff00f9ffca87ff2f29fff885ff4",
  "ff3fff22dffcce1ff00f1ff002bfffc88ff8c8fffddf8fff88affaafffffafcffffc8ffccf8ff8f8affeaf",
  "8ff8f8affaaag12/8ff8888ff8fa8fff888ff88a8ff8888ff88aafffc8fffcfc57f5ffccfffc44f6f4f6ff",
  "f7fcfffc44f4fffcfcfceefeff44f4ff64f4f4fcfcfcffffffcffcfc4ff4f644fff4ccfcff44f4f444fff6",
  "64g10/57f55fc8ff8f40f280f0fff1ffffff40f44fccfff862f62f40f0f060f000dcffecf2f2f24ff0004f",
  "f00240ff00eafaaa40f000f0f00f60ff40afffebffffffaaffeb22ffe3f2ff6322ff6366ff6faefffb22ff",
  "6f22fff322ff63baffeb62fff32fff63ffffeb22ff63faffeb22ff6322ff6f22fff39ff9dfd7f55fffffff",
  "99ffdff1ff7f91ff5f91f55f9df9ffb3f77ff1f1ffb1f15f99fdfff7f7ffbff37f9ff15f91ff5fbbfbff91",
  "f15fffffffb3ff7f8ff8c8f7f55f8fff8800f280f0ff2188ff8800f44fccfcfcfffffff4f4f4a8f88898fc",
  "a9ffffff2ff2220ff00244ff44ffffff00f000ffffff20ff40ffffff57f55f88ff8811f391f0ff2111ff11",
  "0ff44ffcf8f822f6ff00f0f064f44498fcf862fff20ff0004ff44600ff00g12/00ff0220ff40fff8c85ff5",
  "5f99ffff00f280fffff100ff0000f4ff8cf8f8aafeaf00f0ffffffff99fdf9f2f2f2ffffff0ff0020fff00",
  "88f88a44f44444f44f2fff40g12/cfffcc00ff80f4ff6500ff0044ff4f8cfff822ff2f00fff020ff009fff",
  "a8ffffff0fff002fff2200ff0088ff8f00ff0011ff1320ff409ffff957f57f99ffb955f7f5f1ff3111fff1",
  "99fdff9dfdf933f73ff1f5f131f53199fdb973fff31ff5f1ffffff11ff31ddfdff11f53111f5f333ff73ff",
  "ffff57f55fffffff00f288f0ff2922ff2a11f55f8cf8f9ffffff00f0f9f0f008fffeaa62f2fafffffffff0",
  "0f11ff1988f88a00f00888f88a2fff488ff8c85ff55f88ff8808f280f8ff2108ff0008f44f8cf8f83fff3f",
  "08f0f028f00098ffaf6ef6f61ff1110ff002fcff4488f88a08ff0008f00239ff518fffcfffffffccffcc88",
  "ff88ffffa988ff8888ffcfaefffaaaffaf99fff9f8ff8898ffa8fffffe8fff88cfffce88ff88fcffce88ff",
  "8988fffab9ffd9ffffff7ff77fffffff11f391f1ff3199ff9933f77f9dfff933f73f11f1f131f11199fdb9",
  "73f3f35fff551fff1311ff1199f99b11f11111f11331ff518ff8c8ffffff88ffc8fffffff0ff6100ff4f00",
  "f44f8cf8f8ffffff00f0ffaff8c8f8fce8f2f2f2ffffff0ff04f00ff4088f8ca00f04000f04220ff40g12/",
  "a8ffc8a8fec8f1ff7120ff4020f64facfef822f66fa8feff20f640ffffffeafefa2ff6402fff4f20ff40a8",
  "feca20f64020f642f0ff4f8fffc8f7fffff8ff8800fff0f0ff2100ff0f00ff4f8cfff8fffffff0fff020ff",
  "f098ffa8ffffff0fff00fffffff0ff008fff8a00ff0000ff0220ff40ffffffd7f55f98ff8fd4f6cff0ff21",
  "d4ff4490f44fbefaffb3f73f9ff0f0b0f00098fca8f2f2f2ffff009ff00290fff098ff8a90ff01f0f00fb0",
  "ff4g121/8ff8fff7f55f88ffff88fa88f0ff2100ff00f0f44f8cf8ffaafeaf22f2f220f00098fca862f2f2",
  "8ff88f0ff00200ff00aafaaf22f22244f446f0ff40affaefdffddfffff888ffa88ffffb9ffffff8fffcf8f",
  "f8f8afffaf8ff8f9aff888dffceceffafb8ff888affaaa8fff888ff88aaffaaaaffaafffffffcffcfe57f5",
  "ff88fffa44f6fef0fffb44ffff00f4ff8cf8fa22f6ff00f0fa20f0fa98fcfa6ff2fa8ff8fa4ff4fe88fffa",
  "f8f8fa00f0faf0f0fa20fffafff8c85fff5fffffff2ff2a2ffff210fff0f0ff44f8ff8f82ff62f2ff2ff2f",
  "f000fffdb96ff2f20ff0000ff002afffaa8ff88a0ff0000ff0022fff40bffbfb57f55fffffff11f391f5ff",
  "7511ff1133f77f9df9f933f73f11f1f131f11199fdb973fff31ff111ffffffbbffbb99f9fb99f99911f113",
  "33ff73"]

/-- Packed bitset 25 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask25 : Nat := sunMask% [
  "g124/dg11/dbffffdg11/57g46/7ffffffbfffffbg11/3g17/9g11/dg11/bg47/bfffffbg23/eg11/cffff",
  "fdf7ff5g20/6fff6ffff7ffffffdg11/7fffffffeffeefffff7g11/ef7fff5g22/6eg16/aefffff6fffff7",
  "ffff2eg16/2g17/bffffff7ffff3g24/eg10/6g11/7fffffbbfffff7ffffbfffffbg12/bg11/7g10/bbg22",
  "/3bg163/6fff7g19/efffcfeg11/6fffffffffdg17/efffffcfffffff7fff6fefffeg13/7ff5fffffbffef",
  "f80f6fff1g10/4ffefffff2ffaffffffff6ffffffffecfbfffbfffff5g19/3fff0feffffffff4cg13/bfff",
  "ff6ffe7ffffe7feff6fffff6ffffffbf6ff7ffffff7f7g15/bffff7ffffffbfeffebfffffff7fff3g11/7g",
  "19/bffdffbfffff3ffdfffff5ffffffff3ff7ffffffff7g11/7ffffffff7ffffffff7ff7ffffffff7g14/7",
  "g131/dffffff9fffffffaffedg10/cffefffcg13/7fffffafffafffff7ffffb5g10/a2g13/efffeffffcdf",
  "fffdg18/dfffffdg41/dg22/ddg11/dg35/cfffffdfffffcg11/9g23/ag11/bg11/ag11/8fffffbfffffdf",
  "ffffbffff7fffffbg18/7g23/7g17/3fffffbg10/7bg11/3fffffbg16/5g17/abfefffeffff5ffeg33/bg1",
  "6/5bg13/efffaffff5fffffddg10/ccffffceg10/4ffffffffefffeg13/efffffeffeffffff7ffff55ffff",
  "fefffffdg11/6fefffeffff7g18/dfffffcfffffffefffcg25/efffffffffdg19/efffeg11/dg11/dg125/",
  "bg11/bfffffffafff7fbg11/efffeg25/3fff3g13/6fffafffffff3fffffffffafffff6g13/bfffcfbfff9",
  "f3fff1g19/3g11/7g11/bfffbfffff5fffffff7fff4g11/4fffffbg10/dff7fffffbffaafafffcf3ffaff6",
  "ff4fffff4ffeg15/6f6g20/9bfffffff6ff00g11/2g10/44g10/5ffbff8ff7ffcff3ffb1ffff54ffff5g18",
  "/7f7ffffffffbafbfffbg11/afffff4fffffff3fff1g10/4g128/7ff7ffbfffffaffdcf6ffe5faffcfffff",
  "4ffefffffefffffffff6fefffffaffeef7fff7ffffdffffffef6ffe6fffffff3fff6feffffffffccg10/dg",
  "18/9g10/cffffff9ffffbg17/ecfffffbffff9ffffffaffff89g31/7fffffbfffbf7fffefffffff7g15/ag",
  "13/7g15/bg11/efffffbfffffff7fffffffffefffffeffffd9ffff5g11/afffffbg23/2g17/b9fffffbfff",
  "f9bg29/effffecfffffbg13/7fffdfffffff7fffdg11/bg13/7g15/3ffffd1g23/9fffffbffffff"]

/-- Packed bitset 26 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask26 : Nat := sunMask% [
  "g365/dg29/7g11/dg11/7g17/7g17/dg53/7g47/7g101/7g227/dg47/dg31/7g17/6fff5g13/efffffag23",
  "/bg29/3fffffefffffffffdg13/bg35/6fffffffff7g31/eg11/7g15/7g25/bfffffbg17/bg215/afffdg1",
  "7/dg35/dg25/eg159/dg89/dg35/7g23/7g17/7g29/7g43/eg11/eg65/eg161/efffdg55/eg15/dg11/dg1",
  "45/efff7g13/eg29/7g17/6g11/7g29/bg11/bfffdg19/bg23/bfffffffffdg11/dg11/dg25/bg11/bffff",
  "feg59/efffdg23/dg29/5g29/7g35/dg157/bg11/efffdfag11/efffffefffffffff7fffffffbfffff7fff",
  "7g13/6g11/3fff7fefffffffffdg47/dg47/dg31/7fffffbg17/7g71/7g21/dg113/dg31/7fffdg41/7fff",
  "ff5g23/dg12/"]

/-- Packed bitset 27 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask27 : Nat := sunMask% [
  "g245/bg23/bg53/bg23/eg11/eg10/5g24/6g34/eg47/6eg23/7g106/7fffffbffffff7ffffbfffffbg12/",
  "bg22/bbg22/7g192/eg47/eg11/efffffeg13/7ff5fffffbffffff3f7fff3g10/7ffffffffbffaffffffff",
  "7ffffffffeffbg29/bg39/7ffffe7ffff7fffff6ffffffbg41/bg17/bg11/7g19/bffdffbfffff3fffffff",
  "f5ffffffff7ff7g20/7g176/dffffffbfffffffbffeg11/dffffffeg23/ag22/beg22/cg168/bg23/ag11/",
  "bg11/eg11/bfffffbg11/bffff7g24/7g47/bg10/7g12/bg22/5g17/affffffeffff5g53/5g23/5g156/eg",
  "59/eg161/bg11/7fbg15/eg25/3g17/7fffeg17/ag19/bfffefffffff3fff3g19/3g11/7g21/7fffffff7f",
  "ff6g11/efffffbg22/bbfbg20/eg18/eg23/bg10/beg11/eg10/eg11/5g14/3fff3ffff5fffff5g20/7fff",
  "ffffffeg17/afffff6fffffffbg14/4g128/7fffffbfffffbfffff7fff7fbg35/bfffff7g17/7fff7fffff",
  "ffbg149/bfffff7g11/7g29/7g62/dfffff5g11/bfffffbg23/2g17/bg11/dg68/7g29/7g20/d7g36/"]

/-- Packed bitset 28 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask28 : Nat := sunMask% [
  "g124/dg11/dbffffdg11/57g53/bfffffbg11/3g17/bg23/bg47/bfffffbg43/7ffdg20/6fff7ffff7g18/",
  "7fffffffefffffffff7g58/bg12/7ffff3g17/3g24/7ffff7g35/7g11/7fffffbbfffff7ffffbfffffbg12",
  "/bg11/7g34/3bg251/7g19/7ff5fffffbfffffb3f6fff3g10/7ffeg29/bfffbfffff7g25/eg33/7g10/7ff",
  "fff7ffffffbf6ff7ffffff7g31/efffbg23/7g22/dffbfffff3g17/bff7g20/7ffffffff7ffffffff7g26/",
  "7g131/dffffffbfffffffag14/dg26/afffbg22/bbg13/effffffffdg204/bg11/bg17/bg41/7g23/7g17/",
  "3fffffbg11/bg11/3fffffbg16/dg18/bfeffffffffdffeg33/bg16/dbg13/efffbg22/dfffffdg11/5fff",
  "fffffeg23/efffffffff7ffff57g23/7feffffffff7g32/eg59/eg165/bfffffffefff7g13/eg29/7fff3g",
  "13/6fffbg17/bg19/bg11/bfffbg19/bg23/bfffbg35/bg13/7fffffbffbbfffffff7ffbff6ff7ffffffff",
  "eg39/bfffffff6ff7g23/77g10/5g17/b3ffffdfffff5g18/7g29/bg28/5g128/7ff7g11/dff6fffffaffd",
  "fffff5ffefffffefffffffff7fffffffafffff7fff7ffffdffffffff6g15/7feg57/bg41/bfffffbg31/7f",
  "ffffbg17/7g92/dfffff5g11/bg29/3g98/7g15/bg29/3ffffd7g23/bg12/"]

/-- Packed bitset 29 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask29 : Nat := sunMask% [
  "g136/dbg16/57g46/7ffffffbg17/bg17/bg23/bg53/bg23/eg11/efffffff7ffdg20/6fff6g31/eg21/eg",
  "28/6eg16/aefffff7fffff7ffff2eg16/2g17/bg36/eg10/6g11/7fffffbbfffff7ffffbfffffbg12/bg11",
  "/7g34/7g164/6fff7g19/efffefeg11/7g27/eg17/efffffeg13/7ff5fffffbffefff2f6fff3g10/5ffeff",
  "fff7ffeffffffff6g11/bg44/4eg22/e7ffffeg11/6ffffffbffff7g36/bffffeg12/bg11/7g19/bffdffb",
  "fffff3ffdfffff5ffffffff3ff7g20/7g20/7g155/dffffffbfffffffag14/cffefffeg13/7fffffffffag",
  "10/bg11/a7g167/eg11/eg47/bg23/afffffbg11/bg29/7g23/7g23/bg29/bg16/5g17/ag11/5g53/5g23/",
  "5g144/efffffffefffeg25/eg203/efff7fbg11/efffeg25/3g39/ag19/bfffefbfffbf3fff7g19/3g11/7",
  "g21/7g11/7g11/efffffbg22/aafafffeffffbffeffefffffeffeg15/efeg20/bg11/eg12/eg11/eg10/5f",
  "fbff8ffffffff3fff3ffffd6ffff5g18/7f7ffffffffbffbg21/7g11/bg10/4g128/7fffffbfffffafffff",
  "6fff7fag11/efffffefffffffff7fefffffafffff7g21/7g34/dg18/bg10/dffffffbffffbg29/9g11/8g3",
  "8/bfffbf7fffefffffff7g15/ag13/7g27/eg29/effffdfffff5g11/afffffbg23/2g17/bg11/9g56/7g11",
  "/7g15/bg13/7g20/d3g23/bg12/"]

/-- Packed bitset 30 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask30 : Nat := sunMask% [
  "g136/dbg33/7g11/3f3g15/35ffffbfbg17/bg10/dffffbfbg16/effffffbg10/eg16/bg12/eg12/bg21/b",
  "fffff3fbg10/ddf7ff5ffffffffdffdcf7ff6ffffffeg11/dffffeg17/eg18/efffff5g17/6ffff6eg10/7",
  "fffffbffffff7ffff3ffffff7fff7g12/3g17/bg23/bg16/7f7ffff7g11/7fffffbbffffe6ffff2fffffae",
  "g11/affffeffffffbg10/aag22/6g23/eeg125/df7f7fffffffff5fff4fffffffdfffcfffffffdfffcg13/",
  "7f7f4fffffdg23/dg11/efffff6g13/7f75fffffbffffff0f1fff1fffffffff75ffdfff9f7ffeffffffff5",
  "f3f5ffffecf3g29/9fbf8fff7ffffff4dg22/e3ffff67ffff6fffff6ffffffbffff7g12/3g23/bffffeg12",
  "/bg11/7g19/dfffff5ff7ff5ff5fffff5ffffbfff7f77ffffffffdfffffdfffff7g20/7g154/7ffffffabf",
  "3fff7f3fff7fbffbffff7effffffefff7fffff3fff7f7fffffffafffffffff3b3g10/a7g17/3ffffeg144/",
  "8fffffdfffffcg11/ag17/afffff8g11/9fffffag17/8fffffbfffffdfffff9fff77g17/75fffff5g16/7f",
  "fff7fbfff7fffffff9g11/9g10/7g18/bg15/75g17/2fffff2ffff75ffffbg11/bfffff3g30/5g23/5g366",
  "/bfffffffbfffag11/7fbg15/eg15/bfefffffff3g13/bg15/bfbfffffbfag19/9ffdcf9ffe8f1ff75g10/",
  "4ffffff8f3ff6ffffffff5f7f1g15/7d5g10/45fffffffdfffcfff7f3g11/bg10/aaf9fff8fffffffbffaf",
  "ffffeffdfffcg11/bfdfff8g16/bbg10/adfffffffdfffefffffefffffcg10/7fffffefffffeff3fff3fff",
  "f76ffff6ffffffff3ff3ffffffbf7fff2ffffbff3g21/7fffffffbfffbg10/6g124/bfff7fffff9fffff9f",
  "ffdf5fff5f9g13/bg11/7fffffff7g15/bg13/5fffffffbfbfffff7fffffffdfffbffffffdg17/b9g10/df",
  "fffbf8ffffbffffbg23/b9dfffbffffff8g38/bfffff7fffffdfffff7g11/dfbfffbfffffffbfffff3fffd",
  "g43/3g18/5g11/afffff3fffff1g10/bffffff3ffff7g12/bg10/39ffffbg17/bfffff3g18/dffffffff5f",
  "ff1fffffff5fffdfff7fffffffbg11/bf5fffffdfff9fffffffff751g19/dfff9fffffbffffff"]

/-- Packed bitset 31 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask31 : Nat := sunMask% [
  "g136/dbg64/5ffffffbg17/bg17/bg23/bg53/bg43/7ff5g24/eg34/eg42/effff6eg23/7g11/7g94/7fff",
  "ffbfffffe6ffff2fffffaeg11/affffeg17/aag22/6g23/eeg127/7g11/dfffeg23/eg13/7g45/efffffeg",
  "13/7ff5fffffbffffff3f1fff3g10/7ffffffbf7ffeffffffff5ffffffffeffbg29/9fffbg10/4g23/e7ff",
  "ff67ffff6fffff6ffffffbffff7g36/bg17/bg11/7g19/dfffffdfffff5ff5fffff5ffffffff7ff7g14/dg",
  "188/bbfffffffbg21/eg23/ag10/bbg10/ag18/bffffeg144/eg47/eg53/bffff7g24/7g47/bg10/7g18/b",
  "g16/5g17/2g11/5g53/5g23/5g374/bg15/7fbg15/eg25/bg59/9fffefffffff1fff7g19/3g11/5g33/7g1",
  "1/efffffbg22/aaf9fffefffffffbffafffffeffffffeg34/bg11/ag12/eg11/eg10/7fffffeffffffff3f",
  "ff3ffff76ffff7ffffffff3ff3ffffffff7ffffffffbffbg21/7fffffffbg14/6g128/7fffff9g11/5fff7",
  "f9g63/7fffffffbg149/bfffff7fffffdfffff7g98/5g11/efffff3g23/3g17/bg11/9g68/5g35/dg35/dg",
  "16/"]

/-- Packed bitset 32 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask32 : Nat := sunMask% [
  "g136/dg34/7g11/3f7g15/bdg35/dffffffbg16/eg17/eg16/bg12/eg12/bg21/bfffff7g15/7ff5g11/dc",
  "g11/eg16/eg17/eg42/effff6eg23/7g11/7fff7g71/7f7g16/7g23/aeg11/affffeg17/eeg22/6g23/eeg",
  "127/7f7fffffffffdfffeg23/eg23/dg35/efffff6g13/7ff5g12/1g16/5ffffffbf7ffeffffffff5fffff",
  "fffedfbg29/9fff9g10/cdg22/e3g10/7fffff6ffffffbffff7g12/7g23/bg17/bg11/7g34/5fffff7ffff",
  "bffffff7g234/eg23/ag10/bbg10/ag18/bffffeg144/cg23/eg35/dg23/cg11/dfffffbfff77g24/7g35/",
  "bg11/bg10/7g18/bg15/75g23/2ffff75ffffbg11/bfffff3g30/5g23/5g378/eg29/eg17/eg67/dfffeff",
  "fff8g23/ef3g11/5fff1g17/dg19/dfffcfff7f3g22/eff9fff9fffffffbffafffffeg41/bg11/afffffff",
  "fdg15/dg10/7fffffeg18/effff7ffffffff3ff3ffffffff7fff2ffffbffbg29/bg14/eg124/bfff7fffff",
  "dfffffffffdfffffff9g25/7g23/bg21/bfbg153/7g11/7g13/bfffbfffffffbfffff3fffdg43/bg18/5g1",
  "1/eg29/3ffff7g23/39ffffbg17/bfffff3g39/7fffffff7g27/dg35/dg16/"]

/-- Packed bitset 33 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask33 : Nat := sunMask% [
  "g136/dbg47/7g16/dffffffbg17/bg139/7ffdg14/7g44/eg18/eg23/effff6eg23/7g11/7g77/7g16/7ff",
  "fffbbfffff7ffff3fffffbg12/bg46/7g152/7g11/dg23/dfffeg17/eg41/efffff6g13/7ff5fffffbffff",
  "ff3f7fffbg10/5ffdfffbf7ffeffffffff5ffffffffeffbg33/bg10/cg23/e3ffff7g11/6g11/7g12/3g23",
  "/bg17/bg11/7g19/dg11/5ff5fffff7ffffffff7ff7ffffffffdfffffdg188/abfffffffbfffffbffbffff",
  "feffffffeg13/7fffffffffag10/b3g10/ag18/3g251/bffff7g17/7ffffff7g47/bg10/7g18/bg16/5g17",
  "/3fffff6fffff5g53/5g23/5g426/eg67/9ffdef9fffbf3ff7g11/4ffffffff3ff6ffffffff5fff3g17/7g",
  "10/4g12/efffff3g11/bg10/aag13/bffafffffeffdg38/bg11/ag12/eg11/eg10/7fffffeffffffff3fff",
  "bfffffeffff7ffffffff3ff3ffffffff7fff2ffffbffbg33/bg10/6g128/7fffff9fffff9fffff7fffff9g",
  "98/dg17/bbg10/dffffffbffffbg41/8g38/bfffff7g11/7g11/dfffffbg17/dg62/5g11/afffff3fffff1",
  "g17/3g29/9g60/bg23/bg23/bg10/d3g23/bfffffbffffff"]

/-- Packed bitset 34 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask34 : Nat := sunMask% [
  "g136/dg65/dg164/7g242/7fffffbg17/ag35/eg23/6g23/eg128/7g11/dg11/dg11/dg86/dfffffbg23/d",
  "g11/eg17/effbg44/cg23/eg17/6g11/7g323/aff3g11/bffbfffffeg41/bg11/ag275/7g41/7g41/7g35/",
  "5g23/afffff5g53/5g23/5g494/9ffdff9ffeg17/6ffffffff3ff6ffffffffdg20/dg11/dg41/ag14/bffa",
  "fffffeffdg38/bg11/ag35/7fffffefffffeg17/6ffffffff3ff3ffffffff7ffffffffbffbg44/eg128/7g",
  "11/9g11/9g98/dg29/dg11/bg41/8g38/bg17/7g17/bg17/dg62/5g11/eg11/1g17/3g29/9g157/"]

/-- Packed bitset 35 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask35 : Nat := sunMask% [
  "8ffffbg12/8effaafeffbf8eff8e9fffdffeg20/cbffffeeeefffbafff8bcfffceg12/bffffb9ffffbafff",
  "ce9fffdbg12/1fff9fffffbf1fff133fff7g11/7ffffff7ffff5bg12/bffff3dfffdf1ffffbffffff3ffff",
  "35g29/7efffefeg10/67fffffeg17/7fffffeffff6efffeg24/6ffffeffffff67fffeefffcf77ffdg14/6f",
  "fff66ff47g19/7fff6fffffffeffff77fff7fffff7efffee6ffff7g12/6fffc6f6ffefafffef7fff7fafff",
  "ae3ffff7ffffbf2fff26bfff7ffffffeffff2g11/7fffffff6ffff6effff7efffeg18/e3fffff2fff6fdff",
  "fffffff7fdfffbb9fffb7ffffbf9fffb31fff7ffffffbg11/7ffff7fdfffff7fffffbfffbfffffff3fff3b",
  "ffffff3fffff9fffbg11/cg11/ceffffafffffeg18/affffeg11/eeg16/8ffffffaffff8bg23/effffff5f",
  "ffffdfffff5ffff7g11/e7g10/eg23/eg17/eg12/7ffff65ffff67g11/57ff5fdeffbf4effb2f6fffbffff",
  "ff66ff5ffefffff7g11/6ff5efffffffefffa6ffff7ffffde4fff53ffffff7ffff2ffffbf66ff5eefffeg1",
  "3/e6ffe3f6ffef6eff63f7ff6ffffffff6ff6ff6fff7f7ff6bffffff6efff3efffebfffffb6fff63ffffff",
  "6ffff3efffff67g10/d7g10/9fffdff7ffffd7ffdf97ff7fffffffb7ff7ff7ffffffffdfdg11/bfffffdff",
  "fdfbfff7fffffffbg11/b7ff7g133/8effab97fffff6ffff17ff330fff6ffefffefffffffefffff7ff7fde",
  "fffeg10/2fffffee0fff23g12/0fffafbefffeg240/9fffff5g11/5fffffffffbf1fffff9g11/bg29/3g11",
  "/1fffbg13/5g17/d7ff5g14/7ffab26ff6a17ff5ffeg11/7fffffeff6effffff66fffag12/1fff5bg16/ca",
  "ffffff9ffffbdfffff8fff8a0eff82feffbf0eff4faeff4ffefffaffff3ffffff7fefffadeffef6efff63f",
  "ff13dfffcaffff4fffffff2ffff70fff82ffff779fffcffffffffeffce9fff8affffabaefffeaeffeffeff",
  "fabeg11/effeedg10/eefffafffffff8fff9bffffffaffffbg10/dg121/bffffbffffff9fffeefffffffef",
  "fef77ffdf56ff4ffefffefffffff7ffffffffdefeffeff6fff3g10/cfffff47ffffffbfffff1fffdf37g16",
  "/affffeaffffaf7ffff27fff227fffffffffeb7g11/7fffaffffffeffffa2ffff7efffff2ffff3ffffff6f",
  "fff66ffff2f7fffffffffbf7fffffeffea66fff2f6ffef66ff6f66ffeffeg11/6fff6f6fffbg12/6fffeg1",
  "1/67ffffff6ffffe6fffe266ff76g10/5f9fff8fdeffcff6ffabd6ffd6f7ff5ffeg15/7f6ffcafefffffef",
  "ffaffffcbdfffcfdffff7g11/3ffff9ff6ff4g121/8ffffff7g10/8efffbf7ffff46fffff6fffffeffffbe",
  "fffff6fff7fefffbfeffffeefffbffffffcffffbfffff3ffffff2ffff36ffff7fffff7bg22/bfffffbffff",
  "ff8g10/bg17/edffffeefffffag10/e8ffffbg12/ag11/cfffff5fffffeffffa6ffffefffffb4fffff4g10",
  "/abg10/effffffdfffff6ffffaffffffcffffefffffbffffff2ffffafffffe2ffffeffffcf7fff5fffffff",
  "2fffafffffbf0fff0f2fff6fffffffbfff2g11/4fffffff7fffff2fff0fcfffcfffffafffffff2ffffffff",
  "f9f2g12/7ff7ffffffff7ffd3ffffff17ffdbf7ff7g11/7ff7fffff7ffdfdfffff7ffff37fff57ffffffbf",
  "fffbffffffbffffb1fffdfffff77"]

/-- Packed bitset 36 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask36 : Nat := sunMask% [
  "g120/dfffdg13/5fff9fffffff7fff77ffff7g49/dffffbffffff7ffff3g48/eg65/6ffffeg11/effffff7",
  "7ffdg14/7ffff66fff7g23/7fffffffefffff7fff7fffff7fffffefffff7g30/7fffffefffbe7g11/6fff3",
  "g12/effff3g24/7fffff7g23/effffff6fff7fdfffffffff7fffffbbdffff7ffffbfdfffbfdfff7ffffffb",
  "g11/7g22/bfffffff7fff3bffffff7g143/5g11/5g28/eg23/eg17/eg12/7ffff6fffffe7g11/57ff5fdff",
  "fbf5fffb2f7fffbffffffefff5ffefffff7g11/eg15/bfffff7ffffff4fff53ffffff7g11/6ffffeg23/7f",
  "7ffff6eff77ffff7ffffffff6ff7ffffff7g17/bfffffbffffffeffffbffffff6ffff3efffff7g11/d7g10",
  "/dfffdfffffffd7ffffdg15/7g31/dg33/7g133/cffffbg12/5fffbfcg10/eg34/bfffffff4fffb3g12/eg",
  "10/eg246/7g11/7fffffffffbf7g59/7g39/dg17/bffeffffffffdffeg46/dfffdg18/effffffdg11/cfff",
  "de7ffffeffffff6effffeffffffefffeg13/effffdg10/7ffffd7dffffeg12/6ffff7effffeffffffdg12/",
  "effffdffffafffffbeeffffeffffffefffag13/eg28/dffffbg149/bg24/7g12/efffeg19/efffff7fff3g",
  "16/77g18/7g17/effffefffffbg48/effffbg12/effffbffffffeffffefffffag11/bf7fffffefffa7ffff",
  "2f7ffff66ff7ffffffffeg15/6g34/77ffffffeffffeg10/76g10/5fffff9fffffdff7ffbbfffff7ffff5f",
  "feg15/7feg33/7g11/3g10/5g121/dffffff7g10/dffffbf7ffffceg11/efffffefffffffff7fefffffeff",
  "ffeffffbffffffcffffbfffff3ffffff7ffff3eg10/7g29/bffffffcg29/dffffeeg17/cffffbg24/dffff",
  "f5g10/b7ffffeffffff6fffffcg10/ag18/dfffff6ffffbffffffeffffefffffbffffff6ffffefffffeeff",
  "ffeffffff7fff5fffffff7fffbfffffbf4fffffeg15/3g29/9fcg17/6g40/7ffffff77g34/dfffff7ffff3",
  "ffffd7g23/bg12/"]

/-- Packed bitset 37 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask37 : Nat := sunMask% [
  "g120/dfffdg13/7g15/5g55/5g17/5g47/eg35/6g29/eg23/77ffdg14/7ffffeeg35/effff7g17/7g17/7f",
  "ffffffffefefffff7fff7fefffaf7g11/7fff3g17/2g19/6fffffefffffeg23/7fffff6fff6fdfffffffff",
  "7fffffbg11/bfdfffbg31/dg23/7fff7g151/5g11/7g89/7fffff7g15/7fffffbffffffff7g14/7ffeffff",
  "f7g11/6g16/eg35/efffffffffeg25/6g21/7g29/efffffffefffefffffffefffffefffff7g11/d7g22/d7",
  "ffdfffff7ffffffff7ff7g13/dg17/dfffffffff7g161/aff7fffff7ffffdfffbfcfffeffeg17/7g20/bff",
  "fffffefffag13/cg279/bf7g59/7g39/5g17/bf6fff6fdfff5g49/5fff5g41/cg14/effdffffffffeg17/e",
  "fffffeffeg49/dg29/eeffffeg12/eg11/effffdg23/eg11/eg167/7g12/eg29/7g34/7g36/7g10/eg12/7",
  "g11/7g16/6fffffefffff6g11/efffff6g18/7ffffffffeg13/66ff6fefffeffeg34/6fffeg11/6fffffff",
  "efffff6fffff6fff7g11/7fffffaffffffff7g14/7g20/6fffffeg14/eg35/6g121/cffffff7g17/7ffffc",
  "eg11/efffffeg11/efffffeffffeg11/cg23/6g83/efffffeg11/cg29/dfffffdg11/7g17/dg29/dfffff7",
  "g11/dg29/7g11/7fff5g11/bfffffbf4fff1feg15/2g19/7fffff7fff8fcg65/5g51/dg25/5g11/"]

/-- Packed bitset 38 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask38 : Nat := sunMask% [
  "8g17/9g11/dfffff9ffffffeg34/afffffeg23/dfffffefffff9g17/1g11/5fffff3g41/bfffffdg17/3ff",
  "fff5g47/67fffffeg23/effffeg29/7g12/7ffffeg24/7ffff66g23/7g11/effff77g10/eg30/7ffffafff",
  "ff7fffffafffffbg11/7g41/6fffffefffffeg23/7fffff6fffffdg17/9g11/9fffffbg65/3fffffdg137/",
  "5g11/5g83/7fffff7fffff7g23/7ffffff7g10/66fffffefffff7g11/eg40/7g11/eeg29/7ffff6eg17/6g",
  "22/6g29/6fffffefffff77g10/dg11/9g11/d7ffff97g10/bffffff7g10/dg11/bfffffdg17/bg12/7g136",
  "/afffffdg11/9fffff8g29/dg41/cg251/9fffff5g23/1fffff9g11/bg29/bg71/beffff9ffffffeg17/eg",
  "58/9g11/bfffff7g11/1effffbefffffeg17/effffdg17/dg17/3fffff5g11/9g12/effff9g12/effffaef",
  "ffffeg17/effffdg11/eg23/ag137/bg35/56fffffeg11/7g17/7g28/bg11/77g16/eg17/efffffeg35/ef",
  "ffffeg29/eg18/7g17/7ffff66ffff66fffffeg11/6g22/6g23/6fffff6fffff76g22/dffffff7ffffd6ff",
  "fff7g23/eg22/dg30/eg124/8ffffff7g10/9ffffff7ffff46fffffeg10/befffff6fffffefffffeffffeg",
  "11/cg17/3fffff6g11/bg35/8g35/efffffag29/eg11/cg11/eg17/4fffff4g11/bg17/dfffff6g11/cg17",
  "/2g11/eg11/7g11/3g11/0fffff2g11/bg23/7g11/cg17/2g11/6g12/7g22/17g23/7g52/5g11/"]

/-- Packed bitset 39 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask39 : Nat := sunMask% [
  "g120/dfffdg13/bg11/dfffffbg41/bfffffdfffffbg11/bfffffdg47/6g35/6g47/efffdff7g17/7ffffe",
  "g36/effff77g16/7g17/7fffdfffffffafffff7fffffafffbg11/bf7fff7g17/3g19/6fffffeg29/7fffff",
  "6fff7fdg15/bfbfffbfffffbf9fffbf3g29/dfffff7g17/3fff3fffffffbfffffdfffbg133/5g11/7g89/7",
  "fffff7g21/bffffffff7g17/efffff7g11/eg11/effffeg33/bfeg35/6g21/7g37/7fff7fffffffeg11/6g",
  "12/7g17/7fffff7g17/7g202/bfffbfbg11/9fffbf8ffffffeg22/deg14/bg11/bg13/dg251/bg27/bf3ff",
  "fffbg11/bg29/bg11/7g35/dg18/7ffbf27ff7f1ffffffeg17/eg11/6g38/dg23/bg26/effffffffbfffff",
  "fffefffffeg52/9fffdg13/bfff9fffffbfffffffbg11/bg17/dg35/bg15/dg157/5ffffffeg23/efffff6",
  "g34/5fffff7g30/7g10/6g24/7g16/6g11/7g17/6g18/7g22/67ff7f7ffffffeg34/6g23/efffff6fffff7",
  "fff7g26/7ffbff7g29/eg11/eg44/7g121/8ffffff7g10/bffffff7ffff4g17/beg11/efffffeffffeg11/",
  "dg23/6g11/bg71/efffffag11/9g29/dg29/dfffff5g29/dfffff7g11/dg17/bg23/7g11/3fffbfffffbf0",
  "fff3f2g11/bfff3g19/7fffffffff1fdg17/ag11/eg35/1g47/7fff5fffffffbg17/5fffdfffffff"]

/-- Packed bitset 40 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask40 : Nat := sunMask% [
  "g120/dffddg13/bbfbg20/ddfdg11/9ffbbffffbbg10/bffddfdfffffbg11/bfffffdg11/effdg17/7g14/",
  "6fffffeg14/5g11/dff6ffffffffdg14/effdffeffdfffff5g15/7g17/7g46/77ffff7g11/7g17/7g11/ef",
  "ffef7fff7fafffaf3ff7ffffff3fffff7ffff7ffefffffffff2fffffffbfffffbfffbf6fffffeff7ffffff",
  "ffafffag13/7ff7ff6fff6fdfffffffff7fbfffbfbfffbfffff3f9fffbf3fffffdg23/dfffff7g11/dffff",
  "f7fff7fdfffffbg143/5ff5ffefffff7ff7g23/dg11/dffeffffffffdffffffffeffdg14/dffdffefffff6",
  "fffff7g14/77fffffaffff3fff7g13/7ffeffffff7f7efffffffe7g11/3f3ffeffbffffffffefffefeffbg",
  "11/7ffefffefffffeg23/7f6g21/7fffffffefffffffffeg11/efffffff6fff6fffffffefffffefffff6g1",
  "2/7f5fffffffff9fffff3fffff5fffffffdfffffffff3f7fffffffff9g43/9g140/57ff7fbfffafb1f3fff",
  "3ffff1dff3f0ff5fffdffffb3f7fffff1fff5g20/3fffffff6fff2g13/5g260/57fb9g11/3ffbf3fffffbf",
  "fdffbdffffbbff3ffffdffbfffffb9ffbff3ffffbffdffffffff3fff7ffffdg11/dg14/dff55g11/9fffff",
  "3f2fff6f1ff7fffffdg11/9g17/3g14/1fff5fafffafffffffcffdff7fff5fffffdfffffdfffffag11/bff",
  "dff9ffffffffdffffffffbffffffff9fffff9ffag29/ag19/dfffdffffffffdffdfbfff9fffffbffdffffb",
  "fffffbfffffbbg11/dffff9fffbg19/bfffbfffffffbfffffdfffffffffdg151/7dffff5ffdffddfdg11/5",
  "g15/7f7g23/dfffffdff5ff5g20/e9ffcff9fffff3ff7fffffff6fffffeffffff3f76ffffffff1g16/6ff7",
  "4fffffff6fff5fffffffefffff6ff7g15/7g22/67ff6fefffffedg34/6fff6g13/efffefefffff6fffffeg",
  "15/7g14/3ffbff7g17/3ff3ffffffff3ffffffffbffbffffffff2g17/ag17/eg121/cff9fff7g10/b9fbff",
  "f7ffff4dg10/8ffdffbffffffff7ffebffff9bffff6ff3ffffffffdg11/efffffeffbff7ff5g14/dfffdff",
  "fffdg11/bg13/afffffffffbffffbg17/bffaffbffffffff8fff9f9ffbbfffffffeffbffffffffdffdffff",
  "fffff9g16/d7fffffff5ff9ffdffbbfffffff1ffbbffffddfdff7ffffffffdffdfffffdg11/bff9fffff1f",
  "f7g15/5fffffffbffbbfffff3fcfff0f8ff7ffcffdffbfff2ffff7ffag11/eff3ffbff10fdg11/bffdbfbf",
  "fbfffff1ffeg15/5g19/1fffff3fffff9ffdg20/bffdffffffff3ffd5fffffffbfffffbffffffffdff5g11",
  "/"]

/-- Packed bitset 41 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask41 : Nat := sunMask% [
  "g120/dfffdg77/dg25/dg47/6g35/6g29/eg24/7g17/7g46/7fffff7g11/7g17/7g11/efffefffff7fefff",
  "ag11/7g23/2g17/bfefffffeg35/efff6g11/7fffffbg11/3fffffbf7g35/7g17/7fff7g151/5g101/7fff",
  "ff7g15/7fffffbffffffff7g23/7ffeffffffff7g11/bg44/efffffeg23/7f6g21/7g29/efffffffefffef",
  "ffffffefffffefffff7g24/bfffffbfffff7g17/3g206/affbfffffbffffffffbfeg45/bfffffffefffag2",
  "75/7g17/bf7g21/7g37/7fff7g31/dfff5g17/3f6fff6f5g53/5fff5g13/cfffff7fff5g391/7fffff7g36",
  "/7g34/7g23/ebfffffbfffff3g10/6g12/3g11/7g16/6g11/6g11/efffff6g18/7g22/67ff6feg41/6fff6",
  "g19/efffff6fffffeg15/7g14/3g23/3ff3ffffffff7ffffffffbffbffffffffag35/eg121/cffffff7g11",
  "/bfffff7ffffcg35/dfffffeg11/dg17/efffff7g17/dfffdfffffdg11/bg23/bg25/eg11/cfff9g91/dff",
  "fff7g11/dg29/7g15/5g11/bfffff3fcfff1feg15/3g19/efffffffff0fdg45/dg19/5g47/7fff5g25/5g1",
  "1/"]

/-- Packed bitset 42 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask42 : Nat := sunMask% [
  "g120/dfffdg55/bffffffbg10/bfffdfffffffbg11/bfffffdg11/eg35/6fffffeg29/6g119/7fffff7g11",
  "/7g17/7g11/efffefffff7fafffag35/2g17/bfefffffeg11/bfffbg271/5g101/7fffff7g21/bg25/efff",
  "ffffffefffffffeg12/bg44/efffffeg25/6g21/7fffffffeg47/efffff7g257/bfffaff7g10/bfffbfag1",
  "1/bg33/bfffffffefffag275/7fbg17/7g11/bfffffbfff7fffffffbg17/bg11/3fff7g31/dfff5g19/eff",
  "fef5g53/5fff5g13/cfffff7fff5g391/7g77/7g23/e9ffcffdg16/efffffeffffff3ff6ffffffffdg16/6",
  "fffcfffffff7fffdfffffffefffff6g18/7g22/efffffefffffedg34/6fff6g19/efffff6fffffeg15/7g3",
  "8/3ff3ffffffff7ffffffffbffbffffffff2g35/eg121/cg18/dg10/cg11/ag17/efffffdfffffeg11/dg1",
  "7/efffff7g17/dfffdfffffdg25/afffffffffbg25/eg11/cfffdg38/bg28/9fffffbbg10/bfffffddffff",
  "7g11/dg29/7g15/5g23/0fcfffffcfffffffff3g29/0fdg71/3fffffbg35/7fff7g25/7g11/"]

/-- Packed bitset 43 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask43 : Nat := sunMask% [
  "g120/dfffdg13/bg59/bfffffdfffffbg11/bfffffdg47/6g35/6g23/eg95/7g17/7g17/7g11/efffef7ff",
  "fffafffaf3fffffffff3g23/2g19/6fffffeg11/bfffbg13/7g257/5fffffefffff7g59/eg17/dg11/7fff",
  "ff7g21/bg61/eg17/eg17/efffffffffeg25/6g21/7g29/efffffff7fff7g19/6g251/dfffffffffag13/d",
  "fffbfcg45/bg11/bg13/dg263/bg15/bf3fffffbg11/bfff7g25/bg47/dg21/3fafffef1g59/ag11/cg27/",
  "ag17/bg35/eg49/dfffdg13/bfff9fffffbfffffffbg11/bg53/bg15/dg151/7fffff5g119/6g41/6g11/7",
  "g17/6g41/6g47/6fff6g13/eg11/6g39/bg23/3g29/2g35/eg121/cg17/bg11/cg35/dfffffeg11/dg11/e",
  "g51/bg23/bg25/ag11/9fff9fdg53/dg35/dfffff7g11/dfffffdg11/bg11/7g23/bfffbfffff3fcfff2fb",
  "g11/bfff2g19/efffffffff0fdg11/bfffffbg11/eg83/7fff5fffffffbfffffbg11/5g11/"]

/-- Packed bitset 44 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask44 : Nat := sunMask% [
  "g162/dffdg14/bg17/bffddfdfffffbg11/bfffffdg32/7g14/6fffffeg29/6g38/7g80/7fffff7g11/7g1",
  "7/7g11/efffef7fffffafffaf7g33/afffffffbg11/6fffffeg11/bfffbg13/7g257/5ff5ffefffff7ff7g",
  "47/dffffffffeffdg14/dffdffffffff7fffff7g47/eg17/eg35/eg27/eg25/6g29/eg53/7g14/5g29/dg1",
  "1/7g204/ag17/bfeg45/bg11/bg274/5ffbg17/7fffffbffdffbg17/bg17/bffdg17/dg11/dg14/dffdg12",
  "/dfffffffefffef5g71/cffdg407/dfffffdg29/7g23/dg11/5g44/6fffffeffffffff7g26/6ff7fffffff",
  "f7g17/6ff7g38/6g11/eg35/6fffeg13/eg11/6g63/bg29/ag35/eg247/dg35/afffffffffbg25/eg11/df",
  "ffdfdg14/bg38/dffffffff5ffbffdg14/bfffffdffdff7ffffffffdffdfffffdg11/bffffffff1ff7g39/",
  "af9ff7ffefffffbfffbg22/bfffff38fdg11/bffdffbffffffff1ffeg47/bg26/dg11/dffffffffbg17/7g",
  "11/"]

/-- Packed bitset 45 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask45 : Nat := sunMask% [
  "1ffff504faf504faf50ffefdf5fffd44faf524faf594fff515fbf5adfefd9cfaff04faf515fbf59dfbff24",
  "faf705faf564fef566faf7f4faff8cfafd1f19ff0408f40f0cf48f88fdffffff04f8ff0628f4ffffff351b",
  "ffadfcf495f9ff040cf41519f53519f72408f6666ef6a62af7049afcf44ffc0f0cf43f3bfff4fffc0508fc",
  "fff8fcff1dfd0ca8fc0688fc9519ff951bffadfcfc9ceaff840afc9d99fd1519ff04f8fe0628fc0408fd3f",
  "1bfdf488fefd08ff1f5ff58e8ffcf68ff44fcffcf5fffd048ff7ffffffa60ff5fffffff5fff494ffff440f",
  "f4440ff4f51ff704ffff44fff6040ff5040ff5f62ff61d1fff1ff9f50c28f40d28f5fffffffd3dfd5cecf4",
  "1cf8f48f29f51d3bf5adfcfc1d79ff0c28ff0c28f41d39f72c29f60c28f40c28f51c2af4fc28ff4c6cff5f",
  "1df50f19f5ffffff0ff9fcf51dfd04b9f4aefbfe85f9f5151ff5a5fdf41579ff0f39f48c99fc1719f7ffff",
  "ff263bf6f419ff0f1ff4f7f9f48c99fe9f99fffc88fcfd88fcafaafefd9dff8c88fe8c88fc8d89fddddffd",
  "bdfcfd9ce8ff8c88fc9c88fc9db9ffdc88fe9c88fcccccfdfffffffc88fc9d99fd1f19fdffffff054ff40f",
  "8afcf55dfd0d88f60508f4ffabff151bf5a5fcf41568ff05acf40708f49d9fff0508f68d88fc454cf7458a",
  "f4f508f40f0cf47f3bf7d519f74408f64f88fef51dff44f8f66448f6d409f7559ff7f5fdf7f468fff408ff",
  "cc88f6ffffff4409f644c8f6f508f7440af6f408f64c89f6bf19ffa62af6ffffff1f88fcfd9dfd4488f405",
  "08f48409f5359bf5a5fdfc54f8ff04fff4f428f4b73bff0648f6040ff40508f58c8bfcfc09ff8f88fc5f5d",
  "f51c28f4ffffff0f8ffcf55dfd0488ff04faf48419f5151bf5a5fcf49ce8ffffffff04f8f41519f7042ff6",
  "262bf6f418f504fff4f62afefc08f49f9bfdf6fff4f41bf4cffffff59ffd8cdbf4841bf4941bf5ffffffa5",
  "fff4947bff8f1bf4a43bff951bf7a63bf6841bf4841bf5fffffff41bfc8c1bfcbf99f5f4a8f684fff4ffff",
  "fffd9dfd8688f58f88f486f9ffffffffaffcf594e8ff848ff484f8f4959ff7f48cf6848df48488f584faf6",
  "f488f4cc88f41f39fd3f3bff1f19fd1fd9fdfdfdfd1dd9ff1d19fdfd1bfdffffffbdfdfd1d79ff1f19fd9d",
  "19fd1d19ff1d19ff5dfdfdfd19fd3d3bfdfd59fd9d99fd1f1df5ffffff1719f5ff99fdffffffd599f5555d",
  "f5ffffff959bf5bffdf515fbff1519f51d5df5373bf7373bf71519f51599f5151bf7ffffff1d19f53ffff7",
  "040ffff529f48f88fcfd1dff068cf40408fc840ff5555ff5adfcfc14f8ffffffff4408f515f9f7ffffff44",
  "0ff4a448f536aaf6fcfcf40c08f49f99fdbd88fcffffff9f88fdfd9ffd9f88fcbfaafe9d89ff9d9bfdbdfc",
  "fc9de8ff9d88fc9d8ffc9f99ffddccfeffffff9daafd9d8bfcfd88fc9ff9fdff1bf5ffffff040af40f8afc",
  "f51ffd048ff404fbf4f51bf5151bf5a5fef4146aff050af4f45ef4151bf7840bff040af4040ff52f0af4f4",
  "0ef4fc0af41f19f58c88fc0408ff1ff8fcf7ffff0488ff0408fca50bf5555ff5a5fdf41468ff140ff41408",
  "f4373bff8408f60c48f4f609f5040afff418f40c88f4ff3bffff0bfcff4dfeff89fcff1dfdffc9fcff3bg1",
  "0/9bfdfffdfcfff9ffff09fcff09fdff99ffff89ffff6bffff0bfdff7ffdff6bfeff09ffbf3bf78448f495",
  "08f5afaafef55ffd8488f48f08f49409f5d55ff5b5fcf49468fffffffff588f49d9fff8408f68408f4a62f",
  "f7844af4g12/bfbfff8c88fdcc88fccfccfcff9dfd8c98fcaeaefe8c89fdffffffadfcfc9ce8ff8c88fc8c",
  "88fc9f99ffafbafe8c88fcbeaafffffffffd99fdffffff5f19f55d19fd5d9df5fffbfffdfdfd5d99fd5d19",
  "f5dd19f5fd1ff5fdfdf55d79ffdd1df55d1df5fd19f75d19f75d1df75d99f5fffffffd19f55d19f51f5dfd",
  "1f08f4f40ff45fcffcf55ffd1f8ff43409ffb429f555fbfff5fcf49468ff3f2aff1409f41519f7141ff637",
  "2af61448fd54faf4f5f9f41c4cf41f19fd0f08fc1519fdff8cfcffffff04ccfc2409fe840dfdffffffa5fd",
  "fe1468ff4408ff0429fc1519ff040cff0408fc4418fdcc8afcf408fc0d08fe1f1ff7373bf71d1bf71ffbff",
  "f51fff159bf7551ff7951bf7ffffffb5fff7157bffffffff9d9bff151bf7151bf7551bf7351bf7151bf7f5",
  "5ff79f1bf7fffbffffabff8c8dfcdffdfcfd9dfdfdcdffcc89fc8ca9fd9dfbfdadfdfc9ce9ff8d89fcfc89",
  "fc9db9ff8c8bfeac8bfc8c89fd9c8bfcfc89fc8c8dff1f19f5ffffff0548f42f88fcffffff0588f40788f4",
  "8509f5151ffdb5fcf41568ff0d08f42509f41f19ff4d4df62508f44f4cf5050af4f54df40d8ff67ffff744",
  "fcf404f8f42ffbfef5fdfd66feff0cfaf48ffff715fbf5a5fcf494f8ff06f8f415f9f51df9f704f8ff0ff8",
  "f644f8f564fff4f5f9f50cf8f43f7ff59cg10/1ffffcfd9ffd168ff4ffffff948ff5151ff5b5fff414ffff",
  "340ff4160ff4179ff714fff6160ff6348ff756cff4f60ff41c0ff4"]

/-- Packed bitset 46 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask46 : Nat := sunMask% [
  "1ffbf504faf504faf50ffafdf5fffd04faf504faf584fbf515fbf5adfefd9cfaff04faf515fbf59dfbff04",
  "faf704faf544fef526faf7f4faff8cfafd1f19ff0408f40f08f48f88fcffffff04f8ff0408f4ffffff151b",
  "ffa5fcf41579ff0408f41519f51519f70408f6666ef6262af7040af4f44ff40f08f43f3bfff4fffc0408fc",
  "fff8fcff1dfd0488fc0408fc9519ff151bffa5fcfc9ce8ff0408fc9d99fd1519ff04f8fe0408fc0408fd1f",
  "1bfdf408fcfc08ff1f1ff58c8ffcf40ff44fcffcf5fffd048ff4ffffff840ff5fffffff5fff414ffff040f",
  "f4040ff4f51ff704ffff04fff4040ff5040ff5f62ff61d1fff1ff9f50c28f40c28f4fffffffd3dfd4cecf4",
  "0cf8f48f29f51d3bf5adfcfc1d79ff0c28ff0c28f41d39f70c28f60c28f40c28f50c2af4fc28ff4c6cff1f",
  "19f50f19f4ffffff0ff9fcf51dfd0499f4aefbfe84f9f5151ff5a5fdf41479ff0f19f48c99fc1519f7ffff",
  "ff263bf6f419ff0f1ff4f4f9f48c99fc9f99fdfc88fcfc88fcafaafefd9dff8c88fc8c88fc8c89fddddffd",
  "adfcfc9ce8ff8c88fc8c88fc9d99ff8c88fe8c88fcccccfdfffffffc88fc9d99fd1f19f5ffffff050ff40f",
  "88fcf51dfd0588f40508f4ffabff151bf5a5fcf41568ff0508f40508f49d9fff0508f68d88fc454cf5050a",
  "f4f508f40d08f47f3bf75519f74408f64f88fef51dff44f8f64408f6c409f7551ff7f5fdf7f468fff408ff",
  "4408f6ffffff4408f64408f6f408f7440af6f408f64c08f61f19ff262af6ffffff0f88fcfd9dfd0488f404",
  "08f48409f5151bf5a5fcf414f8ff04fff4f408f4373bff0408f6040ff40408f58c8afcf408ff8f88fc5f5d",
  "f50408f4ffffff0f8ffcf55dfd0488ff04f8f48409f5151bf5a5fcf49ce8ffffffff04f8f41519f7040ff6",
  "262af6f408f504fff4f62af6fc08f49f9bfdf4fff4f41bf4cffffff51ffd849bf4841bf4841bf5ffffffa5",
  "fff4947bff8f1bf4841bff951bf7a63bf6841bf4841bf5fffffff41bf48c1bf49f99f5f488f484fff4ffff",
  "fffd9dfd8488f48f88f484f9ffffffffaffcf494e8ff848ff484f8f4959ff7f488f68488f48488f584faf4",
  "f488f48c88f41f19fd3f3bff1f19fd1f99fdfdfdfd1d99fd1d19fdfd19fdffffffbdfdfd1d79ff1f19fd1d",
  "19fd1d19ff1d19ff5dfdfdfd19fd1d1bfdfd19fd9d99fd1f19f5ffffff1519f5ff99fdffffff1599f5555d",
  "f5ffffff151bf5bffdf515f9ff1519f51519f5373bf7373bf71519f51519f5151bf5ffffff1d19f53ffbf7",
  "040ffff408f40f88fcf51dfd0488f40408f4840ff5555ff5adfcfc14f8ffffffff0408f415f9f7ffffff04",
  "0ff40408f5262af6f4f8f40c08f49f99fd9d88fcffffff9f88fcfd9ffd9d88fcbfaafe9d89ff9d9bfdbdfc",
  "fc9de8ff9d88fc9d8ffc9d99ffddccfeffffff9d88fd9d8afcfd88fc9ff9fdff1bf5ffffff040af40f8afc",
  "f51ffd048ff404faf4f51bf5151bf5a5fef4146aff040af4f44ef4151bf7040aff040af4040ff50f0af4f4",
  "0af4fc0af41f19f58c88fc0408ff0ff8fcf7ffff0488ff0408f48409f5555ff5a5fcf41468ff040ff40408",
  "f4373bff0408f60408f4f408f5040afff408f40c08f4ff3bffff09fcff4dfcff89fcff1dfdff89fcff3bg1",
  "0/1bfdfffdfcfff9ffff09fcff09fcff99ffff09feff2bffff09fdff5ffdff2bfeff09ffbf3bf78408f484",
  "08f4afaafef55ffd8488f48f08f48409f5d55ff5a5fcf49468fffffffff408f49d9fff8408f68408f4a62f",
  "f7840af4g12/bfbbff8c88fc8c88fccfccfcfd9dfd8c88fcaeaafe8c89fdffffffadfcfc9ce8ff8c88fc8c",
  "88fc9d99ffafaafe8c88fcaeaafffffffffd99fdffffff5f19f55d19f55d19f5fffbfffdfdfd5d99f55d19",
  "f5dd19f5fd1ff5fdfdf55d79ff5d19f55d19f5fd19f75d19f75d19f55d19f5fffffffd19f55d19f51f19f5",
  "1f08f4f40ff45fcffcf51ffd1f8ff41408ff9409f515fbfff5fcf41468ff3f2aff1408f41519f7140ff636",
  "2af61408f514faf4f4f8f41c08f41f19fd0f08fc1519fdff88fcffffff0488fc0408fc8409fdffffffa5fc",
  "fc1468ff0408ff0408fc1519ff0408fe0408fc0408fd8c8afcf408fc0c08fc1f1bf7373bf7151bf71ffbff",
  "f51fff159bf7151ff7951bf7ffffffb5fff7157bffffffff9d9bff151bf7151bf7151bf7151bf7151bf7f5",
  "1bf71f1bf7ffbbffffabff8c89fccffdfcfd9dfdfccdff8c89fc8c89fd9dfbfdadfdfc9ce9ff8c89fcfc89",
  "fc9d99ff8c89fe8c89fc8c89fd8c8bfcfc89fc8c89ff1f19f5ffffff0508f40f88fcffffff0588f40508f4",
  "8509f5151ff5a5fcf41568ff0508f40508f41f19ff454cf60508f44f4cf5050af4f54cf40d0ff47ffff744",
  "fcf404f8f42ffafef5fdfd66feff04f8f48ffff515fbf5a5fcf414f8ff04f8f415f9f515f9f704f8ff0ff8",
  "f404f8f504fff4f5f9f50cf8f41f1ff59cg10/1ffffcfd9ffd148ff4ffffff940ff5151ff5b5fff414ffff",
  "140ff4140ff4151ff714fff6140ff4140ff5544ff4f40ff41c0ff4"]

/-- Packed bitset 47 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask47 : Nat := sunMask% [
  "5fffff56ffffc6ffffcffffff7fffff7ffffeefffffeg22/46ffff57g11/eg16/e6g10/efffff7fffff57f",
  "fffcfffffeg12/7ffffceg28/46g16/76ffffeffffff7ffffceg23/6fffff7g53/6g11/7fffff6g23/eg17",
  "/efffffeg29/eg22/eeffffeg47/5fffff5g29/dfffffcfffffdg17/4fffff4g11/7fffffcfffff5fffffd",
  "g17/7fffff5g11/dg17/efffffcfffffdg12/7g10/eg17/eg11/eg11/ceffffdffffffeg10/eg17/eeffff",
  "cg23/ceffffdg11/deg10/dg12/effffdg17/cfffffdg17/cg11/dg17/cg17/dfffffcfffff5g17/4g12/7",
  "ffffd7ffffdffffff7g16/dfffffdg23/dg11/dfffffdg11/d7g23/eg23/7g11/eg17/6fffff6fffff7fff",
  "ff7g17/7fffffefffffeg10/5fffffdeg34/ceffffdg12/eg10/eg11/7fffffeg11/ceg11/effffdg35/dg",
  "29/dg23/dfffffdg17/dg17/cg23/cg35/cg17/dg11/cg23/7fffffdfffffdg47/5g17/5g35/dg11/dg59/",
  "dg23/dfffffdg11/dg11/56fffff7ffffcg17/ceffffdg18/eg17/7g10/cg12/6g10/4fffffdg17/dg53/d",
  "g11/dg17/dg29/c6ffffeffffff7g10/ceg23/6g11/7g10/dg11/7fffffeffffffefffffeffff5g11/eg23",
  "/ceg10/dg23/5g11/dg24/effff4eg131/6ffffdfffffeffffff7fffff7ffffcfffffdeg17/6g23/6ffffc",
  "g11/c6g23/effffceffffdg18/effffdg18/efffffeg22/cg35/5fffffdg23/dfffffdg41/dfffffdfffff",
  "dg17/5fffff5fffff5ffffff6ffffdffffff7g11/efffffeg40/56g10/57fffff6g11/eg130/77g10/dfff",
  "fff7fffff7g10/dg29/dffffff7g16/7fffffd7g10/dg42/efffffeg17/eg41/efffffefffffeffff7g11/",
  "cfffffeg17/eg29/4fffff6g17/efffff5fffffcg11/cfffff7fffff5fffffcg23/eg11/dg17/4fffffdg1",
  "1/5fffffcfffff5fffffeg11/4g36/7g11/eg17/6fffff6fffff7fffff7fffffeg17/efffffefffffeffff"]

/-- Packed bitset 48 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask48 : Nat := sunMask% [
  "7ffffff7g10/effffff7fffff7fffffefffffeg22/eeffff7g12/eg28/efffff7fffff7fffffefffffeg12",
  "/7fffffeg28/eeg16/77g16/eeg83/eg11/7fffff6g23/eg23/eg53/eg58/7g59/efffff6g17/efffff7g1",
  "61/eg23/eg23/eg65/eg53/eg23/efffff7g30/7g179/eg11/7g23/efffffeg10/7g41/eg41/7fffffeg11",
  "/eg149/eg353/77g29/eg41/7g23/6g10/7g143/effffff7g70/7fffffeg17/7g11/eg24/eg34/7g36/eff",
  "ff7g132/7g23/7g11/eg41/6ffffeg11/e6g142/7g107/7fffff7g24/7g70/7ffffff7g142/77g23/7g47/",
  "7g77/eg71/efffffeg16/efffffeg47/eg23/eg11/eg17/7fffff7fffffeg53/eg17/7fffffefffff7g17/",
  "eg36/7g41/7fffff7g40/"]

/-- Packed bitset 49 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask49 : Nat := sunMask% [
  "7fffff7fffffefffffeffffff7fffff7ffffeefffffeg22/eeffff7g12/eg28/efffff7fffff7fffffefff",
  "ffeg17/eg29/eg17/7g17/eg84/eg11/7fffff6g47/eg29/eg23/eg58/7g59/efffff6g23/7g23/7g137/e",
  "g47/eeg41/eg22/eg23/eg59/7g17/7g30/7g161/eg35/efffffeg10/7g83/7g17/eg149/eg23/eg35/eg2",
  "93/77g29/eg41/7g23/eg10/7g150/7g10/eeg35/7g22/7fffffeffffffefffffeffff7g11/eg23/eeg76/",
  "7g150/7fffff7g11/eg41/6g17/eg28/eg113/7g107/7g30/7g220/77g23/7g125/eg71/efffffeffff7g1",
  "1/efffffeg17/eg29/efffff6g23/7fffffeg11/efffff7fffff7fffffeg23/eg29/eg17/7g11/7fffffeg",
  "11/6g36/7g41/7fffff7g40/"]

/-- Packed bitset 50 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask50 : Nat := sunMask% [
  "g25/7g11/efffffeg23/efffff7g11/eg40/7g77/7g102/eg11/7fffff6g47/eg53/eg118/efffff6g23/7",
  "g29/7g131/eg23/eg23/eg65/eg53/eg29/7g48/7g137/eg23/efffff7g35/eg52/eg29/eg29/eg149/eg8",
  "9/eg263/7g11/eg60/7g23/eg10/6g150/7g11/eg58/7g12/efffffeg119/eg226/eg30/eg53/eg58/7g10",
  "7/7g30/7g220/7g18/7g131/efffffeg59/efffffefffffeg16/efffffeg83/eg11/eg11/7fffffeg53/eg",
  "17/7g11/7fffffeg11/eg48/eg23/efffff7fffff7g23/efffffefffffeffff"]

/-- Packed bitset 51 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask51 : Nat := sunMask% [
  "g25/7g11/efffffeg23/6g17/eg17/eg22/5g59/5g17/7g17/dg24/6g59/6g11/7fffff6g41/efffffeg53",
  "/eg58/7g35/eg23/7fffffeg11/7g11/7g84/7g53/eg22/eg23/cg23/eg17/dg11/dg35/efffffdg17/cg1",
  "1/dg35/dg53/dffffff7g46/dg54/eg53/6fffff6g41/eg16/dg35/cfffffdg23/eg11/7g17/cg53/dg59/",
  "dg35/eg23/cg35/cg29/cg83/5g125/dg23/dfffffdg23/56g10/eg17/cfffffdg36/7g23/eg10/6g23/dg",
  "65/dg17/dg30/eg11/7g10/deg23/6g11/7g10/dg11/7g12/efffffeg119/eg160/cfffffdg59/cg24/eff",
  "fffeg23/eg23/efffffeg58/5g29/dg47/dg11/dg17/7g23/dffffff7g58/dg11/d7g148/77g10/dffffff",
  "7g16/dg29/dg29/dg54/eg23/eg41/efffffefffffeg16/efffffeg17/eg29/4fffff6g29/cg11/eg11/7f",
  "ffffeg23/eg11/dg17/4g17/7g11/5fffffeg11/6g66/7g11/7fffff7g40/"]

/-- Packed bitset 52 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask52 : Nat := sunMask% [
  "1ffff71ffbf5affaff1ffffdf7fffd57fbf5aefafdbefffffffff7fffefdfffbff66fef75ffbf59fffff6f",
  "feg14/6ffaf7fffbffeffffd3f59ff1f49f6afeefe8fd9ffffffff0ffcff0ff8f7ffffffff7ffffffdfeff",
  "fbff4f6cf6ffffff3f7bf76f48g10/7ff70ffafeff4ffeffffff7ffffff6fffee7effefffffcffdffd4efe",
  "fd47ceg17/efcfefeffc6fefcdffffd57ffff4ffffeffffff57dfff7fffffffcefeffcfffbfdffdbefffdf",
  "eaffeg11/deeg10/ae8ffdg11/cffffffeecffdefbffdffdfffeg11/bf9ffdafcffdfeaffeffdfff3ffbff",
  "3f2ffeg14/3fff7ffef73ffbffafabffff3g11/7bff7f7fff6ffaf6bf7bf76ffbf7ffffff3f3bf73f6af6f",
  "f3bff6f6fffff1df5ff39f5fffffffff9fcf71dfdfef9f5fffbfffffbfdf73ff7f7fdf6f7fbfffffffffeb",
  "9fcf759f7g13/719ffff5ffffff9fffeddfe9f9dfffe8dfcffaefeafaffeff9dff9ffdff8f8cfdcf8dfdff",
  "fffffffcfdfeeeffeeecfcbffdfd9ffdffdffcfeffffffdfddfdfffffffefcfcffddfddffdfdffffffef6f",
  "f64fcfffff5ffd4ffcf74fecf7ffeg12/cf4ffffffffecf54ffcf4dfdfffff5ff6g17/4ff4ef47f4dg15/7",
  "bbf75f99fff71dffffffff77d9f7df9ffff7bff7ffffffff7bffffffffdff9f7g20/5bff5f5bf7ff19f77f",
  "fff7ff1ffffe3ff6ffffff5f9ffcffffff66fff7cf9ffdcf9ffdf7bffffffffdf6g11/e3ff5ffffff4f5ff",
  "eg12/cfdffcfedfffffffff5f5dff1f29ffffffff2f8ffff75fff57f9ff07fbffcfffffbf3ffff7fdffffe",
  "bg11/dff1759ff4f2g10/719ff8fffffff2bffff4dff9fbbfdfffff5fffff7dg11/9ffbfddffff59fbbg13",
  "/5ff7fffdf7ff5ffffffff7bf7ff3bf7ffffffdffffdffffffff3bffffffffbff9f5fffbfeaffff7ffffff",
  "fffdfd8ff9fd8ffff58ff9g11/dfffffbffcffff5cffff4dffffffffdf6ffffffbff9f78ffbfffff9fffff",
  "df41f3bfdffffffff7fff1fd9ffffffff7fffff1f99g17/dffff7fff5f5dfdffb9ff5f5dffdf19g10/1dfd",
  "3f7bfdff59fdffffff9f9ffdffffffbfbbffff9bfdffffffdff9fddfddfdffffffffbffffffffdfffbffff",
  "ffffdffdfdbfffffffbbffffffff9f99fd9g13/ddfd3fffff164ffff77fffcf89ffff3dff0ffcff0688fff",
  "eaffff7fffffffcfffffafffffffff73bff17f9g14/bf59ffffeafffefcff6f4dff9ff9ffbf99fdffffffd",
  "f99fdffffff9ffdfdffffff9f9dffbfbffffffdfffffbffffffff9fbffffff9ffdfddffffffffbfbffd9fd",
  "bfdffddfdffffffff5bf5ffffffb66ff63febfff75ffd16ffff16fbf7fffbffbffffff7fff5f66aff57fef",
  "4f67ef41f5ff7dfcbffffffff575ff53f4af5fe4ef4fe6ff61f99fffffffff6aeff1ff9fcffffff07f8ff0",
  "6f9fdafbbfff7fffff7fdfff7fbff57dffdfea8fc37fbffcfcffefffffff7ddfd0feaffffffff7fdfffff3",
  "bffff9ffcff7ffeff99fcff7ffffff9fdffbbg19/dfffbffff5dfdff79fdffd9ffffb9g16/7ffdfffbfeff",
  "5dffbffbf7be49f4ff2af7fffffff7fffddef8ff9f89f59e89fffffffff7fdffffeafffffffff7f8f7dfff",
  "ffff08ffffffffb73ff79f4af5g14/bfffbe89fdeeaafeefcdfcfffdfdaef8ffaefeffee89g13/cfeeafff",
  "ecefcfea8fcffd9ffffbbffffffffbffbg10/99fdffffff7f3ff75f3ffdffbff7g12/5fffff5fffffdf9ff",
  "fff3ff7fffff5ff7ffffffff7ffbff5ff5fff5f3ff7ffffff5f9ff5ffffffff1ff57f5ff5ffffffbf09f4f",
  "76ff6dfcffef77ffd9ffff5bef9ffbebdfffffffff7fcf4feeag20/dffff6ffffff9779fddffaf5fff9fdf",
  "ecdg122/9f1ff7f7g10/1ffffff75fff17ffff57fff7dfdg10/7fff7g12/9fbg21/371ff71f5ff7fffff7f",
  "f7ff7fffbffffffffaeffffdffdffff9dfdfffdffcedffdffffffbffffffffdfffeffffcfcffdffedffbff",
  "bffdf9bg21/eabffefcdff5f5dfdffffffaf7afe2fdffcffffff4ffcff0f98ffaf99fdff3ffffffcfeff7a",
  "ff4f7cfd2f39fcffffff4f5dfeffffffff5dfd0ffafcff5dfcefdffe7ffff77ffff6affff62ffffeffffff",
  "6fffff2fffff8fffffbffff7fffff4ffffff4ffff41ffff5fffff74g11/5ffff56ffffeffffff6ffff43f7",
  "ff7g12/5ffffdff9ffd37g10/9f9fffb73ff7f7fffdf7ffff7f5fff173ff557fff7dffff7ffffff3f9ff7d",
  "fdffdff3ff57f7ff5"]

/-- Packed bitset 53 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask53 : Nat := sunMask% [
  "1ffff71ffbf5affaff1ffffdf7fffd57fbf5aefafd9efffffffff7fffefdfffbff66fef717fbf59fffff6f",
  "fef7g12/6ffaf7fffbffeffffd1f59ff1f49f6afeefe8fd9ffffffff0ff8ff0ff8f7ffffffff7ffffffdfe",
  "fffbff4f6cf6ffffff3f7bf76f48g10/7ff70ffafeff4ffeffffff7ffffff6fffee7effefffffcffdffd4e",
  "fefd47ceg17/efcfefeffc6fefcdffffd57ffff4ffffeffffff57dfff7fffffffcefeffcfffbfdffdbefff",
  "dfeaffeg11/daeg10/ae8ffdg11/cffffffeecffdefbffdffdfffeg11/bf9ffdafcffdfeaffeffdfff3ffb",
  "ff3f2ff6g14/3fff7ffef73ffbf7afabffff3ff7ffffffff7bff7f7fff2ffaf63f7bf76ffbf7ffffff3f3b",
  "f73f6af6ff3bff6f6fffff1df5ff39f5fffffffff9fcf71dfdf6f9f5fffbfffffbfdf73ff7f7fdf6f77bff",
  "fffffffeb9fcf759f7g13/719ffff5ffffff9fffeddfe9f9dfffe8dfcffaefeafaffeff9dff9ffdff8f8cf",
  "d8f8dfdfffffffffcfdfeeeffceecfc9fbdfd9ffdffdffcfeffffffdfddfdfffffffefcfcffddfddffdfdf",
  "fffffef6ff64fcfffff5ffd4ffcf74fecf7ffeg12/cf4ffffffffecf54ffcf4dfdfffff5ff6g17/4ff4ef4",
  "7f4dg15/73bf75f99fff71dffffffff77d9f7df9ffff7bff7fffffff77bffffffffdff9f7g19/71bf75f5b",
  "f7ff19f77ffff7ff1ffff63ff6ffffff5f9ffcffffff66fff7cf9ffdcf9ffdf7bffffffffdf6g11/63ff5f",
  "fffff4f5ff6g12/cfdffcfe9fffffffff5f5dff1f29ffffffff0f8ffff75fff17f9ff07fbffcfffffb73ff",
  "ff7fdffffebg11/dff1759ff4f2g10/719ff0fffffff2bffff4dff9fbbfdfffff5fffff7dg11/9ffbf5dff",
  "ff59fbbg13/5ff7bffdf7ff5ffffffff7bf7ff3bf7ffffffdffffdffffffff3bffffffffbff9f5fffbfeaf",
  "fff7fffffffffdfd8ff9fd8ffff58ff9g11/dfffffbffcffff5cffff49ffffffffdf6ffffff9ff9f78ffbf",
  "ffff9fffffdf41f3bfdffffffff7fff1fd9ffffffff5fffff1f99g17/dffff7fff5f5dfdffb9ff5f5dff5f",
  "19g10/19fd3f7bfdff59fdffffff9f9ffdffffffbfbbffff9bfdffffffdff9fddfddfdffffffbfbfffffff",
  "fdfffbffffffffdffdfdbffbffffbbffffffff9f99fd9g13/ddfd3fffff160ffff77fff8f89ffff3dff0ff",
  "cff0688fffeaffff77ffffffcfffffafffffffff73bff17f9g14/bf59ffffeafffefcff6f4dff9ff9ffbf9",
  "9fdffffff9f99fdffffff9ff9fdffffff9f99ffbfbffffffdfffffbffffffff9fbffffff9ffdfddfffffff",
  "f9fbbfd9fdbfdffddfdffffffff5bf5ffffffb66ff63febfff75ffd16ffff16fbf7fffbffbffffff7fff5f",
  "66aff57fef4f67ef4175ff7df4bffffffff575ff53f4af5fe4ef4fe6ff61f99fffffffff6aaff1ff9fcfff",
  "fff07f8ff06f9fdafbbfff7fffff7fdfff7fbff57dffdf6a8fc37fbffcf8ffefffffff7ddfd0feafffffff",
  "f7fdfffff3bffff9ffcff7ffeff99fcff7ffffff9fdffbbg19/dfffbffff5dfdff39fdffd9ffffb9g16/7f",
  "fdfffbfeff5dffbffbf79649f4bf2af7fffffff7fffd9ef8ff9f89f59e89fffffffff7fdffff6affffffff",
  "f7f8f79fffffdf08ffffffffb73ff79f4af5g14/bfffbe89fdeeaafeefcdfcfffdfdaef8ffaefeffae89g1",
  "3/cfeeafffecefcfea8fcbfd9ffffbbffffffffbfbbg10/99fdffffff7f3ff75f3ffdffbff7g12/5fffff5",
  "fffffdf9fffff3ff7fffff5ff7ffffffff7ff3ff5ff5ff75f3ff7ffffff5f9ff5ffffffff1ff57f5ff5fff",
  "fff9f09f4f72ff6dfcffef77ffd9ffff5bef9ffbeb9fffffffff7fcf4feeag20/dffff6ffffff9779fddff",
  "af5fff9fdfe4dg122/1f1ff7f7fff7ffffff1ffffff75fff17ffff57fff7dfdg10/7fff7g12/9fbg21/371",
  "ff71f5ff7fffff7ff7ff7fffbffffffffaeffffdffdffff9dfdfffdffcedffdffffffbffffffffdfffefff",
  "fcfcffdffedffbffbffdf9bg21/eabffefcdff5f5dfdffffffaf7afe2f9ffcffffff4ffcff0f98ff8f99fd",
  "ff3ffffffcfeff7aff4f7cfd2f39fcffffff4f5dfeffffffff5dfd0ffafcff5dfcefdffe7ffff75ffff6af",
  "fff62ffffeffffff6fffff2ffff78fffffbffff7fffff4ffffff4ffff41ffff5fffff74g11/5ffff56ffff",
  "6ffffff6ffff43f7ff7g12/5ffffdff9ffd37fff7ffffff9f9fffb73ff7f7fff5f7ffff775fff173ff557f",
  "ff75ffff7ffffff379ff7dfdffdff3ff57f7ff5"]

/-- Packed bitset 54 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask54 : Nat := sunMask% [
  "5fffff5fffffefffffdffffff7ffff57ffffeefffffeg28/7g29/eg11/efffff7fffff5f7ff7effffecg11",
  "/5fffffcg13/7g17/effeg12/7f7g15/cffffeg25/7effefffffcg11/dg25/efffffefffcfffffff7g47/e",
  "fffdfeaffeg25/ebffdg11/effffffeeeffdefbg45/7fffff7f6g17/bfff7ffff7ffffffffbfffff3g11/7",
  "fffffffff6ffff6ff7ff7fffff7g14/6ffeg14/7ff5ff7ff5g11/dffbg20/dff3ff7fffffff7g12/bffff7",
  "7g23/7g15/dfbffffefffeffbffeefbffeffbfffdfffffcfffffffbffdg13/effffeefffcg12/dffffeg19",
  "/efffcfffffdg12/ef6fffdg11/dfffffefeg20/effffffffeffdfffff6ffffffff7ff6g20/effc7g18/7b",
  "ff7dffffff7bg17/bfffffbff7ffffffff7g39/dg16/7ff3ffffe7ff6g11/cg11/7ffbffffffffdffbg10/",
  "7g15/7g11/eg19/eg10/5f7fffdfeg11/bfffffffff57g18/3g11/eg16/77fff7f2g15/cfffffffeffffff",
  "fffdfbffdg11/7dg17/dfffffffbg14/7g20/7ff7ff3ff7g35/7ffffffeffff7g12/dfffffcg35/eg16/7g",
  "32/bg15/dg19/bg27/dfffffffbg45/dg22/dffffffdffffdg66/dg16/dffffff5fefffff7fffdg11/5fff",
  "ffdfeg75/7g23/dfbffdg50/bg27/dffffdfffffdffffffff7ff5ffffffff7ff7g18/deg21/7fe6fffdfff",
  "fcfffff6ff7ff7dfeg17/6ff5fefffcfeffff5fbg10/6affffffffdffffff77ffffceffffffbg16/7g12/a",
  "ffef7ffffdfeffeg24/7g16/cff7ffeffbffcg11/dffbg47/bg20/dfffffeg13/e6ffcff6g10/7ffffdfff",
  "ffdfeffffeg18/eg10/7g12/6g15/df6ffdg14/bfffffeffdefbffefffffdg35/effffffffeffcffaffeg4",
  "4/bfff5f7ffdffbff7g12/dfffffdfffffffbfffff3ff7fffff7ff7g50/d7ffff5ffffffff6ff6ff7ff6df",
  "fffef7ffffdffff7fefffffebg14/6feeg21/dffff6g17/7fffffffeg124/dfbff7f7g10/dffffff7ffff5",
  "7ffffdg65/df7ff7g11/7g37/eg23/effffffefffffeg11/bg22/eefffffffff5f7fffffffffef7fffeg11",
  "/5fffffeg13/3g11/7fffcfffff6fbfffffffff7f7g15/cg11/efffff7fffff7ffffeeffff6g12/7fffffe",
  "g22/6ffffffcffffc7ffff7fffff75g17/effffeffffff6ffff5g31/7g12/bffffffff7fffffff7g15/7f7",
  "fff7fffff7g17/dfffffdfffff5"]

/-- Packed bitset 55 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask55 : Nat := sunMask% [
  "1g17/1ffffff7ffff57ffffaefffffeg28/7g11/eg17/7g11/efffff3g17/8g11/0fffff0g13/7g29/7ff7",
  "6f7g15/3fffffff6g16/7g15/dfffffd6effff67eg28/efffdfffffff7ffff6g31/efffbffffdg23/deeg1",
  "1/ebffdg11/efffffffeffffefbfffffffffeg35/bfffffff7g17/bffffffff7ffffffffbfffff3g11/7ff",
  "fffffffeffff6ff7ff7eg19/7fffff7fffef6ffffffffdff7ff7g11/dffbffdfffff5g11/dg11/7g14/bff",
  "fff7g23/7g15/dfbg14/eefbfffffbfffdfffffdfaffffffffdg14/eg21/dffffeg23/efffffddffffdfff",
  "fffeffffe4g10/ddfffffefeg20/eg11/d6ffff6ffffffff7ff6g17/7ff6ff67f6g21/7fbfffffbfffffff",
  "ff77ffffffbffff7bg11/7g39/7ffff7ff7ff7ffffffff3fffff7ff7g18/6efff7ffffffffbffff7bg10/7",
  "g11/efff7ffffffeg35/df7fffdg13/afffffffffd7ffff87g10/bf3ffff7ffffffeg16/77fffcfag15/bg",
  "13/6fffbfbffdg24/9ffffddfffffffbg14/7g20/7ff7ff3ff7g30/bg11/ag16/d8ffffd8g82/dg240/3ff",
  "fff5g11/efefffffffff0fffff1feg35/7g45/bg17/dfbffdffffffbg71/bffffdg17/dffffffbefffebg1",
  "1/9effffbeg23/effffdffffcfefffeffffffdg17/bffffdfffffeffffff1fbg10/effff1ffffcfffffff7",
  "ffff06ffffffbg10/7fffff7g11/eaffef7ffffcfeffeg12/3g11/7g125/bffff7ff7ff7g13/7fffddefff",
  "f9faffffebg10/7ffffffeg10/7fff7ffffffffag15/bg29/eefffeefeffcfffffdaeffffaefffffeg15/e",
  "feeg10/eag45/7f3ff75f7g21/5fffff5fffffffbg14/7ff7g17/7g29/7ff77f7ff5ffffffff7fffffffff",
  "dfeffff7fffd9ffff5beffffffbg10/7fff7feg22/dg22/5fffffffeeg123/9f3ffff7g10/1ffffff7ffff",
  "17ffff57g64/3f7ff7fffff7ff7ff7g13/eg15/dffffffceg23/effffdffffdffeg11/bg23/efffefefff5",
  "f7fffffffffefffff6g11/4fffff6g13/3g11/7fffdfffff6f3fffffffff4f7g15/3fffffff7fffefffff7",
  "ffff77ffff7affffe2ffffeffffff6fffff2g11/bffff7fffff7ffffffdffffc7ffff7fffff74g17/7g11/",
  "6ffff4g30/37g12/bfffbfbff7f7fffff7g10/7ffffff7fff7g23/dg11/5"]

/-- Packed bitset 56 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask56 : Nat := sunMask% [
  "g138/dg11/dg35/7g16/77g17/dg24/6fffefffffeg43/efffff6fffcfffffdf7g47/efffffefffeg25/ef",
  "ffdg11/efffffffefffdfffffdg29/dfffffeg78/effff6fffff7fffff7g17/6g35/cg23/dg11/ef7g15/c",
  "g19/7g17/eg15/efffffeeffffeffffffdg16/dg18/effffcfffffdffffffdffffeffffffdg16/cfffffdg",
  "12/efffffdg11/dfffffcg22/6g11/5fffff6g11/6g23/cg19/7fff7g35/7g48/7ffff7g23/6g11/cg17/d",
  "g19/6g15/5g11/eg17/cg18/dg23/dg53/7g17/cg28/7fffff7g12/dffffddffffdg17/7g23/7fffff7fff",
  "fffdg35/eg17/dfffffcg65/cg53/dg29/7g76/dffffffdffffdg36/dffffdg18/dfffffdg16/dffffff56",
  "fffff7ffffeg11/dfffffcffffffeg35/7g34/6g23/dffffdg11/dg36/dg11/dg17/dffffdfffffdg19/6f",
  "ff6fffffff7g10/deg21/7f6fffff7fff4fffff4fffff7dg11/77ffff7ffff5fffffefefff7g13/7ffffdf",
  "fffdffffffdfffffdffffdg19/7g15/df7ffffdg17/cg11/7g16/eg11/cg11/dg35/dfffffdg29/dfffffe",
  "g36/dg71/dg24/effffeefffefffffdg12/eefffffeg15/efeg15/dg48/5g10/7g12/dfffffdg16/7fffff",
  "7g11/7fffff5ffffff5ffff7ffffffdg16/d7ffff5g18/dffffff7ffffdffffdfffffffeg15/7feg22/dff",
  "ff7ffffffd7fffffffff7fffffdfeg131/7g10/dffffff7ffffdg41/dg34/7g11/7g37/efffdg19/eg70/e",
  "ffffeeffffcg12/eg22/effffff6ffffd6g29/4g10/ceg11/7ffffeeffff6g18/eg22/6ffffff6ffff4dff",
  "ff5fffff77g17/6ffffeffffff6ffff7g61/7ffff7fffff5ffffdf7ffffdg11/7g10/dfffffdfffffd"]

/-- Packed bitset 57 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask57 : Nat := sunMask% [
  "g128/dfffffffffdfdfffffffffdfffff6g34/7ffffff7ffff76fcg23/dg16/7g21/dfeffff4feg22/efff",
  "ff6fffddffffd57ffff6g25/dfffffdg16/efffeg11/dfeg11/e9ffdg11/eg12/efbffdffffffeg25/affe",
  "ffdg11/bg17/bg17/bfffffbg21/effff7fffff7effff7g38/bg14/df79ffdfffffdg11/dg13/7g12/bffd",
  "ffdg23/dg23/dffffffffeffffffffdfffdg16/dg14/eg21/dffffeg23/dffdffdg12/efffffdfdfffffdf",
  "fddfffff4g22/eg17/4dfffffffdff6g20/cffcffcg23/bfffffbfffffffff77ffffffbfffffbg51/7ffff",
  "fffbg17/bg11/bg10/eg12/9g16/eg12/bff5g26/dffdffdg15/5fbg11/9ffff7dfffdfffff6g13/bg11/e",
  "g15/57dfff6fag15/dfffffffafffffcg33/dffffddfffffffbg14/7g23/7ffbff7g42/eg16/ddffffdcg3",
  "4/dffffffdg40/dg143/dffffffdffffdg14/bg21/dffffdffffffffbg15/dg13/dffdffffff5fdg21/dff",
  "fffcfeg39/5g35/6fcg11/9fffffffffdf9ffdffffffdffffdffffffffdg27/dg13/dg15/dfdffdffdg22/",
  "efffeffffffffdffddefffffeg23/eeffffffffcfffffcffffffdfcg17/dffdffcffefeg17/effffdffffd",
  "g12/57ffffffbg16/7fffff7fffdffaffe77ffffcfcffeg12/5g11/7fdg148/7fffdfeffffffaffffe9g17",
  "/eg14/7ffffffff8g15/dfdff5g20/9ffffeffffffdffdfffffffeffffeefffffeg17/eg12/ag11/bg23/9",
  "g15/5fbg27/5fffffff9g14/7g11/7fffff5ffdfff5fbff7g20/bffd7fdff5g18/dfdffff7fffddffffdg2",
  "3/7feg22/dg17/dffff5fffffffecg130/7g10/dffffff7dfffdfffff57ffffffdg27/dfbg27/7ffff7g11",
  "/7g26/9ffdffffffceg33/dffefffffffffdf9g23/afffefcg15/effffefffffdg12/4g13/bffffffffeg1",
  "1/dffbfffffffff4fdffeg12/5ffffdffdffcffdg15/effffeg18/6g16/7fffff6g11/45ffff5fffff76g1",
  "7/7g11/6ffff5g18/dffffdffbg17/9fffffbff7fffffff7g10/5fbffd57fff7g20/dffdffbffd7fffff"]

/-- Packed bitset 58 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask58 : Nat := sunMask% [
  "g247/efffef7fffeg30/dg12/effffe6fffcdffffd57ffff7efffeffffff5g16/eg13/efffffefffeg29/d",
  "g19/efffdfffffcg19/efffffffffdfffffeg12/6g40/dfffffdg12/7fffffeffff5fffff77g11/7g10/4g",
  "49/efffefffffdfffffdfffffef7fffffffffcfffffcg31/7fffcfeg15/efffffeeg23/cffffdg18/effff",
  "cfffffcffffffdffffeffffffdg16/eg18/efffffdg17/cffffcffffffdffff7effff6ffffff6g10/4ffff",
  "ff5ffffeg23/4g18/7ffff6eg22/eg11/7fffff7g12/eg29/effffeg19/efff6g31/efffdfffff5fffffef",
  "6fffff6fff4fffff4g11/eg17/cfeg16/dg11/eg23/cfffffdfffffeg17/4fffff5fffff7g17/cg53/dfff",
  "fdg54/dg16/dg18/eg23/cg35/cfffffdg23/cg23/7fffff7g23/dffffdg24/7ffffdffffff5g28/dg65/d",
  "g18/dffffdg18/dfffffdg23/cffffff7ffffeg17/dfffffcfffffdfffffeffffff7g16/57g58/dg59/dff",
  "fffdg17/dffffdg24/76fffeg18/defffeg17/efeg15/c5fffffdg11/76fffffffffdf6fffffeg17/7g11/",
  "7g15/dfffffdfffff5fffff7f7g15/cf7fffffffffefffffffeg11/7fffffefff7g53/dg17/dfffffdg29/",
  "dg18/eg29/cfffffdg35/dfffffdg17/cg24/efffffefffeg18/effffffeg10/effffefeffffeefffcffff",
  "fddg47/5fffff7g23/dg16/5fffff7g11/57ffff5ffffff5g11/dg16/5g24/dffffff7g33/7f7g21/7dg11",
  "/d7fffffffff7f7fff7g12/effffeg30/eg11/effffefefffffefffffffffedfffffdg11/defffffffffcf",
  "efffeg12/7ffff7g13/7g71/7fffffffff7f7fffffffff7g18/dg17/dfffffcefffddfffffeffffffeg22/",
  "defffeg12/dffffcfefffcfeg16/67fff6g18/effffeg11/dfffffef7ffff6ffff46g29/cffff5fffff4g1",
  "2/6ffffe6ffff6g18/effffeefffffdfffffeffff6ffffff6ffff4fffff7fffff77g11/5fffffeffffcfff",
  "ff5fffff7g18/dg23/deg17/6fffff6ffffdffffdd7g27/df6fffdfeffff"]

/-- Packed bitset 59 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask59 : Nat := sunMask% [
  "g307/7g11/7fffffeg47/eg53/eg118/7fffffeg23/7g60/eg77/eg22/eg23/eg23/eg29/dg35/efffffdg",
  "17/cg11/dg17/6g216/eg17/6fffff6g41/eg16/dg35/eg29/eg29/cg53/dg59/dg59/dg35/dg29/dg23/7",
  "g59/7g11/5g113/dg23/dfffffdg23/cg11/eg17/dfffffeg18/7g16/57g58/dg59/dg23/dg30/eg22/deg",
  "23/eg16/dg17/77g11/efffffeg119/eg160/cg41/dg23/cg30/eg47/effffeg11/dg47/5g29/dg59/dg41",
  "/dffffff7g136/eg18/efffffeg10/dg17/dg12/eg16/7g156/eg17/eg47/efffffeg16/eg59/eg29/cg23",
  "/efffffeg23/eg11/dg17/6g29/5fffffeg60/eg17/6fffff6g11/7g29/efffffeffff"]

/-- Packed bitset 60 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask60 : Nat := sunMask% [
  "g251/efffffeg43/efffff6fffcfffffdf7fffffeg47/efffeg29/dg23/dfffffcg29/dfffffeg12/eg40/",
  "dfffffdg18/effff5fffff7g23/4g49/efffefffffdfffffdfffffeg17/dg53/efffffeeg28/dg18/effff",
  "cfffffdg18/dg16/eg18/efffffdg17/cffffcffffffdffff7fffff6g17/6g35/4g23/7g35/7fffff7g71/",
  "eg35/dg11/ef6fffff6fff4fffff4g29/cfeg16/dg41/dg23/efffffdg23/cg53/dffffdg54/dg16/dg18/",
  "eg23/cg41/dg23/cg53/dffffdg24/7ffffdffffff5g28/dg65/dg18/dffffdg18/dfffffdg23/cffffff7",
  "ffffeg17/dg11/dg12/7g16/57g58/dg83/dffffdg25/6fffeg18/defffeg19/eg15/c5g17/77fffffffff",
  "dfefffffeg17/7g27/dg11/5fffff7f7g15/df7g35/efff7g53/dg17/dfffffdg29/dg18/eg29/eg41/dg2",
  "3/cg30/efffeg25/eg15/efeffffeffffcfffffddg47/5g29/dg16/5fffff7g11/5fffff5g18/dg16/5g24",
  "/dffffff7g33/7g36/d7fffffffff7fffff7g132/7ffff7g13/7g81/7g11/7g61/eg45/cfefffcfeg16/ef",
  "fffeg18/effffeg11/dfffffeffffff6ffffd6g29/cg10/cg12/effffeeffff6g18/effffeffffffdg10/6",
  "ffffff6ffff4fffff7fffff7g18/effffcg11/7g43/eg17/6fffff6fffffffffdf7g27/dfefffdfeffff"]

/-- Packed bitset 61 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask61 : Nat := sunMask% [
  "g301/eg23/eg226/eg84/eg100/eg77/dg35/efffffdg17/cg11/dfffffeg11/6g71/eg144/eg17/6fffff",
  "6g58/dg41/dfffffeg17/eg29/cg53/dg59/dg59/cg35/efffffdg23/cg53/dg29/7g11/5g113/dg23/dff",
  "fffdg23/dg29/dg11/dg12/7g16/57g58/dg59/dg23/dg53/dg41/dg17/77g137/eg130/eg29/eg41/dg23",
  "/cg78/effffeg11/dg47/5g29/dg59/dg41/dffffff7g35/7g64/eg47/eg12/eg10/dg17/dg29/7g156/eg",
  "17/eg23/eg29/eg16/eg23/eg29/7fffff6g29/cg23/efffffeg23/eg11/dfffffeg11/6g35/eg60/eg17/",
  "6fffff6g47/effff"]

/-- Packed bitset 62 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask62 : Nat := sunMask% [
  "g247/eg53/efffff7fffdfffffdfffffffeg41/efffffeg33/dg23/dfffffdg95/dg18/effff5fffff7g23",
  "/5g49/efffffffffdfffffdg17/dfffffdg35/dg77/dfffffdg18/dg35/efffffdg17/cffffdffffffdfff",
  "f7effff7g17/5g35/dg133/eg35/eg17/6fffff6fff5fffff5g29/dfeg16/dg41/dfffffeg17/cg29/cg53",
  "/dg59/dg16/dg42/cg41/dg23/cg53/dffffdg24/7ffffdffffff5g167/dffffff7g34/dg12/7g16/57g58",
  "/dg83/dffffdg25/7g22/dg41/dg17/77fffffffffdg25/7g11/7g15/dg11/5fffff7f7g15/df7g35/efff",
  "7g53/dg23/dg29/dg18/eg29/eg41/dg23/cg24/efffffeg22/effffffeg17/effffeffffdfffffddg47/5",
  "g46/7g17/7g24/dg41/dffffff7g57/7g12/d7fffffffff7g143/7g95/7g11/7g109/efffffeg16/e7g22/",
  "eg16/dfffffff7ffff6ffffdg30/cffffdfffffdg12/efffffeffff7g18/eg11/dfffffeffff7ffffff6ff",
  "ff5fffff7fffff7g18/effffdg11/7g18/dg24/eg17/6fffff6ffffdffffdd7g27/dfefffdfeffff"]

/-- Packed bitset 63 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask63 : Nat := sunMask% [
  "g247/4g18/dffdfeffff4ffffcg12/effffefcefffe6dffcdffffd55dfff6cfffeffffff57dffffffffdff",
  "dffeg13/efffff6fffefffffff5fffdg13/68ffdg11/6fffffff5dff57fbff4f5fff7fcg11/6bg10/6affe",
  "7g12/caffffffff7ffffffffbffddcfffdg13/dfffdeffffeddfffffdefffcfaff5fdfff7fdfff7ffffffd",
  "ebfffdffff5feag17/bg16/59ffdfcfffffefffef5fffdfddffdfffffefdfffffffffdffbffdffdg23/dff",
  "df7fffdg17/efffffeffffffffdfffdg16/dffdffdffffffdfeffffffffdfffffdffffffdffffeffffffdf",
  "dg14/cg18/efffffdfdfffffffffdfffff4ffff4ffefffdfdff5effff65fffffffefffffeff4dfdfff4fdf",
  "f6g23/cffeg15/e6fffeffbfffffbffffeffff66effeg19/eeffffeeffffffffeg20/bfff7g12/eeg11/af",
  "feffffffffbg10/efffff5fffffd8ffffdfffffffffef4fffff4fff4ffaff5ffffffffcff6g14/dffdfecg",
  "15/dfag11/9ffff5dfffddffff4g11/ddffffeffffffdefffffffffcfffff55dfff6dag10/7bfffdffffff",
  "fbfffffeg14/6f7fff6fffffff7ffffdffffdd7fff4f79g14/6dg13/bffff7dff7ffbff6ffffffdf9g10/7",
  "dffcg18/eg17/dfffffcfeg23/efffffcfffffffffdfffffffcfffffffffdfdfffdfffffffcfffffeg28/d",
  "fffdfdffffddbffdffbg21/7fdffdffbfff5dg18/9g11/dffdg36/dffffdg12/dfdff5fffffff7g10/5fff",
  "f57ffff77fbff7ffffff5f9fffdfdfffffffff7ffff7ffffff468ffff7ffffdf9ffffdbfffdeg11/4afffd",
  "ddfffefffff55g10/5fbfff57g18/dfff7ffffffeffff6feg10/d9fffffffffdf9fffffbffffffffdfffff",
  "ffd9ffffdg11/dg10/dfbffdfffffffddg11/bfffdfdffdffdg22/efffeffbfffffbffddcfffdfcfffefd9",
  "ffdddfffdfffffedceffffddffdfffffcdfdfffdf8g10/edfffffdffdfecffffeg10/cd8fffe7ffffdffff",
  "ff7ffffddffff55fffdf7bfffdddff5ffffff54efff75fff5ffaffd77ffffcc8ff7fffffff6dfffdfdffff",
  "79ffd6eeg11/8ffeg23/dffbg11/dffdfffffeg11/dfffffdffdfffffag20/dffeffeffefffffffffcfcg1",
  "7/dfffffffffefffffff8fffffdfffffffffdfeg15/dfffffcf8g11/bfffdfdg22/c8ffffeffffffdg10/d",
  "ffffeeaffffc9ffdffffffeffffffcg12/afffdfffffefbg11/bg11/9g15/5dbffffffff7fffffffdfffdf",
  "dffff7ffffffd9ffffdfff5fffff75dfffffddff5fffff5fddfff5dbff7ffffffdf9g11/bffd7ffff7ffff",
  "ffffcff7ffffffdfdffff7fffddffffdffeffff6eg15/deefffffffffdffff5dfdff7defff7ffffffd6dff",
  "fdffff5fffffffeeff7g127/7fff7g13/7g10/77bfffffbg15/7g13/bg22/7fffffffff7f7fffffffff7ff",
  "ffffffag17/bg10/eeg29/eg17/bg10/eg11/eafffffeg15/e7fffeg18/47bffcffbffffddffdfffffe7df",
  "fff6dfffdffbfff5g19/dfff5ffffdf7dffcg12/ecfffeeefff6g13/effff6efffeffffffddffffeffff6d",
  "dffff6ffff4dffff5fdfff76eg11/effff7g11/6efff7g18/dfffffffbfffdffffdfffffff5fffffffff7f",
  "ffff755ffff7dffff5fbff557fff77ffff7ffffff779fffffdff5f7fffd7fffff"]

/-- Packed bitset 64 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask64 : Nat := sunMask% [
  "g247/eg51/efeffffe6fffcdffffd57fffffffffeffffff5g16/eg13/efffffefffeg25/efffdg11/eg11/",
  "dfffffcg35/eg78/effff7fffff7fffff7g17/7g49/efffefffffdg11/eg17/dg53/efffffeg29/dg23/df",
  "ffffdg11/effffffdg16/cg18/efffffdg17/cffffeg17/6g17/4g11/6g23/cg108/7g28/eg47/ef6g15/5",
  "g11/eg17/dg18/dg65/cfffff5g23/dg28/7g24/dffffdg17/7g19/7fff7fffff7ffffffdg35/eg23/cg41",
  "/dg23/dg53/dffffdg24/7ffffdffffff5g113/dffffdg18/dfffffdg23/dffffff7g47/7g16/57g58/dg8",
  "3/dffffdg25/efffeg19/efffeg19/eg15/cdg28/dfffffffeg17/7g11/7g15/dg11/7fffffff7g15/df7f",
  "ffffffff7g25/eg75/dfffffdg29/dg48/eg65/dg24/efffffeg22/eefffffeg17/eg16/dg47/5g46/7fff",
  "ff7g11/7fffff5g11/7ffffffdg16/dfffff7g18/dffffff7g63/7ffffffd7fffffffff7g157/7g71/7fff",
  "ffffff7g11/7g37/eg94/effffeg18/effffeg17/effffff6ffffdg30/5g10/cg12/effffeeffff6g18/ef",
  "fffeg17/6ffffff6ffff4dffff5fffff7g18/7g16/7g18/dg42/7ffff7fffff5ffffd57g16/7g10/dfffff",
  "dffffff"]

/-- Packed bitset 65 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask65 : Nat := sunMask% [
  "g247/5g59/6g11/7g17/7g35/eg11/dg17/e8g22/dffffffbg22/ebg11/ag35/bg71/bg29/bg16/59g16/d",
  "g30/bfffffdg23/dg41/dg35/eg35/dg65/eg71/eg16/7ffffffbfffffbg10/7g90/bg11/bg23/ag29/ag1",
  "1/cg17/dfffffcg17/bg11/9ffff7g53/7dfffffeg11/bg11/bfffffeg16/7g11/7g11/7g41/7g78/eg23/",
  "eg23/cg11/dg11/efffffeg77/bg23/9g11/dg95/bg11/bg28/7dg34/eeg34/7g18/dg17/eg11/9g11/9ff",
  "fffbg16/d9g41/dg11/bfffffdfffffdg22/eg23/cfffffdg23/dg29/eg17/eg17/7g11/7g11/5ffffffbg",
  "22/7ffffffaffff7ffffffcg10/6dfffffdfffff9ffffeeg11/9g71/dfffffbg77/8g17/eg35/bfffffdg2",
  "2/d9ffffeg23/efffffeg30/ag11/bg11/bg11/9g16/dbg34/d9g22/dg12/dfffffbg11/9g11/bg17/dg16",
  "/7g18/eg52/6g17/eeg130/7g17/7g11/7bfffffbg29/bg22/7g48/bg10/eg48/bg23/afffffeg77/bg23/",
  "dg11/dg155/bg71/9fffffdg15/"]

/-- Packed bitset 66 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask66 : Nat := sunMask% [
  "g247/eg33/dg25/6fffcfffffdfffffffeg21/dfffffeg13/efffffefffeg25/efffdg23/dfffffcffffff",
  "feg11/eg11/efffeg59/dg23/5fffff7fffff7g17/5g49/efffefffffdfffffdg17/dfffffdg35/dg167/c",
  "g11/7g23/4g11/7g23/cg23/eg23/eg89/eg55/efffcfffff5g11/7g17/dfeg141/7g67/7fff7fffff7g23",
  "/dg197/dg247/7g147/dg59/dfffffdg53/dg25/7g11/7g15/dg11/5g13/7fff5fffffdf7fffffffff7fff",
  "ffffeg15/dfeg57/dg23/dg29/dg305/7g17/7fffff7g11/7g55/7g57/7g13/7fffffffff7g143/7g13/7g",
  "71/7fffffffff7g11/7g109/eg27/eg23/eg11/dg53/dfffffcg13/efffefffff6g19/efffeg29/4fffff5",
  "fffff7feg11/eg21/7g77/dg19/7fffffffffdfffffdffffff"]

/-- Packed bitset 67 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask67 : Nat := sunMask% [
  "g247/dg59/6g17/eg11/7g35/6g11/5g17/6g23/5g11/7fffffcg191/efffff5g485/dg203/7g11/7g11/7",
  "g41/7g425/dg17/5fffffdg29/7g197/dfffffdg83/dfffff7g11/7g11/5fffff7fffffdg17/7g11/7ffff",
  "fcg11/6g17/eg251/dg35/dg83/dg41/dg17/dg77/7g17/7g53/7g167/7g11/7g59/7g269/dfffffeg23/e",
  "g47/eg154/"]

/-- Packed bitset 68 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask68 : Nat := sunMask% [
  "15155ff733fffffbbf1f1f3f975f1f9dfbbf1531fff595ff95157f55111fffffffddfdff5d53ff155f1fdd",
  "d99f1dd91f15f1ff3f733f1f111f755f5f88c9cf9d99ffffffff9f9b9f9b9f9fcafeaf8c88fffffcff99bd",
  "bfc8888f898f8feefeefd9dbff88c8cf8d89ffbdd99f889fffafc88f8f888feccfcf54c7ff55d7ffffffff",
  "5fd7ff57dfff66f6ff47c6fff4e6ffd5d7ff4cc6ff44cfffc6f6ff4ccfff46feff44c6fff5f7ff44c6ffff",
  "d7ff4fd6ff64cfff21014fb1f1ffaefaafffffff331fff20f22ffffffff08fffb337ff60204f200f0fe4f5",
  "6f6012fff0f42fa0010f75555f2002ff2f400f2f200ff44fcf222f6f33bfffaeffafff3f3ff33f3f22ff2f",
  "f33ffff6effff33f3f622f2f22ff3f77ff7f6affff226fff6a2f2f3bff3f2a2fff2f6f2f3f3f3fffffff5f",
  "f57f1f11fffffbbf1f139f9f1f1f9ff7bf3f3ffffff7ffffffff5f75df3f1f3f5ff57f5f13ff1f511f1f59",
  "1f1f511f1f11ff1f5f1f1f111fffffff8f21ff9f11fffffaef9f131fbf1f1f8ff62f9f00fffff4ff9f153f",
  "cff00f8f0f0ffff77fdf13ff8f600fcff00fbf733fcf44ffafff2f9f11ffef4f4f4f6f6f5f75ffeffeff5f",
  "777f5f7f7fcffeef4f64ffffe4ffdffdffcfecefffffff5ff46f4ff6ff4f6fef6f646fffffff4f64ff4ff4",
  "6f7f646f6f6f6f7223ffffffffeefaff7f33ffffbfff66f6ff6262fff2a6fff337ffffffff6a2fff66f6ff",
  "f666ff6362ff6f22ff7b73ff6222ff7f62ff6f22ffeeefff40114f7333ffffffff5f131f53ff1f48f2ffff",
  "fffff1d4ffd1f53fc8988f40ff0fffffff4012ff40520f40301f51511fffffff4f500fff110f645f4f0101",
  "6f1111ffaffbaf1f131f131f1f43f22f0140fff18cff91f5ffc1010f090f8feffcffcd8eff01402f0120ff",
  "1d517ff732ff8f400f8f888f676f6f08114fffffffbefaafffffff139f1f88faaf4454fff894ffff557ff1",
  "100f089f0fffffffcf12ff13513f00100f55511f889afffff00fffffff645f4faaafef999dffaefeaf9f9f",
  "ff9b9fbf9bffbf8c8ffff88cff999dbfccccaff98fafccfcefccdeffa8dfbf888caffbffbf8d8cffffffff",
  "8f8fafeccfff0101ff3f33g14/131fff22f2ff0000fff2a6ff9f15ff4200ff000fff46f4ffc002ff88c8ff",
  "0000ff15f1ff2144ff4f44ff8f00ffffffff00115f99ffffaffaafff935f133f1f02ff2f0000ffff8fffd9",
  "9fbfffffff42ff0f55f57f4f02ff22f62f22222f11511f0f00ff0f748ffffffff44f5f9889cf1191ffaefa",
  "effffffff33f1f0ff22f8888fff086ff911f7f62322f000f0f44ff6fc003ff0240g14/0000ff2f622f0f00",
  "4f644fff00014f1f11fffefaaf5f131f333f3f02f26f1111fff084ff95953f55111ffa2f6fffffff400aff",
  "ffffff20000fffffff2626ff8f500fcf454fffffff99fbffffffffbefaaf9ffb9f9bff9f98fabfb8fafff8",
  "feff99ffbff8fb8ff8ff9fdcfeefdefeffffffff98fa8fddffff98faff9ffa8fdffedffeffef11115f11ff",
  "fffefaaf1fff1f17ff1ff0f22f0010fff084ff95357f64010f444f6f57f57ff002ff22622f4444cf55f55f",
  "2000ff0f408f1ff11f644f4g121/b2f36f91f1fffffaafffffffd7ff5ff0f2afb22afff084ff935d3fd400",
  "1f9f0f1fdcfcefd0f2fff8f08fb080ff9151ff980fff9f500fff00fff45f4f000ffff111fffeffff1f53ff",
  "131fff00f2ff00f0fff084ff9135ff400ffff00fffffffff4002ff0040ff2000ff1f51fff000ffffffff0f",
  "00ffffffff51177f5113g14/571fff40f27f4002fff88effffffffc002ef51ff7f44f66ff0f2ff60426f42",
  "226f51537f4002ff4ff2ff4f226f755f7fffffff1117ffffffff5f531f133f9f20f23f40f3fff186fff137",
  "3f5f331f00ff8fffffff4042ff00520f00020f51531f0002ff0ff20ffffffff44f4fa889cfffffffeffeef",
  "ffffffbb9fffdcfeef9999fff8acff999dbfe8888f888f8fcefcefc88aff88c88f8a88af99f99f8888ff8f",
  "c8ffafaaffeecfcf1111ff7333ffffffff9ff3ff575fff11f3ff5131ffff95ff9115fff135ffd99fff55ff",
  "ffd99bff915fff1191fff373ff1119ff3f73ff3f11ffff7fff9a8befffffffbefabfdfdfdf9b9f9fccfeef",
  "8899fffaafff999dbfc8c98f889f8fccfeefcdceff88c88f99999f99df9fddddffffffff8f88afedcfff4f",
  "455fffffffaffaffff131f3f1f1f0ff62f0ff0ffffc4ffff9dbf5f000f4fff6f4ff46f4f03ff0f600f0f10",
  "0f1f511f7f55ff0f400f4f000f6f4fcf227f6f115fffaeffaf3f7f3f135f1f00ff2f26fffff1dfff915f3f",
  "405f0f005f0f44ff6f405ffff07f0f045f0ff15f1f115fff2f7f2f9f5f1f6f5f5f9f157fff11ffbffbbfdf",
  "f75f5f1f9f1ff3g10/9dffbf373f5f113f1f9f1f7ff5ffffffff5ff55f5f555f1f511f1f11ffdf55df1f11",
  "1f7fdf5f"]

/-- Packed bitset 69 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask69 : Nat := sunMask% [
  "15115ff733fffffbbf1f1f1f171f1f9dfbbf1511fff595ff95153f55111fffffffddfdff5513ff155f1f9d",
  "999f15511f15f1ff3f733f1f111f755f5f8889cf9999ffffffff9f9b9f9b9f9f88faaf8888fffffcff999d",
  "bfc8888f888f8feefeefd99bff88c88f8888ff99d99f888fff8fc88f8f888feccfcf44c7ff55d7ffffffff",
  "5fd7ff57dfff66f6ff44c6fff4c6ffd5d7ff44c6ff44cfff44f6ff44cfff44f6ff44c6fff5d7ff44c6ffff",
  "d7ff4fc6ff64cfff20014f31f1ffaefaafffffff331fff20f22ffffffff08fffb337ff60000f200f0f64f4",
  "6f6002fff0f00f20000f75555f2000ff2f400f2f000ff44f4f222f6f333fffaeffafff3f3ff33f3f22ff2f",
  "f33ffff6effff33f3f622f2f22ff3f77ff7f62ffff226fff222f2f337f3f222fff2f6f2f3f3f3fffffff5f",
  "f55f1f11fffffbbf1f131f1f1f1f1ff33f3f3ffffff5ffffffff5f555f1f1f1f5ff57f5f13ff1f511f1f11",
  "1f1f511f1f11ff1f5f1f1f111fffffff8f01ff9f11fffffaaf9f131f9f1f1f8ff22f8f00fffff4ff9f153f",
  "cff00f8f0f0ffff77fdf13ff8f400f8ff00fbf733fcf44ffafff2f9f11ffef4f4f4f6f6f5f75ffeffeff5f",
  "777f5f7f7fcffeef4f64ffffe4ffdffdffcfecefffffff4ff46f4ff6ff4f6f6f4f646fffffff4f64ff4ff4",
  "6f4f646f6f6f6f6223ffffffffeefaff7f33fffbbfff66f6ff6222fff2a6fff337ffffffff622fff66f6ff",
  "f666ff6262ff6f22ff7373ff6222ff6f62ff6f22ffeeefff40114f7333ffffffff5f131f53ff1f40f2ffff",
  "fffff094ffd1f53fc8988f40ff0fffffff4012ff40500f40101f51511fffffff4f500fff100f645f4f0101",
  "4f1111ffaffaaf1f131f131f1f01f22f0100fff184ff91f5ff41000f010f0fcffcffc98aff01400f0100ff",
  "11511ff322ff0f400f8f888f676f6f00114fffffffaefaafffffff131f1f88faaf4454fff094ffff557ff0",
  "100f001f0fffffff4f12ff11511f00100f11511f8898fffff00fffffff645f4faaafef999dffaefeaf9f9f",
  "ff9b9fbf99ffbf888ffff88cff999dbfc88caff88fafccfcefccceff88cfbf888cafbbffbf888cffffffff",
  "8f8fafeccfff0001ff3f33g14/131fff22f2ff0000fff2a6ff9f15ff4000ff000fff44f4ff4002ff88c8ff",
  "0000ff11f1ff0000ff4f44ff0f00ffffffff00014f99ffffaffaafff131f131f1f00ff2f0000ffff8fff99",
  "9fbfffffff00ff0f55f57f4f02ff22f22f22222f11511f0f00ff0f400ffffffff44f5f8889cf1111ffaefa",
  "affffffff31f1f0ff22f8888fff084ff911f3f62222f000f0f44ff6f4002ff0040g14/0000ff2f622f0f00",
  "0f644fff00014f1f11fffefaaf1f131f333f3f00f22f1111fff084ff91153f51111ff22f2fffffff4002ff",
  "ffffff00000fffffff2222ff0f400f4f444fffffff99fbffffffffbefaaf9ffb9f9bff9f98faaf98fafff8",
  "feff99ffbfd8fa8ff8ff9fdcfeefdcfeffffffff98fa8fddffdf98faff9ffa8fdffedffeffef11115f11ff",
  "fffefaaf1fff1f13ff1ff0f22f0000fff084ff91153f40000f444f4f55f57ff002ff22622f44444f55f55f",
  "0000ff0f400f1ff11f644f4g121/b2f36f91f1ffbefaafffffffd7ff5f90f22fb222fff084ff91153fd000",
  "1f9f0f1fdcfcefd0f2fff0f00f9000ff9151ff900fff9f400fff00fff44f4f000ffff111fffeffff1f13ff",
  "131fff00f2ff00f0fff084ff9115ff400ffff00fffffffff4002ff0040ff0000ff1f51fff000ffffffff0f",
  "00ffffffff51137f5113g14/531f7f40f26f4002fff88effffffff40026f51ff7f44f66ff0f2ff40426f40",
  "026f51537f4002ff4ff2ff4f026f755f7fffffff1113ffffffff1f131f131f1f00f22f00f2fff086fff117",
  "3f5f131f00ff0fffffff4002ff00420f00020f11531f0002ff0ff20ffffffff44f4f8889cfffffffeffeef",
  "ffffff9b9fffccfeef9999fff88cff999dbfc8888f888f8fccfcefc88aff88c88f88888f99d99f8888ff8f",
  "c8ffafaaffeccfcf1111ff3333ffffffff1ff3ff575fff11f3ff1111ffff95ff9115fff111ff999fff55f5",
  "ffd99bff115fff1111fff373ff1111ff3f73ff1f11ffff7fff8889cfffffffaefaafdfdfdf9b9f9fccfeef",
  "8888fffaaeff999dbfc8888f888f8fccfcefccceff88c88f99999f99df9fddddffffffff8f888feccfff4f",
  "454fffffffaffaffff131f1f1f1f0ff22f0ff0ffff84ffff9dbf4f000f4fff4f4ff46f4f02ff0f400f0f00",
  "0f1f511f5f55ff0f400f0f000f6f4f4f227f6f115fffaeffaf3f7f3f135f1f00ff2f22fffff0dfff915f3f",
  "405f0f005f0f44ff6f405ffff05f0f005f0ff15f1f115fff2f7f2f1f5f1f6f5f5f1f115fff11ffbffbbf5f",
  "f75f1f1f1f1ff3g10/9dffbf373f5f111f1f1f1f5ff5ffffffff5ff55f5f555f1f511f1f11ff5f555f1f11",
  "1f7f5f5f"]

/-- Packed bitset 70 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask70 : Nat := sunMask% [
  "1755g14/1fdffff7ffff9ffbff1771fff7fdffff77ffffd3g14/5f73ff9fdfffdfdg15/3f73ff5fd1ff77d",
  "fff8ff9g14/9fdbffffffffcffeff8fc8fffffdg10/daffffeffffffeffffffffafffffcfcfffffffff8fd",
  "fffbffbffdfcfffffffff76c7g14/7ff7fffffffffef6ff67c6fff6f7fffffffffed6fff6effff6f6ff6ef",
  "fff7fffff6fcfffffffff6fc6ffffdfff7fd7ff67cfff274dffb7fdffaefafffffffff7ffff66fafffffff",
  "ff6dg10/67afffffffffeffff667afffffdffef4fffffffff2fcaffff7bff6feffff75fffafefffbfffffa",
  "g13/7fffefffffff7g11/7g21/efffffaf6fffef6g17/7g18/5ffff73g11/3ffff5g18/7g10/77g11/7fff",
  "f7g23/d1ffff5ffffff1ffffffff9fedffbfddfffffeffbfffffffdfff8ffeff9fcdfffffdffbffffffffe",
  "ffffeg15/9ffdffcg11/cfdcffffffffdffdffefffffcfefff5f75ffeffeff5ff7ffff7fffdffeff4f64ff",
  "fffdg11/eg11/4ff4ff6ffcfffffff7g15/7ff7ff7fefff6f6g15/eefbff7ff3g14/66e2fff6fffff7g11/",
  "e6g10/6f7ff6f63g14/6fefff7f77ffffefffeeefffe77g22/7ffff6eg11/7fffff7fffffeg16/6e7fffff",
  "ffff6f7g27/677fff0741ff1f51ffbfffff9fdffff75fff57f2ff07f2fff7fdffb7f7fff75fffffeffffff",
  "cffffeeff0f41ff4feg12/2ffbf53ffcfc8ff676g15/befafffffffff7ffff8efaff4656fffed5ffffffff",
  "f776fffeg18/53g14/8fdag14/665fffag11/afffff9g11/9fffff8ffffffffdg20/dg11/ag17/8ffdffff",
  "ffffcg251/9effff17d5g15/77fff0ff6ff8eccfff6ffffb77ffffefefff7g10/d77fff0ff5g14/0fc4fff",
  "f77fffff4g128/9ffbffffffffbeg16/9efeffbefbfffeffffbffffffffbfffeffffdefeffdefeffffffff",
  "dg11/dffeffbffbffdg11/17dg10/effff1ffffff7fffff6ffff26fffffefffff7fffff7dffff6efffd7ff",
  "ffffefff6fefff4fcg11/cfff3fdfffffffff77dg123/b7f3ff9ff1fffffafffffffff7fffffefaffb66bf",
  "ff6d5fff7fffff653ffffeg10/6f2fffff9ffffcfffffffffbfefffbff3ffffd3fff75fff664ffff757fff",
  "effffffdffff7ffff66f7ff66f6fff6f7fffffffff6dffff66fffffffff666eff6f47ff6f7g11/e6ffffff",
  "ff6ff7ffffffff5f5fff5f7g17/7fff4effff4e4ffffeg11/e5fffffffffdefffffeffff6f4fff6f6fffff",
  "ffff4fcfff7fffff4fefff7f5fffffffff9f77ffffffffdfdffff77fffa6f2ffeefbfff7f7fff7f7ffff7b",
  "fffeg10/ceffff8ffbffdg13/e2fffff3fffffffff6cg123/9f51fff773ffffffff9ff3fff75fff57f7ff5",
  "77fffffd5ffbffffff777ffffffffd7fffffffbffffffff5fdfffffffff1fd9ffffffff7ff5ffff7ffffec",
  "bfffffffffefeg15/efeff8edbffffffffbffffffefbfffefffffffeffffeeff8ffbffdfdfffffffffdfdf",
  "ffffffffefeaffefcfff4ff5ffffffffeffafffff3ffffffff4ff6ff0ff0fffffdg11/2ffffffffdff4ff4",
  "ffffffff9ff4g14/5ff3ff3ff4ff0ffefffff6f7fff7f5fffafffff3fffffff5fff2fffff2fffffffdfffb",
  "g13/7fffdfffff4f7fffff7fff4f5g11/dfff3f7fffffffff6f5fffffdg15/dfffffffdfff1g13/dfffbf7",
  "fffff7g21/5g17/1fdfffff7fff5fffff7fffff"]

/-- Packed bitset 71 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask71 : Nat := sunMask% [
  "9g17/1ffffff7ffff9fffffbg35/7fffffbg23/7fffff5g11/8g17/9g11/cfffffag41/afffffcg17/bfff",
  "ffdg47/67fffffeg23/6ffffeeffff7fffff6g29/6fffffeg24/7ffff66g11/eg11/7g11/effff77g10/eg",
  "35/ag11/ag59/efffffefffffeg155/9g17/bg11/dfffff9g41/bfffffcg35/dfffff5fffffefffff5g17/",
  "eg35/6fffffeg23/7fffff7fffff6g23/7g17/66fffffefffff7g11/eg11/eg28/7g11/eeg29/7ffff6eg1",
  "7/7g23/eg10/eg29/7fffffefffffdg11/9ffffff7ffffd7ffff87g10/bffffff7g22/afffffcg17/bg42/",
  "7ffff9fffffd7g17/7g76/afffff9g11/9fffff8g29/dg41/dg251/bfffff5g23/1fffff9g11/bg29/3g16",
  "1/9g11/bg17/9effffbeg10/bg12/effffdffffffeg10/dg17/bfffffdg11/9g12/effff1g12/7ffff26ff",
  "fffefffff7fffff7fffff6ffffd7g10/6fffffcg17/3g11/7g125/bg30/effffb6fffffeg11/7g17/7g28/",
  "bg30/eg11/7ffff66ffff66fffffeg17/6g10/e6ffff6fffff6g23/6g17/7g23/7fffff7g41/7g29/7ffff",
  "f7g23/dffffff7ffffa6g29/eg10/eeg10/dg30/eg124/9ffffff7g10/9ffffff7ffff57fffff7g10/bfff",
  "fff7g28/5g23/7g24/eg22/8eg23/eg16/ag41/cg11/eg17/4fffff0g29/dfffff6g11/4g17/3g11/eg11/",
  "7g11/3g11/2fffff2g11/bg17/dfffff7g11/4g17/3g11/6g23/dg11/1g47/7g29/5fffff7fffff"]

/-- Packed bitset 72 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask72 : Nat := sunMask% [
  "g120/dg17/bffbffffffffdfffffbg41/bfffffdg11/dfffffbfffffdg47/6g32/eff6g11/7g11/effeg29",
  "/dg15/7g17/eg11/7g11/effff7ffffffffdg26/7ffffff7ffffeg11/ag59/efffffeg161/dffdfffffdff",
  "ffffffbg11/cfffff9ffdfffffdffbg29/bffdffdg11/cffcg14/eg11/5ffdffefffff5g17/effefffffdg",
  "23/cff6ffeffeg29/7fffff6g18/effff7ffbg14/7ffffffefffff7g28/effbg14/eg17/eeg34/6g83/6g1",
  "4/dg15/7g23/7fffff7g13/dg62/bg12/7ffff8fffff4efefffefdfffffffff7g25/bg33/6g22/dg11/dff",
  "fffcffffffffdg20/dg29/eg11/dg251/dfffffdffdg15/7ffff1fffff9ffdffffffffb7g28/bg20/dg11/",
  "dg141/eg23/efffffeg23/eg52/dg12/effff1g17/2ffffffefffff7fffff7g10/d7g10/6g23/bg11/7g16",
  "2/efffffefdfffffffff7g19/eg39/7g17/eg11/7ffffefffff6efeg32/effeff6fffff7g23/6g41/6g12/",
  "eg11/eg22/6g17/eg11/6g36/7ffffag18/7g22/efffffag36/6g124/dff9g14/9ffbffffffffdg14/dffb",
  "g17/dffffffffbffffffffdg71/8g41/affbg14/dg11/effaffffffffcffdffffffffeg17/4fffff0ffcff",
  "fffdg20/dffcff7g11/5g17/bffffffff8ffeg23/bg11/afffffbg11/bg35/dg17/bg11/eg23/dg77/9g11",
  "/5fffff7fffff"]

/-- Packed bitset 73 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask73 : Nat := sunMask% [
  "g120/aff9g14/bffbg11/effefeeg44/efcfffffffffbfdg23/eg30/eff67eefffeg18/effff6feffeffff",
  "f7fffff6fcfffffffff7fdg11/dfffffdfffaf4dffbffdffaefafffffffff7ffff7ffafffffffffedg10/7",
  "g11/effff6f7fffffffffeg11/2fcag10/efffffdfffag11/ag13/7g23/7g21/efffffff7fffef6g17/7g1",
  "35/bfefffffddfffffeffbfffffffdfffbffeffbffdfffffdg16/eg21/eg11/efdcg11/dffffffffefffff",
  "7f7dffeg13/7fffffffff6ffcg29/cff6ffeg10/7g23/efffffeg15/eefbg20/66effffefffff7g12/eg35",
  "/efffff7fffffeffffeeg33/7g43/7fffffffff6f7g33/ef7fff3f7bffffffffbffffff77fff7fffff67g1",
  "0/bffffff7g22/7f7fff6feg15/bf7fffffebffffeg18/bfffffffff7fffffffbfff7fffffffdg34/7g15/",
  "bffbg20/eg11/eg23/effffffffdg50/eg269/3fdg17/7fff3fffffaffdg34/7fff7g17/2fcdg11/dg128/",
  "bffbffffffffbeg16/bfffffbeg31/efffffeg26/bg17/bfdg10/effffbffffff7g10/37fffffefffff7ff",
  "fff7ffffffeffff7ffffffefff7fffffefcg11/cfff3fdfffffffff7fdg126/bfffff9fffffafffffffff7",
  "fffffffaffffeffffeddfffffffff7ffffffeg12/ag10/cg11/eg21/ef4ffff75ffffeffffffdffff7g10/",
  "66fefffeg18/6g11/6effffffff7f7g11/eeg22/dfff7f7g71/5fff7f7fffffffff7fdg15/7fdg23/dffff",
  "77fffffffffeg12/7g22/eg25/eeg15/ecg123/bf5ffff7g10/bffffff75fff7fffff77ffffffdg10/7g40",
  "/bfdg23/eg33/eeg10/bg37/dg23/ebffefcfffeffdffffffffeffag14/7fffff2ffffffffdg23/cg14/6g",
  "17/3ffffffff9ffffffffef7fffffdfffafffffbfffffff5fff3fffff6g11/bg23/7f7fffff7fff6f7g11/",
  "dfff7f7fffffffff6fdg33/3g13/dfffbf7g45/3fdg15/7fffff"]

/-- Packed bitset 74 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask74 : Nat := sunMask% [
  "g120/eg17/bffbg17/ag38/ag17/ag44/7g14/6g32/effefffff7fffff7g11/7ff7g11/7g17/dfffffefff",
  "ffffff7fffffffefffffffffeg11/6g11/effff7g35/7g11/eg11/ag59/efffffeg170/dfffffeffbg17/b",
  "ffdfffffdffbg47/effeg20/efffff7ff5ffeffeff7g17/effcg29/4ff6ff6ffeg23/7fffff7fffff6g17/",
  "eefbg20/77fffffefffff7g25/7ffeg17/eg17/eg35/7g53/7g29/6g14/3g15/7g11/7fbfffffffff7f7ff",
  "f7g79/ag14/bffaff6ff6fffffdg50/affag56/effffffffdg50/eg264/efffffff5g15/7ffff3ff7ffbff",
  "dfffeg11/eg22/3g17/7ff5g11/dg140/beg19/effbefbffffffffbg18/efeg29/effbg30/effff3ffffff",
  "7g10/37fffffefffff7fffff7g11/7g10/6g23/3g11/7g134/5fffffeg17/efffffffffefffff7fffff6g1",
  "9/6g35/7g17/7fffeg11/7ffff7ff7ff66f6g32/6ffeff6fffff7g14/6ffffffff6ff7g38/7g12/eg11/eg",
  "11/eg10/6fffff7g11/6fffff7fffff6g36/7g10/eg41/eg36/eg142/bg11/7fffff77g10/bffffff7g11/",
  "7g16/7g11/7g59/ag41/ag32/bg11/dffffffffeffag14/7fffff2ff8fffffdg23/4g32/3fffffeff1ffef",
  "ffffeg11/bfffffbg11/bg17/bg23/eg29/bg11/eg101/3g11/7fffff7fffff"]

/-- Packed bitset 75 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask75 : Nat := sunMask% [
  "g120/ddffdg13/bffbbfbbffbg19/ddffffddffffffff9g13/bfffffdg11/dfffffbfffffdffbbg28/7g14",
  "/6ffffffffefffff7ff7g14/eff6fffff7fffff7g11/6ff6g11/7g12/cffff5fffffeefffffff7ffffffff",
  "feffffffffeg10/7eg11/ef7ef7ff7ffffffefffffff7fffdf7ff7ffffffff7fffdffcffcfefffef7fffff",
  "afffag11/bg23/bf7fffffffffbfffffffefffff6fffff7fffffbfffbg13/7fffbg127/dffdffdffdfffff",
  "effbfffffbfffffcfffff9ffdfffffcffbg35/dfffffbfffffeffeffbg11/efffffcfffef5ff5ffeffeff7",
  "ff7ff7fffffffffeffffefffffcffdffdffdg14/4ff6ff6ffefffeg13/5ff5ffffffff7fffef6g18/eg29/",
  "eg34/eg17/eg11/efffffeeffffffffeg13/7fffbf7fffff6g21/bg11/ag17/af7fffbf7fffbg17/bf6g14",
  "/5fffffbfffffbfffbg11/bf9fffffdfff9f5fff9g13/dg23/5g29/9ffffffffbffaag11/bf8fffef4ff6f",
  "ffffcg18/9fffffffeffaff3fffbfffffff5ff5ff8ffag18/cfffffffd9fffffffeafffffffdbffffdfffb",
  "fcffffffcfdffd9fdffdfffffffffbfddfcg12/bg11/bfcffeffffffffdfffbffcg244/d8ffcfdff5ffaef",
  "efffffffffbffff0fffaf8bfcfffcg11/affffffff8fdcffefffffffag17/6ff4g11/cg129/9g11/effag1",
  "7/bffafffffcg11/9g11/cffeg17/9g31/d9ffdffffffffeffff3fff9f1fffbfffffff2bfffffeffff9dff",
  "ff7dffffffffefdg11/efffaf7fffdf7g11/bg11/6fffcg136/eg21/efffffcfdfffffdfffcg11/cfcffff",
  "f7g17/5g17/4fffdg17/eg10/7bffff7fffff6ef6g32/7fffff6fffff7fffff7ff7g14/6ff6fffffffff9f",
  "fff79f3g14/7fffff6g12/cfefffffffff8g11/cf6efffffff6fffef7g11/6ffaffffffff6ff2eg31/bbff",
  "bfafffbfebg26/ag13/afffafffffbfffffbg20/effeg121/dff9fffbfbffffffffbffbffdfffffdffffff",
  "bfffffffdff9ffdfffbg10/ddfffffffbffbfffffdg11/dffdg35/affffffff9fffbfcfffff8g11/dfffbg",
  "25/afffffffffbfdfffffdg11/cffabfffffffdffddg10/affffffff3fffbf1fffef3ff0fffffcffffffff",
  "5fffffffffefdff4ff7fffffffff8fdfffdfdffdbfffffffbfffffdff08f7fffcffffffff9g10/bfffbf9f",
  "ffbfffffafbeg10/bbffbfddffffffff8fddffffefffffffff8fdfff9fffffffbfffffbfffffffffbfeg14",
  "/bffbffbffffffff5g20/dg18/dffffdffffffff7fffdfffffff9ffddf1ff9ffffffff5fffdfffffdf"]

/-- Packed bitset 76 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask76 : Nat := sunMask% [
  "g120/dg17/bffbg56/bfffffdg11/dfffffbfffffdg32/7g14/6g32/eff6g23/effeg11/7g17/dg62/7g17",
  "/7g17/7g11/efffff7fffffag59/efffffeg11/bg17/7g251/cfffff5ff5ffefffff7ff7g23/cg23/4ffff",
  "ffffeg17/dffdffffffff7fffff6g83/eg17/eg17/eg35/6g59/7g23/6g14/5g29/dg11/7g80/bg17/8fff",
  "ff5ff7fffffcg32/3g11/5g35/dg23/dfffffcffffffffdg20/dffeg38/dg260/5ffbg17/3fffffbffdg38",
  "/bg20/dg11/dg248/dg17/3g17/3g11/bg41/7g11/bg11/7g170/dg23/cfffff7g35/4g44/6g41/6g11/7g",
  "17/6ff6g38/6g47/6g17/eg11/6g41/afffffeg203/dff9g14/bffbffffffffdg14/dg20/dffffffffbfff",
  "fffffdg113/ag11/dfffffdg11/effaffffffffdffdg26/dfffff3ff4fffffcg20/dff4ff7g11/dfffffdg",
  "11/bffffffff0ff7g41/bg11/bg23/eg11/dg11/bfffffbg11/eg50/dg23/dg20/bfffff9ff9ffffffff5g",
  "11/"]

/-- Packed bitset 77 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask77 : Nat := sunMask% [
  "g144/bfffbg25/dg23/bfffffdg11/dfffffbfffffdffbbg28/7g14/6g17/7g17/eg71/7g29/7g35/7g29/",
  "efffef7fffffafffag35/bg19/efffffeg11/bfffbg13/7fffbg247/efffff5ff5ffefffff7ff7g32/dg14",
  "/5ffffffffeg17/dffdffffffff7fffff6g83/eg17/eg11/efffffefffffffffeg19/7fffff6g51/eg31/6",
  "g128/bffffffffbfffbg13/afffff7ff7g38/3fffbg43/dfffffffffafffffffdfffffdfffbfeg17/dg27/",
  "bg11/bg13/dfffbg256/5g20/7ffffffffdg59/dg11/dg144/ag17/bg35/eg358/dfffff7g35/5g32/7g11",
  "/6g41/6g11/7g17/6ff7g32/7fffff6g39/efffffff6fffeg13/eg11/6fffeg35/bfffffbg47/ag11/bg23",
  "/eg265/dg27/bg25/eg17/dg15/bg31/7fffff9fffeffff5g26/dffdff7fffffffff8fdfffffdfffbfffff",
  "ffbffffffff1cfffffdg25/dfffbfffffafbg11/bfffbfdg17/efffffffff8fdg11/bfffffbfffffffffbf",
  "eg17/bg11/5g44/dg12/dfffffffbfffffbffbffffffff7g11/"]

/-- Packed bitset 78 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask78 : Nat := sunMask% [
  "g138/bffbg56/bg32/bg29/7g14/6ffffffffeg23/effefffff7fffff7g11/7ff7g11/7g17/dfffffeg27/",
  "eg11/eg11/ef7fffff7g39/dg16/ag59/efffffeg170/dfffffeg14/effffffffdfffffcg50/effeg14/eg",
  "11/7ff5fffffeff7ff7g23/efffffdg17/4ff7ff6g32/7fffff7g18/eg29/eg34/eg17/eg11/efffffeg35",
  "/6g53/7g29/6g137/bffag14/afffff6ff6fffffcg26/effaff3g17/affag35/eg20/effffffffdg23/eg2",
  "6/effeg261/dfffffff5g20/7ffffffffdfffdg52/7ff5g11/dg129/dg35/efffffdg23/cg53/dg11/efff",
  "f3g17/3ffffffeffffbg29/efffff7g17/bg11/7g140/eg27/cfffffffdfffeg11/cfcfffff7g35/5fffdg",
  "17/eg16/7fffff6ef6g32/7fffff6fffff7g23/6ff6fffffffffdffff7dg22/6g12/cg11/eg11/cg10/6ff",
  "fff7g11/6g11/6g41/efffffeg41/eg36/eg259/bg20/ag41/ag29/effag11/dg11/ag14/7fffff3ff8fff",
  "ffcg23/cg32/bffffffff0ff7g53/bg23/eg29/bg11/eg14/bffbffbg29/dg23/dg26/3ff9ffffffff7g11",
  "/"]

/-- Packed bitset 79 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask79 : Nat := sunMask% [
  "g138/bffbg27/dffffdg23/bfffffdg11/dg11/dffbg29/7g14/6g17/7g14/effefffff7g50/dg14/7g29/",
  "7g14/7fffff7g39/dg16/ag59/efffffeg287/5ff5fffffeff7ff7g29/dg17/4g26/dffdffffffff7fffff",
  "7g83/eg17/eg11/efffffeg23/7fffff7fffff6g83/6g137/bffag14/afffff7ff7g32/effaff3g17/affa",
  "g26/dffffffffeffffffffdg11/eg17/dg11/dffeg26/cffeffffffffdg252/effffdff5g20/5fffffdffd",
  "g26/dg29/7ff5g11/dg249/bg16/3fffff5g11/3g11/bfffff7g23/efffff7g17/bg11/7g140/eg35/dfff",
  "eg11/cfcfffff7g35/4fffdg17/eg10/7bffff7fffff7g35/7fffff6fffff7g23/6ff6fffffffffbffff79",
  "f3g14/7fffff7g24/bg11/cf6ffffffff6fffff7g11/effbffffffff6ff3g44/eg41/eg305/dfffffcg47/",
  "eg29/effeg23/affffffff3fffff3ffffffff0g29/cg32/bffffffff0g15/dg16/9g23/bbffffdg11/ddff",
  "ffeg29/bg11/eg14/bffbffbffffffff5g44/dg26/3ffbffffffff7g11/"]

/-- Packed bitset 80 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask80 : Nat := sunMask% [
  "g123/bffffdbg11/bg16/eag46/cg11/dfffffdffffffefffffffff6e7fffdg18/dffffff6fff7f6ffffe7",
  "fffffffffeffffffeffff6feffffeg10/ecg10/7d7ffffdffffffeffffdffff701fffffdfffefaffffffff",
  "f7fffffff2fffffffff68fffff37fff6g11/4f5ffff32fff7fffffc0g23/affffddffff6eg22/73g23/bff",
  "ff6g11/7g11/77ffffe6g11/3fffff7g137/efffffddfffffeg10/dg12/dfffffdffffddg10/eg35/dcg22",
  "/6fffff75g28/74ffffeffffffdg17/4fffff6g10/7g24/cffffeg16/efaffffbfffffbffffffefff66g10",
  "/777g10/eg11/76g21/eafffff7g11/eg11/bg11/9g23/dg29/3g11/7g23/dfffffdfffff73ffff33g10/b",
  "bfff77g12/2fffffffff7f7fff7g19/efff77fffff6g11/bfffff7fffffaaffffeg18/afffffffff7fffff",
  "ffafff77fffffd5g29/afff75g17/dag16/dg12/dfffffeffffdg17/eg23/eg17/dfffffcg11/deg10/dff",
  "fffcfffff3g23/9g11/3fffffbfffff5g23/bfffffdfffff1g11/5g11/dg11/bg18/bg22/bfffffbg35/bg",
  "11/bbg28/9ffffffbfffffffff73ffffff3fffffffff5b7fff55ffffeg18/b3fff77g17/45g10/adffffeg",
  "124/dfbg29/afffcfbfffdg11/eg11/cfefffffefffffffffeg11/efeg11/efffefffff53bfffdfffffefe",
  "fffffffff7fffffff2fff5f3fff6a7fff577fff7ffffff6ffff7ffffff33fff7fffffc6g10/667ffff7fff",
  "fffbfffeeg124/ef3fffdf1fffffag17/affff2afffc8dffff5dfffeffffffeg12/2fffffffffc8g11/2ff",
  "fff5g10/ddffff53ffffd55fffefffffffbfff7fffffff2fff6f2fffcf5fffffffff6ffffff6g11/22g10/",
  "4g10/600g10/d9fffffffffd9ffffd3g34/c8g10/eg11/cg12/dfffff2g10/e2g11/affffddg11/dg11/df",
  "fff77g10/dfffff5eg29/6fffff5ffffcg11/65g16/ccg125/3fffffbg28/73g11/bffff7g18/bg11/bg10",
  "/77g22/ebg17/dfffffdg10/ebg16/eg24/dfffff9g23/8bffffcffffff5g11/affff9bg23/dffff9dg17/",
  "4ffff37ffff7g29/d9ffffdffffe7ffffddffffeg12/5g10/eg17/eg18/7fffff7ffffeg12/dfffff7g11/",
  "dg18/bg10/9ffffff3g10/9fffff37g17/dg28/91ffff5ffffff9ffffdfff"]

/-- Packed bitset 81 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask81 : Nat := sunMask% [
  "g123/bffffdbg11/bg16/eag46/cg11/dfffffdg17/eg23/dffffffefffffeg22/effff6feffffeg22/7dg",
  "23/cdfffffdfffefafffffffff7fffffffefffffffff6cg34/7g30/effffddg89/eg155/efffffddfffffe",
  "g10/dg12/dfffffdg16/eg35/dcg29/dg29/cffffeg24/cfffffeg35/effffeg16/efbg17/efff6eg10/7g",
  "12/eg53/eg23/dg23/dg65/dfffffdffffffbfffffbg15/7g13/afffffffff7g25/efff7ffffffeg23/eaf",
  "fffeg18/bfffffffff7fffffffbfff7ffffffdg34/7dg17/dbg16/dg41/eg23/eg17/dfffffcg11/dg11/d",
  "fffffcg83/dg17/dg11/dg137/dffffffbg17/bfffffffff5fffff5dg24/bfff7g18/ddg143/bg33/cffff",
  "fdg23/dfefffffeg21/eg13/efffefffffffbfffffffffefefffffffff7fffffffafff5fbfff6fffff5g12",
  "/effff7g11/7ffffffeg10/6g13/bfffeeg138/ag17/afffffbffffcdg16/eg12/ag28/dg22/dddfffeg11",
  "/7g11/6fefffefdg28/eeg21/6feg10/dg16/dg35/ddg22/dg12/dg34/ddg11/dg16/7g17/7eg35/dg16/6",
  "dg16/ecg160/7g59/7g48/dg10/eg48/dg23/ebffffcffffffdg11/afffffbg47/cg57/dfffffeg23/eg10",
  "8/dg71/dfffffdg15/"]

/-- Packed bitset 82 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask82 : Nat := sunMask% [
  "g128/dbg28/eag46/dg17/dffffffeg10/e7g22/dffffff6g11/7g23/effffeg11/dg12/7ffffdg16/74ff",
  "ffffdfffefafffffffff7fffffffafffffffff6cg10/6g11/ef7ffff72g39/dfffff6eg22/77g28/eg11/7",
  "g12/7fffff7g17/7g137/efffffddfffffeg10/dg12/dfffffdg16/eg36/eg22/efffff75g28/74ffffeff",
  "ffffdg17/4fffff6g10/7g46/efbg21/66g10/7g24/76g28/7g35/dg23/dg29/7g11/7g23/dg144/ag17/a",
  "g11/5g29/ag23/ag40/dg17/eg23/eg17/dg29/dg11/7g35/7g41/dfffff5g23/dg137/dffffffbfffffff",
  "ff77ffffff3fffffffff5ffffff5ffffeg42/e5g11/dg129/dfbg29/afffcfbfffdg23/cfeg29/eg15/eff",
  "fff5fffffdfffffeg11/7g11/5fffff6effff5fffff7ffffffeffff7g30/eg16/eg131/df1fffffag17/af",
  "fff6bfffccffffffdfffeffffffeg12/2g10/dg11/eg16/dfffff57fffff55g15/7fffffff7fff7f7fffff",
  "dfffffffff7ffffff7g11/7g11/7g12/7g11/dfffffffffddffffd7g34/ceg10/eg11/cg12/dfffff7g11/",
  "eg11/eg34/77g10/dfffff7eg35/5g34/cg126/7g34/77g16/7g65/eg24/dg10/eg17/eg30/dg23/cbg11/",
  "5g11/afffffbg23/dfffffdg17/4g41/9fffffffffe7ffffddg17/5g10/eg17/eg18/7g29/7g30/bg10/df",
  "fffffbg10/dg24/dg29/1g11/9ffffffff"]

/-- Packed bitset 83 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask83 : Nat := sunMask% [
  "g247/dg54/effff6ffffffeg10/eg11/7g35/eg11/7g17/6ag22/5ffffffbffff7fffffcg29/dg30/bg71/",
  "bg203/eg101/eg71/eg23/bfffffbg11/eg23/eg35/bg17/eg268/7g11/7g41/7g78/eg23/eg23/eg29/eg",
  "47/bg29/bg191/bg16/5bg34/7g30/bg166/dfffffdg23/dg59/dg17/7g11/5fffff7bffffdg12/effff7f",
  "fffffbffff7fffffceg10/6g17/eeg167/ag17/eg35/bg28/dg29/7fffffdg30/bg22/7bg28/dg35/dbg22",
  "/dg18/bg11/bg11/bffffdg29/7g17/7eg40/eg11/6g17/eg161/7bg35/bg11/bg10/7g59/ebg47/bg23/a",
  "fffffeg23/bg53/bg52/dfffffeg23/eg47/eg60/bg71/bg21/"]

/-- Packed bitset 84 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask84 : Nat := sunMask% [
  "g242/eg23/dffffff6fffffeffffe7g28/eg11/dg17/dg17/cffffffdfffefag17/efffffffffecffffff7",
  "fffeg11/df5g15/dg29/dg30/7g53/7fffff7g11/7g143/effffffdfffffeg10/dg12/dfffffdffffddg47",
  "/eg22/eg132/ag22/6g12/7g22/76g64/dg23/dg29/7g11/7g23/dg144/ag17/affff7ffffff5g29/ag23/",
  "ag35/effffdg17/eg47/dg12/eg10/dg35/dg23/5g29/dfffffdg11/7g11/dg137/dffffffbg10/7ffffff",
  "bfffffffffdf7ffff5g24/3g22/7dg141/dfbg29/afffcfffffdg23/efeg45/efffffdfffffdfffffeg23/",
  "dfffffeeffffdg35/dg11/eeg16/eg139/ag17/afffffafffccfffff7ffffeg19/2fffffffffdg12/6ffff",
  "f5g16/dffffffddg23/7g28/7g12/7g10/7g11/7dg10/dg16/d7g34/ccg10/eg11/cg12/dfffff7g10/e6g",
  "11/eg17/dg17/7g10/dffffffeg35/5g16/e7g16/cg162/7g59/7g58/eg17/eg54/ebg11/dg11/afffffbg",
  "23/dfffffdg17/4g41/bfffffffffefffffdg29/eg17/eg184/"]

/-- Packed bitset 85 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask85 : Nat := sunMask% [
  "g128/dbg46/cfcg11/effffbg10/dg17/dfdffffacfffffffffc7g22/dffffff6fffff6ffffe6g10/cg12/",
  "effffeg11/dg12/7ffffdg17/0ffffffdfffefaeffffffffb9ffffffaeffffffff88fffff37fffaafcffff",
  "ffffef7ffffb2ffffffeff91fdg26/cfffffa2g10/effefffbffffb3g10/b3g11/bffffe2feg21/6fffff7",
  "g11/bg143/67ffffddfffffeg10/5g11/75fffff4ffff55g10/dffffff7ffff77g23/6g22/effffffdffff",
  "feg18/efffeffffffcfffffdg17/cfffffeffffefeg16/dg21/b3bfffffffffefaffffbbffffbg11/7ffff",
  "ef6fffff7g17/7ffff76ffff6g17/afffff7g18/7g16/dfdg10/7g10/dffffff7g12/dg15/dfcfffffdg21",
  "/dg144/aeg11/dffffaeffff4fffff4g12/cfffffdg10/ag23/ag35/eefff9g17/afffffaeffff9fffffff",
  "efffdfeffffeg10/dg18/eg10/9g11/1g23/5g11/3fffffbfffff1fffff5g17/bfffffdfffff1g17/5ffff",
  "f9g130/cefffffd5ffffffefffffffff7ffffff7effdfdfffcefffff5ffffeffefffffcfffffeffff7ffff",
  "cg17/e5g10/cdcg128/bg26/dffffafffafafffafefffbfffffbg11/efeeg28/eg15/efffff9bffff9ffff",
  "feffffffffdfffffdffffffff9fffffaag11/efffffffefffffffffbfffffffeffdffdfffffffffag13/dg",
  "130/7fffff7fffffeg17/6ffff6efffccffffffdfffe4fffffdffffcfcfffff6fffffffffddg11/eg16/cf",
  "ffff91fffff55g10/dffffb3ffffff7fffdf5g15/b1fffffdg11/3fffff7ffffb7g11/b5g10/ddffffffff",
  "f917fff93bg16/1ffffff2fffffffff8aefffffffffa8feffffffffcf6g10/cfeffb3g11/a2g10/abeg14/",
  "d5g11/dfffff7g10/dffffffeg11/7fdg21/5fdffdffdg17/dffffffffcg245/a8g12/bg10/dfffffffeff",
  "abg10/b9ffffaffffffdg17/dffffb9g23/8aeg10/5g11/ag12/dg10/8fffffcfffffdg12/effffcg12/cf",
  "ffffdg17/dffff9cffffffffefffffdg17/bffdffffffffefffffbfffffbffffffffcfffffdffdg14/cg52",
  "/bffffffdfff1fdffffbg10/9dg18/dffffdg29/1ffffffdfffb9dfffffff"]

/-- Packed bitset 86 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask86 : Nat := sunMask% [
  "g128/dbg46/eg29/dg17/dffffffbg10/c7g29/6g11/eg10/cg12/effffeg11/dg17/dg17/cffffffdfffe",
  "fafffffffffbdffffffafffffffffedffffff7fffag11/ef7fffff3g10/dg28/dfffffbg11/eg11/b7g29/",
  "7g23/6fffff7g155/efffffddfffffeg10/dg12/dfffffcg53/eg22/eg35/eg41/eg52/efbg27/efffffff",
  "7g22/76ffff7g23/7g270/ag17/afffff6fffffcg29/ag23/ag35/effffdg17/effffffeg34/dg18/eg10/",
  "dg257/d5g16/7ffffff7fffdfdfffdffffff5ffffeg24/cg18/5g10/cdg129/bg31/efffafafffffffffbf",
  "ffffbg11/efeg51/9fffff9fffffeg23/9fffffeg205/7fffffeg17/effff7ffffcdffffffdfffe4g10/cf",
  "cfffff6g10/dg28/dg12/55g10/dffffbfffffff7fffdf5g34/7g11/7g12/5g11/dfffffffff9dffff97bg",
  "23/2fffffffffcfefffffffffacg10/cf6g10/cfffff7g12/2g10/eg65/7g305/dg23/dg23/dg29/dfffff",
  "dg23/cbg11/5g11/ag23/8fffffcg23/cg41/9fffffffffefffffdg17/bg11/eg11/bg17/dg67/bg10/dff",
  "ffffbg10/ddg23/dg29/1g20/"]

/-- Packed bitset 87 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask87 : Nat := sunMask% [
  "g129/bg101/bg11/7g29/6g35/eg59/dfffffbg17/bg17/7g17/7fffff3g39/dfffffbg11/eg11/bg11/bg",
  "211/dfffffeg23/5g11/7g23/7g23/6g153/eg361/ag17/afffff5g35/ag23/ag35/eg53/eg29/eg261/cf",
  "ffffff5g23/7fffdfdg59/5g11/dg249/9g11/eg23/9g205/7fffff7fffffeg17/6g17/dfffeg11/cfcfff",
  "ff7g39/dg13/5g15/bfffffff7fffdf5g59/5g11/dfffffffff9f7fff9fbg23/6g21/bg11/cf6g29/bg11/",
  "bg491/7g11/ag23/8g29/cg41/9g15/dg29/eg11/bg17/dg67/bg17/bg35/dg29/1g20/"]

/-- Packed bitset 88 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask88 : Nat := sunMask% [
  "g128/dbg76/dg17/dffffffag10/e7g22/dffffff6fffff6ffffe6g23/effffeg11/dg17/dg17/cffffffd",
  "fffefag10/dffffffefffffffff8cffffff7fffag11/ef7fffff2fffffffff9dg28/dfffffb7g10/eg12/7",
  "g28/eg24/7fffff7g155/67fffffdfffffeg10/5g11/75fffff4ffff55g17/7ffff77g23/6g22/eg35/eg9",
  "4/efag22/7g12/7g22/76ffff7g59/dg23/dg65/dg144/ag17/ag11/4g29/ag23/ag35/effffdg17/eg41/",
  "dg18/eg10/dg11/7g47/7g197/ddg16/7g16/dffffff5g24/7ffffdg18/5g10/ddg129/bg31/afffafafff",
  "bfffffbg17/efeg57/9fffffeg23/9fffffaeg40/dg12/eg150/7fffffeg17/effff6efffccffffffdfffe",
  "g11/cfcfffff6fffffffffdg12/eg16/dfffff97fffff55g16/7ffffff7fffdf5g34/7g11/7g12/5g11/dg",
  "15/97g34/8eg10/ag11/cg12/dfffff7g11/eg28/dg18/7g10/dffffffeg70/dg281/ag11/bg35/bg37/7g",
  "11/ag29/cfffffdg17/cg41/9fffffffffefffffdg29/efffffbg196/"]

/-- Packed bitset 89 in the quad geo6r01pos z certificate. -/
noncomputable def certificateQuadGeo6R01PosZMask89 : Nat := sunMask% [
  "g129/bg46/efcg11/effffbg35/bdfffffffffc7g22/dffffff6fffffeg16/eg12/effffeg11/dg17/dg17",
  "/8g10/efag10/dffffffag16/b7fffag11/ef7ffffb3fffffffff99g28/dfffffb7g10/effefffffffff7g",
  "23/bg29/6fffff7g168/eg10/5g11/75g10/77g17/7ffff77g23/6g22/eg31/efffeg41/efeg39/3bfffff",
  "ffffefag22/7g12/7g17/7ffff76ffff7g42/7g16/dg12/7g17/7g12/dg17/efffffdg21/dg144/aeg11/d",
  "ffffaeffff4g18/cfffffdg10/ag23/ag35/eefffdg17/eg11/dg29/dg18/eg10/dg11/3g23/7g47/bg11/",
  "3g23/bg155/7g23/5g24/7ffffdg18/5g10/ddg156/dffffefffffag29/eg52/bffffbfffffeffffffffdg",
  "14/9g26/eg20/dffdg23/dg136/7fffffeg17/effff7g12/dfffe4g10/cfcfffff7fffffffffdg29/dffff",
  "f99ffffff7g23/7fffdf5g34/bg10/bg13/5g11/dg10/1ffffb7g17/7g28/a8g10/cg12/cfeffb3g23/bg1",
  "7/7g17/7g29/7g337/effeg11/bg35/bg37/7g11/ag48/effffcg12/cfffffdg17/dffff9cffffffffeg26",
  "/dffffffffeg11/bffffffffcfffffdffdg14/dg157/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R01PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R01PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R01PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R01PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R01PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R01PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R01PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R01PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R01PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R01PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R01PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R01PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R01PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R01PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R01PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R01PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R01PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R01PosZMask17
private noncomputable def m17c0 : Nat := certificateQuadGeo6R01PosZMask18
private noncomputable def m18 : Nat := certificateQuadGeo6R01PosZMask19
private noncomputable def m19 : Nat := certificateQuadGeo6R01PosZMask20
private noncomputable def m20 : Nat := certificateQuadGeo6R01PosZMask21
private noncomputable def m21 : Nat := certificateQuadGeo6R01PosZMask22
private noncomputable def m22 : Nat := certificateQuadGeo6R01PosZMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo6R01PosZMask24
private noncomputable def m23 : Nat := certificateQuadGeo6R01PosZMask25
private noncomputable def m24 : Nat := certificateQuadGeo6R01PosZMask26
private noncomputable def m25 : Nat := certificateQuadGeo6R01PosZMask27
private noncomputable def m26 : Nat := certificateQuadGeo6R01PosZMask28
private noncomputable def m27 : Nat := certificateQuadGeo6R01PosZMask29
private noncomputable def m28 : Nat := certificateQuadGeo6R01PosZMask30
private noncomputable def m29 : Nat := certificateQuadGeo6R01PosZMask31
private noncomputable def m30 : Nat := certificateQuadGeo6R01PosZMask32
private noncomputable def m31 : Nat := certificateQuadGeo6R01PosZMask33
private noncomputable def m32 : Nat := certificateQuadGeo6R01PosZMask34
private noncomputable def m33 : Nat := certificateQuadGeo6R01PosZMask35
private noncomputable def m34 : Nat := certificateQuadGeo6R01PosZMask36
private noncomputable def m35 : Nat := certificateQuadGeo6R01PosZMask37
private noncomputable def m36 : Nat := certificateQuadGeo6R01PosZMask38
private noncomputable def m37 : Nat := certificateQuadGeo6R01PosZMask39
private noncomputable def m38 : Nat := certificateQuadGeo6R01PosZMask40
private noncomputable def m39 : Nat := certificateQuadGeo6R01PosZMask41
private noncomputable def m40 : Nat := certificateQuadGeo6R01PosZMask42
private noncomputable def m41 : Nat := certificateQuadGeo6R01PosZMask43
private noncomputable def m42 : Nat := certificateQuadGeo6R01PosZMask44
private noncomputable def m43 : Nat := certificateQuadGeo6R01PosZMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo6R01PosZMask46
private noncomputable def m44 : Nat := certificateQuadGeo6R01PosZMask47
private noncomputable def m45 : Nat := certificateQuadGeo6R01PosZMask48
private noncomputable def m46 : Nat := certificateQuadGeo6R01PosZMask49
private noncomputable def m47 : Nat := certificateQuadGeo6R01PosZMask50
private noncomputable def m48 : Nat := certificateQuadGeo6R01PosZMask51
private noncomputable def m49 : Nat := certificateQuadGeo6R01PosZMask52
private noncomputable def m49c0 : Nat := certificateQuadGeo6R01PosZMask53
private noncomputable def m50 : Nat := certificateQuadGeo6R01PosZMask54
private noncomputable def m51 : Nat := certificateQuadGeo6R01PosZMask55
private noncomputable def m52 : Nat := certificateQuadGeo6R01PosZMask56
private noncomputable def m53 : Nat := certificateQuadGeo6R01PosZMask57
private noncomputable def m54 : Nat := certificateQuadGeo6R01PosZMask58
private noncomputable def m55 : Nat := certificateQuadGeo6R01PosZMask59
private noncomputable def m56 : Nat := certificateQuadGeo6R01PosZMask60
private noncomputable def m57 : Nat := certificateQuadGeo6R01PosZMask61
private noncomputable def m58 : Nat := certificateQuadGeo6R01PosZMask62
private noncomputable def m59 : Nat := certificateQuadGeo6R01PosZMask63
private noncomputable def m60 : Nat := certificateQuadGeo6R01PosZMask64
private noncomputable def m61 : Nat := certificateQuadGeo6R01PosZMask65
private noncomputable def m62 : Nat := certificateQuadGeo6R01PosZMask66
private noncomputable def m63 : Nat := certificateQuadGeo6R01PosZMask67
private noncomputable def m64 : Nat := certificateQuadGeo6R01PosZMask68
private noncomputable def m64c0 : Nat := certificateQuadGeo6R01PosZMask69
private noncomputable def m65 : Nat := certificateQuadGeo6R01PosZMask70
private noncomputable def m66 : Nat := certificateQuadGeo6R01PosZMask71
private noncomputable def m67 : Nat := certificateQuadGeo6R01PosZMask72
private noncomputable def m68 : Nat := certificateQuadGeo6R01PosZMask73
private noncomputable def m69 : Nat := certificateQuadGeo6R01PosZMask74
private noncomputable def m70 : Nat := certificateQuadGeo6R01PosZMask75
private noncomputable def m71 : Nat := certificateQuadGeo6R01PosZMask76
private noncomputable def m72 : Nat := certificateQuadGeo6R01PosZMask77
private noncomputable def m73 : Nat := certificateQuadGeo6R01PosZMask78
private noncomputable def m74 : Nat := certificateQuadGeo6R01PosZMask79
private noncomputable def m75 : Nat := certificateQuadGeo6R01PosZMask80
private noncomputable def m76 : Nat := certificateQuadGeo6R01PosZMask81
private noncomputable def m77 : Nat := certificateQuadGeo6R01PosZMask82
private noncomputable def m78 : Nat := certificateQuadGeo6R01PosZMask83
private noncomputable def m79 : Nat := certificateQuadGeo6R01PosZMask84
private noncomputable def m80 : Nat := certificateQuadGeo6R01PosZMask85
private noncomputable def m81 : Nat := certificateQuadGeo6R01PosZMask86
private noncomputable def m82 : Nat := certificateQuadGeo6R01PosZMask87
private noncomputable def m83 : Nat := certificateQuadGeo6R01PosZMask88
private noncomputable def m84 : Nat := certificateQuadGeo6R01PosZMask89

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [75385, 246887, 75429, 102199, 75609, 83086, 54878, 98402, 100663, 50901, 50758, 40891, 100684,
    54945, 146654, 109532, 54970, 164319, 240, 30041, 9331, 23093, 129921, 33848, 91450, 85431,
    130021, 9549, 215022, 134830, 23224, 86820, 261771, 185076, 75961, 38361, 472, 137168, 624,
    63681, 146699, 188627, 52761, 102375, 27834, 102392, 63486, 274752, 109619, 235499, 183020,
    76175, 10943, 215215, 10755, 31356, 219626, 23382, 127984, 63827, 76268, 23133, 23294, 89698,
    104343, 10682, 236072, 219681, 118897, 64307, 114125, 225912, 290778, 161051, 63877, 51668,
    104950, 1038, 76140, 191282, 54025, 55399, 98613, 1263, 266017, 82357, 1197, 221465, 83753,
    234850, 237929, 248696, 103480, 28147, 100860, 263204, 202244, 191596, 100266, 252457, 136222,
    101413, 55889, 80442, 80756, 85893, 219577, 82232, 104404, 88867, 23348, 48457, 120330, 55752,
    64024, 104929, 215176, 155273, 120587, 10164, 164719, 64631, 1441, 30164, 10982, 215474,
    252309, 266306, 230697, 171218, 90060, 35749, 120856, 121044, 290789, 28532, 225115, 31739,
    155896, 11758, 220109, 131957, 81293, 240349, 87248, 29101, 197799, 265330, 51721, 155794,
    219960, 161068, 65702, 159163, 238196, 76580, 190122, 155199, 25229, 32230, 188783, 145882,
    196800, 120879, 260805, 50378, 272849, 146998, 93639, 11760, 78203, 221583, 221590, 243509,
    206378, 84161, 284203, 105951, 118167, 112534, 184174, 119140, 122083, 25523, 205697, 290808,
    198200, 250912, 91142, 90350, 15042, 15061, 165927, 40551, 58592, 39723, 181900, 159649,
    67593, 68897, 188835, 80614, 144475, 87132, 159024, 238272, 215244, 51732, 80654, 165260,
    160639, 28866, 166057, 87012, 78056, 241539, 30360, 155572, 215648, 134169, 220025, 103973,
    171157, 234909, 290823, 65366, 11620, 42117, 100313, 2550, 31873, 80471, 290847, 262147,
    50359, 279750, 152900, 153591, 37930, 56465, 24024, 48694, 170745, 11338, 220120, 137820,
    87450, 42390, 104741, 105907, 12558, 90130, 240380, 109985, 176518, 14304, 14330, 112594,
    98864, 290858, 147857, 58124, 13327, 290875, 66105, 58150, 290892, 114511, 290904, 43313,
    267476, 66804, 68497, 13398, 143202, 135227, 14547, 122241, 128339, 105416, 110152, 156193,
    138573, 161745, 216184, 225778, 253290, 88575, 223729, 219869, 219894, 147670, 207513, 114747,
    220276, 12764, 110286, 165801, 13853, 230725, 230751, 143411, 192050, 177155, 221630, 51636,
    192371, 105771, 115484, 98754, 290914, 102776, 78746, 112969, 221514, 67396, 54678, 3185,
    24231, 135384, 219911, 103021, 67577, 88580, 77925, 33893, 98807, 154173, 155647, 147008,
    65175, 112356, 290934, 89758, 34379, 236089, 287306, 41436, 247095, 247347, 131758, 215667,
    88905, 77410, 13089, 231749, 252355, 105989, 92972, 227007, 102991, 114446, 240846, 25577,
    13311, 121643, 112452, 13347, 112652, 230066, 248966, 15314, 235075, 155113, 256316, 51500,
    138189, 3688, 67712, 271189, 127872, 110229, 209356, 253278, 29219, 220251, 123033, 138950,
    121802, 106429, 290953, 232920, 219873, 161807, 111336, 114707, 148308, 105622, 3082, 156339,
    290966, 132129, 173288, 243398, 30517, 290976, 226694, 38130, 67292, 67327, 105719, 68841,
    220358, 216120, 243841, 93432, 210154, 164094, 115614, 4331, 92519, 24329, 64895, 87168,
    14193, 131098, 185514, 291005, 115132, 112631, 185999, 39444, 191383, 200243, 291010, 203420,
    52594, 184221, 176622, 226922, 57365, 68081, 237981, 171441, 14796, 214436, 4141, 12735,
    291032, 279851, 123060, 29296, 220319, 201597, 66355, 123279, 43019, 99081, 3214, 138979]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [273039, 100430, 160751, 291051, 291067, 291079, 154492, 216223, 115671, 291096, 183915, 291119,
    161856, 216252, 291133, 78856, 251850, 69129, 291144, 183930, 238429, 203953, 156872, 291159,
    291174, 159842, 291196, 291207, 291227, 291234, 291250, 204231, 273179, 221933, 119402,
    291272, 148985, 291282, 281836, 291303, 220472, 208082, 291325, 149075, 195665, 291334,
    291350, 291363, 216822, 291386, 251967, 220547, 291405, 247752, 268004, 172953, 291408, 36640,
    90689, 291428, 291453, 272654, 272656, 139859, 157205, 26162, 26206, 5830, 213876, 160071,
    116982, 275991, 94769, 291470, 273463, 190570, 52291, 203494, 291472, 149548, 123382, 17208,
    130584, 291488, 291511, 291530, 271484, 143441, 143470, 291544, 291561, 291576, 235243,
    291598, 291601, 132656, 291618, 17310, 289389, 291634, 291660, 291674, 149661, 291685, 32943,
    178797, 270480, 291708, 291721, 135444, 247927, 291730, 291758, 291761, 238852, 208356,
    291784, 291799, 267107, 289435, 160870, 208406, 274637, 291819, 238897, 291827, 291845,
    291863, 59739, 95414, 238982, 238992, 187028, 291883, 274652, 291891, 187064, 291904, 268345,
    150238, 291933, 291943, 230225, 176050, 291954, 248063, 245150, 214070, 46046, 237679, 187221,
    291973, 291991, 46128, 292006, 7638, 128922, 81855, 292017, 292033, 217784, 292051, 292077,
    18423, 292092, 292108, 292114, 124574, 60324, 292135, 150375, 18468, 292157, 251002, 18678,
    201878, 292168, 179366, 268906, 292179, 292193, 96195, 271919, 292210, 214398, 205789, 124951,
    60717, 254731, 217896, 125049, 252061, 217948, 204904, 237476, 153072, 72961, 179603, 284959,
    290023, 221055, 292230, 292243, 292267, 292274, 46785, 8503, 8542, 292288, 265638, 130727,
    205034, 283949, 292304, 73231, 292332, 292344, 292365, 292373, 179853, 19662, 53781, 292397,
    248371, 73363, 187596, 292400, 254960, 292417, 85055, 174867, 272028, 172363, 218250, 292447,
    282482, 252170, 292460, 267287, 292479, 245916, 292483, 180016, 19940, 230422, 292502, 288454,
    125846, 284014, 292526, 20051, 281000, 218413, 284047, 169172, 135830, 292532, 151014, 221136,
    218495, 292558, 285009, 169210, 221160, 125928, 221172, 130800, 292564, 292584, 53818, 221230,
    292593, 260207, 292616, 8944, 163997, 180130, 281158, 292639, 292642, 158833, 237233, 292662,
    269485, 126134, 189746, 62093, 292684, 292698, 292707, 292729, 201120, 260358, 269583, 282737,
    188143, 103877, 188159, 191172, 218806, 188211, 214217, 292739, 223278, 292761, 218865,
    292774, 260433, 20754, 234508, 108289, 292786, 118737, 205474, 292810, 292818, 292846, 246562,
    74673, 292850, 292872, 292880, 292906, 292913, 136061, 266689, 21687, 292940, 288913, 292952,
    292961, 181070, 276103, 292977, 113567, 292997, 293009, 281608, 210724, 182917, 221743,
    293038, 169679, 221289, 221307, 221322, 109229, 169777, 205598, 240137, 293045, 241530, 80099,
    142855, 201283, 219327, 293070, 293073, 293095, 221334, 205941, 136070, 136091, 200124,
    126958, 293107, 219328, 213679, 293133, 98304, 126969, 29804, 221417, 231994, 293141]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 22264, 52518, 52900, 27459, 60, 214795, 27589, 27447, 214848, 50712, 127122, 75797, 219447,
    22461, 127, 48186, 48238, 53973, 76194, 82216, 104109, 35557, 219469, 86262, 55103, 214892,
    383, 219475, 27949, 27953, 40857, 113779, 34254, 27680, 37855, 75692, 111536, 623, 103804,
    206056, 219489, 232528, 281741, 154030, 48195, 91433, 163393, 219513, 215072, 83572, 34766,
    119577, 131086, 76851, 277, 63268, 63374, 9534, 9489, 89297, 31402, 88451, 225009, 55384,
    30003, 160937, 98600, 160499, 111504, 729, 100743, 80426, 152029, 55599, 40415, 100810, 23277,
    38694, 269936, 12502, 171401, 78480, 166914, 92493, 165897, 120248, 76752, 51662, 127537,
    2130, 225851, 170988, 127393, 1666, 30133, 1417, 219706, 1615, 31330, 1271, 219922, 64206,
    170380, 64046, 76624, 56816, 131927, 2009, 3465, 3486, 219814, 197958, 65969, 118059, 39323,
    220157, 220238, 173569, 123023, 144759, 224368, 220289, 122508, 216085, 43638, 13779, 215599,
    136322, 52140, 128604, 90435, 30123, 220393, 104387, 89916, 51280, 104768, 154158, 32166,
    243071, 215141, 55993, 131771, 1085, 56016, 56038, 23914, 219652, 91743, 170389, 1317, 215605,
    111263, 160553, 219738, 219945, 159369, 160955, 215223, 219983, 1751, 215258, 215395, 81149,
    147057, 91967, 152729, 219790, 163475, 191826, 65909, 25257, 161617, 57825, 145821, 165403,
    57012, 114401, 98710, 53123, 57101, 215551, 56610, 11935, 101236, 92836, 53410, 78504, 66969,
    53480, 42717, 119762, 115360, 4147, 220271, 170471, 211924, 191735, 137899, 121833, 51598,
    93241, 48883, 39628, 93271, 170916, 13923, 42970, 105706, 43722, 32089, 68423, 4756, 84391,
    143437, 34043, 181880, 30298, 224486, 91156, 215961, 212171, 202815, 220437, 44313, 167346,
    216713, 220491, 216781, 116709, 220521, 220528, 171926, 216843, 107616, 216906, 220583,
    228027, 221066, 135782, 222099, 158652, 19560, 221094, 221131, 218421, 135813, 293162, 174916,
    281044, 221726, 191517, 218512, 33264, 175022, 20245, 206901, 81978, 8973, 128991, 180166,
    293180, 74669, 74688, 293188, 274415, 293208, 21561, 266676, 221237, 173020, 225630, 75000,
    219241, 88289, 219286, 221352, 229899, 221372, 279663, 234811, 221405, 221433]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [54779, 27653, 50781, 80349, 55024, 22569, 49484, 29858, 22402, 9234, 75582, 22590, 82051,
    50971, 76157, 34211, 99542, 41117, 91713, 75983, 114950, 52556, 87372, 54044, 221474, 197781,
    215285, 221563, 175649, 215702, 197706, 215366, 127828, 252767, 200424, 128657, 78810, 57616,
    221652, 162030, 218444, 270101, 209968, 221263, 211287, 221752, 111045]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [29816, 27653, 50781, 22569, 37562, 201529, 55024, 49484, 88853, 63256, 63163, 134108, 224197,
    10902, 76157, 75582, 99542, 22590, 99940, 91713, 197781, 14825, 43697, 114950, 285043, 222020,
    87374, 101439, 54044, 41367, 38765, 23469, 103519, 221474, 159347, 92607, 137988, 215285,
    67600, 215702, 153176, 215721, 155595, 197706, 240819, 221612, 215366, 127828, 176648, 100055,
    106760, 293224, 128657, 78810, 221652, 238772, 218076, 221084, 293244, 218203, 218444, 209968,
    221263, 200100, 211287]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54779, 27649, 80349, 153139, 55024, 22568, 29858, 215033, 75582, 9234, 64337, 50749, 246940,
    82051, 50971, 99542, 41117, 91713, 128657, 27883, 23673, 170510, 197781, 215285, 221561,
    240819, 251756, 252767, 53534, 77115, 57616, 70406, 221652, 162030, 218444, 274172, 29646,
    209968, 221263, 221752, 293258, 111045]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [37562, 27653, 50781, 55024, 31042, 153139, 246940, 9966, 88853, 9234, 29858, 224197, 75582,
    82051, 76157, 52556, 99940, 101439, 247067, 103519, 750, 191999, 14825, 114950, 285043, 80546,
    54046, 221474, 80521, 137988, 215285, 67600, 221561, 120821, 215702, 153176, 240273, 240819,
    101605, 215366, 207500, 262706, 106589, 170928, 3102, 106760, 57616, 221652, 238772, 219045,
    293269, 209968, 202114, 111045]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22264, 52900, 82025, 27459, 37562, 27589, 27447, 214795, 103804, 22461, 144817, 48150, 48190,
    40787, 63163, 201529, 91433, 75797, 75558, 63268, 82095, 50781, 48238, 113779, 277, 76194,
    53973, 214892, 134055, 55103, 383, 172800, 219479, 206056, 9194, 40817, 9534, 35557, 9503,
    91551, 9612, 54846, 34766, 172705, 34254, 219447, 55245, 80454, 34814, 63892, 225893, 623,
    88386, 281741, 225670, 154030, 76157, 48195, 83231, 88853, 215072, 88455, 10517, 10902, 76851,
    219513, 100810, 23469, 184606, 183513, 23864, 224197, 50303, 76185, 85557, 129963, 80521,
    158870, 80536, 29856, 225851, 131771, 31330, 1271, 89297, 85907, 89390, 223576, 154014, 75671,
    2130, 160937, 30133, 152029, 146775, 55384, 127393, 222020, 55993, 1463, 87097, 50923, 3465,
    98710, 40415, 127537, 1666, 154158, 23839, 76218, 91048, 51156, 120619, 41391, 103519, 56038,
    64046, 76817, 219804, 41692, 92794, 40439, 232799, 197958, 153176, 223415, 215366, 127828,
    220157, 101695, 166914, 220289, 165897, 120248, 99940, 120627, 28384, 63774, 1239, 170380,
    221474, 23914, 64750, 1325, 48495, 219983, 215285, 67600, 203869, 82432, 130458, 56385, 42190,
    155760, 48668, 240273, 240819, 221612, 42323, 29077, 102937, 183892, 112430, 200361, 190250,
    32301, 122926, 66078, 12584, 276221, 215766, 12623, 147580, 222403, 15296, 163587, 238294,
    171393, 123023, 144759, 14825, 115360, 122508, 216085, 13779, 240435, 123229, 225179, 123257,
    110308, 43697, 85513, 136322, 3102, 52140, 67380, 114950, 4756, 201019, 285043, 30123, 128657,
    104387, 51280, 101439, 54046, 55611, 40456, 215098, 64521, 91743, 170389, 88676, 215605,
    159369, 225712, 238173, 2202, 215223, 215258, 92607, 137988, 41508, 93579, 206720, 93591,
    65688, 81168, 90015, 215970, 225748, 2383, 30225, 23767, 121289, 196284, 225103, 219790,
    48411, 136990, 215702, 215508, 87040, 57101, 215551, 48555, 165490, 50386, 215351, 77432,
    206613, 12502, 65611, 138411, 200324, 78246, 152769, 14238, 105929, 159217, 66664, 232815,
    58032, 128227, 105209, 25611, 111205, 105243, 106049, 85639, 171414, 78504, 153812, 156329,
    145570, 51568, 119762, 66235, 170471, 211924, 143263, 221865, 137899, 52090, 177060, 68193,
    86380, 48883, 36442, 215599, 93286, 170916, 93311, 172737, 195535, 66373, 225192, 132570,
    290485, 32089, 106760, 68423, 198085, 293287, 213760, 143437, 53002, 272950, 290426, 77058,
    77817, 135345, 67475, 181849, 67499, 235855, 134330, 284646, 293302, 293224, 91156, 215961,
    212171, 202815, 280050, 208057, 216680, 107482, 186495, 225956, 227558, 70383, 171926, 113952,
    116776, 221652, 212284, 101957, 167628, 107616, 70506, 161168, 86508, 237805, 70766, 240567,
    123358, 247900, 190658, 293323, 251989, 124576, 245334, 271851, 72583, 283586, 35114, 293333,
    252019, 293346, 293367, 72661, 82972, 72693, 179331, 204823, 283637, 293381, 293393, 284317,
    293409, 153521, 234092, 293434, 229058, 73191, 293450, 293459, 19560, 261163, 288364, 19845,
    179954, 34716, 183730, 191003, 293481, 218421, 169144, 174916, 174931, 281044, 218512, 134568,
    293499, 73640, 218553, 126016, 145344, 20245, 81978, 128991, 180162, 218635, 213257, 136451,
    218692, 99431, 97510, 210971, 269520, 199371, 293506, 20409, 74669, 219045, 219060, 293269,
    293530, 151689, 266676, 225630, 225976, 293542, 225660, 293560, 188439, 219278, 202114, 88289,
    265227, 219282, 117638, 117660, 246828, 221352, 221372]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 221761, 52518, 31004, 60, 40879, 219469, 75984, 50712, 40861, 49484, 22569, 127, 104109,
    82216, 27953, 119577, 31569, 75692, 134108, 99542, 22590, 63374, 100743, 111093, 63256, 30003,
    55599, 80802, 119117, 76752, 170988, 32166, 80426, 219594, 1085, 48370, 23277, 160553, 219945,
    219814, 162644, 197706, 38694, 173569, 53480, 67040, 51598, 200422, 100055, 43638, 24767,
    35035, 220437, 216713, 220528, 293575, 218076, 221066, 222099, 293244, 218203, 225830, 293590]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26, 54780, 221761, 40879, 60, 100699, 237857, 27787, 27953, 75726, 29952, 28105, 75692, 49484,
    52556, 99542, 119833, 31569, 100743, 23259, 225686, 120593, 1085, 23483, 22590, 170989,
    221776, 80418, 219922, 33906, 65844, 164964, 137533, 155595, 51479, 121490, 38694, 100055,
    24767, 238732, 218214, 230403, 47048]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 52518, 60, 27653, 127122, 50712, 91360, 100699, 219469, 104109, 246940, 86262, 40861,
    75582, 153139, 127, 214848, 82216, 119577, 50223, 28105, 23259, 27949, 160499, 30003, 75692,
    22590, 100743, 55599, 98600, 111504, 76752, 51662, 80546, 1615, 80802, 219814, 92493, 52556,
    63374, 27953, 89916, 81039, 32166, 80426, 247067, 219594, 23277, 219945, 37351, 147057,
    163475, 181434, 165403, 57012, 101605, 39323, 56610, 207500, 173573, 78480, 191999, 53480,
    191735, 51598, 243830, 237689, 84391, 112984, 293603, 216713, 222857, 116709, 220528, 221066,
    125530, 191517, 206901, 109499]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [54780, 221761, 40879, 91360, 27787, 40926, 23203, 100699, 50223, 222133, 127, 246940, 237857,
    219469, 38331, 27949, 145699, 75726, 183195, 247035, 30001, 52556, 63374, 23259, 23697,
    191341, 215733, 63256, 225686, 23483, 91819, 147141, 155595, 77466, 12602, 152140, 50802,
    80546, 170989, 32186, 48370, 56016, 53036, 51368, 33906, 215437, 222344, 3350, 137533, 101594,
    56610, 242316, 105975, 293628, 134013, 248952, 105170, 240395, 138093, 222431, 226890, 185658,
    225792, 293643, 293658, 222878, 217105, 293668, 293683, 47048, 245925, 293704, 229854]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 22264, 54779, 52518, 52900, 251508, 127122, 22527, 100772, 75582, 50712, 51081, 113779,
    383, 27949, 219469, 63420, 246940, 55024, 82216, 29858, 82051, 104109, 127, 100633, 214818,
    154030, 219489, 22568, 91433, 219513, 170178, 48195, 153139, 88853, 232528, 37876, 50971,
    183517, 37855, 9489, 63360, 111504, 52556, 80426, 55599, 1022, 127537, 136960, 55631, 98600,
    247067, 1615, 92493, 165897, 185816, 100810, 64273, 160937, 76616, 55846, 170510, 64206,
    23697, 23277, 165166, 1701, 154073, 172895, 252767, 11406, 13779, 215599, 136322, 3102, 68404,
    53257, 41996, 201019, 247655, 118156, 25028, 57616, 80546, 37890, 98576, 243071, 215147,
    23673, 76327, 219706, 215166, 56174, 144850, 241168, 31330, 160499, 235675, 30057, 37589,
    170380, 188701, 76624, 219652, 170389, 88676, 111263, 109899, 159369, 238173, 265762, 119080,
    215223, 137988, 41508, 99972, 102819, 3304, 81149, 221561, 76954, 85930, 219790, 11698,
    181432, 265369, 219814, 163499, 161641, 51799, 92804, 30245, 11783, 240819, 230876, 121480,
    105050, 35965, 56610, 251756, 121182, 56631, 53410, 43638, 106589, 240435, 51626, 93286,
    170912, 243830, 248799, 177650, 32566, 68391, 248747, 185798, 84391, 143427, 34043, 272950,
    216138, 67516, 224486, 103635, 53534, 30123, 14152, 112509, 267916, 267922, 216740, 220491,
    116709, 193003, 79038, 220528, 276237, 293716, 101957, 263974, 107616, 70510, 280235, 247767,
    293729, 97094, 293751, 174916, 191517, 218512, 293766, 61712, 61803, 33264, 29646, 152706,
    293779, 126050, 9015, 293797, 181039, 221237, 246677, 181087, 293810, 219241, 142745, 205988,
    219282, 126722, 111045, 209061, 221433]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [50197, 9234, 40872, 224837, 30957, 27459, 27447, 75814, 206056, 27616, 80349, 75692, 60, 50802,
    117773, 9534, 86262, 242787, 88451, 76851, 55384, 50749, 267, 111536, 242674, 706, 224315,
    40415, 51280, 10544, 22893, 28754, 91743, 750, 160553, 28788, 49673, 219983, 99736, 114401,
    220157, 29116, 13923, 215943, 105706, 128657, 246663, 173020, 225630, 272781, 246828, 221752,
    234811]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [27459, 27447, 27616, 22461, 103804, 206056, 55103, 75814, 86262, 131086, 172814, 80349, 75692,
    60, 9534, 117773, 76851, 242674, 55384, 88451, 111536, 2130, 1666, 261258, 77773, 285043,
    76752, 40415, 51280, 225851, 154158, 55993, 152029, 103519, 219922, 87097, 221474, 23914,
    91743, 1317, 160553, 219738, 219983, 56816, 293833, 293845, 57012, 48555, 220157, 253127,
    215943, 105706, 13950, 24908, 68423, 91156, 203477, 192990, 212284, 216906, 218421, 135813,
    221726, 163979, 61849, 20245, 81978, 246663, 225630, 246828, 221372]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [50197, 40872, 224837, 30957, 27788, 80349, 172814, 75692, 50802, 119521, 242787, 50749, 22893,
    10642, 76851, 175411, 267, 706, 28754, 50923, 160553, 201462, 224315, 127352, 10544, 50939,
    10116, 10442, 136898, 152019, 103519, 117883, 38931, 160955, 49673, 219983, 99736, 109785,
    173487, 105038, 29116, 165567, 256932, 94007, 114859, 105706, 13950, 4209, 37477, 276472,
    203477, 192990, 247738, 182195, 247848, 81789, 248570, 240076, 272781, 117633, 246828, 234811]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [50197, 40872, 30959, 27459, 27788, 242674, 80349, 172814, 75692, 50802, 117773, 88451, 50781,
    10642, 76851, 37330, 175411, 242787, 267, 111536, 152019, 56580, 201462, 29116, 40415, 51280,
    127352, 10544, 10116, 91022, 103519, 38931, 23914, 160553, 271162, 256932, 13950, 77773,
    24908, 85513, 4209, 285043, 37477, 203477, 192990, 247738, 263967, 247848, 248570, 225630,
    246828, 275066]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [52518, 27459, 37562, 22461, 75582, 127122, 9194, 40817, 144817, 91360, 127, 246940, 104109,
    153139, 219469, 158870, 28105, 55103, 31087, 50223, 76194, 80536, 55056, 48238, 34766, 219479,
    119983, 82216, 246950, 172800, 134055, 91551, 37570, 27949, 113779, 9864, 50830, 242674,
    120159, 9663, 219513, 37219, 9966, 88853, 55599, 88386, 23697, 224197, 240248, 146833, 104143,
    100761, 91629, 99957, 88451, 85559, 196714, 9489, 196769, 37876, 1022, 154158, 91022, 55631,
    103519, 240185, 263224, 185164, 247035, 183513, 109652, 80546, 225851, 23259, 23914, 23277,
    83365, 230652, 232570, 261705, 246999, 129963, 76851, 52556, 63360, 51662, 40415, 170988,
    256877, 261258, 55384, 127537, 1666, 56221, 241168, 41200, 91729, 104294, 120627, 247067,
    37589, 221474, 88676, 48433, 55611, 131770, 120619, 1161, 56016, 76624, 37330, 48668, 240273,
    201462, 4209, 243071, 50277, 215166, 215098, 53036, 154073, 159396, 266052, 155687, 12157,
    225103, 3411, 76923, 57775, 28508, 11698, 181434, 56385, 92804, 11783, 76726, 56610, 42323,
    88470, 127853, 121222, 77466, 105929, 181539, 183892, 200361, 89689, 105209, 240395, 101695,
    66770, 173573, 66175, 191999, 53480, 24699, 293869, 85513, 52140, 118958, 15106, 285043,
    176748, 51280, 101439, 98576, 34292, 225712, 265762, 37351, 137988, 104616, 3304, 1798, 42082,
    284174, 101004, 90015, 256904, 30225, 91030, 176468, 196284, 183265, 221968, 91967, 67616,
    163475, 2060, 32252, 183597, 155760, 40439, 153176, 165403, 240819, 101594, 35965, 101605,
    39323, 77432, 121182, 102937, 242316, 159217, 136271, 263276, 67656, 248952, 122926, 143322,
    293881, 12602, 25611, 128263, 13288, 293895, 106063, 122162, 66721, 36302, 106089, 203788,
    118243, 2846, 57394, 177007, 52851, 106386, 51568, 53502, 115360, 293913, 170471, 155978,
    290161, 253127, 248799, 77773, 24908, 136322, 3102, 132570, 92493, 32089, 106760, 67380,
    112984, 163652, 293224, 293929, 76218, 51156, 81077, 214610, 173703, 2225, 209989, 215223,
    160612, 225069, 36139, 89978, 65672, 206720, 81132, 54645, 56253, 65267, 80893, 293950,
    225748, 84141, 12272, 121289, 234980, 136990, 12353, 137533, 249089, 56969, 153754, 11911,
    131973, 28303, 41749, 293966, 104004, 104767, 135115, 200324, 203740, 152783, 242320, 102450,
    138057, 247184, 101249, 127860, 66078, 105252, 12623, 81392, 25624, 231499, 51914, 252924,
    237133, 42478, 181756, 13414, 100412, 143374, 237965, 51518, 256331, 92412, 88536, 251797,
    177607, 147656, 78386, 110248, 274892, 131454, 156329, 14825, 42717, 293980, 166413, 29233,
    265418, 66235, 110264, 42755, 211924, 191735, 143263, 221865, 137899, 198041, 67106, 166462,
    293989, 36428, 53238, 24133, 198053, 240435, 93286, 13881, 170916, 170928, 177650, 41996,
    143437, 290426, 49966, 247655, 77884, 57615, 106872, 294003, 139053, 294029, 238384, 294033,
    241757, 167186, 293603, 171830, 174123, 202815, 164112, 5456, 294057, 294068, 208057, 216693,
    222857, 241022, 154658, 203477, 192990, 216748, 116709, 294089, 294111, 294119, 212284,
    294132, 263967, 263974, 220583, 294152, 162895, 86508, 257995, 240567, 162118, 79170, 294167,
    293658, 190658, 294190, 294192, 264163, 294220, 44854, 71177, 294239, 268269, 187007, 294250,
    84725, 294259, 217713, 7329, 268560, 60030, 99379, 46156, 248095, 152801, 233854, 248118,
    268712, 29563, 294286, 18449, 72583, 283586, 294288, 124701, 294312, 251022, 60361, 206035,
    293367, 72693, 294331, 179331, 283637, 294338, 293393, 284317, 293409, 283711, 150554, 294353]
private theorem eq17c0 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, 4) (1, 1, 0) c17c0
  = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [18879, 179507, 72897, 202945, 294382, 260022, 294398, 141153, 79663, 294415, 294424, 293434,
    239449, 294436, 8600, 8634, 245746, 73191, 130787, 294459, 293450, 294479, 19560, 261136,
    125530, 294489, 294497, 294521, 294532, 294547, 294561, 218421, 97167, 191517, 294591, 61849,
    126016, 294599, 152706, 126050, 20245, 206901, 81978, 180166, 218635, 136451, 62225, 110795,
    293704, 293506, 294620, 294628, 234450, 37034, 20795, 294654, 182860, 126428, 294668, 219060,
    294681, 294688, 85169, 293188, 293269, 294716, 21560, 21576, 266676, 153895, 269777, 225630,
    225976, 181087, 293560, 119509, 205988, 294725, 202114, 240126, 246828, 80169]
private theorem eq17c450 : m17c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, 4) (1, 1, 0)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, 4) (1, 1, 0) (c17c0
  ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [26, 22264, 52900, 27447, 214795, 50712, 40787, 50781, 75797, 100633, 100772, 35557, 55024,
    75814, 48195, 40857, 623, 48186, 34254, 91433, 383, 214884, 29858, 76157, 100699, 83231,
    154030, 232528, 75620, 215072, 119577, 120370, 223576, 206056, 89297, 63268, 9534, 111536,
    99940, 100810, 160937, 98600, 23864, 152029, 111504, 243104, 80521, 165897, 55993, 1615,
    31330, 64046, 219652, 56176, 196375, 1751, 36151, 220157, 53410, 171393, 207500, 216085,
    114950, 293287, 2130, 28386, 76616, 41391, 56174, 188701, 64521, 170389, 1317, 111263, 219945,
    159369, 2202, 119080, 219983, 1763, 93579, 81149, 120821, 203869, 120987, 92794, 219814,
    215702, 163499, 293845, 197958, 57012, 11887, 220238, 78504, 262706, 238143, 224368, 52090,
    122508, 106589, 243830, 215943, 68423, 4756, 84391, 294737, 77853, 293302, 49000, 57616,
    35073, 294767, 167346, 216713, 220528, 238772, 107616, 221066, 239461, 293459, 283980, 174916,
    218512, 294772, 293180, 108822, 219278, 265227, 219282, 221433]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22264, 52900, 82025, 80194, 27447, 214795, 40787, 27787, 63163, 127015, 50781, 82095, 48150,
    37835, 75558, 145392, 80346, 35557, 222133, 55245, 48195, 63268, 623, 34254, 48186, 34814,
    246968, 91433, 118882, 383, 146673, 76157, 100699, 50802, 83231, 154030, 158937, 99940,
    145699, 184606, 86355, 215072, 89297, 10902, 146775, 197275, 75620, 248897, 152029, 223576,
    165897, 75671, 80304, 1644, 222020, 160937, 23839, 51129, 23864, 55993, 215285, 36151, 249337,
    219804, 92794, 197958, 57018, 220157, 12502, 238294, 171393, 192007, 166914, 43697, 15135,
    9534, 104387, 63774, 81039, 54046, 41391, 23483, 219640, 76817, 226045, 170389, 56176, 64239,
    196375, 265256, 219983, 1751, 147213, 93579, 161233, 67600, 258427, 147100, 132228, 203869,
    266715, 177226, 215702, 151989, 191669, 293845, 272350, 185581, 105033, 105050, 221612,
    215366, 138411, 14238, 37374, 232815, 128227, 293628, 105170, 105243, 222411, 138093, 163587,
    171414, 4684, 78504, 153812, 119762, 52090, 263096, 216085, 209208, 36442, 225179, 123257,
    237689, 4756, 213760, 66447, 235855, 284646, 91156, 294784, 160818, 227457, 293637, 222878,
    217105, 17366, 245334, 283620, 252019, 96157, 294803, 294824, 234092, 8452, 239461, 229058,
    174916, 174931, 281044, 145344, 294772, 97510, 210971, 269520, 74669, 219278, 229854, 117638]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [22264, 22308, 52900, 80194, 50712, 30959, 50731, 50781, 100772, 100633, 22568, 22856, 35557,
    76084, 48195, 40857, 55024, 127184, 75532, 137162, 219489, 118882, 383, 242911, 145392, 91433,
    267, 29858, 232528, 82051, 146673, 206980, 10642, 50802, 242961, 154030, 160495, 294842,
    23938, 215185, 145699, 38464, 234880, 260737, 120370, 243104, 196375, 170178, 136960, 222026,
    160937, 37890, 38931, 175411, 102819, 29116, 215072, 51005, 2130, 10116, 101089, 98600, 76616,
    243019, 56174, 144850, 1615, 103951, 112085, 219640, 219652, 164010, 109899, 294863, 81149,
    251742, 105050, 56631, 53410, 106414, 216085, 165897, 185816, 100015, 104768, 105079, 76341,
    54062, 31330, 160499, 55846, 235675, 30057, 188701, 213739, 215604, 28812, 1701, 98781, 1763,
    164863, 147213, 92615, 153326, 147100, 248782, 145914, 43126, 219814, 260764, 56935, 152123,
    166181, 122024, 138039, 92909, 201661, 251057, 232815, 185964, 203765, 14345, 137843, 155950,
    210008, 112854, 78504, 238143, 224368, 258878, 128582, 118133, 294867, 13728, 122508, 67304,
    243830, 294892, 68355, 84391, 201019, 276455, 25028, 57616, 15616, 69252, 294905, 144598,
    294922, 160818, 294931, 35073, 167346, 252489, 110692, 119028, 70821, 283980, 206599, 174916,
    294954, 29646, 61979, 294970, 117109, 269520, 248505, 255319, 108822, 196571, 21717, 246709,
    231157, 111045, 221433]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22264, 22308, 80194, 50781, 127015, 82095, 50731, 100772, 27787, 75558, 30959, 48150, 75532,
    37835, 126982, 145392, 80346, 76084, 35557, 9945, 127184, 242911, 623, 246968, 118882, 63407,
    137162, 151922, 76157, 146673, 222133, 127143, 88659, 745, 86355, 100699, 23203, 160495,
    164010, 145699, 75620, 50802, 49893, 279293, 258539, 197275, 66447, 51129, 221776, 23864,
    248897, 196375, 36151, 51005, 1644, 222026, 27729, 37890, 98600, 55993, 54062, 23483, 76843,
    226045, 28755, 265256, 28812, 1751, 1763, 294863, 153326, 247400, 251742, 29060, 138039,
    152940, 4684, 106360, 289311, 276473, 128677, 49000, 57616, 63268, 9534, 99940, 104768,
    105079, 10116, 81039, 101089, 10265, 76327, 1271, 219640, 64046, 170389, 213739, 1701, 147213,
    92615, 93579, 81149, 236109, 147100, 25194, 143189, 43126, 261720, 177226, 57842, 92794,
    219814, 260764, 76964, 56935, 57018, 127797, 251756, 14209, 247474, 122024, 58749, 201661,
    232815, 293628, 185964, 203765, 222403, 242338, 294980, 171414, 210008, 43603, 118133, 295005,
    263096, 67161, 67304, 213760, 294737, 272950, 100015, 283166, 32608, 295013, 144598, 294784,
    295035, 160818, 256968, 192948, 252489, 248830, 110692, 157295, 295044, 117064, 293637,
    217105, 17366, 103243, 72516, 46811, 283980, 145344, 73712, 294772, 294970, 180373, 250732,
    219153, 246709, 229854, 184561, 279656, 295063]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [54780, 37835, 80346, 9194, 40817, 22461, 54848, 83086, 54878, 27787, 63163, 144817, 235474,
    48160, 119929, 9211, 143038, 48238, 100697, 50781, 222133, 98399, 151919, 52731, 40891,
    164305, 27680, 75620, 82095, 22828, 28105, 63268, 158870, 80536, 172814, 146654, 50802, 31012,
    55056, 52556, 9534, 75558, 127326, 22785, 75726, 63407, 23203, 214905, 9489, 109582, 38382,
    119956, 88659, 40310, 37570, 134055, 183139, 120159, 230668, 137213, 63628, 196714, 55144,
    240169, 219513, 9853, 27819, 203302, 183163, 134832, 63610, 170127, 63877, 28704, 40456,
    41200, 221465, 82142, 191341, 183513, 154158, 63774, 81039, 215178, 23483, 240185, 266017,
    235491, 183020, 112224, 80752, 240237, 29974, 37330, 55384, 35669, 232570, 144012, 10765,
    146833, 76851, 219640, 83595, 250932, 56221, 136208, 98576, 50277, 241193, 215166, 55993,
    120619, 23259, 170389, 41401, 241155, 960, 35647, 83753, 80304, 91729, 88678, 127580, 109648,
    10116, 51129, 221776, 23864, 1263, 63837, 100860, 251612, 23839, 53036, 10872, 145533, 1317,
    184580, 1432, 23914, 64046, 226045, 54590, 76603, 89698, 54046, 76140, 104508, 1280, 1701,
    225069, 104653, 222344, 76580, 190122, 32228, 215498, 50376, 240819, 127797, 114378, 197797,
    81077, 173691, 225712, 35876, 65109, 147203, 42030, 207026, 65651, 191658, 161233, 80853,
    41559, 295084, 231187, 207389, 285092, 30225, 3392, 120910, 131098, 171157, 267351, 225103,
    11626, 234980, 39214, 83510, 77355, 257360, 219788, 188783, 166150, 290847, 65909, 133716,
    215702, 152900, 76964, 56465, 155896, 11758, 226205, 131957, 30417, 28544, 48555, 105033,
    11304, 127820, 42323, 38998, 127520, 269936, 12450, 240875, 11987, 102937, 138411, 183892,
    200912, 114418, 293628, 290995, 105170, 12602, 240395, 235075, 106089, 295100, 223429, 295106,
    215833, 247614, 51602, 25820, 290161, 248797, 12847, 52140, 175863, 24926, 77817, 66447, 1751,
    154111, 37351, 100275, 184659, 93579, 294863, 42082, 133709, 80893, 78056, 241539, 236089,
    23767, 232968, 121291, 76923, 248782, 121315, 136990, 249337, 38975, 3467, 37906, 56880,
    41682, 40439, 28532, 102905, 223415, 24024, 240273, 42256, 81293, 101594, 88470, 127828,
    293966, 14209, 77466, 203740, 14238, 25503, 284220, 184160, 190147, 57245, 128227, 215757,
    110012, 240846, 25579, 293881, 222411, 295135, 13288, 14354, 138093, 101695, 290892, 13357,
    3589, 15314, 252924, 242353, 39444, 200772, 14574, 138539, 90179, 176935, 240289, 88523,
    271315, 3799, 128395, 222476, 231516, 257626, 112755, 177596, 4650, 32504, 175630, 24767,
    270321, 284864, 172737, 190167, 225792, 85513, 3102, 78746, 14005, 15061, 203467, 195544,
    118441, 181849, 113012, 163652, 30122, 101841, 77925, 76624, 171058, 284174, 89758, 84117,
    56773, 247343, 92767, 12353, 2060, 232426, 295142, 92794, 51479, 170745, 12016, 242316,
    200324, 12529, 242320, 93657, 231749, 78256, 81379, 136269, 248952, 58124, 152940, 85465,
    58148, 84184, 248966, 101696, 295165, 14498, 203788, 32373, 105405, 185774, 147973, 145976,
    138198, 267602, 29137, 171350, 93884, 83920, 295181, 265396, 58528, 143264, 251833, 290485,
    237689, 68391, 166653, 213760, 281495, 53257, 132171, 284628, 143437, 53002, 237342, 42009,
    106847, 135375, 276473, 293929, 91156, 77126, 88580, 181639, 200220, 147539, 122208, 3849,
    225121, 132060, 243913, 37465, 68053, 29296, 143404, 114925, 225192, 33816, 220373, 290418,
    247238, 272968, 32608, 222620, 156736, 295185, 99819, 91172, 207608, 295204, 203953]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [144598, 81658, 115870, 295218, 177891, 4932, 286929, 266423, 216347, 295236, 240511, 295263,
    295272, 49043, 240526, 201773, 44065, 84473, 295281, 148641, 171784, 295303, 214124, 295319,
    269973, 178138, 192745, 116226, 211512, 148804, 149056, 295329, 192976, 295348, 220505,
    295369, 119003, 278086, 175946, 193007, 149098, 216820, 295388, 116776, 149179, 294119,
    110692, 238722, 79070, 295404, 90697, 107641, 295410, 161168, 163784, 86508, 295427, 36658,
    79091, 81743, 107681, 295448, 291470, 237805, 186717, 44721, 295462, 247833, 216987, 186751,
    94896, 264005, 295479, 59194, 240585, 59236, 241112, 295498, 295513, 295522, 34610, 295546,
    17310, 217105, 244788, 59434, 238824, 178771, 285788, 294220, 186923, 44854, 71177, 295552,
    182355, 212508, 128802, 59715, 187007, 283285, 284260, 291881, 132753, 284676, 95485, 287852,
    295575, 217242, 59854, 217252, 6796, 295593, 30622, 295605, 26384, 295630, 225813, 172134,
    95633, 26503, 295645, 228498, 152382, 217566, 26539, 270746, 295657, 217600, 295677, 295686,
    241841, 220907, 217654, 285943, 45866, 217693, 286834, 242471, 176042, 291951, 295702, 245089,
    295726, 290288, 295729, 46156, 100222, 212785, 46191, 248095, 152801, 124416, 150304, 292059,
    60194, 29563, 295759, 18449, 251991, 295760, 60324, 283586, 292135, 283620, 295781, 150375,
    294312, 252019, 200520, 295800, 295818, 233912, 264341, 152485, 124768, 295832, 152502,
    179331, 295846, 283637, 124854, 295869, 235867, 245449, 195878, 60644, 242184, 283717, 205814,
    295878, 295890, 141153, 248314, 264353, 295919, 19067, 295921, 19183, 154935, 295946, 49182,
    172212, 179686, 295965, 37502, 267144, 295976, 295995, 296010, 252137, 79731, 288364, 286300,
    162378, 190968, 288387, 50063, 218274, 190977, 47048, 179936, 296031, 179954, 286344, 292479,
    191003, 292483, 289037, 19940, 205171, 8791, 274171, 97167, 195911, 174931, 296036, 133199,
    221726, 256800, 229248, 185030, 296053, 61707, 50079, 237839, 33200, 290124, 53818, 61830,
    296070, 187829, 284149, 141793, 79933, 145344, 296084, 296109, 218635, 296121, 143830, 210542,
    62093, 230448, 296130, 296150, 187960, 99431, 20326, 180251, 62225, 293704, 151238, 296170,
    201120, 296187, 99884, 296207, 237843, 218879, 260430, 260433, 37002, 296214, 206574, 108274,
    108289, 282420, 296225, 296244, 296270, 296281, 126291, 21177, 206158, 270086, 88172, 296296,
    242623, 242638, 242760, 169560, 21290, 296316, 296323, 117560, 201518, 74873, 296346, 225976,
    142680, 188374, 296363, 119509, 109213, 229854, 202114, 296383, 296388, 169777, 133505,
    248630, 205941, 33509, 129349, 295063, 169934, 103745, 109481, 98345, 296400, 229944]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [221761, 75385, 102199, 27459, 37310, 37566, 214795, 129395, 131569, 100663, 30987, 175, 75463,
    40879, 40926, 48186, 22569, 75609, 34273, 119833, 277, 48195, 104108, 119983, 9331, 31087,
    31088, 63256, 113779, 225686, 387, 242674, 91551, 54970, 104135, 86820, 75961, 109619, 257036,
    100743, 172705, 225670, 34814, 170044, 85907, 48150, 188627, 120593, 50303, 104467, 184606,
    230642, 211734, 237857, 23469, 30057, 37591, 64307, 240248, 51052, 75671, 28147, 10164,
    170380, 296423, 10336, 226130, 10517, 1666, 38765, 87097, 183195, 10783, 85557, 55397, 120726,
    30133, 120330, 76218, 219626, 1161, 231716, 89390, 181400, 93126, 225851, 215141, 127984,
    164719, 1271, 103519, 64506, 51368, 238173, 215551, 98855, 105929, 122926, 176518, 14330,
    152140, 102726, 232635, 198239, 185716, 148276, 110126, 105416, 78701, 40415, 88867, 51280,
    54536, 28384, 222020, 28054, 80778, 55631, 155273, 51156, 223595, 41391, 221474, 64783, 30337,
    92578, 215258, 90015, 31543, 290823, 101528, 203869, 290655, 164964, 121044, 145823, 154136,
    93639, 51867, 121490, 243509, 206378, 220157, 104705, 11401, 29115, 84161, 284203, 159217,
    112430, 226803, 296444, 105989, 134013, 102991, 105209, 290808, 12623, 98906, 242338, 185697,
    31976, 14547, 123060, 240435, 225935, 93311, 120248, 99940, 170989, 130301, 101439, 91048,
    50945, 64024, 23382, 1441, 10848, 30164, 170518, 56176, 104404, 214610, 215605, 51721, 154173,
    41508, 65175, 101460, 104616, 206720, 65688, 165260, 102818, 215285, 238196, 67600, 82561,
    3350, 81168, 215970, 225748, 23633, 14193, 215648, 240312, 220025, 192107, 185514, 183264,
    1953, 121337, 171218, 238057, 190200, 153176, 225115, 260805, 65451, 236679, 221583, 155912,
    48668, 114329, 28240, 50386, 42390, 137401, 12502, 13135, 177239, 198189, 92909, 190250,
    222368, 66078, 147857, 85639, 250912, 222431, 238294, 132400, 135227, 105382, 128375, 240401,
    110152, 113879, 2846, 161745, 215990, 226659, 93282, 32064, 175477, 30280, 67327, 177155,
    225179, 110308, 138781, 192371, 222067, 77744, 35035, 159671, 296453, 291065, 296468, 238384,
    244029, 69265, 241079, 296495, 296497, 244128, 177963, 285506, 296519, 186495, 210662, 227788,
    44514, 149548, 178680, 123382, 240595, 204397, 291544, 222878, 190658, 296528, 296552, 233567,
    59485, 291761, 290228, 238982, 239013, 274654, 245334, 277092, 296567, 296588, 204823, 268924,
    292193, 293393, 72759, 271919, 284317, 293683, 259944, 72945, 90837, 218214, 230403, 288454,
    20012, 213257, 136451, 229317, 296603, 73836, 210971, 296613, 33313, 234419, 239766, 126230,
    188211, 223278, 232325, 199495, 118737, 21760, 221743, 219278, 240086, 293045]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22264, 22307, 82025, 27447, 91433, 102355, 31569, 54945, 206056, 80454, 49484, 27953, 214934,
    9612, 76185, 225912, 215185, 27589, 9390, 22590, 154030, 37893, 98710, 215733, 118167, 12584,
    2130, 48370, 56038, 147034, 215366, 296633, 102692, 105951, 58020, 14304, 215766, 123257,
    220547, 153426, 293506, 221307, 219286]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [88370, 27515, 102355, 22863, 22417, 22336, 109567, 75751, 31569, 27589, 9169, 155096, 23092,
    184808, 99953, 241042, 201529, 54990, 38337, 31070, 22590, 83143, 27953, 158971, 31437,
    100877, 11095, 186203, 106155, 126982, 196958, 55588, 51309, 23898, 1512, 247034, 28857,
    50663, 12584, 242380, 87374, 101094, 37893, 1038, 24288, 241168, 48370, 237112, 41219, 89588,
    238184, 242232, 77317, 195414, 25229, 231454, 112144, 65514, 101607, 215366, 114393, 78246,
    215733, 185635, 164058, 15298, 226890, 132007, 85487, 77573, 14605, 283147, 231225, 192403,
    241066, 240458, 69129, 233876, 241135, 241141, 239609, 240947]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [82025, 88370, 246887, 91433, 91450, 50223, 54945, 85431, 241042, 9612, 54990, 23093, 206056,
    31437, 472, 234850, 225912, 76185, 126982, 246999, 90060, 177226, 215733, 105951, 118167,
    186203, 138189, 106155, 48433, 2130, 1038, 49893, 120587, 34292, 56038, 23898, 1512, 23697,
    82232, 215215, 41436, 77317, 195414, 154273, 91967, 25229, 163475, 28508, 13027, 197958,
    249089, 56969, 272350, 76726, 112144, 185581, 215366, 296633, 25523, 192247, 258745, 12584,
    215766, 121637, 25624, 226890, 135184, 155113, 13398, 216184, 123257, 296652, 220547, 296661,
    245925, 269520, 293506, 142062, 194635, 294654, 182867, 293038]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [88370, 102355, 22863, 22417, 109567, 31569, 155096, 242785, 296683, 38337, 99957, 241042,
    50792, 54990, 50223, 9401, 23898, 242380, 126982, 28016, 55588, 55778, 120587, 55752, 246999,
    13027, 177226, 118167, 163559, 58749, 258745, 58184, 192365, 283147, 1543, 37893, 24288,
    241168, 54005, 41219, 242236, 77998, 3304, 121305, 25229, 90060, 231454, 241264, 163243,
    272350, 112144, 65514, 185581, 65521, 101607, 285184, 114393, 153004, 12558, 90145, 25523,
    138451, 14304, 81392, 226890, 132007, 85487, 203420, 14605, 67716, 106667, 69129, 296698,
    119333, 178369, 296652, 124574, 296716, 294824, 240947, 294654, 182867]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [221761, 27515, 40284, 22327, 102355, 27459, 37310, 37566, 126982, 34172, 214795, 75463, 129405,
    131569, 30987, 175, 40879, 50792, 242785, 48186, 40926, 22863, 22417, 54990, 109567, 34273,
    89200, 9401, 22569, 222113, 23092, 48150, 113779, 54351, 9390, 31569, 91464, 75667, 48195,
    28016, 242674, 155096, 31070, 109533, 38337, 296683, 91551, 387, 38301, 38765, 230642, 55042,
    225686, 31088, 184808, 99953, 184606, 34814, 170044, 242697, 86820, 37893, 241042, 240248,
    10164, 100877, 170380, 34898, 10336, 226130, 197439, 131689, 181400, 120593, 41219, 10783,
    28147, 103519, 231716, 35708, 51005, 55778, 49580, 129553, 51156, 50945, 1219, 41391, 35568,
    104467, 54005, 35588, 65521, 241213, 29115, 102726, 31976, 14605, 242380, 120248, 55588, 1543,
    1406, 225851, 120726, 28056, 101094, 80778, 49893, 215141, 76218, 10207, 55640, 30164, 241168,
    64506, 91932, 221474, 38931, 1305, 170518, 184678, 81168, 192107, 28214, 147251, 144480,
    101528, 203869, 82432, 25229, 128082, 177226, 163243, 197978, 215551, 296734, 114329, 101607,
    143166, 242284, 104705, 202514, 12502, 114393, 102692, 176830, 177239, 105929, 181690, 163559,
    58749, 14267, 226803, 258745, 222358, 226847, 241287, 242338, 85639, 132007, 226567, 37700,
    105382, 13451, 66903, 112744, 93898, 156428, 105670, 238246, 240261, 77744, 99940, 48352,
    54536, 104948, 101439, 24288, 91048, 242213, 56176, 64783, 214610, 215605, 104792, 215258,
    232578, 154173, 197725, 242236, 215270, 238196, 67600, 225748, 154267, 170644, 247347, 121305,
    131758, 231454, 66562, 241264, 164964, 35766, 133985, 56913, 130478, 145823, 153176, 154136,
    65451, 236679, 272350, 51867, 121490, 65514, 221612, 215351, 112383, 220157, 51265, 13135,
    284203, 283077, 92909, 58754, 185635, 92962, 102991, 138451, 105209, 147382, 111211, 164058,
    147883, 232635, 222431, 85487, 192296, 128375, 43483, 240401, 110118, 67716, 14644, 51993,
    2846, 118293, 225024, 215853, 210717, 220197, 36389, 42550, 241358, 87301, 32064, 165827,
    283147, 175477, 177155, 238265, 222077, 115471, 35035, 159692, 69129, 296741, 94382, 296698,
    242407, 296497, 119333, 216409, 192613, 285506, 296767, 139434, 178680, 204397, 222864,
    242430, 284254, 296772, 290228, 239013, 225479, 217616, 124282, 245334, 251022, 296716,
    293393, 275136, 284317, 153698, 241644, 241453, 242540, 283846, 240947, 213257, 230793,
    229317, 73836, 223278, 286559, 232325, 296791, 288680, 194722, 239919, 239953, 176161, 199663,
    199676, 208980, 219278, 114031]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75385, 88370, 100663, 22336, 119983, 33641, 75751, 22590, 257543, 75609, 152982, 75961, 203203,
    1512, 31087, 87097, 37591, 11095, 93126, 148276, 10018, 23469, 1271, 64206, 237112, 42390,
    236245, 242112, 176518, 147599, 42977, 51280, 51309, 38914, 28384, 87374, 155273, 1161, 48370,
    23898, 30057, 30337, 89588, 101460, 104616, 238184, 147057, 82561, 91948, 11609, 170638,
    77317, 93639, 112144, 82625, 215733, 90145, 15298, 226890, 14547, 215990, 93311, 69265,
    274654, 296807, 79316, 72759, 294824, 293683, 240932, 241135]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22278, 22336, 85297, 33641, 22590, 119983, 214836, 103774, 257543, 111535, 104335, 75751,
    49586, 231179, 127046, 152982, 75961, 203203, 1271, 164743, 11095, 85907, 258187, 39322,
    93126, 225998, 10018, 48370, 23469, 237112, 55424, 11609, 155199, 13027, 82625, 105053,
    121561, 236245, 242708, 234927, 42977, 41977, 214932, 86320, 51309, 38918, 28384, 87374,
    170301, 104418, 23898, 30057, 11038, 33879, 55397, 104616, 238184, 147057, 144946, 39276,
    137518, 226735, 56534, 50386, 241616, 242112, 215733, 90145, 14296, 14547, 236322, 2911,
    128448, 90280, 205712, 242730, 212377, 233567, 209875, 242749, 252037, 293683, 124979, 240932,
    19246, 283861, 296818]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [75385, 88370, 127015, 9331, 75751, 50223, 146673, 22703, 103774, 214836, 170110, 75961, 127143,
    203203, 153580, 127, 31087, 30057, 37591, 11095, 1271, 102818, 13027, 39322, 121561, 42390,
    236245, 176518, 112660, 192365, 1022, 51309, 38918, 155273, 1161, 23898, 33879, 55397, 30337,
    104616, 11609, 144946, 56534, 105053, 50386, 11401, 242112, 90145, 242704, 122926, 101659,
    58184, 14547, 118242, 215990, 159803, 296836, 184957, 296848, 244029, 69265, 140148, 209875,
    274654, 60457, 124979, 296872, 288454, 234419, 182867]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [29, 75385, 22278, 50223, 99643, 35503, 75751, 22703, 111535, 55080, 103774, 31087, 203203,
    153580, 55424, 164635, 112660, 192365, 106716, 75821, 1022, 38918, 23848, 113795, 248897,
    55864, 164743, 37591, 13027, 226735, 39322, 121561, 296893, 236245, 58184, 147599, 41937,
    52191, 283274, 124979, 240932, 231115, 296908]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [75385, 52518, 102199, 88370, 127015, 27459, 37310, 126982, 37562, 129395, 127122, 100684,
    153139, 91360, 109567, 48150, 55103, 50794, 54990, 119983, 31087, 85431, 50223, 242785, 9331,
    246950, 27949, 63360, 127143, 296683, 91551, 75961, 9791, 29922, 109619, 9864, 145364, 146673,
    109614, 38404, 246968, 10666, 55457, 274752, 158937, 104467, 99957, 64307, 258539, 9945,
    88451, 76157, 240248, 113779, 241042, 38361, 1666, 49893, 37591, 261250, 242674, 48433, 63947,
    241168, 226111, 31642, 28363, 54536, 130301, 252588, 246999, 40415, 1644, 225851, 51156,
    219626, 1161, 23697, 38931, 81058, 231716, 137909, 51280, 23658, 55631, 10164, 55752, 127984,
    170518, 80593, 92582, 154173, 67600, 67616, 48668, 201460, 104004, 12558, 105929, 290808,
    31976, 198239, 281794, 226563, 13398, 226922, 32089, 114950, 15046, 248814, 90404, 99940,
    1022, 51668, 104950, 101439, 91022, 120330, 76218, 51721, 87132, 219960, 104616, 206720, 3304,
    65234, 225748, 171218, 28508, 32252, 249089, 272350, 221583, 57109, 185581, 206378, 135115,
    242113, 58749, 90159, 25523, 296444, 243520, 102991, 122926, 14330, 207272, 13311, 242338,
    13327, 132007, 88492, 122207, 163604, 2846, 216184, 81473, 115420, 290914, 4209, 112969,
    118958, 112984, 83984, 93432, 113026, 99081, 289311, 101413, 155273, 30164, 103519, 1197,
    23294, 28755, 170536, 144475, 215223, 24329, 137972, 137988, 51732, 65175, 161068, 65688,
    165260, 236109, 23637, 215648, 84141, 128005, 91030, 234909, 247347, 1927, 221968, 100315,
    25229, 65844, 90060, 147130, 50454, 202489, 177226, 137533, 153176, 163243, 200196, 28240,
    29060, 50386, 101605, 57175, 296633, 176830, 37374, 102450, 263276, 240380, 200361, 192246,
    258745, 109985, 203765, 66078, 101659, 105209, 12623, 57287, 114511, 58184, 2755, 203420,
    67712, 118242, 113879, 13881, 67327, 138781, 192371, 195535, 102776, 200981, 67380, 41996,
    49966, 285051, 293224, 128677, 295013, 139053, 296925, 296468, 69129, 159803, 148420, 294033,
    296848, 177697, 244029, 296698, 296943, 296959, 282855, 296963, 296983, 139526, 203477, 26149,
    296652, 247752, 167565, 263967, 296997, 257995, 190570, 191310, 117064, 6132, 71263, 178909,
    209875, 149702, 239013, 274652, 297012, 46046, 297032, 79439, 233854, 217828, 72516, 124574,
    294288, 158184, 202932, 251022, 182539, 294803, 296716, 293393, 284317, 294824, 293409,
    297050, 124936, 269094, 245611, 297061, 237476, 296872, 73022, 297078, 297099, 297109, 27054,
    221230, 20245, 297121, 269447, 230793, 213270, 269481, 136451, 73826, 142062, 297151, 205981,
    194635, 294654, 118737, 201177, 182867, 210724, 142641, 293542, 221743, 297156, 142824,
    277954, 98203, 209016, 269916, 80169, 184561, 297171]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [50194, 246887, 214795, 75609, 40926, 100663, 30987, 50901, 75463, 48186, 131569, 82216, 119833,
    54945, 40879, 91450, 55245, 127, 104135, 257036, 188627, 297195, 120129, 214947, 175, 34814,
    27834, 37219, 83456, 104296, 48195, 118882, 103394, 55397, 75671, 247035, 181400, 215551,
    118167, 31088, 88867, 127537, 28147, 54025, 30337, 215285, 65366, 220157, 226803, 186203,
    93126, 177155, 43697, 136322, 90350, 67396, 40551, 39723, 174013, 120248, 170988, 120726,
    104929, 1038, 243071, 48457, 219706, 64024, 54062, 38765, 82357, 30057, 23125, 80614, 265762,
    219983, 41508, 102818, 238196, 220025, 196284, 203869, 163475, 293845, 145823, 225115, 260805,
    65451, 93639, 236679, 155912, 221590, 76726, 135007, 240349, 87450, 104705, 42390, 12502,
    84161, 92909, 58754, 222368, 134013, 176518, 147382, 121643, 25624, 232635, 155113, 128339,
    138189, 128375, 110126, 105416, 57394, 215990, 30280, 236794, 68841, 15106, 67428, 15135,
    201019, 134330, 284646, 170963, 128657, 219911, 67581, 294029, 69265, 241077, 294111, 36615,
    272654, 216932, 143527, 297202, 290228, 214070, 7568, 95922, 217804, 95955, 228683, 245334,
    259944, 210971, 33313, 126230, 223278, 232325, 239857, 113426, 293038, 219278, 117638, 246828]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [29, 50194, 214795, 9178, 30987, 48316, 131569, 40926, 127, 175, 48186, 104135, 75463, 40879,
    54351, 55245, 22417, 387, 91580, 28016, 117822, 9361, 38337, 188627, 83456, 104296, 119833,
    55399, 50923, 22703, 100743, 83258, 181400, 31088, 38765, 226130, 175416, 241213, 75667,
    120726, 120593, 23848, 76442, 153580, 1305, 117931, 215551, 220157, 185697, 110088, 185716,
    192365, 110126, 215990, 177155, 43697, 90350, 39723, 81620, 48952, 55588, 34849, 80778,
    197349, 24288, 55778, 215141, 223595, 91928, 80614, 238173, 242236, 242257, 215970, 31543,
    89514, 220025, 80901, 65366, 121305, 231454, 225115, 236679, 56534, 114329, 240349, 42390,
    114393, 85487, 105382, 128375, 43483, 240401, 14605, 51993, 242380, 58391, 32064, 283147,
    106667, 181827, 236794, 39637, 15006, 67428, 15135, 211452, 283060, 170963, 40565, 67577,
    188835, 236127, 297221, 296497, 216409, 267273, 253983, 178506, 162042, 272654, 5759, 116923,
    297241, 290228, 103243, 217804, 259944, 223278, 232325, 219278, 114031, 297251, 98227, 297275,
    98330, 297288]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22264, 29, 80194, 9178, 54945, 127, 82216, 118882, 188627, 82119, 75532, 50731, 27834, 745,
    252622, 91450, 22581, 76843, 101837, 80546, 88867, 27729, 37890, 120400, 64024, 91928, 10044,
    54025, 155687, 56534, 109817, 222293, 90350, 39637, 12942, 9365, 160481, 104929, 101089,
    80778, 197349, 243071, 215147, 219706, 23848, 55822, 76442, 23133, 80614, 213739, 28812,
    98815, 28862, 238196, 242257, 210072, 80901, 65366, 261720, 260764, 166174, 146998, 221590,
    240349, 28263, 127853, 42390, 66047, 170928, 181822, 40551, 136670, 52144, 57615, 170963,
    53532, 188835, 294111, 253983, 297298, 272654, 157295, 291973, 103243, 124496, 292532, 134785,
    292616, 81978, 292961, 293038, 293560, 297251, 281668, 126958]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [29, 246887, 214795, 48316, 63178, 40926, 30987, 9178, 48186, 54351, 50237, 40879, 22417, 33562,
    22581, 158883, 127, 75532, 91580, 117822, 75821, 38337, 120129, 252622, 75463, 97, 175, 23010,
    82115, 83456, 50923, 27904, 50731, 29902, 28369, 9365, 55080, 22703, 31088, 103774, 387,
    100743, 226130, 241213, 101837, 81620, 51662, 160924, 27729, 80778, 23848, 153580, 10287,
    10044, 215970, 297325, 260764, 185362, 109817, 90350, 39727, 165126, 120248, 10015, 160481,
    120726, 3225, 120593, 34849, 197349, 55778, 243071, 1219, 63925, 242213, 91928, 76843, 1305,
    64761, 104792, 28812, 297343, 164899, 242236, 11520, 117931, 242257, 31543, 80901, 65366,
    121305, 76710, 261720, 293845, 188805, 166174, 155912, 221590, 56534, 114329, 131973, 185697,
    192365, 242380, 156428, 170928, 106667, 252369, 236794, 39637, 202730, 211452, 153980, 136670,
    12942, 52144, 170963, 40565, 188834, 202830, 253983, 178506, 116923, 297241, 266204, 290228,
    132942, 103243, 248283, 259944, 191517, 285009, 297350, 111024, 229886, 98227, 297275, 297288,
    221402]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [29, 27515, 22327, 127015, 126982, 37562, 37310, 214795, 75463, 129405, 127122, 131569, 30987,
    175, 48316, 63178, 219411, 40879, 50792, 242785, 40926, 22417, 48186, 119868, 127143, 9361,
    109567, 54351, 75821, 9178, 50223, 103774, 99643, 50237, 214816, 38301, 425, 22703, 158883,
    387, 31087, 28016, 50731, 297364, 55080, 91580, 117822, 88455, 252622, 258539, 48150, 38337,
    170110, 29922, 9331, 27710, 55042, 63360, 82115, 83456, 80299, 553, 164457, 41013, 246968,
    27904, 31088, 103394, 9864, 261250, 111983, 127, 158937, 83258, 38765, 64360, 55457, 240248,
    226111, 31642, 226130, 241042, 257845, 104296, 10809, 50923, 242213, 10044, 197439, 9945,
    54536, 91022, 49893, 23848, 55864, 153580, 91928, 23697, 1305, 231716, 51005, 1644, 120726,
    23658, 10164, 35568, 10287, 109741, 252588, 2417, 198239, 281794, 15046, 90404, 4273, 283047,
    81620, 24194, 120248, 99940, 1543, 131671, 57640, 3225, 34849, 27729, 80778, 24288, 55631,
    215141, 49580, 1219, 76442, 86833, 37591, 38931, 170518, 101126, 65234, 12136, 87012, 215970,
    220025, 170644, 65366, 121305, 243763, 231454, 175686, 164964, 13027, 177226, 65451, 166174,
    297390, 296734, 114329, 185581, 29060, 143166, 241213, 170752, 132007, 207167, 185697, 112660,
    37700, 226922, 192365, 221831, 128469, 173842, 253211, 156428, 152269, 226695, 106667, 138781,
    222077, 90350, 137909, 15006, 201005, 248814, 39727, 136670, 55588, 1022, 130301, 197349,
    55778, 1161, 241168, 64783, 297395, 104792, 51721, 89606, 80817, 297423, 11468, 266941,
    154173, 242236, 117931, 67600, 65263, 242257, 81168, 247085, 31543, 236109, 192107, 56721,
    80901, 147251, 1953, 100313, 261720, 147130, 128111, 42190, 260764, 145823, 153176, 260805,
    155912, 48668, 56534, 200196, 56561, 165475, 28240, 50386, 101607, 112383, 136940, 65569,
    104705, 13117, 58184, 196231, 240405, 4535, 67716, 14644, 242380, 266944, 132422, 224099,
    67919, 67951, 52023, 225024, 14677, 220197, 36389, 36080, 114668, 283147, 41937, 221628,
    240257, 192371, 77744, 249148, 181827, 39637, 112984, 211452, 285051, 202736, 12942, 58656,
    170963, 128677, 296698, 52191, 297221, 296497, 267273, 216906, 162042, 5759, 116923, 297241,
    87928, 290228, 270635, 297427, 228199, 212569, 280336, 284922, 95657, 242456, 124282, 86739,
    297012, 290277, 132942, 46046, 103243, 79439, 72516, 259944, 124979, 296872, 283787, 83039,
    242523, 19134, 224139, 19192, 241453, 61317, 284373, 269322, 179935, 297450, 288454, 47143,
    284056, 284996, 285009, 90879, 284140, 297466, 297481, 27054, 20245, 297489, 294654, 180568,
    297515, 194722, 37096, 184515, 176161, 199663, 49312, 151535, 119041, 191216, 111024, 219278,
    114031, 297164, 98227, 117656, 297275, 297288, 221402]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [75385, 50194, 102199, 27459, 100684, 22581, 34172, 102355, 119983, 113779, 170044, 153139,
    23191, 89200, 236, 76157, 27949, 1666, 75667, 242674, 120593, 104467, 215551, 232488, 37893,
    155273, 76218, 164743, 80614, 238196, 91030, 225115, 57109, 201460, 206378, 220157, 121561,
    42390, 12502, 29115, 13451, 14605, 32064, 165827, 43697, 211425, 236794, 114950, 15135, 93432,
    242407, 216409, 117064, 217804, 158145, 245611, 285068]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [75385, 22278, 27459, 34172, 22374, 102355, 126997, 91487, 113779, 89200, 111535, 170044, 49547,
    76157, 133973, 175416, 23191, 75667, 35503, 38918, 181400, 22508, 76782, 29413, 203203,
    120593, 30164, 55424, 41219, 226229, 65897, 42376, 296893, 284582, 232488, 48352, 80489,
    170989, 101094, 37893, 76218, 113795, 10207, 10848, 266916, 104467, 83540, 80614, 221533,
    238196, 12097, 28214, 131758, 203869, 28508, 2592, 147160, 201460, 121193, 220157, 12502,
    165827, 35035, 24881, 43697, 211425, 206401, 114950, 15135, 297525, 242407, 267038, 175489,
    44668, 233834, 217804, 158145, 285068, 285030, 231115, 286559, 296908, 286739, 297536]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [75385, 52518, 80218, 102199, 22374, 100684, 33562, 91360, 97, 153139, 119983, 119944, 22581,
    49495, 28369, 31489, 76782, 127090, 48433, 104513, 10666, 29413, 75532, 120129, 55822, 104467,
    297325, 296893, 270230, 40415, 76218, 266916, 1197, 64761, 3247, 164899, 14193, 91030, 290405,
    28508, 188805, 216184, 202730, 101837, 297556, 153980, 297525, 40565, 267038, 220583, 297578,
    117064, 158145, 198925, 245611, 264819, 266727, 209016]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [40774, 27501, 52518, 80218, 102199, 34172, 22374, 83114, 102355, 97, 126997, 49594, 54910,
    22581, 91360, 119944, 22278, 127044, 119983, 53939, 49495, 89200, 22508, 33562, 130021,
    242824, 137296, 31489, 76782, 28369, 55498, 29413, 48433, 104513, 55822, 28214, 143134,
    290405, 65897, 2592, 247400, 190184, 284582, 75532, 120129, 103454, 38918, 101094, 37893,
    155465, 28425, 10848, 55424, 64761, 80614, 3247, 159055, 164899, 12097, 28508, 147160, 57902,
    296893, 221846, 211425, 202730, 138324, 101837, 153980, 40565, 281818, 242407, 267038, 220583,
    44668, 297578, 117066, 149754, 38243, 297590, 255461]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [22264, 22308, 52518, 219398, 22568, 30959, 127, 48195, 50758, 100772, 100663, 91450, 50781,
    137151, 240, 267, 104109, 172814, 54945, 82216, 50802, 76084, 127184, 51081, 40891, 33734,
    119956, 63420, 120159, 242911, 569, 89256, 22761, 22968, 236154, 164421, 35557, 9760, 137162,
    146673, 55281, 80363, 52761, 170178, 102392, 52774, 104226, 9663, 279713, 64542, 34514,
    243102, 83357, 23166, 261258, 183517, 215147, 155265, 76327, 76140, 38931, 76255, 10034,
    23277, 297611, 127370, 261705, 31659, 240192, 109648, 112006, 10642, 104316, 252457, 55599,
    105079, 10116, 101413, 23133, 175411, 790, 48468, 103480, 30164, 55822, 241168, 53036, 219667,
    31816, 263224, 221465, 54025, 248696, 51005, 80546, 176317, 209813, 237893, 50299, 225912,
    160495, 51668, 1280, 27899, 28373, 34292, 30057, 112085, 219640, 37890, 10265, 98600, 76341,
    120619, 1161, 243081, 104768, 131770, 127992, 63925, 64631, 170510, 10982, 56016, 82357,
    265340, 28812, 215244, 161588, 81132, 35905, 39181, 188883, 87012, 243283, 225748, 241539,
    256904, 134169, 251706, 133653, 297620, 80901, 83658, 121337, 65391, 213739, 215604, 215223,
    152043, 170590, 78076, 84119, 23637, 173387, 144158, 153326, 183265, 25194, 65345, 248782,
    234980, 267408, 100315, 120807, 43126, 247449, 121491, 101592, 201462, 240339, 127853, 12503,
    130058, 222293, 134290, 78386, 177007, 110229, 118311, 290682, 112854, 106414, 32448, 214432,
    207513, 293913, 224177, 4209, 91142, 90346, 68387, 68404, 185798, 40551, 39727, 15568, 170962,
    135376, 14152, 173325, 64779, 170536, 98807, 147213, 36139, 247257, 92615, 112356, 236562,
    100294, 293950, 28006, 83760, 267351, 76921, 1952, 143189, 144246, 88907, 120821, 25241,
    82617, 266306, 185912, 35749, 136990, 4371, 120856, 243457, 247400, 54612, 295142, 188948,
    260764, 65445, 50376, 92804, 56935, 11783, 220109, 240273, 127489, 153754, 35965, 28263,
    101605, 28303, 173517, 242316, 242320, 37374, 226747, 252355, 247207, 247509, 128263, 198200,
    105258, 106063, 66109, 154179, 66903, 13493, 15440, 93840, 279765, 297641, 135050, 67922,
    156224, 159554, 243913, 122368, 148108, 132480, 105497, 119257, 216077, 39555, 66175, 115330,
    119264, 138704, 4141, 297659, 106531, 48833, 191735, 68161, 68187, 4183, 295005, 105630,
    12760, 67150, 297674, 67196, 256932, 173288, 256958, 153010, 101381, 192050, 248799, 177155,
    48627, 114906, 177650, 106733, 248747, 14021, 112984, 25931, 294739, 53257, 104039, 25028,
    53532, 14136, 37477, 159657, 77126, 247238, 57616, 24307, 66464, 91981, 261720, 285163, 85930,
    38975, 219814, 37928, 243490, 132271, 220082, 85604, 48694, 129617, 136940, 121182, 11958,
    104741, 297687, 247482, 132312, 135115, 138039, 39346, 226783, 159217, 119140, 201661, 247184,
    258745, 132382, 115084, 297704, 138853, 105170, 105193, 293895, 122162, 114503, 57307, 230093,
    101325, 260882, 131432, 256339, 221831, 68595, 58505, 14673, 147644, 267508, 225778, 257924,
    42717, 253438, 53502, 238143, 105567, 115364, 78584, 118133, 67106, 112909, 67182, 155978,
    82660, 297713, 215591, 165801, 161712, 13869, 89059, 253127, 111622, 13950, 15560, 216112,
    243849, 247655, 129711, 202651, 106847, 43049, 58682, 67616, 163243, 165403, 42278, 77432,
    11406, 35969, 67645, 14240, 263276, 189008, 205701, 66078, 293881, 58124, 267562, 90229,
    175766, 209138, 210717, 297731, 253211, 166860, 102259, 191727, 2948, 293980, 106509, 112886,
    166462, 81473, 247614, 123109, 201580, 154414, 12850, 93418, 57615, 49000, 297747]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [15616, 216227, 297763, 297791, 297801, 294033, 297819, 296848, 285344, 294905, 69270, 297837,
    159852, 241728, 297847, 249647, 295272, 244192, 206648, 297858, 166994, 244231, 174037,
    270368, 167086, 167102, 54484, 210945, 278062, 233271, 69779, 233296, 259165, 297875, 116224,
    113152, 297899, 212147, 297915, 297933, 171843, 5356, 157031, 280044, 297943, 297960, 297970,
    272601, 203477, 295348, 297984, 118622, 298000, 193007, 278118, 298016, 248830, 294111,
    195684, 247738, 111420, 216859, 247752, 186574, 186592, 212303, 266187, 298036, 263976,
    294144, 298054, 247767, 298079, 244590, 211586, 26162, 149382, 208253, 213876, 160071, 160090,
    244593, 204366, 298092, 44721, 298098, 157295, 247832, 257995, 295044, 81789, 157304, 298113,
    240567, 162118, 59215, 59222, 95008, 298138, 298147, 247902, 283174, 294167, 293650, 212395,
    298164, 291596, 298177, 298201, 298221, 17310, 289372, 103172, 71135, 193292, 228234, 244905,
    6556, 157494, 221997, 149784, 225292, 146401, 17696, 212569, 262805, 283358, 193618, 298236,
    224267, 71733, 140374, 298246, 157743, 7077, 298269, 298285, 298291, 209735, 71799, 298306,
    298320, 280523, 193735, 298345, 214540, 206959, 298355, 45698, 281934, 270035, 221691, 298382,
    189530, 281965, 32958, 168082, 298384, 18082, 168125, 298401, 228513, 298428, 220866, 225467,
    298439, 285943, 193889, 72245, 256695, 242742, 298450, 217693, 298478, 298493, 298511, 72338,
    158007, 289695, 248025, 248037, 158089, 163009, 245086, 298527, 290288, 187211, 248049,
    140759, 187221, 160263, 291973, 284734, 268649, 245212, 103243, 298533, 298553, 128940, 60161,
    193987, 298560, 248095, 233854, 292041, 262608, 124496, 268775, 294286, 298579, 199029,
    298601, 298614, 242482, 298639, 264357, 298640, 220982, 298659, 298680, 160309, 282145,
    298701, 283834, 137063, 199111, 298706, 298724, 264432, 279356, 298746, 298753, 280856,
    279517, 298770, 168729, 46679, 8442, 298790, 264513, 264535, 168757, 296010, 294424, 155007,
    155008, 298809, 282237, 298822, 298843, 163049, 73129, 298849, 125399, 141341, 73231, 298864,
    292367, 298883, 134449, 294489, 261162, 194284, 294532, 85022, 141436, 298899, 283980, 298925,
    298939, 298950, 206599, 237502, 97167, 169172, 292532, 221150, 218479, 256800, 191507, 298963,
    293766, 141759, 298988, 61751, 163979, 298999, 97313, 246025, 294946, 29646, 299008, 292608,
    73734, 299036, 277674, 299043, 299059, 213270, 294970, 299078, 110795, 249020, 142024, 299091,
    299113, 248505, 272109, 299126, 133345, 246541, 294668, 299150, 246558, 108806, 294681,
    196554, 299162, 299174, 126525, 299194, 137118, 50575, 151602, 277758, 264956, 196571, 27209,
    225595, 299209, 21560, 299223, 126665, 299238, 213568, 136051, 299261, 299271, 299282, 299303,
    182896, 142610, 199971, 299324, 225646, 246711, 296363, 169688, 299340, 278437, 221289,
    248594, 88289, 299345, 80099, 126722, 126756, 281631, 281633, 299372, 40224, 299381, 48016,
    299407, 205941, 136070, 109367, 278470, 80159, 62935, 277990, 299409, 210743, 102178, 175403]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [54779, 75385, 26, 102199, 50197, 224837, 153139, 75582, 50901, 22527, 100633, 33848, 118882,
    55038, 52556, 246940, 9549, 219469, 369, 30041, 29858, 82051, 109532, 50712, 54878, 242787,
    143055, 232528, 75609, 40872, 188627, 246968, 98402, 127122, 219489, 37876, 88853, 183020,
    50330, 34766, 63360, 9489, 119521, 27949, 27883, 1022, 127537, 136960, 1038, 55631, 48457,
    219706, 56174, 165897, 41996, 185816, 127352, 10544, 50939, 23673, 164719, 1239, 10463, 76268,
    76624, 165166, 226270, 64895, 121480, 172895, 56580, 28642, 243406, 102776, 92493, 211434,
    15061, 57551, 161331, 220358, 3185, 112509, 77925, 48433, 88867, 28147, 243071, 219626,
    215166, 23382, 76616, 247067, 219594, 83331, 136898, 1615, 266017, 152019, 247045, 188676,
    37589, 170380, 23697, 188701, 82232, 88676, 109899, 87132, 238173, 154073, 265762, 1763,
    225069, 155647, 102819, 1798, 65267, 247087, 23979, 34379, 219768, 195289, 240312, 247095,
    127770, 131912, 65366, 101574, 42117, 82404, 221590, 240819, 109785, 128136, 230876, 105038,
    105050, 131973, 11365, 49941, 29116, 53410, 57961, 42839, 101355, 115404, 265426, 94007,
    170881, 221630, 216103, 192371, 32566, 15046, 221514, 165927, 84391, 220379, 153970, 276455,
    85722, 14109, 251175, 54194, 118156, 82298, 103023, 67593, 192990, 216740, 193038, 247684,
    299427, 149144, 244488, 214677, 244547, 139859, 119028, 247848, 198804, 7329, 291943, 245105,
    176060, 190837, 46119, 299446, 7706, 146259, 84929, 81855, 299460, 60198, 299474, 124531,
    109108, 181066, 27279, 278572, 248545, 248570, 246677, 278525, 281395, 52468, 299493, 240135,
    269882, 221334, 117633, 22015, 299504]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [52900, 91433, 251508, 83084, 80349, 27788, 164319, 22637, 9331, 111504, 214818, 100652, 75884,
    64307, 23938, 191282, 54970, 55331, 81059, 100794, 197799, 128152, 100810, 63877, 64273,
    160937, 236698, 54062, 144850, 160499, 64171, 89698, 112106, 111263, 190094, 119080, 49673,
    185486, 81149, 99736, 247438, 136698, 43638, 230725, 67327, 114859, 105706, 58592, 88580,
    272969, 220491, 263933, 107616, 216909, 281532, 259354, 210724, 181087, 221307, 175234, 29804,
    221433]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [52900, 91433, 83086, 80194, 80349, 242675, 27788, 164319, 22637, 9331, 111836, 37330, 100684,
    64307, 23938, 88451, 191282, 214818, 54970, 113809, 144850, 197799, 1701, 81149, 40415, 63877,
    64273, 160937, 91022, 101089, 54062, 76843, 89698, 128152, 278027, 230725, 67327, 77773,
    24908, 33816, 58592, 290418, 88580, 251935, 220491, 216909, 278635, 210724, 181087, 221307,
    240126, 221433]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [52900, 34211, 91433, 251508, 83084, 80194, 27430, 22823, 203545, 27617, 27788, 22637, 54797,
    9331, 111836, 63407, 34743, 214818, 23938, 745, 37330, 100652, 54970, 113809, 242675, 55331,
    75884, 64273, 91022, 101089, 236698, 41214, 81059, 55391, 105088, 49673, 247276, 81149, 99736,
    247438, 128152, 81301, 114859, 67330, 243734, 163664, 189981, 251935, 216774, 216909, 281532,
    248841, 259354]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [80194, 27430, 27617, 75532, 54381, 203545, 446, 22823, 34743, 163311, 164319, 27788, 22637,
    54797, 63407, 111836, 23938, 242675, 745, 37330, 113809, 56195, 28035, 235499, 24908, 290418,
    120543, 222026, 91022, 101089, 23809, 1416, 54062, 231683, 35832, 144860, 41214, 55876,
    248707, 76843, 98634, 247276, 299528, 2385, 299540, 2485, 247438, 247147, 128152, 226694,
    67327, 114859, 243734, 77773, 15030, 40565, 251935, 216774, 216909, 247789, 217743, 160244,
    245220, 7592, 128922, 72516, 29563, 210724, 181087, 205581, 246827]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49c0 : List Nat :=
  [102199, 80194, 37835, 75532, 22527, 153139, 50731, 91360, 145392, 40817, 54878, 219469, 109532,
    127122, 246940, 80536, 127143, 446, 38382, 48238, 23203, 28105, 401, 50223, 37855, 246950,
    127326, 30041, 219479, 164305, 40974, 151926, 88659, 52556, 118882, 9945, 31151, 242675,
    63486, 134830, 246968, 88386, 63759, 37876, 1038, 37219, 76624, 137296, 265289, 250932,
    104158, 50872, 41068, 33862, 49908, 37330, 183163, 63360, 183232, 88853, 1022, 40415, 120543,
    55631, 54062, 118901, 219610, 183016, 164589, 265256, 237929, 222026, 28147, 76218, 76268,
    76843, 164010, 219526, 236072, 23938, 256877, 258539, 31380, 27949, 9489, 164701, 101439,
    91022, 745, 230652, 235499, 1644, 56195, 136960, 266017, 41200, 91729, 114103, 129442, 219706,
    37589, 248707, 88676, 1002, 98576, 120330, 120587, 55752, 1441, 23697, 88451, 197799, 98781,
    238272, 58592, 243071, 51156, 215166, 243019, 1197, 23751, 92578, 37351, 1763, 161068, 155687,
    65267, 80893, 195291, 1872, 65366, 42117, 65868, 57842, 251742, 3566, 24026, 121480, 128165,
    241237, 121222, 102937, 77466, 12558, 176830, 183892, 293628, 13523, 210008, 106360, 173573,
    170786, 24699, 38904, 265418, 110264, 52126, 68355, 113919, 101837, 33816, 290418, 191821,
    48433, 51662, 101089, 85893, 51723, 87132, 265762, 24329, 155647, 51732, 89978, 56253, 127714,
    41454, 14193, 84141, 121289, 185514, 91030, 196284, 120945, 82416, 39214, 230697, 51245,
    92771, 290655, 196800, 183597, 40439, 191669, 249089, 240819, 252337, 131973, 88470, 109817,
    56631, 57961, 115027, 184174, 102450, 105985, 101249, 102991, 188726, 290808, 121643, 87551,
    115304, 112754, 211869, 2915, 57519, 237981, 127872, 135310, 53480, 219869, 14825, 147670,
    78554, 66235, 143263, 221865, 137899, 291032, 156339, 13728, 110286, 67161, 290966, 284864,
    226694, 221630, 77773, 24908, 112969, 14005, 115593, 84008, 57551, 161331, 41996, 132171,
    293224, 128677, 293929, 50277, 23259, 144475, 92068, 137988, 65142, 80654, 294863, 114238,
    54645, 65744, 160639, 147100, 221968, 2536, 252309, 290847, 28508, 11698, 2060, 32252, 153176,
    65969, 260805, 221590, 57040, 190214, 200196, 206099, 29060, 39323, 251756, 87450, 136709,
    197745, 12441, 29101, 104004, 122024, 152783, 105129, 267453, 25523, 192246, 138057, 92972,
    185964, 291005, 67656, 203765, 248952, 122926, 176518, 143322, 207272, 93042, 105209, 12602,
    240395, 81392, 102727, 77028, 31949, 13347, 185999, 294980, 195469, 39519, 262556, 101787,
    226477, 257626, 216044, 50477, 154335, 66919, 101343, 225140, 41853, 37465, 230106, 147656,
    52851, 210229, 211917, 131454, 223729, 121802, 133765, 51568, 219873, 66222, 29233, 114741,
    12735, 78601, 42839, 265426, 203444, 170885, 67304, 172737, 192371, 92493, 220358, 153980,
    285051, 100015, 25021, 3214, 32608, 299553, 295013, 291096, 139053, 243957, 291133, 296468,
    294029, 69113, 69129, 144598, 241749, 259043, 87835, 299583, 69882, 178189, 160818, 244410,
    5456, 119402, 299597, 299603, 294057, 299621, 252489, 192990, 251935, 280160, 209555, 294132,
    214677, 110692, 299641, 263967, 216909, 26232, 293637, 264040, 291561, 299659, 59337, 59387,
    291576, 71001, 299678, 128731, 235249, 299690, 299707, 217107, 162946, 17366, 299714, 299728,
    291685, 299744, 299768, 71502, 299776, 140331, 289518, 17568, 193506, 299807, 149792, 233703,
    299823, 210416, 299838, 26398, 7016, 214594, 224255, 157676, 299849, 299857, 289571, 17814,
    299878, 17876, 299898, 299904, 299923, 193746, 289620, 290716, 299936]
private theorem eq49c0 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, 4) (1, 1, 0)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat :=
  [295726, 176060, 46046, 245220, 7592, 297590, 146259, 158113, 194007, 72516, 29563, 214260,
    124531, 19192, 96599, 299965, 299982, 299995, 33076, 279500, 168702, 300002, 174723, 292230,
    292251, 26787, 265638, 130727, 239570, 300017, 300047, 8879, 281073, 49250, 245952, 61712,
    97341, 221191, 281113, 221230, 145344, 260207, 73712, 292639, 81978, 210542, 191098, 300050,
    189783, 187971, 62225, 129809, 199400, 246196, 293704, 300069, 250088, 230479, 126428, 300082,
    117465, 264961, 292880, 294716, 266684, 109108, 300104, 246685, 143971, 210724, 181087,
    205581, 297350, 293038, 294725, 240126, 240135, 35261, 293081, 130990, 248630, 231994]
private theorem eq49c450 : m49c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, 4) (1, 1, 0)
  c49c450 = m49 := by decide +kernel
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, 4) (1, 1, 0)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [75385, 75429, 50197, 27459, 100633, 83086, 9194, 100684, 50901, 50712, 75609, 75849, 86820,
    23093, 98402, 91416, 369, 129921, 22461, 146699, 232528, 113779, 55038, 215022, 144817, 40872,
    54970, 82051, 219489, 29858, 137168, 197605, 64307, 9331, 215072, 143055, 136222, 89297,
    120370, 243104, 300123, 76851, 183862, 234880, 215185, 145699, 260737, 188627, 88867, 127537,
    127352, 225851, 89698, 191282, 81149, 53410, 242961, 51280, 63877, 28035, 100860, 48457,
    23673, 56174, 1615, 215098, 152019, 247045, 219577, 54590, 104404, 129963, 109899, 102819,
    1798, 225103, 105050, 293966, 29116, 105951, 222420, 165897, 185816, 49966, 104929, 104950,
    23348, 1239, 219594, 83331, 136898, 103519, 170380, 82232, 247095, 234909, 173396, 2550,
    145914, 137533, 120879, 93639, 152123, 221583, 48668, 81293, 56580, 243509, 206378, 56610,
    137820, 185342, 42390, 25417, 118167, 200361, 251057, 232815, 240846, 66721, 156173, 112452,
    163591, 300130, 42668, 209356, 156329, 138950, 166413, 224368, 258878, 147410, 68152, 211924,
    121855, 13881, 216103, 300157, 211434, 32566, 15106, 272950, 3185, 77925, 115687, 183930,
    69252, 107316, 291227, 280113, 227462, 220472, 216820, 257300, 119028, 247848, 289389, 214070,
    190837, 81855, 292059, 7802, 19460, 300162, 136451, 300187, 86624, 188099, 74673, 153895,
    21717, 292952, 225976, 119509, 111045]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [75385, 75429, 27459, 100684, 126982, 29902, 9194, 50901, 80346, 22487, 83086, 49495, 22461,
    37562, 127015, 144817, 27787, 23093, 86820, 9864, 129921, 219513, 55230, 215022, 113779, 9534,
    134051, 146699, 23196, 137168, 249188, 158870, 37570, 34898, 55384, 50794, 76194, 136222,
    120370, 129963, 9331, 22581, 99940, 184874, 232570, 275116, 12942, 51129, 221776, 23864,
    248897, 183862, 87462, 80304, 88867, 225851, 56221, 100860, 48457, 1416, 76442, 103519, 23914,
    252588, 81058, 240185, 81077, 220025, 225103, 120879, 56534, 81293, 56610, 293966, 105929,
    58749, 138950, 145053, 99081, 3185, 163652, 272968, 283166, 9365, 63407, 28718, 51280, 63877,
    104929, 104950, 49893, 64024, 23382, 55830, 188676, 10287, 219577, 225069, 137972, 67600,
    236089, 192107, 247095, 234909, 42107, 3411, 2491, 2550, 24005, 261740, 137533, 152900, 93639,
    78203, 56580, 206378, 137820, 42390, 43274, 29116, 200361, 189047, 93682, 13288, 237785,
    112452, 290892, 4684, 209356, 220243, 156329, 293869, 166413, 258878, 249426, 211924, 293989,
    266979, 13881, 290912, 206401, 49966, 276455, 289311, 223773, 244032, 291227, 192948, 216820,
    253983, 274569, 295462, 197088, 95034, 289389, 152801, 300197, 18449, 294436, 245744, 73191,
    53818, 20245, 230793, 136451, 300218, 300225, 180373, 85169, 293188, 153895, 225976, 221743,
    119509, 126958, 109481, 293141]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [54779, 75385, 50197, 27430, 214794, 100633, 91394, 100684, 22804, 50712, 50901, 86820, 369,
    22823, 98402, 91416, 55230, 48219, 85855, 40872, 55038, 235957, 82051, 23196, 50794, 219489,
    31214, 143055, 22581, 242961, 250441, 145699, 111080, 203545, 38464, 9365, 63407, 113809,
    127352, 50939, 49893, 51129, 48457, 144860, 28072, 215185, 119521, 185816, 1416, 83331, 56174,
    247045, 1617, 10287, 183862, 247276, 102819, 56534, 87462, 198189, 189024, 222420, 300246,
    105815, 80739, 28035, 23673, 91918, 1615, 55876, 188676, 170380, 10872, 65038, 152746, 211980,
    155572, 207223, 247095, 127770, 243415, 299540, 42107, 2485, 247438, 57067, 109785, 128136,
    247464, 105038, 56610, 43274, 29116, 25417, 237299, 247503, 251057, 240846, 101659, 156173,
    115404, 243734, 216103, 290912, 59061, 32566, 15030, 24940, 300263, 99081, 3185, 115687,
    300285, 244527, 244547, 238778, 247848, 264020, 247867, 300290, 289389, 245105, 190837,
    300197, 300318, 86624, 188099, 246248, 248545, 265221, 117633]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [75385, 50197, 29816, 27459, 27430, 214794, 91394, 9178, 80346, 126982, 100684, 29902, 49495,
    37562, 22487, 144817, 27787, 86820, 249188, 604, 98402, 9365, 55230, 85855, 48219, 219513,
    86303, 40872, 113779, 55038, 137168, 23196, 50794, 9331, 31214, 143055, 127224, 49893, 34898,
    120370, 197391, 242961, 137254, 184874, 64599, 38464, 22581, 221776, 144860, 250441, 185816,
    22646, 76782, 127352, 225845, 56221, 27729, 51129, 1416, 23864, 247276, 65703, 222344, 207223,
    42107, 247117, 2491, 243204, 87462, 176806, 189024, 186163, 263479, 68382, 94048, 63407,
    103503, 10015, 28718, 104962, 76442, 91918, 188676, 1617, 23920, 252588, 219577, 183862,
    240185, 10542, 111256, 165148, 109899, 243127, 248765, 242010, 211980, 120885, 192107, 243415,
    176468, 144884, 299540, 267375, 232426, 137533, 56534, 247438, 137820, 127520, 43274, 14209,
    25417, 144501, 58749, 189047, 111187, 101659, 200233, 222420, 237785, 88575, 68127, 148154,
    293869, 258878, 138962, 249434, 114707, 106490, 128578, 147724, 87659, 251818, 123240, 59061,
    206401, 263016, 284823, 261534, 12942, 40565, 15644, 44247, 203290, 280113, 253983, 244527,
    107623, 264020, 59285, 242643, 225362, 289605, 217415, 300322, 45692, 259677, 300345, 174626,
    190837, 268597, 152801, 300197, 250063, 294436, 245744, 73191, 136451, 300225, 255312]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [54779, 75385, 102199, 50197, 80194, 54797, 214794, 27588, 27430, 232081, 100633, 153139, 22804,
    246918, 75532, 54878, 48219, 50223, 103428, 23203, 30041, 109532, 86820, 246940, 34743, 446,
    235965, 55038, 246946, 52556, 52528, 91416, 118882, 85855, 22637, 30001, 34766, 113809, 55230,
    54381, 203545, 232528, 270204, 219489, 143055, 98402, 40872, 242961, 127168, 246968, 31669,
    37855, 23938, 163311, 111080, 54932, 9365, 63360, 63407, 9503, 83387, 38464, 251648, 745,
    37330, 27682, 127352, 48457, 136898, 119521, 55368, 50886, 27883, 144860, 50939, 91022, 1038,
    76268, 89495, 272465, 65703, 25425, 189032, 186163, 41996, 185816, 82308, 164701, 56195,
    136672, 136960, 28035, 222026, 101439, 155465, 23809, 55992, 247067, 231683, 10463, 83331,
    56174, 55830, 23697, 10287, 188701, 89978, 112346, 247276, 2385, 120742, 2408, 57688, 57727,
    207223, 12272, 247095, 144974, 183888, 247503, 251057, 138470, 247536, 222420, 156173, 94007,
    28642, 243406, 160669, 101837, 161331, 39746, 247672, 82298, 84055, 120543, 104929, 101089,
    39149, 104962, 120586, 1416, 219620, 215166, 1441, 1463, 55676, 247045, 41214, 55876, 188676,
    76843, 102578, 2188, 243230, 105088, 48503, 65134, 1763, 51397, 42037, 102819, 12116, 176755,
    78040, 131888, 127714, 247087, 41454, 146584, 3392, 143132, 185514, 2485, 221590, 56534,
    247438, 136698, 247147, 128136, 247464, 128152, 243508, 105038, 243163, 243346, 137568, 29116,
    102937, 13128, 25417, 105985, 92972, 111187, 203765, 176518, 143322, 58098, 188726, 247534,
    13343, 155928, 42854, 90333, 42888, 98994, 170885, 93323, 114859, 67330, 59061, 32566, 15030,
    84008, 94075, 174025, 153980, 85722, 251175, 82475, 243752, 40565, 15601, 295013, 300285,
    15644, 69128, 275886, 300361, 241749, 189981, 16617, 251935, 247684, 244488, 244551, 36640,
    254026, 247789, 247801, 259354, 274574, 247848, 216988, 247867, 160183, 217090, 223927,
    123437, 71001, 217743, 245105, 176060, 300379, 160244, 190837, 268597, 248074, 245220, 168431,
    84929, 124494, 194007, 72516, 60252, 29563, 214260, 248452, 210542, 205322, 97544, 188099,
    246248, 189895, 109108, 248536, 248545, 248570, 246668, 246698, 248630, 117633, 246827,
    256218]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 80272, 27788, 127122, 369, 75609, 82051, 242920, 22527, 34211, 10560, 219469, 100652,
    29858, 50330, 49479, 91660, 41168, 163664, 76616, 80426, 164719, 265762, 225069, 226270,
    219768, 207140, 243204, 3185, 24250, 103023, 202177, 247726, 248841, 300395, 119028, 277085,
    245165, 81855, 21831, 248869, 133535]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37835, 80276, 100684, 369, 27555, 127122, 219469, 63759, 37876, 34211, 82051, 250932, 22527,
    29858, 23196, 27949, 51662, 49893, 219706, 54062, 55391, 176830, 67656, 105815, 290418,
    103503, 28147, 248707, 28072, 265762, 238272, 243127, 51732, 219768, 155572, 121289, 243415,
    131973, 243204, 14209, 237299, 198189, 115404, 172737, 115593, 57551, 3185, 243972, 296468,
    202177, 209555, 119028, 248869, 265221]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 80276, 100684, 27788, 369, 75609, 99549, 82051, 75491, 34211, 22527, 75631, 29858, 50330,
    23196, 9234, 49479, 91660, 41168, 22990, 105815, 27949, 103501, 36125, 248707, 202475, 155221,
    243127, 226270, 165296, 219770, 243415, 207140, 243204, 203369, 3185, 25995, 163664, 202177,
    247726, 282948, 248841, 200470, 119028, 245165, 248869, 133535]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [82025, 80276, 100684, 75608, 37835, 209096, 369, 99549, 37876, 9353, 9178, 120269, 250932,
    64599, 23196, 22527, 75631, 49479, 49893, 41168, 207140, 67656, 105815, 94048, 290418, 103501,
    51662, 36127, 225845, 91894, 54062, 89564, 76428, 248707, 265762, 202475, 155221, 243127,
    248765, 121289, 120762, 215320, 243415, 130354, 131973, 42318, 243204, 14209, 176537, 50006,
    115593, 25995, 293929, 163664, 202177, 247726, 208261, 200470, 247885, 244733, 300413, 244778,
    245165, 248869, 265221]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [75385, 50197, 29816, 80194, 37835, 27588, 27430, 214794, 54381, 75532, 145392, 49495, 48223,
    91394, 9178, 209096, 40872, 22804, 22487, 9365, 29902, 100684, 50223, 118882, 54932, 103428,
    23203, 235965, 151926, 55038, 446, 164305, 246950, 203545, 50731, 91360, 63407, 86820, 63374,
    63517, 40974, 143, 37855, 170048, 85855, 246918, 604, 86303, 10133, 27975, 37219, 270204,
    55230, 240148, 252295, 143055, 23196, 98402, 31214, 242961, 37876, 64212, 37334, 23938, 64599,
    246968, 50939, 76428, 183016, 197391, 51129, 164010, 28072, 33860, 23176, 250932, 100270,
    28105, 127143, 82049, 222026, 120586, 83331, 55830, 250441, 144703, 38527, 34306, 38464,
    22646, 82308, 127352, 28035, 144860, 137254, 745, 225845, 136672, 1416, 35832, 56038, 100794,
    48503, 57688, 76782, 120543, 56195, 136960, 91022, 120330, 40457, 50277, 23259, 54062, 1463,
    91918, 10287, 23920, 155221, 243127, 247276, 207223, 121289, 250294, 91030, 258718, 42107,
    247117, 92125, 186163, 247536, 52126, 185816, 10015, 80737, 129442, 155465, 49893, 55846,
    11119, 55884, 188701, 248707, 76843, 265762, 98781, 238272, 92578, 81108, 248765, 30209,
    211980, 154267, 120945, 1872, 92767, 247438, 98702, 243204, 14209, 144974, 189024, 105985,
    138470, 67656, 222420, 156173, 118111, 173883, 210008, 173573, 53480, 84300, 243703, 66222,
    249426, 138285, 66249, 278620, 143263, 12735, 128578, 263479, 68801, 265426, 28642, 106613,
    251818, 123240, 122764, 211434, 59061, 105815, 14005, 101837, 94048, 57551, 161331, 33816,
    290418, 82298, 163664, 1002, 103503, 51662, 101089, 104962, 91049, 243019, 41214, 188676,
    37589, 10872, 98634, 185427, 2188, 243230, 35713, 243253, 203316, 221526, 24329, 100275,
    65703, 11562, 160639, 247087, 98554, 243415, 76710, 82416, 56846, 243763, 39214, 252309,
    28977, 183597, 251742, 153176, 221590, 57067, 128136, 252337, 230876, 243508, 131973, 11365,
    42318, 243163, 12409, 197745, 43254, 43274, 122024, 25417, 144501, 189047, 111187, 101249,
    122115, 203765, 248952, 122926, 143322, 101659, 188726, 12602, 14352, 34925, 181733, 127872,
    106360, 210229, 131440, 25751, 68127, 148154, 13689, 4113, 258878, 138962, 78554, 110264,
    106490, 119780, 110272, 34006, 42839, 243406, 98994, 87659, 42910, 170885, 170928, 251833,
    12868, 181822, 300246, 206401, 15030, 207332, 115593, 84008, 132171, 284628, 14058, 24968,
    195544, 14082, 128608, 153980, 102571, 276455, 24179, 285051, 284823, 162443, 261534, 300263,
    243752, 40565, 293929, 243957, 243972, 15644, 296468, 300427, 139064, 241749, 44247, 203290,
    244341, 49062, 160818, 204248, 244410, 206746, 280113, 70152, 299603, 252489, 251935, 251949,
    300439, 209555, 244527, 167542, 299641, 244547, 36640, 238778, 107623, 107645, 216909, 247789,
    247801, 299659, 235242, 71001, 299707, 300290, 242643, 17366, 225362, 300452, 39803, 289571,
    17814, 225396, 217415, 149873, 275450, 17844, 299878, 30653, 17876, 300467, 299904, 193746,
    300484, 289620, 212630, 145744, 259677, 290716, 299936, 285901, 193843, 72180, 174554, 86157,
    196323, 300504, 245105, 174626, 190837, 268597, 187257, 245220, 300522, 18313, 245256, 132985,
    152801, 158113, 124494, 194003, 72516, 29563, 174723, 221053, 265638, 158639, 300538, 269411,
    210542, 205322, 199400, 246185, 111771, 21758, 189895, 255783, 169630, 252517, 205581, 52468,
    119041, 109129, 248869, 188413, 35261, 133505, 117633, 22011, 263148, 22207]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [54779, 102199, 54797, 80276, 153139, 40817, 100633, 50794, 246940, 219469, 109532, 34743,
    91420, 22527, 127122, 54878, 232081, 30041, 111080, 48238, 80536, 76218, 52556, 136898, 22637,
    27682, 75631, 50886, 1038, 48457, 119521, 101439, 28147, 23809, 56174, 28435, 247095, 41996,
    27949, 52528, 9503, 84055, 28718, 39149, 27883, 219706, 235675, 76268, 1763, 51732, 89978,
    127714, 195291, 185514, 2485, 247464, 88470, 137568, 102937, 25425, 176830, 198189, 183892,
    176518, 13343, 216103, 32566, 112969, 263016, 117034, 247867, 128731, 176060, 214260, 300050,
    250088, 246248, 109108, 248545]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [29, 221760, 91438, 40817, 80346, 91487, 76194, 50794, 48238, 249188, 54878, 219469, 263168,
    246940, 89242, 52556, 120370, 22703, 219610, 196746, 27680, 27949, 9503, 76218, 76624, 175564,
    243668, 9353, 229975, 76442, 41290, 120762, 137460, 24699, 144413, 66235, 9331, 164701, 28147,
    1441, 84075, 98531, 1197, 51723, 1763, 147100, 249337, 57783, 243324, 101177, 85619, 112822,
    219869, 293869, 147404, 114707, 265418, 221865, 253355, 165787, 147724, 216094, 252369,
    294057, 253983, 300549, 300562, 95657, 217652, 250063, 292251, 294442, 245744]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [54779, 221760, 102199, 83133, 54797, 91438, 246940, 22993, 100633, 91420, 99549, 75608, 54878,
    30041, 109532, 52528, 111080, 22637, 83520, 120269, 75631, 49479, 9503, 119716, 50886, 27682,
    9353, 1038, 28435, 109948, 84055, 164701, 23809, 27883, 98531, 235675, 55676, 76268, 202475,
    89495, 127749, 247095, 247464, 128152, 102937, 183888, 13153, 13343, 77630, 94007, 203367,
    50006, 86474, 252391, 300583, 247867, 244733, 300413, 217090, 244778, 248452, 246248, 248545,
    300598]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [54779, 29, 221760, 91438, 54797, 50794, 263168, 80346, 52528, 22703, 22637, 99549, 82145,
    80536, 27949, 83520, 119816, 49479, 50886, 76218, 229975, 127968, 76442, 55676, 75631, 164700,
    27875, 248897, 231683, 101126, 155795, 89495, 12181, 185269, 120762, 147100, 85619, 77630,
    50006, 244967, 95657, 256674, 265165]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [29, 37562, 97, 30959, 127, 9178, 80346, 75532, 50731, 91360, 27787, 119944, 98385, 151919,
    63178, 219411, 145392, 50792, 50223, 100684, 33562, 48174, 143038, 249188, 91450, 9365, 80536,
    172800, 30001, 29902, 22581, 75821, 28105, 127143, 164319, 137151, 9331, 27925, 401, 27949,
    63407, 22487, 119983, 75776, 22703, 9534, 242824, 76194, 63360, 109567, 31087, 130021, 88659,
    37570, 90951, 256893, 146732, 9853, 134830, 170146, 151926, 183163, 553, 265240, 246968, 9691,
    196714, 203559, 120129, 63628, 80378, 170110, 10116, 81025, 91049, 91729, 175564, 183016,
    248696, 29951, 10015, 243083, 28718, 120543, 76442, 265256, 241168, 261250, 183517, 28369,
    104513, 88451, 745, 223612, 82183, 23938, 155309, 34524, 137296, 86948, 258539, 219577,
    224197, 31642, 48433, 1644, 160481, 243071, 120330, 1416, 76218, 230680, 51156, 91928, 188676,
    31816, 241042, 55457, 86910, 27729, 41200, 37591, 118897, 131789, 63877, 51129, 23864, 248897,
    55822, 10044, 51005, 224973, 76782, 153580, 55876, 1197, 64521, 197349, 28425, 103951, 10287,
    252588, 76843, 23658, 38931, 103503, 109741, 55889, 23133, 265762, 137972, 105003, 84117,
    23637, 173387, 243307, 100313, 249337, 56580, 251756, 112060, 64761, 98634, 111256, 80817,
    82528, 161588, 92578, 89735, 154221, 272465, 65651, 161233, 65234, 224330, 12116, 170590,
    171095, 293950, 247085, 231185, 90015, 31543, 24378, 128005, 243415, 1952, 121337, 65391,
    252716, 143189, 24005, 82416, 290405, 297325, 257362, 198156, 28966, 128111, 57825, 251742,
    188948, 279750, 163243, 260805, 65451, 87221, 252337, 190234, 201460, 29060, 92831, 197731,
    137810, 11940, 127520, 12450, 176507, 28580, 243544, 250324, 300611, 295165, 260882, 115304,
    173573, 148154, 53480, 105539, 293869, 293970, 211361, 114707, 265418, 66235, 78621, 101363,
    220319, 284864, 66350, 221628, 77791, 165910, 101837, 24968, 12942, 51723, 28812, 92529,
    238272, 155221, 37351, 294863, 67600, 89758, 160639, 222344, 2417, 57690, 88883, 53320,
    250294, 91030, 80901, 92115, 76921, 76710, 261720, 25241, 266306, 28508, 92771, 134668,
    258889, 153178, 134978, 24026, 221583, 56534, 197442, 50386, 143166, 88470, 293966, 43274,
    231499, 257613, 234941, 159482, 58214, 281794, 192365, 118242, 58843, 211333, 90229, 266944,
    58436, 68595, 226477, 67919, 39522, 175782, 138666, 37450, 265312, 173522, 176993, 290669,
    78462, 211917, 68127, 24699, 243692, 238143, 118349, 3020, 138962, 249434, 300638, 78586,
    291032, 67116, 295005, 147724, 68195, 52126, 67161, 77630, 175679, 84329, 290161, 272480,
    170928, 173622, 252369, 202730, 68404, 67380, 25931, 57551, 33816, 195544, 113000, 181849,
    105861, 52144, 25028, 128677, 82299, 23697, 170536, 101126, 65249, 65744, 56253, 258427,
    290823, 42107, 32228, 38975, 290655, 2644, 42190, 220078, 165507, 189111, 81408, 279811,
    43421, 32017, 240405, 300652, 3697, 295100, 52001, 221831, 32441, 67971, 211869, 84276,
    152217, 138935, 138692, 165695, 114668, 25729, 135308, 29186, 43592, 257924, 210229, 66176,
    223729, 219869, 4141, 221865, 4181, 33784, 145053, 152081, 225192, 102776, 132570, 290485,
    270230, 206401, 15046, 186108, 263016, 284628, 92504, 262735, 153980, 102571, 136670, 115614,
    165126, 40565, 293224, 24231, 37477, 272968, 202509, 58184, 251776, 161693, 14644, 88536,
    216184, 132065, 138290, 81473, 152269, 105756, 251833, 85513, 216132, 285043, 219911, 276473,
    156898, 69320, 300664, 296959, 297221, 282855, 36573, 300681, 213839]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [240511, 267038, 267273, 300701, 186473, 69563, 263106, 244206, 49773, 300718, 210945, 300730,
    198479, 233295, 233296, 295319, 87803, 269973, 116211, 116224, 300736, 70103, 49062, 300755,
    167209, 300775, 5356, 256465, 202815, 300792, 154615, 300812, 244410, 5456, 183994, 294057,
    139671, 300827, 252489, 300843, 16744, 211711, 107545, 300850, 167479, 291386, 149177, 116796,
    253983, 209555, 110692, 186592, 300878, 300885, 220583, 161168, 84612, 213876, 295462, 163796,
    300897, 254057, 186751, 54224, 44808, 117064, 300923, 143526, 71198, 300928, 300958, 238848,
    71306, 189477, 182359, 300972, 99295, 291883, 242441, 88639, 300985, 301002, 266873, 289492,
    6613, 214055, 295575, 301011, 149792, 220731, 225362, 211241, 299849, 301028, 140374, 289571,
    298246, 289605, 301041, 225398, 7077, 157761, 146212, 130663, 301065, 259561, 301083, 301097,
    239092, 261594, 217448, 135559, 301116, 193746, 289620, 301127, 182439, 283410, 174505,
    134731, 285901, 26562, 288045, 225448, 193809, 95657, 301150, 193843, 174528, 244995, 100206,
    72245, 298450, 174554, 298478, 288153, 286844, 212738, 297012, 7402, 168343, 217743, 230225,
    254529, 132942, 182470, 46046, 174626, 301157, 60054, 277082, 103243, 7575, 283565, 263134,
    100222, 84897, 152801, 26700, 150304, 301175, 168468, 289812, 301189, 286141, 46332, 290341,
    60925, 245573, 295878, 245611, 7967, 296872, 79649, 83039, 297076, 301201, 19192, 96599,
    299965, 168586, 288285, 179682, 204989, 8338, 161523, 168702, 150704, 290004, 285077, 296008,
    265961, 265624, 8517, 239476, 301222, 8587, 301240, 301251, 301275, 245744, 218181, 301291,
    73231, 86227, 194258, 264569, 8763, 79786, 245791, 146351, 301308, 79798, 46960, 255011,
    252404, 169047, 301327, 301340, 245857, 266560, 301351, 282715, 301368, 97067, 245916, 289027,
    245927, 248426, 288454, 267190, 301376, 218496, 285009, 294591, 293774, 182683, 301399, 50079,
    205216, 97341, 294954, 141793, 221230, 145344, 134785, 97390, 301422, 73712, 81978, 9011,
    301424, 142048, 209772, 97600, 33336, 265695, 292761, 99458, 205981, 296214, 180473, 301446,
    108291, 201177, 282420, 180568, 194651, 142245, 241942, 289104, 62613, 194722, 301459, 301477,
    246474, 301502, 242638, 49818, 126561, 301504, 250253, 85169, 199785, 301525, 40661, 213568,
    109023, 153895, 29675, 181070, 142603, 301544, 276119, 111018, 191563, 248584, 292997, 301552,
    142641, 181073, 142682, 109129, 301581, 297350, 246709, 265155, 119509, 27343, 88307, 29758,
    27346, 129241, 301586, 35261, 133505, 301603, 117656, 40232, 301629, 263148, 299407, 117680,
    301641, 295063, 169916, 98304, 169934, 48129, 221402, 221416]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [22264, 102199, 52518, 37187, 126982, 80194, 49471, 127015, 37835, 119858, 153139, 50781,
    127122, 40817, 109582, 49495, 446, 100699, 127326, 38382, 303, 33734, 214816, 48238, 50802,
    219479, 52556, 9489, 158870, 40974, 22968, 301658, 104226, 82115, 63678, 137168, 131653, 9945,
    111647, 89269, 219513, 960, 64475, 279713, 127224, 114146, 232570, 49908, 10642, 9864, 265289,
    37330, 23196, 118882, 241155, 89256, 99940, 56195, 88678, 235491, 242675, 10186, 98576,
    266017, 83595, 252622, 160924, 103913, 80778, 226045, 219526, 56221, 222026, 91022, 215147,
    55752, 50277, 76624, 89698, 28755, 257845, 145732, 1022, 76603, 101089, 155265, 63925, 1161,
    170359, 197797, 98781, 54645, 14193, 28240, 136940, 42327, 14209, 253026, 271315, 207470,
    66903, 83913, 253211, 106360, 66175, 293913, 39637, 105815, 221647, 68391, 84008, 51662,
    40415, 105079, 101413, 49893, 55631, 120619, 23259, 213739, 2164, 165148, 80893, 188883,
    84141, 267375, 248782, 221968, 252309, 247449, 101592, 35965, 197745, 109817, 11987, 57961,
    132422, 37437, 156222, 128469, 243913, 57519, 301677, 39550, 78386, 4684, 266832, 121802,
    53502, 215905, 143263, 68187, 198041, 67150, 67182, 266979, 29296, 106605, 112969, 32097,
    112984, 113919, 294739, 58592, 43049, 118451, 283166, 49000, 51668, 127992, 54062, 82357,
    53036, 76255, 81058, 80593, 81077, 209989, 100275, 51732, 2310, 39181, 12181, 78076, 210072,
    192107, 100375, 137435, 131098, 121289, 147100, 76580, 261740, 133716, 243457, 32252, 40439,
    260764, 50378, 249089, 56518, 220082, 221590, 170745, 153754, 131973, 127797, 101605, 77432,
    12409, 173517, 127853, 11958, 57426, 3849, 210717, 14673, 112755, 111686, 177607, 237981,
    210008, 216077, 52851, 88575, 191999, 301688, 119264, 232920, 66222, 3046, 110264, 211924,
    12735, 52090, 105630, 67304, 13950, 177650, 181822, 148220, 92493, 14005, 53257, 201412,
    290426, 100015, 163652, 293929, 301710, 148655, 214124, 299583, 113152, 211512, 178154,
    195586, 16355, 280040, 160818, 256968, 204231, 280102, 149056, 203477, 248830, 300439, 301717,
    149305, 198745, 280221, 44634, 273411, 26232, 197088, 301730, 280279, 144617, 217242, 301748,
    295593, 262805, 295607, 17775, 224255, 123913, 210469, 299857, 157743, 195770, 301773, 300322,
    299904, 301787, 300345, 290716, 299936, 301802, 248095, 79439, 301812, 72516, 301824, 19134,
    61317, 194204, 202338, 279517, 239380, 141303, 97167, 296053, 301849, 27054, 260207, 20245,
    246069, 296270, 301870, 301883, 270086, 301894, 301906, 151415, 126428, 301932, 293188,
    292880, 136010, 142469, 293269, 21560, 292913, 194928, 219180, 210724, 301949, 80084, 172652,
    221289, 240126, 301956, 175551, 109481, 231994, 175403]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [75385, 54780, 27459, 63163, 240, 54878, 30041, 113779, 170178, 29926, 9194, 22461, 80363,
    226111, 55384, 40891, 75620, 23914, 52140, 80304, 88867, 28147, 37890, 10265, 129553, 63837,
    41401, 103480, 1751, 104616, 238196, 121222, 90404, 39727, 66447, 63268, 184580, 28363, 51280,
    104768, 136208, 76809, 219626, 215166, 247067, 1263, 23483, 76140, 80614, 265340, 215223,
    92615, 161068, 12094, 236089, 234909, 120807, 166751, 241264, 202489, 28532, 11783, 48702,
    81293, 206378, 28263, 81359, 222293, 172737, 195535, 91142, 135375, 170962, 103021, 101841,
    3214, 188834, 298016, 294111, 299641, 301970, 272629, 157295, 291973, 124416, 292041, 29563,
    292532, 53818, 158833, 293038, 229854, 281631, 301987, 126958]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [54780, 219398, 214794, 50237, 9211, 91487, 83114, 63163, 48219, 103774, 48316, 91438, 27904,
    52731, 75620, 127090, 54878, 22461, 41021, 111983, 22828, 31088, 134832, 226111, 22374, 54848,
    54910, 29922, 76019, 100794, 31489, 9194, 22417, 82095, 80752, 63268, 425, 75726, 38337,
    54351, 55042, 50886, 252643, 242236, 52140, 29413, 80304, 28363, 130301, 101439, 76809, 63837,
    64046, 145533, 104616, 164899, 295084, 234909, 243763, 90350, 39727, 181639, 184580, 86320,
    131671, 57640, 127968, 136208, 63774, 155465, 55778, 10164, 1219, 215166, 266916, 55864,
    23914, 41401, 104792, 215223, 1751, 137988, 236089, 23767, 170644, 299540, 121305, 166751,
    83510, 241264, 28532, 11783, 155912, 297390, 81293, 114329, 11304, 65569, 112170, 185362,
    241213, 165584, 177596, 266973, 122621, 115434, 172737, 225792, 201005, 262283, 90404, 203467,
    143437, 66447, 135375, 170963, 91156, 101841, 188834, 294119, 119425, 44594, 254015, 297578,
    297241, 216987, 233609, 220666, 290288, 176060, 241453, 284373, 133199, 53818, 199919, 229854,
    109290, 195195, 297288]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [52899, 219398, 214794, 22568, 91487, 50758, 83114, 100772, 22374, 48219, 119904, 30041, 240,
    119816, 91438, 40891, 604, 54878, 104150, 230845, 134832, 242866, 170178, 302010, 54910,
    80363, 86303, 88386, 114105, 31489, 98402, 113779, 53939, 788, 22646, 173241, 219610, 243230,
    112854, 38337, 80546, 136960, 37890, 103480, 247276, 11783, 82624, 243204, 166826, 42551,
    253234, 192050, 91142, 166636, 90346, 14021, 94048, 161331, 39727, 55599, 104768, 131671,
    164701, 155465, 10265, 98600, 215166, 247067, 30164, 89564, 103519, 76132, 82232, 265340,
    159150, 23751, 215223, 36139, 92615, 109904, 65703, 127714, 211980, 143134, 251706, 299540,
    121305, 11626, 234980, 262214, 43126, 247400, 183597, 247438, 240819, 28263, 11365, 222293,
    53411, 131432, 106303, 159554, 147644, 163638, 2915, 243815, 105497, 42668, 4691, 32448,
    249377, 147404, 133783, 191735, 258586, 78601, 155978, 82457, 211434, 13989, 68355, 68382,
    262283, 15560, 284823, 162443, 14140, 247238, 163664, 188834, 249647, 258228, 263680, 113939,
    203290, 84544, 149031, 294111, 244527, 107623, 216909, 233609, 217415, 154934, 302019, 284373,
    206599, 61825, 246013, 47314, 255210, 47347, 294716, 266004, 21680, 88246, 293038, 246789,
    281631]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [54780, 52899, 214794, 63163, 83114, 50237, 119904, 91487, 54878, 54910, 48219, 104150, 22374,
    91438, 103774, 604, 27904, 55042, 41021, 27761, 111983, 63264, 31088, 170178, 114105, 31489,
    119816, 790, 100794, 75726, 31259, 50886, 173241, 38337, 89564, 191289, 252643, 242236, 22642,
    131671, 127968, 76809, 23483, 55864, 145533, 243230, 247276, 112170, 165584, 106303, 177596,
    119241, 165653, 243815, 192050, 90346, 94048, 39727, 99049, 29413, 184580, 77153, 86320,
    28363, 1029, 1219, 219620, 232154, 41401, 265340, 104792, 1751, 92615, 105016, 257583, 251706,
    262214, 38635, 243763, 83510, 241264, 247400, 28532, 11783, 155912, 230876, 28263, 241213,
    33774, 67996, 265392, 163638, 114631, 93962, 3910, 101816, 266973, 83969, 284890, 115434,
    172914, 201005, 13989, 68382, 262283, 90404, 68463, 289221, 261758, 170962, 14136, 91156,
    188834, 249647, 258228, 244527, 107582, 44594, 301970, 297578, 297241, 44795, 233609, 284373,
    53818, 246013, 296244, 302032, 246488, 242760, 229854, 109290, 62798, 133499, 281631, 195195,
    297288]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [54780, 80218, 40774, 126982, 127015, 37835, 49471, 214794, 22374, 119868, 153139, 119904,
    83114, 54910, 50237, 9211, 235474, 91438, 100697, 214816, 91487, 27904, 48219, 129405, 158870,
    63264, 109582, 103774, 22828, 63163, 48238, 54351, 49594, 48316, 242785, 89228, 55080, 75726,
    127090, 55042, 38382, 27761, 9194, 302053, 425, 41021, 226111, 232570, 111983, 37334, 49495,
    31088, 170127, 82115, 35503, 50802, 387, 9489, 29922, 31489, 219513, 55144, 164376, 91572,
    27722, 22417, 38337, 53939, 9945, 117822, 235491, 54878, 31259, 127224, 89564, 83595, 252643,
    960, 265289, 252622, 10809, 64360, 114105, 100794, 231716, 241155, 266916, 63837, 184654,
    9864, 99940, 40415, 103913, 76809, 55864, 76624, 1305, 145533, 41401, 257845, 131671, 76603,
    56221, 100860, 63925, 86833, 104508, 64046, 226045, 56880, 271315, 207470, 39637, 68391,
    77091, 29413, 284582, 58640, 77153, 1022, 86320, 80304, 28363, 57640, 120726, 3225, 56150,
    155465, 49893, 55778, 99629, 219620, 23483, 35568, 170359, 89698, 88678, 81077, 104792,
    165148, 297423, 297343, 154111, 242236, 188753, 166023, 257583, 215970, 192107, 185269, 66514,
    11626, 166751, 243763, 65897, 35749, 247400, 188805, 11783, 155912, 51479, 11987, 248966,
    163604, 190275, 226922, 118293, 165584, 197902, 132422, 88757, 253211, 177596, 122621, 253126,
    143404, 115434, 249148, 148220, 90350, 221647, 145732, 211452, 68463, 39727, 135375, 184580,
    160924, 1029, 55631, 55752, 1219, 266017, 80593, 170402, 1712, 209989, 98781, 1751, 154173,
    104814, 100275, 51734, 109904, 11520, 66508, 236089, 137435, 120910, 143134, 121289, 234909,
    92767, 121305, 234980, 261740, 83510, 219788, 28977, 241264, 2672, 177226, 137714, 28532,
    50376, 56464, 65469, 28544, 296734, 38839, 302066, 114329, 101592, 11342, 136940, 242284,
    112170, 241213, 12030, 14209, 132007, 242353, 251681, 101718, 250834, 14542, 14574, 247572,
    67716, 87492, 105405, 87265, 183334, 3849, 58998, 14677, 265396, 68053, 266973, 284890,
    248797, 92448, 222077, 172914, 177650, 24881, 265296, 201005, 112969, 90404, 290426, 66447,
    210241, 163652, 4337, 188834, 197058, 87705, 177891, 191392, 207790, 99153, 139470, 302080,
    192745, 302106, 299583, 174257, 113952, 244527, 119425, 107582, 301725, 107641, 44594, 297578,
    297241, 216987, 266204, 6132, 250890, 71177, 71263, 267098, 290228, 233609, 157554, 295593,
    284922, 30622, 193870, 280635, 302123, 285943, 95766, 290277, 290288, 289769, 289805, 39870,
    302136, 79439, 302155, 72516, 254758, 302162, 204904, 269169, 283787, 279546, 284373, 267177,
    47048, 158699, 35474, 97167, 133199, 284996, 296053, 53818, 27054, 20245, 296244, 102094,
    301883, 302032, 242760, 109290, 62798, 133499, 246827, 37161, 297288]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [22264, 102199, 27515, 52518, 75463, 50781, 52731, 40817, 54848, 127122, 127326, 119929, 75620,
    48150, 80752, 83456, 23839, 158883, 112224, 98576, 64475, 81620, 22461, 134832, 1263, 114146,
    302188, 295084, 281495, 91022, 23259, 242213, 53036, 80893, 285092, 170644, 67616, 40439,
    57902, 11304, 185362, 243913, 52140, 203467, 143437, 297556, 297525, 91156, 242022, 238594,
    198745, 217242, 208508, 126032, 242623, 248630, 297275, 109481]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [22327, 34172, 102199, 27515, 52518, 27501, 75463, 30987, 52738, 127044, 54848, 99643, 175,
    75620, 40817, 119929, 75399, 126997, 127326, 103394, 48150, 54573, 38273, 52731, 214905,
    119956, 83456, 146833, 80752, 23839, 875, 81620, 112224, 98576, 1263, 12097, 12136, 285092,
    220025, 145823, 80695, 173657, 283047, 22461, 134832, 120248, 88868, 51287, 38583, 53999,
    1432, 64497, 929, 3247, 302188, 80893, 137449, 2592, 127790, 57902, 11304, 28263, 185362,
    248983, 52140, 122805, 203467, 201008, 143437, 91156, 227188, 141083, 89170, 294599, 267206,
    272203, 242623, 98157, 248630, 297275, 109483]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [22264, 52899, 52518, 80194, 50781, 75620, 27501, 52738, 127326, 118882, 170093, 127122, 76150,
    38273, 54925, 23196, 52556, 56195, 22642, 242675, 127968, 114146, 243230, 258489, 88868,
    127992, 23259, 164646, 197797, 213739, 2164, 92615, 155848, 247276, 65703, 81146, 251706,
    40439, 28263, 222293, 67996, 66954, 83969, 166530, 68382, 105815, 262283, 94048, 201008,
    43049, 217242, 290461, 246013, 126032, 267206, 246488, 109481]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [22264, 75399, 80194, 27501, 75463, 52738, 127044, 40926, 118882, 38273, 111950, 170093, 99578,
    191289, 76150, 120164, 23196, 27710, 22642, 38583, 173241, 54573, 23839, 81620, 210834,
    127968, 82357, 91746, 929, 92633, 302188, 12136, 232612, 283047, 258489, 88868, 51287, 164700,
    28056, 98513, 104418, 63966, 23259, 242213, 64497, 31589, 114146, 197797, 247276, 146888,
    65703, 12097, 80893, 211980, 137449, 2592, 80695, 132271, 28263, 215356, 222293, 166530,
    86474, 77744, 68382, 105815, 213760, 94048, 201008, 297556, 287454, 257242, 287634, 302205,
    302209, 290461, 290327, 246013, 260219, 126032, 267206, 242623, 98157, 175280]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [221760, 22264, 52518, 80194, 49471, 37839, 214794, 119858, 119904, 50758, 83114, 54910, 22374,
    91438, 91487, 48219, 75608, 22568, 85872, 119816, 54932, 98402, 109533, 127326, 50802, 38382,
    38337, 9353, 229975, 118882, 55042, 242675, 40974, 267, 104150, 104226, 22968, 35557, 230845,
    170048, 50886, 252295, 86303, 170093, 34306, 49495, 170178, 127968, 100270, 114146, 203575,
    197391, 256867, 263168, 76428, 82232, 88678, 100909, 265289, 10642, 22646, 80546, 63925,
    188701, 64212, 252643, 64129, 302230, 56195, 35832, 89564, 788, 33860, 64414, 196746, 82308,
    131671, 215147, 55752, 120619, 23259, 173241, 257845, 38527, 42551, 222026, 155265, 219620,
    54062, 10859, 55830, 170510, 243230, 101177, 230876, 207470, 138885, 106303, 165653, 105497,
    48822, 106360, 144413, 191735, 143263, 68187, 53239, 258586, 25836, 1022, 28363, 80737, 80487,
    225845, 103913, 91022, 101089, 37890, 50277, 127992, 91918, 232154, 248707, 213739, 215604,
    155795, 101450, 64888, 247276, 109904, 81146, 284174, 211980, 185269, 143134, 143145, 133653,
    43126, 39214, 83510, 295142, 51833, 82624, 11342, 42323, 243163, 165584, 83913, 67922, 301677,
    118111, 253234, 127872, 290682, 32448, 53502, 147404, 115364, 66222, 110264, 293913, 48859,
    266979, 252478, 265426, 123109, 42910, 51662, 160924, 164700, 155465, 49893, 10265, 76327,
    40457, 100816, 56016, 64497, 82357, 170359, 112085, 1617, 80593, 104792, 98781, 100275, 92615,
    65703, 146904, 173721, 263304, 188883, 121289, 251706, 248782, 121305, 11626, 234980, 262214,
    76576, 67616, 243763, 252309, 57783, 28977, 30384, 243457, 247400, 265369, 177226, 196801,
    165403, 56464, 155896, 243508, 101592, 206099, 11365, 136940, 12409, 173517, 197745, 109817,
    11958, 51877, 243204, 14209, 222293, 53411, 122993, 135050, 265392, 163638, 114631, 243815,
    57519, 111686, 132480, 119257, 173883, 42668, 207500, 66974, 165766, 249377, 138704, 12735,
    263479, 34006, 216094, 224177, 42835, 83969, 253106, 82457, 166564, 106613, 192050, 251818,
    13950, 86474, 177650, 249138, 24881, 148220, 249647, 166994, 258228, 113152, 207862, 203290,
    253780, 302250, 16365, 160818, 204248, 84544, 302260, 259298, 263847, 149031, 70353, 248830,
    244527, 298036, 263991, 233609, 17648, 302285, 302294, 217415, 273621, 278205, 298320, 299904,
    212630, 300562, 290716, 18006, 281934, 39828, 244967, 256674, 285943, 72381, 298640, 8268,
    279519, 239380, 284373, 264535, 239394, 213068, 298809, 174723, 250063, 179801, 125399,
    141341, 302305, 302329, 260190, 302350, 302032, 194794, 219009, 288771, 302358, 299160,
    302372, 135974, 264961, 293269, 266006, 21680, 219180, 169630, 203399, 255981, 98115]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [29816, 37187, 219398, 40872, 40891, 48238, 240, 33734, 241155, 63517, 76084, 303, 203545,
    83420, 22761, 219667, 23176, 252457, 127015, 219526, 39181, 192107, 166826, 147644, 110218,
    243668, 112854, 106414, 55599, 99940, 28035, 98576, 131770, 1463, 85893, 30057, 76624, 56089,
    52971, 243102, 165148, 117889, 23751, 243127, 80893, 127714, 78076, 41454, 66514, 207223,
    267375, 221968, 2536, 91981, 181655, 24436, 130480, 66903, 131432, 159505, 243913, 177606,
    78386, 301688, 232920, 243703, 66249, 253355, 78601, 155972, 123240, 148655, 299583, 178154,
    195586, 280113, 299603, 294111, 302388, 217652, 301949, 248594]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [37187, 52738, 75854, 27904, 109582, 83520, 144393, 214816, 301658, 31088, 241155, 49908,
    100697, 303, 48238, 63288, 52971, 266973, 127015, 27761, 1029, 1219, 131770, 1161, 219526,
    192107, 66514, 3849, 177596, 128502, 4684, 112854, 232920, 284890, 77153, 88868, 56150,
    266017, 103460, 91746, 11419, 11424, 165148, 117889, 287329, 51734, 105016, 242257, 39181,
    257583, 78076, 131098, 267375, 155912, 25359, 241213, 57961, 132422, 33774, 210717, 67996,
    14677, 39536, 78386, 144733, 66175, 148162, 29233, 68161, 253355, 115434, 299583, 195586,
    157743, 301773, 300345, 265858, 301883, 110932, 21560, 301949, 181104]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [75385, 75426, 29816, 27430, 40872, 52738, 83520, 240, 203545, 27975, 99549, 52528, 63517,
    242855, 23176, 243104, 252457, 27588, 75631, 40335, 143055, 88868, 48503, 243668, 112854,
    66249, 28035, 1463, 98531, 243127, 137563, 4005, 106414, 301688, 53189, 243703, 68161, 123240,
    299603, 247738, 244551, 145155, 248594]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [37187, 80218, 52738, 75854, 27904, 75441, 109582, 22742, 83520, 27588, 63152, 144393, 76085,
    197257, 241155, 49904, 209096, 303, 31088, 75631, 31062, 83151, 52528, 83420, 129434, 51020,
    64726, 166826, 110218, 127015, 184143, 101084, 1029, 56089, 52971, 219611, 100598, 81352,
    266973, 66249, 77153, 55599, 88868, 51287, 36127, 98531, 266017, 262537, 91746, 11419, 117889,
    243127, 51734, 105016, 257583, 78076, 181655, 24436, 38821, 242297, 241209, 132422, 33774,
    24612, 67996, 165746, 243668, 25751, 129547, 253355, 68803, 284890, 257384, 259525, 265934,
    265940, 265858, 264280, 265723, 265995, 180786, 21560]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [221760, 80218, 90925, 40774, 52738, 80194, 49471, 37839, 127015, 27501, 214794, 22374, 119868,
    119904, 83114, 54910, 91438, 214816, 100697, 48219, 91487, 75854, 27904, 303, 109582, 85872,
    38273, 63288, 75608, 249168, 76085, 49495, 118882, 103774, 40335, 83520, 40905, 22642, 98402,
    27761, 242675, 144393, 104108, 83151, 31088, 40974, 301658, 89228, 55042, 89564, 256867, 387,
    229975, 38337, 197257, 197391, 49904, 86303, 170093, 35557, 267256, 88868, 241155, 265289,
    63925, 51020, 188701, 173241, 184654, 252643, 64129, 120344, 86355, 127968, 91746, 64414,
    80546, 54062, 257845, 86973, 100860, 55778, 50277, 100816, 99629, 120400, 1219, 86833, 91918,
    103460, 114146, 86853, 11424, 242236, 81146, 83913, 67996, 266973, 53239, 99940, 28363, 51287,
    80489, 131671, 55951, 56150, 222026, 155465, 1029, 1049, 63966, 219620, 23259, 10859, 266017,
    82357, 55864, 170359, 248707, 89698, 41405, 104792, 297423, 243230, 154111, 266941, 51734,
    109904, 105016, 65703, 210051, 161091, 30209, 211980, 78076, 192107, 131098, 207243, 28977,
    177226, 153761, 137714, 80695, 51833, 197463, 13398, 118217, 43403, 253030, 132422, 88757,
    66954, 114631, 68106, 253234, 128502, 4684, 166395, 106360, 191999, 165766, 53189, 249415,
    253342, 232920, 266118, 34006, 266979, 122621, 263447, 114823, 24881, 265300, 77153, 51662,
    105077, 103913, 98513, 49893, 40457, 266916, 1617, 11419, 155795, 101450, 221526, 248765,
    104814, 100976, 247276, 242257, 12979, 257583, 147232, 87031, 185269, 143134, 121289, 143145,
    162719, 2432, 267375, 11626, 262214, 252309, 130458, 188805, 132271, 220082, 155912, 243508,
    114329, 206099, 11342, 202588, 258547, 136940, 243163, 243175, 241213, 14209, 222293, 112660,
    251681, 243564, 203420, 93127, 266111, 247572, 87492, 36036, 33774, 177497, 14677, 265392,
    106295, 163638, 93962, 57519, 101816, 68053, 42668, 165746, 4691, 289284, 290682, 66974,
    42707, 53502, 148162, 138730, 129547, 110264, 133783, 119786, 216094, 258586, 83969, 166530,
    284890, 166564, 192050, 86474, 249148, 106750, 263464, 177891, 285433, 191392, 207790, 263552,
    263582, 207805, 249647, 287454, 258228, 302406, 253780, 16365, 256968, 204248, 198693, 244527,
    107582, 266204, 267069, 228093, 289447, 224255, 217415, 301773, 299904, 128899, 290716,
    278209, 265858, 239380, 284373, 213068, 250049, 179801, 290735, 267167, 302421, 245873,
    252182, 158699, 301883, 267206, 302032, 180676, 246488, 110932, 151515, 288771, 302446,
    135997, 302452, 21560, 47743]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [22264, 37187, 126982, 50802, 22742, 48238, 137168, 75726, 54351, 222149, 22968, 170127, 158870,
    210834, 145533, 54878, 38382, 82232, 88678, 64726, 55830, 89979, 92615, 155848, 261828, 66514,
    53411, 118293, 177596, 191735, 101084, 38583, 55631, 55752, 127992, 52971, 788, 85542, 109900,
    1751, 100275, 64888, 144931, 65432, 82624, 109817, 3849, 67922, 112755, 243815, 39536, 266833,
    222593, 143263, 52090, 195586, 259298, 157554, 295593, 7144, 285943, 150613, 202338, 279519,
    136010, 292913, 302469, 181004, 21680, 219180]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [54780, 22264, 75399, 48238, 49594, 27710, 22742, 75726, 111950, 425, 54351, 38382, 210834,
    145533, 929, 172826, 118293, 177596, 115501, 22828, 38583, 55631, 221776, 76809, 104418, 1305,
    88678, 164646, 253166, 89979, 155848, 302188, 261828, 66514, 138222, 3849, 92448, 257242,
    302205, 157554, 265845, 289947, 102094]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [22264, 37187, 50758, 75441, 127326, 22742, 85368, 75631, 231382, 22568, 143015, 210834, 22968,
    56089, 38382, 35832, 88678, 64726, 42551, 138885, 63779, 10463, 76428, 55830, 262537, 92615,
    261828, 138222, 266833, 191735, 93376, 80737, 36127, 101084, 38579, 101089, 55752, 127992,
    98531, 52971, 82232, 30336, 117889, 43126, 30384, 65432, 188799, 41485, 24436, 38821, 82624,
    109817, 242297, 51877, 137568, 67922, 243815, 39536, 243668, 253355, 68803, 42910, 265845,
    300562, 300345, 18006, 265934, 279519, 26869, 302486, 21680]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [75399, 75441, 33520, 85368, 75631, 127326, 222149, 54351, 231382, 111950, 112046, 99635, 22742,
    257338, 126999, 143015, 22968, 210834, 55830, 164646, 232138, 34306, 64726, 89979, 42551,
    252543, 63779, 76428, 98531, 262537, 929, 30336, 109900, 155848, 261828, 144158, 66514, 65432,
    238238, 222597, 92472, 93376, 242853, 80737, 36127, 101084, 38583, 34849, 113795, 164684,
    52971, 82232, 788, 85542, 64671, 253166, 1751, 100275, 144931, 90029, 145391, 109817, 242297,
    137568, 57326, 261907, 39481, 130529, 67922, 39536, 243668, 266833, 222481, 68137, 302499,
    71423, 289460, 157554, 265845, 225412, 300562, 202338, 205048, 260190, 267292, 267307, 214577]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (0, 4, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,7,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,5,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,7,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,5,8) (1,1,0) R01.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,3,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,3,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,1,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,3,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,1,8) (1,1,0) R01.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,1,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,7,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,5,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,7,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,5,8) (1,1,0) R01.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,3,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,3,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,1,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,3,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,1,8) (1,1,0) R01.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,1,4) (1,1,0) R01.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,-1,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,-3,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,-1,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,-3,8) (1,1,0) R01.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-1,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,-5,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (0,4,4) (7,-7,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,-5,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (0,4,4) (5,-7,8) (1,1,0) R01.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-3,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-1,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-3,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-1,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-3,8) (1,1,0) R01.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-1,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-5,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (0,4,4) (3,-7,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-5,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-7,8) (1,1,0) R01.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-3,4) (1,1,0) R01.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,4,4) (1,-1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,7,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,5,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,7,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,5,8) (1,1,0) R01.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,3,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,3,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,1,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,3,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,1,8) (1,1,0) R01.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,1,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,7,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,5,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,7,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,5,8) (1,1,0) R01.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,3,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,3,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,1,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,3,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,1,8) (1,1,0) R01.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,1,4) (1,1,0) R01.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-1,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-3,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-1,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-3,8) (1,1,0) R01.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-1,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-5,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-7,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-5,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-7,8) (1,1,0) R01.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-3,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,-1,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,-3,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,-1,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,-3,8) (1,1,0) R01.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-1,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,-5,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (0,4,4) (-5,-7,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,-5,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (0,4,4) (-7,-7,8) (1,1,0) R01.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (0,4,4) (-3,-3,4) (1,1,0) R01.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (0,4,4) (-1,-1,2) (1,1,0) R01.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,4,4) (0,0,1) (1,1,0) R01.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (0,4,4) (0,0,1) (1,1,0) R01.union 0 :=
  done0

end Sun273568.Quad.Geo6.R01.PosZ
