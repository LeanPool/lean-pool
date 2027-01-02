/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R08Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R08.NegZ
/-- Packed bitset 0 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask0 : Nat := sunMask% [
  "ffffffc88fcf4c6f4ffaffeffffffff0af5ff00f4fffffffc44f4f446fcfffffff40ff4f444f6fffffff98",
  "ffcf000fff333f7fa00fffa2ff6f311f5ff6ff6fffffff001f4f060f6fffffff000f6f113f7fb8ffefffff",
  "fff0af6f80ff6f030f6ffffffff00feg13/140f6fffffff89ffef222fef011f7ffffffff1ff7f218f6f22f",
  "f7f090f6ff00fff0f0f6fffffff500f4f542fcff8ffcffffffff02fff508f4f7a2f6fd0ffff500ffffffff",
  "f500fcf564f6f501f6fffffff540fcf530f5f518fff50ff5ff88fcf50ff4fffffff580fff7f2f6fffffff8",
  "c8fff2a2fffa8g11/c2fffffffff880fff991fff8c0fffffffff08ffff0fffff080fffcaffff484ffff91f",
  "ff08ffff1fffff6c4fffacffff991fff2a2fff4e9g10/11f5ff3ff7ffdffdffffffff13f5ff31f5ff19f5f",
  "ff1f5g14/d1f5fff1g16/11ffff11f5ff13ffff1ff5ff11f5ff9ffdff39ffff11f5ff71f7fffffff88afef",
  "942f4faag11/82f4f202f4f000fff888fff44ffcg13/4c4f6f800f4ff8ffdf88cffff10f5fc00fff00ff4f",
  "711f5f08ff5f210f4fffffff064f6fffffff020f4f023fcfaaffcffffffff22f4f230f4f0f4f4ff66f4f82",
  "4fcfffffff0fff4f060f6f420f4f9affcf5ecfefffffff333fff02ff4fa38f4f0aff4f034f4f02ff4f062f",
  "6fffffff220f4f006f4fa8ffcffffffff22f6f120f4f802f4f800f4g13/1f1f5f040f6f2f0f4f88ffcf080",
  "fcf050fdf000fff11ff5f771f5fffffff311f5f808f4f260f6fffffff711f5f713f5ffdffdffffffff13f5",
  "ff11f5f711f5ff11f5fff5fdfffffff719fffffffff7f1f7ff9ffdf711fdf715f5ff91fff71ff5ff11f5ff",
  "fffff711f5f7b9f5f771f7fffffff33bf6f32bf7ffaffeffffffff2bf6f73bf6f32bf6ffffffff2bfeffff",
  "fff3fbf6f36bf6f32bf6fbaffff32bfef33bf7fffffff32ff6f32bf6fbfff6ff3bf6f32ffef7g11/1b1fff",
  "022fffaag11/22fff020fff020fff922fff020fffffffff020fff060fff020fff9afffff24fff83ffff0f0",
  "g15/82ffff030fff0f0fff8f8fffffffffa22f6f00ff4faaffcffffffff02f4f626f6f080f4fa0ff4f801f",
  "ffffffff020f4fffffff001f4f88ffcf000fcf050f5f391fff00ffcf351f5f40ff5f898fcf222f6f0f0f6f",
  "ffffff888fff082fefa8ffcffffffff8afef191fdf090fcf882fcf88afcfffffff080fcf2e2fef480fdffa",
  "ffcf08ffcf4d4fdf0f0ffff8ffcfa8efcf0fffef094fdf081fcf0e0feffffffff20ffff06g16/02ffff2af",
  "fff40ffff02ffff00g10/00ffff40ffff00ffff8fffff00ffff10ffff00ffff0fffff88ffff4fffff98fff",
  "f00ffffe3fffffffff2f6f6f0f6f5fafffdg13/0f4f4f1f5f5f8f4fff8fcfdfffffffaf6f6f2f4f6f4f4f4",
  "fcfffcfff4fcf1f4fff0f4fff0fff6f3f4f4f0fff4f2f4f4fffffff5fdf7fffffff8fcfcf0f6f4g15/6f4f",
  "af6f6f1f5f5f8f4f4fcf6fcfffffff2f4fff8fcfef8f4fff9fffdf0fffcf0fff5f3f7fff0fff4f3f4f6f2f",
  "ff4f5f5f5f0f4f4f0f4f6ffffffff71f5ff53f5g14/57f5ff73ffffd9fdff51f5ff51fdffffffff51ffffd",
  "1ffff73f7ffdffdff51ffff51f5ff51fffffff5ff51f5ff5ff5ff53f5fffffffff1f7fffffff333fff326f",
  "6faag16/2a2f6fb22f6fa32f6f222fefffffff222f6f262f6f223f6faaffefa26fffabafff222fff22ff7f",
  "22af6f2fff6f632f6f226f7f373fffffffff123f4f06af4g14/2af4f022f4ff33f5ff22f4f822fcfffffff",
  "0f2f4f06ff6f422f4f8affcf062fcf0b6f5f022fff02ff4fa22f4f62ff4f032f4f0a2fff666fffffffff88",
  "8fcfaaafefa8ffcffffffff46f4f800f4fffffff800fcf400fcfffffff555fff060f6f002f4f88ffcf080f",
  "cf111f5f020fff02ff4f200f4f44ff4f012f4g19/a2ffeff22fffaaffeffffffff26f6f226f6f222f6fa22",
  "f6f22afefffffffbabfff766f6f222f6faaffef222fefffffff226fff22ff6f222f6f22ff6fb32f6f622f6",
  "f266f6ffffffff9cfcf117fdfa8ffcffffffff06fcf904fcf1f5fdfb26fef004fcfffffff004fcfffffff8",
  "8cfcf88ffcf004fcf014fdf88cfff44ffcfa04fff01ffcf014fff88cfcf266fefffffff900f4f802f4fa8f",
  "fcffffffff22f5f911f5f8fbfcf980f5f911fdfffffffc10f4fc46f6f801f4faaffefa22fef830f5f88fff",
  "f9fffdfa00f4f8fffcfa10f4f800f4fcf8f6fffffff101fffffffffb9g12/3fff105fff101fff901fff545",
  "fffffffff323fff9f1ffff45fffffffff101fff151fff101fff1fffff75fffff8ffff111fff101fff16g10",
  "/aaafef99bg17/afef988fef888fffaaafefcccfefffffff888fef9c8fef8c9feffeffef88ffefcdcfffe8",
  "8fff88ffefa88fef88ffefcddfefc98fefaeafeg13/186f6fb8ffeffffffff86f6g14/c6f7f1c4feg13/1d",
  "df7f184f6f99ffff18ffef3b6f7f184fff18ff7fb8cfef18ff6f3bff7f184f6ffe4f6g13/632fffa9ffcff",
  "ffffff73f5f111fff012fff81ff4f0f0fcfffffff018f4f2f4f6f410f4fffffff010fcf010f5f210fff11f",
  "f4ff10f4f89ffcf010f6f011f4f474f6fffffff2f0f4f2fff4fafffcfffffffff3f5f2f0f4f3f0ffffffff",
  "f2fffeg13/2f0f6f2f0fffffffff2f0fcf3fff5f2f2fff2fff4f3f0f4fffffffaf0f4f2f2fff2f4f6fffff",
  "ffdfcfcf566fcffcffcffffffff46f4f544f4fd46f4fffffffdccfcfffffff564f4f574fefdfcfcfdcffcf",
  "544feff54fdfd44ffff4ff4f754f4ff5ff4ff54f4f744f6f5f4f6fffffff002f4f002fdfabffeffffffff6",
  "2f6fffffff000f4f800f6f08ffdg13/2f6f6fffffffccffcf008fef474f5f0f4ffff0ff4fffffff80ff5f8",
  "f8fcf000fff07ff6f"]

/-- Packed bitset 1 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask1 : Nat := sunMask% [
  "ffffff888fcf446f4ffaffeffffffff02f4ff00f4fffffffc44f4f444fcfffffff00ff4f444f6fffffff88",
  "ffcf000fff333f7f000fff22ff6f311f5ff2ff6fffffff000f4f060f6fffffff000f6f113f7fa8ffefffff",
  "fff02f6f00ff6f000f6ffffffff00feg13/040f6fffffff88ffef222fef010f7ffffffff1ff7f200f6f22f",
  "f7f010f6ff00fff0f0f6fffffff500f4f502f4ff8ffcffffffff02fff500f4f722f6fd0ffff500ffffffff",
  "f500f4f540f6f500f4fffffff500fcf510f5f500fff50ff5ff88fcf50ff4fffffff500fff7f2f6fffffff8",
  "88fff2a2fffa8g11/82fffffffff080fff991fff080fffffffff08ffff0fffff080fff88ffff080ffff91f",
  "ff08ffff0fffff6c4fff88ffff191fff2a2fff0e0g10/11f5ff3ff7ffdffdffffffff13f5ff11f5ff11f5f",
  "ff1f5g14/11f5fff1f7g14/11fdff11f5ff11ffff1ff5ff11f5ff9ffdff11ffff11f5ff71f7fffffff888f",
  "cf002f4fa8g11/02f4f000f4f000fff888fff44ffcg13/444f6f000f4ff8ffdf888ffff10f5f000fff00ff",
  "4f311f5f00ff5f010f4fffffff060f6fffffff020f4f022f4faaffcffffffff22f4f020f4f0f0f4ff64f4f",
  "020fcfffffff0fff4f060f6f020f4f8affcf464fcfffffff333fff02ff4f220f4f02ff4f030f4f02ff4f06",
  "0f6fffffff000f4f002f4fa8ffcffffffff22f6f000f4f000f4f800f4g13/1f1f5f040f6f0f0f4f88ffcf0",
  "00fcf010f5f000fff11ff5f311f5fffffff111f5f000f4f060f6fffffff711f5f713f5ff9ffdffffffff13",
  "f5ff11f5f711f5ff11f5f7f5fdfffffff711fffffffff7f1f5ff9ffdf711fdf711f5ff11fff71ff5ff11f5",
  "fffffff711f5f711f5f771f7fffffff32bf6f32bf6ffaffeffffffff2bf6f32bf6f32bf6ffffffff2bfeff",
  "fffff3fbf6f36bf6f32bf6fbaffff32bfef33bf7fffffff32ff6f32bf6f3fff6ff3bf6f32ff6f7g11/131f",
  "ff022fffaag11/22fff020fff020fff820fff020fffffffff020fff060fff020fff8afffff20fff03ffff0",
  "f0g15/02ffff030fff0f0fff8e8fffffffff222f6f00ff4fa8ffcffffffff02f4f222f6f000f4f80ff4f00",
  "0fffffffff000f4fffffff000f4f88ffcf000fcf010f5f111fff00ff4f311f5f00ff5f898fcf222f6f0f0f",
  "6fffffff888fff082fcfa8ffcffffffff82fcf191fdf080fcf880fcf888fcfffffff080fcf2e2fef080fdf",
  "f8ffcf08ffcf4d4fdf0f0ffff8ffcfa88fcf0fffcf090fdf080fcf0e0feffffffff00ffff02g16/02ffff2",
  "2ffff00ffff00ffff00g10/00ffff40ffff00ffff8fffff00ffff10ffff00ffff0fffff88ffff0fffff98f",
  "fff00ffff62fffffffff2f6f6f0f6f4fafffcg13/0f4f4f1f5f5f8f4fff8fcfdfffffff2f6f6f0f4f6f4f4",
  "f4fcfffcfff4fcf0f4fff0f4fff0fff4f2f4f4f0fff4f0f4f4fffffff1f5f7fffffff8fcfcf0f6f4g15/6f",
  "4f2f6f6f1f5f5f8f4f4f0f4fcfffffff0f4fff8fcfef0f4fff9fffdf0fffcf0fff5f2f6fff0fff4f2f4f4f",
  "0fff4f1f5f5f0f4f4f0f4f6ffffffff51f5ff53f5g14/57f5ff73f7ffd9fdff51f5ff51fdffffffff51fff",
  "f51ffff73f7ffdffdff51ffff51f5ff51fffffff5ff51f5ff5ff5ff51f5fffffffff1f7fffffff333f7f22",
  "2f6faag16/222f6f222f6fa22f6f222fefffffff222f6f262f6f222f6faaffef222fffabafff222fff22ff",
  "7f222f6f2fff6f232f6f222f7f373fffffffff022f4f022f4g14/22f4f022f4ff33f5ff22f4f022fcfffff",
  "ff0f2f4f06ff6f022f4f8affcf022fcf032f5f022fff02ff4f222f4f02ff4f032f4f022fff466fffffffff",
  "888fcfaaafefa8ffcffffffff46f4f000f4fffffff800f4f000fcfffffff555fff040f6f000f4f88ffcf00",
  "0fcf111f5f000fff00ff4f200f4f44ff4f010f4g19/22ff6ff22fffaaffeffffffff22f6f222f6f222f6fa",
  "22f6f222fefffffffaaafff666f6f222f6faaffef222fefffffff222fff22ff6f222f6f22ff6f232f6f222",
  "f6f262f6ffffffff8cfcf117fdfa8ffcffffffff06fcf004fcf1f5fdfa26fef004fcfffffff004fcffffff",
  "f88cfcf88ffcf004fcf014fdf88cfff44ffcf204fff00ffcf014fff88cfcf266fefffffff800f4f802f4fa",
  "8ffcffffffff02f5f911f5f8f8fcf800f5f911fdfffffff800f4fc44f6f800f4faaffefa22fef810f5f80f",
  "fff9fffdfa00f4f8fffcf810f4f800f4f8f0f6fffffff101fffffffffb9g12/3fff101fff101fff901fff5",
  "45fffffffff323fff1f1ffff45fffffffff101fff111fff101fff1fffff75fffff8ffff111fff101fff16g",
  "10/aaafef99bg17/afef888fef888fffaaafefcccfefffffff888fef8c8fef888feff8ffef88ffefcdcfff",
  "888fff88ffefa88fef88ffefcdcfef888fefaeafeg13/186f6fb8ffeffffffff86f6g14/84f7f184feg13/",
  "1d5f7f184f6f99ffff18ffef3b6f7f184fff18ff7fb8cfef18ff6f3bff7f184f6ffe4f6g13/232fffa9ffc",
  "ffffffff13f5f111fff010fff81ff4f0f0fcfffffff010f4f0f0f6f010f4fffffff010fcf010f5f010fff0",
  "1ff4ff10f4f89ffcf010f4f010f4f474f6fffffff2f0f4f2fff4fafffcfffffffff3f5f2f0f4f2f0ffffff",
  "fff2fffeg13/2f0f6f2f0fffffffff2f0fcf2fff5f2f2fff2fff4f2f0f4fffffff2f0f4f2f2fff2f0f6fff",
  "ffffdfcfcf546f4ffcffcffffffff46f4f544f4f544f4fffffffdccfcfffffff544f4f544f6fdfcfcfdcff",
  "cf544fcff54f5f544ffff4ff4f744f4ff4ff4ff54f4f544f4f5f4f6fffffff000f4f002f4faaffefffffff",
  "f22f6fffffff000f4f800f4f00ffdg13/2f2f6fffffffccffcf000fcf454f5f0f0ffff0ff4fffffff00ff5",
  "f0f0f4f000fff06ff6f"]

/-- Packed bitset 2 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask2 : Nat := sunMask% [
  "g14/efeg21/afffffffffe7ff6f7f6feg11/eg17/effffffff33f7g13/3f3f7g13/abffeg14/d5g27/8dff",
  "ffff6g39/89g10/99bg15/3f9fffffffff5f5ffff9g18/5fdfffffdg20/ddfff7fff7fddffff5f7g11/dg2",
  "9/7f5fffffff5fff5g73/efffffbg18/bg10/cfaffffbg11/9ffffcdg24/1g22/ddf5g27/1fffffff7ffff",
  "f5g15/9g29/3f5ff5fffffdff5fff1fdffffffff3fffff3ff5g23/dg19/e7ffffefffffcfffff7fffeg19/",
  "dfffcg14/7ffdfffffffcfffcf7fff5fffffff77g24/7f7g27/3fffefeg11/6g21/efag21/7fffff7fff7f",
  "afag11/6f7fffff7g17/dfffffdg19/bb8fffffffffa9ffdg15/dfffffffffefafffa9ffffffffdfbdbfdf",
  "edeffffdffdfff9fdg13/bfffdg15/5f5g26/dg11/9ff5fff7g10/bg12/bffffdffdfffffdf7f7f7ffffff",
  "f7dff5fff1f5ffffffffb9fdffbg48/bg17/bg21/bfbg15/3fbfffffffff7fff7fffff7fffffffffbf7fbg",
  "47/a33fff6f7fffbbffff3f3g21/abbffffbg10/b7ffff6g23/333fffag19/7f7fffffcg19/ef6fff7fff6",
  "ff1ff4fbfbg10/bbfefffffffffbfef99ffeffffffff53f5f7dffff4fffff3f1fdfffffff9bafcg27/efeg",
  "21/7fffffffffafffefbfafeg11/efffffffefffffffffefffffef7f7fffefffffffffefafffefffffffff",
  "efffag165/7fffeg23/5g15/9feg11/efefffffffcfefefefffefffffffdf7fffdfffffefff6fbf5ffffff",
  "fffbf4f6g165/5f5g26/7g11/5ff5fff7g11/dffffdg11/dffdg14/5ffffffff5fff5g10/7ff5g27/efeg2",
  "0/bbfffffffffafffeg14/bafffffffffabbfefabffeg15/eg13/effffffffbafefabg18/7fdg25/dfffff",
  "f77ffff7ff5fdf3g21/dbbfdfdbffdfffffdf7b7f5f5fffff5fffdfff3f7fffffff7b3f7fdbg17/ddfdfff",
  "efeg20/1g11/1ffffff7fefffffffffdg16/9ffcffffffff3bf5ff7eg11/0g10/32f5g27/eg21/af6fffef",
  "efefabffff3fafeg20/bafefabffeg13/67efffefff6f2faf7fffffffb32f7ff3ff6g14/dg30/7fff7f7g1",
  "1/6g27/cdg10/5d7fffedefffffffffef6fffffffff5f6fffcdg24/eg27/eg13/3g11/ag11/bg33/efeg11",
  "/3fffeg19/5g27/bf5fffffffffdfffff5f7g11/bg27/1f7fff7fffff5g17/9f1fff9g47/9dffffefffffa",
  "bffefdfefeffffffffb9g10/dbfefffffeg13/eg11/efdg11/dfeg27/eg37/7f7f6g23/efefbg19/efff7f",
  "ff7fbfefefffffff3fff7fbfff6g43/b37ffff77fffb3ff7f7g12/bbg27/333fff77ffff7fff7fff3f7fff",
  "fffff33f7g21/5fdfffffdg19/bf1fffffefffffffffbg23/bfeg15/3fff5f7fefff7fff7f3faf7fffffff",
  "bf2f7g21/dfffffefeg26/7ff6fffffffdfeg11/cfffffffffdfefffddffffffffeff57fffddefffffff6g",
  "14/74f6ff7ff6g21/efdg25/776f6ff7ff7f7g33/efffffefffffffffeffffdff4g13/dfefeff5g10/"]

/-- Packed bitset 3 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask3 : Nat := sunMask% [
  "g14/efeg21/eg15/7f6feg11/eg61/afffeg14/dg28/edg46/edg28/3f9fffffffff5f5ffffdg26/dg32/d",
  "ffffdg53/5fffdg183/dfdg27/7g13/dg59/dfff1fdg17/dg65/eg23/cg29/cfffffdg133/7fffffffag11",
  "/6g25/dfffffdg21/cg10/dffdg25/efffffadffffffffdg21/dg15/bg19/5fdg26/dg11/dffdfff7g28/d",
  "ffdfffffdg13/7fffdfff1g11/9fdg91/bg29/7g19/bfffbg53/7g11/7g23/ag47/7fffffag19/7fffffff",
  "dg19/efffff7ffffffdffdfbfbg13/eg11/eg25/4fffff3f1fdfffffffdfefcg27/efeg21/7g15/bfafeg1",
  "9/efffffffffefffffeg17/efafffefffffffffefffag209/9feg21/cfffffeg23/eg17/bf4g167/5fdg38",
  "/dffffff7g59/5g13/dg29/eg61/efffefefffeg29/eg11/efeg21/dg43/dg29/dfffdg19/dfffdg19/dg1",
  "9/dfdfffefeg39/7feg29/cg27/0g11/efdg49/efffffefeg11/efeg23/efefffeg39/efffffffeg49/7g1",
  "3/6g27/cdg30/7fffffffff7f6fffcdg162/dg99/5g17/9f1fffbg53/eg11/dfeg59/dg11/dg69/7g29/bg",
  "29/bfffefffffff3fffffbfffeg123/3g11/3g23/5fdg27/5g15/bg23/bg29/7fffff3fbg185/efdg25/7f",
  "efffffffff7g33/efffffeg14/dffcg15/efeffdg10/"]

/-- Packed bitset 4 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask4 : Nat := sunMask% [
  "g14/efeg21/eg17/efeg11/eg26/77f7g31/efffeg14/dg28/bdg46/edg28/bf9fffffffff7f5ffffdg26/",
  "dg25/7ffffffdffffdg45/dg85/eg85/5g25/5g27/1fffffff7fffff5g45/7fdg15/1fdg17/dg23/dg31/e",
  "g33/cg14/7ffdg13/7fff5g63/3fffefeg69/afag11/6g25/dfffffdg21/9fffffffffbdg34/bdffffffff",
  "dfbfbfdg15/dg15/bg21/5g26/dg11/dffdg32/dffffffffdg23/7fffffffffdfdg51/bg39/bg17/3fbg33",
  "/bg47/b7bfff7fffffbfffffbfbg21/ag17/b7g28/7fffffag21/7fffffdg21/6g10/5ff4fbfbg13/eg11/",
  "efbg12/57g15/bf1fdfffffffffefcg27/efeg21/7g13/efffafeg29/efffffefff7g19/efffffffffeg16",
  "9/7g43/dfeg13/efffffffcfffefefffefffffffdf7g29/4f6g167/5g26/7g11/dff5g63/5g13/5g29/eg3",
  "1/efffeg25/efffefffffeg29/eg11/efeg55/7fffffff7fdg29/dg15/5g15/7f7g13/dg25/efeg20/7g20",
  "/eg38/7bf7g15/2g13/7g27/eg27/efefffefffffffefeg23/eg45/efffffffeg49/7f7g11/eg27/edg11/",
  "dg16/ef6fffffffff7f6fffedg190/bf7fffffffffdfffffdg41/9f7g29/7g57/efffffbfffefffefeg23/",
  "eg31/efdg11/dg97/efbg29/bfffeg13/bfffeg44/7fffff77ffff7ff7g43/777g17/7f7fffffffff7f7g2",
  "3/dg25/bf1fffffefffffffffbg23/bg17/3fff5g13/3faf7fffffffff6f7g27/efeg67/ddffffffffeff5",
  "7g29/4f6ff7ffeg21/efdg25/7f6ffff7g38/efffffeg31/dfefeff5g10/"]

/-- Packed bitset 5 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask5 : Nat := sunMask% [
  "g12/6f6g17/efffff0g15/dfefffffffff4fffff6f6fffffffffdfffff4fffffffbg33/8f1fff8f8g10/cg",
  "29/cfffffb8g11/cg17/7g10/9g29/99ffffbffffff4ffff8ffffff0g13/5fff6fdg14/defffddef5fffef",
  "fffdffffdfefffffffff5dffdf7f6g15/7fffff5fef5ffdeg10/dffdg21/6f7ffffffffcffffaaag16/caf",
  "ffffffff888fffbbbfff9f8fffffffff88ffffeg17/cffffff9bfffccg10/ecdg11/dfffffffffce9g13/5",
  "ff3ff7g20/31f5ff19f5fff1f5g14/dffdfff3g28/dg11/11f5ffbg11/19f5ff71f7ffffffffcfffff57f5",
  "g20/46ffff4cfffcecg21/6e6fffd64f5ffdffffeffffff7cf5g13/755f5fffffff6f4f7fffffffc7ff7g1",
  "3/667fdg15/effff75f5f4fcf5fffffffdfcfffffffff4fffdffffffff64f5fffffff5g11/77g10/efdfdf",
  "ffffff4f4f5fc6ff5fc66f7g11/5f757f5g14/bbfffd31f5fbfbfff911f5g13/3fffdfffffff7f3f7f99ff",
  "ff1fffdf159fdf55dfffffffff7fdf5fffffff7f5f5f9f9f5fff5f7g11/5ff73f7g14/dbffffddfdffffff",
  "fffbg27/7f1f7ffdffff7fffdf75ff7fff5g10/5ff5fffffff7fffffff9ffff71f7g13/33bf7g14/abffff",
  "3bg17/bg15/3fbfff33bfffbbffff3fffff33bg16/3bfffbfffffffff7fb2g22/332g16/bafffb30fff5fc",
  "fff9b2fffff8g15/776fff9b1fff9bg10/93ffff5f4g15/b3ffff7f4fffbfafff9f8g10/eff7fb0ff5g15/",
  "affffa6fff988fffb0ff5f9f9fffffffff92ffdfffffff929f5f99g10/958ffffd5fffffffffbf1f5ff3ff",
  "ffffefdfffffff9f0f7g14/a3g16/affffff7g10/a7fffffag10/bffffff3ffffb2ffffbg12/eg16/bg12/",
  "6ffffabffffe2g10/efffff66g16/aeffff2affff6affff22fffffag16/62g22/7afffff6g16/7ffffffef",
  "fff22ffffebg13/7fefeg21/9f4f7fffdf7f8f4fffdfcfffffffffafffff2fefff4f6f7feg11/5fdfffff5",
  "fffffffff3f5fffbfffffefcfffffffffdfdf7g33/efffffefffdfffffcfcfffdfefffffffffefffffefef",
  "ffcfefffdfffffdg25/dfffffffffdfdfffffffffcfcg13/5ff73g16/dfffff7fffffd9fdff51f5g14/5ff",
  "ffff7ffff73g16/5dffff57g10/71f5ff7ffffff7f5g26/6ef7g20/b3f7fffffffa32f7g13/22ffff262ff",
  "f223f7fabffffafffffabbfff66eg10/2bf7fffffff6f6f7fa66fffbfbg16/7bg16/bbfffd33ffff3bffff",
  "33fffdfbg16/7ffffdbbfffdbffffdffffffbffffdf7g10/77ffff3ffffdf7fffdbbg22/bbg17/effff3g1",
  "1/33g16/7ffffff3ffff36ffffbg11/3bfffffeg10/3bg34/efffff22g16/aefffb26fffaaafffa22fffbf",
  "afffffffffbbffff76ffff22af7fabg16/666fffffffff22bf7fbbffffff6f7fe22f7fe66g10/dffff3f7g",
  "17/efffb04fff3fdfffbf6fffffcfffffffff20g10/aacfffa9ffff6fffff69cfffeccfffffffffa8dffff",
  "7ffff6f6fffa8cfffa66g154/dg24/bfff98dfffffffffd85g15/3affffbf3ffffedfffffffff9fffff1f9",
  "fff5c5g16/bffff7f7ffffa1fff9eg11/effffbfbg17/afffbbafffaeafffabafffffcfffffffff8affffb",
  "fbfffaf9fffffffff8fffffcfcfffeecfffffffffaadffffbffffcfdfffffffffaeag15/bfeg39/dfdg15/",
  "bfffffffcfffdfffff9fffffbfefffdfcfffffffffbfdg15/9fcfffffcg35/bfff911ffff1bffff9ffffdf",
  "dfffffffff99ffdf7f7fff539fdfffffff5fffdf119f5f755g10/11f5fbbffffff5g25/5fffff5g21/3f5f",
  "ff8g29/efffff4g19/5fff6g23/6f7fff3fffff4f7g11/df7f7fdg14/dg10/ddffdfffffffdfdfffffffff",
  "57ffdf777fffffffffddffff5ffffff5dfdfdddg10/55f5ff7ffffff5f5ff75f7fdf5f7ffffffffcffdf7f",
  "6fdg14/eeg15/d57f7fdg17/7f7g15/5g11/5f6g16/7ffffdfefdfd46fffd7ffff"]

/-- Packed bitset 6 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask6 : Nat := sunMask% [
  "g14/eg41/eg15/6g59/efffffffeg10/dg77/dg30/9g11/dffffdffffff2g13/dfffefdg27/effffdffffd",
  "fefffffffffdg31/ef5g17/dg67/cg13/eg15/eg25/bg29/dg11/bg13/5g32/5df5fffff5g63/1g17/9f5f",
  "ff3f7g14/dffdg26/5ffffcg23/6fffffdfffdg14/7ffdg13/7fff5fffffff7fff7ffffffff7ff7g17/dg2",
  "5/4fcfdfffffffdfcg23/efdg31/efdfdfffffff5f4f5fcfff5fff6g13/dffdffdg31/9dg16/bg18/dffff",
  "ffffdf9dffdg15/dg15/9fdfdg17/5fffbg70/dffffffffdf7fff7g17/5g15/bffff77g17/bg41/bg15/3f",
  "ffffbfbfffbg11/3fbg33/bg25/eg27/5fcfffbfffffff8g15/7fffff9fbg15/97g28/7fffffbfafffffag",
  "13/7fffffdg25/ddfffff5ff5fbfbfffffffff9g11/bfbfff9dg11/5ag15/bfffdfffffffffefdffffffff",
  "f6f7g15/bg41/ag41/eg29/efffffbfffff6g157/7g43/dfcg15/efffffcfefffeg43/cg13/7g155/5g38/",
  "dff5g27/bg35/5g13/5g61/eg17/efffffefffffefffffeg11/eg35/eg65/dg25/bfffdg31/7g15/dfbg23",
  "/bg101/bg178/dg34/7g13/eg27/edg10/6deg27/7f6fffedefffff6g154/dg41/dg16/bfffffbg23/3g29",
  "/7f7fffff1g23/bg27/efefffbfffffffcfffffffffbfffffbfffffffbg15/cfeg15/efdg11/dg11/ag17/",
  "eg41/dg15/bfffffffeg33/bg17/bfcfffffeg46/7g28/7g23/77g18/7f7fffffffff7g25/dfffffdg27/c",
  "g35/eg19/5g27/6f7fff3fffff6f7g43/ddg10/dfdfffffffffdfffff7g11/ddg11/5g30/5f7ff77f7fff7",
  "f7g15/efdg32/7g22/7g53/dfefdff56ffff7ffff"]

/-- Packed bitset 7 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask7 : Nat := sunMask% [
  "g12/eg77/eg41/efffffbg12/cg29/cfffffbg41/9g29/bg17/8g20/5fffffdg19/ddffdffffffffdg16/7",
  "g33/5g50/cffffabg17/dg10/aag10/bg12/bg22/eg48/eg14/5ffbg26/dff3ff5fffff5g62/bff7g14/1f",
  "f5ff7ff7ffffffffefffffdffdg26/6fffffeg22/6effffd6ff5ffdffffefffffffff5g13/7fff7g20/7ff",
  "7g13/efffdg23/df4fff5fffffffdg11/6g15/5fffffffdg23/eg17/cfff5fffff7g11/5ffdffdg14/bfff",
  "fdfffdfffffff97ff5g13/3g23/bfffffbfffdg13/7fff7g13/9g21/5g20/dg46/7ffffffdg14/7g17/7g2",
  "0/7g16/bg59/3g11/bfffffbfffff3g83/bfffff5fffff9g23/7fffff9fffff9g11/bg23/bg11/bg168/eg",
  "17/ag17/ag17/bg11/bfffffbg29/bg17/efffffeg158/7feg23/9fffffffff7fffffffdg11/afffff6fff",
  "ff4fff7feg11/7g17/3fffffbg21/7g176/dg17/7g17/7g11/7g419/7g227/dg28/bcffff3fffffbg17/aa",
  "g10/abffffa9g10/7g41/beg155/dg28/beg11/ag16/3affffbffffffeg16/3g36/affffbg233/dfffffdg",
  "41/dg47/ddfffff7g28/7fffff57g10/dfffdg59/5g29/dg59/5g41/7g11/dg31/dfffdfffffffdg11/77f",
  "fff77g10/ddg14/dg32/7ff7fffff7ffffffffcg23/eg16/d5g82/d4fffff7ffff"]

/-- Packed bitset 8 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask8 : Nat := sunMask% [
  "ffffff40ffd448ff924fffdf60ff9088ffdff0ff900ffff0ffffff14ff9088ffb862ffbf0fffb0g18/00ff",
  "90ffffff2effbf44ffdc0fff9affffffc0ff9002ff9f0afff0ccffdc4cff548aff9fffffff9fff9f90ff90",
  "00ff14ffffff11ff9100fff026ff3f11ff3913ff1101ff1fffffff23ff32ffffffafffbf31ff190fff5ag1",
  "2/0fff106ffff44dff554fff544dff5f4dff54ffffffddffd4edff56fdffd4ffffff4dff746fff7fffff75",
  "4fff544dfff6ffffff4dff54ffffff7fff7f4dff5c4fff5cffffff4dff544fff54ffffffccffde8cff9e8c",
  "ff9fcfff9efeff9ffdffff8cffbf8cff9e9cff9e8cffbeaeffff8fffbefffffffcff9effffffccff9effff",
  "ffafffbf8cffde8fff9effffff8cff9ecdff9eccfffcffffffcaff1280ff1fc0ff11a0ff1f90ff9880ff1f",
  "81ff1090ff90b5ffb3a6ff3f82ff319fff19f0ff1fffffff80ff10ffffffaaff3f80ff3c8fff18fffffff0",
  "ff11c8ff1000fff050ff70ddff5444ff5f4cff54ffffff98ff9002ff12f8ff1010ff9020ff3022ff3fffff",
  "ff02ff10f4ff54ffffff88ff10ffffff2aff3f00ff198fff98ffffff02ff1884ff104ffffc4fff544fff54",
  "4fff5fcffff66fff7fdfffd44fff54g11/44ffff4g16/547fff54ffffff4fff54ffffff7fff7fcfffdf4ff",
  "f5cffffff4fff56cfff5403fff04fff504dff5400ff1f48ff1020ff5f90ff91ffffff02ff1031ff9122fff",
  "32fff7f11ff3f22fff2g12/22ffbaffffffaaffff16ff182fff18ffffff00fff008ff1845fff2c5ff502ff",
  "f3205ff5fffffff05ff1ffdff9825fff005ff9495ff9115ff30ffffff05fff007ffff05ff30ffffff05ff1",
  "0ffffff2fff3f15ff380ffff8ffffffadff9805ff1220ffff6ffff439fff1f4ffff66fff43affffb1fff6a",
  "8fff820fff0f0ffff21fff1a3ffff32fff066fff420g10/32fff2ffffff2affffa8fff83ffff8ffffff22f",
  "ff0ffffff5ffff45fff545fff54ffff5f5fff5c5fff5fffffd4ffffffdfffdc7ffff45ffff47fff7f5fff7",
  "45fff545ffff4ffffffdfff54g12/5fff5c5fff5dffffff7fff76dffffc88fff8eafffa88ff9a88ffdfc9f",
  "f98f8ff9fdcfffc88ffd988ff9c98ff988afff9aaffbf88ffb8caff9888ff98ffffffccfffcffffffaafff",
  "f8cff99g12/8eff98a8ff98f0fff1f4fff1fcff11f0ff9ff8ff11f0ff1ff5ffd7fffffff1ff11f8ff91fff",
  "f31f3ff3ff2ff73f2fff1faff99fffffff8ff99fffffffaff7ff0ff59g13/4ff55f0ff11fcfffdf0ff5ffc",
  "ff91f0ff1ff5ff55f8ff1ff0ff91f0ff11f2fff1f2ffb3f0ff3ff6ff7ff3ff39f2ff11f8fff1fffffff2ff",
  "33g13/0ff19ffff19fffffff4ff55faff99f0fff071ff712aff3b2fff3f60ff71f0ffbfb0ffb020ff3421f",
  "f70b8ffb820ff3fafff3f22ff3a22ff3820ff30ffffff22fff2ffffff2aff3f20ffb82fffbaffffff60ff3",
  "064ff740ffff04ffff02ffff20fffff6ffff21fffffbffffc0ffff00ffff01ffff00ffff02fffff0ffff00",
  "ffff80ffff0ffffff8ffff0g12/0ffff90ffff8ffffff1ffff08ffffaf0fff0c2g16/c0fff082fffff2fff",
  "2f0fff080fff090fff08ffff1a6ffff80fff086fff880fff0ffffffe4fff4ffffffaaffff80fff88ffff8f",
  "fffff80fff080fff06cfff450ff505cff5400ff3f62ff3201ff5ff0ff9088ff9800ff14ffffff00ff3022f",
  "f3f02fff40aff1f80ff10ffffff8aff98ffffffaaff3f00ff1f0fff18ffffff20ff1089ff992bfff273fff",
  "32affb222ffbf73ffb722ffbfbaffba63ffb232ffb636ffb222ffbfbfffbf33ffb3aaffba22ffb2ffffffa",
  "affbag12/66fffeffffbaffffff22fff226ffb224fff1ecffd92effb324ffdfecffdf24ff9fbfff9124ff9",
  "124ff9174ffd724ffbf66ffff34ffb13fffd9g24/2effbf24ff992fff99g18/22ffffc2ff500aff10f6ff7",
  "f4aff10f2ff3ff3ff9202ff1002ff1413ff998affb8aaffbf46ff7426ff5043ff10ffffff06ff10ffffff2",
  "aff3f02ff188fff58fffffff2ff3e46ff5404fff454fff45dfffff4ffff44fff42fffff94ffff04fff41ff",
  "ff5f6fff404fff4ffffff15fff506fff48cfffcffffff04fff4ffffff6eg15/cffffff04fff404fff588ff",
  "f9ffffff88ff9888ff9fceff9888ff9f98ff9989ff9888ff989dff9988ffb8aaffbf88ffba8aff98aefffe",
  "ffffff8affbfffffffaaffbf8ffff88fff99ffffff88ff9888ff9922fff340ff710afff111ff3f40fff140",
  "ff3f98ffb922ff3322ff33ffffff00ff3122ff3f00ff318effb900ff31ffffff6fff33ffffff2aff3f44ff",
  "7d0fff39fffffff4ff7506ff3180fff8e0ff598aff1880ff1fc0ff1889ff1f99fff9a0fff881ff1890ff9f",
  "90ff38a2ff3f82ff388fff18f0ff18ffffff84ff1cg12/90ff1a8fff1affffffcfff5c80ff1880fff044ff",
  "5408ff1080ff1f40ff1811ff1g13/00ff1890ff9020ff3022ff3f01ff3002ff3055fff5ffffff22ff32fff",
  "fff2aff3faaffba1fff19g12/02ff10f0fff1d1ff51ffffff0fff1ff2ff3202ff5fd0ff9f00fff0fffffff",
  "8ff9900ffb233ff3f20ff7f02ff90g12/00ff18ffffffeaffbf00ff789fff98ffffff00ff10fffffff8fff",
  "8fcff5ffcff10f8ff1ffaff10fffffff8ff91f8fff8f8fff0f8ff90f8ff30fffffff8ffbg20/8ff10fffff",
  "ffaff3ff8ff1fffff5cfffffffcfff0f8ff1017fff15fff715dff111fff1f5fff115fff1ff5ff911dff91f",
  "7ff33d5ffb115ffb137ff3f37ff33ffffff95ff11fffffff7ff33ffffff3fff3f95ff391fff19ffffff17f",
  "f1915ff1148fff040ff504fff1044ff1f40ff9062ff3fd1ff9140ff1441ff10f8ff9140ff30fffffff0ff3",
  "042ff1f40ff12g18/6aff3fc9fff8dfff5cffffff40fff844fff4"]

/-- Packed bitset 9 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask9 : Nat := sunMask% [
  "ffffff40ffd008ff904fffdf40ff9088ff9ff0ff900ffff0ffffff10ff9088ffb822ffbf0fffb0g18/00ff",
  "90ffffff2affbf44ffdc0fff98ffffff00ff9000ff9f00fff0ccffdc4cff5488ff9fffffff8fff9f90ff90",
  "00ff10ffffff11ff9100fff022ff3f11ff3113ff1100ff1fffffff22ff32ffffffafffbf11ff190fff18g1",
  "2/0fff104ffff44dff544fff544dff5f4dff54ffffffddffd44dff54fdff54ffffff4dff746fff7ffdff75",
  "4fff544dfff4ffffff4dff54ffffff6fff7f4dff5c4fff5cffffff4dff544fff54ffffffccffde8cff9e8c",
  "ff9fcfff9efcff9ffdffff8cff9f8cff9e9cff9e8cffbeaeffff8fffbefffffffcff9effffff8cff9effff",
  "ffafffbf8cff9e8fff9effffff8cff9e8cff9eccfffcffffff88ff1080ff1fc0ff1080ff1f90ff9080ff1f",
  "80ff1090ff9091ff31a2ff3f80ff319fff11f0ff1fffffff80ff10ffffffaaff3f80ff188fff18fffffff0",
  "ff1180ff1000fff040ff504cff5444ff5f44ff54ffffff90ff9000ff10f0ff1010ff9000ff3022ff3fffff",
  "ff02ff10f4ff54ffffff00ff10ffffff2aff3f00ff198fff98ffffff00ff1000ff104ffff44fff544fff54",
  "4fff5f4ffff46fff7fdfffd44fff54g10/d44fff74g16/544fff54ffffff4fff54ffffff7fff7fcfffdf4f",
  "ff5cffffff4fff544fff5400fff04fff504cff5400ff1f40ff1000ff1f90ff90ffffff00ff1011ff9122ff",
  "f32fff3f11ff3f22fff2g12/22ff32ffffff2affff00ff180fff18ffffff00fff000ff1005fff045ff502f",
  "ff3205ff1fffffff05ff1ffdff9805fff005ff1015ff9105ff30ffffff05fff007ffff05ff10ffffff05ff",
  "10ffffff2fff3f05ff180ffff8ffffff8dff9805ff1020ffff6ffff439fff1f0ffff64fff422ffffb0fff0",
  "a8fff820fff0f0ffff20fff122ffff20fff066fff420g10/22fff2ffffff2affffa8fff82ffff8ffffff20",
  "fff0ffffff5ffff45fff545fff54ffff5f5fff545fff5fffffd4ffffffdfffdc5ffff45ffff47fff7f5fff",
  "745fff545ffff4ffffff5fff54g12/5fff5c5fff5dffffff7fff76dfffdc88fff8eafffa88ff9888ff9fc8",
  "ff98f8ff9fdcfffc88ff9888ff9898ff9888fff9aaffbf88ffb88aff9888ff98ffffffccffdcffffffaaff",
  "ff88ff99g12/88ff9888ff98f0fff1f0fff1f8ff11f0ff1ff0ff11f0ff1ff4ffd5fffffff1ff11f0ff91ff",
  "ff31f3ff3ff2ff33f2fff1f8ff99fffffff8ff99fffffffaff3ff0ff19g13/4ff55f0ff11f8fff9f0ff5ff",
  "8ff11f0ff1ff4ff55f0ff1ff0ff91f0ff11f0fff1f2ffb3f0ff3ff6ff7ff0ff31f2ff11f0fff1fffffff2f",
  "f33g13/0ff19ffff19fffffff4ff55f8ff99f0fff071ff712aff322fff3f60ff30f0ff3fb0ffb020ff3020",
  "ff30b8ffb820ff3f2fff3f22ff3222ff3020ff30ffffff22fff2ffffff2aff3f20ff382fff38ffffff20ff",
  "3064ff740ffff04ffff02ffff20fffff6ffff20fffff9ffff80ffff00ffff01ffff00ffff02fffff0ffff0",
  "0ffff00ffff0ffffff0ffff0g12/0ffff90ffff8ffffff0ffff08ffff8f0fff0c0g16/c0fff080ffffb2ff",
  "f2f0fff080fff090fff08ffff1a2ffff80fff082fff080fff0ffffffc4fff4ffffffaaffff80fff88ffff8",
  "ffffff80fff080fff044fff440ff504cff5400ff1f62ff3200ff1ff0ff9088ff9800ff10ffffff00ff3022",
  "ff3f00fff002ff1f00ff10ffffff88ff98ffffff2aff3f00ff1f0fff18ffffff00ff1088ff9922fff273ff",
  "f32affb222ffbf73ffb322ffbfbaffba22ffb222ffb232ffb222ffbf2fffbf33ffb3aaffba22ffb2ffffff",
  "aaffbag12/66fffeffffbaffffff22fff222ffb224fff1ecffd92effb324ff9fecffdf24ff9fbfff9124ff",
  "9124ff9174ffd524ffbf66ffff24ffb12fff91g24/2effbf24ff992fff99g18/02ffff42ff500aff10f6ff",
  "7f42ff10f2ff3ff2ff9002ff1002ff1013ff918affb8aaffbf46ff7402ff1002ff10ffffff02ff10ffffff",
  "2aff3f02ff180fff18fffffff2ff3246ff5404fff444fff45dfffff4ffff44fff42fffff94ffff04fff41f",
  "fff5f4fff404fff4ffffff15fff506fff48cfffcffffff04fff4ffffff6eg15/cffffff04fff404fff588f",
  "ff8ffffff88ff9888ff9fc8ff9888ff9f98ff9888ff9888ff9899ff9988ffb8aaffbf88ffb88aff98aafff",
  "affffff88ff9fffffffaaffbf8ffff88fff99ffffff88ff9888ff9922fff340ff7108fff111ff3f40fff10",
  "0ff3f98ffb922ff3322ff33ffffff00ff3122ff3f00ff318affb900ff31ffffff2fff33ffffff2aff3f44f",
  "f7d0fff39fffffff4ff7500ff3180fff8c0ff5888ff1880ff1fc0ff1880ff1f91fff980fff880ff1890ff9",
  "f80ff38a2ff3f80ff388fff18f0ff18ffffff80ff18g12/80ff188fff18ffffffcfff5c80ff1800fff044f",
  "f5408ff1000ff1f40ff1011ff1g13/00ff1010ff9000ff3022ff3f00ff3002ff1055fff5ffffff22ff32ff",
  "ffff2aff3faaffba1fff19g12/00ff10f0fff051ff51ffffff0fff1ff0ff1000ff1f90ff9f00fff0ffffff",
  "f8ff9900ff3033ff3f00ff3f02ff10g12/00ff10ffffffaaffbf00ff188fff98ffffff00ff10fffffff8ff",
  "f8f8ff5ff8ff10f8ff1ff8ff10fffffff8ff90f8fff8f8fff0f8ff90f8ff30fffffff8ffbg20/8ff10ffff",
  "fffaff3ff8ff1fffff5cfffffff8fff0f8ff1015fff15fff511dff111fff1f5fff111fff1ff5ff9115ff11",
  "f7ff3315ff9115ff3137ff3f37ff33ffffff15ff11fffffff7ff33ffffff3fff3f15ff191fff19ffffff15",
  "ff1115ff1140fff040ff504fff1040ff1f40ff1062ff3fd1ff9140ff1040ff10f0ff9140ff30fffffff0ff",
  "3042ff1f40ff10g18/6aff3fc8fff84fff5cffffff40fff044fff4"]

/-- Packed bitset 10 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask10 : Nat := sunMask% [
  "g12/6ffff6g11/1eg10/02g16/dffffff6g10/3g18/3g35/effff23g16/eg25/2fff2f2fff4fffffff9fff",
  "9f1fffff7fffff7fffbfffffff1g29/9fff9fffffbg17/0fffff55dffdf5fff5ffffffffdg10/dfffd4fff",
  "ff6fdffd4fffffffdff7f7g16/eg16/5g13/dfffdc7ffffeg12/7fff77ffffffccfffecffffeg10/dffeg1",
  "0/8effffccfffefcfffefcffffeefffffffffeg36/ccffdeaffffeg12/cffffeddg11/bff77fffffff1ff5",
  "1ffffff93ffd993ff5f9fff51fffffff5g11/7fff3fffffff1ff7g25/99ff7dfffffbfffffff1ff53dfff5",
  "555fff754ff76fdff57fffffffdff55g10/d5f6ff56fdffdcfffffff4ff7f66g10/46ff54fcff7g11/5g13",
  "/5dff5deffffefffffffefffec7ff547g11/4fff54g12/efffffdfffd44fff56g11/cg22/547fff7g11/5g",
  "13/cfffdg13/4fff56cfff54ffffffdfff535dff55fffffff9ffd1ffffffd3ffdfffffff97ff51b9fff9fb",
  "ffff7g11/b3fff3g12/3g17/5fff5dg12/1ffff31ffff97ffffbf5ff5b7fff7g23/d9g13/dfff9fdg11/7f",
  "ffb7fffff75ff7g11/5g17/797ffffbg11/b77ff5b33ffff6ffffe3bfff7g11/7ffffffb3fff6g13/bffff",
  "f3g11/6fff2eefffe22g10/3g17/aafffa3ffffaffffff22fff2ffffff5ffffd5ffff7dfff54g10/5ddg17",
  "/dffffcfffffdg18/5fff545g15/5g13/dffffc7g11/7fff76dfffff99fffbeafffe8fffdefffffff9ffd9",
  "fffffffefffe9afff988ffdc98fff8faffffeag10/caffd888g28/9fffdbg18/efffdcfffff5f5fff7fcff",
  "f5fffffffbfff3fefffff7ffd7fffffff1ffd9f8fffbfffffffbfffff7fff3f2fff1fag14/dg14/bfffbg1",
  "6/d7f6ffd1g17/7fffffff7fff7fffffff3fff3fffffff3fffbfbfffbf7fffff7fffff7fffbf3fff3fbg39",
  "/bfffffff7fffffffffbg11/beg16/9ffffffbffff8affffeeffff8fffffcffffffeg10/aaffffdeg29/af",
  "fffcag22/dfffff9dffffag17/bdfffffbffffe8ffff8ffffff9ffff8g17/a8ffff8g12/bg17/9ffff9aff",
  "ffbffffff9ffffa8ffffaf5fff1c6g17/dfff1cefffff6fff2fefffae6fff4ddfff9ffffffe6fffffffff2",
  "e6fff8g30/ccfff8effffafffffff5fff3cefff07ffff556fff2feff54g10/7bcffffff6ffd0ffffff86ff",
  "56g12/66fffff6fff60eff5f86ff7fffffffbfffdg13/0eff5ffffffaffffff26fff2affff9bbfff3f3fff",
  "3aafff7fffffff3fff7efffffbafffafffffffafff6fefffef2g15/3eafffaa2g10/bg18/efffefffffaff",
  "ffffbafffaeefffaf7fff3fefffbfefff7g23/3f6fff3fffff3fefffff6fffff7fffff7fff7g37/efffbg1",
  "68/35fff5f4fff6g13/dfffdefffffb6ffffaffff4bffff7fefffcf6g16/27fff5acg10/7g28/eg12/26ff",
  "f799fff9ffffff88ffdeg10/d9eeffff9bfff98bffd888ffda9dg10/eafffffefffa8afff8eeg10/bg17/8",
  "ffff8affffbffffffaafffa8efff93bfff369fff32afff7fffffff9fff9dfffff9afff92afff3aafff3fff",
  "ffff9ffff6afffffffff3fefff908g10/7g18/cfffdfffffbfffffffcfff70efff1f7fffdefffffdffffdf",
  "ffffff7fffdcg11/e7fffee7fffedffffff7ffffe7fffff7fffecffffcg30/dffffeeffffeffffffcffffe",
  "c7fffcfffffbcffffecffffeg30/cffff9fffffcffffffeg11/cffffcdg29/effffefffffbg12/cffffff5",
  "fff9g19/7ff7bdfffffd7ffff17fff9fffffffdfffdf5g11/7ffff57ffddg12/3fff7g14/dff79bffffbg2",
  "3/9ffff5g17/d9g10/d1fffffcfffff1fffffbg40/5g17/5g18/2ffff5c77fff75fff775fff55g10/55dff",
  "ffff7ffd5dfffd5ffffffddfffdf5ffff77fffff7fff7ffffffd5ff7g11/7g14/dff7d7g11/77ff7ffffff",
  "f5dfff544ff564fff54g11/5eeg16/c5ff76fdfffdf5ff7ffffffff7fff76fffff66ff7g36/effffff4fff",
  "fe46fff4"]

/-- Packed bitset 11 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask11 : Nat := sunMask% [
  "g12/eg29/2g23/6g29/3g35/efffff3g42/efffffbg17/bg53/bg38/dfffffdg19/dg12/dg16/7g33/5g19",
  "/7g30/cg47/cfffffefffffeg47/eg41/bg26/dff3ff5fffff5ffffffff7g11/7g11/9g29/bff7g14/1ff5",
  "fffff7ffffffffeff7ffdffdg26/6g17/eg16/d6ff5ffcg14/5g13/7fff7feg18/7ff7g13/efffdg19/dff",
  "fdf4fff5g35/5g17/5g13/eg17/cfff5fffff7g11/5ffdffdg19/dfffdfffffff97ff5fb9fffffbffff7g1",
  "1/bg17/bg17/7fff7g13/9g21/5g67/7ffffffdg14/5g17/7g19/77ff7g37/bg24/bg11/eg10/eg11/3g17",
  "/eaffff7g11/aag58/dg29/dfffffdg35/7g174/dfffffcg17/effffffffdffffffff1ffdff9g11/bfffff",
  "7g11/ag14/dg14/bg20/dff6g160/eg23/bfffffbfffffeg17/eg11/afffffeg29/bfffffag174/eg23/eg",
  "11/efffff6fffffdg11/6g11/6g53/5fffffeg335/7g17/7fffff7g227/cg29/effffafffffbffffffeg22",
  "/afffffacg10/7g41/beg155/dg28/beg10/eag16/6ag11/effffaag10/7g36/cffff3eg232/dg95/dffff",
  "f17g34/57g16/3g23/bg33/5g29/dg59/5g41/7g11/7g29/dfdfffdfffffffddg10/77fffff7g10/ddg14/",
  "7g32/7ff7g55/d5fffffdfffff7ff7g67/dfffff77ffff"]

/-- Packed bitset 12 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask12 : Nat := sunMask% [
  "g17/6g11/7g11/87g23/7g29/7g88/bfbg11/9g21/bg41/bg31/dffdfffff5g19/dffffdfffffeg16/7f7g",
  "33/5g18/eg31/cfffeg31/efffffefffefcg11/efffffffffeg41/eg37/bff77fffffff5ff51g11/9f3ff5",
  "fffff7bg19/7fff3g40/7g14/1ff73g12/76ff7ffffff7g25/6ff77g16/7f7g11/76fffffeg14/7g13/7ff",
  "f7g42/4g22/dcffff56g34/5g17/5g31/5fff57g12/dfff7ffdff5ffffffffdffdfffffffdfffdffffffff",
  "7ff7ff9g23/3g34/7fff7g13/5g21/5bffff7g56/7fffb7ffffff7g14/7g17/7bg17/bg17/eg17/7g11/eg",
  "13/bg21/bg55/3g27/5g10/5g24/eg24/7fff5g17/5g50/bg35/bfffffbfffffbg11/bg11/bfffffbg87/3",
  "g10/dffffffff3fffbfbg11/bfffff7fff3g22/dg198/bg17/bg11/9fffffeg29/ag41/eg174/d6g17/dg1",
  "5/afefffaf6fffefdg21/2feg39/bg13/5fff3g12/5ffffafeff7g11/7bg10/d9fffffffefffeg12/76fff",
  "ffefffe5fff5ff6g14/dg17/7g13/77g17/3fffbfbfff7g11/7g11/ag11/efeg21/3fefffffeg33/eg13/b",
  "fffbg19/eg27/bfefff3fffffbfeg21/7g41/bg175/cg17/dfffdg17/4fffffffeg22/7ffffffeg10/7g19",
  "7/79fffbg13/dfff9g11/97bfffbg18/7bfffffffffbg18/7g36/dg27/dg25/7fffefffffeg13/7fffff7g",
  "87/eg101/eg49/7ff7bffffffdfffff5ffff9fffffffdg22/dg39/7bg34/5g17/d9g10/d9fffffcfffffbg",
  "46/7g17/7g18/3g12/5g21/d5g10/dddfffddfffffffdg10/77fffff7fff7fffffff7g46/77g16/ddfffff",
  "fffddg11/dg25/dg76/dg11/"]

/-- Packed bitset 13 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask13 : Nat := sunMask% [
  "ffffff66fffefcfff6fffffff5fff5g12/6g23/62g28/7ffff5g35/972g10/cfffdcfcffdcg24/eaffbg23",
  "/bffdffb9dbff9fffffbg29/bbg23/afffffffdffddffff547dff5fefff76g12/eg10/eg10/7f7fff7ffff",
  "ffd6fff5feg15/55g36/7g12/cfffeffffdffdffdfffffdeg13/efffffefffeg23/eg65/efdg11/afffafd",
  "ffdfffffd9g16/dffbfffag23/9g22/ddg31/bfffbfffffc7bfffb7eff7effff767fff7g20/eff7ffbfffa",
  "g10/7f6ag10/6aff7ffffff7g10/7g17/7g19/eefff25fffffffff5cffff747fff5fcg17/cfff5g35/5fff",
  "fff6ffffff7fff57g34/dffffff4ffffffdfff7ffdff5ff3ff3fddg23/7ff3g20/dffbff3g38/7g14/bfff",
  "fdbg14/5dfffffff5ff5g50/5fffd77fffffffff7g10/75g16/7g14/dffdf7ffff773ffff6g22/4g19/3ff",
  "fag12/eg12/effffeg48/bg10/5g16/5ffff5fdfff5g25/7g11/7fff7ffffffd5fff5ffffff7g10/55g36/",
  "dg10/bg10/bfffffffefffbag12/eaffffeaffbeg12/eaffbffffffffaffbfeffffag28/bbg18/effffef7",
  "fffff7fffdfefff5fbff9ffeff91g19/3ffbbg13/bffbff6fffbg10/bbg10/dg18/bg23/5g145/bfffffdf",
  "ffdfaffbfffffbffffffbg13/afffffbg14/bfffffbffeffbafaffbfffffbg29/bbg23/dg145/9ffffdeg1",
  "6/ccfffcg13/affffeafffeg12/effffffcfffceeg53/9fffdcafffc7dffff5fff5cfcff74f1ffffe6ff3a",
  "g22/beg12/66ffbffefffe4fff1fefffbeg10/ddg16/3g14/dff9ffbfff9fbg11/bfff7g10/b7g18/7fffb",
  "eg16/bff7ffbbeaffbfeffff6g43/bffff76fffffffffbfffffffeffbbfdffdffcffdg14/eff9fffffbbg1",
  "3/efffffdfff9ffffdg36/bg37/bfffbg11/cg13/bfffffffffeg23/cg11/ag29/bg13/bg11/dfffff4fff",
  "dfffffff5fffff6fff4g13/6g29/5fffdf7fffffffffeg11/5g37/efff5d9fffbfffffff8ffdafbff9fcef",
  "fd8g12/cfff9fefffbag12/eaffbffcffbaeag39/bg13/bffbbfafff97bfffb75fffdfbfff9fffffff5fff",
  "9g12/73g22/73fffffffff9g18/7g36/dfffdfffffdf5ffffedff5dffffdcf5ff7fedffdcg12/e7ffffe7f",
  "f7eg10/7fe7ff7ff7fffcdfff5g17/7dg30/dffffdf7ffffdffffbcfff5efffff0ffffffcfff58g36/6fff",
  "3fffffbd4g10/7ffffff7fff77g16/bbg18/4g10/bg12/7fff1ff7ffbbg12/5g21/bfffffbffdffffdfffd",
  "g35/7bg12/ddff99fffffffdfffbfcff5ffcffdafdffdffeffd8g19/efffbg19/eg26/75g16/7g18/bfeff",
  "f477fffb5ffffdg10/9fdfff91g12/dfff9ff7fffbg10/bf77fffff7fffbg11/3g11/7g16/bbg12/dfff9f",
  "ffffffddffffccfffcffffdcfdffdfcfffdcg43/dffffceffdfeffffeg42/dffffdcefffd"]

/-- Packed bitset 14 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask14 : Nat := sunMask% [
  "g13/efff6fffffffdfff5g12/7g23/7bg28/7g41/7eg10/dfffddg31/bffbg29/bbg10/bg29/bbg23/bg16",
  "/dg11/77g34/7f7g11/7fff7g17/5g37/7g12/cfffeg31/efffffeg93/eg13/afffag11/9g103/bfffbfff",
  "ffcfffffffeff7efffff7g25/eg20/7f7eg10/7eg20/7g17/7g24/6g10/7dffff74g28/7g35/5g17/5g35/",
  "dffffff4ffffffdfff7ffdff5g35/3g26/bg38/7g35/7g62/7ffff7g39/7g14/dg39/5g103/bg27/5g10/5",
  "g49/7fff5g17/5g37/dg21/bg11/bg14/bfffffbffbg17/bffffffffbffbg35/bg32/7fffdg16/91g19/3f",
  "fbg14/bffbff7fffbg10/bg11/dg198/dffffbg12/bg34/bfffffbfffffbaffffbg35/bbg23/dg150/deg1",
  "7/dg17/afffffag23/efffefeg53/dffffdefffeffffff5ffffdfeff74g10/3bg22/bg14/efffffefffe5f",
  "ff1fffffbg11/dg17/7g24/9g13/bfff7g11/7g22/bg23/bbfeffbg50/bg23/effbg26/effbfffffbg14/e",
  "g227/6fffdg17/dg43/7fffff7g59/efffdg29/bg16/bfffffbg23/bbfbg39/bg13/bfffbg12/7ffffffbf",
  "ff9fffffffdfff9g12/7bg22/7bfffffffffbg55/dfffdg16/5fffffddg25/7g23/7fffff7ffffffffdg54",
  "/dg12/dfffdefffff8g10/dg47/bg41/bbg18/dg30/7ffbbg12/5g21/bfffffbfffffffdg39/7bg13/dfff",
  "9g13/cff5ffcffdag10/d9g19/eg23/eg26/7g36/bfefff4ffffff5ffffdg16/91g12/dfffbg17/bf77g50",
  "/bbg30/ddfffdffffddg10/ddg48/dfffdg49/dffffddfffff"]

/-- Packed bitset 15 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask15 : Nat := sunMask% [
  "g13/cfff6fffffff5fff5g12/7g23/7bg28/7g41/7bg47/affbg26/dffb9g10/bg29/bbg23/bg17/4fdff7",
  "fffff76g34/7f7fff7ffffffd7fff7g17/75g36/7g24/dfffffffffeg13/efffffeg111/afdfffffffff9g",
  "131/7g25/efffffbg14/7f7ag10/7fff7g17/7g17/7g24/3g16/74ffff7g23/7g35/7g17/77g41/dg16/7f",
  "ffff3g29/3g23/bg86/5ff7g50/7ffff7g39/7g186/5g10/7g48/d7g21/75g58/bg11/bg14/bfffffbffbg",
  "14/bffbg47/bg44/bfffffefff1g19/3g17/bfffff6fffbg223/affbfffffbffffffbg13/afffffbg14/bf",
  "ffffbffeffbag40/bbg23/dg169/dg17/afffffag23/dg59/dg23/cff74f1fffff7ff3bg22/bg20/efffe7",
  "fff7fffffbg12/dg16/7g14/dfffffbg21/7g11/7g43/7fffbg55/bg23/effbffffffffcg17/effbg20/ef",
  "ffffdg233/5fffff6fff4g13/eg57/7g71/bg16/bfffffbg14/bffbfffffbbg55/bfffbfbg21/dfffffffd",
  "fff9g12/73g22/73fffffffff9g55/dg29/7ff7g20/7g23/7ff7ff7g26/7g60/0g10/7bg40/3fffffbdg22",
  "/77g16/bbg42/7fff3fffffbbg12/7g21/bfffffbffdg44/7bg13/dfffbg19/cfffefdg29/eg23/eg26/75",
  "g41/5g161/cg11/cg114/"]

/-- Packed bitset 16 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask16 : Nat := sunMask% [
  "ff0bf95913ffcccf6fe8fbfffffff06c032448fb66ee77005a038fc8ab8059030ff803444cc7034f03ffff",
  "ff0ff803fa6c07g30/42480766eef700fffbf999fbffffff1fb9f3g12/2cf8f3ffffff005af3cf88fb80f8",
  "f340f8f31119f3464fff2148f31fbdf3080cffffffff100ff31f19ff1088f30418f38889ff222afb46ff4e",
  "ff5d5ffceccf5fed47fffffff46e47654ef666eef6445c46cfcceec45c6644fc46444cc6464c46f54c566f",
  "cc66fc4c46ffffff575f575f4c4e545cf6444f56ffffff6f6ee6f2fffffb9d9bffffff0facfbfffffff21c",
  "0ag18/afafaac67cfe82fc0a028c8aff0c0a034c0a0f8c0afa2c0effffff020f8a0f0c0a520cfa131f5b02",
  "0c0e222e3ad5ffdff91953fbbg16/99fdb3f19f355dd571119539f99fb91195311f9531319d3931f531159",
  "d39f99735d5dd7ffffff115f531f19d3111ff3f1195f5f1f57333b7354ff4eff7f77fdcdcf4fec47ffffff",
  "f65cf6644cf644cc5664dc46efffeec65cf64cfff6c44cc6564c46654c564fcc46cc4c46ffffffcccfce5f",
  "5d57544cf66f4c76ccccce66fe6e10ff1af91b13f88f9fffaa1bfffffffaafbe751bf746ce56001a13cfce",
  "fe82ff1204fa12ffffff46ce56014a1f0f8a12884e16ffffff128ff28f8f9a380af2220a52000a166e6efe",
  "fffffff9fb9bf8ca8fefea8bg13/ccafaefeefe8cda8aaffaaa88da9b88fa8a9fcf8fafcecaa9caaa8fce8",
  "a88ce8effffff88cf8acfcfeeffffffa8cfda8fcf9feeeeeeccffcfff1917faaaef8fb827fffffff119176",
  "44cffccccdf889c9fcffaaf88988f00f94700088722fe27115f170f8c07g12/000f170f086ff62af700884",
  "70a08a7666ee7ffff2aff3b3fffaaafafae23fffffffffb332f2af66fee773f3a2aafaababffb33ffffffa",
  "faaaa2f2e2f2f6a322faa2a2f2ee6ffffff2f2f626f2a227f6ef6afbaea2f2f262f2a2222ff2ffbfb3ffee",
  "eef2fea2g13/26aaff6eee7f23ba2fafaaffa2faaff2fb6f76eeef2aaf2f23ea3f2faa2f6efe6fffffff3f",
  "bfff2faa2f32aaff22aa6f22aa2fabaaaf88ff8bfb3b33ff999f8fa80ffffffff44c476628f344ef570038",
  "0f8f88abf1580300f8034008c3038c03115913fffffffc4c47ffffff000ff31f19139008f3000843ffffff",
  "222a2380ff8af91993f88f8f0fa883fffffff128a2355df3c5ccd6227aa28f8caf9199db00f88f31599303",
  "0cc2f148821f9993480e86ffffff0f0f832f2aaa18fffa8888da000886266aa2g144/33ff7bf91b33f8f8b",
  "f8fe8f3fffffff00a222c88f266ee76f018228fccab88182a00f822222fa2464c6625f8620f88320c0c26f",
  "fffff444f66ffffff1018ff000862000826222a22g144/27ff2fff1f13fc8fff0fbf03fffffff44f46662f",
  "f2f6ef760c1f02dfcffe8c9f8a04ff0f240f8a662f22ffffff0f8f032c8f06ffffff040f020f0f121f0ff2",
  "840f428c8fff26ffa244ff6efd5ff7fcdeefcffe67g13/55ff7cddfff445e76cffeeeffffff44fe77667ff",
  "6465f66455e664fdef64e5ee6ffffff44df66ff5e66545ef6445f674f5ef6667e66dfff1bff1917ffbbbfd",
  "fb917ffffffffb993ff39f3dfdd57fffb33dfddffdf1d13dff913df199fff3fb3df595bfffffffffd17fff",
  "fffdf1f9fff3b33fffdf7ffffffdf1d17fffbbbf2ff2af9bb9bf8aaafffbb13fffffff02a82f43af2fffff",
  "ff83b02ffeeeef07a02f0faf2ff2acaf66e6ef16a02fffffffa2e26fffffff0af0aff2f42f02af2f02a42f",
  "03afff22a2240ff0af91913f8888f0fa803fffffff008022408f244ccd6aabaafefceeea0180a00f80b100",
  "882020c02g13/80c06ffffff000f420f09021048f2000843000a06666ee600ff0ff9b99bffa88fffaf13ff",
  "ffffff28022468f255fddf223fa2cfa8aa89ba8a20f8028128860ffc82c9f88affffff082c06ffffff042f",
  "03ff2813ffffff232a62002807222a26g144/60ff2af999bbffffff6fec77fffffff00822263ef2ffffff6",
  "0182aafeaaaa0382220f822200aa6664f662148f32f8823280c26ffffff218f623ff9f33048f220086f321",
  "f26233a2202ff2ffbf913fe8b8f0ff907fffffff2ab222729f2c6cd5f223b228fc9aa831f1f3bf9171359d",
  "f220f020349121f99130a0d06ffffff020f020f09021209f233595f020907222f668fffbeffffffff8fbf8",
  "fa9ebffffffff99bbafbbfafffffeff9daadfddeeaff9faffffff8f89aeaf8daa8fe9ba9fd9bb8f8dbffff",
  "fff8f8faa8f89aa9f89fa8f89ea8f8fafefabaa45ff4efdfdd7ffffff4fec67ffffffff5d57756dfef5ec5",
  "6555c46cfcceed55f4645fcc65f4cc6474c4645fc46cfdcce5f5ec6ffffff555f574f4c46754cf7f54c466",
  "76ef7f7fe6602ff1afb1d1fffffff0fac13fffffff20c13361cf2fefc560f1c12af8cbab21c12ffffff820",
  "c92024d121ffd13ffffff1b1d17ffffff028f122f2e32f20fff022c52220c3f2faf3202ff0bff59fbf8c88",
  "f4fec47fffffff06f132448f3ccccdff05f03cfc8ab88d88b02f85f004883ffffff054c032fcc03f84cf7f",
  "ffffff04f07ff59f31048f311595b226a2f626a6355ff4efd7df7ffeccf7fee67fffffffd6c46f56cf655e",
  "c5e557df7ffeceed57c47dffffe557cc65f6c46556c475fef66g12/55ef465f6ff6556cf6ddecce556e667",
  "76e66"]

/-- Packed bitset 17 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask17 : Nat := sunMask% [
  "ff0bf95913fccccf0fe8f3fffffff048032448f366ee770058038fc8ab8058030ff803444cc7024f03ffff",
  "ff0fc803f84c07g30/004807666ef700fffbf999fbffffff1fb9f3g12/24f8f3ffffff0018f38f88fb80f8",
  "f300f8f31119f3464ff70148f31f99f3080cf7ffffff000ff31f19ff1008f30008f38888ff222af344ff4e",
  "fd5d57fccccf4fec47fffffff44c46644cf666ee76445c46cfcceec45c4644fc46444cc6464c46f54c464f",
  "cc46fc4c46ffffff555f574f4c46544cf6444f46ffffff666e66f2fffffb9d9bffffff0facfbfffffff20c",
  "0ag18/afaeaac65cfe02fc0a020c8aff0c0a034c0a0f8c0afa0c0effffff020f0a0f0c0a120cfa131d5b02",
  "0c0e222e2a55ff5ff91953fbbbg15/99fdb3519f355dd571119539f99fb91195311f9531119d3131d53115",
  "9531f99535d5d57ffffff111f531f1953111ff3f1195f1f1f57333b7344ff4eff7f77fccccf4fec47fffff",
  "ff44cf6644cf644cc56445c46cfcfeec45cf644fff6444cc6464c46454c464fcc464c4c46ffffffcccfce5",
  "f5d57544cf64f4c46ccccce666e6600ff1af91b13f88f9fffaa13fffffffaafba351bf344ce56001a12cfc",
  "efe80ff1200fa12ffffff464e56014a1f0f8a12080e16ffffff000ff28f8f9a100af2000a52000a16666e7",
  "6fffffff9db9bf8ca8f8fea8bg12/accafaeeeefe88da8a8fcaaa88da8a88fa8a8fcf8f8ace8a89ca8a8fc",
  "a8a88ce8effffff88cf8acfceceffffff88cfca8fcf8eeeeeeeccffcff91917faaaaf0fa807fffffff1191",
  "7644cf7ccccdf88988f8ff8af88988f00f80700088722fe27115f170f8807g12/000f070f0807322af7000",
  "847000807666e67ffff2aff3b3fffaaaf2faa23ffffffff3b332f2af26fee762f3a22afaaaabf3b33fffff",
  "fafaaaa2f2e2f2f6a222faa222f2e26ffffff2f2f222f2a227f6ef6afaaea2f2f262f2a2222ff2ffbbb3ff",
  "eeeef2faa2g13/26aaff66ee7f22ba2fafaaffa2ba2ff2fa2f66eeef22ae2f23ea2f2faa2f6eee6fffffff",
  "33bfff2faa2f32aaff22aa6f22aa2faaaaaf88ff8bfb3b33f9999f0fa80ffffffff44c472408f344cf5700",
  "180f8f88abf0180300f803000883020c03115913fffffffc4c47ffffff000ff31f19131008f3000843ffff",
  "ff222a2300ff8af91993f88f8f0fa883fffffff008823519f344ccd6223aa28f88af91199300f88f111993",
  "020c82f148821f9993080c86ffffff0f0f822f2aa210fff28888ca000886222aa2g144/33ff3bf91933f8f",
  "8af0fa8f3fffffff008222408f266ee76f018228f88aa80182200f822222fa2464c6601f8220f8822080c2",
  "6ffffff444f66ffffff1008ff000862000826222a22g144/26ff2ffd1f13fc8fff0faf03fffffff44f4624",
  "0ff266ef76041f02cfcfee8c9f8a04ff0f040f82262f22ffffff0f8f020c0f06ffffff040f020f0f021f0f",
  "f2040f428c8ffe26ff2244ff6efd5f77fcdeef4ffe67g12/755ff7ccdefe445e66cfdeeeffffff44fe6666",
  "7ee6465e66455e664fdef64c5e66ffffff445f66ff5e66545ef6445e664f5ef6667e66dfff1bff1913ffbb",
  "bfdfb913ffffffff1913ff19f3dfdd57dff913dfddffdf1913dff913df199fff3f33df5913ffffffdffd17",
  "ffffffdf1f1fff3b33df5df7ffffffdf1917ffbbbbf2ff2af9bb9bf8aa8fffbb13fffffff02a02f42af2ff",
  "fffff03a02ffeeeef03a02f0faf2ff2a82f66e46f16a02fffffffa2e26fffffff02f02ff2f02f02af2f02a",
  "42f02afff22a2200ff0af91913f8888f0fa803fffffff008022408f244cc56aabaafcfccee80180200f802",
  "000882020c02g13/80c06ffffff000f020f08021008f2000842000806666e6600ff0af9b99bffa88fffaf0",
  "3ffffffff28022428f255fd57223f228fa8aa88b88a00f8020028820ffc0289e88affffff082c06ffffff0",
  "02f02ff2802ffffff222a62002806222a22g144/20ff2af999bbffffff6fec67fffffff00822262af2ffff",
  "ff201822afaaaaa0182220f8222008a2664f662148f22f8822280c26ffffff200f223ff9f33008f220086f",
  "200f26222a2202ff0ffbf913fa898f0fa903fffffff22b222609f246cd5f223b228f89aa821f0f13f91313",
  "199f020d020349021f99130a0d06ffffff020f020f09021209f213195f020906222b228fffaaffffffff8f",
  "af8fa9abffffffff99bbafabfaefeffeff99aacfcdee8f99faffffff8f89aa8f8daa8fc9aa9f99bb8f8dae",
  "ffffff8f8faa8f89aa9f89fa8f89ea8f8faeafabaa45ff4efd5d57ffffff4fec47fffffff55d57654cf6f5",
  "cc56455c46cfcceec55f4645fc46454cc6474c4645fc46cfccce4d4c46ffffff555f574f4c46554cf6f54c",
  "46676ef667fe6602ff1afb1d1fffffff0fac13fffffff20c12260cf2f6cc560f1c128f8cba821c12ffffff",
  "020c92020c12135d13ffffff1b1d17ffffff020f122f2e32f20fff020c52020c1f2f2e3200ff0bf959f3f8",
  "c88f4fec47fffffff04f032448f3ccccdff05f038fc8ab88d88b00f80f004883ffffff0148030fc803f84c",
  "f7fffffff04f03ff59f31048f3115953226a27226a2355ff4efd7df7fdeccf7fee67fffffff56c46756cf6",
  "55ec56557df7dfeceed57c46ddfffe556cc6576c46556c465fef46g12/556f465f6ff6556cf6ddecce556c",
  "46776e66"]

/-- Packed bitset 18 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask18 : Nat := sunMask% [
  "ff0bf95913ffcccf6fe8fbfffffff06c032448fb66ee77005a038fc8ab8059030ff803444cc7034f03ffff",
  "ff0ff803fa6c07g30/424807666ef700fffbf999fbffffff1fb9f3g12/24f8f3ffffff005af3cf88fb80f8",
  "f340f8f31119f3464fff2148f31fbdf3080cffffffff100ff31f19ff1008f30418f38889ff222afb46ff4e",
  "ff5d5ffceccf5fed47fffffff46e47654ef666ee76445c46cfcceec45c6644fc46444cc6464c46f54c566f",
  "cc66fc4c46ffffff575f575f4c4e545cf6444f56ffffff6f6ee6f2fffffb9d9bffffff0facfbfffffff21c",
  "0ag18/afafaac67cfe02fc0a020c8aff0c0a034c0a0f8c0afa2c0effffff020f8a0f0c0a520cfa131f5b02",
  "0c0e222e3a55ff5ff91953fbbg16/99fdb3f19f355dd571119539f99fb91195311f9531319d3131f531159",
  "d31f99735d5dd7ffffff115f531f19d3111ff3f1195f5f1f57333b7354ff4eff7f77fdcdcf4fec47ffffff",
  "f65cf6644cf644cc56645c46efffeec65cf644fff6444cc6564c46654c564fcc464c4c46ffffffcccfce5f",
  "5d57544cf66f4c76ccccce66fe6e10ff1af91b13f88f9fffaa1bfffffffaafbe751bf746ce56001a13cfce",
  "fe82ff1204fa12ffffff464e56014a1f0f8a12084e16ffffff120ff28f8f9a300af2220a52000a16666efe",
  "fffffff9fb9bf8ca8fefea8bg13/ccafaefeefe8cda8aaffaaa88da9b88fa8a9fcf8fafcecaa9caaa8fce8",
  "a88ce8effffff88cf8acfcfeeffffffa8cfda8fcf9feeeeeeccffcfff1917faaaef0fb827fffffff119176",
  "44cffccccdf889c9fcffaaf88988f00f94700088722fe27115f170f8c07g12/000f170f086ff62af700084",
  "70208a7666ee7ffff2aff3b3fffaaaf2fae23fffffffffb332f2af66fee773f3a2aafaababffb33ffffffa",
  "faaaa2f2e2f2f6a322faa2a2f2ee6ffffff2f2f626f2a227f6ef6afbaea2f2f262f2a2222ff2ffbfb3ffee",
  "eef2fea2g13/26aaff66ee7f23ba2fafaaffa2fa2ff2fb6f76eeef22af2f23ea3f2faa2f6efe6fffffff3f",
  "bfff2faa2f32aaff22aa6f22aa2fabaaaf88ff8bfb3b33ff999f0fa80ffffffff44c476628f344ef570038",
  "0f8f88abf1580300f8034008c3030c03115913fffffffc4c47ffffff000ff31f19131008f3000843ffffff",
  "222a2300ff8af91993f88f8f0fa883fffffff128a2355df345ccd6227aa28f8caf9119db00f88f31599303",
  "0cc2f148821f9993480e86ffffff0f0f832f2aaa10fffa8888da000886266aa2g144/33ff7bf91b33f8f8b",
  "f0fe8f3fffffff00a222408f266ee76f018228fccab80182a00f822222fa2464c6625f8620f88320c0c26f",
  "fffff444f66ffffff1018ff000862000826222a22g144/27ff2fff1f13fc8fff0fbf03fffffff44f46662f",
  "f2f6ef76041f02dfcffe8c9f8a04ff0f240f8a662f22ffffff0f8f032c0f06ffffff040f020f0f121f0ff2",
  "040f428c8fff26ffa244ff6efd5ff7fcdeef4ffe67g13/55ff7cddfff445e76cffeeeffffff44fe77667ff",
  "6465f66455e664fdef64e5ee6ffffff445f66ff5e66545ef6445f674f5ef6667e66dfff1bff1917ffbbbfd",
  "fb917ffffffff3913ff39f3dfdd57fffb33dfddffdf1d13dff913df199fff3fb3df595bfffffffffd17fff",
  "fffdf1f9fff3b33fffdf7ffffffdf1d17fffbbbf2ff2af9bb9bf8aaafffbb13fffffff02a02f43af2fffff",
  "ff03b02ffeeeef07a02f0faf2ff2acaf66e6ef16a02fffffffa2e26fffffff02f0aff2f42f02af2f02a42f",
  "03afff22a2240ff0af91913f8888f0fa803fffffff008022408f244cc56aabaafefceeea0180a00f80b100",
  "882020c02g13/80c06ffffff000f420f09021048f2000843000a06666ee600ff0ff9b99bffa88fffaf13ff",
  "ffffff28022468f255fd5f223f22cfa8aa89ba8a20f8020128860ffc82c9f88affffff082c06ffffff042f",
  "03ff2813ffffff232a62002807222a26g144/60ff2af999bbffffff6fec77fffffff00822263ef2ffffff6",
  "0182aafeaaaa0382220f822200aa6664f662148f32f8823280c26ffffff210f623ff9f33048f220086f321",
  "f26233a2202ff2ffbf913fe8b8f0ff907fffffff22b222729f246cd5f223b228fc9aa831f1f33f9171359d",
  "f220f020349121f99130a0d06ffffff020f020f09021209f233595f020907222f668fffbeffffffff8fbf8",
  "fa9ebffffffff99bbafbbfafffffeff9daadfddeeaff9faffffff8f89aeaf8daa8fe9ba9fd9bb8f8dbffff",
  "fff8f8faa8f89aa9f89fa8f89ea8f8fafefabaa45ff4efdfd57ffffff4fec67ffffffff5d57756dfef5ec5",
  "6555c46cfcceed55f4645fc465f4cc6474c4645fc46cfdcce5f5ec6ffffff555f574f4c46754cf7f54c466",
  "76ef7f7fe6602ff1afb1d1fffffff0fac13fffffff20c13361cf2f6fc560f1c12af8cbab21c12ffffff020",
  "c92024d121ffd13ffffff1b1d17ffffff020f122f2e32f20fff022c52220c3f2f2f3202ff0bff59fbf8c88",
  "f4fec47fffffff06f132448f3ccccdff05f03cfc8ab88d88b02f85f004883ffffff054c032fcc03f84cf7f",
  "ffffff04f07ff59f31048f311595b226a2f626a6355ff4efd7df7ffeccf7fee67fffffff56c46756cf655e",
  "c5e557df7ffeceed57c47dffffe557cc65f6c46556c475fef66g12/556f465f6ff6556cf6ddecce556e667",
  "76e66"]

/-- Packed bitset 19 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask19 : Nat := sunMask% [
  "ffffffff7f7fffefeg15/7e6g19/efeeefff7fefffff6ffffeg17/eg38/effeeg15/9dffffffffbffdfbg2",
  "4/8ffeffffffffeffef7g21/effffffff8g17/3f1fffffffff5fdcf79ffdg23/ddfffffdfffffffff7ff7f",
  "fffff7fffffdffd5fdffdffff7fff5ffff7g16/5ffffdg14/5f5f577fff5fffffffffdf57g20/bffbfffff",
  "faffffbffffffff5feg25/efffffcfffeefffffeffffeaffffffffefeafffffeffffff5f5g21/bg20/95g2",
  "3/dg11/5ffffb5g11/7ffffd77fffdf3ffffdg10/9fbg16/57ffffdg10/bffffffd7g16/77fffdffeffcg1",
  "1/cf6ffffff6ffff6effcffffffeefffeffcffff6fffff6fffecefffe5ffffddg13/cfffce7fff57ffffff",
  "7ffef7g20/bbfbff8fdffffffbg11/effffff4fcff6ffffffcfeefeeffff74g14/edeeffaffffffdg13/df",
  "fffeaf8fdfffffff7fcbd2cffedeg16/dfffffdg31/bffbg17/bffffffffbffffbbffbffffffdbbg13/dfd",
  "fffdg15/bg19/1957ffbbfffff9g26/dffddffffbffffffff7ff977g16/5fffbddg13/5f5f5f7f1f7fffff",
  "ff5f9b5ffffbf7g14/bbg12/eg10/b73ffffff7fff77ffffffafebfag15/effafffefeffeffffaefaafbff",
  "effffff6fef67ffff63ffffffbfbaeaafffe6g27/ag26/bffaffefeeg11/bfffffeffaffffffffaffffeff",
  "feg17/7g11/7fefffaffbg16/3f73ff9ddfaffddfffffffff5df7ffffff5fef57ffff4fafbfebff7f67fff",
  "ffffffdf3affdcbg14/efffffffff5f4ff73f1fd3ffffffdfedcg27/efeg15/7eeg16/eefffeeeg10/eeg1",
  "0/efffffeefffffffffeg11/6fefffffefffffffffeeg166/7b73fff9ffaff8fbffffffff7a6ag10/76fff",
  "fff8fedfbffff7g12/6cffceeefff6fffecfeffeffeffffffef6f67g14/cb6bfff9g160/1f57g36/bfff5g",
  "24/bfffffbg11/bg14/df57ff1f57ffffffbfff53g20/7fffffffeg31/effe7g13/6ffe77fffff6efffeee",
  "fff6ffffffeeffffeffffff7fff7fffff67ffffff7fff67effef6g15/bd7fffbg18/dbg10/d7fffb7fdfff",
  "ffffff77dffff7g12/dffb5g19/dfffdfffff73g12/dffff7g16/dbffafeffffffbffffffff7ffag22/eef",
  "f7f7g23/4fffffffffaffeffffffffefcfff2ffbffffffffaf4ag20/7dffffefefefffeg11/57ffffffcfe",
  "fdfffffffefeeefef7e6f4ffcfffffcf6fffccg25/cf6ff67f7f57ffffff5fec4ffffec6g16/dbg10/dbff",
  "fffffff8c2ffffff5fffdfbfffefcfeceeefffef6ff8f6fffcfeffffffcffecfffffffefeffeffffffff6f",
  "c7ff6fd3ffffff3feaf6affae7g158/ddg11/dg10/5bf2g12/eff9ffafebfaffffff6ffdf7fffff7effffe",
  "fffffffff9ffaffffeffffff6fdffeg12/3f89ffbg25/bbdg17/66ffffffcfcf5faffbef8fe9faffff7fff",
  "f977g10/caffff5ffff9dbefeffeffffff7f7f777f1f53ffffff7fdd5fdff9d7g24/aff9fbfffffffffbfb",
  "g15/dfffffdffeg14/dfffffdebaffbfffffbfbeg17/afffefffffffbffbfbafffeg17/d7fffffffffdg10",
  "/5dd7g10/57dffd5fdffdffffff77dffdf7ffffffdffddg10/ddg13/5f5f577f5f57ffffffffdd57g20/1f",
  "dfffffffbfffdfffffffff7f7g13/bfff7fbfefffff7f7g13/bg17/bg11/7fff5f3faf7fffffffbfaf7fbg",
  "169/edcg15/7d46ffffff7fefffdffdfffffdeeff7f77fffffffffdf6g10/6fffefeg15/ef46ff6ff7ffff",
  "ffffefefdffff6ffffff"]

/-- Packed bitset 20 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask20 : Nat := sunMask% [
  "ffffffff7f7fffefeg15/7e6g19/afeeefff7f6fffff6ffffeg17/eg38/effeeg15/9dffffffffbffdfbg2",
  "4/8ffeffffffffeffef7g21/effffffff8g17/3f1fffffffff5fdcf79ffdg23/ddfffffdfffffffff7ff7f",
  "fffff7fffffdffd5fdffdffff7ff75ffff7g16/5ffffdg14/5f5f577fff5fffffffffdf57g20/bffbfffff",
  "faffffbffffffff5feg25/efffffcfffeefffffeffffeaffffffffafeafffffeffffff5f5g21/bg20/95g2",
  "3/dg11/5ffffb5g11/77fff977fffdf3ffffdg10/9fbg16/57ffffdg10/bffffffd7g16/77fffdffeffcg1",
  "1/cf6ffffff6ffff6effcffffffeefffeff4ffff6fffff6fffecefffe5ffffddg13/cfffce7fff57ffffff",
  "7ffef7g20/bbfbff8fdffffffbg11/effffff4fcff6ffffffcfeefeeffff74g14/edeaffaffffffdg13/df",
  "fffeaf8fdfffffff3f8bd28ffedeg16/dffffbdg31/bffbg17/bffffffffbffffbbffbffffffdbbg13/dfd",
  "fffdg15/bg19/1957ffbbfffff9g26/dffddffffbffffffff7ff977g16/5fffbddg13/5f5f5f7f1f7fffff",
  "ff5f9b57fffbf7g14/3bg12/eg10/b73ffffff7fff77ffffffafabfag15/effafffefaffeffffaefaafbff",
  "effffff6f6f67ffff63ffffffbfbaeaafffe6g27/ag26/bffaffefeeg11/bfffffeffaffffffffaffffeff",
  "feg17/3g11/7fefffaffbg16/3f73ff9ddfaffddfffffffff5df7ffffff5fef57ffff4fafbfebff7f67fff",
  "ffffffdf3affdcbg14/efffffffff5f4ff73f1f53ffffffdfedcg27/efeg15/7eeg16/eefffeeeg10/eeg1",
  "0/efffffeefffffffffeg11/6fefffffefffffffffeeg166/7b73fff9ffaff8fbffffffff7a62g10/76fff",
  "fff8fedfbffff7g12/6cffceeefff6fffecfeffeffeffffffef6f67g12/bfcb63fff9f7g158/1f57g36/bf",
  "ff5g24/bfffffbffffffffbffbg12/7f5f57ff1f57ffffffbfff53g20/7fffffffeg31/effe7g13/6ffe77",
  "fffff6efffeeefff6ffffffeeffffeffffff7fff7fffff67ffffff7fff67effef6g15/b57fffbg17/bd3g1",
  "0/57fffb7fdfffffffff77dffff7g12/dffb5g19/dfffdfffff73g12/dffff7g14/bfdbffafeffffffbfff",
  "fffff7ffag22/eeff7f7g23/4fffffffffaffeffffffffefcfff2ffbffffffffaf4ag20/7dffffefefefff",
  "efffffffff7f57ffffffcfefdfffffffefeeefef7e6f4ffcfffffcf6fffccg25/4f6ff67f7f57ffffff5fe",
  "c47fffec6g16/dbg10/dbfffffffff8c2ffffff5fffdfbfffefcfeceeefffef6ff8f6fffcfeffffffcffec",
  "fffffffafeffeffffffff6fc7ff6fd3ffffff3feaf6affae7g158/99g11/dg10/5bf2g12/eff9ffafebfaf",
  "ffff76ffdf7fffff7effffefffffffff9ffaffffeffffff6fdff6g12/3f89ffbg25/bbdg16/b66ffffffcf",
  "cf5faffbef8fe9faffff7f7ff977g10/caffff5ffff9dbefeffeffffff7f7f773f1f53ffffff7fdd5f9ff9",
  "d7g24/aff9fbfffffffffbfbg15/dfffffdffeg14/dfffffdebaffbfffffbfbag17/afffefffffffbffbfb",
  "afffeg17/d7fffffffffdg10/5d57g10/57dffd5fdffdffffff775ffdf7ffffffdffddg10/ddg13/5f5f57",
  "7f5f57ffffffffdd57g20/1f5fffffffbfffdfffffffff7f7g13/bfff7fbfafffff7f7g13/bg17/bg11/7f",
  "ff5f3f2f7fffffff3faf7fbg169/edcg15/7d46ffffff7fef7fdffdfffffdeeff7f77fffffffffdf6g10/6",
  "fffefeg15/ef46ff6ff7ffffffffefefdffff6ffffff"]

/-- Packed bitset 21 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask21 : Nat := sunMask% [
  "g14/eg19/eg19/eg15/eg61/efffeg55/8g47/9g17/bf9fffffffff5fdfff9g33/dfffffffff7g15/dffff",
  "fdg33/dg19/5fffdg15/dfdg21/bg23/5g59/eg61/dg23/dg11/dfffffdg59/dfffffdg17/dg49/efffffe",
  "fffffffffeg29/dg19/dfffdfffffdg39/bg67/dg25/dfffffafffdfffffffffcfdfdfffdg17/dg37/bg35",
  "/bfffffffffdg21/dg15/bg19/1fdfffbg37/dg35/dfffffdg13/7fffdfff1fffffffff7f9fdg55/7g49/b",
  "g15/7g19/bfffbg65/eg23/ag47/7fffffag33/dfffffffff5fffffffff5fffdfffffdfafbg21/afffcg25",
  "/5fffffbf1fdfffffffdfefcg27/eg19/eg35/eg17/eg23/efffffefffffffffeg213/8g29/efffffffeg1",
  "5/eg19/cg167/5fdg101/dfff7g13/dg21/7g39/eg29/efffefefffeg29/efffffff7fffefeg21/dg23/dg",
  "11/dfffffffdg29/dfffdg19/dfffdg19/dg21/dfffeg43/eg29/cfffffffffbg13/dfff2g11/afcg27/ef",
  "ffffffeg19/efefffffffffefffeg23/eg33/7fffffffff7fefffffffeg49/5fffffbfffffcg29/cg31/7f",
  "ffffffff3fefffag163/dg23/dg75/7g17/bf9fffbg25/bg27/cfffffefffffcg53/7fffffff5fffffffff",
  "7fdg99/bg41/bg49/7g75/7fffffff7g35/3g13/dfffffffff7g21/bg23/bg29/7fffffbfag185/eg17/7f",
  "ffffffff7fefffdg39/efffefeg17/cfffeg11/efeg13/"]

/-- Packed bitset 22 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask22 : Nat := sunMask% [
  "g14/efeg37/efefeg11/eg61/efffeg103/bg17/bf9g43/dfffffdfffffffff7fffffffff7fffffdfffdfd",
  "g11/dg51/dg43/ag73/eg61/dg35/dfffffdg83/dg25/eg29/eg33/dfffffdg25/7fffdg39/bfdg25/4fcf",
  "ffffffffcfeg25/dg31/af9fdg11/dfcfffdg17/dfffffdg31/bg35/bg11/bg19/dg15/bg21/dfffbg37/d",
  "g41/dg35/dg35/eg55/bg17/bfbg19/eg11/efbfffeg55/bfffffefeg21/bg13/eg21/7g17/ag27/dfafff",
  "dfffffffff5fffffffffdfffffffffcfafbg21/bfffdg31/bfffdg11/cg27/efeg35/efffefeg29/eg29/e",
  "g187/ag35/8feg21/dfffffefffefffeg37/eg167/dg41/dg63/7g13/dg29/eg31/eg17/eg17/efffeg29/",
  "eg11/efeg21/dg35/dfffffffdg29/dfffdg43/dg21/dfffffeg15/7g25/eg29/cfffffffffbg17/3g13/c",
  "g27/efffefffeg19/efeg11/efefffffffeg47/7g21/eg49/5fffffbfffffcfefffffffffeg17/cg31/7g1",
  "5/ag187/5g63/bg35/bg25/bg27/efefffafffefcfeg59/dg45/bg65/bg29/bfffeg17/eg39/5fdg13/dff",
  "fffdg11/dg11/dfffdg11/dg21/5fdg35/dfffffffbfffdfffffffff7g15/bfffffbg23/bg17/bg17/3fbg",
  "15/bg169/efdg15/7fffffffff7fefffdg39/eg41/eg13/"]

/-- Packed bitset 23 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask23 : Nat := sunMask% [
  "ffffffff7g25/eg35/eg65/eg55/9g83/bg173/bg357/dfffffdg17/dfffffdg67/dfcg37/dg11/dg23/dg",
  "13/dfffdg17/dg37/bg35/bg31/dg15/bg21/dg37/dfffdg41/dg71/eg69/ag15/7fefefffffeg13/bfffe",
  "g85/bg13/eg65/9fffbfffdfffffffffdfffffffffdfefdfffffdg25/bfffdg27/dfffffffdg59/eg35/eg",
  "17/eg21/6fefffffeg187/bg73/eg17/6g185/9fdg37/bfffdg57/dfdfff7g35/7g79/eg29/eg35/dg35/d",
  "g37/dfffdg23/dg19/dg21/dg77/cg23/dfff7g49/eg11/dfffffffdfefdg35/dg53/cg49/dfffffbg61/6",
  "fffff7g15/bg163/dg23/dg75/7fdg21/bg25/bg27/dfcg63/7fffffff5g111/bg211/3fffffffffbfffdg",
  "55/bg29/7g227/dg63/dfff7g27/"]

/-- Packed bitset 24 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask24 : Nat := sunMask% [
  "g10/7g22/eg28/7fffffff6ffffeg56/effeeg15/dfffffffffbg29/dg47/dg19/5g194/bg46/eefffffeg",
  "23/effffff5g44/b7g35/7fffff7g11/7fffff77fffff3g15/bfbg16/77g15/bfffffff7g16/77ffffffef",
  "feg11/eg13/7g15/effeffff7g15/e5fffffdg13/dfffdfffff57g33/bfbff9fdffffffbg18/cfcff6g17/",
  "76g15/dfeffaffffffdg19/efdfdg13/cffedeg16/dg58/bffffffffbffffffffbfffffffbg16/dfffdg36",
  "/b5g37/dfffdg13/7ffb7g17/7fffffdg13/dfff7fffff7g47/eg23/77g44/effag16/67ffff67g16/e6g2",
  "7/ag56/bffffffffaffffefffeg35/eg25/9fdfafffdfffffffffdfffffffffdfefd7ffffdfffffffff7fe",
  "7g11/7bfffdg25/dffff7ffffd7g57/eg18/eg35/eg23/efffffeg10/eg167/b7bfffbfffffafbg22/76g1",
  "6/7g12/6ffffffefffefffefffffeffeffffffefff67g184/57g40/5g24/bg17/bg16/57ffff57g32/7g57",
  "/7ffe77fffff6g10/6g12/effffff7fff7fffff67g15/efeg16/d7g34/dfffff7g11/77fffff7g12/dfff5",
  "g19/dfffdfffff77g12/dffff7g16/dbg50/7g25/6fffffffffeffeg10/cfff7g45/efffeg11/dfffffffc",
  "fefdg16/eeffffefffffefeffffdg52/eceg29/bfffffffffaffffffff5g23/6ffaf6fffffeffffffcffef",
  "fffffffefeg14/7ff7ff7fffffffffaffeffef7g158/dg23/dg15/eg17/6g10/7g15/bffeg11/6g49/bbg2",
  "6/efefffeg22/7g21/bffefeffeffffff7ffff7ff5ff7g17/7g24/bffbfbfffffffffbg50/bffbfffffbfb",
  "g22/eg71/dfffff7g11/7g13/dg15/dg13/5fff5fff5f7g33/5fdfffffffbfffdg29/7fffffffff7f7g43/",
  "7fff5fffff7g185/dg25/7fefffdg13/7f77g11/6g10/7g23/46ff7ff7g17/effffff"]

/-- Packed bitset 25 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask25 : Nat := sunMask% [
  "fffffffbff5fffdfdffffefffffffffbg22/efceeffaffeffffe4f67eeef33df5fffffffeffeeffbee5g31",
  "/e2ee6ff6eg10/9fbfbffffff3ffbf3g24/ccg11/afaf7ffffff3bfbf37fffff29faffffffff0g17/dffff",
  "ffffef7fffafb99fbfffffffbffffffffdf5fffffdf7fef47ffffffffeg10/7eff6d5df4fdfcfefffff665",
  "5ff46ffefef77ff77f5ff5fffcfeeffcf5g13/5fff5edffff6g25/b9fdfffffffffeefbfffffffb9g21/af",
  "afeafefffefbfecaaaaeeaffdfdfffffffcfcecefbaedg13/dfdfcffffeffffffdbca8fcffeaffafffffff",
  "f9b73fbbg16/dg10/57df7fdfdf7ffffffff3bb7719fb733fbbf3ffffff33ffffdfdbff5ddg15/5fdff7bf",
  "fffbfffb7fdf9f77f7ff77g10/77fdffdf6ffef7g19/6fe57fcg11/6fef74ffff7eeffef57ff5775fe5fff",
  "fecffffe5g13/5fff57dffefffffe77fffffff7ff6ffffffffbbb73f99fdfffaa5bfffffffaafffffffff4",
  "7ce56ffffffcfcefef2ff7604fb5afffffff7df5f27fa7fdfcedef9ce5g13/cfdfdebffaffffff52c8fede",
  "feeffefffffffffbdbf9dbdg31/dddfdfbffbfbfbfbff9ffbdbffffffbffffbf9fbffdfdfff99dfdg13/df",
  "dg13/df9fdfdg15/9b5ffbbbffffff7ffffffff19g15/dddfdffffbfffbbbff51fb5ffbbbff7fff7f51ff7",
  "fffdfdg19/5fff7g10/b7fdb9bfff7g12/bb7fffffffafae63fffffffffbffffffffeffe77ffffffffaafa",
  "fffbffffffffafaaeabfbfffaffa7ffffbffafbeg17/ee6fffef6fffaefafffe6g13/bff7fffffffffef6g",
  "19/6eeeffefffffafaafff2faffffffff76feef3bbf7f23fa7fffeeefeffe7g13/6fffffbffafffffb7faf",
  "aa6fffafeffffffffbbb77ff9bdfbfbb5ffffffffddfffffffffd7fff7d5ff5f9f9bfff3fbf7d5ff57ffbb",
  "f79f9f5791fb5ffffffffdff7g17/d7dffffffffb57g10/77fffffff9bbdfffffffafaacbfffffff1fafff",
  "fffffc7ceffe6ffef8f8feffbbbff19ffff33fbf3139fd3f1facffffbff498edg13/effeef9ffffbfffadb",
  "829ec7f6efe3g151/9db73fbfbffffeaf3fffffff2eg10/6fe76fcdfffcfcefffafaee80fa62e2efe2d7df",
  "77edffefffeefefffe7g19/9ffaffffff62c2fafef7ff7bg152/9fdffd9g16/ddg16/ddfdfffdfffffbfff",
  "fdffdffffffbffbffbffffffffdffffd9fdg15/dfdffffffbffffdbg11/bffffffffdfffffdfffeffe67g2",
  "5/6df7ffffefeffffff46fe7766fff677ff7f67fe6fcfdeffcfdeg16/de66fffef6ffff67cfdef6g14/bfd",
  "7ffbg17/bfffffffffdfdf57ffff7fdfdfffffbf77dffff3ffbfffffbff3dfff5g29/77fffff7ffffffdff",
  "ff7fffffbfffffffbbffbfbbfffffbf73fffffff7eeg23/eeff7fe67f7fff7ffbffff7ff7ff3ff6g29/67f",
  "ffef7fffe63ffffffffefeg153/bg11/bff3ffffffffeaffffffff7g11/efbafafbfafe28faf2ffffff3ff",
  "ff3edfaffffffffe9aeg17/eg11/af2a8aaf7feaff6g151/9dbfbffffff7ffff7fffffff98g15/ecdfffef",
  "fafafbfbf728faff2aaaf7ffdfff29faffefeaff2bg22/bffaf3fffeffba9ff6ffbff2g14/dfdf6fff47ff",
  "fffff6efffffffffe6cf5feeffefcfcfeeffffff7fff77ffffff77dfd7f7ffffdfffdf4fcf5g13/cfdfced",
  "ffff6ffff5fc6cf47f6ef6eg14/9fffafabebffffffffbbg22/dffeg12/bfbbffbf9ffb8ffbffffdbff8f8",
  "g15/cfdfee9ffbfbffffffcfcfefffafeag18/7fff7fffffffffdg10/7ff5fffffffdfdfffffff7fddffdf",
  "7fffff57dffffdff7fdfdfdf5fdfdg13/5fdf7g11/5ffffffff7ff7fffffffffdf5fffffff2fbf53ffffff",
  "f68g10/effffefdf5fafaffaf7ff7g13/bfdfdbg12/7fff5g13/7fff77g10/73aeafffffaf72g155/7ffff",
  "df7fef67fffffffdg10/5fefffd5fffffffffef7ff77dfffff77ffe6ffffff77ff7g36/6ffffced5effef7",
  "ff66"]

/-- Packed bitset 26 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask26 : Nat := sunMask% [
  "fffffffbff5fffdfdffffefffffffff3g22/efceeffaffeffffe4f67eeef33df5fffffffeffeeffbee5g31",
  "/e2ee6ff6eg10/9fbfbffffff3ffbf3g24/ccg11/afaf7ffffff3bfbf37fffff29faffffffff0g17/5ffff",
  "ffffef7fffafb99fbfffffffbffffffffdf5fffffdf7fef47ffffffffefffffffff77eff6d5df4fdfcfeff",
  "fff6655ff46ffefef77ff77f5ff5fffcfeeffcf5g13/5fff5edffff6g25/b9fdfffffffffeefbfffffffb9",
  "g21/afafeafefffefbfecaaaaeeaffdfdfffffffcfcecefbaedg13/dfdfcffffeffffffdbca8fcffeaffaf",
  "fffffff9b73fbbg16/dg10/57df7fdfdf7ffffffff3bb7719fb733fbbf3ffffff33ffffdfdbff5ddg15/5f",
  "dff7bffffbfffb7fdf9f77f7ff77g10/77fdffdf6ffef7g19/6fe57fcg11/6fef74ffff7eeffef57ff5775",
  "fe5ffffecffffe5g13/5fff57dffefffffe77fffffff7ff6ffffffffbbb73f99fdfffaa5bfffffffaaffff",
  "fffff47ce56ffffffcfcefef2ff7604fb5afffffff7df5f27fa7fdfcedef9ce5g13/cfdfdebffaffffff52",
  "c8fedefeeffefffffffffbdbf9dbdg31/dddfdfbffbfbfbfbff9ffbdbffffffbffffbf9fbffdfdfff99dfd",
  "g13/dfdg13/df9fdfdg15/9b5ffbbbffffff7ffffffff19g15/dddfdffffbfffbbbff51fb5ffbbbff7fff7",
  "f51ff7fffdfdg19/5fff7g10/b7fdb9bfff7g12/bb7fffffffafae63fffffffffbffffffffeffe77ffffff",
  "ffaafafffbffffffffafaaeabfbfffaffa7ffffbffafbeg17/ee6fffef6fffaefafffe6g13/bff7fffffff",
  "ffef6g19/6eeeffe7ffffafaafff2faffffffff76feef3bbf7f23fa7fffeeef6ffe7g13/6fffffbffaffff",
  "fb7fafaa6fffafeffffffffbbb77ff9bdfbfbb5ffffffff5dfffffffffd7fff7d5ff5f9f9bfff3fbf7d5ff",
  "57ffbbf79f9f5791fb5ffffffffdff7g17/d7dffffffffb57g10/77fffffff9bbdfffffffafaacbfffffff",
  "1faffffffffc7ceffe6ffef8f8feffbbbff19ffff33fbf3139fd3f1facffffbff498edg13/effeef9ffffb",
  "fffadb829ec7f6efe3g151/9db73fbfbffffeaf3fffffff2eg10/6fe76fcdfffcfcefffafaee80fa62e2ef",
  "e2d7df77edffefffeefefffe7g19/9ffaffffff62c2fafef7ff7bg152/9fdffd9g16/ddg16/ddfdfffdfff",
  "ffbffffdffdffffffbffbffbffffffffdffffd9fdg15/dfdffffffbffffdbg11/bffffffffdfffffdfffef",
  "fe67g25/6df7ffffefeffffff46fe7766fff677ff7f67fe6fcfdeff4fdeg16/de66fffef6ffff67cfdef6g",
  "14/bfd7ffbg17/bfffffffffdfdf57ffff7fdfdfffffbf77dffff3ffbfffffbff3dfff5g29/77fffff7fff",
  "fffdffff7fffffbfffffffbbffbfbbfffffbf73fffffff7eeg23/eeff7fe67f7fff7ffbffff7ff7ff3ff6g",
  "29/67fffef7fffe63ffffffffefeg153/bg11/bff3ffffffffeaffffffff7g11/efbafafbfafe28faf2fff",
  "fff3ffff3edfaffffffffe9aeg17/eg11/af2a8aaf7feaff6g151/9dbfbffffff7ffff7fffffff98g15/ec",
  "dfffeffafafbfbf728faff2aaaf7ffdfff29faffefeaff2bg22/bffaf3fffeffba9ff6ffbff2g14/dfdf6f",
  "ff47fffffff6efffffffffe6cf5feeffefcfcfeeffffff7fff77ffffff77dfd7f7ffffdfffdf4fcf5g13/c",
  "fdfcedffff6ffff5fc6cf47f6ef6eg14/9fffafabebffffffffbbg22/dffeg12/bfbbffbf9ffb8ffbffffd",
  "bff8f8g15/cfdfee9ffbfbffffffcfcfefffafeag18/7fff7fffffffffdg10/7ff5fffffffdfdfffffff7f",
  "ddffdf7fffff57dffffdff7fdfdfdf5fdfdg13/5fdf7g11/5ffffffff7ff7fffffffffdf5fffffff2fbf53",
  "fffffff68g10/effffefdf5fafaffaf7ff7g13/bfdfdbg12/7fff5g13/7fff77g10/73aeafffffaf72g155",
  "/7ffffdf7fef67fffffffdg10/5fefffd5fffffffffef7ff77dfffff77ffe6ffffff77ff7g36/6ffffced5",
  "effef7ff66"]

/-- Packed bitset 27 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask27 : Nat := sunMask% [
  "g10/7g43/efefeg11/6f6g27/7g31/efffefffeg75/7g11/eg69/dfffffdg35/5fdg11/5g33/5g17/dg97/",
  "eg25/bg41/bg13/7g35/7fffff7g17/7g71/7g11/7fffffdg55/efffffdfffdfffffdfffffdfffff5g13/7",
  "fff5g11/7g11/6g11/7fffdfdg15/efffffffff4fcfffffffffcfcfffffffff4fff7g11/dg31/efdfdg11/",
  "5fcfffdg17/dfffdfdg31/dg17/9g49/dg13/df9fdfdg17/5fffbg37/dg17/7g23/dg23/7g15/bg81/bfff",
  "ffbfffffbg11/bfbg19/eg11/efbfffeg49/7g11/bfag15/7fffffbg35/7g17/bfafffffag13/7fffffdg1",
  "5/dfffffffffdfffffffff5fbfbg21/bfffdf9g33/dg11/dg11/7g53/efffefeg29/efffffffffeg19/eg2",
  "1/efeg155/7g21/eg13/7fffffffcfcfffffffffafff6fefffffdfffffefffeg41/6g11/7g155/dg41/dg4",
  "7/dg17/dg11/dg65/7g13/6fff7f6g11/efffefffffffeg21/6g11/6feg21/dg21/bg11/df5fffff7fdfdf",
  "ffffffffdg17/dfffdg29/7g13/dg25/bg17/eg25/eg29/eg41/6g199/7g11/eg11/2g17/eg11/efeg33/a",
  "fefffffeg179/9g33/3fffffbg23/bg35/bf9g25/dg15/efffffffffefefffefffefcfcg25/dg11/dfcfef",
  "dg13/efdfcg11/dfffffffffefeg73/bg11/bg33/eg17/eg39/dg21/dfdfffffffffdfffff7fffffdg15/d",
  "g21/df7g35/dg41/7fbg23/bg21/5g13/7fff7g11/7fbfafffffef7g161/dg25/5fefffdg23/7g57/efdff",
  "fffffff6f"]

/-- Packed bitset 28 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask28 : Nat := sunMask% [
  "fffffffbffffffdg39/efcefffafffffffeff67feffbbg10/efffffffeeg39/6eg12/bg38/ecg11/bfbfff",
  "ffffffbfbf3fffffff9fbg37/7fffffff9fbfffffffbg10/5fffffdg30/6f5ff5fffefffffff7f55fff6ff",
  "eg10/5ff7fffffffffef5g18/efffff6g25/bffdg43/afaffafefffffbfefbafaefag12/effeffffbfdg22",
  "/effffffffeafffffeaffafffffffffb7ffbg29/7df7fffff7ffffffff7bbfffdfbf3ffbbf3fffffff3fff",
  "ffffbg40/9f77f7ff77g10/7ffdffdg26/6fefffcg11/efeff4fffffeeffff57ff5ffdff7ffffefffffe5g",
  "13/7fff7ffffeg15/7ff7g15/dfdg25/47dfd6ffffffcfcefef6ffff4ffffefffffff7dfdf77ffffdffefe",
  "ffffdg13/eg17/cffedefeeffefffffffffbdffddfdg31/dddfdfbffffffbfbfffffbffffffffbffffff9f",
  "bffdg41/9fdfdg17/5fffbg16/59g33/5g11/7fffff55ff7fffffdg23/7g15/9ffff7g14/7g22/bg22/aaf",
  "afffbffffffffbfaafaffffffag11/afbeg17/ef6fffef6ffffffaffffeg48/7ffeg10/eeg14/7fffff7ff",
  "fff7ffffffffefffffeg34/efffffeg10/bfbf7fffbdg14/ddfffffffffd7fff7ffffffdfdffff3fbffd7f",
  "ff7ffbbff9f9fd799fbg31/7g23/7fffffff9fbdg20/5fag14/e6ffff8f8ffffffbff59ffff33fbf35f9ff",
  "3f9fbfffffbff6f8edg13/effeg14/8a9edff6eff3g151/bfb73fbfbg27/6fe76ffdfffcfcefffafaffe6f",
  "ef2e2eff2dfffffeg10/efffeg20/bffag18/7g155/dg20/dg17/dffdg14/dfffffffffbfffffbg16/dg24",
  "/bg17/bg49/6ff7g13/66fef766fff6ffffff77ff7feffeffeffeg17/e76fffeffffffffeffef6g17/7g20",
  "/bg38/3ffffffffbffbg35/7fffff7g17/bg11/bffbg16/7eg24/efff7fefff7fff7ffbffff7g39/7fffeg",
  "197/affffffff7g11/effafafbfaffe8fafaffffff3fffffedfbffffffffeffeg39/eg155/9fbfbg20/bg1",
  "6/cdg15/7bfaffbbbaf7g15/aff3g26/afbfffffffafff6fffff3g14/dg17/eg26/eg20/dg17/cg20/efff",
  "ffeg14/effeg14/dg18/bg22/dg15/bffbffffdffbdffffffffbffbfeg21/bffffbffffffdfcfffffeg35/",
  "dg10/7g10/dfdfffffffffddffff7fffff57dfffffffffdfffdfffdg19/7g35/5g39/df5ffffffbg22/dbg",
  "16/5g39/ef76g160/dg14/dg16/d5g11/7ff7fffffff77fff7ffffff77ff7g36/7ffffffd7fffff7ff77"]

/-- Packed bitset 29 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask29 : Nat := sunMask% [
  "g10/7g45/eeefffffefffff6ffffeg22/eeg36/efffeg12/bfbg65/3g65/bg167/bg41/effffeafffffeg2",
  "0/ag19/eg21/effafffffffffb7g35/7fffff7g11/7fffff73fffff3g15/bg35/bfffffff7ffff77g10/77",
  "ffffdffffeg41/efffffff7g10/dffffe5fffffdg23/57fffffffffe77g10/6fffffffffbbf3ff9fdffffb",
  "dbg20/cff6ffffffffcefefffff6g16/dffffaffffdfdg23/dg11/d2fffedeg16/dg46/bfbfffffffffbfb",
  "g15/bffffdg43/dg16/b5ffffbg36/dffffbg11/b7g17/7fffffdg23/7g10/b7g35/eg23/77ffffffffeff",
  "ag17/ag20/bg19/eg11/eg69/aeg29/affffeffffffeg29/bg28/9fdfffffdfffffffffdg14/7g17/7g11/",
  "7ffffdg35/d7g10/dg12/7g33/eg18/efffefeg18/7fffffffffeg10/eeg17/eeg10/eg10/efe7g153/b73",
  "fffbfffffafbffffffffeg13/76ffffffffceffffffeeffff7bfffff6g10/efffeffefffeg30/6ffffefef",
  "fff7bg152/bfdg45/dg20/bg14/dfffffbg19/dg11/dg12/bg52/7ffffeg11/e77fffff6g21/eg17/e67g1",
  "0/67fffefeg14/bfd7g20/bg11/df5fffff7g11/77fffff7g16/5g29/77g17/7fffffbg11/bg20/eg25/ef",
  "ffff7g23/6g41/6bg179/bfffffffffag25/efffffefffaf2g15/eg11/eg29/af7fffef7fffffeg176/cg2",
  "4/bfbg17/7g15/bg49/3g14/dg17/eg11/cg11/effeg11/7g26/eg38/7ffeffeg21/bfbfffffffffbg53/b",
  "fffffbg24/eg24/bg46/dg17/7g27/dfdg23/7g11/5g23/dg41/5fffeffaffff7g53/7g11/7bffffffffef",
  "7ag160/dg47/77g11/7g10/7g53/77"]

/-- Packed bitset 30 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask30 : Nat := sunMask% [
  "g56/eg12/eg28/eeg40/eg12/bfbg65/3fffffffffeg55/bg16/dg35/4g11/6ffffffeffffefffff7fffff",
  "5fffffeeg23/efffffeg74/afeag10/caffafeag16/eeffag35/dfdfffeffbffffffffbbf3ffbg31/7ffff",
  "f7fffffffffbb77ffff73ffbff3g15/bg42/77ffff77g11/7ffffdg29/5g16/ef7fffff7g10/dffffe5fff",
  "fecg23/77g22/6g12/7ffdfdg27/dfd7ffffffffcffefffff7ffffdeg10/dffffeffffffdfffceg19/eg16",
  "/dg17/dfffdg48/bfffffbdg16/bg48/dg15/bfdfffbg17/bg19/dfffffffffbfffffff5fffbfffffff7ff",
  "fff7fffffdg23/7g33/bg37/77ffffffffaffag14/afeag40/eg81/effffffeg23/e7ffffeeffffeg40/ef",
  "eg15/9fdg15/dg14/7ffffffffdffffffff7ffffffffbfffffffdfffffdg30/7g23/7g10/dg22/eg10/dg1",
  "1/cfeg18/7fffffffffedfffffffffceg17/eeg21/efe7g153/bf3fffbg30/77ffffffffdg12/b73fffff3",
  "g45/bg18/7g155/dg59/dffffffbg65/bg14/dg37/7ffffffeg10/77fffff7g15/effffdeg17/e66fffff7",
  "ffffffffdg17/bfd7ffbg17/bg11/df57ffff7g11/77fffff3ffbg13/5g29/77fffff7g11/7fffffbg14/b",
  "g43/effffeefffffffffbg43/effffeg16/efeg178/ag23/bfafffafffffaf2g15/ag11/eg43/eg201/bg1",
  "1/effffaeg11/efffffag29/ag34/dg29/dg14/eg11/7g26/cg20/efffffeffffffffdff7ffeffeg33/bg2",
  "5/eg27/bfffffbg24/eeg23/bg46/dg23/dg23/dfffdg19/7g23/7g11/dg41/5g29/dg57/ef7eg160/dg47",
  "/77g22/7g53/7f"]

/-- Packed bitset 31 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask31 : Nat := sunMask% [
  "ffffffff7f7g21/ee2fffffffffef7g15/7bfffffb2fff7fffffffbg15/eeg35/eefffeg314/bg41/effff",
  "2aff9ffbffffffff5f3fffffffffeffeg10/eeffef6g18/eff6f3afffffffffb77g23/bg10/7fffff7g10/",
  "b7bffff73fffff3g15/bfbg16/77g15/bfffffff7g11/effff77fffffffffef7fffffffffef6g10/56fffe",
  "g11/ef7g21/e5fffffdg17/deffff57fffffffffeg12/6efffffafffbfbfffffffffb9bg20/eff6fffedg1",
  "1/92g16/dfff7abffffb9fffeefeg16/dg16/edg18/bfffffffffeeg21/effefffeg10/da9ffffbaaffdg1",
  "1/daafffdffbg14/cfceffcfeg21/efeefffffffffb5g10/a2g28/edg10/afffffb7g11/bfffff3ffffecg",
  "17/7fffff6g16/eefffffeg154/bg11/a2g41/ag22/a7fffafaffffeg18/6g16/eeg21/bg17/cff7ffffff",
  "ffeff7g14/5ff3ffffffff1ff3g32/5ff7fffff7g23/7ffffffffdfdg22/ee7ffffffffcfd7ffffeffffff",
  "fffdfdffffeefff5ff7ffffdfff5fcfffdfdffffeg10/4fcffffeeg10/eg12/e7g153/b77fffffffffaf7f",
  "fffffffef26g10/76g14/5f2efffb7ffffff7g10/efffafbfffcffeffffffff4f67g15/eg10/7f2eg154/5",
  "3g10/8g24/6g16/8ag11/bffffbg11/8bfffffeg10/56ffff5g23/e6ffffffff7g12/e67g27/eg18/77ff7",
  "ff7ffffffff7e6g10/efeg15/e67g15/efeffffeeffffffff9fd7fffffffffb17fffffffffbfbffffffffd",
  "fd7ffff7fffffffff9f53fffbf3ff9g13/5g21/dfdfffff77g17/7fffffbfffffbffffdbg10/5g39/7fbaf",
  "fffffff3g11/7f6fffffffffeffeffffffffefceff7f6g21/7f3bfffffeg16/cg11/dfffffffffefdffffe",
  "efffffffff7e6fffff6ffffff7ffffdg16/efeffffffff7ff7g15/efffffec6ff6fe6g23/3fffffffffaf2",
  "g29/afffaf2g27/efeg11/7fffff7fffffffffafffffef7fffff6g152/dg23/dbf3g26/bbfffffff3ff9ff",
  "7ffffffffdffffffbfbg14/dff7fffff7fffffffffbg13/3g14/bbfffffff7ffffffffeff6ffffffffcg26",
  "/7ffdg11/4fffff9bfbffeg11/5ff7g26/6ff6fffffeg15/bfbfffffffffbbbg51/bfffffbbbg16/efffff",
  "eg10/bg12/bbg10/d7g11/7g11/7g10/dfffff5fffffffff5f57ffffffffdg17/dfdg21/5f57g22/77ffff",
  "ffff1fdg23/3g17/5fffffffff1f1g47/5fff7f7g23/3g179/77g26/7f57ffffffff7ff7ffffdfff7f7g23",
  "/57ff7ff7g17/7ffff77"]

/-- Packed bitset 32 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask32 : Nat := sunMask% [
  "ffffffff7g24/eeg27/7ffffffbeg64/eeg318/bg46/eeg14/5g66/bg25/bg41/3g35/7g15/bfffffff7g1",
  "7/7fffffffffef7fffffffffef6g10/d6fffeg11/ef7g21/edfffffdg18/effffdg34/bfbg11/bg20/eff6",
  "g17/7g16/dfff7affffffdg23/dg16/edg93/dbg28/dg37/dg10/aeg28/edg10/efffffbg24/dg214/ag65",
  "/affffeg65/bg17/dg14/7g17/7g11/3g35/7g63/eefffffffffeg24/eeg15/7feg21/6fefffffeg10/eg1",
  "67/bg11/af7g11/6g11/6g29/7g14/eg17/6ff7g184/dg66/bg17/bg16/dfffffdg33/7g14/7g27/eg25/7",
  "ffffffff7feg29/eg16/efeg16/d7g10/d7g11/bg10/d7g17/7g22/dg23/dg24/7g16/dbg50/7g25/eg23/",
  "dg53/eg11/dfffffffffefdg15/7feg17/dg53/d7g29/3fffffffffbf3g33/bg43/7g15/afffffef7g158/",
  "dg23/dbf3g41/7ffffffffdg42/bg28/bbg19/effffffffcg41/4ffffffbg19/7g51/bfbfffffffffbfbg5",
  "1/bfffffbfbg200/3g53/7g260/7g26/7ff7g11/7ffffffff7g25/d7g23/7ffffff"]

/-- Packed bitset 33 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask33 : Nat := sunMask% [
  "g34/7g34/b6g27/eeg35/eeg318/bg41/efffffag14/df7fffffffffeffeg10/eeffffeg34/bf7g23/bg10",
  "/7fffff7g11/7fffff73fffff3g15/bg18/77g15/bfffffff7g17/7fffffffffef7fffffffffef7g11/7g1",
  "5/ef7g21/e5fffffdg17/dfffffdg34/bfbfffffffffbfbg23/7g17/6g16/dffffaffffffdg23/dg16/edg",
  "76/bfbg14/dbg22/dfdg40/bdg11/7g29/dg16/b7g17/7fffffdg17/7g262/affffeffffffeg58/bg17/df",
  "f7g11/7g17/7g11/7g32/dff7g63/eeg34/eeg28/eg10/efeffffeeg10/eg167/bg11/bf7g10/76g10/77g",
  "16/7eg11/7g10/efffeg17/ef67g184/d7g65/bg34/dfffffdg47/77g46/77fffff7fffffffffe6g10/efe",
  "g15/eeg16/efeg16/d7g10/dg12/bg10/d7ffff7g11/77fffff3g16/5g23/dg24/7g16/dbg10/7g65/6fff",
  "ffffffeg11/efcfffffeg47/eg23/dg16/eefffffeg28/eg36/dg30/3fffffffffaf2g29/efffaf2g27/ef",
  "eg11/7g15/afffffef7g182/dbf3g35/3fffff7ffffffffdffffffbg16/dg18/bg49/6ffffffffdg26/7g1",
  "4/cg11/eg14/7g51/bfbfffffffffbfbg51/bfffffbg24/eg35/dg35/dfffff7g11/7g29/dg57/bfdg23/7",
  "g17/7g11/7g47/5g209/77g28/77g22/7g23/77g30/"]

/-- Packed bitset 34 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask34 : Nat := sunMask% [
  "g10/7g22/eafffffffffef7g22/bag64/eeg383/7g12/eg16/eg18/eg15/bg36/7fffff7g10/b7g47/7g16",
  "/bg24/77g11/7fffffffffefeg10/56g15/ef7g21/e5fffffdg18/effffdg34/bg11/b9g21/effffffedg1",
  "1/bg17/dffffbbfffffdfffeeg18/dg16/edg51/effeg15/bffffffeg15/dbefffdg60/b5g10/a3g28/edg",
  "10/afffffbg12/bfffffbffffedg17/7g184/bg12/2g41/ag22/e7fffafag41/eg39/dg14/7g17/7ffffff",
  "ff9ff7g35/7g63/eefffffffffeg24/eeg28/eg10/efefffffeg178/bg11/bf7g11/eg11/7g29/7g14/ag1",
  "7/eff7g184/dg36/eg16/ag17/bg11/affffffeg10/dg53/77g27/eg19/7fffff7fffffffffe6g10/efeg1",
  "6/eg16/efeg16/d7fffffffffb17g22/d7ffff7g11/77fffbg18/5g23/dg24/7g16/dg11/7g41/bg23/6ff",
  "fffffffeffeg10/dfffffeg30/eg16/eg21/efdg17/efffffeg11/dg53/dg30/7fffffffffbg35/bg43/7g",
  "15/bfffffff7g158/dg23/dbg28/bbg10/9g11/dg42/bg28/bbg19/effffffffcg41/cffffffbffffeg14/",
  "7g51/bg11/bbg52/bfffffbbg23/eg10/bg166/9fdg23/bg27/bf3g47/dg239/77g22/7g23/77g23/7ffff",
  "ff"]

/-- Packed bitset 35 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask35 : Nat := sunMask% [
  "g34/bg11/7g16/bfffffb2g65/efffeg356/eg20/df7fffffffffeffeg10/eeg23/effeg12/bf7g23/bg10",
  "/7fffff7g10/b7bffff73fffff3g34/77g15/bfffffff7g17/7g11/7fffffffffeg12/5g16/ef7g21/e5ff",
  "fffdg23/dg23/6g10/bfbfffffffffb9bg28/dg11/bbg16/dffffbbffffb9fffeeg18/dg16/edg18/bffff",
  "fffffeeg40/abffffbabg14/daafffdg17/efefffffeg23/eg10/bg11/b3g40/bfffffb7g11/bfffffbg23",
  "/7g197/2g41/ag22/e7fffafag40/eeg39/dg32/7ffffffff9ff7g35/7g29/7g33/eeg34/eeffffff7g21/",
  "eg10/efefffffeg23/e7g153/bf7fffffffffbf7ffffffffefbeg10/7g17/3ffffb7ffffff7g10/efffeff",
  "fffdg11/ef67g28/2eg154/d3g10/eg41/aag11/bg16/affffffeg40/e6g21/ee7g46/77fffff7g21/efeg",
  "16/eg16/efeffffeeg10/d7g10/9g12/bffffffffdfdfffff7g11/77fffff3ff9g13/5g48/7fffffbg74/b",
  "g35/eg134/eg38/effeg23/3fffffffffbfbg29/afffbfbg29/eg27/bfffffff7fffffeg176/dbg28/bbg1",
  "0/9g11/dg42/bg37/7ffffffffeffeffffffffdg41/cfffffdfffffeg14/7g26/eff6g21/bfbfffffffffb",
  "bbg57/bbg17/efffffeg10/bg12/bbg10/dg35/dfffff5g11/7fffffffffdg17/dfdg47/7fffffffffbfdg",
  "23/bg29/3g77/3g209/77g22/7g23/77g23/7ffff7f"]

/-- Packed bitset 36 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask36 : Nat := sunMask% [
  "g34/3g11/7g16/b6ffffb2fffeeefffff3g11/afffeeg36/7fffeg311/affbg41/efffffaffafaag20/eff",
  "effffffffefeaffffcfffag17/effbfffffffffbf3g23/bg10/7fffff77fffffffffb7bffff73fffff3fff",
  "f7g10/bg18/73g15/b7fffff77g17/7ffffdffffe67fffffffffef7g10/5fffff57fffffffffef7fffff7f",
  "ffeffffffdffffe5ffffecg17/cfffff57g10/77ffffdfffff6g10/bf3ff9f9fffbb9bg20/dfdfffffd7g1",
  "0/b2fffbf2ffffffffdfdfffca9fff9b9fffcefeg16/deffaff2ffffd2ffffdfffeffeg11/bg51/bbbfffb",
  "bbffffffffdfdfffdbbfffdg17/dfdbg22/dg16/bdffffbffffff6g11/3g17/dg10/baffffb6g11/3fffff",
  "3fffffcg17/5fffff6ffffbffffff7g11/eg165/ef2g40/aag22/a3fffafaffffeg18/7fffaafffffb7g27",
  "/9f9fffbf9fffffffffdff7g29/7ffffffffbff7ff9fdfffdfdg21/dff7ffffd7fffff7ffffd7g10/b7g10",
  "/d7g21/ef6ffffffffdg24/efffffff7ffdfffffcedfffdfdfffceg10/cfc7fffeeefffffeffffdeffffff",
  "ffefe6g152/bbf7fffbbffffbf3ffffffffbf37g10/7g17/3bfffb7bffbfb3g14/bfbfffdg13/77fffffff",
  "fbbffffff7ffffff7ffff33g154/dbg52/aaffffafffffaag16/affffffeg10/caffffdg11/dg11/eag14/",
  "dffffffee7g29/6g16/77fffff7g14/dffffffefeffffffffdf6ffffe66fffef6ffff77g20/bfd7fffffff",
  "fbf9fffffffffbff3ffffffffdf5fffff77g10/77fffff3ffbfffffbfbfffdf5g21/dfdfffff77fffff7g1",
  "0/57ffffbbg20/bfbg29/eg10/eefffffffffbg11/eeeg21/efffffffefffaeffffffefffffffffefag168",
  "/3fffffffffaf2g27/afafffaf2fffeg11/eg11/efeg11/3fffff7fffffffffbf7fffff7fffffeg164/eeg",
  "10/cg36/effffaeg10/cefffffag16/dg11/eafffffbg28/dffffffff7ffffffffeff6ffffffffdfffffff",
  "feg17/7ffffffffdfffffcfffffdfffffcffeffffffffcff6ffffffffeffeg11/7ffeff6g16/bffffbfbff",
  "fffffffbbbg40/aeffffbg10/bbg17/eeffffeefffffffffbfbg11/bg10/dg10/e6g23/dfffff4g11/6g10",
  "/effffdffffffeffffdecfffdeg17/e6ffffeffffff5g11/6g11/dg21/bf7g17/5g11/7g15/dfdg29/5fff",
  "ff7g11/7g11/7g161/dg17/77g28/77g16/5fffff7g23/57fffff7g10/dfffff7fffff7f"]

/-- Packed bitset 37 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask37 : Nat := sunMask% [
  "g46/7g16/bfffffb6ffffeg22/eeg40/eg356/efffffefffffeg20/effeffffffffefeeffffcg21/eg12/b",
  "f7g34/7fffff7g10/b7bffff73fffff3g15/bg18/77g15/b7ffffff7g17/7ffffdffffef7fffffffffeg12",
  "/5g16/ef7fffff7g15/e5fffffdg17/dfffff57g10/77g10/6g10/bf3ffffdffffbdbg41/2g16/dffffaff",
  "ffffdg23/dg11/d2ffffdg18/bg51/bfbfffbfbg14/dbffffdg17/dfdg40/bdffffbffffff7g29/dg10/bf",
  "ffffb7g17/7g23/7fffff7g191/6g40/ag23/a7fffefeffffeg30/7g27/bfdg15/dg32/7ffffffffbff7ff",
  "ffdfffdfdg21/dff7ffffd7g10/dg12/7g10/dg22/eg10/dg24/efffffff7ffffffffdedfffffffffceg10",
  "/cfcffffeeg23/e7g153/bf7fffffffffbf3g22/7g17/7bfffb7bffbff3g34/77g16/7g11/7bg154/dg54/",
  "bg11/bg34/dfffffdg11/dg12/bg21/ee7g46/77fffff7g21/efeg15/e67g10/77g20/bfd7g10/dg21/df5",
  "fffff7g11/77fffff3ffbg13/5g21/dfdfffff77g17/7fffffbg74/bg11/efeg21/efffffffeg11/eg180/",
  "3fffffffffag31/afffaf2fffeg23/efeg11/7fffff7g11/7fffff7fffffeg176/cg41/bg11/cffffffbg1",
  "6/dg47/dffffffff7ffffffffeg11/dg26/7g14/cfffffdfffffcg11/dff7g26/eff6g21/bfbfffffffffb",
  "g59/bg24/eg24/bg10/dg11/7g23/dg17/7g27/dfdg23/7g11/5g11/7g11/dg41/5g11/7g47/5fffff7g11",
  "/7g11/7g161/dg47/77g22/7g23/57g28/7f"]

/-- Packed bitset 38 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask38 : Nat := sunMask% [
  "g585/bf3g23/bg10/7fffff7g10/b7bffff73fffff3g15/bg18/77g22/77g29/7g22/7g16/ef7fffff7g15",
  "/e7ffffeeg17/efffff77g38/dfdfffffdg21/dfdfffffdg29/dfffcfdfffffdfffceg22/eg13/dg18/bg5",
  "1/bfbfffbfbg14/dfffffdg17/dffbg22/dg29/7g29/dg17/7g41/5fffff7g189/ef6g65/7fffefeg63/9f",
  "dfffbfdfffffffffdg32/7ffffffffbfffffffdfffdfdg21/dff7fffff7fffff7g51/eg10/dg24/effffff",
  "f7ffffffffeedfffdfdfffceg10/cff7fffeeg178/bf7fffbfffffff3g40/7ffffb7bfffff3g45/bg229/b",
  "g11/bg34/dbg44/dffffffff7g46/77fffff7g14/dg19/7fffff66fffff7g26/bff7ffffffffbg11/bffbf",
  "fffffffdg20/7fffff3ffbg11/dg23/dffffffff7fffff7g11/7g26/bg42/eefffffffffbg35/efffffffe",
  "fffeeg187/3fffffffffafag27/afffffaf3g41/3g243/effffaeg10/cefffffag16/dg11/eag34/dfffff",
  "fff7g20/dg26/7g14/cfffffdfffffdg14/7ffffffffeffeg11/7g29/bfffffffffbfbg57/bg18/efffffe",
  "g47/7g23/dg45/dfdfffdg19/7g77/dg59/5g191/dg47/77g22/7g23/57g22/7fffffff"]

/-- Packed bitset 39 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask39 : Nat := sunMask% [
  "g585/bf7g23/bg10/7fffff7g10/b7bffff73fffff7ffff7g29/77g15/bfffffff7g39/eg12/5g16/ef7ff",
  "fff7g15/e5fffffdg17/efffffdg23/6g21/bb9g29/dg11/bg17/dfffebbffffb9fffeeg18/dg17/dg18/b",
  "g51/bbbffffbbg10/dfffdbbfffdg20/bg39/bfffffbffffffeg40/baffffb6g11/3g29/7g29/eg165/efa",
  "g41/ag22/e7fffafaffffeg58/bg17/dg32/7g20/dfdg24/7ffffdg24/7g44/dg32/7g10/dfffdfdg48/7g",
  "153/bf7fffffffffbfbffffffffbfbg29/3ffffb7bfffff7g14/bfbg17/77g28/3bg154/dg53/aag11/eg1",
  "6/ag23/dg23/eeg21/eeg30/6g16/77fffff7g21/efeg16/eg35/d7g10/9fffffffffbffbffffffffdf5ff",
  "fff77g10/77fffff3g16/5g47/d7ffffbbg20/bg290/bfffffffffbfag29/afffbfbg29/eg41/eg230/dff",
  "ffffbg64/dg17/effeffffffffdffffffffeg32/cfffffdfffffdg14/7g26/eff6g21/bfbfffffffffbbbg",
  "40/eeffffbg10/bbg17/efffffeg10/bg13/bg10/dg35/dfffff5g11/7g27/dfdg47/7g53/dg11/7g77/7g",
  "209/77g22/7g23/77g28/7f"]

/-- Packed bitset 40 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask40 : Nat := sunMask% [
  "g585/bfbg23/bg10/7fffff7g11/7fffff7bg10/7g29/7g23/7g28/eg24/7fffff7g12/7fffff7g15/efff",
  "ffeeg63/bfbfffbb9g23/dfffffdg29/dfffeb9fffbb9fffeeg22/ag13/dg18/bg51/bbbfffbfbffffffff",
  "dfdfffdfffffdg20/bg22/dg16/bfffffbg53/b7g11/3g29/7fffff7ffffbg184/efbg41/ag27/afag63/9",
  "f9g15/dg32/7g14/9fffffdfdg24/7fffff7fffff7g62/dg43/dfffdfdfffdg198/bf7fffffffffbfbffff",
  "ffffbg31/7ffffb7bg50/bbg13/7g214/aag28/ag17/ebg83/6g16/77g46/66fffff7g29/7ffffffffbg11",
  "/bffbffffffffdffffffff7g11/7fffff3ffffffffbg38/7fffff7g11/7g26/bfbg29/eg57/efffffffeff",
  "feeg187/bfffffffffbfag27/bfffffbfbg309/bg29/bg34/dg29/dffffffffeg26/dfffffcfffffdfffff",
  "dg14/6g23/7g22/bffffbfbfffffffffbfbg46/bg10/bbg17/eeffffeg71/dfffff4g11/eg27/dedg22/e6",
  "ffffeg72/dg251/dg47/77g16/5g29/77g22/7fffffff"]

/-- Packed bitset 41 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask41 : Nat := sunMask% [
  "ffffff20f3f0f4f6f404cff010c2f404c2f288eaf822f6f291fff144c6f4f4c7fe48c2f1f3e2f200caf501",
  "c2ff02c2ff6fe6f600effff4c6feg24/38c2ffffffffafd309g24/99dbfb81d201c0cf0111d331f0c20fff",
  "fffff2e2a300ca05f0c20f02c6056fc64500ef0ff9e2fbfff3330fc309ffffff99dbdb18e2f1g13/0f2900",
  "0df4000d2129fdaf899dbb9a0d2a088db8f00d220f0d30244df45f3faaf22f36600d61f22f226ffd64433f",
  "f3ff2d28eaffaba4fd644ffffff33f37319f3f1fffffff89bb8f98a88f88f98faaabefd9bf9f88a88f89f8",
  "8f8fb88faaaaaf8aa8af88ac9faaaeafcaa8cfffffffececffffeccffaf8ffacb8afffaaaffcecffffffff",
  "9dbdbf89af8ffffff229b41f2af62848ff2888a502c8af0b9bbf9009a40919b53fffffff08a4240fa41f3b",
  "bf300ca44108a4f828f4f6fce4404af4fffea4a2fff62afbfeaffffff919b535ddef4ffffff22bb23f3bfb",
  "322af232aaf73ffffffbbbbbbf2ff63faab33f6ff23f2ab236aaaa3faaaaf32aa2722aa2f22ea676fee6ff",
  "ffffffbea2b2ffa23g13/bbbfb3faaf3ffffff75d775f4c67444cf554ff65444cff4cccedcf5df54c6cf54",
  "c4c674f6c6d644c675f6e6f644c65444c65f46c6546fc65457ff7fffffffeffffe6fef76ffffff55d757fc",
  "c6f4ffffff339311f5d75533bf33f993d11593f199bb9f33b333959311139331f19313599351fbbfbf1993",
  "17319fff9393f5ffdfdd15bf1ff1d31b7ff7339f93f5ffffff1193531993f1ffffff3f9311f5b311d5df55",
  "119f511593f5f99bb9ffffff919311119331f993935f9351f3b3b311931511931f139395fff75591bf1ff5",
  "d71b3ff33b1fdb19ffffff999bfb599bf1ffffffafb308f0a30080af20c4ef5485a3f088abc880b300ffa3",
  "0080a322f0a302c0a301faafaaffffff82a30f93b3fdefe7668ffffff0e3faffffff8fa304g24/389f02f0",
  "8f40108f00128f10f48ff0988faf32fff2998f8818af20f0cf02fffffff7bff3308f0410ff0f32af26ffcf",
  "44d8ff8ff0cf0e3ffff21f9f11ffffff9f9fdb998ff8ffffffb19bb5ff9b95119f9711df95159bf5999b9d",
  "f19bf5919f95999ffdf19bf7519b95f3bbbf119bd511dbdfffffff7fdff511bf9ff3db9f3ffbb7g12/73ff",
  "f75fdff5ffffff309380ffffff119f9100829004f2f4888a88009280919391888fa8f082c258829ff2e3a3",
  "0f828400828f22a2846fcec4ccefdff2c2fb2ff2ef0f8a80ffffff999bdb3882f2g150/219b20f8aaa8f0c",
  "f2022a27224afff988aa9009220c083304cc665f4c6664f8221f2f3a2888aad00f22f46e6766fc66402af2",
  "ff0c22a2fff224f82a8ffffff5393735cc7f5g150/b9fb9ff8fa8afcfffe88fa9a8cfafaeafaaa88fa8aa8",
  "ff8a9dfbbbf8fa8ac8facbfafafac8fa8e8ffe9f8afaafeffecf88ff8ff8fa8bbffbbbg12/b9fbdb98fafa",
  "ffffff3fd311f4c64400cff000c21006c2f088ca88ffffffc0c30201c230ffffff44c645f2e2a200f20c00",
  "c20f4fc205efcecc22ef2ff2f20afff6661fd311ffffff11df5b99c2f8ffffffa09700f08600808f00ccf6",
  "558486f0889f9880d600888f00c4f675f4c646c08641f2a6a3888e8cecd64fc2ff44efc64f80ff8ff0d60f",
  "bffe228f8e8affffff93f753d886f8fffffff2f7e2f2a6a2f2afa2f2a6b2f6a6f2fbaeaaf2ffa2faa7a2f2",
  "b6a2f6e6e7f2a6ebf7b7b7ffa7a6fffffffaa6fffffffff2bfeff2e6baffffe2ffe6e6ffffffffbffffaae",
  "feg150/289380fcc6ff488f9208f2900c82f1c88a8c8c9f84999f91089aa0f8c28248c2f1faaaab09a2840",
  "8828f0a828c6fe6e609af8ff9d3dbffffff0f8280g12/988bfcffffff2f9300f08600008f1000c2100482f",
  "1999bb9009a00808300048220g13/bbbb3aafaae00e20f0aa2046fc64401af0ff0c20a2ff2220f8200ffff",
  "ff1193731882f0ffffff209308ffc24810cf08c88a98ffffff889a8800d208f0832f429228ffffff63a22f",
  "f3a2aa888fac08820f62aa2e6fe66e00ff0fffcf4afff22aff8208ffffff55f77f1882f9ffffffffd74fff",
  "ceccf7ff64ffffffffd7ffffeeeff7d744ffcfecf7f664fffffff7e655f7f7f7ffcecff7c64ff7c744ffd6",
  "44f7ef4ff7d64efffeeeffc66efffffff7d757ffc6fcffffffaf9b88ff8f180faf0a0f8a180f8af88f8a88",
  "0ffafc9fbb99ffaa38ffffff4f8a09ffbbbb2f8e0c0f8aff0f8a0d6fee6e8faf8fffce4e2ffaaa0f8a28g1",
  "2/1f8afcg13/59ff9559f1b77b33b5593f9dd9b99559b99f5931955933df59f9b55d319ffb3bb55d7fdf7b",
  "fff57d31d7fd7fd55bf1ffddb9bfff33b7f9319ffffff55b35b5f93f9ffffffe4d744f88bc8808f4280835",
  "88ffff0f88fca88f3c0808741828360fffffff4c74ffaa3e2f08344ffffff8e8344eff74480af4ff0c34af",
  "fffff8fc340ffffffbf935f9c83f4ffffff2fd3f1ffc6f50fdf0144e65504c2f189ca9988fa89ffffff00c",
  "221f8c30350c301f3e2a30fcf0580f25f22e227ffe6f580ef0ff1d31b2ff2230fcf49ffffff33f37318c2f",
  "1fffffff59b35f1931155df555f93115dd3f1df9b9fd9dbf9d19311f59331f3b33751931ff3b3b35593155",
  "1933f579f157fd77f51bf1ff1d39bffffffffd755ffffff5f935b5db7f9"]

/-- Packed bitset 42 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask42 : Nat := sunMask% [
  "ffffff20d3f0f4c6f400cff000c2f004c2f088caf822f2f291dff144c6f4f4c6f640c2f1f2e2f200c2f400",
  "c2ff02c2ff6fe6f600effff4c6feg24/18c2ffffffff2fd301g24/99dbf900d20180cf0111d331f0c20fff",
  "fffff2e2a300c205f0c20f02c2056fc64500ef0ff0c2fb3ff3330fc201ffffff99dbdb18c2f1g13/0d2000",
  "0df0000d2108cdaf899db9900d20088db8f00d220f0d20244df45f2f2af22f22600d20f22f2266fd64433f",
  "f3ff0d20aaffaaa4fd644ffffff33f37319d3f1fffffff89b88f88a88f88f88faaabafd9bf9f88a88f89f8",
  "8f8fb88faaaaaf88a8af88a89faaaaaf88a8cfffffffececffffeccffaf8ff8ca8afffaaaffcecffffffff",
  "99bdbf88af8ffffff209b40f2af62008ff0008a50048af0999bd9009a40919b51fffffff08a4240fa41f3b",
  "bf3008a44008a4f028f4f6fce4400af4fffca4a2fff62afafeaffffff119b535ccef4ffffff22bb23f3bb3",
  "322af2322af33ffffffbbbbbbf2bf23a2ab23f2af23f2aa2362aa23f2aaaf22aa2722aa2f22aa276fee67f",
  "ffffff2ea2b2ffa23g12/bbbbfb3aaaf3ffffff75d755f4c65444cf544fc65444cff4cccedcf4df54c4c75",
  "444c674f4c65644c655f6e6f644c65444c65f46c6546fc65455ff5fffffffeffefe6fef76ffffff55d7575",
  "cc6f4ffffff319311f5d75533bf33f193111593f1999b9f33b333919311119331f19313519311f3bfbf119",
  "315119fff1393f5ffdfdd11bf1ff1d31b3ff3331f93f1ffffff1193531993f1ffffff3f9311f1931155df5",
  "5119f111593f1999b99ffffff919311119331f193135f9311f3b3b311931511931f1393157fd75511bf1ff",
  "1d31b3ff3331f9311ffffff999bdb1993f1ffffffafb300f0a30080af00c4e75484a3f088ab8880b300ffa",
  "30080a320f0a302c0a301faabaaffffff80a30f93b3f5efe7668ffffff0e3faffffff8fa300g24/309f00f",
  "08f00108f00108f10f48ff0988f8f32bff2988f88108f20f08f02fffffff3bfb3108f0410ff0f32af267fc",
  "f4498ff8ff0cf0a3ffff21f9f11ffffff999fdb188ff0ffffff319b95ff9b95119f95119b95159bf5999b9",
  "df19bf5919b95999bbdf19bf7519b95f3bbb7119b95119b9fffffff7fdfd511bf9ff1db9f3ffbb7g12/33b",
  "bf75ddff5ffffff209380ffffff119f9100829004f2f0888a88009280919391888fa8f0828240828ff2a2a",
  "20f828400828f0282846fc6c4ccefcff0c2fa2ff2af0f8280ffffff999bdb1882f0g150/209320f88aa8f0",
  "8f2022a232048fff888aa800922080832044c664f4c6664f8221f2a2a2888aac00f22f46c6646fc66400af",
  "2ff0c22a2fff220f8220ffffff1193735cc6f4g150/b9fb9bf8fa8accfffe88fa9a8cfafaaafaaa88fa8a8",
  "8fb8a99fbbbf8fa8ac8fa8bfafafa88fa8e8ffa8f8afa8eeffece88ff8ff8fa8abffbbbg12/99fbdb98faf",
  "affffff3fd311f4c64400cff000c21004c2f088ca88ffffff80c30000c220ffffff44c645f2e2a200c2040",
  "0c20f0fc204efcecc22ef2ff0f20a6ff6661fd311ffffff11df5318c2f0ffffffa09700f08600808f00c4c",
  "6548486f0888e88809600808700c4c664f4c646c08601f2a6a2888e8cc4c64f82ff04efc64f80ff0ff0c60",
  "faff6228f8e88ffffff91f7539886f0fffffff2b7a2f2a6a2f2afa2f2a6b2f6a6f2faaeaaf2bfa2f2a7a2f",
  "2a6a2f6e6e6f2a6a3f3b7b3ffa6a6fffffff2a6fffffffff2afaff2e6aaffffa2ffe6e6fffffffbbffbfaa",
  "efag150/289380fcc6ff088f8008f2900c82f0888a88089f80999f910882a0f882824882f1faaaaa088284",
  "08828f0a82846fe6e608af8ff9d39bffffff0f8280g12/988af8ffffff2f9300f08200008f000082100482",
  "f0999b99009200808300008220g13/3b3b3aaaaae00820f0282046fc64400af0ff0c20a2ff2220f8200fff",
  "fff1193531882f0ffffff209308ff8208008f08888a98ffffff888a88009208f0830f008228ffffff62a22",
  "bf2a2aa888f8c00820f22a22e6fe66e00af0fffcf0afff22aff8208ffffff55d75f1882f8fffffff7d74ff",
  "fceccf7cf44fffffff7d7ffffeeeef7d644ffcfccf7c664fffffff7c645f7f7f7f7c64ff7c64ff7c644ffc",
  "644f7ef4ff7c64efffeeeffc644fffffff7d757ffc6f4ffffffaf9b88ff8f080f8f080f8a180f8af88f8a8",
  "80f9af89f9b19ff8a28ffffff4f8a09ffbbbb0f8a0c0f8aff0f8a0c6fee6e8faf8fffce4e2ffa2a0f8a08g",
  "12/1f8af8g13/59ff9559f1977b33b5593f9dd9b99559319d59319559339f59f1b559319f7b3bb55d7fd77",
  "bfff57931d7fd7fd55bf1ffddb9b7ff33b5f9319ffffff55935b5d93f9ffffffe4d744f88bc8808f408083",
  "508ffff0f88bc8809340808340808360ffffffc4c74ff2a3e2f08344ffffff828344eff74480af4ff0c34a",
  "ffffff8f8340ffffff9f935f9883f0ffffff2fd3f1ffc6f50fcf0144c65504c2f188ca8988da89ffffff00",
  "c221f0c20340c201f2e2a30fcf0500f20f22e2276fc6f500ef0ff1d31b2ff2230fcf01ffffff33f37318c2",
  "f1ffffff719311f1931155df555f93115593f1d99b9fd99bf9d19311519331f3b33351931ff3b3b3519315",
  "51931f539f157fd75f51bf1ff1d31bffffff5fd755ffffff5f93535993f1"]

/-- Packed bitset 43 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask43 : Nat := sunMask% [
  "ffffff20f3f0f4f6f404cff010c2f404c2f288eaf822f6f291fff144c6f4f4c7fe40c2f1f3e2f200c2f501",
  "c2ff02c2ff6fe6f600effff4c6feg24/38c2ffffffff2fd309g24/99dbfb01d201c0cf0111d331f0c20fff",
  "fffff2e2a300c205f0c20f02c6056fc64500ef0ff1e2fbfff3330fc309ffffff99dbdb18e2f1g13/0f2900",
  "0df4000d2129fdaf899dbb920d2a088db8f00d220f0d30244df45f3f2af22f36600d61f22f226ffd64433f",
  "f3ff2d28eaffaba4fd644ffffff33f37319f3f1fffffff89bb8f98a88f88f98faaabefd9bf9f88a88f89f8",
  "8f8fb88faaaaaf8aa8af88ac9faaaeafcaa8cfffffffececffffeccffaf8ffacb8afffaaaffcecffffffff",
  "9dbdbf89af8ffffff229b41f2af62048ff2008a50248af0b9bbf9009a40919b53fffffff08a4240fa41f3b",
  "bf300ca44108a4f028f4f6fce4404af4fffea4a2fff62afbfeaffffff119b535ddef4ffffff22bb23f3bfb",
  "322af2322af73ffffffbbbbbbf2ff63f2ab33f6ff23f2ab2362aaa3f2aaaf32aa2722aa2f22ea676fee6ff",
  "ffffff3ea2b2ffa23g13/bbbfb3faaf3ffffff75d775f4c67444cf554ff65444cff4cccedcf5df54c6cf54",
  "44c674f6c6d644c675f6e6f644c65444c65f46c6546fc65457ff7fffffffeffffe6fef76ffffff55d757fc",
  "c6f4ffffff339311f5d75533bf33f193d11593f199bb9f33b333959311139331f19313519351f3bfbf1193",
  "17319fff1393f5ffdfdd15bf1ff1d31b7ff7331f93f5ffffff1193531993f1ffffff3f9311f5b31155df55",
  "119f511593f5f99bb9ffffff919311119331f193935f9351f3b3b311931511931f139395fff75511bf1ff5",
  "d71b3ff33b1fdb19ffffff999bfb599bf1ffffffafb308f0a30080af20c4e75485a3f088abc880b300ffa3",
  "0080a322f0a302c0a301faafaaffffff82a30f93b3fdefe7668ffffff0e3faffffff8fa304g24/309f02f0",
  "8f40108f00128f10f48ff0988faf32fff2998f8810af20f0cf02fffffff7bff3308f0410ff0f32af26ffcf",
  "44d8ff8ff0cf0e3ffff21f9f11ffffff9f9fdb198ff8ffffff319bb5ff9b95119f9711df95159bf5999b9d",
  "f19bf5919f95999ffdf19bf7519b95f3bbbf119bd511dbdfffffff7fdff511bf9ff3db9f3ffbb7g12/73ff",
  "f75fdff5ffffff309380ffffff119f9100829004f2f4888a88009280919391888fa8f082c250829ff2e3a3",
  "0f828400828f22a2846fcec4ccefdff2c2fb2ff2ef0f8a80ffffff999bdb3882f2g150/219320f8aaa8f0c",
  "f2022a27224afff988aa9009220c0833044c665f4c6664f8221f2f3a2888aad00f22f46e6766fc66402af2",
  "ff0c22a2fff224f82a8ffffff5393735cc7f5g150/b9fb9ff8fa8afcfffe88fa9a8cfafaeafaaa88fa8aa8",
  "ff8a9dfbbbf8fa8ac8facbfafafac8fa8e8ffe9f8afaafeffecf88ff8ff8fa8bbffbbbg12/b9fbdb98fafa",
  "ffffff3fd311f4c64400cff000c21006c2f088ca88ffffffc0c30201c230ffffff44c645f2e2a200f20c00",
  "c20f4fc205efcecc22ef2ff2f20afff6661fd311ffffff11df5b19c2f8ffffffa09700f08600808f00c4f6",
  "558486f0889f9880d600808700c4f675f4c646c08641f2a6a3888e8ce4d64fc2ff44efc64f80ff8ff0d60f",
  "bffe228f8e8affffff93f753d886f8fffffff2f7e2f2a6a2f2afa2f2a6b2f6a6f2fbaeaaf2ffa2f2a7a2f2",
  "b6a2f6e6e7f2a6ebf7b7b7ffa7a6fffffff2a6fffffffff2bfeff2e6baffffe2ffe6e6ffffffffbffffaae",
  "feg150/289380fcc6ff488f9208f2900c82f1c88a8c0c9f84999f910892a0f8c28248c2f1faaaab09a2840",
  "8828f0a828c6fe6e609af8ff9d3dbffffff0f8280g12/988bfcffffff2f9300f08600008f1000c2100482f",
  "1999bb9009200808300048220g13/3b3b3aafaae00e20f02a2046fc64401af0ff0c20a2ff2220f8200ffff",
  "ff1193731882f0ffffff209308ffc24810cf08c88a98ffffff889a8800d208f0832f429228ffffff63a22f",
  "f3a2aa888fac00820f62aa2e6fe66e00ff0fffcf4afff22aff8208ffffff55f77f1882f9fffffff7d74fff",
  "ceccf7ff64fffffff7d7ffffeeeff7d744ffcfecf7f664fffffff7e655f7f7f7ffcecff7c64ff7c744ffd6",
  "44f7ef4ff7d64efffeeeffc66efffffff7d757ffc6fcffffffaf9b88ff8f180faf0a0f8a180f8af88f8a88",
  "0ffafc9fbb99ffaa38ffffff4f8a09ffbbbb2f8e0c0f8aff0f8a0d6fee6e8faf8fffce4e2ffaaa0f8a28g1",
  "2/1f8afcg13/59ff9559f1b77b33b5593f9dd9b99559399f5931955933df59f9b55d319f7b3bb55d7fdf7b",
  "fff57d31d7fd7fd55bf1ffddb9bfff33b7f9319ffffff55b35b5f93f9ffffffe4d744f88bc8808f4280835",
  "88ffff0f88fca80f3c0808741828360fffffff4c74ff2a3e2f08344ffffff868344eff74480af4ff0c34af",
  "fffff8fc340ffffffbf935f9c83f4ffffff2fd3f1ffc6f50fdf0144e65504c2f189ca9988fa89ffffff00c",
  "221f0c30350c301f3e2a30fcf0500f25f22e227ffe6f500ef0ff1d31b2ff2230fcf49ffffff33f37318c2f",
  "1ffffff759335f1931155df555f931155d3f1df9b9fd9dbf9d19311f59331f3b33751931ff3b3b35593155",
  "1933f579f157fd77f51bf1ff1d39bffffffffd755ffffff5f935b5db7f9"]

/-- Packed bitset 44 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask44 : Nat := sunMask% [
  "fffffff0fffff7g12/eaffffdbffffefff66fefffdffffecceffffffff68faffffffff33g10/afdaff6fee",
  "fffffffffcceg38/effb5bg24/9ffffb8bfb9bccff57d9fbbbfbfbbffffffffbfbb3fffffffffb1fafffbf",
  "efff5g10/bffffff77eg36/5ffdg10/edfffffffdfffffe7fef6fdffdfeffefeffff7745ffdffffeff77ff",
  "7745fe5feffefefffe56g10/dfeffefe4ffff6g25/afbfeff9bbg10/abfff9bfffffffffa9fbffefffefaa",
  "abafffefffafadfffaafag15/efffffedefffffffacb9afffffffffefffffffffbdbdg13/6ffb53f3bf77f",
  "fffffff8f5ffefaffbfbffb23bb7fdfff57fffffff7bb73d8fadff3bbf3ffffff10ae5f8f9fdfefcedefff",
  "fffffea5a6fff76affffaffffffd19b53g12/66ff77f7fff7g10/7g14/6ff77feeg10/7fff76ffefffeeef",
  "f77ff77f6ee7feffeffffee7g13/6ffe77g30/75fff7f5dff7fffffffffedffeefffdfdfdff7dfd6ffffff",
  "fccefef7fef7ccg11/7ffd764cedfcfdedeffced6g12/effffe7g11/d5ffd7g15/b5ff5df5fffffffffdbd",
  "ff7fbffdfff9fffffffd5df5fbbffbffffb3f5dfb5fffffff3ffffff1dfff9fdbffffdfdffffffff9dbff7",
  "fff7g13/9fdb5g17/53f5bf5g14/79g15/dddfdfffffbbffbfb35fff5ff7ffb357ff17559f1fff9f9fffff",
  "57fffffffddf1bffff7ffffffbffffffdf9ffbg12/effb7af7ff37ffffffffef7ffffbffbfaffaa3ff32ff",
  "ff77aaabbaf3bb33fffffffaafbaffffffefab3fbfbfffefff76ffffffffebfbffffffeffff6g24/7fff76",
  "ffff77ffffffffef7fffefffffeg11/effeffeffffffff7g11/77fff777fff7ffffffeffff76g12/7ffff6",
  "7ffff7g25/3fbf7ff9b97ffffffffdf9fff9bfffffffff39bf7ddffdf999ffff3fbf7d9fb9fffbbff9fffd",
  "791dbdg12/7fffffffbdb9ffffff7g33/bdg15/8f9ff6faffdfefdf83baffd7dfd78b8fbbffbbfb7bffbff",
  "3fbf33ffff7028a9fafbabf6fced7ffffffffcafbeffeff8ffffbffffff9f9bdg157/61fb72fbfbbffffff",
  "fffea7ff6efff9fcfbb82db36c4cf76cccefffffeff4ffa3ff2ffb29bffbf64ffffeffefe6ffe7efffffff",
  "aea3affffff4ffaffffffffd3fbf3g157/bfbdff9g13/edffefaffffffbafafa9aecffde9dfbbffffbbbc8",
  "fadffafafafbg10/8ffaffefffdg11/9bg18/b9fbfbg12/7fffdfffdf7fffffffffde5ff7ffffffdfdffff",
  "ffff6df56ffdefeffffff46fe5ff6fef657ff5f57df5fcfdeffefdedefffffffefe5efffe767ffff7fffff",
  "fd7dg16/1ff53f3bf37g10/5ff79fff9fbf9b93df13dddf77fffffff7ff7fdffffff3bfb3bbffbffddfdg2",
  "0/9df1fffff779ffffbffffff9bff53g13/2fff2f3bfb7g13/6eeffffafbaf3ffb3feeff6fefefefffef7f",
  "2feffffbff7g31/aeebafffff6fffefeg168/e8g19/bfffecaffff8ffeae9ff6fffff7a8dafafbfafb68fa",
  "fffbaaff3bfff728faffefdeff6feef7fffffffddfffffffff6ffff2g168/6bfbfafffbg10/8affffffffb",
  "f9ffa2adafafccg15/7bfafffbaafeffffff288affefbafffffffeffffffffcffefffffffffafbfffffffd",
  "g24/dfdg15/dfffffeffff7dfffffcffefffffefffffff7ff5ff7fff7ffffdff7cfffffdfdeffdf7eg17/e",
  "fffffefffffff7df57g20/df9fffffffffcb9fffdbffffffbbffffffdfffdffffffeffffffcfff9ffffbbf",
  "ffffffdfdfffdfdb9fefeffeffffffffcfdeeffffedffbfbg44/bf3fff9fffdf9f9f57bffbffffffdd9fbf",
  "ffffffddffdfffbfff57fffff7ffffdfdfdfffdg10/ddf9bffff7f7g12/5fffbg13/dff5ffddfdffffffff",
  "fcfdfffffffff8fdabafffafeef77g19/aaffafbff57ffffffdfffdfffff57fffffff8cf5effffff9ffff2",
  "ffffffbg162/5ff77f5ffd7g10/5fffffffdfffdfffffffd5fff7fdfffff7ff777fffdff7fff7ffffff77f",
  "f7fffffdg14/dffdg12/7ffffffdfff5fffffff"]

/-- Packed bitset 45 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask45 : Nat := sunMask% [
  "fffffff0fffff7g12/eaffffdbffffefff66fefffdffffecceffffffff68faffffffff33g10/afdaff6fee",
  "fffffffffcceg38/effb5bg24/9ffffb8bfb9bccff57d9fbbbfbfbbffffffffbfbb3fffffffffb1fafffbf",
  "efff5g10/bffffff77eg36/5ffdg10/edfffffffdfffffe7fef6fdffdfeffefeffff7745ffdffffeff77ff",
  "7745fe5feffefefffe56g10/dfeffefe4ffff6g25/afbfeff9bbg10/abfff9bfffffffffa9fbffefffefaa",
  "abafffefffafadfffaafag15/efffffedefffffffacb9afffffffffefffffffffbdbdg13/6ffb53f3bf77f",
  "fffffff8f5ffefaffbfbffb23bb7fdfff57fffffff7bb73d8fadff3bbf3ffffff10ae5f8f9fdfefcedefff",
  "fffffea5a6fff76affffaffffffd19b53g12/66ff77f7fff7g10/7g14/6ff77feeg10/7fff76ffefffeeef",
  "f77ff77f6ee7feffeffffee7g13/6ffe77g30/75fff7f5dff7fffffffffedffeefffdfdfdff7dfd6ffffff",
  "fccefef7fef7ccg11/7ffd764cedfcfdedeffced6g12/effffe7g11/d5ffd7g12/7ffb5ff5df5fffffffff",
  "dbdff7fbffdfff9fffffffd5df5fbbffbffffb3f5dfb5fffffff3ffffff1dfff9fdbffffdfdffffffff9db",
  "ff7fff7g13/9fdb5g13/7fff53f5bf5g14/79g15/dddfdfffffbbffbfb35fff5ff7ffb357ff17559f1fff9",
  "f9fffff57fffffffddf1bffff7ffffffbffffffdf9ffbg12/effb7af7ff37ffffffffef7ffffbffbfaffaa",
  "3ff32ffff77aaabbaf3bb33fffffffaafbaffffffefab3fbfbfffefff76ffffffffebfbffffffeffff6g24",
  "/7fff76ffff77ffffffffef7fffefffffeg11/effeffeffffffff7g11/77fff777fff7ffffffeffff76g12",
  "/7ffff67ffff7g25/3fbf7ff9b97ffffffffdf9fff9bfffffffff39bf7ddffdf999ffff3fbf7d9fb9fffbb",
  "ff9fffd791dbdg12/7fffffffbdb9ffffff7g33/bdg15/8f9ff6faffdfefdf03baffd7dfd78b8fbbffbbfb",
  "7bffbff3fbf33ffff7028a9fafbabf6fced7ffffffffcafb6ffeff8ffffbffffff9f9bdg157/61fb72fbfb",
  "bfffffffffea7ff6efff9fcfbb02db36c4cf76cccefffffeff4ffa3ff2ffb29bffbf64ffffeffefe6ffe7e",
  "fffffffaea3affffff4ffaffffffffd3fbf3g157/bfbdff9g13/edffefaffffffbafafa9aecffde9dfbbff",
  "ffbbbc8fadffafafafbg10/8ffaffefffdg11/9bg18/b9fbfbg12/7fffdff7df7fffffffffde5ff7ffffff",
  "dfdffffffff6df56ffdefeffffff46fe5ff6fef657ff5f57df5fcfdeffefdedefffffffefe5efffe767fff",
  "f7ffffffd7dg16/1ff53f3bf37g10/5ff79fff9fbf9b93df13dddf77fffffff7ff7fdffffff3bfb3bbffbf",
  "fddfdg20/9df1fffff779ffffbffffff9bff53g13/2fff2f3bfb7g13/6eeffffafbaf3ffb3feeff6fefefe",
  "fffef7f2feffffbff7g31/aeebafffff6fffefeg168/68g19/bfffecaffff8ffeae9ff6fffff7a8dafafbf",
  "afb68fafffbaaff3bfff728faffefdeff6feef7fffffffddfffffffff6ffff2g168/6bfbfafffbg10/8aff",
  "ffffffbf9ffa2adafafccg15/7bfafffbaafeffffff288affefbafffffffeffffffffcffefffffffffafbf",
  "ffffffdg24/dfdg15/dfffffeffff7dfffffcffefffffefffffff7ff5ff7fff7ffffdff7cfffffdfdeffdf",
  "7eg17/efffffefffffff7df57g20/df9fffffffffcb9fffdbffffffbbffffffdfffdffffffeffffffcfff9",
  "ffffbbfffffffdfdfffdfdb9fefeffeffffffffcfdeeffffedffbfbg44/bf3fff9fffdf9f9f57bffbfffff",
  "fdd9fbfffffffddffdfffbfff57fffff7ffffdfdfdfffdg10/ddf9bffff7f7g12/5fffbg13/dff5ffddfdf",
  "ffffffffcfdfffffffff8fdabafffafeef77g19/aaffafbff57ffffffdfffdfffff57fffffff8cf5efffff",
  "f9ffff2ffffffbg162/5ff77f5ffd7g10/5fffffffdfffdfffffffd5fff7fdfffff7ff777fffdff7fff7ff",
  "ffff77ff7fffffdg14/dffdg12/7ffffffdfff5fffffff"]

/-- Packed bitset 46 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask46 : Nat := sunMask% [
  "g32/dfffffefff6ffeffffffffefceffffffff6ffeffffffff3bg10/effefffffeg53/bfbg24/9ffffbfff",
  "fffeeffffd9fbfffbg11/bfbf3fffffffffbffafffffeg22/7g40/dg19/dg10/6fdg14/7f55ffdg14/5g14",
  "/5g18/e5ffff6g25/afbfeff9bg16/9bfffffffffabg10/eaafafffffffaffffffaafag15/effffffdg22/",
  "eg30/7ffbg22/bfbffbf3bb7fdfff77fffffff7bbffddfffff3bbf3fffffff1bfff9g27/77g12/d19f77g4",
  "9/6ff77feg11/7ffff6ffefffeffff77ff77fffeffeffefffffe7g13/7fff77g60/dfdfdfffdfd6fffffff",
  "fcefefffeffcg15/df7fceffdffefefffedg13/eg17/dfffd7g15/b5ffdffdg16/bffdfffdfffffffd5ff5",
  "fbbfffffffbff7fffdfffffff3ffffff1ffffbffbffffffdg13/7fff7g13/9ffbg18/5bffbg17/9g26/bff",
  "ffff5fffdffffffb5fff5f559fffffffdfffff5g17/7g15/9g19/7eg21/bffbfaffaabg11/aabfafbfbfff",
  "ffffffaaffaffffffefebffbfffffefff7g53/7g21/efffffeg11/efffffeg21/7fff7f7g15/7g19/7g30/",
  "bfbffff9bdg16/bfffffffffb9bffffffff999ffffbfbffddffdfffffff9fffdf99dbg65/bg21/efafffff",
  "fdffffffff7ffff8b8ffbffbffffbfffff3fbf3fffff79b8bffaffaffefcedg13/effeg14/9f9bdg158/9f",
  "b72fbfbg20/9fcffba2fb76f5cff6cccefffffeff6ffefff2fff29bffff65fffffffeff6ffe7g19/5ffag1",
  "73/bg31/bfffffbfdfffffdfffffffbfffdfffffffbfbg55/dfbg22/dg23/dg10/6df76fffefeffffff66f",
  "efff7fff7ffffffd7dfffcffeffefdeg17/e7f7ffff7ffffffd7dg20/3ffbg17/bfffffbffbg11/7g20/bg",
  "44/7fffffbg25/efffbg19/eeffffffffbf7fff3ffeff7fefefffffefff7fffffffff7g41/7fffeg171/cg",
  "24/eaffffcfffaf9fffffffffeedafefffag14/3ffff7edfaffffffff6feeg25/eg169/bfbg26/bg12/cg1",
  "6/7bfefffbaaffffffff2baaffeffag29/afffffffffdg24/dg17/dfffffeg11/effeg32/cg11/dg26/eg3",
  "2/dg18/bg14/dg10/eg15/bffffffffdfdfffdffbffffeg20/edffffbg50/dfffdfdfdfd7g10/dddffffff",
  "fffddffdfffffff57g10/dfffdg23/7f7g33/5g27/9fdbffffffffef7g21/efffffff57g16/5g198/7ffff",
  "dg31/d5fff7fdfffff7ff7ffffffff7fff7ffffff77g39/7ffffffdg11/"]

/-- Packed bitset 47 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask47 : Nat := sunMask% [
  "g55/dg11/bg86/dg30/bfbffbffffffff9g17/bffbbg10/9g11/dg59/dg30/eg16/7g17/7fffffdg11/5g1",
  "8/eg31/efffeffffbg11/bg14/effbffefffffeg11/eg89/bff77g10/5g14/3ff7fffff7g20/3fff3fffff",
  "ff1ffdg11/dg17/77fffffbfffffff1fff3g23/7g10/7g14/6ff77g31/7fffff6g14/7g17/77g64/dg41/d",
  "fffffdg11/dg35/dg17/5ffdff5g11/dg11/9ffffffff7ff7ffbffffffff7fffff7g29/dg17/7g35/5ffff",
  "f7g56/7ffffffff5ff5g14/7g17/7g36/eg29/eg13/bg98/7fffff7g11/7g53/7g17/7g50/bffffffff9g1",
  "1/9g14/bg11/9g11/bffbg11/dff9ffdg83/9g11/dffffffff7fffffbg11/bffbff3fff3fffffffaff9g11",
  "/dg24/bg10/dg162/bffffbg23/bbg28/bfffffbbffffbg218/dg27/afefffafefffffdg17/efffag55/dg",
  "26/7g11/7g11/dffffffffeff7g14/6fffffefffeffff5g17/dg17/7ffffff7fffffff7g17/3ff7bfbff37",
  "g10/7g11/bbg10/7g11/7ffffffff3fff3fbffbg35/7ffffffbfffffffbfffbg22/bg29/bffffffffeg11/",
  "eg227/eg35/efff6fffffffeg29/cg39/6g169/bfffbg29/bfafffbg19/bfffffbg11/8g47/dg26/dg26/7",
  "g23/7ff7ff7fff7ffffdff7g14/7g24/eg10/57g34/9g41/bfffffbg42/efffffbg46/bg11/9ff7g11/dg2",
  "3/7g38/7g14/5fffbg16/5ffdffdg11/dg11/dbfefffafeg23/effffffffdg17/7g203/d7g31/7fffffdff",
  "ffffff7ffffffff7fff7fffffff7g39/7g18/"]

/-- Packed bitset 48 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask48 : Nat := sunMask% [
  "g38/eg17/cg12/bg28/eeg53/bfbg29/bg35/bfffffffffbg72/dg35/dffffffeffff7fffffdg11/7fffff",
  "5ffffffeffff7eg17/efffffeg34/bg39/afbag14/affag23/eg32/dfdg16/bf3ffbg31/7fffff7g11/7ff",
  "ffbffffbff3ffffffffbf7fffdfffffdg19/77g14/df77g52/7g22/eg17/e7ffffeffffff7g18/7g62/dfd",
  "fffdfdfffffffffcffefffeg18/dfffcfdfffdedeffcefeg17/eg16/dg21/dfdg23/9g11/7g10/b3ffffb5",
  "g15/dfffffdbffffdg19/7g17/5g21/bg17/bg19/dfffffbfffbfbfffff5g11/1fffbfffffff9g23/7g36/",
  "ag26/effbffff77ffffffffafbaffbfbfffffffffafbaffffffffaf3g93/eg17/eg31/7g11/7g52/bf7ff9",
  "b9g15/dg14/7ffffffffdffffffbg10/bfffffffdfffdfdg30/7g57/effffffdg15/cg20/7ffffffffcedf",
  "ffffffffceg17/eg16/dfdg160/bf3fffbbg21/dfbbg14/dg12/b7fffffb3g22/7g22/bg13/7g159/bg30/",
  "bbg21/bbffffbdffffffbg15/bg64/dg23/dg13/7ffffffeg10/7ffffff7g14/dg25/76fffff7ffffffffd",
  "g20/3ffbg17/bfffffbffbffdff7g26/bg11/dg32/7g17/7g20/bfbg21/eg24/efffffeffffbg48/eg197/",
  "ag23/bfafffafffffbfffffeg11/bg209/bg28/bg30/affffaeg10/8afffffag29/ag34/dfdg15/dfffffe",
  "fffffdg14/eg10/5g11/dfffcfffffdfdfffdf7eg17/efffffeffffffffdf57g22/bg16/bffffffbbg17/e",
  "g16/bg16/bbg24/eg64/dg29/dg21/dfdg23/7g63/bfdbg10/7g29/5g17/7g198/7ffffdg23/dg23/7g23/",
  "7g47/7fffffff"]

/-- Packed bitset 49 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask49 : Nat := sunMask% [
  "g38/eg17/cg41/eeg53/bfbg29/bffffbg10/bg17/bbbg10/9fffffbfffffdg59/dg10/edg35/7fffffdff",
  "ffeffffff7ffffedg10/e5g16/eg37/effffbg11/bg27/ag17/affbg34/bg21/dfdg23/7fffffffff8f7g1",
  "5/bb7fffff7g11/77fffaffffbbf3g14/9fffffcefeffffffffee7fffff76g14/9ff3g52/7g18/7fffefff",
  "feeg10/eeg12/7g70/eg10/dfdfffdg11/cffffffeg18/dfffcfdfffffdffffedg35/dg21/df5fffffffff",
  "dbdg11/9g11/7g11/7ffffb5g15/dffffffbffffdfdg10/bffffff7g180/affffbg21/affbg14/bg29/afb",
  "fffbg17/eg44/effff7g11/7fffffffffeg17/effffffff7g11/7g22/7eg51/bffffdb9fffffffffdf9g15",
  "/bbg10/9g18/bffffffdfffdbdg64/bg18/9fffffffffefdfffbbg10/9fffffbffbffffbffffbf3fffffff",
  "fefdfffbfbfffcedfffffffffeafffffefffffffbffffffff9fdg160/bfbfffbbg10/bg10/dfbbg14/dg12",
  "/bffffffbbffffbg40/bg173/bg17/eg37/bfffafffffbfag80/df7g11/7fffffffffdg13/7fffdg35/dg1",
  "9/7fffff76fffff7ffffffffdg20/bg26/bffbffdg29/bffbffffffffdg32/7fffffbg11/3g22/bg21/eg2",
  "4/efffffeg40/eeg11/eg202/cg17/dffffffeg10/eeg49/3g171/bg16/dag10/bfffffdbg23/bffffbg11",
  "/8affffbg17/eg12/ag34/dfdg21/efffffdg25/5g11/dfffdfffffdfdfffdf7eg23/eg10/57g32/ef9g41",
  "/9fffffbg17/dfffeg26/bg56/dfdg15/dg13/dg21/dfdg23/7g41/dfffffffffefdfffffffffafdbg32/a",
  "ffbffff5g11/dfffff7g203/dg11/5g35/77g28/dg41/7fffffff"]

/-- Packed bitset 50 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask50 : Nat := sunMask% [
  "fffffff2fffffcfff4fffffff5d3f7g13/6f7g23/bfffffffff2fbfffffffffbdbfffff7f6fffffffee7g7",
  "5/bfbbg10/bfffffbfffffffffbfbbbg10/9fffffbdffffddg16/bbfffb9dg31/dffd4f5ff55f5fe56g14/",
  "deg17/77effff5ffffefff7f77ffdd6dfffffffffd654fffffffff6fffffefeg31/abffeffcf9ff9df9bfe",
  "aabeg13/a9fbffaffbffffbffffabfafbfbfffaaefbg21/efeg10/bfffffffffcedffffffffddfdg20/aff",
  "72f7bffffd8e73g13/3bb7fffbb7g11/7ffbfafff3bbfbfffffff1fffffbdfffffeefeffffffffefffffff",
  "72ffbg10/19ff3g13/efffffffff7ffff77g19/efffffeeg11/ef7ffefefffffffffefefffffeg12/7g17/",
  "7g41/7fffdf5ffffeg16/df7fffff7fffc7ffffe6g17/e5fffd7dfffffdffff65g23/7g11/5g20/ddf5ff3",
  "bf3ffddbg22/bb3fff9ffffff77ffffb5fffbfbffbf3fff39ffffffbffffdfdffffffffbf3fffff7ffff93",
  "fffffffff99g22/dff5ff5df55ffdf57g33/7ffffff5ff7f7fff7f75ff5dffffffffdg16/7ffff77fffdff",
  "dfffffffdg18/bg10/5fff5g19/effffffafbfffbfffffafbbg19/3bfbffbffffffeffefffffffaeg13/b5",
  "g32/df54ffdf57fecf5g21/efffffefffffeg16/eff5g15/df54g49/bbfffffdf9ffdffdffddf9g14/b9bf",
  "ffbbfbfff9fffffbffffbff9ffffffffbfbdff9dbdg12/dg16/bg33/bffbfffffffbdf99ffee93g15/6fff",
  "3b3bfff9fffffb3fbfbff9ff2e7fbg16/dfffceddfffffffae2fffff6ffffaa9dffffffff9fdg162/bffff",
  "bfffffb9fffbfbg21/bg17/bbffffbbbfffbbffffbbg29/bbfffbbdg169/bfffffdg11/dfffbg13/afefff",
  "afffffffbfffffffbfffafffbfbfbfefafffffeg23/ag43/bfccf74f5dff1f7f73bg19/ae73fffc7g15/ae",
  "fbeffff1fffffffffdf9dffcfdcfffffffaf77ffff776ffd7f5fffffff5df5bg13/bbffbfdcf54fddfddfd",
  "f757g13/7d67fffaf3fffffffffe67fffff5ff2a6fbfafebfffd6dfffffdg22/e7eff9f9ffffffff3ff53g",
  "13/bfffffaffbffffffffeeeg15/affbfffe7bffff7ffffeefffafefffff7fffff7fffffffffbg17/ae6g1",
  "0/eeg171/abg10/9bff7fcf6f2g13/efffffbbfffffdffffff6fffffffffaaefbfbf6fff9d7g11/7f7ffff",
  "fffff7g10/8ef5g31/ddf5df39ff9f5f31bg14/9b3ffff33fff93g15/bfbbbfffffff1f3fffbfb9dfff7fd",
  "fffffffbffbfffffbbffdf5ffffffff3ff7bg13/bbffbffcf79ffdf39fc9afbg13/adabfffffffffb3ffff",
  "fffff3fb3ff3b3bbfeffbff992fffbffbfffef7fffffffffef7fffffffff823ffffffff5ff7g21/cfdff7f",
  "f7g20/7dg22/7fe5ff7fffffffedff7dfffffdfdfffde7g16/effffef7fffffffffdf7g15/bffaffeff8ff",
  "ff3bffaf1ag40/1fffbfbg17/ddffef7fffffffffefffffffbaffaffdg32/dff9ff9f1bffffbbg13/79g11",
  "/97ffffffbbffff9fffb7bff7f7g10/dfddg21/73bff971dfffffffdfffbg13/efffffcffdafdff5ffeffd",
  "ag13/efffffeg23/efffbfeffdg11/ddffff74fffffffeff7g11/ddg175/ddf55f5df55ffd757g19/7f77g",
  "10/77ffffffff7f7fff7f75ff7d7ffffdfdfffdf7g10/7g10/d775ffffffffdf5fffffff"]

/-- Packed bitset 51 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask51 : Nat := sunMask% [
  "fffffff2fffffcfff4fffffff5d3f7g13/2f7g23/bfffffffff2fbfffffffffbdbfffff7f6fffffffee7g7",
  "5/bfbbg10/bfffffbfffffffffbfbbbfffffffffb9ffbffbdffffddg16/bbfffb9dg31/dffd4f5ff55f5f6",
  "56g14/deg17/77ef7ff5ffffefff7f77ff5d6dfffffffffd654fffffffff6fffffefeg31/abffeffcf9ff9",
  "9f9bfeaabeg13/a9fbffaffbffffbffffabfafbfbfffaaafbg21/efeg10/bfffffffffcedffffffffddfdg",
  "20/aff72f7bffffd8a73g13/3bb7fffbb7g11/7ffbfafff3bbfbfffffff1fffffbdfffffeefeffffffffef",
  "ffffff72ffbg10/19ff3g13/efffffffff7ffff77g19/efffffeeg11/ef7ffefefffffffffefefffffeg12",
  "/7g11/7fffff77g40/7fffdf5ffff6g16/df7fffff7fffc7ffffe6g17/65fffd7dfffffdffff65g23/7g11",
  "/5g20/ddf5ff3bf3ffd9bg22/b33fff9ffffff77ffffb5fffbfbffbf3fff39ffffbfbffffdfdffffffffbf",
  "3fffff77fff93fffffffff19g22/dff5ff5df55ffdf57g33/7ffffff5ff7f7fff7f75ff5dffffffffdg16/",
  "7ffff77fffdffdfffffffdg18/bg10/5fff5g19/effffffafbfffbfffffafbbffffbg14/3bfbffbffffffe",
  "ffefffffffaeg11/bfb5g32/df54ffdf57fecf5g21/efffffefffffef7g14/eff5g15/df54g49/bbfffffd",
  "f9ffdffdffddf9g14/b9bfffbbfbfff9fffffbffffbff9ffffffffbfbdff9dbdg12/dg16/bg33/bffbffff",
  "fffb9f99f7a293g15/6fff3b3bfff9fffffb3fbfbff9ff2e3bbg16/dfffceddfffffffae2fffff6ffffaa9",
  "dffffffff9fdg162/bffffbfffffb9fffbfbg21/bbg16/bbffffbbbfffbbffffbbg29/bbfffbbdg169/bff",
  "fff9g11/dfbfbg13/afafffafffffffbfffffffbfffafffbfbfbfafafffffeg23/ag43/bfccf74f1dff1f7",
  "f733g19/2e73fffc7g15/aefbeffff1fffffffffdf9dffcfdcfffffffaf77ffff776ffd7f5fffffff1df5b",
  "g13/bbffbfdcf54fddfddfdf757g13/7d67fffaf3fffffffffe67fffff5ff2a6fbfafebfffd6dfffffdg22",
  "/e76ff9f9ffffffff3ff53g13/bfffffaffbfffffbffeeeg15/affbfffe7bffff7ffffe6fffafefffff7ff",
  "fff7fffffffffbg17/ae6g10/eeg171/abg10/9bff7fcf6f2g13/efffffbbfffff9ffffff6fffffffffaae",
  "fbfbf6fff997g11/7f7fffffffff7g10/86f5g31/ddf5df39ff9f5f31bg14/9b3ffff33fff93g15/bfbbbf",
  "fffbff1f3fffbfb9dfff7fdfffffffbffbfffffbbffd75ffffffff3ff7bg13/3bffbffcf79ffdf39fc9afb",
  "g13/adabfffffffffb3fffffffff3fb3ff3b3bbfaffbff992fffbffbfffef7fffffffffef7fffffffff823",
  "ffffffff5ff7g21/cfdff7ff7g20/7dg22/7fe5ff7fffffffedff7dfffffdfdfffde7g16/effffef7fffff",
  "ffffdf7g15/bffaffeff8ffbf3bffaf1ag40/1fffbfbg17/ddffef7fffffffffef7fffffbaffaffdg32/df",
  "f9ff9f1bffbfbbg13/79g11/97ffffffbbffff9fffb7bff7f7g10/dfddg21/73bff971dfffffffdfffbg13",
  "/efffffcffdafdff5ffeffdag13/efffffeg23/efffbfeffdg11/ddffff74fffffffeff7g11/ddg175/ddf",
  "55f5df55ffd757g19/7f77ffff7fffff77ffffffff7f7fff7f75ff7d7ffffdfdfffdf7g10/7g10/d775fff",
  "fffffdf5fffffff"]

/-- Packed bitset 52 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask52 : Nat := sunMask% [
  "fffffffefffffefff6g169/bffbg26/bffbbg10/bg29/bbg52/7g35/7g17/7g17/7g18/eg31/efffeffffb",
  "g11/bg14/effbffeg62/bg44/aff76g10/7g14/3ff7fffff7g20/3fffbg40/7eg13/1fff3g13/effffffff",
  "f7g25/eg23/eg11/eg20/7g17/7g71/7g35/7g17/7g35/7g20/dff7g35/7g17/7ffffffffbg29/bg50/7g5",
  "6/7fffff7ff7ff7g26/7fffff7ffffffdfffffffdg75/bg43/ag51/dg10/7g53/7g17/7g59/bg11/bg14/b",
  "g23/bffbffffffffbfffffbg32/bg53/bg20/7g15/bfbffbff2fffbg31/ag194/bg53/bfffffbbffffbg35",
  "/bbg181/dg29/afffffeg15/bfffffffbfffbfeg77/eff7g11/3g20/eff7g20/afffeffff3g26/aff7ffff",
  "f7ffffff5fffffff7g27/7g55/3fffbfaffbg36/eg13/bfffbg19/effbg29/bg20/eg41/eg185/eg35/eg8",
  "1/5g31/dg32/bg29/bbfffffffbg23/bffbffffffbg13/bfffbg23/dg25/ag23/3fffff3fffbfefffffbg4",
  "7/5g53/7g23/7ff7ff7g26/7g35/7g18/efffffcg10/3g41/3fffffbg23/7g17/bffffffdg46/bg41/bfff",
  "fffff7g38/7bfffffdfffffffdfffbg13/efffffcfffeg25/efffffeg23/efffffeg20/7ffffffffeff7g1",
  "2/dg178/75g31/7ff7g11/7ffffffff7fffff7fffff7g38/75g18/"]

/-- Packed bitset 53 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask53 : Nat := sunMask% [
  "fffffff6fffffefff6fffffff5fff7g13/6g35/2g107/bffbg26/bg14/bg30/bffffbg36/4fdff7ffdff76",
  "g34/7fffff7g11/7g17/74g17/eg43/dfffffffffeg13/eg21/eg67/dg23/aff7ff7ffffffff73g13/7ff7",
  "fffff7g66/eg41/7g25/eg20/7ffeg11/eg20/7g59/7fffff7g23/7g35/7g17/7g23/7g11/7g23/7ff7ff7",
  "g47/7fffffbffbg53/bg29/5ff7fffff77g40/7ff7fffff7g32/7g12/dg83/bg35/eg23/5g35/dffff7fff",
  "ff7g71/75g58/bffffffffdffbg14/bfffffbffbg14/bffbffffffffbg21/dg61/bfffffffff3g35/bfbff",
  "fff2g230/bfffffbffffffbg40/bg17/bg30/bffffbg188/dg17/afffffag23/bg83/eff74f5fffff7ff3b",
  "g19/aff3g20/afffeffff7g29/7g12/5fffffff5ff7g24/5fdfffffdfff7g43/3fffffbg39/eg13/3g35/e",
  "g41/eg239/dfffffefff6g13/eg57/7g23/7g35/dfffffffdfffbg16/bfffffbg20/bffbg35/bffffffbg1",
  "3/bfffbg23/dfffffffcfffbg13/ag23/3fffff3fffffeg53/5g29/7ff7g20/7g23/7ff7ff7g26/7g23/7g",
  "11/7g18/efffff8ffff7fffff3ag40/3fffffbg23/7g18/bg41/bffff3fffffbbg34/bbffffbffffffff7g",
  "39/bfffffdfffffffdfffbg19/efffafdg29/eg23/eg27/cg10/7g12/dg179/dfdg105/dg18/"]

/-- Packed bitset 54 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask54 : Nat := sunMask% [
  "fffffff7fffffffff5g61/7g21/7fffffffeg77/bfbbg10/bg30/9ffffffdffffdg22/bg36/dff7ffdg41/",
  "7fffffdffffffff7ff7ffdfedg10/e5g57/df9fffdf9g21/9fbg15/affbg46/bg21/dfdg20/bff77g25/3b",
  "b7fffff7g11/7ffbfag15/9ffffffdfffffeeg10/efffffff76g13/39ff3g23/7ffff7g26/eg12/effffff",
  "eg17/eg12/7g63/dfdffffeg16/dg11/cfffffeeg18/dfffdfdfffffdffffedg35/dg21/df5ff7ff7g41/7",
  "ffffb5g14/bdffffffbffffdfdffffffffbfbg11/bg10/dg161/bg10/5g36/bg29/bfbg21/eg47/df5fffd",
  "f5g33/efffffeg19/5g15/df5g51/bfffffdf9ffdffdg21/bbg10/9g13/9g14/ddbdg12/dg50/bffbfffff",
  "ffbdf9g33/9ffffffffbfbffbg23/dfffeedfffffffffeafffffeg16/9fdg167/bfffffbffffbg42/bg11/",
  "bg40/bg171/bg35/bfffffeg15/bfffag41/ag46/df7ff7dg28/eff7fffdg25/7fffffffffdfbdg13/aff7",
  "fffff76fffff7fffffff7df7bg13/bbffbffdff5fddg23/dg18/eg15/bffffffdg30/efeg13/bfffbg22/b",
  "g45/eefffefeg39/eeeg11/eg171/bg11/9g36/dffffffeg15/bfffff9g15/7g23/7g62/bb3fffff7fffbb",
  "g29/bfffffbbg14/bffbg11/7ffffffff3ff7bg13/bfffbffdffdffdffffffag15/bdbg10/bg10/3fbg15/",
  "99ag22/eg12/afffffffff5g24/dfdff7ff7g20/7dg22/7ff5g11/dfffdfffffdfdfffdf7g35/7g15/bffb",
  "fffffdffff3g47/9g24/dffef7g57/dffdff9f1g21/bg11/9g13/dffffffff7g12/dfddg22/7g14/dfffbg",
  "22/dffdff5g59/dg11/ddffff75fffffffeff7g191/d5f5ff5g26/7g14/7g17/dg11/dg41/7fffffff"]

/-- Packed bitset 55 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask55 : Nat := sunMask% [
  "g43/eg35/6g110/bg41/bg12/dg22/bg83/7g14/7ff7g17/7g59/bffdffbbg19/effbg18/ag46/bg47/7g2",
  "6/7ff7fffff7g11/7g68/7fff3g23/7g25/eg23/eg11/eg20/7g203/7fffff7g41/7fffff7g326/eg51/df",
  "fff77g55/eff7g17/76g58/bg53/bg30/dg65/9g41/bg43/eg194/bfffffb9g46/bg17/bg35/bg212/eg15",
  "/bg94/7ffffff7g25/eff7g29/7g26/eff7ffffff6fffff7fffffff7ff7bg23/5fdg99/eg13/7fff3g73/e",
  "g239/dfff7g19/eg57/7g23/7g64/3fffff7g59/bg11/7ffffffff7ff7bg23/dfffff9g19/eg35/eg53/7g",
  "32/7g20/7g23/7ff7g29/7g35/7g24/dffff7g47/3g29/7g60/dffff7g56/7g83/dg29/eg51/cfffffffef",
  "f7g319/"]

/-- Packed bitset 56 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask56 : Nat := sunMask% [
  "g153/bfbg29/bffffdfffffcffffbbbffffag22/e8ffffe9g29/cg11/dg23/9fffff5fffffdffffeffffff",
  "bg11/cg11/3fffffcg11/7ffffe9ffffeaffffe7g11/9ffffeffffffcg171/bbf3ffbf7fffffffff8f7fff",
  "8ffaffbffbffff7fffff77fffffffffe66fffa63ffffffffdf7fff8effff8fefffceg10/ee6effff66g16/",
  "77g26/ef77g22/7fffff77g11/7fffee7g14/eeefffeeefffeg65/cfdffffedg15/dfdfffffdfffcffffff",
  "eg16/dfdfffcfdfffeedfffceg22/eg13/dg21/df5fffff3fffdfdg11/9fffff7fffff7ffffbfffffb3fff",
  "fb5fffffffffdf5fffdfffffdbffffdg11/db9fffff7fffdbg12/5g159/bffbffff3fffafbbg11/affeffb",
  "g14/afaag26/afffffbg17/effag38/bfffffff7fffaf3fffff7fffffffffafbg15/afafffffag23/afffa",
  "fafffef7g51/bbffff9b9fffff97ffdfdfff9bg22/dffffffff7g14/9fffffdfdg21/dbbffffff7g35/7ff",
  "ffffffdfdfffffdffffefeffcfcfffdg11/cfeeffffeeg20/eedfffefcfffdefeffffffffcefffffeefffd",
  "fceg10/dg160/bf3ffbbbfffdf33ffbf7fffbfffff9fbbg11/7ffdfffffff77fffb73g15/bg10/df7g21/9",
  "bg13/7g159/bffffffdg10/edffffafag28/aafffacg22/aag17/8bg44/df7fffdff7ffdf7fffdfffffdfe",
  "g11/76ffdffeg10/77g20/dg19/6effff66ffdff7g26/bff3ffffffff9ff3ffffffffbffbff9ffbffdffff",
  "ffff7g11/7fffff3ffffffffbfffffdg23/dffffffff7ff9ffbg11/7g20/bfbfffbfbfffeeg10/eg13/eff",
  "fbfaffffeeg45/eeffffffefffeeeg186/7fffefffffafbg21/bfafffafffffbf3g15/bg23/bfbg11/3g17",
  "0/bbffffdfffffcfffffdeg10/bfffffdg12/bg11/bg16/8affffaag16/cg11/8ag34/dfdfffff77ffffff",
  "ffdfffffefefffdf5fffffeefffffeg10/57ffffffffdfdfffcfffffdfdfffdf7eg10/6effffffffcffeg1",
  "0/57g22/bffffffbffffbffffbfaffffabg17/efffffffffbbbg10/bg10/bbg17/eeg44/dfffffdf5fffff",
  "7g11/dfffffdfffff5g17/dg21/dfdg23/7fffdfdg35/dfffff5fffffdg11/dg11/77g28/5g11/dfffff7g",
  "23/deg171/bf7fffb9g11/5ffffbffffff9g12/7fffbfffffb37fffbg12/1g11/9fffff7g10/b9g23/7fff",
  "ffff"]

/-- Packed bitset 57 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask57 : Nat := sunMask% [
  "g304/dfffff5g59/7fffffdg23/dg184/bf3g23/bg10/7fffff7g11/7fffff73g10/7g29/7fffff77g16/7",
  "7g26/eff7g22/7g18/7fffff7g14/eeffffeeffffeg65/dfdg21/dfdfffffffffcffffffeg18/dfffcfdff",
  "feedfffceg22/eg13/dg21/dfdfffffbg40/bbffffbdg15/dfffffdbg16/dg25/dg315/ef7g33/eg35/eg6",
  "5/9f9fffffdfffffffffdg23/dffffffff7g20/dfdg21/dffffffff7g57/eg22/cg29/eedfffffdfffdeg1",
  "0/cffffffeg179/bf3fffbbfffdff3g32/dfffffff77fffb7bg15/bg35/bg13/7g214/bbffffdg41/9bg44",
  "/dfffffdff7ffffffffdg19/7ffffffeg10/77g20/dg19/7effff76fffff7g29/7ffffffffdg11/bffbfff",
  "fffffdg20/7fffff3g14/dg23/dffffffff7g17/7g22/bfffffbg40/eg46/eg11/eeg187/7fffffffffafb",
  "g21/bfafffafffffbf3g15/bg220/cg65/cafffffag16/cg11/aag34/dffffffff7ffffffffdg11/dg14/e",
  "g11/7g14/cfffffdfffffdffeg11/effffffffeffeg11/7g22/bffffffbfffffffffbfbg23/eg33/bbg18/",
  "eg50/df5g23/dg23/dg21/dfdg23/7g47/5g59/7g216/7ffffdg47/77g46/dg23/7fffffff"]

/-- Packed bitset 58 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask58 : Nat := sunMask% [
  "g153/bfbg29/bg15/bg29/e9ffffeg42/dg23/dfffffdg47/dg11/7ffffedffffefffffe7g11/dffffeg18",
  "6/7fffffffff8f7g17/7fffff7g11/7ffffag22/8fffffceg10/ee7fffff7g47/77g41/7fffef7g14/eeff",
  "ffeeffffeg65/dfdffffedg15/dg11/cffffffeg18/dfffcfdfffeedfffdeg36/dg21/df5fffff7fffdfdg",
  "11/9g23/7ffffb5g15/dfffffdbffffdg11/dbffffff7ffffbg12/5g159/bffbffff3fffbfbbg17/bg14/b",
  "g29/bfffffbg67/7fffff7fffff7fffffffffeg17/eg35/efffffff7g51/bbffffdb9fffffffffdfdg27/d",
  "g29/dfdg21/dbbg51/dfdfffffdfffffffffefdg15/cffeg26/eedfffefdfffdeg10/ceg24/dg160/bf3ff",
  "fbbfffff33g14/dfbg15/dg12/b77g15/bg12/7g22/bg13/7g159/bg18/dg35/bbfffadg22/ag18/9g45/d",
  "f7fffdff7ffff7fffffffffdg13/7fffdffeg10/77g20/dg25/7efffff7g29/3ffffffffdff7g14/9ffbg2",
  "3/7fffff3g14/dg23/dffffffff7fffffbg11/7g22/bg21/eg24/eg46/eeg11/eg187/7g35/efffeffffff",
  "f3g53/3g170/bbffffdfffffdfffffdg11/bfffffdg12/bg28/8affffag17/cg12/ag34/dfdfffff77g14/",
  "efffffdg14/eg10/5g11/dfffcfffffdfdfffdf7eg10/7g23/57g22/bffffffbffffbg30/eg10/bbg92/df",
  "5g17/dg29/dg21/dfdg23/7g41/dfffff5fffffdg11/dg41/5g11/dfffff7g203/dg11/5g11/dg23/77g28",
  "/dfffff7g11/dg23/7fffffff"]

/-- Packed bitset 59 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask59 : Nat := sunMask% [
  "g304/dfffffdg10/eg18/cg34/edg10/eg17/eg179/bfbg23/ag10/7fffff7g10/e6efffe6bg10/7g28/e6",
  "effffeeg16/7g27/eg25/7fffff77g11/7fffff7g14/eeffffeeefffeg67/dg23/dfffffdg29/dfffefdff",
  "fffdfffeeg22/eg13/dg70/bbffffbg12/dfffdfffffdg18/bg24/dg315/efbg41/ag27/afag63/9f9g15/",
  "dg47/9fffffdfdg88/efeffffffffdg41/eedfffffdfffdeg10/eeg13/eg173/7g52/77ffff7g66/7g214/",
  "aag28/ag17/ebg44/dfffffdg11/dg20/6g16/77g20/dg25/66fffff7g29/7ffffffff9g23/dffffffff7g",
  "11/7fffff3ffffffffbg38/7g17/7g22/bfffbfbg29/eg10/eeg45/eeffffffefffeeg197/eg29/eg310/e",
  "efffffeg16/eg11/aeg34/dg17/dg11/dffffffffeg26/dfffffcfffffdfffffdg14/effffffffeffeg11/",
  "7g22/bffffffbfffffffffbfbg46/bg29/eeg50/dfdg23/dfffff5g39/dfdg23/7g107/7g220/b9g16/bg2",
  "9/b77g16/1g11/bg41/7fffffff"]

/-- Packed bitset 60 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask60 : Nat := sunMask% [
  "g310/dg17/bg11/cg34/e9ffffeaffffeg12/bffffeg179/bfbffff7g29/7fffff7g10/e6ffffeebg10/7g",
  "11/eg16/e6eg50/eg31/7g12/7fffee7g14/efefffeeefffeg65/dfdffffeg16/dfffffffdfffdg25/dfff",
  "cfdfffeedfffdeg22/eg13/dg23/7fffffbg17/9g23/7ffffb5g15/dfffffdbg29/bg12/5g311/7g21/bfb",
  "g15/bfffffffag27/afafffff7g51/bbffffffbg39/dg23/9fffffdfdg22/bbg51/dfdg15/efcg15/dffff",
  "fffeeg20/eedfffffcfffdeg10/eeg12/eeg200/dg17/dfffffff77ffff7g66/7g159/bg54/aafffbdg23/",
  "ag17/abg46/7fffdg17/dg31/77g20/dg26/efffff7g29/7ffffffffdg17/9ffbg23/7fffff3ffffffffbg",
  "38/7ffbffbg11/7g22/bfffffbffffeg10/eg13/efffbfbffffeeg45/eeg10/eeeg226/efffffff7g224/b",
  "g29/bg47/eeffffag17/eg11/aeg58/efefffdf7g23/5fffffffffdfdfffcfffffdfdfffdf7g11/6ffffff",
  "fffeffeg10/57g119/eg50/dfdg17/dg29/dg21/dfdg89/dg41/7g11/dg233/dg23/77g16/5g11/dfffff7",
  "g35/7fffffff"]

/-- Packed bitset 61 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask61 : Nat := sunMask% [
  "g153/bfbg29/bfffbbfffffeffffffdg27/e8ffffefdffffddg21/b8bg10/dbg22/9fffffdg17/bffffbbf",
  "ffffeg10/b3fffffcg10/b7ffffedffffafffffe5g10/a8g183/bbfbffff7g28/b7fffff7g10/e6ffffaed",
  "fffffffffb7fffffffff8f6fffeeffffafffffee6g21/9ffbg22/b3ffbf33g14/bfbbg17/7ffeff7fffaa7",
  "fffffffffbffffaeaffffa67ffeg12/bbg21/bffbg26/dfdffffeg16/dg11/cfffffeeg18/dfffcfdfffee",
  "dfffdedg21/eg13/dg21/df5fffbf7ffffbg10/bf9g23/7ffffb5g10/bg10/dbffffdfdfffbfffffdbg10/",
  "9bg10/9f5g159/bffbffff9bffbfbg15/afc9ffbg11/eff6g10/c5g14/af8fffbg17/eg41/bfffffff5fff",
  "9f5g15/9fbg11/efffefffffef2g27/af2fffcf5g11/2g21/9g17/bbffffdb9g21/bfbfffbbg10/dffdfff",
  "ffffffb9dfffffffffbffffdfdg12/dffffffffdb9g39/bff3ffffffffdf91fffbg10/bf8dg14/dfffffff",
  "eaffffbg16/edfffbf85ffdedfffffffffdag10/9f8bffffffff9fdg160/bfffffbbfffff31fffbg10/dfb",
  "g11/7fffdff5ffff77ffff35g10/bffffbbfffff77ffff77g20/dbbfffffffffdf73g159/bffffff9g28/b",
  "bg17/aafffadg23/affffeg11/a8g45/dfffffdff5g14/dg17/cff4g32/cff5g23/effdff3ffffffffdffb",
  "g17/bffffffffdff5g14/9ff9g17/7ffeef6fffff1g14/dg23/dffffffefeff9ffbg11/3g22/bfffffbfff",
  "feg10/efeg21/eeeffffeg34/bfffffeeg10/eeeg177/dfffffdff7fffeg10/cg17/dff6ffeefffffff7g1",
  "4/cffffffefefffff7g20/cef7g26/bbg10/dffdfffbg10/9fb9ff9b3fffff7fffdg24/bbfffff9ffffb9d",
  "ffffffffbfffffff3g11/7g11/7bg14/bbffffdfffffdffffffag10/9fffffdbg40/8affffag17/cg11/8a",
  "g34/dfdfffff77g14/efffffdg14/6g10/5g11/dfffceffffcf56ffdf76ffffffffde4fffffffffeeg10/d",
  "f77g14/bffbffff9dffbf3bg14/efcdg17/cg10/9dg20/afedffef7fffefffffff5g45/dffdffdf5g15/df",
  "dfffdfffffff7fffdffdg10/ddg20/df5dg26/dfdg35/ddffff5g17/cg41/5g11/44ffff74g22/cg177/df",
  "55g20/dfdg18/7ffff77g16/5fffffffffdf55ffdf7fffffffffdg11/dg13/7fffffff"]

/-- Packed bitset 62 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask62 : Nat := sunMask% [
  "g153/bfbg33/bbg40/e9g35/dg41/dg41/7fffffdg11/7ffffedg10/e7g11/dg191/7g28/b7fffff7g11/7",
  "ffffag22/9fffffeeg10/eeg22/dg31/77g45/ef7g14/eeg76/dfdffffeg16/dg11/cffffffeg18/dfffcf",
  "dfffffdfffdeg22/eg13/dg23/7fffff7g41/7ffffb5g21/dbffffdg11/dbg10/dbg10/dg161/bffbffffb",
  "fffbfbg47/d7g14/afffffbg17/eg49/7fffff7g33/eg41/df7g51/bbfffffbbg27/bbg10/dg12/b9g15/d",
  "fdg21/dfdg51/df9bg32/dffffffffbffffbg21/bfdffffeg10/deg10/9fdfffffffffdfdg160/bfffffbb",
  "fffffbbfffbg59/bbg34/bbg172/bg55/bfffag94/dff7g32/dg35/dg26/effdff7ffffffffdg20/bfffff",
  "fffdg50/3g14/dg35/9g14/7g22/bg46/efffffeg40/eeg10/eeg187/7fffeg28/dffffffefffffff7g14/",
  "cg35/cef7g27/bg36/7g41/bffffbbg17/bg23/7g15/bbg10/dffffffag16/dbg40/8affffbg17/cg11/8a",
  "g42/7g21/dg25/5g11/dfffcfffffdfdfffdf7g11/7fffffffffeg11/df7g18/bffffbfffff3bg46/9g27/",
  "ef7g11/dg51/dfdg47/dg21/dfdg27/dfdg41/5g59/dg11/dfffff7eg22/dg227/7g17/dg11/dfffff7g35",
  "/7fffffff"]

/-- Packed bitset 63 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask63 : Nat := sunMask% [
  "g189/bbg40/ebffffffdfffffdg21/bbg83/7g16/b7ffffefffffbffffff7g10/abg191/7g28/b7fffff7g",
  "11/7ffffafdg20/dfffffeeg10/eg23/9ffbg23/7g51/ef7g92/dffffffeg16/dg11/cg42/eg22/eg37/7f",
  "ffbg43/7ffffb7g10/bg10/dbffffdg11/dbg10/9bg10/9f7g222/5g14/bfbg21/eg49/7fffff7g33/efff",
  "ffeg37/7g59/bg27/bbg10/dg13/bdfffffffffbg19/dffffffffdg53/dff9g32/dffffffffbg33/eg10/d",
  "ag10/9g11/9g169/bfffffb9fffbg42/bdg15/bbg34/bbg12/bg215/bfffag41/ag52/dg35/cg35/dg26/e",
  "fffff7ffffffffdg29/dg42/efffffff1g45/efeffbg14/3g68/eefffffeg40/eeg10/eeg191/eg28/dg14",
  "/7g29/7g20/cef7g62/df7fffff7g41/bdg16/bg11/7g11/7bg26/dffffffag16/dbg41/eg22/cg11/ceg4",
  "2/7g21/dg25/7g21/dfffffdf7fffffffffdf7fffffffffeg11/df7g29/7g47/bg24/dffef7g63/df7g21/",
  "dg11/dg14/dg20/dffdg26/dg116/dfffffcg330/"]

/-- Packed bitset 64 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask64 : Nat := sunMask% [
  "g185/bffffbg40/e8ffffeg30/eg11/dg29/dg29/eg17/eg16/edffffefffffeg11/ecg184/bfbffff7g28",
  "/b7fffff7g10/e6ffffeeg11/7fffffffffefefffeeg10/ee6g47/bfffffbbg16/bg24/7fffaa7g14/eeaf",
  "fffaefffeg12/bbg51/dfdffffeg16/dg11/cg25/dfffcfdfffeedfffdeg22/eg13/dg23/7g23/9g23/7ff",
  "ffb5g21/dbffffdg11/dg12/bg12/5g159/bffbffffffffbfbg18/bffbg25/d7g20/bg59/bg29/9fbg15/e",
  "fffffffag27/afafffcf7g11/bg39/bbffffffbg21/bfbfffbbg10/dg29/dfdg21/dbbg42/7ffffffffdf9",
  "bg14/bf8g15/dffffffffbffffbg16/edfffffcfffdeg10/deg10/bfebg10/dg160/bffffffbfffffbbg14",
  "/dfbg15/dg30/bbg34/bbg208/bbg17/aafffbdg23/ag17/8g51/dg17/dg17/dff6g32/dg32/7g29/bffff",
  "ffffdg17/9ffbg23/7fffff3g38/dg11/bffbg11/7g22/bfffffbffffeg10/efeg22/eeg45/eeg10/eeeg1",
  "90/eg31/6g11/7g21/efeg27/ef7g26/bg29/bffbg110/bg18/eg10/bfffffdg41/eeffffag17/cg11/eeg",
  "58/efffffdg14/6g10/5g11/dfffcfffffdfdfffdf7g11/6fffffffffeg13/77g29/bg35/eg104/dfdg17/",
  "dfffdg25/dg21/dfdg89/cg53/cfffff7eg22/eg203/dg18/7ffff77g16/5g11/dfffff7g35/7fffffff"]

/-- Packed bitset 65 in the quad geo8r08neg z certificate. -/
noncomputable def certificateQuadGeo8R08NegZMask65 : Nat := sunMask% [
  "g189/bbg40/eag11/dg22/bag11/dbg28/dg29/eg10/b7fffffeg10/b7ffffefffffafffffe5g10/acg184",
  "/bfbffff7g28/b7fffff7g11/7ffffeeg10/b7g11/effffeg11/e6g24/bg71/7fffeb7g16/bffffeg40/bf",
  "fbg28/dffffeg54/dg10/edffffeg36/dg23/7fffbg43/7ffffb5g21/dbffffdfdfffffffffdg11/bbg10/",
  "9f5g159/bfffffffbg27/bg25/dg81/bg13/7g29/eg11/ag29/afffff7g33/bg17/bbffffffbg27/bbg10/",
  "dg12/b9g10/bffffdg23/dfdg51/dffbg32/dffffffffag33/eg10/deg10/bg11/dg162/bffffffbfffffb",
  "bg63/bbg34/bbg12/bg196/bg17/aafffbdg23/affffeg12/8g51/dg35/dff6g32/dg32/7ffffffffdg20/",
  "bffffffffdg42/efffffff3g45/efeffbg14/3g22/bg10/eg35/eeffffeg41/eg11/eeg190/eg31/6g11/7",
  "g21/efefffff7g21/ef7g64/7fffff7g35/bfffffbfffffffffbfffffffbg23/7bg26/dffffffeg16/dg42",
  "/eg22/dg12/eg42/7g21/dg25/5g11/dffffeffffdfdfffdf7fffffffffde4g21/df7g15/bffbffffbffff",
  "f7g47/9g23/efffff7g11/dg51/dfdg21/dg25/dg21/dfdg71/7g71/ceffff76g22/eg307/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R08NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R08NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g4320/"])
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R08NegZMask2
private noncomputable def m5 : Nat := (sunMask% ["g4320/"])
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R08NegZMask3
private noncomputable def m8 : Nat := certificateQuadGeo8R08NegZMask4
private noncomputable def m9 : Nat := certificateQuadGeo8R08NegZMask5
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := certificateQuadGeo8R08NegZMask6
private noncomputable def m13 : Nat := certificateQuadGeo8R08NegZMask7
private noncomputable def m14 : Nat := certificateQuadGeo8R08NegZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo8R08NegZMask9
private noncomputable def m15 : Nat := (sunMask% ["g4320/"])
private noncomputable def m16 : Nat := (sunMask% ["g4320/"])
private noncomputable def m17 : Nat := certificateQuadGeo8R08NegZMask10
private noncomputable def m18 : Nat := (sunMask% ["g4320/"])
private noncomputable def m19 : Nat := (sunMask% ["g4320/"])
private noncomputable def m20 : Nat := certificateQuadGeo8R08NegZMask11
private noncomputable def m21 : Nat := certificateQuadGeo8R08NegZMask12
private noncomputable def m22 : Nat := certificateQuadGeo8R08NegZMask13
private noncomputable def m23 : Nat := (sunMask% ["g4320/"])
private noncomputable def m24 : Nat := (sunMask% ["g4320/"])
private noncomputable def m25 : Nat := certificateQuadGeo8R08NegZMask14
private noncomputable def m26 : Nat := certificateQuadGeo8R08NegZMask15
private noncomputable def m27 : Nat := certificateQuadGeo8R08NegZMask16
private noncomputable def m27c0 : Nat := certificateQuadGeo8R08NegZMask17
private noncomputable def m27c450 : Nat := certificateQuadGeo8R08NegZMask18
private noncomputable def m28 : Nat := certificateQuadGeo8R08NegZMask19
private noncomputable def m28c0 : Nat := certificateQuadGeo8R08NegZMask20
private noncomputable def m29 : Nat := certificateQuadGeo8R08NegZMask21
private noncomputable def m30 : Nat := certificateQuadGeo8R08NegZMask22
private noncomputable def m31 : Nat := certificateQuadGeo8R08NegZMask23
private noncomputable def m32 : Nat := certificateQuadGeo8R08NegZMask24
private noncomputable def m33 : Nat := certificateQuadGeo8R08NegZMask25
private noncomputable def m33c0 : Nat := certificateQuadGeo8R08NegZMask26
private noncomputable def m34 : Nat := certificateQuadGeo8R08NegZMask27
private noncomputable def m35 : Nat := certificateQuadGeo8R08NegZMask28
private noncomputable def m36 : Nat := certificateQuadGeo8R08NegZMask29
private noncomputable def m37 : Nat := certificateQuadGeo8R08NegZMask30
private noncomputable def m38 : Nat := certificateQuadGeo8R08NegZMask31
private noncomputable def m39 : Nat := certificateQuadGeo8R08NegZMask32
private noncomputable def m40 : Nat := certificateQuadGeo8R08NegZMask33
private noncomputable def m41 : Nat := certificateQuadGeo8R08NegZMask34
private noncomputable def m42 : Nat := certificateQuadGeo8R08NegZMask35
private noncomputable def m43 : Nat := certificateQuadGeo8R08NegZMask36
private noncomputable def m44 : Nat := certificateQuadGeo8R08NegZMask37
private noncomputable def m45 : Nat := certificateQuadGeo8R08NegZMask38
private noncomputable def m46 : Nat := certificateQuadGeo8R08NegZMask39
private noncomputable def m47 : Nat := certificateQuadGeo8R08NegZMask40
private noncomputable def m48 : Nat := certificateQuadGeo8R08NegZMask41
private noncomputable def m48c0 : Nat := certificateQuadGeo8R08NegZMask42
private noncomputable def m48c450 : Nat := certificateQuadGeo8R08NegZMask43
private noncomputable def m49 : Nat := certificateQuadGeo8R08NegZMask44
private noncomputable def m49c0 : Nat := certificateQuadGeo8R08NegZMask45
private noncomputable def m50 : Nat := certificateQuadGeo8R08NegZMask46
private noncomputable def m51 : Nat := certificateQuadGeo8R08NegZMask47
private noncomputable def m52 : Nat := certificateQuadGeo8R08NegZMask48
private noncomputable def m53 : Nat := certificateQuadGeo8R08NegZMask49
private noncomputable def m54 : Nat := certificateQuadGeo8R08NegZMask50
private noncomputable def m54c0 : Nat := certificateQuadGeo8R08NegZMask51
private noncomputable def m55 : Nat := certificateQuadGeo8R08NegZMask52
private noncomputable def m56 : Nat := certificateQuadGeo8R08NegZMask53
private noncomputable def m57 : Nat := certificateQuadGeo8R08NegZMask54
private noncomputable def m58 : Nat := certificateQuadGeo8R08NegZMask55
private noncomputable def m59 : Nat := certificateQuadGeo8R08NegZMask56
private noncomputable def m60 : Nat := certificateQuadGeo8R08NegZMask57
private noncomputable def m61 : Nat := certificateQuadGeo8R08NegZMask58
private noncomputable def m62 : Nat := certificateQuadGeo8R08NegZMask59
private noncomputable def m63 : Nat := certificateQuadGeo8R08NegZMask60
private noncomputable def m64 : Nat := certificateQuadGeo8R08NegZMask61
private noncomputable def m65 : Nat := certificateQuadGeo8R08NegZMask62
private noncomputable def m66 : Nat := certificateQuadGeo8R08NegZMask63
private noncomputable def m67 : Nat := certificateQuadGeo8R08NegZMask64
private noncomputable def m68 : Nat := certificateQuadGeo8R08NegZMask65

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 93896, 114810, 63077, 34349, 38769, 69708, 10109, 42545, 260702, 64039, 199194, 42935,
    94280, 34920, 142052, 272001, 48888, 266360, 38817, 94399, 157849, 193315, 352, 37636, 195237,
    163756, 94457, 69953, 124458, 94013, 44632, 79494, 39214, 188208, 103192, 210777, 39014,
    115624, 45805, 217538, 258481, 303800, 161282, 578, 53460, 94972, 136395, 95055, 267640,
    271396, 112270, 34906, 35161, 37891, 220766, 199558, 211514, 112175, 53922, 39486, 125217,
    80114, 70350, 150466, 150661, 108885, 351620, 148692, 166953, 114888, 150490, 293993, 108288,
    11631, 142080, 217577, 161497, 49864, 158088, 158902, 150823, 158114, 158281, 70620, 226547,
    80278, 108753, 158015, 151061, 206237, 35250, 205860, 196118, 205830, 80482, 80539, 136445,
    39844, 150709, 196105, 94621, 95661, 11418, 205688, 54034, 12283, 43906, 158249, 193882,
    129972, 61723, 158431, 29265, 39149, 12177, 64788, 193503, 70517, 198156, 169586, 150789,
    70913, 101202, 70810, 299121, 39633, 128729, 269909, 1613, 49967, 105277, 193929, 223108,
    221096, 180408, 294056, 30769, 197471, 198497, 169870, 208878, 40629, 112344, 308942, 13559,
    62193, 72800, 200966, 348509, 186355, 250267, 193691, 218212, 73031, 40116, 126992, 201224,
    223306, 223322, 152213, 151599, 168573, 229493, 218061, 17093, 137467, 229750, 304513, 212753,
    153334, 85017, 334349, 65649, 63453, 56425, 151941, 344257, 229775, 218425, 158826, 167585,
    279400, 63773, 96998, 17353, 211167, 206086, 242913, 124898, 73996, 30493, 305005, 194309,
    117914, 262247, 259282, 378423, 346818, 194347, 340532, 70874, 107292, 180508, 130083, 81663,
    188272, 200025, 142204, 28772, 142210, 189690, 193529, 80769, 36196, 250200, 81192, 200935,
    209462, 49154, 71606, 226754, 223177, 194042, 123599, 161542, 116243, 95734, 108008, 178929,
    71763, 54342, 101773, 193590, 177041, 201030, 217789, 220501, 39728, 291340, 160901, 180611,
    40050, 36314, 229466, 241313, 128844, 136475, 160918, 13212, 223285, 137003, 175899, 96584,
    371272, 72089, 14263, 229366, 105372, 240581, 149173, 196545, 236641, 347854, 195436, 97916,
    362156, 171163, 392785, 221215, 4257, 222415, 170454, 300667, 152604, 152611, 218396, 190217,
    300711, 31620, 229827, 179402, 85169, 40408, 280172, 326876, 126325, 51102, 97009, 54689,
    281698, 51132, 17432, 206764, 15969, 83992, 244139, 199937, 220851, 140986, 288264, 228403,
    97127, 286280, 193638, 147880, 51226, 17640, 149098, 56247, 153603, 188266, 196156, 97345,
    1873, 229322, 242391, 351569, 127025, 143032, 142920, 1940, 108900, 112652, 103430, 30860,
    261521, 179358, 107991, 400872, 198196, 161443, 321394, 159053, 209473, 164007, 268285,
    206466, 2078, 316119, 197473, 220172, 52842, 116711, 107215, 53001, 240429, 73007, 236414,
    201179, 28981, 49785, 125245, 226845, 140257, 209201, 72191, 167404, 169986, 304418, 126142,
    65390, 152377, 74384, 301904, 354423, 311592, 143388, 3091, 84680, 97942, 4162, 82631, 198725,
    167487, 193629, 396679, 130836, 196239, 261743, 117095, 229968, 201376, 230063, 319352,
    229995, 343441, 233953, 118146, 149323, 132459, 179940, 199968, 124778, 98351, 129516, 105218,
    72710, 193829, 97184, 63498, 141078, 206212, 2337, 304135, 229397, 229420, 50009, 229644,
    45474, 82100, 186697, 293515, 166992, 112476, 39613, 158585, 82380, 169210, 394209, 45534,
    40894, 96849, 83440, 74438, 223431, 98012, 218336, 365460, 55310, 117283, 54734, 201532,
    97201, 320748, 113765, 391604, 311252, 98583, 221237, 194472, 198838, 144848, 198867, 288520,
    255018, 191014, 372567, 226994, 230233]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [222319, 433444, 150166, 105899, 230282, 413463, 201964, 416839, 425144, 256351, 230501, 142491,
    218867, 368397, 133526, 392747, 369722, 87000, 198915, 235794, 19495, 195580, 267924, 390400,
    394944, 87169, 274487, 118605, 393853, 331383, 393474, 230629, 125352, 202314, 358059, 410708,
    213795, 202435, 382963, 274600, 242039, 230687, 230697, 230758, 118792, 195592, 358110,
    365836, 118808, 230773, 6697, 118869, 336036, 230790, 207193, 32465, 182709, 213981, 249089,
    57707, 87606, 172023, 358148, 191411, 172035, 309664, 228505, 195616, 221768, 395958, 214093,
    354891, 38637, 432266, 119096, 318161, 291793, 417140, 183012, 153994, 231018, 154009, 154094,
    75130, 231081, 424365, 183125, 224794, 433025, 231381, 231404, 245492, 231452, 401368, 426096,
    7778, 179711, 313810, 328030, 231465, 231482, 363058, 162581, 359614, 210157, 231494, 263953,
    187659, 7843, 231523, 58733, 372942, 417947, 231593, 51467, 411009, 22041, 319773, 126693,
    224902, 231638, 340823, 37120, 224950, 306622, 228667, 389304, 231686, 99194, 264087, 318436,
    186949, 183706, 176420, 231718, 154880, 165201, 89282, 347925, 324008, 51497, 264228, 354717,
    214885, 390984, 245703, 179755, 403362, 332760, 59149, 415758, 299684, 258926, 415462, 231772,
    231776, 197031, 107646, 76077, 203612, 232093, 414868, 328688, 232117, 195065, 380879, 425049,
    421332, 33528, 394913, 361048, 375064, 376827, 249949, 357659, 199140, 278613, 393620, 362029,
    193034, 417755, 9414, 163673, 246187, 163319, 370212, 382302, 156266, 278664, 156286, 232217,
    184668, 232275, 339422, 232310, 411125, 404980, 91152, 204125, 384143, 409250, 382330, 174439,
    430338, 232339, 342495, 216077, 197263, 232383, 297652, 42008, 77092, 378538, 285211, 9524,
    99880, 310857, 232428, 156492, 156510, 196377, 211372, 307692, 364260, 414584, 423434, 232490,
    24379, 60616, 179901, 340339, 225628, 286779, 316084, 77327, 340371, 9865, 91691, 319897,
    390147, 280063, 228856, 301730, 246630, 216719, 408226, 134718, 382459, 216759, 78230, 25242,
    219903, 129085, 392542, 317495, 278969, 301495, 413716, 135224, 357090, 359646, 157138,
    233055, 157162, 330142, 233093, 233116, 366886, 404763, 412478, 106845, 425393, 108232,
    290757, 425942, 433462, 350159, 93049, 416207, 254296, 135575, 217129, 265955, 122466, 321681,
    334410, 233260, 233270, 233292, 357409, 204746, 333556, 42471, 388155, 405640, 100361, 292166,
    359265, 383335, 404801, 243112, 93466, 326350, 253765, 160570, 363731, 162980, 162994, 239371,
    233407, 168289, 163011, 185551, 396359, 411802, 233413, 233434, 175546, 26266, 220042, 234990,
    228981, 205236, 335378, 400782, 233477, 233493, 329569, 371374, 235645, 157548, 138702,
    302962, 395541, 427758, 354936, 302993, 337138, 26514, 226435, 281405, 169146]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9946]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 3, -4) (1, 1, 0) c2 =
  m2 := by decide +kernel
private theorem sp2 : fastSparse 24 30 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9946]
private theorem eq3 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 1, -4) (1, 1, 0) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34306, 9952, 195210, 63058, 26635, 100626, 157745, 34475, 52568, 26809, 52620, 10274, 160735,
    94060, 536, 208156, 52586, 78835, 10062, 208640, 233546, 269586, 199376, 64482, 134, 103107,
    279240, 333, 112081, 34630, 10386, 252743, 64684, 104076, 193332, 37607, 53404, 311015,
    260708, 26788, 220088, 94844, 247938, 43627, 150296, 235401, 10218, 161269, 150255, 109208,
    94360, 178040, 34941, 103166, 222517, 285624, 10312, 49298, 100968, 266411, 175761, 157788,
    78993, 79148, 150364, 211477, 187413, 293773, 94066, 112205, 10114, 210938, 150585, 315595,
    34816, 10805, 104374, 241176, 26921, 148641, 176819, 1025, 112038, 160878, 28059, 150806,
    209408, 1504, 124526, 189486, 217555, 150673, 63185, 193445, 70656, 150720, 1572, 129922,
    109989, 193459, 35436, 147159, 158170, 340874, 104422, 28519, 1630, 45390, 28285, 28001,
    27761, 409794, 149950, 96982, 160799, 80550, 45240, 96106, 233642, 112319, 158403, 206350,
    81882, 166819, 177361, 270098, 160981, 128902, 235685, 68767, 152764, 247140, 104723, 74021,
    105827, 63519, 35403, 266589, 12146, 158232, 35958, 147422, 61789, 68540, 95395, 80592, 1199,
    80431, 39673, 193946, 80976, 109624, 195385, 139073, 193989, 195286, 259711, 71176, 151397,
    326663, 158476, 71679, 159011, 321351, 293611, 235711, 199861, 71356, 228200, 63240, 221403,
    373566, 125735, 158662, 80890, 115080, 211976, 241249, 30168, 28639, 5598, 131074, 152668,
    397886, 164661, 212619, 190453, 194293, 85025, 190268, 62415, 212681, 190549, 299992, 98309,
    132633, 97140, 38516, 186722, 105189, 153561, 152991, 270989, 144505, 129367, 17660, 164421,
    74070, 85530, 220873, 153574, 49899, 150744, 45285, 95354, 53997, 288045, 95365, 300286,
    161333, 167018, 28607, 28141, 82804, 123541, 196571, 415803, 97374, 190329, 218193, 190006,
    189583, 189723, 178064, 280983, 292178, 81832, 185794, 151257, 193667, 81231, 193567, 321998,
    81286, 186391, 159056, 112442, 226795, 127542, 72970, 228188, 162056, 65298, 322318, 158613,
    169755, 201209, 261289, 151376, 131822, 84592, 262040, 127647, 84668, 179508, 372247, 137288,
    167535, 211128, 83665, 229610, 142421, 170086, 162320, 190240, 132328, 14596, 36715, 14617,
    401993, 29137, 153465, 102291, 205772, 244158, 136883, 201437, 30444, 16119, 3566, 152944,
    159545, 74044, 50367, 5638, 74100, 30664, 391592, 110412, 111697, 213103, 213180, 341362,
    213258, 195535, 369486, 57054, 383650, 6506, 255133, 352411, 194630, 196874, 234249, 202682,
    263470, 327876, 191667, 341725, 214325, 110650, 164924, 159798, 275272, 7750, 114420, 231574,
    214681, 103930, 172939, 172958, 306664, 214874, 306706, 198014, 214933, 408348, 372478,
    120226, 411956, 90724, 395849, 215797, 9393, 187474, 276547, 398139, 174410, 368079, 197194,
    60465, 193167, 174527, 358886, 404562, 51801, 33782, 195194, 196387, 271447, 216256, 413337,
    421476, 416717, 315936, 382405, 216634, 372125, 134621, 92373, 216773, 279740, 227634, 317265,
    350110, 403920, 168849, 258193, 233144, 235955, 176729, 157402, 387071, 405250, 93393, 406805,
    401907, 78548, 93700, 205193, 234958, 236009, 185670]
private theorem eq4 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 3, -4) (1, 1, 0) c4 =
  m4 := by decide +kernel
private noncomputable def c5 : List Nat := [9938]
private theorem eq5 : m4 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 7, -8) (1, 1, 0) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9938]
private theorem eq6 : m4 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 5, -8) (1, 1, 0) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [52553, 53385, 66319, 157733, 100613, 94207, 9993, 63597, 43584, 34442, 48222, 34566, 551,
    129137, 43706, 94918, 53622, 150258, 94024, 27186, 44026, 158216, 71070, 39152, 189248, 687,
    11125, 2275, 48909, 64947, 161430, 260269, 69449, 52856, 158041, 150854, 28391, 163896,
    109469, 53666, 189217, 28026, 193914, 104586, 68604, 13910, 12965, 13116, 153363, 30291,
    188561, 159561, 65, 1395, 150777, 290020, 64913, 72788, 70988, 79648, 271387, 71043, 150505,
    14717, 65288, 130431, 116699, 158991, 168480, 36244, 81967, 3948, 233688, 40139, 272980,
    127310, 97963, 190432, 62356, 56068, 31607, 294930, 164771, 16146, 84141, 18141, 85499, 56225,
    150125, 431572, 236079, 191475, 343943, 119166, 309790, 164943, 202887, 178853, 165199, 89490,
    276315, 184536, 364343, 425470, 135435, 185652]
private theorem eq7 : m4 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 7, -8) (1, 1, 0) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [66319, 69626, 157733, 27278, 269866, 94207, 34442, 94288, 78955, 43669, 94024, 48222, 129137,
    34546, 107022, 150258, 27636, 158216, 199449, 157795, 189248, 11975, 168469, 285480, 27186,
    125601, 687, 240708, 115748, 2275, 46123, 161430, 201351, 79011, 1306, 79637, 112289, 64913,
    109469, 53666, 222243, 108313, 242135, 128583, 104578, 372492, 185820, 200131, 68604, 142231,
    181272, 226668, 335632, 16137, 159561, 199398, 1395, 158041, 150777, 70962, 28391, 1641,
    268477, 72788, 1664, 10987, 28026, 109646, 217648, 65288, 130431, 36244, 81967, 3948, 81320,
    209116, 158531, 206485, 209141, 233688, 30896, 200255, 221368, 12520, 127310, 212000, 5411,
    16750, 73669, 364433, 62356, 31607, 341035, 381387, 139140, 164771, 148707, 85420, 17624,
    85499, 158870, 287256, 138872, 16309, 108475, 256152, 198860, 236079, 274692, 343943, 119166,
    164943, 351233, 215066, 363190, 184536, 412811, 350667, 219769, 216671, 252347, 141573,
    135435, 204986, 350219, 124332, 26294]
private theorem eq8 : m4 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 5, -8) (1, 1, 0) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [298898, 48222, 69626, 100626, 208640, 34475, 94288, 103107, 43627, 34442, 94213, 269866,
    233546, 43669, 64684, 199398, 145, 193332, 48152, 26716, 199449, 208124, 112081, 66932, 34546,
    27278, 69813, 78955, 293773, 129740, 157795, 10312, 53404, 64449, 157788, 53618, 241176,
    48517, 147208, 161792, 79333, 208156, 303783, 70087, 210938, 161269, 205610, 222517, 177864,
    112050, 298923, 100808, 310128, 221355, 35436, 199543, 150298, 303757, 79910, 285480, 103164,
    104422, 79574, 160878, 205516, 69772, 42854, 125601, 147173, 10562, 80362, 299086, 61649,
    53666, 27761, 78993, 176819, 28059, 96106, 68530, 27819, 409794, 28026, 128583, 209408, 34859,
    95395, 1199, 158403, 124526, 217565, 208796, 27636, 205525, 70656, 160799, 291518, 28184,
    161333, 199723, 70940, 158216, 288045, 61789, 168465, 38119, 64935, 221050, 233642, 11975,
    29298, 208771, 218367, 35920, 53997, 35958, 35972, 70962, 49616, 300562, 45390, 193459, 12161,
    71043, 71283, 159011, 233626, 178790, 50103, 137019, 12520, 149950, 65352, 73155, 108067,
    209274, 201351, 96982, 190268, 144401, 85356, 98324, 261454, 212108, 105189, 98378, 85493,
    5638, 181226, 138872, 49899, 150880, 48909, 150916, 211626, 299335, 149058, 218193, 193989,
    189723, 178782, 71156, 259711, 372492, 200982, 206350, 193567, 28862, 201006, 151301, 159056,
    226769, 163589, 209116, 311511, 71356, 228200, 200300, 217958, 209523, 201188, 158615, 169753,
    101858, 130449, 357230, 205750, 103722, 102104, 143357, 226668, 16750, 73521, 142403, 335632,
    105700, 142421, 159493, 131144, 132328, 209325, 267713, 325191, 83957, 331703, 16137, 51171,
    97140, 153561, 233830, 51215, 129367, 62018, 98389, 45285, 158041, 1641, 28545, 109624,
    288088, 14728, 217648, 12360, 195286, 209455, 193543, 167267, 158476, 125793, 200163, 211694,
    158531, 222837, 206511, 331642, 221164, 235711, 303147, 228188, 162056, 200255, 322318, 95855,
    240974, 71958, 223619, 72008, 169779, 187770, 299488, 158702, 149190, 65373, 44293, 108422,
    140752, 137288, 30168, 140465, 102233, 143566, 98182, 259715, 181544, 233795, 15888, 29156,
    262194, 206742, 147859, 322669, 209387, 148707, 30444, 186722, 41280, 55508, 228313, 124797,
    287256, 85530, 206181, 74100, 103883, 249655, 213456, 202061, 209875, 110505, 234207, 6506,
    194551, 211228, 114119, 424283, 218947, 371616, 327628, 188741, 227094, 333872, 224051,
    274590, 312371, 209994, 234234, 202682, 397601, 214309, 341725, 318213, 398503, 275272,
    374916, 214512, 339931, 423252, 260582, 224806, 331039, 341852, 361746, 365266, 59035, 351233,
    349299, 214933, 234390, 408348, 8042, 129398, 394769, 225091, 75992, 411956, 215797, 234458,
    336665, 384821, 234473, 349570, 388049, 9446, 328902, 297517, 121370, 60465, 297613, 197239,
    321851, 225548, 62790, 9552, 121579, 404562, 276759, 225608, 195194, 234572, 234602, 350340,
    271447, 350667, 374372, 252315, 216537, 375144, 403777, 219769, 372125, 431293, 388193,
    345736, 234704, 350018, 78206, 141573, 368183, 279807, 216972, 141699, 322167, 314667, 168849,
    234768, 410925, 185425, 141742, 165671, 287192, 284440, 234825, 407780, 157221, 319104,
    122509, 405250, 234879, 240929, 93393, 226188, 406805, 333574, 383437, 26489, 395559]
private theorem eq9 : m1 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, -4) (1, 1, 0) c9 =
  m9 := by decide +kernel
private noncomputable def c10 : List Nat := [9938]
private theorem eq10 : m9 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9938]
private theorem eq11 : m9 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [66319, 45155, 34306, 157733, 10006, 52568, 536, 26809, 160735, 10274, 195210, 169411, 252743,
    157747, 199376, 26635, 10062, 279240, 104078, 111819, 63058, 150258, 26788, 94844, 37607,
    150364, 178040, 112205, 10218, 100968, 311015, 107022, 193445, 34816, 2275, 158170, 79011,
    1353, 150806, 112319, 109469, 10985, 150673, 150505, 108313, 13780, 195703, 38065, 49298,
    79148, 10805, 115748, 150720, 1572, 28519, 139354, 129922, 1630, 80592, 64913, 28607, 28285,
    160741, 63185, 81882, 321998, 117408, 71679, 151347, 115080, 152668, 235685, 190453, 194293,
    341035, 62415, 74021, 144505, 74044, 348152, 105827, 367106, 1504, 268477, 167018, 161430,
    28001, 380108, 195385, 178064, 280983, 292178, 67351, 81231, 200131, 211820, 185840, 211094,
    30896, 4074, 63240, 221403, 221368, 71412, 217685, 138787, 212000, 5411, 167535, 83665,
    218069, 14591, 31607, 212703, 152944, 30452, 363970, 312933, 220873, 369486, 182747, 274692,
    119166, 427794, 176374, 306664, 214874, 215005, 183850, 372478, 423562, 345499, 168120,
    174198, 412811, 358886, 24434, 216549, 416717, 315936, 216634, 134621, 149720, 216773, 227634,
    240692, 204986, 350219]
private theorem eq12 : m9 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [69600, 10006, 48161, 127253, 157733, 57, 52568, 142035, 42683, 157747, 172, 69336, 69715,
    199375, 26635, 49298, 79011, 34704, 107022, 111819, 139337, 79148, 279263, 198416, 127349,
    125553, 248594, 79922, 228037, 68362, 68490, 199638, 115639, 52807, 96122, 80218, 10192,
    160741, 220121, 270852, 1572, 1449, 70537, 268477, 71005, 28001, 50420, 127301, 38065, 312933,
    200759, 220088, 1353, 104434, 28218, 70545, 189548, 95420, 208821, 151048, 208835, 200069,
    200896, 228088, 377323, 308956, 36244, 343928, 211820, 294434, 355300, 4074, 74332, 73048,
    217685, 50583, 176140, 105426, 319476, 127331, 223391, 212000, 40314, 243880, 171042, 140520,
    209718, 62536, 144497, 201460, 84181, 200723, 56234, 294750, 138035, 202303, 218966, 202547,
    214458, 228681, 224960, 219323, 418050, 156438, 235350, 162791, 412811, 204230, 24434, 216549,
    216626, 204986, 149882]
private theorem eq13 : m9 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [93900, 69600, 298898, 57, 157733, 69633, 301753, 69336, 27093, 69750, 199375, 268028, 69999,
    125490, 208124, 352, 43669, 161244, 69813, 157788, 39079, 44573, 298923, 142052, 198416,
    64449, 150296, 127349, 303757, 123058, 139337, 79148, 272254, 222470, 103164, 27636, 205533,
    94972, 327118, 193401, 70154, 109210, 210892, 222517, 42714, 115624, 129152, 64126, 79910,
    79555, 94556, 115639, 79574, 208512, 147186, 188173, 28203, 199543, 150698, 80198, 222501,
    35442, 221050, 127270, 222554, 11601, 27761, 48844, 217629, 369106, 221085, 42788, 166231,
    168416, 222576, 198436, 217565, 199723, 61757, 129960, 193503, 96122, 189548, 205838, 95661,
    95420, 316030, 209408, 150777, 107962, 168465, 70741, 64935, 158910, 45390, 11418, 103379,
    205872, 1241, 80482, 100988, 161497, 139354, 28233, 48909, 12161, 1613, 70962, 193459, 167018,
    52807, 163795, 3712, 72777, 161333, 80362, 28184, 150823, 70545, 140325, 205840, 299317,
    268245, 300562, 28545, 208821, 158954, 28497, 150973, 35943, 158249, 292178, 179361, 200935,
    222601, 226561, 49154, 222620, 222831, 159056, 218212, 211686, 2049, 167046, 266965, 193590,
    209116, 97567, 206485, 221164, 209493, 116711, 194073, 35629, 200300, 163136, 128828, 209523,
    223619, 126992, 303179, 222649, 130196, 396478, 131589, 96725, 136793, 222889, 180871, 300109,
    168594, 178129, 218269, 95973, 43150, 15101, 280097, 111913, 212501, 178981, 112771, 152366,
    229987, 15888, 36794, 110319, 209370, 112842, 331544, 206105, 17497, 113473, 103839, 137570,
    3566, 4965, 200759, 163660, 168681, 108110, 66637, 28674, 193944, 351569, 196482, 147285,
    221466, 45435, 149058, 12676, 193976, 205721, 308942, 193541, 96254, 39913, 320449, 178782,
    71192, 193567, 104845, 123603, 71260, 308956, 206430, 116243, 400872, 178929, 151123, 208893,
    179450, 294434, 222837, 222848, 162056, 228200, 14056, 109723, 16423, 4100, 217677, 240974,
    136475, 304284, 223285, 140139, 72062, 153090, 13271, 357230, 223306, 169662, 335578, 125245,
    12510, 96608, 72140, 82492, 151599, 46879, 29904, 50651, 29928, 268619, 131736, 304413,
    115070, 83283, 240583, 149173, 127301, 116487, 84648, 140392, 127331, 139462, 170344, 392785,
    221201, 223429, 223013, 222687, 244123, 262194, 51132, 164722, 206764, 223455, 85356, 261454,
    16139, 143634, 223468, 313051, 147880, 17644, 147573, 17660, 85493, 201468, 44339, 85530,
    206181, 5130, 186744, 212716, 38568, 193861, 97201, 113573, 186070, 68551, 147305, 124952,
    197471, 111570, 170119, 199837, 222729, 189706, 222742, 209455, 229397, 222773, 200949, 67351,
    254696, 211785, 223177, 159027, 201622, 50033, 198221, 2780, 30892, 160901, 223589, 261202,
    236584, 222053, 168517, 95858, 3039, 209551, 13212, 209552, 128671, 158613, 67195, 147386,
    110041, 299488, 223632, 65352, 82472, 12590, 151605, 130534, 40199, 304727, 180929, 180953,
    152399, 50759, 301904, 152424, 97883, 282684, 223391, 140750, 96890, 165887, 72476, 102150,
    74490, 181434, 181446, 16797, 55844, 130836, 312160, 171042, 327326, 179940, 144401, 140520,
    211026, 117223, 55466, 199982, 72708, 200723, 56234, 97184, 223491, 223093, 54751, 128964,
    74100, 201532, 168959, 194347, 74133, 13444, 337176, 140211, 217648, 148765, 74297, 82877,
    223580, 104674, 197473, 158565, 128863, 187770, 322589, 130056, 36392, 311604, 167152, 196559,
    211976, 139454, 143973, 223414, 222982, 262372, 44293, 319352, 126325, 209387, 210790, 49846,
    426323, 379874, 181790, 147897, 194381, 218575, 327411, 212848, 362320, 221548, 43372, 188601,
    282771, 36880, 171395, 262513]
private theorem eq14c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [102404, 393448, 414061, 190784, 290305, 292829, 317079, 98556, 393685, 341261, 405776, 65911,
    414923, 288749, 133667, 359931, 125352, 213731, 223952, 423650, 208572, 133746, 224051,
    376348, 224073, 224108, 207040, 114224, 209954, 382963, 263272, 20054, 241544, 213837, 224168,
    395037, 406712, 148288, 125455, 423211, 98858, 283159, 408087, 191312, 380199, 263401, 207148,
    207193, 335170, 332167, 207210, 87584, 57726, 191361, 305940, 224262, 421090, 413180, 395958,
    214093, 150024, 245131, 194726, 224316, 417857, 426005, 364478, 403246, 227181, 87815, 412039,
    290451, 405430, 224393, 422993, 365112, 199310, 166492, 224480, 74863, 352589, 419439, 196330,
    224534, 224554, 288919, 426626, 224582, 224611, 258718, 194767, 343943, 427794, 224633,
    224646, 164906, 224678, 75198, 390599, 365373, 385499, 191863, 224780, 224794, 219269, 202956,
    409914, 114410, 224806, 21994, 224838, 88961, 417947, 22041, 126658, 224902, 377537, 224933,
    421729, 395336, 214713, 224950, 207494, 360362, 275505, 224960, 377618, 264087, 220949,
    196987, 192288, 416923, 219290, 22227, 192337, 203231, 59015, 203234, 231714, 214834, 409026,
    275650, 403356, 224991, 89317, 356194, 120070, 33297, 316461, 225013, 258926, 275826, 225056,
    225087, 225091, 225116, 408575, 407323, 296973, 225132, 8194, 275861, 194858, 339061, 8376,
    399838, 357048, 225167, 173464, 215168, 428267, 219434, 89950, 225225, 89954, 225235, 76284,
    225263, 403468, 412199, 225279, 184024, 192545, 22923, 225315, 249149, 309991, 316062, 428611,
    245874, 406864, 433482, 297183, 339954, 120782, 403499, 349452, 59592, 342096, 128320, 360895,
    421377, 312081, 337772, 289326, 289332, 421293, 203940, 342356, 187387, 166651, 156286,
    232217, 248796, 225337, 225347, 225379, 340479, 227486, 225408, 278686, 204125, 225445,
    207728, 207753, 385793, 225477, 91294, 393368, 208604, 225532, 225548, 156438, 400221, 324449,
    121489, 225564, 285211, 430635, 412811, 9615, 284135, 286509, 165507, 186320, 225628, 354898,
    232549, 349860, 216244, 114751, 371513, 225641, 77471, 216330, 387409, 225683, 270345, 216358,
    225726, 301253, 148411, 121819, 225750, 301290, 134269, 391986, 134289, 299815, 225770,
    225786, 77716, 24860, 314453, 302433, 100184, 269376, 149704, 329225, 403777, 301730, 431293,
    249474, 386272, 285309, 42306, 227602, 226014, 350018, 319909, 298124, 226016, 226037, 148550,
    240703, 141801, 42488, 409444, 292166, 204942, 226160, 226188, 226202, 334449, 205020, 226223,
    226227, 226253, 93488, 210625, 226265, 141882, 205116, 226313, 211398, 150226, 135982, 38732,
    233407, 226352, 226368, 100465, 333650, 217348, 220046, 217365, 258342, 422835, 429937,
    400782, 373470, 421903, 136100, 371374, 26489, 208054, 93837, 226435, 308821, 281405, 391385,
    157651]
private theorem eq14c450 : m14c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [9946]
private theorem eq15 : m14 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9946]
private theorem eq16 : m14 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [114810, 10006, 100626, 69626, 108724, 94115, 303684, 94059, 142035, 27010, 145, 78802, 63978,
    272001, 10312, 27278, 94213, 10192, 26716, 48152, 293773, 34920, 161792, 136213, 100730,
    199398, 38817, 199449, 157795, 42840, 78955, 64684, 241176, 266360, 195237, 287322, 53404,
    78993, 168396, 66932, 125569, 220088, 125553, 248594, 10895, 279263, 258481, 10754, 228058,
    101036, 193315, 69772, 176819, 708, 334904, 112175, 163746, 94457, 220766, 205516, 103192,
    299086, 199638, 112270, 285480, 100808, 125601, 79610, 402510, 147173, 104422, 169586, 108885,
    228037, 28026, 48517, 221355, 68490, 95395, 1330, 53666, 150575, 80218, 819, 79686, 28059,
    160791, 35403, 205860, 71043, 80056, 217577, 188208, 210769, 29265, 198156, 68518, 66996,
    1191, 161423, 158015, 158041, 151061, 1641, 226555, 151048, 29308, 80114, 158218, 189567,
    64386, 236171, 163191, 12283, 150709, 34859, 124580, 70810, 196126, 150880, 36009, 64894,
    193882, 150916, 269950, 112652, 261126, 255883, 158476, 71283, 71727, 211874, 341083, 137019,
    360510, 351067, 405410, 152335, 46590, 46610, 190268, 199937, 212689, 64402, 286280, 41280,
    193638, 16168, 193829, 138872, 35920, 35972, 196105, 208835, 107292, 221096, 288088, 101663,
    200069, 247841, 112344, 206350, 81234, 161542, 201006, 193691, 166800, 209487, 164029, 16394,
    158325, 185841, 158531, 199861, 30898, 200255, 36314, 217958, 71958, 292305, 40116, 205750,
    243678, 14263, 229366, 381184, 272103, 239832, 233852, 163433, 95612, 14417, 102011, 278132,
    228256, 163457, 228389, 149190, 152476, 379432, 147753, 267713, 228298, 220861, 98299, 200624,
    117261, 252951, 65743, 17534, 181615, 126401, 98389, 228143, 150789, 288045, 61789, 11057,
    64966, 272519, 142204, 14728, 299335, 294056, 228159, 322519, 61842, 209027, 208878, 189723,
    80769, 108900, 228086, 267963, 45474, 28862, 250267, 95734, 186908, 199854, 316119, 177055,
    82100, 226796, 71356, 228188, 208940, 220811, 217685, 348667, 12520, 397526, 287902, 162157,
    218012, 31253, 394209, 170830, 104996, 131900, 16750, 159289, 201376, 322643, 181577, 54689,
    281698, 227980, 98324, 209680, 206794, 322669, 363963, 228313, 117283, 62536, 141019, 228068,
    294750, 149098, 322683, 74188, 340532, 237035, 181806, 352010, 392053, 311981, 282797, 32049,
    419217, 250866, 139568, 218947, 371616, 202303, 327632, 211247, 145928, 207026, 228444,
    355650, 401150, 224132, 312371, 209994, 227109, 221698, 210009, 202655, 195592, 182659,
    263470, 325913, 383124, 422193, 224444, 214269, 159708, 197280, 355867, 269096, 389251,
    227215, 127991, 263652, 228533, 187641, 228549, 360566, 343167, 228591, 432266, 397601,
    364518, 214356, 231081, 392229, 362940, 194771, 364573, 228652, 183125, 402125, 219257, 58733,
    192223, 228681, 89310, 324008, 75681, 159941, 203333, 8157, 33415, 8362, 76088, 228719,
    328435, 155247, 301106, 299703, 76269, 76303, 339940, 22907, 394969, 60322, 418050, 77110,
    121579, 404562, 156548, 24379, 373249, 365230, 350667, 374372, 174696, 185038, 412947, 353440,
    397791, 216508, 77860, 326224, 92273, 141573, 257937, 227641, 342972, 258277, 388155, 430248,
    382910, 204978, 252670, 217253, 403995, 226289, 279139, 149882, 138702, 175639, 26552, 208106]
private theorem eq17 : m14 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [9946]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9946]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20, 48222, 127253, 48161, 38769, 34349, 172, 43627, 79011, 26635, 69708, 52568, 111819, 64039,
    157747, 142074, 42683, 34484, 199430, 69715, 94013, 44632, 70087, 37636, 69953, 68362, 210938,
    161269, 61649, 79922, 68530, 95055, 160878, 158114, 158431, 409794, 193332, 28001, 11469,
    65232, 1353, 1449, 150909, 268477, 199728, 160741, 50592, 4257, 190277, 131265, 211167,
    208156, 49864, 70913, 70940, 49899, 158088, 70517, 229066, 63682, 71005, 28738, 189690,
    200896, 197599, 125793, 343928, 211820, 226769, 355300, 109536, 74332, 73048, 96584, 206563,
    158700, 176140, 105426, 319476, 212000, 82631, 171163, 40314, 243880, 118146, 149323, 206742,
    83984, 123841, 123886, 201429, 30444, 129516, 63498, 394590, 209946, 207071, 202435, 350510,
    358110, 202682, 390225, 214458, 365266, 8042, 24235, 51806, 271447, 361195, 216626, 135779,
    383437, 205236]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [285607, 9963, 63946, 38769, 48222, 172, 45772, 37677, 94311, 125530, 63058, 107883, 115375,
    26635, 26788, 157747, 63094, 208508, 342, 69715, 195210, 37594, 199376, 69928, 69375, 127384,
    10620, 115689, 26754, 49452, 199430, 94383, 280321, 160692, 311099, 49490, 42683, 63271,
    71005, 95566, 302157, 357213, 217641, 205557, 49565, 143056, 340927, 190277, 44632, 142074,
    27425, 30692, 217733, 254487, 1385, 136614, 28560, 49940, 199728, 54034, 129919, 28138,
    208693, 28001, 292459, 123623, 206534, 73060, 151554, 36417, 170737, 159217, 312968, 149228,
    85274, 132552, 196652, 152939, 317729, 201437, 31923, 357495, 43906, 1449, 268100, 220398,
    160741, 28738, 211620, 193988, 12734, 125793, 14844, 201635, 29628, 196160, 116333, 71880,
    73048, 301831, 261115, 72116, 206591, 223322, 72191, 84439, 375279, 178279, 130741, 270145,
    319476, 236683, 195883, 15946, 131269, 304957, 227860, 153520, 105191, 379854, 311219, 311244,
    209946, 202435, 62590, 430012, 57937, 341722, 390225, 430617, 7236, 214458, 289049, 8042,
    203315, 197024, 215302, 370227, 227488, 290638, 25242, 92470, 208617, 148578, 406578, 204822,
    208460, 426994]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [63946, 45156, 63058, 195210, 157747, 69626, 26629, 94115, 172, 37677, 125530, 128488, 94311,
    103112, 45772, 220088, 63954, 63094, 38843, 108724, 63970, 68218, 26788, 226458, 48830, 94059,
    208508, 94025, 136213, 43854, 136234, 115375, 10312, 344, 10192, 69375, 241176, 94383, 205440,
    199376, 208156, 69928, 70218, 142035, 163756, 150381, 26754, 125553, 103047, 161292, 396,
    10620, 68313, 258481, 103190, 205436, 64684, 142074, 49452, 226469, 161475, 266360, 48517,
    44632, 127384, 70481, 243553, 199449, 94170, 115689, 78922, 248594, 226483, 103341, 27425,
    160692, 299102, 53404, 103069, 69861, 221355, 199638, 193477, 260974, 79686, 268100, 95395,
    95566, 205860, 208693, 369462, 217579, 205557, 280321, 12283, 95617, 66996, 49940, 199728,
    28138, 282338, 205551, 334904, 49490, 1385, 196126, 136614, 299086, 129919, 160741, 108885,
    80218, 261126, 360510, 35403, 63271, 1199, 158942, 1324, 1330, 64386, 236491, 140085, 325658,
    205750, 151554, 372231, 284824, 159217, 4289, 376094, 113447, 152939, 299595, 317729, 322688,
    70583, 68488, 30692, 28059, 160791, 70950, 158041, 199756, 64894, 158403, 101641, 35274,
    107292, 288088, 228151, 218193, 409986, 163998, 14844, 201635, 96326, 68655, 185841, 199854,
    185861, 116333, 167284, 201149, 128834, 208940, 65039, 125811, 123623, 341083, 12520, 272103,
    143148, 206607, 200337, 130565, 131603, 36417, 170737, 176086, 282513, 312968, 218012, 143271,
    226902, 162170, 73461, 98012, 149228, 15854, 304957, 281698, 17432, 132593, 244158, 200624,
    206794, 226704, 208303, 212689, 117261, 201437, 65743, 131337, 131356, 126369, 137601, 56221,
    102349, 138872, 357495, 43906, 254487, 129929, 35094, 29265, 11057, 36009, 35106, 1641, 43745,
    208835, 70652, 64966, 239602, 250174, 142204, 14728, 130138, 12355, 117954, 126980, 46333,
    209473, 164019, 71789, 185838, 66439, 158531, 199861, 116342, 199907, 159133, 112448, 71889,
    226819, 81455, 40116, 206534, 110078, 301831, 14263, 72116, 206591, 209594, 72156, 223322,
    277883, 13405, 233852, 43124, 212180, 103776, 14355, 170237, 327278, 178279, 170812, 130741,
    317666, 163457, 131900, 44280, 338144, 140415, 270183, 4246, 278164, 140428, 201376, 187820,
    46590, 132359, 140973, 132552, 218479, 206086, 227860, 294987, 62536, 144505, 55544, 74070,
    84219, 101517, 107581, 206853, 149413, 419217, 292560, 139568, 86189, 368644, 202303, 288814,
    218973, 202379, 355650, 114215, 62590, 209994, 389890, 57559, 227109, 191346, 313479, 207219,
    207290, 379915, 249981, 429874, 214236, 429899, 227237, 74886, 228533, 182964, 227253, 253137,
    57937, 344872, 341722, 401245, 255168, 245281, 430617, 7236, 214458, 289049, 219257, 224862,
    208384, 398960, 59053, 360710, 154925, 75681, 367019, 159941, 390999, 8362, 227385, 99322,
    301106, 354103, 215302, 311894, 329794, 339768, 424442, 429759, 428280, 281804, 276101,
    328902, 99789, 418050, 276643, 184862, 264930, 47854, 265294, 216508, 308066, 25080, 238753,
    345760, 318971, 227641, 271962, 204822, 430248, 208460, 426994, 226289, 373450, 207990,
    227760, 185726, 160653, 430082, 227782, 157699]
private theorem eq22 : m14 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [9946]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [9946]
private theorem eq24 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [285607, 100626, 38769, 199398, 78802, 100679, 303684, 27010, 157795, 272001, 332, 10006, 293,
    100730, 199430, 37594, 188208, 29308, 78955, 293773, 70116, 151061, 189567, 205516, 139850,
    373536, 147173, 217495, 28560, 311099, 64947, 220398, 152335, 42683, 108357, 217733, 108801,
    49602, 357213, 80047, 150575, 217641, 248811, 28026, 43999, 253628, 5354, 272808, 36328,
    261115, 239832, 278132, 379432, 310301, 220861, 27278, 139024, 100900, 1449, 288045, 30735,
    61789, 206237, 80235, 193882, 53666, 49555, 211620, 299335, 1900, 112344, 189723, 62193,
    136657, 158476, 29628, 272460, 282503, 82100, 201078, 109536, 351879, 38328, 129340, 304688,
    375279, 29973, 149190, 279377, 319476, 236683, 4262, 319505, 190268, 227980, 85292, 171246,
    199939, 320728, 302656, 139179, 141019, 31923, 84307, 397804, 218947, 202435, 87747, 338403,
    397601, 402125, 289063, 89240, 99214, 8034, 203315, 219367, 419800, 359836, 337747, 227488,
    308039, 92470, 219903, 394158, 266034, 217253]
private theorem eq25 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [108717, 9981, 285607, 38769, 66865, 100679, 9997, 125129, 94132, 27010, 10006, 123102, 79039,
    293, 53442, 287326, 79454, 37594, 332, 139850, 125766, 267666, 29308, 11876, 70116, 217495,
    46123, 196105, 95665, 311099, 220398, 239545, 12124, 30735, 61789, 1822, 40557, 227852, 53666,
    217641, 28026, 37989, 29416, 236478, 270865, 14914, 5354, 272808, 217723, 256091, 310301,
    144469, 37525, 66472, 139024, 260836, 217733, 112275, 34859, 206237, 80235, 80384, 302157,
    1900, 96259, 179296, 272460, 282503, 242169, 109536, 351879, 38328, 61908, 136579, 159159,
    304688, 405696, 375279, 117556, 65107, 4262, 132377, 118149, 199939, 239914, 253561, 206809,
    139179, 136922, 397804, 295299, 312726, 87747, 227231, 281744, 219367, 76480, 184619, 430543,
    308039, 326582, 92470, 219903, 204890, 388935, 208081]
private theorem eq26 : m22 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [157733, 34349, 111293, 266317, 48222, 26635, 157747, 134, 10058, 111819, 27278, 52568, 193332,
    38821, 241176, 107022, 150258, 293773, 157788, 150255, 193315, 157795, 104078, 100808, 64482,
    34442, 68227, 199376, 208640, 38936, 64039, 64684, 78993, 267986, 37627, 103107, 26788, 43631,
    27318, 42624, 10312, 79011, 49298, 157948, 189440, 27867, 34809, 148663, 53618, 322206, 27615,
    189248, 42854, 176819, 687, 161475, 221355, 37767, 205610, 205525, 10790, 210938, 10898,
    28059, 108753, 115565, 115437, 64614, 28184, 268477, 298968, 94695, 1306, 150777, 70962,
    79922, 45240, 46123, 357213, 66785, 199599, 70260, 43963, 1078, 2275, 158216, 158253, 243511,
    28290, 11183, 35436, 80114, 198436, 150435, 166966, 208771, 158170, 179057, 115678, 70481,
    150505, 160878, 42812, 161423, 45285, 53997, 158041, 211477, 109469, 217565, 160741, 109403,
    217579, 28026, 35403, 158198, 28218, 35958, 189478, 46000, 211514, 53666, 69381, 10970, 10985,
    49462, 112173, 161430, 211532, 108313, 205688, 38119, 209408, 64894, 68540, 28403, 150611,
    150709, 158232, 150880, 64913, 158431, 1330, 115748, 1395, 39149, 1206, 1801, 28607, 94621,
    158281, 151046, 29308, 64935, 54044, 196156, 299335, 211686, 211546, 142114, 189587, 2337,
    221096, 211599, 211615, 375261, 211626, 198292, 198497, 40629, 195286, 178064, 71529, 304215,
    186380, 250267, 250276, 211094, 226769, 211699, 211833, 291340, 186697, 13082, 311511, 53003,
    65010, 228188, 293261, 65298, 164108, 338100, 152159, 211882, 151472, 373566, 153090, 158662,
    12520, 272540, 193929, 189631, 255662, 253902, 415803, 223147, 109646, 111393, 149058, 195385,
    208863, 193989, 142920, 80730, 209051, 130431, 212149, 158991, 178082, 151399, 81832, 255883,
    200131, 71628, 211785, 161542, 186355, 13780, 348651, 233618, 159056, 209487, 218212, 211820,
    355300, 158531, 206485, 72957, 209157, 2187, 162056, 30896, 291538, 294487, 4074, 54512,
    221403, 221368, 158613, 14227, 211558, 158640, 280093, 243678, 72116, 130192, 381184, 151580,
    136601, 83313, 211974, 211993, 143388, 337607, 105523, 212073, 46530, 167589, 171230, 206742,
    205772, 85356, 30452, 105218, 72708, 212137, 262247, 129367, 51226, 159561, 223093, 270852,
    168681, 3676, 117348, 193944, 243149, 218193, 209455, 130412, 233614, 71606, 177316, 117408,
    14818, 36244, 151087, 159031, 161443, 186391, 197278, 321163, 209141, 322318, 166992, 128834,
    314999, 217677, 217956, 136475, 267037, 73060, 272980, 209201, 151585, 54982, 209225, 158716,
    116820, 163433, 226865, 72315, 211942, 14402, 117569, 258523, 180953, 176140, 43175, 137243,
    222952, 236690, 217883, 166295, 98030, 140752, 177421, 4343, 46220, 261420, 212345, 152541,
    45549, 108067, 196239, 364433, 170492, 36618, 131121, 255853, 36666, 212384, 321412, 313015,
    31607, 177425, 117114, 30312, 190268, 341035, 212410, 299976, 293521, 212681, 29182, 164744,
    212108, 97140, 370699, 209402, 228313, 105189, 74021, 144505, 346786, 35806, 153019, 63498,
    50367, 5638, 138894, 235528, 29600, 194056, 160822, 71789, 167404, 396478, 72229, 211935,
    212470, 162095, 193699, 362109, 168611, 177087, 95973, 143838, 190341, 180887, 278084, 50672,
    261992, 212501, 162173, 159255, 153184, 212316, 113158, 301900, 149190, 55761, 143314, 45534,
    53103, 3128, 262372, 212000, 243890, 29998, 190150, 175940, 144035, 84790, 161578, 186003,
    29029, 212549, 206011, 188503, 253928, 125940, 151744, 55135, 151772, 84840, 15403, 212570,
    181473, 72572, 117012, 197671, 200451, 159380, 84888, 143429, 51010, 167187, 159426, 212577]
private theorem eq27c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [209266, 29045, 193804, 46566, 3439, 212593, 3445, 344257, 304577, 152778, 167607, 4896, 319352,
    48658, 218462, 211153, 149323, 132633, 294353, 212703, 236962, 199968, 201437, 335668, 117273,
    5130, 212448, 294503, 72322, 226888, 322620, 83175, 31253, 138787, 379432, 130891, 61964,
    140455, 53121, 212736, 35743, 131016, 212753, 151909, 67308, 288231, 228298, 293681, 331703,
    261454, 31820, 30444, 149098, 227874, 74100, 394238, 212787, 190576, 393380, 408436, 319550,
    410000, 394284, 221527, 212874, 18260, 212880, 177505, 316749, 218622, 181890, 181915, 212931,
    282771, 368350, 181937, 171437, 212960, 390754, 430602, 56548, 396761, 113767, 431339, 111960,
    137885, 343481, 394449, 213070, 213087, 213103, 98627, 256152, 213132, 118418, 198877, 327496,
    213152, 213180, 250967, 56672, 18638, 5749, 86426, 383597, 223782, 237409, 320266, 213238,
    213258, 105903, 5856, 209729, 357926, 267917, 5945, 359719, 392967, 331836, 316033, 201846,
    213366, 270466, 213402, 213411, 213436, 6262, 6316, 191093, 365755, 369486, 283084, 197884,
    394484, 213513, 213551, 234207, 211228, 57159, 202162, 195551, 241517, 371140, 274445, 19669,
    138035, 394944, 230592, 244930, 188741, 288792, 87270, 141326, 213744, 394590, 332066, 202355,
    138075, 213805, 274590, 381841, 213808, 395037, 415364, 118761, 197898, 194630, 57621, 213942,
    202682, 213957, 213973, 219073, 230808, 421920, 213996, 325895, 373989, 283204, 87627, 379068,
    214051, 195616, 214074, 172161, 207299, 6924, 374808, 397601, 214309, 343943, 119166, 183012,
    154009, 214325, 164924, 75111, 214409, 164943, 424365, 318254, 214441, 428795, 402139, 20969,
    428696, 326007, 21086, 428711, 408142, 275166, 75485, 172585, 254592, 371195, 346625, 231294,
    365928, 424880, 88576, 385521, 326748, 159808, 214512, 382044, 67924, 252052, 214534, 202863,
    32997, 210153, 7801, 210171, 69528, 356024, 379150, 430424, 58658, 21821, 384958, 172797,
    166558, 159891, 207392, 331037, 58733, 214602, 214636, 41793, 214681, 347106, 126658, 406076,
    214713, 306622, 432123, 343543, 318402, 214761, 33145, 398957, 214844, 154934, 356163, 214874,
    354717, 22281, 214885, 285822, 390984, 210235, 214933, 33296, 259677, 214949, 408348, 210254,
    186178, 89490, 8034, 129398, 299684, 398978, 214982, 214997, 215020, 354477, 275826, 215039,
    372476, 41825, 374043, 225116, 75929, 215066, 8240, 22597, 231874, 425352, 198279, 301106,
    155263, 198024, 215219, 184024, 215268, 215292, 187951, 215324, 326136, 314093, 215341,
    215356, 99449, 329794, 173772, 120702, 245889, 215430, 424425, 90274, 76487, 378352, 418973,
    433490, 155546, 336424, 166919, 424730, 215484, 429751, 215546, 245985, 215562, 8828, 413898,
    397173, 380837, 173995, 322414, 76849, 215637, 241784, 45035, 215660, 366268, 246157, 417630,
    161716, 240185, 345499, 336606, 156054, 9072, 174184, 215733, 428135, 215797, 215811, 215830,
    386324, 433250, 203767, 421819, 23770, 9321, 388049, 168796, 360134, 193047, 350626, 421268,
    156223, 215907, 38693, 215961, 387239, 418291, 215984, 337303, 362045, 418050, 197239, 77077,
    216142, 267559, 412811, 199156, 24235, 216179, 9695, 160155, 184913, 121617, 354898, 174638,
    232515, 9806, 271447, 216240, 77327, 350667, 216256, 168824, 168145, 165563, 189431, 430542,
    134083, 216346, 216358, 216381, 216399, 48751, 219611, 234631, 216412, 400228, 290583, 24735,
    225746, 156742, 216444, 216473, 398417, 174789, 134365, 160188, 216486, 425381, 299828,
    280647, 400299, 329198, 229227, 216537, 375144, 216549, 216569, 413337, 315936, 382405,
    291454, 216634, 216654, 372125, 216671, 146434, 301369, 125096]
private theorem eq27c450 : m27c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1,
  0) c27c450 = m27c450 := by decide +kernel
private noncomputable def c27c900 : List Nat :=
  [25052, 25151, 371048, 146472, 78184, 141573, 406913, 25218, 122157, 146568, 421876, 279793,
    317265, 345940, 37352, 25671, 420215, 37365, 161750, 33978, 217011, 407780, 298337, 168261,
    48035, 265889, 135435, 160505, 425942, 204707, 217129, 175377, 321681, 240929, 210561, 217190,
    34204, 204986, 350219, 208443, 406805, 248174, 217244, 204998, 161207, 217312, 210675, 217365,
    217395, 333672, 401944, 391163, 324967, 359869, 26477, 389089, 157553, 157598, 157615, 157631,
    384542, 160643, 157692, 168380]
private theorem eq27c900 : m27c450 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1,
  1, 0) c27c900 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, -2) (1, 1, 0)
  ((c27c0 ++ c27c450) ++ c27c900) = m27 := (fastChain (fastChain eq27c0 eq27c450) eq27c900)
private noncomputable def c28c0 : List Nat :=
  [32, 114810, 9952, 45155, 63058, 9993, 38769, 160735, 52620, 10274, 26956, 34484, 94060, 26809,
    27082, 199449, 285624, 34630, 10109, 53404, 536, 94207, 100681, 112081, 27014, 42935, 48888,
    266360, 45186, 129137, 34677, 10386, 205384, 45214, 34704, 94280, 311015, 44632, 27283, 487,
    64471, 107173, 157849, 94844, 69953, 157868, 150287, 27186, 163756, 210777, 161269, 52634,
    160703, 161258, 43675, 303800, 161282, 100968, 193445, 10694, 34566, 27616, 178040, 240708,
    1572, 52877, 49635, 49365, 175761, 115444, 61633, 220357, 43858, 79300, 402487, 271469, 10754,
    1630, 11125, 266519, 189513, 69357, 49864, 109989, 161333, 95514, 147159, 150454, 125672,
    259362, 11772, 27738, 220766, 206237, 299121, 1715, 124930, 221085, 150661, 150673, 35310,
    114888, 52716, 242135, 39844, 158088, 112319, 169586, 168469, 11253, 64947, 112038, 39457,
    142080, 150720, 49899, 71070, 45390, 70620, 199730, 293985, 266677, 80976, 189635, 28342,
    1613, 193503, 128729, 158910, 95365, 35250, 198156, 140322, 158403, 205840, 28285, 125153,
    63185, 221440, 14717, 104586, 123541, 13529, 130337, 63739, 2504, 220473, 29508, 266923,
    326663, 158476, 13910, 12965, 166819, 39730, 13116, 73031, 110041, 128902, 127466, 241249,
    82631, 56379, 83665, 104723, 17605, 147880, 17660, 220873, 1504, 151061, 70517, 293026,
    150825, 150873, 108877, 151020, 39633, 12038, 167018, 36053, 180790, 114938, 112336, 280983,
    185794, 206350, 167267, 321998, 54863, 50026, 104674, 151119, 43046, 101773, 217791, 222837,
    82974, 187751, 82100, 151209, 255742, 151525, 111428, 149950, 229366, 206609, 152227, 291016,
    159212, 112732, 282544, 72392, 152377, 74440, 4257, 16766, 222407, 167487, 3189, 82661, 15422,
    14492, 3250, 55185, 268414, 152566, 167535, 211120, 152579, 161001, 168642, 38446, 17149,
    218069, 131074, 220426, 55935, 235685, 3566, 248028, 163267, 45594, 153561, 30493, 74044,
    55544, 97182, 105827, 164421, 85499, 312929, 346818, 74133, 97201, 104422, 12177, 64788,
    150854, 95395, 193459, 52900, 28141, 188266, 242391, 294056, 322519, 130355, 61852, 69009,
    229397, 189723, 36196, 259711, 250200, 158306, 228088, 250055, 198364, 193567, 125807, 54308,
    253643, 362084, 46349, 54342, 293611, 159104, 169258, 50497, 129169, 13160, 151510, 152160,
    50592, 261115, 72191, 164503, 159184, 180857, 270139, 168934, 72293, 218259, 101973, 123715,
    116895, 280097, 190352, 299269, 226904, 217862, 15179, 194150, 240581, 196545, 131822, 127310,
    65390, 160981, 162179, 311592, 96849, 347854, 226674, 74463, 320668, 130788, 372247, 262073,
    5411, 17954, 40961, 152485, 137288, 15276, 166356, 137405, 190405, 125913, 125925, 313107,
    125975, 73806, 267885, 400142, 72612, 170950, 181061, 198378, 250494, 62327, 158796, 28639,
    304513, 143474, 152611, 209299, 218403, 36624, 209658, 375463, 56425, 218118, 83801, 40507,
    18141, 194309, 117914, 17640, 158870, 200742, 270838, 56247, 181226, 206212, 425038, 190604,
    98447, 312251, 317060, 144634, 132882, 196710, 221562, 194472, 144922, 288520, 285549, 191014,
    341362, 400426, 113878, 310917, 18900, 221631, 426622, 374679, 283026, 171743, 145436, 6506,
    235794, 87108, 221750, 57583, 194616, 220614, 220639, 172023, 358148, 263470, 172374, 159777,
    322100, 255190, 58161, 325991, 275112, 67801, 408145, 88477, 400713, 369841, 410771, 275272,
    154627, 154646, 264228, 8003, 168744, 311985, 361789, 159958, 155166, 228719, 155215, 316802,
    299723, 404506, 167955, 168767, 168012, 41900, 402881, 371342, 194934, 8913, 192769, 194972]
private theorem eq28c0 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 3, -4) (1, 1, 0)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [155760, 413586, 155903, 342308, 62708, 195067, 156073, 249949, 174270, 184536, 9484, 156192,
    9524, 174527, 384994, 47790, 358886, 197428, 24293, 121573, 51801, 33782, 121682, 219594,
    160170, 24618, 407334, 433515, 43481, 425362, 134389, 134484, 240552, 416717, 363597, 252347,
    92373, 314555, 216773, 279740, 350110, 135284, 149751, 350142, 431959, 162980, 93700, 161788,
    284542, 279166, 412023]
private theorem eq28c450 : m28c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 3, -4) (1, 1,
  0) c28c450 = m28 := by decide +kernel
private theorem eq28 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 3, -4) (1, 1, 0)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat :=
  [20, 93896, 53385, 260702, 52586, 63077, 252743, 220088, 10114, 150296, 42588, 34533, 39363,
    107187, 94399, 70350, 43706, 163896, 26921, 124452, 267640, 94918, 61757, 44026, 104535,
    108885, 4792, 39214, 28391, 11101, 39152, 104374, 150650, 13866, 50051, 236683, 162320, 30291,
    152991, 346811, 160799, 195831, 266589, 69449, 107057, 52856, 290020, 29265, 61723, 266491,
    351620, 95055, 64081, 82804, 193914, 260209, 292423, 147344, 400872, 279606, 101347, 40050,
    151462, 304284, 44858, 229493, 123393, 115080, 354423, 50810, 97963, 171155, 190453, 43273,
    31620, 36715, 158845, 98351, 38516, 294388, 218167, 338199, 97184, 273633, 150125, 335729,
    255018, 86400, 427739, 195580, 222101, 191667, 231018, 183396, 306664, 411956, 203873, 165490,
    195194, 157162, 433462, 93049, 356624, 78548, 185670]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20, 93896, 53385, 69626, 300211, 94288, 340019, 63077, 121, 220088, 150296, 94399, 70350,
    279240, 66354, 303783, 95055, 205830, 267640, 271396, 195703, 201351, 37636, 124452, 39214,
    205488, 158114, 36025, 148692, 222243, 128583, 217749, 28862, 38065, 138872, 94013, 160799,
    80539, 158015, 70810, 29265, 300286, 1641, 1199, 205860, 351620, 108885, 217648, 400872,
    200163, 96398, 180611, 40050, 151462, 40116, 44858, 65373, 115080, 105482, 354423, 97942,
    221215, 16750, 193748, 396679, 151941, 190453, 209325, 31620, 158845, 124898, 193638, 117283,
    107560, 97184, 152122, 391592, 255018, 150166, 114119, 195580, 207193, 182747, 427794, 231018,
    164906, 318213, 183396, 306664, 183850, 411956, 168120, 195194, 168849, 157162, 93049, 124332]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20, 93896, 53385, 285607, 37534, 300211, 26649, 340019, 93972, 268002, 69688, 150296, 27036,
    42838, 63077, 45786, 272158, 121, 199430, 101051, 107187, 48830, 303053, 220088, 279240,
    408045, 69331, 42588, 43706, 124452, 94918, 61757, 1555, 254344, 69449, 52856, 11101, 260209,
    13866, 195703, 4792, 168657, 132343, 30291, 160791, 104535, 107057, 294039, 1437, 61723,
    36025, 111858, 266491, 1753, 42736, 150650, 128583, 193914, 158438, 151462, 14978, 115080,
    105482, 236683, 193748, 36715, 158845, 152991, 338199, 273633, 31978, 152122, 335729, 196271,
    222095, 244839, 191667, 421108, 164906, 7178, 183396, 166620, 338942, 203873, 165490, 9544,
    195194, 421003, 366830, 26234]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [37534, 52537, 93972, 121, 27093, 268002, 260702, 300211, 340019, 69688, 293751, 42838, 10037,
    189, 150298, 27036, 94025, 272158, 101051, 107187, 48830, 27221, 49287, 45786, 69331, 45772,
    95055, 236171, 464, 66354, 303783, 129450, 11101, 805, 108724, 139920, 1118, 302157, 271396,
    94342, 11751, 70299, 10380, 158387, 1753, 48845, 128583, 49565, 222047, 217749, 217648, 28862,
    12931, 105640, 195703, 138872, 17750, 243370, 205488, 61757, 269622, 195831, 1555, 269892,
    1437, 36025, 12064, 266491, 217641, 310168, 268503, 200058, 170701, 158438, 96487, 151462,
    4087, 139422, 220527, 294529, 147681, 170295, 151680, 105482, 319476, 236683, 126180, 4176,
    193748, 113199, 67203, 270423, 131984, 195889, 4452, 30060, 252798, 73790, 371576, 111611,
    144285, 158845, 348152, 338199, 38065, 62018, 200757, 218602, 310531, 335729, 86380, 407039,
    417460, 380369, 222101, 57708, 194767, 421108, 341758, 164906, 318213, 7178, 227322, 166620,
    222140, 380725, 120941, 203873, 24361, 270349, 225741, 156892, 219804, 298060, 162965, 26234,
    227760]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33c0 : List Nat :=
  [69626, 10006, 52537, 37513, 114810, 45155, 38769, 9993, 121, 189, 199449, 199398, 34484, 34546,
    340019, 199375, 69688, 53404, 48888, 266360, 10206, 169411, 300211, 34704, 37594, 27010,
    27036, 27093, 42545, 69772, 103047, 100681, 108739, 42935, 108724, 150298, 298923, 163756,
    79058, 39119, 210777, 186892, 94844, 94013, 161269, 161258, 217536, 161282, 10562, 78955,
    68262, 217509, 139920, 303783, 236171, 578, 39300, 39407, 206237, 114830, 917, 205488, 29265,
    196105, 302157, 61633, 125553, 188208, 168469, 80047, 80056, 205516, 157868, 161333, 217629,
    217641, 100988, 49864, 35972, 70620, 11751, 27738, 293993, 61789, 198156, 189548, 221085,
    61649, 79910, 112270, 285480, 205550, 220766, 409794, 63185, 128583, 139352, 1613, 158088,
    150911, 311099, 150575, 80218, 28001, 49565, 199802, 1353, 161497, 269622, 80539, 158015,
    39633, 107292, 142196, 217648, 30987, 12177, 95395, 158403, 12161, 205840, 1715, 150661,
    105277, 217749, 14728, 61852, 253947, 229397, 67351, 39943, 206350, 167267, 158476, 43046,
    29651, 217804, 201164, 209523, 13160, 81455, 217685, 287902, 147681, 82631, 167487, 17093,
    218069, 179402, 141019, 147880, 38065, 312929, 138872, 74133, 49899, 42651, 199746, 80235,
    1641, 169586, 208835, 199730, 205860, 37721, 380108, 2458, 193976, 200896, 151232, 198364,
    189286, 193567, 362084, 199854, 96398, 176045, 82100, 2172, 160901, 200255, 73007, 96487,
    255742, 303179, 17778, 124659, 205750, 111428, 169662, 261115, 209594, 290191, 223330, 116867,
    240581, 196545, 320161, 104996, 338135, 319476, 74463, 241249, 362152, 218031, 50824, 392785,
    16750, 270422, 371576, 105640, 105060, 83652, 334861, 218336, 209325, 98182, 212656, 153467,
    54689, 346297, 132459, 206760, 196652, 199939, 273613, 164771, 137570, 148707, 117914, 259282,
    218486, 5045, 85499, 72733, 97184, 101507, 17750, 243370, 206212, 104422, 70913, 288045,
    95661, 68551, 294056, 69009, 50009, 259711, 54836, 209462, 217951, 45474, 125793, 253643,
    316119, 82974, 187751, 39730, 340651, 201110, 36314, 4087, 71412, 209556, 201179, 49785,
    142231, 151551, 14263, 72191, 303245, 105379, 217974, 217813, 293483, 294529, 151632, 212232,
    123715, 389401, 280097, 270145, 217862, 178983, 149173, 40894, 105482, 222982, 372247, 50869,
    163203, 67492, 360516, 54636, 218042, 15422, 200444, 218061, 187214, 195703, 201351, 161001,
    304513, 152611, 36624, 82718, 56425, 102233, 218118, 209673, 131154, 144285, 201376, 229995,
    62436, 139140, 209387, 123886, 158853, 55508, 153561, 378423, 348152, 294750, 200757, 181226,
    18193, 195466, 218547, 218602, 132882, 331756, 218677, 86380, 223752, 255018, 255036, 191014,
    221631, 218752, 359361, 319639, 206901, 242958, 425144, 209875, 145436, 357521, 385208,
    372679, 6506, 419938, 32229, 419965, 218947, 423191, 202326, 218966, 202431, 330923, 221750,
    118792, 219046, 118869, 336036, 323327, 214303, 194767, 224646, 256679, 355233, 164906,
    302205, 191752, 322100, 21569, 202809, 337551, 202896, 384645, 88955, 119784, 361746, 319773,
    219296, 166185, 168726, 120040, 347175, 219323, 219333, 219349, 173251, 408575, 219391,
    299703, 22907, 319816, 76748, 371342, 120941, 195777, 392391, 192783, 219471, 373128, 360992,
    333034, 364903, 336665, 210396, 348562, 9484, 156303, 423793, 297613, 430633, 174527, 247564,
    156510, 121579, 404562, 24434, 204310, 232572, 385842, 270349, 219594, 91841, 406904, 219689,
    219711, 319897, 416717, 219769, 219804, 308039, 345736, 411712, 279740, 64349, 391130, 52435,
    405640, 430248, 100361, 135779, 61267, 359290]
private theorem eq33c0 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, -4) (1, 1, 0)
  c33c0 = m33c0 := by decide +kernel
private noncomputable def c33c450 : List Nat := [93393,135869,210620,124332,220022,220042,26489]
private theorem eq33c450 : m33c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, -4) (1, 1,
  0) c33c450 = m33 := by decide +kernel
private theorem eq33 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, -4) (1, 1, 0)
  (c33c0 ++ c33c450) = m33 := (fastChain eq33c0 eq33c450)
private noncomputable def c34 : List Nat :=
  [32, 20, 93896, 100626, 43675, 69708, 160735, 94288, 94207, 63077, 34475, 44632, 10274, 124458,
    27186, 63058, 112081, 26809, 303800, 285624, 536, 37636, 69953, 193445, 178040, 199545,
    157849, 311015, 478, 70656, 267640, 10386, 487, 160799, 271396, 69809, 128622, 109989, 95055,
    114888, 45186, 136936, 39844, 11975, 158114, 28545, 147159, 150673, 240708, 80482, 49635,
    205830, 95514, 36025, 280983, 228088, 321998, 28862, 40116, 65373, 128902, 221215, 17954,
    4257, 151941, 31620, 248028, 124898, 132781, 199715, 1572, 28519, 128729, 70810, 1630, 158902,
    150825, 35250, 193459, 1199, 351620, 148692, 208796, 147254, 1867, 304135, 242391, 130337,
    65288, 266923, 123599, 54308, 233688, 73031, 131822, 152377, 301904, 226668, 311592, 347854,
    320668, 262073, 5411, 137288, 170454, 46507, 83801, 14591, 193638, 117283, 74044, 97182,
    220873, 206181, 56247, 201964, 256351, 207193, 231018, 110650, 154627, 168744, 311985, 220686,
    203612, 184536, 195194, 234606, 430364, 421478, 216773, 227634, 335378]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [100626, 57, 298898, 172, 94288, 161244, 37636, 69813, 34475, 44632, 94115, 142039, 42683,
    198416, 48517, 68490, 478, 79187, 157849, 208124, 193445, 12283, 199430, 147173, 267640,
    199545, 166790, 79574, 145, 42840, 463, 139337, 217733, 193459, 166957, 70299, 242135, 129740,
    69953, 34920, 248594, 402510, 10754, 128729, 199638, 49527, 69928, 199228, 125601, 48909,
    151006, 1199, 95055, 95070, 221050, 139885, 71283, 137019, 136936, 46246, 28545, 269909,
    124930, 208796, 37891, 115639, 36196, 359710, 31000, 199715, 28497, 70940, 11975, 193503,
    1449, 80362, 63682, 45382, 299086, 284667, 66386, 351620, 222243, 304135, 209027, 109504,
    221164, 200300, 286179, 40116, 376072, 50583, 153116, 160960, 72390, 221201, 4257, 48939,
    30159, 301964, 206062, 96967, 56456, 31620, 65232, 179940, 200602, 15969, 65743, 55544, 80482,
    49571, 52807, 28233, 70718, 70517, 11057, 208821, 13444, 36104, 200058, 200935, 206324,
    194042, 123599, 250251, 28862, 200163, 151301, 2049, 199907, 128863, 109536, 71958, 223268,
    39613, 83027, 292305, 13271, 357230, 50592, 158702, 206608, 40199, 291016, 162133, 406668,
    170295, 194150, 55786, 301904, 96849, 140396, 127331, 222275, 48648, 4452, 30060, 31422,
    127110, 113291, 5515, 170454, 143532, 190217, 151941, 14591, 261743, 178363, 209370, 181164,
    242913, 16137, 124898, 286280, 193638, 117283, 209718, 17644, 97182, 206181, 181758, 379874,
    230111, 392695, 113878, 381725, 274331, 114050, 263116, 141302, 274567, 211247, 207193,
    207210, 231018, 161080, 423252, 394688, 220268, 245563, 433208, 228667, 89317, 386818, 394769,
    76088, 183959, 194934, 8913, 155744, 203612, 297289, 221004, 430215, 307492, 204125, 207728,
    60616, 430364, 386272, 42306, 221027, 258277, 404801, 335378]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [267828, 32, 93972, 63058, 52612, 10109, 42838, 45186, 94207, 160735, 45214, 49287, 94280,
    10274, 27082, 27186, 199430, 112081, 69953, 111544, 536, 193445, 39191, 463, 178040, 11772,
    45772, 1118, 220357, 70299, 242135, 10037, 311015, 10386, 64471, 45786, 43858, 115444, 109989,
    150454, 107173, 150287, 487, 186576, 39457, 27221, 30691, 260923, 266635, 28545, 48845,
    302311, 13529, 29450, 157849, 240708, 39844, 284667, 36025, 1693, 12038, 1314, 167018, 11101,
    266491, 124930, 136629, 1867, 130337, 220473, 166819, 151201, 164115, 282544, 72392, 128902,
    4257, 70887, 61757, 150720, 11125, 193503, 128729, 49635, 63682, 2297, 151006, 193459, 140322,
    11253, 39884, 28285, 1753, 147254, 193914, 180792, 200058, 130151, 266923, 185820, 285694,
    67380, 321998, 12931, 280113, 82017, 159104, 233688, 129169, 359710, 109536, 73031, 50592,
    139422, 152227, 346744, 291016, 221384, 35705, 170295, 299269, 15179, 153209, 152377, 311592,
    96849, 347854, 5411, 17954, 152485, 113199, 166356, 4452, 137395, 30060, 14492, 267885, 50987,
    250494, 158796, 55935, 132786, 190604, 142461, 285549, 113878, 110443, 426622, 390545, 424014,
    21760, 154646, 155166, 352983, 299723, 220710, 194972, 155744, 155760, 369224, 342308, 174262,
    184536, 174272, 90962, 156192, 225741, 24618, 353439, 425362, 134452, 240647, 216773]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [267828, 32, 100626, 57, 63090, 314, 45214, 94205, 172, 45186, 34475, 45772, 49287, 42838,
    48517, 284593, 10037, 128503, 27186, 478, 400341, 69809, 536, 39191, 463, 61680, 199430,
    161244, 112126, 115444, 139850, 150287, 11772, 166790, 70299, 242135, 79300, 210951, 136353,
    221050, 101051, 69928, 186576, 30691, 266635, 10958, 320668, 200576, 311015, 368546, 70942,
    70535, 49635, 28698, 36025, 11101, 1753, 199685, 147254, 1861, 321272, 13529, 200058, 162108,
    346744, 110184, 96967, 68488, 260923, 11678, 294017, 12139, 49571, 52807, 1578, 136936, 28233,
    46246, 1437, 299117, 80362, 11057, 63682, 2297, 151006, 284667, 28285, 64947, 302311, 180790,
    248870, 80669, 148765, 200883, 116699, 109504, 285694, 67380, 12931, 2049, 50051, 13984,
    233688, 199907, 359710, 200300, 164115, 109536, 143056, 304267, 167335, 40116, 140182, 139422,
    304688, 291016, 406668, 221384, 96839, 96849, 140396, 4163, 5411, 113199, 48648, 30060, 50987,
    127110, 158796, 4767, 413004, 142461, 352207, 201776, 76088, 194972, 155760, 156192, 225741,
    168841, 134452, 78100, 386272]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [267828, 32, 52537, 26682, 45155, 63058, 37534, 9993, 93972, 34502, 121, 52620, 300211, 45214,
    100827, 189, 125490, 69688, 160735, 42838, 45186, 150298, 268002, 199430, 129137, 27014,
    45349, 34630, 26956, 26755, 293751, 27036, 53404, 464, 45786, 487, 100681, 94844, 34704,
    10386, 108739, 536, 27293, 27186, 10037, 463, 94207, 94280, 161258, 107169, 163756, 311015,
    42588, 101051, 42715, 272158, 64471, 43858, 240708, 69331, 45772, 150287, 259362, 311060,
    157849, 94342, 115444, 186576, 271469, 1118, 34987, 157868, 28675, 36025, 266519, 11772,
    48830, 1555, 221085, 150454, 39457, 242135, 63717, 61698, 11253, 12282, 30691, 49864, 35910,
    136936, 95514, 12038, 111858, 11101, 42736, 64081, 288049, 2508, 70887, 136323, 158387, 1613,
    39407, 150873, 199756, 80235, 2297, 112319, 64910, 168469, 284667, 1693, 1715, 1753, 136629,
    222047, 13529, 130337, 29448, 2524, 255742, 164115, 209523, 55834, 126180, 241249, 82631,
    167487, 168657, 269892, 193503, 294039, 71070, 49635, 158114, 151020, 140322, 1470, 39884,
    28285, 12064, 147254, 1867, 80976, 123541, 180792, 250174, 50026, 12931, 185777, 73006,
    370658, 139422, 54582, 244020, 161553, 72191, 206609, 17824, 44884, 127466, 105482, 311592,
    347854, 74463, 50784, 5411, 50824, 193748, 131984, 195889, 4452, 137395, 30060, 125925,
    267885, 50987, 31413, 105640, 250494, 147806, 187200, 211120, 195703, 55935, 104422, 61757,
    11158, 290020, 150854, 299117, 95661, 39617, 208835, 311099, 12088, 193914, 294056, 80669,
    69009, 130151, 180494, 228088, 250055, 200949, 243588, 167267, 193567, 104859, 169914, 362084,
    96326, 54342, 43046, 101773, 12965, 101347, 13984, 50497, 160901, 82285, 294065, 151510,
    17778, 152160, 205750, 38368, 291016, 159173, 170778, 128889, 261928, 159212, 294529, 153151,
    105418, 280097, 151680, 362125, 217862, 317666, 35727, 169984, 196545, 127310, 153209, 152416,
    319476, 236683, 4180, 50857, 17954, 212040, 16766, 73569, 152485, 147746, 166356, 190405,
    4470, 252798, 159372, 73790, 31431, 170950, 341150, 111611, 158796, 218061, 28639, 152579,
    4792, 168646, 159493, 218118, 209317, 317060, 218602, 310531, 190731, 250888, 315746, 195519,
    335729, 341336, 285549, 18900, 105981, 56817, 421044, 407039, 86555, 426622, 420626, 196271,
    222095, 409687, 380369, 57072, 145512, 19381, 139679, 218889, 159731, 421108, 57976, 341758,
    164906, 75218, 7178, 289048, 21555, 21628, 154627, 21932, 154646, 114458, 167955, 168047,
    414417, 90310, 197105, 90329, 342059, 337772, 284043, 192783, 194972, 155760, 413586, 59850,
    342308, 337556, 162727, 316660, 60122, 90962, 316964, 156192, 384050, 203873, 385842, 326204,
    225741, 174738, 324554, 353439, 425362, 185132, 134484, 219804, 298060, 92379, 216773, 279740,
    383385, 333448, 221925, 157221, 162965]
private theorem eq38 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [53385, 9952, 114810, 220088, 10274, 26649, 27082, 199449, 34485, 112081, 266343, 38769, 279240,
    48888, 34879, 402487, 69953, 79300, 43706, 27616, 142767, 34566, 52716, 260209, 34677, 94918,
    49365, 12307, 1572, 69449, 1089, 161333, 407610, 189635, 136946, 220787, 64984, 220473, 13866,
    151136, 178040, 269622, 195831, 104535, 52856, 158088, 147422, 300286, 52877, 61723, 70620,
    299121, 205840, 28141, 221440, 104674, 46349, 82974, 187751, 13977, 39730, 72970, 280791,
    151551, 229366, 14978, 308996, 83211, 15179, 72392, 128902, 279371, 282660, 159273, 270423,
    125913, 167513, 55185, 151866, 152611, 151935, 190452, 113878, 191667, 172374, 159785, 380725,
    299723, 402881, 155903, 433515, 51920, 156892, 421003, 366830, 161760]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [9952, 37513, 114810, 266343, 34484, 27082, 199449, 10274, 112081, 284593, 266360, 69953, 38769,
    48888, 39300, 400341, 94025, 10206, 34566, 139920, 27616, 236171, 111544, 49365, 39844,
    217625, 11751, 52716, 407610, 94918, 39191, 52877, 302157, 255543, 253947, 220473, 206606,
    143973, 4257, 105060, 53493, 178040, 269622, 158088, 161333, 70620, 205840, 28141, 217641,
    189612, 39706, 326663, 185794, 81860, 54308, 104674, 46349, 82974, 187751, 39730, 96487,
    140182, 229366, 303245, 308996, 180857, 17914, 15179, 67203, 270423, 194464, 142461, 41449,
    18730, 113878, 251204, 194767, 172374, 318213, 159777, 299723, 402881, 270349, 433515, 156892,
    280037]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [9952, 26656, 37513, 26649, 266343, 112095, 43706, 34485, 94212, 34566, 27791, 147182, 27200,
    79300, 136381, 34879, 46017, 94025, 27616, 52856, 11536, 11107, 142767, 293921, 128503, 27386,
    205840, 388267, 260209, 78913, 34679, 111544, 94918, 27942, 61723, 52716, 407610, 189635,
    255543, 220473, 39730, 14978, 308996, 105060, 152611, 37594, 53493, 178040, 12307, 1089,
    158088, 158910, 288045, 52877, 49971, 124930, 13498, 64984, 301877, 39706, 112985, 104674,
    151136, 158545, 72970, 140250, 140182, 50588, 160958, 180857, 393645, 36463, 282660, 159273,
    143973, 170906, 31619, 288423, 374657, 171561, 142461, 113878, 213312, 6060, 251153, 251204,
    295635, 405909, 159785, 172767, 155903, 168139, 279989, 156892, 280037, 255489, 246746]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [37513, 266343, 301758, 34484, 94212, 396, 284593, 112095, 39279, 78913, 128503, 128488, 139850,
    139920, 400341, 38769, 10206, 136381, 11536, 94025, 111544, 39300, 11107, 64014, 236171,
    10163, 27386, 39191, 266635, 302157, 142767, 11751, 189501, 253947, 34679, 27942, 61723,
    129811, 11196, 217641, 255543, 82974, 199907, 206606, 308996, 143973, 37594, 1249, 139352,
    1089, 158088, 288045, 61741, 317560, 407610, 13477, 35514, 321394, 151136, 109536, 54895,
    136691, 140182, 50588, 304688, 393645, 43141, 194183, 230046, 105060, 164366, 31619, 309213,
    413004, 144757, 374657, 142461, 41449, 18730, 110443, 213312, 6060, 251204, 295635, 6288,
    194767, 405909, 172375, 172767, 358609, 363349, 280037, 255489, 392525]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [267828, 32, 37513, 52537, 10006, 26682, 9993, 37534, 93972, 45155, 38769, 34502, 121, 45214,
    189, 63090, 45186, 42838, 300211, 150298, 69688, 314, 199430, 199449, 27010, 10037, 139850,
    464, 128503, 27186, 27293, 45786, 101051, 163746, 37594, 10206, 199398, 103047, 45772, 34484,
    284593, 27036, 108739, 34704, 94844, 111544, 161258, 463, 236171, 311015, 42715, 70299,
    302157, 26956, 52620, 94342, 150287, 136381, 139920, 917, 242135, 69331, 487, 53493, 258423,
    199201, 11772, 221050, 298923, 39191, 94489, 229271, 400341, 1118, 217641, 78955, 128488, 536,
    186576, 369470, 11751, 39300, 36025, 64014, 42736, 48830, 157868, 115444, 158397, 35972,
    28698, 12038, 266635, 80362, 284667, 66354, 70887, 136323, 368546, 61702, 1172, 299117,
    199756, 63682, 2297, 61741, 1693, 1753, 111528, 13529, 14728, 200058, 199907, 255742, 96839,
    73610, 55935, 30691, 150720, 11125, 11678, 12133, 49571, 35912, 139352, 1609, 46246, 1437,
    49635, 1830, 112311, 64910, 168469, 151020, 1470, 39884, 311099, 12064, 11101, 147254, 105277,
    188270, 272053, 124952, 69009, 253947, 130151, 123325, 82017, 96487, 164115, 209527, 206606,
    223330, 164503, 299528, 105482, 319476, 96891, 74463, 50784, 143973, 50824, 113199, 48648,
    137395, 30060, 371576, 105060, 250494, 293944, 11158, 269892, 136936, 70718, 39407, 288045,
    151006, 158403, 11253, 208835, 28285, 1715, 11072, 303983, 380108, 301870, 193914, 28738,
    180792, 248870, 80669, 259711, 185794, 243588, 206350, 50026, 12931, 362084, 96326, 163115,
    280113, 322228, 2088, 101347, 13984, 159104, 82083, 2857, 201110, 4087, 109536, 143056, 13160,
    304267, 30987, 140182, 261115, 139422, 304688, 291016, 293483, 294529, 362125, 127589, 170830,
    320161, 236817, 152416, 194183, 140396, 242382, 351907, 279641, 222941, 223414, 4176, 5411,
    50869, 16750, 163203, 212040, 193748, 152485, 105547, 131984, 195889, 4452, 230046, 125925,
    15430, 73790, 50987, 105640, 158796, 168646, 218383, 164366, 273511, 209325, 17247, 413004,
    132786, 362282, 218602, 273992, 374657, 142461, 431583, 223801, 105981, 209755, 206903,
    426614, 171743, 19381, 6988, 214303, 194767, 172375, 164910, 289048, 289063, 154646, 155158,
    411096, 320341, 8389, 388617, 90329, 238262, 192783, 194972, 155768, 373128, 342308, 333034,
    162725, 203620, 60122, 174272, 90962, 156192, 203873, 270349, 225741, 24618, 168841, 353439,
    425362, 279979, 219804, 78108, 392525]
private theorem eq43 : m27 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [114810, 63058, 27093, 53404, 48888, 94207, 94280, 100681, 266360, 78913, 69772, 220357, 34987,
    34630, 160735, 43858, 240708, 157849, 10386, 311037, 271469, 39844, 282544, 107169, 269622,
    189548, 221085, 136629, 1867, 80976, 130337, 39943, 39730, 126180, 82631, 167487, 267885,
    49864, 268226, 158015, 140319, 294039, 158088, 161333, 208181, 123541, 142196, 12360, 266923,
    228088, 67351, 167267, 13665, 193567, 12965, 82974, 187751, 198569, 294065, 73031, 370658,
    72191, 159173, 170778, 128889, 196545, 127310, 104996, 311592, 236683, 222982, 17954, 15422,
    341150, 147806, 194464, 335729, 285549, 145512, 218889, 411373, 421108, 21618, 21932, 402881,
    168047, 120941, 417653, 316964, 384050, 385842, 219594]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [114810, 9963, 57, 69650, 260654, 69809, 53404, 129742, 48888, 342, 94205, 280767, 100681,
    38884, 266360, 518, 234, 11196, 166790, 293993, 64531, 69772, 172, 160735, 28233, 221085,
    104312, 294017, 12302, 189548, 10958, 80976, 13499, 142204, 200883, 325783, 384838, 167487,
    27386, 68488, 158015, 70942, 52807, 1593, 140319, 294039, 158088, 196105, 11057, 80603, 12161,
    39617, 3740, 321272, 123541, 12360, 326662, 67351, 13665, 193567, 316119, 2815, 187751, 2249,
    13317, 14263, 72191, 159173, 128889, 406668, 178981, 104996, 50759, 237128, 222982, 98014,
    142373, 15422, 4812, 200576, 329674, 6052, 202044, 7722, 220935, 219594, 386272]
private theorem eq45 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63058, 69650, 260654, 26822, 27783, 301758, 268002, 266343, 94212, 53404, 48473, 10102, 26755,
    94207, 42580, 39279, 11107, 293751, 34987, 10163, 240708, 208181, 286075, 189501, 157849,
    107169, 43858, 158088, 150873, 80976, 130337, 308996, 237128, 82631, 34679, 27386, 68488,
    12282, 49864, 1249, 140319, 150850, 80603, 10958, 63214, 3740, 123541, 228088, 167267, 13665,
    185777, 198569, 196540, 294065, 136691, 370658, 50588, 13317, 72191, 159173, 170778, 128889,
    177064, 393645, 43141, 127310, 4148, 236683, 17954, 167487, 67024, 3215, 15422, 267885, 31413,
    341150, 4693, 4841, 200576, 309191, 309213, 56569, 195519, 295362, 6060, 295635, 133494,
    202036, 311797, 7686, 21555, 220935, 21932, 332825, 416601, 402895, 168047, 351286, 90310,
    417653, 386571, 316660, 316964, 384050, 385842, 128405, 307964, 160204]
private theorem eq46 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [9963, 70, 57, 260654, 69650, 301758, 27783, 26822, 129742, 94212, 10102, 26755, 342, 38884,
    34987, 107768, 266360, 11107, 46019, 69707, 193437, 104312, 172, 69772, 28233, 208181, 157849,
    10163, 294017, 1269, 107057, 12302, 1385, 150873, 46695, 30760, 142846, 200883, 13665, 82960,
    2249, 329645, 272819, 325783, 27386, 68488, 158015, 70942, 52807, 1249, 1593, 193501, 63279,
    11057, 80603, 10958, 12161, 3740, 321272, 2390, 13499, 299185, 197592, 316119, 2815, 198569,
    13090, 50588, 13317, 72191, 170779, 128889, 177064, 393645, 178981, 104996, 237128, 142364,
    4148, 3215, 142373, 341150, 4693, 4841, 200576, 309213, 329674, 431200, 407841, 6060, 201875,
    191112, 202036, 7236, 7686, 220935, 207347, 90310, 403497, 264498, 384050, 307964, 386272]
private theorem eq47 : m43 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [57, 38769, 52537, 37513, 10006, 26635, 157747, 63090, 48830, 172, 199398, 69715, 199430, 53404,
    37594, 266360, 199449, 10192, 69809, 103047, 298923, 78955, 342, 114843, 27010, 226458, 69772,
    199375, 340524, 108724, 26788, 10312, 48517, 79171, 234, 94059, 199376, 142039, 478, 38884,
    42683, 64684, 142074, 111544, 287322, 298934, 104527, 39300, 320563, 45837, 176819, 266411,
    37759, 70116, 229271, 402510, 221355, 217495, 248594, 34846, 10754, 210769, 27386, 95395,
    70741, 139934, 69001, 28457, 1449, 198156, 193423, 199228, 49602, 206237, 193882, 68362, 1324,
    64947, 917, 11751, 108313, 107248, 160707, 205630, 1609, 311099, 29308, 302157, 211477, 11302,
    199638, 361400, 109407, 199658, 68295, 334904, 236171, 317093, 49490, 142080, 221050, 70299,
    70478, 61789, 11057, 36009, 38119, 243507, 217555, 53666, 217641, 70481, 217577, 28001, 63682,
    64894, 158403, 10958, 109441, 369470, 35442, 365060, 28026, 53710, 199545, 220398, 148962,
    49565, 357213, 310168, 100988, 161423, 68488, 260923, 12139, 35958, 205860, 217733, 52807,
    96106, 35972, 199756, 12161, 11678, 72777, 254487, 158397, 80235, 28560, 61757, 70942, 158216,
    28233, 158015, 139352, 208878, 30802, 200255, 236584, 321272, 130288, 199802, 29401, 14728,
    130138, 101663, 199827, 193976, 148765, 269986, 200069, 12734, 414027, 194029, 163998, 158476,
    194042, 72871, 233618, 97524, 96326, 2049, 199854, 266965, 82960, 2249, 30898, 201130, 351867,
    96487, 158565, 200300, 4087, 223619, 54512, 200335, 31000, 404893, 72116, 28738, 272447,
    142204, 211620, 200058, 69009, 200867, 200896, 189723, 62193, 201593, 178064, 72804, 71156,
    36221, 196056, 271518, 54836, 187065, 200982, 68587, 250276, 201635, 29628, 209473, 185841,
    2780, 237058, 201659, 282503, 71313, 272487, 116333, 199875, 201078, 201093, 201110, 199907,
    36314, 30935, 188134, 112712, 35629, 286179, 143056, 211882, 158615, 40116, 126992, 73048,
    303179, 357230, 226845, 261115, 261304, 158682, 159159, 200351, 72156, 73155, 131585, 152314,
    195423, 17947, 16701, 152424, 169269, 98014, 177421, 63773, 361432, 153440, 233953, 65232,
    164722, 310301, 55466, 153520, 199968, 206141, 103839, 65743, 286280, 55544, 294750, 17750,
    64966, 13444, 193946, 200025, 200831, 200883, 136657, 43038, 266733, 200933, 200949, 179296,
    2009, 117408, 200992, 116243, 316119, 2088, 351846, 199861, 2265, 128844, 109536, 329626,
    13223, 201183, 81455, 67195, 40710, 73060, 201696, 12510, 375279, 220533, 46898, 40804,
    152287, 151632, 212232, 14402, 143877, 31209, 351067, 304727, 29973, 198607, 104996, 384838,
    211993, 162179, 105482, 142364, 226675, 163203, 162271, 243880, 193629, 185997, 200409, 61945,
    377576, 4527, 105640, 143509, 36618, 267902, 164341, 167235, 200576, 209325, 229800, 46590,
    132359, 144326, 405715, 164406, 171042, 200602, 331410, 200624, 199955, 322669, 212689,
    317729, 201437, 16168, 143676, 200742, 149381, 102349, 51260, 31923, 138872, 30626, 31964,
    322818, 254696, 200966, 201164, 136734, 201209, 152164, 140364, 72229, 223330, 362111, 229876,
    15047, 162133, 95973, 294529, 273022, 221384, 73317, 405418, 292513, 55786, 65068, 96839,
    319476, 83440, 223414, 50824, 16750, 255422, 73610, 3189, 316716, 48650, 29025, 206011,
    158746, 253928, 30016, 3215, 65538, 142373, 151744, 15403, 73792, 72572, 200444, 200451,
    159380, 65592, 158775, 84870, 113291, 200496, 389182, 255819, 143425, 325042, 181054, 64225,
    167187, 35743, 83652, 4812, 200559, 102212, 236280, 304513, 131081, 140902]
private theorem eq48c0 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [188559, 30208, 98097, 96967, 147515, 344257, 304577, 288231, 15710, 261719, 167609, 43291,
    179394, 46640, 273613, 56221, 158853, 105191, 4986, 72708, 144505, 200694, 200723, 200757,
    201532, 201546, 211935, 406668, 147681, 281676, 178981, 226668, 195883, 109860, 188503,
    201285, 268200, 200479, 4675, 201343, 301964, 362168, 140465, 69066, 197508, 101487, 201376,
    36746, 262194, 181615, 193638, 149368, 62536, 5045, 62018, 181758, 423071, 431200, 212874,
    397543, 390368, 218602, 177519, 392053, 413016, 273858, 405747, 375325, 212959, 118219,
    368350, 419217, 311219, 273924, 144766, 357238, 290972, 32097, 218677, 221570, 190946, 213103,
    378895, 419890, 327496, 274058, 431583, 362530, 362554, 255036, 126500, 223801, 427576,
    404109, 227029, 213238, 337790, 213258, 213272, 292605, 201753, 201766, 201776, 375869,
    365681, 335160, 392984, 201795, 201820, 418069, 268945, 201875, 6081, 213366, 413778, 69112,
    57024, 201964, 334248, 191112, 86887, 201993, 202009, 202044, 67691, 385212, 372679, 6506,
    202172, 202186, 202239, 65911, 394948, 218947, 368644, 318012, 57333, 202255, 202259, 118645,
    202303, 202314, 141302, 333867, 202326, 274567, 224037, 202355, 202431, 202435, 405857,
    202462, 288848, 202547, 312395, 202655, 138169, 202682, 296068, 202703, 392171, 399757,
    383857, 202735, 323403, 87747, 364478, 323437, 368955, 230917, 87905, 197280, 368965, 432384,
    127989, 310976, 227237, 390895, 219180, 179649, 161071, 312446, 369186, 403275, 6940, 432236,
    397601, 430181, 401226, 352668, 7033, 172375, 57976, 321500, 299658, 389292, 327917, 401245,
    364573, 228652, 394685, 390225, 245281, 301046, 7236, 214450, 352726, 289063, 219257, 202752,
    7599, 338721, 345139, 385574, 7651, 162565, 202809, 256945, 179693, 401352, 259854, 283607,
    202863, 423630, 183464, 328026, 359614, 183531, 202886, 88898, 58695, 328093, 154616, 275415,
    169023, 159891, 202912, 347061, 404409, 384645, 172919, 214663, 406742, 388550, 214683,
    258888, 275448, 390089, 432123, 347132, 203075, 203103, 203116, 275540, 203199, 165201,
    388571, 203254, 349288, 356163, 75681, 285822, 173240, 203301, 210254, 8034, 203315, 203333,
    296973, 396187, 278501, 275861, 76088, 183959, 425354, 219391, 199056, 195641, 197065, 313953,
    299703, 330093, 353015, 393169, 89992, 391870, 428600, 319800, 377395, 215302, 228736, 337829,
    329794, 428615, 120702, 177762, 369956, 184116, 329846, 339768, 347423, 388617, 238222,
    188929, 120786, 163515, 359836, 278536, 215484, 403497, 51674, 429759, 364868, 99565, 76672,
    312095, 264473, 215532, 8691, 76710, 386845, 393941, 110967, 8802, 373048, 240155, 322414,
    203461, 276238, 238442, 384040, 203519, 343615, 121086, 203541, 370137, 264589, 297289,
    203620, 169050, 176514, 215755, 376827, 203690, 203699, 318661, 215830, 203721, 203734,
    264644, 203765, 203782, 328836, 207611, 203792, 184564, 160048, 160070, 203855, 350626, 68088,
    156192, 339355, 187672, 342356, 292850, 51771, 203989, 208408, 339428, 376848, 204083, 204111,
    99761, 246337, 207745, 204133, 415212, 418050, 91277, 184862, 307633, 165474, 422750, 77110,
    204197, 430633, 77123, 259508, 196377, 204208, 204230, 91460, 204250, 160155, 204310, 99996,
    373249, 333246, 361195, 216244, 347796, 204362, 379987, 232572, 134076, 420172, 225670,
    270349, 225741, 103994, 168841, 389318, 424489, 91734, 219611, 138228, 406286, 290583, 91841,
    417344, 422752, 219732, 77860, 277016, 329225, 428931, 384774, 374413, 292931, 308029, 308039,
    25080, 386272, 238753, 285309, 325487, 227628, 375160, 141573, 257937, 92470, 219903, 204428,
    345812, 210516, 160293, 326296, 204489, 160355]
private theorem eq48c450 : m48c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1,
  0) c48c450 = m48c450 := by decide +kernel
private noncomputable def c48c900 : List Nat :=
  [204518, 426261, 216813, 204532, 204614, 162854, 285949, 204636, 204655, 141638, 204703, 303588,
    258257, 204729, 148567, 204746, 325544, 208609, 266034, 204805, 204824, 146899, 142653,
    405640, 430248, 204874, 217190, 204890, 204905, 26081, 405662, 204954, 204986, 252670, 226160,
    208443, 204998, 205020, 205043, 426994, 210625, 226265, 100429, 226289, 253764, 135965, 61389,
    351738, 205177, 233432, 106894, 205215, 217395, 258342, 235645, 175641, 26489, 124402, 266264,
    160653, 205317, 205354, 169146, 78760]
private theorem eq48c900 : m48c450 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1,
  1, 0) c48c900 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, -2) (1, 1, 0)
  ((c48c0 ++ c48c450) ++ c48c900) = m48 := (fastChain (fastChain eq48c0 eq48c450) eq48c900)
private noncomputable def c49c0 : List Nat :=
  [100626, 48222, 266317, 111293, 298898, 9963, 157733, 9997, 189, 121, 293773, 34704, 27278,
    38923, 100730, 64039, 27036, 241176, 161244, 157788, 193334, 107883, 27147, 34484, 150258,
    34442, 69688, 27093, 42545, 100808, 150255, 94205, 69999, 26907, 208640, 163746, 193315,
    161258, 150296, 39191, 205533, 205464, 69928, 139337, 125553, 79058, 79610, 70148, 109210,
    157795, 243166, 10895, 64612, 157985, 208771, 189440, 42714, 150777, 210951, 66785, 166790,
    79300, 48909, 161333, 901, 150505, 27636, 161269, 151057, 208796, 285480, 242135, 157864,
    29265, 109469, 166957, 129960, 150880, 95420, 205688, 221085, 199599, 66386, 158041, 158088,
    28184, 79910, 147158, 150575, 208693, 80218, 293993, 79574, 228037, 220766, 205516, 2275,
    70535, 158249, 189548, 54044, 10985, 160741, 409794, 128583, 65010, 299317, 95661, 71005,
    266654, 103379, 64935, 54307, 82100, 162048, 228200, 28059, 35403, 150709, 64788, 42651,
    140325, 11601, 36104, 253947, 125793, 13820, 194060, 193691, 186391, 29651, 197473, 331640,
    62225, 228188, 194073, 315022, 205750, 348667, 151551, 12520, 72191, 280097, 270145, 50759,
    223391, 151909, 98182, 190268, 343441, 190277, 131269, 51132, 148707, 5122, 49899, 1578,
    209408, 158234, 1395, 80362, 288045, 208835, 1715, 139885, 68551, 2390, 211599, 351569,
    299335, 217648, 282392, 142902, 195286, 38201, 185794, 109504, 209462, 206350, 200131, 67386,
    250251, 186355, 355300, 40034, 291340, 71880, 158592, 149016, 95934, 14263, 322724, 163433,
    287902, 50672, 389401, 311604, 149173, 301900, 149190, 338135, 73461, 194183, 140396, 74463,
    212000, 221201, 223429, 50869, 140752, 166348, 46220, 229520, 270958, 48939, 152778, 313127,
    171230, 334594, 312160, 153467, 346297, 179940, 293681, 209370, 205790, 199939, 137570,
    117273, 139179, 141019, 117914, 348152, 17644, 85499, 72733, 223491, 101507, 206181, 167636,
    161497, 1641, 299086, 208821, 211615, 208995, 253902, 149058, 209023, 198294, 12682, 209455,
    67351, 39943, 193567, 198196, 159027, 196160, 198221, 43999, 221164, 209157, 73007, 83027,
    187770, 217685, 158640, 169662, 71463, 322589, 272103, 46446, 303245, 82506, 217993, 168934,
    167124, 162157, 218269, 268619, 111913, 131750, 340927, 118013, 152335, 212501, 258523,
    320161, 40894, 140415, 222982, 236690, 392785, 84840, 241362, 127110, 73844, 118096, 212360,
    304843, 334861, 17093, 218069, 3374, 212767, 170492, 321412, 3445, 209673, 35758, 152795,
    50257, 147523, 46610, 211153, 206742, 196652, 110319, 294353, 209680, 117261, 302656, 117283,
    209718, 16192, 74100, 194339, 195464, 144634, 287912, 282797, 144735, 218748, 218756, 300850,
    319639, 206903, 255080, 56902, 209839, 209849, 209861, 209875, 145436, 234207, 57159, 141326,
    209946, 213805, 335992, 114215, 20054, 312371, 209994, 210009, 408839, 210037, 344872, 251604,
    191752, 164943, 362940, 365373, 430617, 402125, 252023, 419325, 32997, 220268, 210157, 178498,
    356024, 210186, 58733, 89240, 231714, 431550, 166185, 120040, 219323, 377659, 408348, 316461,
    159941, 89522, 386818, 302795, 225116, 33389, 348490, 402577, 318457, 301106, 155263, 198028,
    228725, 403468, 22907, 319816, 23068, 339954, 120782, 336424, 276040, 245985, 194934, 192769,
    219471, 293383, 360996, 162725, 291976, 433250, 423386, 210386, 271909, 68059, 361879, 207728,
    307566, 225532, 346622, 324449, 267559, 177827, 51806, 9806, 425599, 350667, 269367, 415524,
    134365, 426245, 216592, 424505, 219804, 422789, 408226, 363583, 419111, 216759, 392542,
    135575, 135755, 135779, 277585, 210849, 135869, 416222, 210620]
private theorem eq49c0 : m48 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, -4) (1, 1, 0)
  c49c0 = m49c0 := by decide +kernel
private noncomputable def c49c450 : List Nat := [266079,363748,68195,389089,337164,391385,208106]
private theorem eq49c450 : m49c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, -4) (1, 1,
  0) c49c450 = m49 := by decide +kernel
private theorem eq49 : m48 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, -4) (1, 1, 0)
  (c49c0 ++ c49c450) = m49 := (fastChain eq49c0 eq49c450)
private noncomputable def c50 : List Nat :=
  [69626, 34349, 114810, 52568, 303684, 48888, 198416, 38821, 94115, 79148, 34475, 43631, 79011,
    37636, 78993, 68530, 27318, 272395, 44573, 34920, 280321, 193459, 107022, 125601, 114830,
    112270, 94556, 112173, 94213, 128503, 129740, 94013, 12283, 64913, 217629, 150435, 80047,
    42840, 127349, 208124, 205610, 42854, 210938, 150973, 210927, 160878, 94844, 298968, 147173,
    160791, 46246, 196105, 80114, 37721, 115639, 210726, 71283, 137019, 150789, 28497, 151006,
    3740, 95055, 53738, 80056, 28203, 248870, 186380, 96608, 104422, 49571, 28218, 196126, 150823,
    169586, 268477, 226555, 269909, 151048, 189567, 168416, 27738, 248811, 221096, 294056, 197599,
    222636, 348651, 159056, 303147, 128863, 111428, 162108, 29904, 177087, 116867, 226888, 170295,
    72390, 240581, 127301, 206062, 30244, 47032, 205772, 129367, 147573, 346786, 97184, 270852,
    70913, 45285, 94621, 70545, 1830, 11418, 284667, 158431, 304135, 415803, 40629, 228086,
    206324, 50420, 123599, 161542, 28862, 284688, 36244, 253643, 74297, 151301, 217804, 291538,
    166992, 71958, 220811, 292305, 153090, 13271, 124659, 151599, 206608, 84439, 40199, 178129,
    304413, 137128, 115070, 143973, 362152, 171163, 243890, 130836, 144035, 222275, 282198, 15422,
    64192, 110184, 5515, 51020, 30159, 144158, 212593, 67304, 132348, 261743, 54689, 206764,
    144422, 220861, 112842, 85356, 261454, 209387, 123886, 4965, 259282, 220440, 63251, 310536,
    230111, 171437, 393448, 407028, 206917, 242958, 211228, 195551, 413528, 376348, 336036,
    210016, 207193, 183012, 231018, 360362, 89317, 37179, 394769, 404506, 129587, 360990, 37257,
    215775, 430215, 193034, 360134, 204125, 409250, 276759, 9695, 174638, 384216, 53283, 406904,
    353440, 279700, 92348, 42306, 391130, 258277, 404801, 422835, 302956]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -1, -8) (1, 1, 0)
  c50 = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [267828, 69600, 93900, 69626, 272003, 69336, 94311, 303684, 100679, 69633, 94115, 79148, 125530,
    123058, 139850, 195210, 136213, 37677, 210892, 205436, 45772, 198416, 127349, 10620, 280321,
    112173, 44573, 94383, 27318, 66996, 94556, 136234, 27791, 1191, 208512, 38821, 11478, 95617,
    48844, 115639, 314, 150789, 96122, 3740, 205872, 189567, 205551, 205557, 373536, 299069,
    242850, 266635, 158910, 11418, 159056, 71958, 206534, 206591, 158700, 29904, 178129, 240583,
    127301, 143306, 159289, 376094, 350393, 337896, 112842, 12283, 160791, 193501, 107962, 150973,
    300562, 136614, 205838, 226555, 199728, 129919, 168416, 222576, 80056, 1900, 222831, 272460,
    71861, 2958, 54435, 128863, 3039, 13271, 30976, 143123, 116477, 84439, 127283, 115070, 131900,
    237128, 236683, 351917, 72476, 139462, 4246, 16797, 379432, 130836, 222687, 304957, 54689,
    132552, 144422, 261454, 209387, 397804, 393448, 207030, 413528, 355650, 57937, 341722, 255182,
    360362, 412199, 184024, 204125, 429243, 308066, 42306, 324822, 207964, 271989]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -3, -8) (1, 1, 0)
  c51 = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [32, 267828, 69626, 34349, 10058, 45186, 518, 100681, 52568, 314, 94115, 536, 150287, 129742,
    78993, 284593, 10037, 139850, 463, 27318, 253585, 38821, 45772, 39119, 128503, 115444, 48888,
    107022, 94342, 61680, 49287, 27186, 104312, 114830, 150435, 80047, 205488, 39407, 80114,
    199685, 64531, 94844, 45812, 158198, 49635, 80603, 116820, 237128, 94383, 368546, 299069,
    1593, 70797, 266635, 150911, 28698, 151046, 136353, 329645, 291538, 2958, 54433, 164108,
    177087, 30060, 56456, 152828, 49571, 1385, 46123, 45285, 28218, 46246, 299117, 94621, 2297,
    61741, 151006, 169586, 68540, 28403, 11253, 1206, 150611, 284667, 158431, 199730, 3740,
    317055, 221096, 13499, 415803, 248870, 220788, 1900, 40629, 39691, 158438, 285694, 13780,
    36244, 12931, 68639, 159056, 321163, 2857, 186697, 359710, 3022, 304267, 140182, 17776,
    111428, 136579, 17879, 111639, 236683, 96891, 53103, 143973, 362152, 149960, 130931, 15422,
    110184, 51020, 193804, 67304, 62356, 132348, 18260, 417736, 6052, 211228, 183012, 166864,
    332512, 7801, 21821, 90329, 398087, 161716, 291144]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -1, -8) (1, 1, 0)
  c52 = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [32, 267828, 96, 195210, 128480, 301753, 129742, 314, 100679, 94311, 518, 150287, 268028,
    125530, 112226, 139850, 107022, 136213, 127349, 45772, 157948, 39119, 280321, 128503, 10620,
    104312, 536, 1158, 150435, 80047, 291473, 284593, 94383, 136234, 161311, 79154, 61680, 112138,
    95617, 52606, 27791, 129717, 49287, 45812, 11205, 280289, 150789, 49635, 80603, 28403, 317055,
    114889, 13042, 329645, 44573, 373536, 299069, 49571, 43906, 1257, 12302, 45242, 1593, 115859,
    205872, 53738, 13499, 378821, 236491, 196461, 71861, 239793, 54435, 127301, 376094, 206060,
    41172, 12186, 12283, 294017, 35912, 1385, 70797, 28218, 266635, 46246, 299117, 150823, 150973,
    158281, 1791, 95665, 49940, 348773, 248870, 193956, 1900, 12741, 29477, 158438, 50420, 36244,
    222831, 2815, 291538, 2958, 14914, 3020, 304267, 140182, 17776, 206534, 36328, 143123, 325783,
    143306, 111639, 236817, 236683, 143973, 72476, 139462, 374605, 16797, 4406, 149960, 137369,
    130939, 201272, 31403, 64192, 322016, 110184, 30159, 168657, 140883, 193804, 370685, 170523,
    132348, 152828, 367396, 329674, 18260, 408654, 397804, 206864, 417736, 407028, 6052, 315196,
    397854, 133583, 145619, 317374, 57937, 129279, 332512, 7722, 220935, 7801, 333970, 155497,
    90329, 386549, 8942, 278582, 360990, 368803, 433530, 328872, 403694, 156756]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -3, -8) (1, 1, 0)
  c53 = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54c0 : List Nat :=
  [267828, 298898, 45156, 9963, 195210, 9997, 157733, 94311, 128488, 125530, 107768, 34704,
    103112, 37677, 112226, 293773, 205436, 43854, 301753, 241176, 45772, 100679, 94205, 136213,
    69999, 34446, 161244, 157788, 314, 293, 241, 136234, 125516, 518, 34484, 268028, 94383, 79148,
    443, 27791, 161311, 129717, 44573, 69928, 139850, 127349, 157864, 49287, 150296, 205533,
    125553, 94930, 34823, 79058, 272003, 109210, 210892, 49452, 280321, 27934, 123102, 373536,
    298980, 10620, 147225, 199728, 266635, 61680, 226469, 52737, 901, 291473, 45913, 169471,
    205610, 205488, 112138, 136614, 95665, 199613, 185743, 205481, 242850, 29265, 95617, 95420,
    104312, 66386, 79910, 205551, 139914, 52606, 70396, 268245, 42651, 150777, 48844, 80047,
    250120, 53738, 293993, 11601, 205557, 149894, 294017, 46123, 63279, 80362, 151057, 189548,
    205872, 198436, 11205, 260974, 129960, 1578, 196126, 125766, 49940, 208835, 221077, 112353,
    167284, 261227, 12186, 35403, 64788, 1385, 28184, 107962, 150823, 158249, 150973, 11054,
    43745, 205830, 222533, 208693, 29416, 12682, 236478, 270865, 236491, 222831, 159053, 54380,
    196461, 304227, 71861, 329645, 288180, 71889, 5354, 242169, 12520, 130496, 143123, 206607,
    130741, 364419, 73461, 223391, 162226, 376094, 304957, 51132, 17432, 299595, 48673, 293944,
    43906, 299317, 12302, 161513, 193501, 43693, 12026, 70545, 268100, 168465, 2390, 378829,
    217648, 209023, 198294, 205725, 39911, 80769, 261126, 178782, 206325, 109504, 209073, 404026,
    209108, 84385, 3022, 54503, 304034, 67431, 169210, 315022, 206534, 205750, 348667, 206591,
    209594, 159217, 325783, 178279, 389546, 365446, 16585, 110139, 170804, 118013, 270145, 162170,
    95986, 127301, 226918, 116495, 55761, 50759, 319377, 139452, 16797, 267862, 340085, 14478,
    201272, 281002, 127110, 206060, 41172, 300696, 152712, 170523, 132348, 343441, 126325, 131269,
    36794, 132552, 205772, 132593, 144422, 152939, 199939, 206086, 337896, 304635, 206105, 117890,
    117261, 12283, 28059, 3696, 129929, 1822, 299086, 140325, 205840, 348773, 193956, 294165,
    169842, 67351, 50420, 200131, 29604, 13820, 357790, 158531, 197473, 206511, 331640, 52987,
    221164, 209157, 261202, 3039, 83027, 158592, 136713, 72062, 125811, 30976, 217687, 149016,
    14263, 96608, 272103, 72140, 109770, 158700, 239663, 46446, 116477, 270139, 167124, 304395,
    247186, 162127, 218269, 268619, 143271, 212501, 262010, 143306, 3061, 236817, 131900, 56336,
    338135, 137242, 237128, 236683, 140415, 351917, 143973, 217883, 72476, 139462, 221201, 223429,
    4246, 4262, 181446, 4289, 43214, 337874, 36513, 4406, 229727, 149960, 137369, 125942, 136862,
    31328, 4481, 31361, 31389, 31401, 322016, 72607, 17019, 127128, 304843, 55895, 385076, 17093,
    168657, 5596, 3374, 140883, 144158, 167537, 209299, 82718, 56427, 151969, 4895, 244276, 53165,
    222687, 46610, 312160, 83934, 29182, 206764, 171246, 206809, 113473, 325235, 137570, 18260,
    287912, 408654, 397804, 418685, 188601, 292819, 69095, 423530, 206864, 145200, 417736, 6052,
    206901, 206917, 242958, 56902, 414091, 218808, 410695, 317960, 426053, 114050, 145619, 317374,
    114119, 370759, 47290, 223978, 288814, 218973, 207040, 114215, 389226, 207110, 62590, 146048,
    312369, 202577, 224326, 37007, 280944, 399791, 74886, 338403, 253137, 234307, 57937, 344872,
    7049, 430617, 58352, 286348, 207341, 267457, 7722, 178498, 280562, 333970, 154606, 207363,
    364710, 58806, 207471, 192288, 398960, 292696, 410288, 301106, 219434, 311399, 319816, 65954,
    155497]
private theorem eq54c0 : m48 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -3, -4) (1, 1, 0)
  c54c0 = m54c0 := by decide +kernel
private noncomputable def c54c450 : List Nat :=
  [424442, 120782, 347442, 349452, 337772, 8934, 307167, 33482, 360990, 281840, 257425, 293383,
    314242, 333070, 423386, 421830, 328872, 373159, 422723, 215888, 348562, 328902, 204062,
    276583, 340479, 225408, 307566, 225516, 121447, 429243, 403694, 216508, 326846, 235877,
    216592, 25150, 342875, 284373, 160381, 122349, 150041, 165653, 399477, 207868, 316879, 258238,
    207929, 207964, 271989, 93488, 52475]
private theorem eq54c450 : m54c0 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -3, -4) (1, 1,
  0) c54c450 = m54 := by decide +kernel
private theorem eq54 : m48 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -3, -4) (1, 1, 0)
  (c54c0 ++ c54c450) = m54 := (fastChain eq54c0 eq54c450)
private noncomputable def c55 : List Nat :=
  [69600, 93900, 9981, 100626, 27147, 303684, 38923, 69633, 189, 208156, 163756, 39079, 127270,
    208508, 150314, 10895, 115639, 158910, 94556, 208512, 340927, 152335, 198416, 123056, 79300,
    222470, 299069, 96122, 150575, 222576, 248811, 62225, 71958, 190268, 190277, 139337, 160791,
    209408, 35094, 288045, 300562, 161333, 1199, 103379, 64935, 168416, 27761, 80942, 221466,
    45435, 142902, 116162, 159056, 82100, 13212, 220811, 36417, 163433, 29904, 178129, 240583,
    149190, 226624, 152399, 140750, 165887, 236690, 159289, 149228, 170530, 140956, 179940, 65705,
    112842, 261454, 209387, 139568, 311244, 355650, 227181, 228533, 426634, 89240, 228719, 173464,
    316062, 339954, 281804, 370227, 204125, 308000, 92273, 408226, 42306, 25242, 148578, 208460]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -5, -8) (1, 1, 0)
  c55 = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [69600, 93900, 9981, 69750, 63954, 69633, 115375, 208156, 78922, 163756, 504, 49233, 381643,
    112155, 39079, 127270, 53442, 12124, 103069, 123056, 94556, 79454, 158281, 267666, 11535,
    27761, 31244, 222470, 1593, 30735, 115842, 299102, 11876, 39691, 243778, 43124, 256091, 5411,
    31763, 208303, 115859, 163795, 80384, 161333, 1199, 71087, 40557, 208181, 227852, 101641,
    319301, 168416, 115639, 80942, 221466, 239771, 242030, 116162, 226561, 108008, 237044, 2911,
    112448, 16405, 14914, 13212, 36417, 294525, 29904, 14355, 65107, 127339, 112482, 165887,
    159301, 149228, 132377, 262389, 179940, 205807, 65705, 226704, 117223, 140528, 331343, 149461,
    139568, 355650, 57450, 403246, 227181, 47380, 426634, 224862, 208384, 173464, 339954, 369492,
    406643, 411573, 394417, 308000, 42306, 318971, 208460]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-1, -7, -8) (1, 1, 0)
  c56 = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [70, 266317, 96, 189, 69750, 69786, 42545, 27147, 38923, 27036, 271, 129742, 284593, 121,
    163746, 69688, 333, 27398, 64531, 381643, 134, 280289, 79154, 150287, 69707, 536, 208771,
    115639, 27316, 211458, 10895, 150314, 1593, 49473, 208640, 64612, 1158, 150505, 208512,
    112126, 199599, 150435, 157832, 70797, 1803, 150575, 10985, 114889, 82100, 62225, 222391,
    71958, 304267, 340927, 46220, 190268, 171230, 334594, 79300, 299069, 1172, 115859, 61737,
    158281, 266654, 71087, 39867, 11072, 211532, 109469, 80942, 211599, 211615, 158438, 65001,
    291538, 178015, 139422, 217993, 226624, 111639, 65072, 4148, 236690, 212000, 5411, 166348,
    30003, 4470, 73750, 64192, 110184, 170923, 270959, 31493, 17028, 30159, 195332, 151909, 3445,
    31639, 190277, 228298, 211153, 196652, 205807, 65705, 149461, 209849, 57089, 211261, 176193,
    323656, 191752, 21560, 210157, 7801, 114420, 343890, 320341, 276040, 411573, 155751, 23536,
    221003, 433250, 225384, 394417, 385922, 282018, 92273, 289750, 408226, 400576, 216759, 100408,
    252680]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -5, -8) (1, 1, 0)
  c57 = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [69600, 93900, 9981, 66319, 70, 27147, 93933, 38923, 96, 69786, 27036, 163756, 69688, 129742,
    69633, 79154, 27398, 189, 107022, 64531, 381643, 134, 53577, 208508, 208156, 322425, 69707,
    504, 53442, 123056, 79454, 1593, 158281, 40557, 227852, 39867, 37916, 16405, 243778, 291023,
    256091, 299269, 340927, 31244, 299069, 28090, 70797, 115859, 163795, 1151, 61737, 1199,
    208181, 11535, 115842, 150575, 303860, 80942, 28618, 14914, 139422, 14355, 226624, 236690,
    5411, 149228, 178178, 170530, 262389, 205807, 65705, 208303, 149461, 355650, 57450, 381836,
    323507, 415142, 343890, 364831, 90039, 90071, 411573, 308000, 385922, 408226, 318971, 400576,
    100408, 26182]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -7, -8) (1, 1, 0)
  c58 = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 267828, 111293, 266317, 48222, 69650, 9997, 70, 96, 9963, 157733, 260654, 189, 518, 121,
    10058, 314, 129742, 27147, 163746, 27036, 45186, 107022, 293773, 34442, 284593, 27316, 27186,
    463, 139850, 79154, 441, 64531, 150298, 150258, 193334, 27278, 150255, 536, 34704, 10037,
    69688, 26907, 34484, 69928, 157948, 79058, 128503, 208771, 94383, 579, 150435, 150505, 107768,
    128488, 49287, 112126, 64612, 617, 66785, 80047, 69707, 27791, 280767, 249569, 104312, 80114,
    949, 193315, 27615, 193437, 253585, 39119, 1158, 109469, 157795, 45772, 52620, 45812, 189478,
    199599, 189440, 299069, 303860, 199622, 134, 157864, 61680, 368546, 12302, 150880, 1801,
    49571, 49635, 169586, 150314, 1257, 70797, 28218, 158232, 1433, 299117, 2297, 1791, 28267,
    28698, 1470, 12064, 11724, 2390, 415803, 329645, 228188, 291538, 325783, 143314, 53103,
    293944, 35912, 2275, 61702, 1172, 1593, 266635, 70718, 1766, 63279, 151057, 158253, 61741,
    151006, 80603, 1214, 150609, 284667, 95665, 49940, 39884, 54044, 211599, 13499, 12741, 326662,
    193695, 29651, 2815, 220172, 209157, 2958, 194073, 261206, 239809, 271417, 301900, 111639,
    338135, 44260, 96849, 236690, 4163, 212000, 166348, 229520, 4406, 31403, 110184, 51020,
    151964, 152778, 4895, 35403, 294017, 49899, 1385, 42651, 269892, 46246, 210951, 1641, 1830,
    151020, 63214, 11072, 3740, 211615, 253902, 180427, 193956, 220788, 80669, 239771, 211056,
    29477, 130412, 158438, 200131, 285694, 54307, 13780, 13820, 36244, 12931, 2857, 359710,
    338231, 71880, 5334, 14914, 4074, 3020, 304267, 304034, 158592, 29795, 373566, 205750, 49808,
    272103, 209594, 40159, 163433, 109799, 178966, 389550, 143927, 149190, 258523, 320161, 50748,
    226624, 55747, 236817, 45534, 137257, 4148, 236683, 143380, 3142, 262075, 392845, 362152,
    218031, 50869, 304785, 108422, 152485, 46220, 149960, 130931, 230046, 73750, 15430, 31361,
    64192, 31493, 17028, 4825, 3445, 62356, 147523, 132348, 367396, 329674, 18260, 149461, 288386,
    212960, 237310, 142461, 383597, 47233, 218748, 206864, 300850, 359361, 417736, 6060, 206903,
    258620, 380369, 317374, 393065, 191752, 166872, 7722, 220935, 207347, 210153, 7801, 21821,
    333970, 99329, 311399, 76487, 418973, 90329, 358636, 23269, 192783, 8942, 423363, 431257,
    433250, 291144, 433530, 384050, 403694, 134620, 216671, 408230, 25151, 52072, 419111, 216759]
private theorem eq59 : m48 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -1, -4) (1, 1, 0)
  c59 = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [298898, 45155, 34349, 26682, 34502, 38821, 241176, 42838, 161244, 104078, 100681, 258423,
    94205, 42624, 157788, 45214, 267986, 221085, 114830, 268088, 101051, 100808, 94311, 52568,
    94621, 11772, 293993, 158198, 158088, 11253, 12038, 321163, 162056, 167284, 164115, 50759,
    98030, 55935, 10898, 30691, 150709, 1269, 136936, 45285, 1151, 112551, 48909, 189548, 68540,
    151046, 64935, 158431, 11101, 375261, 209023, 209455, 130151, 67351, 13665, 193567, 226796,
    164108, 71889, 13317, 14263, 206606, 72191, 116820, 261992, 211974, 40894, 320668, 167487,
    140752, 181473, 127110, 212753, 67304, 319393, 309213, 183012, 178498, 326136, 155760, 90962,
    353439, 425362]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, -1, -8) (1, 1, 0)
  c60 = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [298898, 195210, 42545, 241176, 161244, 100679, 268028, 94205, 10117, 157788, 100808, 291473,
    46019, 43854, 94311, 373536, 112138, 44573, 136234, 45913, 94857, 205872, 41172, 129717,
    158088, 266654, 293993, 12682, 71861, 239793, 54435, 167284, 151551, 50759, 65072, 223391,
    137369, 107057, 29265, 1151, 112551, 189548, 95420, 158922, 64935, 35485, 209023, 198294,
    270865, 67351, 220149, 222831, 2746, 226796, 162048, 71889, 348667, 13317, 14263, 143123,
    158700, 72191, 131766, 143306, 40894, 72476, 5411, 223429, 4262, 140752, 14454, 127110,
    319393, 162338, 309213, 365536, 362282, 237505, 209849, 426053, 145447, 178498, 210186,
    215260, 235101, 155497, 337764, 411573, 252232, 156778, 299929, 400576]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, -3, -8) (1, 1, 0)
  c61 = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [45155, 37534, 34349, 34502, 26682, 10102, 495, 196414, 42838, 144, 301758, 10219, 104078,
    42624, 46019, 26956, 157788, 34987, 266571, 69331, 94489, 11772, 52568, 100808, 107057, 94621,
    44573, 78891, 28671, 43693, 11253, 39617, 12038, 208181, 28285, 375261, 13529, 198292, 81307,
    321163, 308982, 400364, 13317, 55935, 10898, 30691, 158198, 150709, 136936, 45285, 150825,
    112311, 68540, 1685, 151046, 64935, 158431, 11101, 46730, 35485, 209455, 130151, 67351,
    197592, 13665, 247989, 164108, 255742, 164115, 50588, 116820, 128889, 393645, 222952, 320668,
    4176, 140752, 14454, 209617, 181473, 197671, 212753, 4841, 162339, 309213, 144268, 362282,
    248682, 198877, 258558, 183012, 390024, 215324, 326128, 160021, 173995, 155768, 421268, 90962,
    353439, 279979, 342638, 315936]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, -1, -8) (1, 1, 0)
  c62 = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [195210, 26682, 34502, 196414, 495, 10102, 69786, 34527, 144, 241176, 63117, 301758, 10219,
    100679, 496, 66375, 266571, 271, 46019, 78891, 373536, 107057, 857, 11859, 44573, 129717,
    112138, 43693, 189548, 71861, 167284, 223391, 320668, 163248, 255, 10898, 30691, 158198,
    11158, 136936, 112551, 1818, 68540, 193458, 95420, 1685, 68408, 35485, 1925, 67351, 197592,
    13665, 220149, 243643, 2746, 71889, 348667, 13317, 158700, 116820, 322751, 128889, 393645,
    143306, 50759, 4176, 5411, 4262, 14454, 209617, 137369, 282193, 197671, 127110, 170932,
    153329, 4841, 319393, 162338, 309213, 144268, 365536, 362282, 352048, 258558, 145054, 295571,
    237505, 426055, 145447, 393789, 428157, 390024, 426024, 88849, 210186, 227454, 326128, 173818,
    99607, 90541, 121019, 155768, 252232, 353439, 156891, 342638, 301345]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, -3, -8) (1, 1, 0)
  c63 = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [32, 267828, 266317, 69650, 9963, 195210, 70, 9997, 96, 260654, 189, 128488, 27147, 518, 121,
    100707, 199194, 27036, 94311, 129742, 314, 163746, 69786, 293, 107022, 34446, 104081, 43854,
    107768, 10219, 271, 69688, 241176, 27316, 79154, 27791, 94205, 69928, 34484, 136234, 26907,
    45772, 139850, 441, 284593, 128503, 100679, 268028, 129717, 79058, 150296, 94383, 504, 64531,
    579, 27398, 161311, 373536, 112138, 69707, 536, 49287, 39440, 139914, 44573, 112126, 45913,
    45812, 61680, 1158, 46019, 157864, 299069, 70875, 104312, 185743, 134, 39867, 115697, 80047,
    11205, 293993, 52606, 294017, 1466, 242850, 12302, 28090, 1593, 80603, 193458, 95420, 39886,
    3740, 319301, 303860, 54380, 209509, 49571, 1257, 42651, 70797, 158232, 1395, 43693, 1766,
    63279, 299117, 151057, 158253, 210951, 1791, 28267, 1803, 2390, 13499, 193691, 13928, 13052,
    71861, 329645, 239793, 222391, 299269, 50759, 223362, 65072, 73461, 223391, 293944, 12186,
    35912, 61702, 1385, 1172, 266635, 96122, 150823, 1151, 125766, 11072, 68550, 1925, 158438,
    377566, 161840, 1973, 67351, 206325, 2746, 127542, 2958, 54435, 167284, 71889, 3020, 304267,
    304034, 325783, 131748, 131766, 340927, 170804, 301900, 226624, 338135, 44260, 236683, 236690,
    72476, 139462, 162226, 46220, 4406, 137369, 282193, 130939, 31361, 31403, 64192, 110184,
    31493, 17028, 152624, 338276, 161497, 49899, 2275, 1269, 1500, 1822, 80384, 2297, 299086,
    158281, 63214, 130329, 351569, 220788, 239771, 294165, 205721, 270865, 310180, 206350, 29604,
    67386, 220149, 357790, 2815, 221164, 2857, 209157, 14914, 158592, 373566, 72062, 315022,
    108946, 200307, 348667, 49808, 14263, 117462, 158700, 209201, 239663, 46446, 163425, 14417,
    111913, 389550, 110139, 143271, 31244, 97853, 143306, 50748, 226918, 291365, 236817, 143354,
    4148, 143380, 212000, 5411, 223429, 374605, 4262, 74484, 14454, 30003, 43214, 149960, 117800,
    4470, 73750, 16927, 252798, 4481, 322016, 17093, 195332, 4825, 229610, 261687, 3374, 267095,
    429394, 15644, 300696, 3445, 319393, 162338, 132348, 309213, 329674, 365536, 18260, 362282,
    149461, 288386, 352048, 194472, 5699, 142461, 197845, 258558, 310581, 423530, 206864, 398706,
    5984, 359375, 417736, 6052, 206903, 425331, 414091, 145447, 414754, 176193, 283377, 422193,
    20877, 423244, 253139, 57937, 344872, 323656, 191752, 388040, 58352, 7722, 220935, 88834,
    58632, 7801, 210186, 33050, 365156, 99329, 215260, 198039, 235101, 332874, 90039, 90071,
    90143, 320341, 155497, 348300, 99607, 411573, 343267, 8934, 155751, 281840, 431257, 69573,
    23584, 219484, 9146, 289571, 221003, 433250, 215888, 429243, 252232, 403694, 156776, 156891,
    404666, 385922, 134620, 25052, 289750, 408226, 400576, 430939]
private theorem eq64 : m48 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-3, -3, -4) (1, 1, 0)
  c64 = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [45156, 111293, 298898, 34527, 112226, 34704, 293773, 125530, 136213, 10037, 157788, 127349,
    157733, 161244, 189440, 253585, 333, 193334, 123102, 298980, 64612, 208771, 157948, 52737,
    205872, 199599, 250120, 166957, 82210, 79454, 39119, 147225, 150505, 326662, 29651, 196461,
    28975, 127301, 96849, 229520, 10620, 249569, 129960, 64788, 129929, 29265, 189548, 266654,
    109469, 211599, 209023, 198294, 12682, 178782, 285694, 210984, 169210, 136713, 30976, 209168,
    259186, 206607, 209594, 170923, 270959, 29058, 140883, 209673, 163248, 53165, 426053, 145619,
    422897, 21560, 210153, 207363, 257346, 184141, 90329, 337764, 345424, 360990, 235877, 92273,
    25150, 216759]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, -5, -8) (1, 1, 0)
  c65 = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [9981, 45156, 298898, 208156, 125530, 93933, 112226, 293773, 34705, 136213, 34527, 157733,
    208508, 161244, 169471, 236135, 127349, 205488, 53442, 298980, 268055, 123102, 250120, 16405,
    241, 79454, 52737, 29265, 29285, 49723, 40557, 199728, 240484, 48284, 196461, 13995, 340954,
    82210, 261227, 243778, 10620, 129960, 268245, 64788, 129929, 35094, 70950, 147225, 163795,
    189548, 266654, 71087, 227852, 11535, 239602, 209023, 198294, 239757, 12682, 178782, 28618,
    39943, 408415, 288180, 169210, 136713, 36416, 282535, 268619, 193760, 98045, 376094, 170371,
    43197, 340085, 273138, 31389, 270959, 284883, 206060, 140883, 163248, 69095, 426053, 57089,
    145619, 37012, 323507, 415142, 210084, 21560, 207363, 360990, 235885, 25150, 318971]
private theorem eq66 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-5, -7, -8) (1, 1, 0)
  c66 = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [111293, 34527, 34704, 10102, 144, 94360, 10037, 136215, 66375, 10117, 463, 52620, 27186,
    253585, 64612, 157733, 193334, 617, 45988, 333, 157948, 189440, 208771, 266571, 199622, 78891,
    10898, 39119, 49635, 199599, 857, 268055, 150505, 29651, 255, 163795, 68398, 109469, 49675,
    268088, 415803, 198294, 326662, 28975, 96849, 163248, 150258, 1433, 29285, 1641, 189548, 1685,
    54044, 27676, 240484, 197592, 285694, 36244, 50455, 243643, 82210, 50545, 147386, 236626,
    29915, 128889, 178966, 218031, 229520, 15430, 153329, 4841, 62356, 237233, 5765, 393065, 7093,
    422897, 349380, 257346, 184141, 90329, 23269, 345424, 121019, 155768, 368803, 232068, 156049,
    291144, 24839, 25151, 216759, 219873]
private theorem eq67 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, -5, -8) (1, 1, 0)
  c67 = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [45156, 93908, 111293, 93933, 34527, 136215, 53442, 144, 34705, 123102, 487, 125606, 49268, 617,
    205488, 236135, 34981, 333, 298980, 227852, 45988, 266571, 268055, 205653, 463, 10898, 64788,
    104451, 16405, 10117, 157948, 255, 79454, 163795, 68398, 250120, 12682, 28618, 196461, 82210,
    261227, 28975, 268619, 229520, 163248, 150258, 10620, 249569, 12251, 147225, 29285, 1641,
    189548, 205830, 49723, 53738, 239602, 28757, 240484, 304198, 197592, 285694, 223234, 48284,
    337969, 164114, 169210, 209581, 259186, 29915, 96849, 193760, 98045, 273154, 152647, 4841,
    53165, 406691, 69095, 416450, 7093, 422897, 365969, 21560, 90329, 23269, 8749, 345424, 121019,
    342245, 155768, 360990, 232068, 427199, 24839, 235885, 219873]
private theorem eq68 : m64 ||| fastAccum 10005 maskTab 15 pool (4, 0, 4) (-7, -7, -8) (1, 1, 0)
  c68 = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,3,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,1,-4) (1,1,0) R08.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,7,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,5,-8) (1,1,0) R08.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,3,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,3,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,1,-8) (1,1,0) R08.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,1,-4) (1,1,0) R08.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-1,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-3,-4) (1,1,0) R08.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done18 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-1,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-3,-8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-1,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (4,0,4) (3,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-5,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-7,-8) (1,1,0) R08.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done22 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-3,-4) (1,1,0) R08.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 23 29 dirs23 dirs29 (4,0,4) (1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,7,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,5,-8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,3,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,1,-8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,7,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,5,-8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,3,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,3,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,1,-8) (1,1,0) R08.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done43 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,1,-4) (1,1,0) R08.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-1,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-3,-8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-5,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-7,-8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,-1,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,-3,-8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-1,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (4,0,4) (-5,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,-5,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (4,0,4) (-7,-7,-8) (1,1,0) R08.union m64 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done64 : Certified 23 29 dirs23 dirs29 (4,0,4) (-3,-3,-4) (1,1,0) R08.union m48 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 23 29 dirs23 dirs29 (4,0,4) (-1,-1,-2) (1,1,0) R08.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 23 29 dirs23 dirs29 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 23 29 dirs23 dirs29 (4,0,4) (0,0,-1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo8.R08.NegZ
