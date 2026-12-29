/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R02Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R02.NegZ
/-- Packed bitset 0 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask0 : Nat := sunMask% [
  "g120/0f37ff02f4ffcefcff0216fff21fff823cff0614ff87f4ff92f4ff5214ff0216ffc2f4ffffffff2f5",
  "4ff5214ff335dff1216ff4654ffff15ff6f5fff0f39ff1119g20/223fff0419ff00b9ff9cffff5019fff09",
  "9ffcafdffffbbffffffff2f3bff1159ffffffff40f9ffff1dff445fff0fb1ff0090ff8fffff0096fff2g10",
  "/0090ff44f5ff9ff4ffffffff00d0ff42f8ffff9fff23f2ff0890ff31d9ff10b2ff14d0ff8f98ff44dffff",
  "fffff3f90ff9ff8g10/9fff1f10ffff50ff5fb0fffff4g10/14ffdff2ffff12ff3f50ff9f98ff1ff9ff1f9",
  "fff1f50ff5f56ff5f5g123/bf35fff114ff99fcg14/d114ffd556ff91b4ff99f5ffd114ffd114ffd3f4ffd",
  "f16fff556ffd554ff915dff9ff6ff995fff9f14ffd7ffff0f39ff443fff8cf8ff04fefff65fff0c19g10/b",
  "8ff94fcff545dfffffffff6f9ff4ffaff64f8ff059aff3559ff4f5eff26ffff0f18ff545fff3fb1ffa236f",
  "feff8ff2016fff21fff6454ff6454ff20b0ffbff4ff7f10ff311ffff2ffff6f96ff2fd0ff3115ff3159fff",
  "fffffa05fff2ff2ff755fffffffff9d99ffccfcff889ffffa9fff88f8ff8898ffe9b8ff98feffd998ff889",
  "8ffcaf8ffcf9affa8d8ffffffff99ddff989aff88daff8fb8ffecg124/cfb9ff8c9cffcefeff8afefffabf",
  "ff88f8ffffffffcefcff98fcffd898ff9999ffffffffcf9ag14/99d9ffaabaffffffff8f98ffdfdfff8fff",
  "ff8898ff9ff8ffa99fffff9fff889aff8898fffffcffffffffd898ff88f8ffcaf8ffdf9affa8d8ff9c98ff",
  "d9d9ff8c9fff8fdcffeffcffccdfffefbbffaf9aff8ffeff8f9effff9fff8f9aff8f9bffafbfff9ffeffdf",
  "daff8f9afffffaffefbaffefdeff8f9aff9fdbff8f9affafdaffff9bffdfffff4f31ff081fffa8f8ff4f56",
  "fffa5fff191fff1911ff08b0fffffffff898ff0810ffcaf8ffffffff6c54ff0810g14/0850ff3f11ffffff",
  "ff6f33ff2018ffbbfbfffffffff21fff2014ffa818ff20b0fff0ffff7810ffffffff6af8ff6f56ff2058ff",
  "645fff3179ff2012ff6050ff2f30ffecffffff31ff9999ff9bf9ff1117fff37fff1139ffdfdfff55f5ff9f",
  "f5ff55d5ff3373ff53f1ff5f13ff31d3ff1111ff115fff1193ffdbd9ffff99ffd5ffffag11/aafaff22f6f",
  "ffaffff32ffff22f2ff22f2ffb3f7ff72faffe6f6ff7ff3ff6ff6fffefeffaafaff3bfbff66f6ff22f2ffb",
  "ffaff66g10/1113ff99fbff191ffff31fff1113ff999bff11b3ff91f7ff5113fff557ffffffff5f57ff315",
  "3ffffffff115bff3113ff9bdbff1f1bff55ffff8f3fff323fff88ffff083ffff21fff105fff44ffff00fff",
  "ff0ffff701fff801fffcaffff4f1fff205fff043fff117fff001fff035fff0f9fff4g127/31fff531fffdf",
  "9fff517fff73ffff591fff711ffffb1fff5f5fff713fff73bfffff5ffff73fff551fffffffff559fff513f",
  "ff551ffff91fff55fff0f37ff0412fffcfafff41efff69fffffffff8f1fff04fafffffffffedeff5513ff7",
  "7f2ff4f12ffe4f6ff0616ff1ddbff0412ff0452ff0f1affffffff0fbfffffffff88ffff001fffffffff005",
  "fff401fff80bfff9fffff521fff001fff53ffff4fffff205g15/001fff227fff0f1fff44ffff"]

/-- Packed bitset 1 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask1 : Nat := sunMask% [
  "g120/0f37ff02f4ffcefcff0216fff21fff0234ff0614ff07f4ff92f4ff5214ff0216ff42f4ffffffff2f5",
  "4ff5214ff335dff1216ff4654ffff15ff6f5fff0f39ff1119g20/223fff0419ff00b9ff9cffff5019fff01",
  "9ffcafdffff3bffffffff2f3bff1159ffffffff40f9ffff1dff445fff0fb1ff0090ff8fffff0096fff2g10",
  "/0090ff44f5ff9ff4ffffffff00d0ff42f0ffff9fff23f2ff0090ff31d9ff10b2ff14d0ff8f98ff44dffff",
  "fffff3f10ff9ff8g10/9fff1f10ffff50ff5fb0fffff4g10/14ff5ff2ffff12ff3f50ff9f98ff1ff9ff1f1",
  "fff1f50ff5f56ff5f5g123/bf35fff114ff99fcg14/d114ffd556ff91b4ff91f5ffd114ffd114ffd3f4ffd",
  "f16fff556ffd554ff915dff9ff6ff915fff9f14ffd7ffff0f39ff043fff8cf8ff04fefff65fff0419g10/b",
  "8ff94fcff545dfffffffff6f9ff4ffaff64f8ff051aff3559ff4f5eff26ffff0f18ff545fff3f31ff2236f",
  "feff8ff2016fff21fff6454ff6454ff20b0ffbff4ff7f10ff311ffff2ffff6f16ff2f50ff3115ff3159fff",
  "fffff205fff2ff2ff755fffffffff9d99ffccfcff889ffffa9fff88f8ff8898ffe9b8ff98feffd998ff889",
  "8ffcaf8ffcf9affa8d8ffffffff99ddff989aff88daff8fb8ffecg124/8fb9ff8c9cffcefeff8afefffabf",
  "ff88f8ffffffffcefcff98fcffd898ff9999ffffffffcf9ag14/99d9ffaabaffffffff8f98ffdfdfff8fff",
  "ff8898ff9ff8ffa99fffff9fff889aff8898fffffcffffffffd898ff88f8ffcaf8ffdf9affa8d8ff9c98ff",
  "d9d9ff8c9fff8fdcffeffcffccdfffafbbffaf9aff8ffeff8f9effff9fff8f9aff8f9bffafbfff9ffeffdf",
  "daff8f9afffffaffefbaffefdeff8f9aff9fdbff8f9affafdaffff9bffdfffff0f31ff081fffa8f8ff4f56",
  "fffa5fff191fff1911ff08b0fffffffff898ff0810ffcaf8ffffffff6c54ff0810g14/0850ff3f11ffffff",
  "ff2f33ff2010ffbbfbfffffffff21fff2014ff2010ff20b0fff0ffff7010ffffffff62f0ff6f56ff2050ff",
  "645fff3179ff2012ff6050ff2f30ffecffffff31ff9999ff9bf9ff1117fff37fff1131ffdfdfff55f5ff9f",
  "f5ff5555ff3373ff53f1ff5f13ff3153ff1111ff115fff1113ffdbd9ffff99ff557fffag11/aafaff22f6f",
  "ffaffff32ffff22f2ff22f2ffb3f7ff72f2ff66f6ff7ff3ff6ff6fffefeffaafaff33fbff66f6ff22f2ffb",
  "ffaff66g10/1113ff99fbff111ffff31fff1113ff999bff11b3ff91f7ff5113fff557ffffffff5f57ff315",
  "3ffffffff115bff3113ff9bdbff1f13ff55ffff0f3fff323fff88ffff003ffff21fff105fff44ffff00fff",
  "ff0ffff701fff001fffcaffff4f1fff205fff043fff117fff001fff035fff0f1fff4g127/31fff531fffdf",
  "9fff517fff73ffff511fff711ffffb1fff5f5fff713fff733fffff5ffff73fff551fffffffff559fff513f",
  "ff551ffff11fff55fff0f37ff0412fffcfafff416fff61fffffffff0f1fff04f2fffffffffedeff5513ff7",
  "7f2ff4f12ff64f6ff0616ff155bff0412ff0452ff0f12ffffffff0f3fffffffff88ffff001fffffffff005",
  "fff401fff00bfff9fffff521fff001fff53ffff4fffff205g15/001fff227fff0f1fff44ffff"]

/-- Packed bitset 2 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask2 : Nat := sunMask% [
  "g240/dfffff91g28/9fffffa2ffff9dffffd2g11/ag16/ag30/dffffcffdfff7g10/eefffff6g58/ddg24/",
  "ddffcdg13/4g16/bg12/0fffffag23/effffbafffffbg16/bg144/dfff7f5g22/95ffddd7ffb7ffff9dfff",
  "fdf9dfffffffff7f5g10/dg29/dfffdg13/bg24/9g15/cg19/bfffffbfffffdg17/eg11/efffdfffffff5f",
  "ff77g17/dfffff75g28/dg12/7ffffdg279/dffdff9d9fffffffffbbfffffbg22/9bfffffbfdffdffdffff",
  "ffffdfbbg20/bffbg10/9fffdfffffeg17/abbfffffffff9f9fff9c99g14/dedfffcffdfffaffffdfbbffb",
  "fd9ff9cg10/ce9g15/cdg13/effffffffaffeffffffffcffeffdg11/bffffffffaffcffffffffag26/cffe",
  "g23/9g17/efffbffffdf1g10/bbafffffffffa98ffffdcfffaf8g10/ddffd8g24/99ffffffffefffffbffd",
  "g20/affcfffff9fffffbg11/1g14/eff6ffbff9g14/aff2g11/ag255/33fffffffffbbbffff33fffbf37ff",
  "bbbffff3bffff7fffffff7g16/77g34/bg258/5g23/5fffff5fffffffff5fffff7f7g23/dg44/ef7g11/bf",
  "ffffbg18/eg17/7fffff7g14/bg11/af32g57/eg59/6g22/"]

/-- Packed bitset 3 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask3 : Nat := sunMask% [
  "g240/dffffff1g28/9g11/9dffffdg12/ag16/ag30/dg88/dg29/cdg13/5g16/bg12/1g35/bg171/7g24/9",
  "fffdfdfffffffff9fffffdf9g10/7g12/dg29/dfffdg38/9g15/dg19/bg29/eg11/efffdfffffffdg22/df",
  "fffffdg326/dffdffdf9g39/9g11/dffdg10/bbg20/bffbg14/dg37/9ffffc99g15/edffffffdfffag17/d",
  "g43/eg23/effdg11/bffffffffaffcg35/cffeg23/bg28/5g22/b9bfffffffffbfbg10/dffff9g24/9ffff",
  "fffffeg32/cfffffdg17/dg17/effbg17/affeg11/eg255/33g17/3ffffff7g15/7fffffff7g16/77g293/",
  "5g23/5fffff5fffffffff5fffff7f7g219/eg82/"]

/-- Packed bitset 4 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask4 : Nat := sunMask% [
  "g246/b1g28/bfffffa2ffffbdfffff2g11/eg16/ag30/dffffcffdfff7g10/eg65/ddg24/ddffcdg13/5g1",
  "6/bg12/5fffffbg28/bbg171/7f5g22/97ffddd7fff7fffffdffffdfddfffffffff7fdg10/dg29/dfffdg3",
  "8/bg15/cg19/bg41/efffdg367/dffffdg54/dg76/bg11/9ffffc9dg15/edffffffdfffeg12/dffffcg43/",
  "effffffffeffeffffffffcffeffdg11/bffffffffaffcg35/cg26/bg17/effffffffdfdg10/bbag17/efff",
  "efag10/dffff8g24/9g376/33g11/bfffff3ffffff7fffbbffff3bffff7fffffff7g16/77g293/5g23/5ff",
  "fff5g15/7f7g302/"]

/-- Packed bitset 5 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask5 : Nat := sunMask% [
  "g240/dffffff9g28/9g11/9dffffdg29/ag30/dg22/effffff6g58/dg25/dfffcdg13/4g16/bg12/0g29/e",
  "g177/7g24/9fffdfdg15/dfdg23/dg29/dfffdg13/bg40/dg65/dfffffffdg22/dffffffdg326/dffdffff",
  "9g16/bg22/9bfffffbfdffdffdg10/bbg20/bffbg14/dg35/bf9ffffeg16/dedfffcffdffffffffdfbfffb",
  "ff9ff9g11/ceg16/edg127/bg21/bffffff1g22/b9bg22/dfffdg25/9fffffffffeffffffffdg20/affcff",
  "fff9g17/1g14/eff6ffbffdg14/aff2g11/ag255/33g16/33g22/7fffffff7g16/77g34/bg258/5g23/dff",
  "fff5fffffffff7fffff7f7g23/dg195/eg59/eg22/"]

/-- Packed bitset 6 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask6 : Nat := sunMask% [
  "g240/dffffff9g28/9fffffaaffff9dffffdag28/ag30/dg11/7g10/effffff6g58/dg25/dfffcdg13/4g1",
  "6/bg12/0fffffag23/eg173/dfff7f7g22/95ffddd7ffbffffffdffffdfddg11/5g10/dg29/dfffdg13/bg",
  "40/cg65/dg364/dffdffdfdg10/bfffffbg22/9bfffffbfdffdffdg10/bbg20/bffbg10/bfffdg23/efbg1",
  "1/9fffdcddg14/dedfffcffdffffffffdfffffbfdfff9g11/cf9g15/cdg127/9g17/eg10/9g11/bag17/cg",
  "16/dg29/99g17/dg23/cg41/6g23/6g11/eg255/33g10/bbffff33fffff3g10/bbffff7fffffff7g16/77g",
  "34/bg258/5g23/5fffff5g15/7f7g302/"]

/-- Packed bitset 7 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask7 : Nat := sunMask% [
  "g126/e7f6ffeffeffdg11/cfffff77f7fffffffffefcffdefcff4ff7fffefcg14/deg11/7g13/dff6fffff",
  "5f3fff111dg26/9fbdff22bfff9dffff521g10/efdffffbfffffffff2g30/dffff4ffdff67ffffefffffcd",
  "fffff6g10/45fdg27/7fdg14/5dg24/ddffcddfffffffff3f90fffffag10/9fff9f10ffffd4ff7ffbfffff",
  "4g11/7fffffeffff32ffffdg29/dfffdg127/35fff595g22/15ffddd7ffb7fffffdfdffdf5dfffff5fff7f",
  "fffdfbfffffdg29/dfffdffffffffbg29/bg11/bfffcfcffffddg11/bfffffeg34/d8fffddg129/9d9dffe",
  "effffffbffffa9fff9ffdffc89cfffbbfff9bffffdf9eff8fbdfffefeg26/bb9g11/bcffeg125/effdffaf",
  "dcffeefeffeafefffaffffaff9g14/befcfffabaffbfb9g11/ag20/abg12/9bffffdfffefffff89d9fffff",
  "fffefbfffffffff9f9fffdc9dg14/dedfffcffdfffefbffdffffff9dfff9cg156/bbfffffffffaffffdffe",
  "fffbffff5fdfff7bb3ff7bbbg16/3bfffefafffffffffddffff8g24/9bg130/33ffddddfffbffffffbffff",
  "f7fffdf39ffdfdffff7ffffdff5fff7f7ffbf73fff7f1fffffffff9ffffdg11/b3bg11/9ffffdg130/7337",
  "ffffffffbbbffff33fffff37ffbbbfff73bffff7f7ff7f37g14/7f77fffbg16/777g11/bfffffffffcf3ff",
  "f3fffffafffff8fbfffff5fff3fffff6g19/3fffff7g17/dg17/3g11/9fff4g128/3fffff1fffffbfffdg1",
  "3/1fffff1g15/7f3fffffbg15/dg17/7g13/9fffdffff7f77g11/effffbeffffbg30/eff7f73fffff7ffff",
  "f2g20/7f3g11/bg27/deg16/7g11/dfffff5fffff5g11/7fffffffdg15/77dg15/5fffff"]

/-- Packed bitset 8 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask8 : Nat := sunMask% [
  "g127/7f7g20/dffffff7f7g11/dg17/dg14/dg42/1dg33/e2bffffdfffff2g11/effffffbfffffffffeg30",
  "/dffffcffdfff7g10/effffff6g58/ddg24/ddffcdg10/bff5g16/bfffdffdfffff5fffffbfffff5g22/33",
  "g38/dg132/7g24/1fffdddffff7fffffdffffdf5g10/7ffffffbfffffdg29/dfffdg38/bg11/bfffcfcfff",
  "ffdg11/bg41/afffdg131/ddg16/e9g10/89cfffbbffffbffffff9eg40/dg11/bdg131/dffffdg42/dg11/",
  "dg76/bfffffffff9f9fffdc9g15/dedg12/bg10/dffffeg157/bg17/efffbffffdfdg10/bbbg16/7g17/df",
  "fff8g24/9bg375/3g12/bffff33fffff37ffbfbffff3bffff7f7fffff7g16/77g50/bg11/bfbfffff5g29/",
  "3fffff7g35/7g11/9fffdg134/5g23/dfffff5g15/7f7g57/dg24/bfffffbg30/effff7ffffff7g28/7g11",
  "/bg129/"]

/-- Packed bitset 9 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask9 : Nat := sunMask% [
  "g127/7g10/dg11/dfffff77f7fffffffffefcfffffcg11/cg15/eg28/7g12/9g35/2fffffdg65/dffffcg1",
  "7/cdg16/cdg47/dg25/dffeg11/3ff1g20/9ff9fffff5ff7ffbg29/3g38/dg132/dg34/b7fffffdg64/dg3",
  "8/bg11/bfffdfffffffdg11/bfffffeg35/cfffdg149/bg10/c8fcfffbfffffbfffffffeg38/bg14/dffeg",
  "125/efffffeffcffffffffeefeffffffffag32/dg11/eg20/ag29/bbfbg20/bffffffeg31/bg15/eg179/b",
  "g11/bf3fffbfbg17/bg21/ag25/bg374/73g17/3g16/73g28/7ff7g20/7g23/efffff3g11/8g17/6g212/1",
  "fffffffffdg13/9fffff1g17/bfffffbg47/9fffdffff7g56/eff7ffffffff7fffff3g62/deg16/7g23/7g",
  "11/7g23/7g23/"]

/-- Packed bitset 10 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask10 : Nat := sunMask% [
  "g240/dfffffd1g28/9fffffa2ffff9dfffff2g28/ag30/dffffcffdfff7g10/effffff6g13/dg44/dg25/d",
  "dffcdg13/0g16/bg12/4fffffbfffff4g17/eg173/5fff7f5g22/95ffddd7ffb7fffffdfdffffddg22/dg2",
  "9/dfffdg38/bg15/cfcfffffdg11/bg41/8fffdg364/effdffffdfffffffffeafffffbffffaff9g14/befd",
  "g11/dg46/dfffffffffeg17/efbg11/9fffdcddg15/edfffcffdfffffbg10/dfff9g158/bg17/efffbffff",
  "ffdg10/bbbg23/ag10/dg29/9bg375/337ffffffffbbbffff33fffff3g10/bbffff7f7ffff37g16/77g34/",
  "bfffffffffdg19/bfffff5g29/3g41/bg11/9g138/5g23/5fffff5g15/7f7g82/bfffffbg30/eg11/7g28/",
  "3g141/"]

/-- Packed bitset 11 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask11 : Nat := sunMask% [
  "g127/7ffffeffeg14/cfffff77f7fffffffffefcg17/dg14/dg12/7g16/6g12/1g35/afffffdg65/dffff4",
  "ffdff67ffffefffffeg17/4ffdg29/dg14/5g26/dffcg11/7ff4fffffeg14/dffdfffff4ff7ffffffffeg1",
  "7/efffff6g38/dg132/5g34/b7fffffdg22/dg41/dffffffffbg29/bg15/dfcfffffdg11/bg41/8fffdg36",
  "4/effdfffffcffeeffffeafefffbffffag20/eg23/eg21/bg22/efffffabfbffffffffeg18/eg22/efffff",
  "fffbg173/bfffffffffag11/bg10/7ff3fffbfbg17/bfffffag41/bg131/3ffddfdfffbg19/bffdffffff7",
  "fffffffdfffff7ffbffbfffff1g14/dg12/3g17/dg131/3f7ffffffffbbfffff3g16/7bg13/7g14/7ff7g2",
  "1/7g22/cfffff3fffffefffffag11/bfffff6g212/5fffffbg17/9fffff1g17/bfffffbg47/9fffdg19/eg",
  "41/efffffbfffff7fffff3g80/7g35/7g24/7g16/7fffff"]

/-- Packed bitset 12 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask12 : Nat := sunMask% [
  "g240/cffffff9f9g26/9ffdffaafbff9dffffdffffffffdfffffdfffffbffffffffaffbffdg12/bfffffff",
  "dffccffffcfffffc99fffcfffffe3g28/dg29/e3ffffcfdfffffdffff7bfffffffffcf9fffc4g13/1g16/b",
  "g11/71ffffbbg34/71fffffbg22/7g132/dfff7f7ffdg18/39fffd7d7ffbbfffffbffffd5ddffdff5fffff",
  "dfffffffff5d7ffffffffbfdfff9ff7ffffffff9f97ffffffffefffffff3fffeeffffa6g12/bg15/b7ffff",
  "ff7g29/bfffbf7g15/ef7ffff6fffffffdg22/dg11/ddg22/dg11/dg11/dfffffdg267/cff9ffdd9ffffef",
  "fffaafffffbffff8bg11/effff99ffffd89dffdffdg10/bbg20/bebbg10/bfffdg11/d9d9ffffffffbbbff",
  "fff9ffffb9fffceddg15/89dffcffdfffff9ffffbfffa8d9ff9f9bffdfdfffccg16/cdg124/dff9g16/77f",
  "fff5fffdf1fffdf99ffffbbg14/dfddg16/55ffdf13g22/11ffffffffeffffff15bg20/abbfffaa1bg15/9",
  "1g15/ef57ffbf5bffff5fffff7fffa433ffffffffaf33fffeg10/ddddffdfffffff77fffb7ffffb3fffdfd",
  "fffffffffdg14/7fffff9ffffffffb9ffffdf57ffffffff9dfbg147/33fffffffffbb3ffff33fffbbbg10/",
  "bbbffbbfffffbf3g16/77fff77bg10/7fffffffffbbffffbf3bg255/535g10/7ffff7bffff79ffff755fff",
  "fbffff7fffff737g16/7ffff555g15/517g10/9g141/eeg22/e2bffffabfffbg11/eg17/a2g17/6bfffbbf",
  "fffbfbfffe7ffff"]

/-- Packed bitset 13 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask13 : Nat := sunMask% [
  "g240/eg35/dg11/9dg64/cg11/ef9fffffffffebg59/bg34/cdg13/5g16/bg12/5g231/b9fffffdg10/bg3",
  "0/dg27/dg19/bg137/dg341/9fffffffffbbfffffbg22/9bfffffbffffdg13/bbg20/bfbbg14/dg23/bbbg",
  "10/b9g22/effffcffdfffffdffffbfffecddg14/ceg16/cdg244/eg29/ag41/eff7ffbffbg14/aff3fffff",
  "fffeff3g256/3g10/b3ffffb3ffffbbg24/7g16/77g293/5g29/5g17/7g41/7g176/eg42/eg17/eg16/eff",
  "fff"]

/-- Packed bitset 14 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask14 : Nat := sunMask% [
  "g240/dffffff9g28/9fffffaaffff9dg34/ag29/cdffffcfffffeg11/e7g64/cg23/dfdfffcdg13/1g16/b",
  "g12/1fffffbg197/dfff7f7g21/39fffdfd7ffbbfffffbfffff7ddg21/ddg27/dfd7g16/bg10/eg66/bg39",
  "3/dffdffdd9g10/bfffffbffffdg17/9bfffffbfdffdffdg10/bbg20/bfbbg10/bfffdg25/bg10/b9fffde",
  "ddg15/edfffcffffffffdffffbfffb9ddff9fbfffffffffccg16/cdg127/9g16/77g10/9g11/bbg17/dg16",
  "/ddffdfbg23/91g17/bg65/7g23/3g11/3g255/33fffffffffbb3ffff33fffbbbg10/bbg12/7g16/77g34/",
  "bg258/5g21/7fffffff5g15/7f7g21/dfdg15/5f7g237/6g16/efffff"]

/-- Packed bitset 15 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask15 : Nat := sunMask% [
  "g240/eg38/dffffffffbg14/dg23/bffdg12/bfffffffdffcg134/5g16/bg12/5g40/71fffffbg164/dg18",
  "/b9fffffdg10/bg10/dg19/dg11/dfff9g11/9g11/eg11/eg35/bg41/bg17/eg37/dg11/ddg323/bffffdf",
  "ffffffffbbfffffbg22/bbfffffbbfffdg13/bbg20/bfbbg38/bbbfffffbffffb9g22/bbfffcffffffffdf",
  "fffffffefddffffdfffdg23/cg253/dg21/bfffffffdg17/bg21/bfdbffffdg12/bg11/bg267/b3ffffbbf",
  "fffbbg16/bfffffff7g16/77g27/bg265/5g10/7fffffbfffff9fffffd5g40/77g16/57g152/eg23/eg11/",
  "bg11/eg37/bfffbfffffbfffffefffff"]

/-- Packed bitset 16 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask16 : Nat := sunMask% [
  "g240/cffffffffdg29/dffabfbffbg14/dg11/bg14/dg20/dffcg134/5g16/bg12/5ffffbbg34/75g167/7",
  "ffdg18/b9fffffd7ffbffffffbg10/dff5g16/d7ffffffffbfdfff9ff7ffffffffdff7g40/bg53/bg401/d",
  "fffffffffebfffffbffffcg17/bbfffffbbfffdg13/bbg20/bfbbg39/bbg10/b9g22/bbfffcffffffff9ff",
  "ffbfffffddffffbfffdfdg21/cg125/dff9g17/7g10/9fffdfddffffbbg14/dffdg16/55ffffdg24/1g16/",
  "5g21/bfffffffdg17/3g17/77ffbf5fffff5fffff7fffbff3g11/3g20/dg12/bfffffb3fffdfdg24/7ffff",
  "f9g26/dffbg158/bbbffffbbfffbbbg10/bbbfffffffffbf3g16/77ffff7g287/75g16/bfffff9fffffd5f",
  "fffbg29/7fffff77g16/17g152/eg31/bfffbg11/eg17/bg19/bg15/efffff"]

/-- Packed bitset 17 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask17 : Nat := sunMask% [
  "g123/7ffd7fdffcefcfff7f7fff6ffffc6feffeefeffd7f7fffffeffffffffceffffdff4g11/5ffdg12/6f",
  "eg11/5ffefffff8f3fffd359g26/8e99ffa2bbffbffffffa99fffab9ffcffdffffbbffffffffafbg27/c6d",
  "fffcffdffeefeffcfffffeffefffeg13/cffceg16/eefffffffcg14/cfdg10/efeffffffffdfddffcedg12",
  "/0fffff8g10/bfffff3fffff70ffffb1fffff6g10/bdfffffeg10/75ffffbg24/7ffff7g125/b5fff7f6ff",
  "9bfdg15/396ffd7d6ff93b5fffbf7fff7d4fffbfdffdfffffdffeffffd7ffdfdg21/dfd6ffd7ffffffb9ff",
  "fefffffef8fffefefffefffffedbg10/bdfffffefffeddg11/bg16/9g23/98ffffdg369/dedeffcffeffea",
  "fefffbbfff8bfaffffffffdefdffbbfefffa98ffdbb9ffffffffdfbbg21/bbbg10/9fffdfdfff8fffff8ad",
  "8ffffffffefbg10/a9fffcedcfffffdfffffffffe9affceffffcff8ffffbaffbfddff9fbg10/eg16/cfdg1",
  "23/ef31ffffffffaaf8fffff6ffffffffbb9fffbf19ffabb1g14/eab9ffeg13/55ffefdg21/bf91g134/9b",
  "f9ff9bf9g14/bbfbffdffffffff5ffbff7fffffffffbfbffdff1fffff3ffbff7ffdg12/bf3g147/373ffbb",
  "fbffbbbffff33ffff33g10/bbbffb3f7ffff33g16/77ffff77g15/333ffffffffbfbbffffffffcfbffff2f",
  "fffcaffffeabffffa1fffd2ffffc7g11/3fffff21fffeabfffcg13/5fffeg12/a9fffffffffcf9g131/bff",
  "ff775g10/b7fffffffff797fff715fffff5fffff7fff7b7ffffbffffff5ffff77ffff55g15/717g10/9fff",
  "f77fffbfbg10/efefffffffff6bg15/b6g11/efeffffbbfffff7ffff32fffff7g15/e3ag20/efbffffffff",
  "feg17/e6ffffffbfffffbg10/6ffffefbg34/6bg11/bfffe6ffff"]

/-- Packed bitset 18 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask18 : Nat := sunMask% [
  "g240/dffffffb5g27/9fbfffaabfffbffffffa9g17/bfffffffffag35/cffdffefffffefffffeffffffeg1",
  "3/dg44/cg25/ddffcfdg12/1fffffeg10/bg12/0fffffbfffff6g17/eg10/7g162/dfff7f7g21/397ffdfd",
  "7ffbbfffffbfffff7ddfffffdg16/dg29/d7ffdg24/eg466/dfdffffffeffeafffffbffff8bfag14/bbfef",
  "ffa9cffdffdg10/bbg22/bg11/9fffdfdfffffffffdbd9ffffffffefbg10/b9fffdedcg15/edeffcffffff",
  "ffaffffbaffbfdfff9g29/cg128/9fffffffffefefffff6fffffffffb9fffffbbfffbbbg17/dg16/5g29/9",
  "1g134/dffdg21/bfbffdg14/7g17/1g14/dg162/37fffffffffbbbffff33ffff33g10/bbffff7f7ffff37g",
  "16/77ffff7g29/bfffffffffdg19/bfffff5fffdg25/1g23/5g17/bg11/9g138/5g11/7fffffffff7f7fff",
  "7f5g11/7fff7f7g39/7g142/eg11/eg47/eg36/6g22/"]

/-- Packed bitset 19 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask19 : Nat := sunMask% [
  "g127/7ffffeffeg14/effeg17/eg17/5g14/dg12/7g13/5ffefffffbf3fffd3g28/debfffaabfffbffffff",
  "bbg17/bfffffffffag35/cffdffffffffefffffeg20/dffeeg25/dg14/cg25/ddffcfdg12/0fffffag10/b",
  "fffff3ffffff4fffffbfffffeg11/dfffffeg10/7g161/bffff7ffffbbg17/3bfffffffffbbfffffbg22/d",
  "fffffffdfffdg25/dfffdfffffffbg22/efffffffbg10/bffffffefffffdg11/bg40/98ffffdg372/effef",
  "ffffeafefffbffffabfag14/bffefffbbg40/bbg17/dg245/bbfffffffffafafffffefffffffffbbfffff9",
  "bfffbbbg16/bbg16/5g29/93g134/9bf9fffbfbg15/bfbffdg26/bfffff1g14/dg12/bg149/3f3ffffffff",
  "bbbffff33ffff33g10/bbbfff7f7ffff33g16/77ffff7g16/33g11/bfffffffffcfbfffffffffefffffefb",
  "fffff5fffffffffeg19/3g23/5g17/9g11/9g131/bffffff5g10/bg12/7ffff95g15/7b7g16/7fffff5g16",
  "/73g21/bg14/eg10/bg30/efffffbfffff7ffff72g22/3g33/eg17/e6g28/eg36/6g22/"]

/-- Packed bitset 20 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask20 : Nat := sunMask% [
  "g240/cg35/bf9fffabbfffbfffffffbg17/bg39/cfdg132/5g16/bg12/1ffffbbfffff7g28/75g165/7f7f",
  "fdg18/39fffffffffbffffffbfffff7fffffffdg16/d7g26/dfd7g21/efffffefffffeg60/bg405/dfffff",
  "eafffffbffff8bg11/effffbbfffffabfffdfb9g10/bbg22/bbg10/9fffdfdfffffffffdffdg10/bg10/b9",
  "g22/ebfffcffffffff9ffffbbg10/bg10/eg16/cg128/9g17/7g10/9fffff99ffffbbg16/b9g16/55g28/9",
  "1g140/dg17/bbffffdg26/bfffff1fffff3ffbff7g17/bg158/bbbffff3bffff33g10/bbbfffff7ffff33g",
  "16/77ffff7g27/bfbg258/5g11/7fffffffff79fffffd5g11/7fff7bg17/77ffff55g15/71g11/9g22/eg1",
  "1/6g17/eg11/effffffbbfffff7ffff3ffffff7g15/e3g21/eg11/eg25/bfffffbg15/efbg34/6bg11/bff",
  "fe6ffff"]

/-- Packed bitset 21 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask21 : Nat := sunMask% [
  "g240/afbg33/bf9fffaabfffbffffffbbfffffbg11/bfffffffffag29/cfffffcffdffffffffcfffffeg20",
  "/dffeeg16/eeg22/cg23/dfddffcfdg12/5g16/bfffff3ffffff1fffff9g17/dg16/7g30/7g140/9bg17/b",
  "bfffffffff9ffffffbg16/dfffffdfffffffdfffdg23/dfdg11/bg16/efffffeg460/deffffdfffffeafff",
  "ffbffffabg13/dffbbfffffbg41/bg16/dg245/eff9ffffffffeafffffff7g10/bfffff99ffebb9g14/eab",
  "9ffeg13/5fffeg25/d5g140/9bg16/bbffffdffffffffdffbg12/bfbffdff1fffff3ffffffffdg173/bbbf",
  "fff3bffff33g10/bbbfff7f7ffff33g16/77ffff7g16/33g23/bffff7g11/bbffffb9ffff7g17/3g30/5g1",
  "6/b9g11/dg131/bffffff5g10/b7fffffffff7bfffffd5fffffdfffff7fff7bfffffbg11/7fffff5g16/71",
  "g21/bg41/bg20/bfffff7ffff3g23/3g21/efbfffffffffeg18/7ffffffbfffffbg10/7ffffefbg34/7bg2",
  "1/"]

/-- Packed bitset 22 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask22 : Nat := sunMask% [
  "afffff88f8ff8cffff88f8fffaffffaafaffffffff88f9ff9bf9fffdfcffcefdff8dfafffefaff99ffff99",
  "f9ff88f8ffaafaffecfefff9f9ffbffbffcffffdf7fff744f6fc55f5fffff4fce6f6ff66f6f644fdf4ccfc",
  "fdc5f4fff6f5ff55f5f7fff6f657ffff44fcf6e7f6f744f4f444fff5f5fcf44cfcf78ffff411ffff04fff5",
  "00fffff2fffc22ffff8cfffc20fffc02fff4a3ffff0fffff0dfff4f0fff6f1ffff00fff4c0fff510fffc44",
  "fffdf1fff408fff5cffff466fef644fcf444fcfeffffff66feff44fcf464fff45ffdf5ffffff46fdff45fc",
  "f4f4fef455ffff4cfcf4e6fef7ffffff44fef5f5fdf54cfcf5dffffcdff4f45ff4f6fff4fefff4fc7ff6ff",
  "5ff4fc5ffdf4dffefcfff5ff5ff5ffdffcf4fff4f65ffff55ffcf45ff4f5ffffff5ff6f5fffcfd5ff4f5g1",
  "26/01fff400fff502fffef0fffe22g10/00fff400fff4c5fffff6ffff85fff4f0fff411ffff00fff488fff",
  "dg13/1ffff08fff59ffff6f2fff4ffffff10fafff0fdfc3ffaff10f8f41ffbf455fcf4ddf8ffffffffbffb",
  "f7f0faf4ffffff10f8f410f8f590f9f474fef7f1f8f41bf9fffffff6f2fef6f2faf6fafffefbfefef2fbff",
  "fafaf6f2fbf6f2faf6fffafff6fbfff7faf7fffef6f7fffff2faf6fafaf7f2faf6f6fef7fbfafefbfbf7ff",
  "fff622f2f622faf6fff3fff2fffff6f2ff22f2f66afff622f2ffa3f2ffffffff27f2f6fbf3ff33fff732ff",
  "f6f2f3f736f2f667f6f7f7faf62af2f78ffff42af2f408f1f408f0fef9fcfceefeff08f2f4g12/a9f2ff0f",
  "ffff2df0f4f8f0fc3bffff08f8f409f0f519fff54cf6fdf9f9f508f2f5affff564f4f464fff420f0fef1f4",
  "fc2af2ff20fff4f1f9f520f0f4a3f2ffffffff2ff2f6fcf4f4g12/20f0f520f0f4g12/39f1f5affff622f2",
  "f622f2ff6bf2feffffff33f3ff76f6f622fff622f2f6a3f2ff26fbff67f2f6f2f2fe3bffff26faf622faf7",
  "ffffff66f7f7f3faf62af2f78ffff419f1f519f1f508f0fefcf4fefbf2ff8af9fc08f9f44cfff48ffffffe",
  "f1fffdf0f4f8f8ff5dfff5ffffff0afff54cf5f44cf6f5f9f9f6f8f0f7affffeffffff22f2ffb3f3fff3f6",
  "feb3fbff32f3f6a2fbff66f6f6ffffff26f3ff27f2f6f2f2f6f7fff7aafafeg12/66f6f7f3faf6g126/8ff",
  "ff490f1f482f3fcd2f1fff0fdfcb3f3ff80f1ff80f9f480f9f483f1ff86f1ff85f1f4fff5f4f9fff584f9f",
  "491f1f585f1f4ccf7f5fffffff8f1f5g120/8fffff00f0f6ffffff11f5fff0f4fef2ffff00f0f600f9f600",
  "f0f781f2fff6f1fffffffff2f2f611fff704f8fe14f0f720f0f64cf6f7fffff6c8f8ffffffff10f6f488ff",
  "fc00f6fef0f6fcffffff44f6f4ffffff0ff6f6a3f7ff36ffff05f6f4fff7f411fff5ffffff01f6fff8fefc",
  "44f6f5fffefeg131/6fff0f5f4f0f4f5f0fefffffff6f2fffcf0f6fffffffff1f4f7f8fffff1fffffffff5",
  "f9f5f5fff5f4fff6f4f0f5f6f2f6f4f6fffff8f4fcf0f59ffff5ffffff30f6f4fff2fef0f6fc32f2ff11ff",
  "fc10fbffffffff9ff6ff16f3ff15f7f5f0f2f415fff5f1fbf598ffff50faf65cf6f5f1faff19f2ffffffff",
  "57f9f547f1f446f1fefef5fc66f3ff4ff1f4ffffff47f1f4c7f1ff66f5ff47f1f4f6f1f4d7fffff6f9ff66",
  "fff557f1f546f7f5f7f9f45ff9f5"]

/-- Packed bitset 23 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask23 : Nat := sunMask% [
  "afffff88f8ff8cffff88f8fffaffffaafaffffffff88f9ff9bf9fffdfcffcefdff8dfafffefaff99ffff99",
  "f9ff88f8ffaafaffecfefff9f9ffbffbffcffffdf7f7f744f6f455f5fffff4fc66f6ff66f6f644fdf4ccfc",
  "fdc5f4fff6f5ff55f5f7fff6f657fff744fcf667f6f744f4f444fff5f5fcf44cf4f78ffff411ffff04fff5",
  "00fffff2fffc22ffff8cfffc20fff402fff4a3ffff0fffff05fff4f0fff6f1ffff00fff440fff510fff444",
  "fff5f1fff408fff5cffff466fef644fcf444fcfeffffff66feff44fcf464fff45ffdf5ffffff46fdff45fc",
  "f4f4fef455ffff44fcf466fef7ffffff44fef5f5fdf54cfcf5dffffc5ff4f45ff4f6fff4fefff4fc7ff6ff",
  "5ff4f45ffdf4dffefcfff5ff5ff5ff5ff4f4fff4f65ffff55ffcf45ff4f5ffffff5ff6f5fffcfd5ff4f5g1",
  "26/01fff400fff502fffef0fffe22g10/00fff400fff4c5fffff6ffff05fff4f0fff411ffff00fff488fff",
  "dg13/1ffff08fff59ffff6f2fff4ffffff10fafff0fdfc3ffaff10f8f41ffbf455fcf4d5f8ffffffff3ffb",
  "f7f0faf4ffffff10f8f410f8f510f9f474fef7f1f8f41bf9fffffff6f2fef6f2faf6f2fffefbfefef2fbff",
  "f2faf6f2fbf6f2faf6fffafff6fbfff7faf7fffef6f7fff7f2faf6f2faf7f2faf6f6fef7fbfafefbfbf7ff",
  "fff622f2f622f2f6fff3fff2fffff6f2ff22f2f662fff622f2ffa3f2ffffffff27f2f6f3f3ff33fff732ff",
  "f6f2f3f736f2f667f6f7f7faf62af2f78ffff42af2f408f1f408f0fef9fcfceefeff08f2f4g12/a9f2ff0f",
  "ffff2df0f4f8f0f43bffff08f8f409f0f519fff54cf6f5f9f9f508f2f5affff564f4f464fff420f0fef1f4",
  "fc22f2ff20fff4f1f9f520f0f4a3f2ffffffff2ff2f6f4f4f4g12/20f0f520f0f4g12/39f1f5affff622f2",
  "f622f2ff63f2feffffff33f3ff76f6f622fff622f2f6a3f2ff26f3ff67f2f6f2f2f633fff726faf622f2f7",
  "ffffff66f7f7f3faf62af2f78ffff419f1f519f1f508f0fefcf4fefbf2ff8af9fc08f9f44cfff48ffffffe",
  "f1fffdf0f4f8f8ff5dfff5ffffff0afff54cf5f44cf6f5f9f9f6f8f0f7affff6ffffff22f2ff33f3fff3f6",
  "fe33f3ff32f3f622fbff66f6f6ffffff26f3ff27f2f6f2f2f6f7fff7aafafeg12/66f6f7f3faf6g126/8ff",
  "ff490f1f482f3f4d2f1fff0f5fcb3f3ff80f1ff80f9f480f1f483f1ff86f1ff85f1f4fff5f4f1fff584f9f",
  "491f1f585f1f4c4f7f5fffffff8f1f5g120/8fffff00f0f6ffffff11f5fff0f4fef2ffff00f0f600f9f600",
  "f0f781f2fff6f1fffffffff2f2f611fff704f8f614f0f720f0f644f6f7fffff6c8f8ffffffff10f6f488ff",
  "fc00f6fef0f6fcffffff44f6f4ffffff0ff6f6a3f7ff36f7ff05f6f4fff7f411fff5ffffff01f6fff8fefc",
  "44f6f5fffefeg131/6fff0f5f4f0f4f5f0fefffffff6f2fff4f0f6fffffffff1f4f7f0fffff1fffffffff5",
  "f1f5f5fff5f4fff6f4f0f5f6f2f6f4f6fffff8f4fcf0f59ffff5ffffff30f6f4fff2fef0f6fc32f2ff11ff",
  "f410fbffffffff9ff6ff16f3ff15f7f5f0f2f415fff5f1fbf598ffff50f2f654f6f5f1faff19f2ffffffff",
  "57f1f547f1f446f1fef6f5fc66f3ff4ff1f4ffffff47f1f4c7f1ff66f5ff47f1f4f6f1f457fffff6f9ff66",
  "fff557f1f546f7f5f7f9f45ff1f5"]

/-- Packed bitset 24 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask24 : Nat := sunMask% [
  "g125/df7fff7f7f6fcdffffffffcfcefffff77f7f7fffffefefcfddff4fff7f5ffdffdfffffff67fffffce",
  "fffefffffff7g16/6g10/5f9fffffcg11/3fffcfafffffcfffff2fffefffffdg17/cfffff6f1fffffffffc",
  "g29/7cffffceefffefffdfccdfffeg12/cdfdfceefffeg12/dffdfffdfdfcfffffeffffffddfffdg19/dfd",
  "fdeg14/4fffff4g11/cfffffefffff4ff7ffffffffeg14/dffcfffff6ff7fffffdg29/7g132/dg34/b7fff",
  "ff5g11/7fffff5g11/5ffffddfff7g19/dfffffffff7fffffeg19/dfdfdfffbg11/bfefdfcfdfffdg11/bf",
  "ffffffefffffffdfffcg21/8g134/37f7f6f6fff6fffffffbg10/62f6f7fbfffef3f7ffbffeffffffffb7f",
  "ff7g24/36g11/7ffff6ffff7g120/efffffedfcfef5fff7edfefefffefeag12/7fbfffffefcbffag17/ef6",
  "g18/2g17/7ffff7affff623f3f6f6f7ffeffffeffffffbbffff76f7f6fffffef2f7febffbffe6fffff7fbf",
  "6fff3fefbffffeefff6g150/ag12/af6fffffffffbf7ffbbfbfffaf3f7abfbfffef6feffffffbef3ffaffa",
  "fefffef6fffff7eag25/ag134/ddfdfff3g17/bfbffdbf9fff7fffff1fdffbff3ffbff3ffb7f3fffff7fff",
  "9ffffdg11/b7g142/9fffff51f7g15/1f7fffbffffd9ffff73g10/dff7g17/7f773fff7g12/75g29/6f7fe",
  "ffffff88fffef5fffcffffff44f7f4g12/bff7ff76ffff85fff4ffffff7g18/8g15/eg131/6fff1f7f6f0f",
  "4fdfeg11/afffcf0f6fffffffffdfffffbfffff1g13/7f7g31/8fcfffff7g15/efffffefffffeg29/eff3f",
  "f3fffff7f7fff2f77ffff7g27/bg14/77fdf7fff5f4defffffff5fcffffff5ff5f6fffffffff5ffdfffff7",
  "ff7fff7f7f5fffff7f7g29/7fffefffff7"]

/-- Packed bitset 25 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask25 : Nat := sunMask% [
  "g247/9g17/bg11/cfffff2g76/cg17/cdg16/cdg47/dg23/dfdg17/4fffff6g23/4ff7ffffffffeg17/eff",
  "fff6ff7g168/dg34/b7fffffdg35/dg23/dg35/dg23/dfffffffdg11/bg41/cg134/bffffffeg22/eefeg1",
  "7/eg38/bg143/efffffeffcffffffffeffeg29/eg23/eg20/ag23/efffff23f3ffffffffeg41/effffffff",
  "bfffff7fffbfffffeg167/ag11/bg11/bf3ffbbfbfffff7g33/ag25/bg134/ddfdfff7g22/dffffff7g13/",
  "3ffbff3fffff3fffffffffdg16/bg149/73g17/3g16/73g31/7fffbg16/7g41/8g17/6g23/7g17/7g170/5",
  "fff6f6fffdfeg15/cf4g39/7g31/cg23/efffffeg35/eff7ffffffff7fffff3ff7g32/bg26/deg16/7g23/",
  "7g18/7g40/"]

/-- Packed bitset 26 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask26 : Nat := sunMask% [
  "g245/5g31/efffffefffefffffdg17/cfffff6f7fffffffffdg30/cffffcfefffefffdfccffffeg12/cg10",
  "/eg12/dffdfffffdg41/dfdg15/5fffff7g23/5g26/dffdffffffff7g286/eg41/efffffdfffdg11/bffff",
  "fffeg11/dg156/37fff6f6fff6g29/efffffffffeffffffffb7fff7g24/bg22/7g120/eg12/7fff7effefe",
  "fffeg17/bfffffffdg21/ef6g18/2g22/7bffff62ff3f6ffffffeffffeg12/7ffff7g18/effffffffbf6ff",
  "f7feg11/7g177/7g13/7fffffffff7g11/7g182/dffdfff7g22/dffdg17/7fffff7g33/7g142/9g24/3f7f",
  "fffffffdffffffbg31/7f773g16/77g40/8bfffeg12/4ffff7g12/bfffff7fffff8g11/7g18/bg15/eg131",
  "/efff5fff7f7fffffeg15/ef5g23/5g15/7g31/cfcg21/efffffeg35/eff3ff3fffff7fffffaff7g47/77f",
  "ff7fffff4dg17/dg17/dfffff7ffffff7fff5fffff7f7g33/efffff7"]

/-- Packed bitset 27 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask27 : Nat := sunMask% [
  "g127/7fffffffeffdffffffffcffefffff77f7fffffffffefefffff4fffff7fffffdffffffff7fffffcg12",
  "/7g29/9fffffeg11/3fffffbfffffcfffffag76/cg17/edg16/cffdffeeg25/dg14/dg24/dfdg17/4fffff",
  "6g17/efffff5g11/eg17/efffff6ff7g168/dg71/dffffdg24/dg43/bg17/efffffdg11/bg41/cg134/bg1",
  "8/bg10/eafefffbfffffbfffffffeg182/effffffdfcffffffffeffefffffeffag20/efffffag17/eg284/",
  "eg12/ag11/bf7ffbbfffffff3ffabfbg17/bg20/eg26/bg134/ddfdfff3g17/bfbffdg20/7ffbff3g15/9f",
  "fffdg12/7g149/1f7g15/1f7fffbffffd9fffffbg13/7g17/7fff3g17/5g40/ag17/4g23/7g17/7g170/1f",
  "ff7f7fffdg13/bfffdf1g17/bfffffbg15/7g31/9g23/eg11/eg29/eff7ff3fffff7fffff2ff7g59/deg16",
  "/5g23/7g18/7g29/7g10/"]

/-- Packed bitset 28 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask28 : Nat := sunMask% [
  "g245/5g19/7g21/eg23/cfffff6g11/eg30/cffffcg11/ceffffeg12/cffdfceefffeg12/dffdfffffdfcf",
  "ffffeg33/dfdg15/5fffff5g23/5g26/dffdg295/eg41/efffffffffdg11/bg19/cg156/37f7f7fffff6ff",
  "fffffbg17/bfffef3f7fffffeffffffffbffff7g25/6g21/7g120/eg16/7effefefffeg17/bg11/ag17/ef",
  "6g41/7g240/eg12/af6fffffffffbf7g13/7abfffffff7ffffffffbef7g13/7g402/9ffffffff7g15/3f7f",
  "fffffffdffffffbg31/7f773g17/7g29/6g10/8afffff7g10/47g22/76ffff8g11/7g18/ag147/efff1g11",
  "/eg17/0g17/bfffff1g71/eg41/eff3ff3fffff7fffff2ff7g47/77fdf7fff5f6defffffff5ffffffffdff",
  "5g20/7ff7fffff7f7fffff7f7g39/7"]

/-- Packed bitset 29 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask29 : Nat := sunMask% [
  "g360/cffffceefffefefdfccffffeg12/cffffceefffeg12/dffffffffdfffffffeg33/dfdg15/5fffff5g",
  "23/5g20/5fffffdffdg47/7g128/bg77/9g40/eg15/bg15/bfffdfffffefffdfffffdg27/af8fcfffffffe",
  "g29/7fffff3fbg23/bfffafbfff3fffffffafffefffffffag15/3fbg38/36f6f6f6fff6fffffffbg16/eaf",
  "ffef3f7ffag11/b7fff7ffffff73ffffb3fff6ffffff36g11/7fefefef6f7fffffffff6fffaf3fffffefff",
  "bg11/ef7g29/4fffffafffffffffaf8g21/bf9fffef6ffeg12/7fff4effafefff6g17/bfffff3f7aff2fff",
  "fffffaff2f6fff6f6g18/27g19/7f7g125/7fffffffff5fdfffffffff5ffffffffdffffdg11/7g57/dffff",
  "fff7eg24/7f7ffffffff76fff6eefffff7f7ffffffffe6ffffeff7fffffff6f7fffffefeg21/7fefeg366/",
  "9g24/3f7ffffffffdfffffbbg31/7f773g16/77g29/6g10/8afffff7g10/46g16/afffff76ffff87g10/7g",
  "18/ag147/efff0g11/ag17/1g17/bg31/eg21/afefffeg17/6g25/eg15/eff3g14/bff7ffffffffbg23/ef",
  "ffff7ffffffff77fdf7fff5f6defffffff7ffffffffdff5g14/dff5ff76fffff7f7f6fffff7f7g39/7"]

/-- Packed bitset 30 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask30 : Nat := sunMask% [
  "g365/ceffffefffdffcffffeg12/cffffcfffffeg12/dffffffffdg41/dfdg15/5fffff5g23/5g26/dffdg",
  "417/7fffff3fbg23/bfffbfbfff3g11/efffffffag15/3g40/3ff7f6fffff6g29/efff7ffbg11/bffff7g2",
  "4/3g22/7g133/7fff7effafefffeg17/bfffffbffbffag19/6g18/2g22/7g267/7g13/7fffffffff7g453/",
  "3f7ffffffffdffffffbg31/7f773g16/77g29/eg10/8ag16/4eg16/bfffff7effff8g11/7g18/ag147/eff",
  "f5g11/eg17/5g71/efeg21/eg41/eff3g14/bff7g47/77fdf7fffdf6dg17/dff5g14/dff7ff7ffffff7f7f",
  "7fffff7f7g39/7"]

/-- Packed bitset 31 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask31 : Nat := sunMask% [
  "g365/cfffffffffdg20/cffffcg18/dffffffffdg41/dfdg15/5fffff5g23/5g20/5fffffdffdg176/bg24",
  "0/7fffffffbg23/bfffffffff3g11/efffffffag15/3fbg38/3ff6f6fffff6g33/7ffag11/bffff7g24/7g",
  "32/7fffff3fffffffffbg43/7fffffbfffffffffafbg23/bfffeg21/5fffffffffeg26/effeffffffffeff",
  "ef6fffff6g18/6g22/7g125/7fffffffff7g11/7g117/7f7fffffffff7fff6fffffff7f7fffffffff6g17/",
  "7fffffefeg23/efeg444/73g17/7g29/6g17/7g10/4g17/afffff76fffff7g10/7g18/ag147/efff4g29/5",
  "g71/eg23/6g41/eff7g14/bff7ffffffffbg39/7fff7fffff6g18/dg17/dffffff6fffff7fff6fffff7f7g",
  "39/7"]

/-- Packed bitset 32 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask32 : Nat := sunMask% [
  "g360/cffffcg11/ceffffeg12/cffffceffffeg12/dffffffffdfffffffeg33/dfdg15/5fffff5g23/5g26",
  "/dffdg536/37f7f7fffff6g25/bfffef3f7g14/b7fff7ffffff73fffff3fff6fffffff6g11/7fffffefff7",
  "g15/3g23/7g35/bg11/9g23/9g25/6fffafefff6g17/bfffff3g23/6f6g41/7g240/eg24/7f7fffffffff7",
  "fff7effffff7f7ffffffffe6ffffeff7fffffffef7fffffefeg23/efeg366/9g35/dffffffbg33/773g17/",
  "7g29/6g10/aafffff7g10/6g23/76ffffa7g10/7g18/ag147/efff0g11/ag17/1g17/bg103/eg18/3g17/7",
  "g47/77fdf7fff5f6fefffffff7ffffffffdffdg17/5ff7ffffff7f7f7fffff7f7g39/7"]

/-- Packed bitset 33 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask33 : Nat := sunMask% [
  "g360/cffffcg30/cffffcg18/dffffffffdfffffffeg33/dfdg15/5fffff7g23/5g20/dfffffdffdg47/7g",
  "128/bg77/bg281/bffffffefff6g31/3f7g14/b7fff7ffffff7bffffb3g11/6g11/7fffefef6g11/6fffaf",
  "3fffffffffbg13/7g29/4fffffafffffffffaf8g21/bf9fffef7ffeg16/4fffffffffeg38/effef6fffff6",
  "g19/7g21/7g125/7fffffffff7g11/7g92/eg24/7f7g13/6fffffff7f7ffffffffe6ffffeff7fffffffff7",
  "fffffefeg23/efeg366/9g42/bg33/773g17/7g29/6g17/7g10/6g23/76fffff7g10/7g18/ag147/efff0g",
  "29/1g17/bg103/eg18/7g17/7g48/7fff7fffff6g18/dg30/7fff7fffff7f7g39/7"]

/-- Packed bitset 34 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask34 : Nat := sunMask% [
  "g127/7ffffeefefffff5ffffffffe6f6ffe6f6ffffffffeffefff7f4fffefdg20/effcfffffffff7g13/cf",
  "ffefdffaffff4d3ffff87g11/3fffea3ffff8fffffabfffeabfffef3ffffcfffff8ffff4f3fff6ffffffaf",
  "fff6fffffffbg21/5cffffcffffffcffffceffefeffffffeefeffcffcfdeefffeg12/cefdfffffcfcfefef",
  "effffffcffcfcg21/dfdfffdfdffffffdff5f4dffdf6fff5fffffffeffffffdff5fdfffdfefffffefff5ff",
  "fffdffdffdfefffff6dffffddffdf4g21/dfdfff5f5g131/e9bfffffffffefbfffefbg17/bfffeg12/9g10",
  "/e9bffff9ffffeg30/9ffffeg12/9efffffefffebffbg17/efefffdffffffffbffbg14/bffafcg21/8fcff",
  "fdg128/b3f3f7affff6fff7fff2g10/a2f2f7fbfffeb3fffff3f2ffffffffbffaf6fffffff3fff7bg12/6f",
  "ffefffffffffafefef7f7g127/ef6f4eefff6eaf4fefbf4fcaaf2g11/9ffabf6fefbg17/ef4f6g19/bfff7",
  "g15/5f5g240/effffeffffffe2faffb7f7fffffffff3fbffb7fbf7abfbffe7f6feffffffeefbffaff2f6ff",
  "fff6f7fff7effefeg19/7fefeg126/9fffffbbfbff93fbffd7fdfffffdffb3f3ffd7f7ffdffdffb3fffff7",
  "f1fffffbg11/5fffbffff9ffbfffffffff7g19/5g122/bffffffff3ffffffffb3fffff3f7fff3ffffbbfbf",
  "ffbfbffbbfffffff3g15/7f7f7b3fff7bffbfffffffff3fff7g24/b2f6f6ffffff8afefef2fffcffffffc7",
  "f6f5ffffffaff6fef3f7fffeffffaff6f6ffffff93fff7g13/afffefffffffffefeg131/efff0fdfffffcf",
  "ff4fefffffffff2fffff0g11/7fefffbfffff9g11/dfffffffdg17/eg15/5fdbg11/bffef7fff7fefff6fe",
  "bff2ffbfffffbffbg11/efffffbffbff7f7fff2f6fffff7g17/6g24/d7f9f7cff9f6c6f5fefff5fee6f7ff",
  "dff9ffffffffeff7fff7ffffeffdffdff1f7f7f9f7d7g17/7fff7fffffff7fbfffffdf7"]

/-- Packed bitset 35 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask35 : Nat := sunMask% [
  "g127/7ffffeffeg14/effeffe6f6g11/efffff4g26/eg12/7g27/5fbg17/3fffefbg11/bfffeg23/cfffff",
  "6g11/6g29/5cffffcffffffcffffceffefeg12/cffcffeefffeg12/dffdfffffcfcfffffeffffffcffffcg",
  "21/dfdfffffdfffffffff5f6fffdg13/efffffffff5fffffffeg18/dffdfeg12/dffffcg23/dfffff5g132",
  "/9bg17/bg17/bg34/9g40/eg19/efffffffbg17/efffffdg11/bg19/cg21/8fdg375/ef6effffeeffefeff",
  "fefeaffag11/bfffffefeg21/cf6g41/5g240/eg11/eafag15/bfffffffbffabfbg15/efbffeffffeg11/7",
  "effffeg163/bfbg15/bfbffdg20/5fffffbg11/5fffbffffdg12/7g151/7ffffffffbbfffff3f7fffbg11/",
  "bg13/7g17/7f7f3fff7g13/3g28/b7fffeffffffaafffefefffcffffffc7g23/effffeffffeg25/ag15/eg",
  "131/efff1fffffffcfffeg11/afffff0g11/7fffffbfffffbg55/dbg14/efffffffefffffeg27/efffffbf",
  "ffff7fffff2f6fffff7g48/cffffeeefffffffffeeeffffdg23/eg16/7f7g17/7g11/7fffffffff7"]

/-- Packed bitset 36 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask36 : Nat := sunMask% [
  "g127/7ffffeffeg21/7f7g17/4fffffdg33/7g27/5fffffff7g11/7g21/eg23/4fffff6g11/eg29/5cffff",
  "cffffffcffffceffffeg12/cffffdeefffeg12/dffdfffffdfcfffffeg33/dfdfffffdffffffdff5ffdffd",
  "g23/5fffffdg17/dffdffdg14/dg180/bfffffbg17/bg34/9g281/b7f3f7effff6g18/e7f6f7fbfffef3ff",
  "fffffaffffffffbffbf7fffffff3g17/6g13/afefefff7g129/efeeffff6effefefff6ffbffbg11/9fffff",
  "7g23/4f6g41/5g240/eg11/e2fag17/bfff7fff7abfffff7f7ffffffffeefbffaff3f6fffff6f7fff7ffff",
  "feg21/efeg366/bffffffff7g15/3f7fffbfffffbfffffbg31/7f7f3fff7g13/3g29/6fffeffffffaafffe",
  "f7g10/effff5g19/effffaffff6g25/ag15/eg131/efff0g11/eg11/bfffff4g17/bfffff9g55/dg42/bg8",
  "4/7fdf7cffdf6eefffffff7ffffffffdffdg11/7ffffffffefffffdff7f7fffdf7f7g39/7"]

/-- Packed bitset 37 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask37 : Nat := sunMask% [
  "g127/7ffffeefffffff7ffffffffe6g16/effefff7f4fffeg35/7g13/cffffffffeffff6ffffffdg16/eff",
  "ffffdfffffeffffeg12/cg16/7ffffffeffff6g29/5cffffeffffffcffffceffefeg18/eefffeg12/dffdf",
  "ffffcfcg12/cffffcg21/dfdfffffdfffffffff5f7dffffefff7fffffffefffffffff5fffffdfefffffeff",
  "fffffffdffdffffeg12/dffff4g23/dfffff5g131/edg10/efbfffefbg17/bfffeg12/dg17/dffffeg49/e",
  "fffffeg25/efffffdg31/cg23/cg375/6f6fffffeebf6fefbf6ffabg13/dffabf6fefbg19/5f7g19/bg21/",
  "5g240/eg11/eafffffff7fffffffff7ffffb7ffffabg16/eeffffeg12/7ffffeg404/7ffffffffbbfffff3",
  "f7fff3g11/bffffbbg23/7f7f7f3fff7g13/3g29/efff6ffffffaafffefafffeg23/efffffffeffffeffff",
  "efffffff3g17/ag15/eg131/efff4fffffffcfff6g17/5g11/7g23/dg43/dbg28/eg12/bg89/effffef6g1",
  "0/e6g23/7ffffeg12/7fff7g19/7g11/7fffffffff7"]

/-- Packed bitset 38 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask38 : Nat := sunMask% [
  "g127/7ffffeeg17/7g19/efffff4g29/eg23/cfffefdg122/cffffeffffffcffffceffefeg18/eefffeg15",
  "/dfffffcfcfefffeg33/dfdfffffdfffffffff5f7dffff6g21/5fffffdg17/dffdffffefffff6ffffffdff",
  "ff4g21/dfdfff5f5g131/eg11/efbfffffbg17/bfffeg23/e9bffff9ffffeg30/9g17/bg11/bg20/efefff",
  "dffffffffbg17/bffffcg23/cfffdg134/effff6g19/7f7fffffffef3fffffff6ffffffffbffffefffffff",
  "3ffffbg16/efffffffffefeg135/6f6fffff6fffefefff6g17/dfffff6feg21/4f6g39/5f5g240/eg11/e2",
  "ffffbg12/7g10/abfffff7f6feffffffeeffffaffffefffff6f7fff7fffefeg21/efeg493/efff6ffffffe",
  "afffef3g35/efffffffffefffffff3fff7g29/eg131/efff4g11/efeg15/5g23/dg53/5fdbg29/bg11/bg5",
  "8/eg30/cffff6feg11/7ffffdffdg11/7ffffffffefffffdffffff7fdf7g39/df7"]

/-- Packed bitset 39 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask39 : Nat := sunMask% [
  "g120/effffdf7fff7effffcg13/7ffff77f7f7fffdfdfffdfffff6fff7g22/76fefffffffff7fdf5g12/6e",
  "g124/cffffcffffffeefffeeffefeg12/cffffceefffcg12/eeffffeffcfffefefcg12/eeg15/dfffdfddf",
  "fefddffffedff5f5dffff6fffffeg12/5ff5fcfffffdg12/dfffffdffdfcfffff6ffffff5ffdf4g23/d5ff",
  "5f5g126/8bfffeffffffaffffeffffffbbg17/bg11/eg11/efffedbffff9ffffeeeg22/8ag249/6b3f7f7e",
  "ffff6g18/67f6f7eefffef3f7fffff6ffffffff2ff7f6ffffff73ffff33g11/6fef6f7fff7fffffe2af6f7",
  "ffffffaafef4eafffefffffffbg10/4ffef5g24/6ffff4fafcfcbfffff1afcfcg11/5fffffdfbfdf5fefef",
  "5fffff5f7f6f6f7fff4fffefef7f6g17/dfdf7f7f7g21/4f4g19/7fcf4g15/5f5g125/7fff7f7g15/7g25/",
  "7g47/7fffff7fffff7ffffffeg11/e2ffffbffffff3f6ffbfffff77fff6aafffff7f7ffffffff66ffff27f",
  "7f6fffffef7ffffbefefeg21/efeg391/3fffff3ffff63fff6cbg17/7g11/3fff613ffffdffffefffffff3",
  "fff7fffff7ffffffcbg11/6f7ffffffffaafefff3g10/6ff6g11/7fffff7ff76fffff7fffffff7ff33g10/",
  "effffffafefff7fffffffeg133/efff4fdfffffffffefeg15/4g37/dg21/eg17/4fdg17/efffffffbffffb",
  "bfffffffffc9ag16/defffffffffdfbfffd9g22/efefffdg18/d7fdf7cffff6eefffffff7fff7ffffdffdf",
  "ffffffff7f5fffff7ffefffff57f7f7f6fdf6fffffff6fdg15/efff7ffffff5ffdf7"]

/-- Packed bitset 40 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask40 : Nat := sunMask% [
  "g360/cffffcffffffeefffeeffffeg12/cffffceefffcg21/dfffffffeg33/dfdg15/5ffdg26/5g26/dffd",
  "g14/5ffdg26/7ff7g201/bffff9g281/b7f7f7effff6g29/ef3fffffff7ffffffffbffff7ffffff73ffff3",
  "3g11/6fffeg11/e6ef7f7g39/eg35/cg11/cg23/dg25/6fffefefff6g17/dfdfff7g23/4f6g19/7fffeg15",
  "/7f7g240/eg12/7g11/7f7ffffffff77fff6effffff7f7ffffffffe6ffffeff7fffffffef7fffffefefeg2",
  "1/efeg391/3g11/bffffdbg29/7fff773g17/3g29/6g10/aafffff7g10/6g23/76g16/73g17/ag147/efff",
  "4g11/eg17/4g121/ebg58/eg25/7fdf7cffff6eefffffff7ffffffffdffdg20/efffffdff7f7f7fdf7g36/",
  "7ffff7"]

/-- Packed bitset 41 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask41 : Nat := sunMask% [
  "g360/effffcffffffeffffeg23/ceffffcg21/dg41/dfdg15/5g29/5g29/dg17/dg159/bg71/bffffbg29/",
  "bg257/effff6g24/eefffef3f7fffff7ffffffffbg11/73ffffb3g27/e3bf7f7g13/ag11/bg47/bfcfffff",
  "ffffafcg21/bfdfffefeg247/7g114/eg40/6eefffff7g10/e6ffffeg12/7fffffefefeg21/efeg403/bff",
  "f6ebg34/73g34/eg12/7g17/bg34/76g17/3g165/efff5g29/5g121/eg89/7effff6g42/eg12/7g45/7"]

/-- Packed bitset 42 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask42 : Nat := sunMask% [
  "g120/effffff7fff7effffcg13/7g19/dfffff6g27/7feg152/effffeffffffeefffeeffefeg18/eefffeg",
  "18/effcg41/dfdfffffdfffffefff5f7fffff6fffffeg15/5fdg45/df4g23/dfffdfdg143/efffffffbg17",
  "/bg11/eg17/bfffffffffeg25/eg256/effff6g24/effffef3fffffff6ffffffffeffffefffffff3g21/ef",
  "7fff7fffffefff7f7g11/7feg27/5g29/cfffcfffffffffefcg13/5fffffdfffdfdfefff5fffffff7f7f7f",
  "ffff6fffefef7f6g17/dfff7f7g23/4g25/7g15/5f5g240/eg12/3g27/7ebfffff7g10/eeffffeffffeg13",
  "/efefeg21/efeg495/7ffffffffeafefff3g13/7g11/7fffffffffeg13/7fff3g23/7fffffffeg133/efff",
  "5g11/efeg15/5g77/5fdg17/eg83/eg27/df7effff6feg11/7fffffffdfffffffff7f5ffffffffeg12/7fd",
  "fffffffff6fdg15/efff7fffffffffdf7"]

/-- Packed bitset 43 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask43 : Nat := sunMask% [
  "g360/effffeffffffeffffeg24/effffcg12/effffffffdg20/eg20/dfdg11/efff5f7fffff6g21/5fffff",
  "ffdg39/df5g27/dfdg127/bg23/bg17/bg11/eg11/efffffbfffffffffefeg273/effffffeffff6g24/eef",
  "ffef3fffffff7ffffffffeffffefffffff3g21/7f7g11/bf7f7g11/7feg27/7g29/efffeg11/eg13/7g13/",
  "efef7g245/7fff7f7g108/eg26/eg13/7eefffff7g10/eeffffeffffeg13/efefeg21/efeg495/7g15/bg2",
  "5/7fffffffffeg13/7fff3g10/effffffffefff7g141/efff5g29/5g59/eg17/4fdg25/bfffffbg29/eg11",
  "/bg29/eg27/7effff6g13/7g17/7g10/eg12/6g11/6g21/7g11/7"]

/-- Packed bitset 44 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask44 : Nat := sunMask% [
  "9f89eaff4d44ffffffb723e7f08f60ffffff90014fbaabfab3f7f6b2a3ff9001f09a89c9d021f19f8fc89f",
  "014c98cde9900540f1115390014a900f48g120/8f8fcaf75555fccfcca223e2g12/a005cfaaabfaabffeeb",
  "fa3f2c00944ffffffc401619f1540af8348c021498f016090414280014f8f0f408fd9cac64544a89fcca3f",
  "3e2ffffff999fd9ffffffaeabfaa3ffeba22ff2c001f8ffffffc081f19f11518f0148a223638021608f014",
  "380014ac44f44fff9faf76554faffd8f223f2faaff8f0ff50f0215fffabfafbfffag13/ae9d8f02375ff31",
  "5fff2158ff2353f16150f22f52f1317bf02f73g127/6e7668a8fc8a2a3faf2af62f08f4fa0894fafbbfaab",
  "ffeae6e7f680f1408af9c8ffffff8fc340cfc74c8089498291608f81428083caf08f40afebfaf77777aaef",
  "fea263f2f2ef72feeffea263ffffffffb3f7ffa363f2a2f376faebffe26773ffffffaf637ab3f377g18/a2",
  "ff72af89cfee6f6f9f9fdffb3bfffd9fff880f5f88094fabfbefffffffaa2bfffa2b6fffffffc9896faff9",
  "4f8f094fcccd4fffffff881f6fcc4dcffa0g123/9f99dfd75f55ffffffbb33f7f19ff59f1f5d95195fbbfb",
  "ffb3fff7bf33f79111559b9fddd11175bf3f77ff337f9111f5b3337f91515f91915ff11f55afabebe64747",
  "dfcfcda22be3f0cf61888fc980016fbaabeba3f7f3a22ff39081418a89fbd11171ffffff8f014da01f4180",
  "0149f0114380434f9f1f51bffbeadecdccaf8fc8faabeaff8feffa8fcf8889cfffffffabfffaaaabfa888f",
  "cc8a89c8d889e9cfcdcc9f9fd98989cdccf9c9898ffa888bca888fccefffceeff74dafffc8aff3ffffff68",
  "efff4caff34faffbeaaff7eeaff3fabff359affbc8eff369afffc8aff34faff769fff348affb5abff35baf",
  "ff4c8f89dec645f4888ffce667f6f88ffff11f559c89dfababfea3f7ffffffff8001548b89dcd119758f45",
  "54cf015cc4455582055488a9de80015e8f0f5fdfddffd75d5f999fdffb33ffffbf7f919fff9999ffbfbbff",
  "ffffffbbbfff91115fffffffd755ff9f117fdf555fd3115f91f15f93115f91115f911fdfbfafeacf454489",
  "8fc8efe7e6f98f6fabaf668f034ffbabfaffffe6efe7ff8901408bf9c9e901618f01509f13f9b911418d11",
  "40ffffff8989ca890f408fa9g21/0af60913f71ff21cfbbbbfbbbfffba223f2c4e5448aa9c8c465658f214",
  "0ffffffd46545c4214080214290216a802f428f89fbffffff888fc8bb33f3f08f61800f40ffffffaaabeaa",
  "3f7f3aa33f3ffffff8a8fc8c005758f11428fa9c882495fa22b6280014f8005ca800f40g120/dff9dbdff5",
  "75d9ffd9f3f3f3f1ff71d1ff71fff35ffbfbfbfbfffbf3f3f3d1f159dff9d9ffffffdff555fffbfbd9fbd9",
  "d1f155d1f153dff9dfd1ff51af9dcac7754cadffc8fb37e2f19fe4859f40c7554fafbfeaffffffa33ff2a3",
  "37668f9fc8c115e1af15468f15498f35f18115f0811542899dcaa7ff629f8fdad65546988fd8fffffff0ff",
  "60921f609f114fbaabfaf3f7e2f223f39003449a89d8ff2f679ff160fff148b32363d00140900142d4474e",
  "90ff4fafabeaef6f66aaafeafeefeeffffffa32f72a2237ffaabeaa3f7e2a26bf2a2af62aaabebe2236baf",
  "2362aff3eaa22363a22362aaf362b3337fa23f62"]

/-- Packed bitset 45 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask45 : Nat := sunMask% [
  "9f89caff4544ffffffb323e3f08f60ffffff90014fbaabfab3f7f2b223ff9001f09a89c9d001f19f8fc89f",
  "01489889c9900140f1115390014a900f40g120/8f8fcaf75555fccfcca223e2g12/80014faaabfaabffeab",
  "f23f2800140ffffffc001619f11408f01488001418f016090014280014f8f0f408f99cac64544889fc8a3f",
  "3e2ffffff999fd9ffffffaaabfaa3f7e3a22ff28001f0ffffffc001f19f11518f0148a223638001608f014",
  "380014ac44f44fff9faf76554f8ffd8f223f2f8aff8f0ff50f0215fffabfafbfffag13/aa9d8f02171ff31",
  "5fff2158ff2153f12150f02f52f1317bf02f73g127/6e766888fc8a2a3f2f2af62f08f4f80814fafbbfaa3",
  "ffe2e6e7f680f1408af9c8ffffff8f8140cfc54c8081418091608f814280814af08f40afebfaf77777aaef",
  "faa263f2f2ef72feeffea263ffffffffb3f7ffa363f2a2f372faebffe26373ffffffaf637ab37373g18/a2",
  "ff728f89cfee6f6f9f9fdffb3bfff99fff880f5f88094fabfbefffffffaa2bfffa2b6fffffffc9096f8ff9",
  "4f8f094fcc4d4fffffff881f6fcc4d4ff80g123/9f99dfd75f55ffffffb333f7f19f759f1f5591115fbbfb",
  "ffb3fff7bf33f79111559b9fddd11175bf3f77ff337f9111f5b3337791115f91115ff11f55afabebc64547",
  "dfcfcda223e3f08f61888fc980014fbaabeba3f7f3a22ff39001418a89fbd11171ffffff8f0149801f4180",
  "0141f0114380014b9f1f51bffbeadecdcc8f8fc8faabeaff8feff88fcf8889cfffffffabfffaaaabfa888f",
  "c88a89c8d889e9cfcdcc9f9fd98989c988f9c98989fa8889ca888fc8efffceeff74dafffc8aff3fbffff68",
  "efff4caff34faffbeaaff7eaaff3fabff359affbc8eff369aff348aff34faff369fff348aff35abff35baf",
  "ff488f89dec645f4888ffce667f6f88ffff11f559889dfababfea3f7ffffffff8001548b89dcd111758f01",
  "548f015cc445558001548889de80015e8f0f5fdfdddfd7555f999fdff333ffffbf7f911fff9999ffbfbbff",
  "ffffffbbbfff91115fffffffd5557f9f115fdf555f91115f91f15f91115f91115f911f5fbfafeacf454489",
  "8fc8ef67e6f98f6fab2f628f014ffbabfafff7e6ef67ff8901408bf9c9c901618f01509f11f99911418911",
  "40ffffff8989ca890f408fa9g21/0af60913f51ff214fbbbbfbbbfffba223f2c465448aa9c8c465658f214",
  "0ffffffd4654580214080214290216a802f428f89fbffffff888fc8b333f3f08f61800f40ffffffaaabeaa",
  "3f7f3a233f3ffffff8a8fc8c001718f11428f89c880015fa2236280014f80014a800f40g120/dff9dbd7f5",
  "55d9ffd9f3f3f3f1ff71d1ff51fff15ffbfbfbfbfffbf3f3f3d1f151dbf9d9ffffffdff555fff37bd9f9d9",
  "d1f151d1f153dff9dfd1ff518f9dcac7554489ffc8f337e2f19f60811f40c5554fafbfeaffffffa337f2a3",
  "37628f9fc8c115618f15428f15498f15f18115f0811542899dcaa3ff629f8fdad65546988fd8fffffff0ff",
  "60901f409f114fbaabfab3f7e2f223f39001409a89d8ff2f639ff140fff148b32363900140900142d4454e",
  "90ff4fafabeaef6f66aaafeafeefeeffffffa32f72a2237ffaabeaa3f7e2a223f2a22f62aaabebe22363af",
  "2362aff36aa22363a22362a2f362b3337fa23f62"]

/-- Packed bitset 46 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask46 : Nat := sunMask% [
  "9ff9fffffdg10/3bfffbbg11/b3ffbbbbfffbffffffb3ff99d1g14/bfdfffffffff9ffffffddg17/7g123/",
  "8ffffffffdfffffffffb7g15/afddffabfbffaffffffffbfff9d9g10/7bffbf5dffffdbffdf7fff9ffbfff",
  "bfffffffdffcf5g132/5g16/bg12/1ffffbbg34/71fffff9fffffffffdfbg16/7g135/cfdg10/bbffffb9f",
  "ffafd9ffafbffffbg10/9ff9ff8g11/bfdbffffffffaf9fff8ffbffafffff8ffbffffffffag11/eg35/bff",
  "fffff7g29/7fffbg29/bf99ffefffffffdffffbbbffffffffefffffffddffeg12/bfffffbbbffffffffeff",
  "fffaff9ffff9fffeg11/abg256/afbbg14/abfffffbffff8bg16/effffffbbfff99bbffcffdffffbbg11/9",
  "ffffffff9d9bfffbfbg14/bffbffdffdfffffffffbbbffffbffffb9g22/bbfff8d9fff8f99ffffffffefdd",
  "ffff9fff8f9ffffdfffffbg10/cddg123/8f9bffcfffffcfdfffef7g11/1fff9f9bffafbbg14/cfdfff8f9",
  "fffffffffbf57ffff13ffffffffdf9ffffffbfffffbffdf5g23/3bffffffffbfffffbf9bg16/bfffbd9g11",
  "/57ffbf5bffff57ffff1fffbdg13/3fffdffffffbfffffffffcfffffeffffffbbfffffffffcfdffffffbg1",
  "4/cdddffdff9ffff1bffeffdffff1bffffffffcffbg16/5ffffffdg21/bfffffbfffffffbfffffffffbfff",
  "ffff7fffdfdg17/5g15/dfffffbfbfffff9g26/bbbffffbbfffabbg10/bbbffabfffffbbbg20/affbffffb",
  "bg14/abfbffag253/9dfffff5fffdfffffb7ffffbbfffff9fffffd5ffffbg16/bbfffff9ffffff7ffff77g",
  "15/d9g23/9ffffffdfffddg10/bg17/bfffffbfffffbbbfff9bbffffd9ffffbg12/dg10/bffffbfbffffff",
  "fffdg16/eg23/effffffbffffag11/afffffbg23/ag11/abffffbfffffefffff"]

/-- Packed bitset 47 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask47 : Nat := sunMask% [
  "g240/eg38/dffabfbffbffffffffbfffffdg23/bffdg12/bfffffffdffcg134/5g16/bg12/5ffffbbg34/7",
  "1fffff9g320/bfffffff7g33/bg35/eg31/ddffeg29/efffffeg284/bg14/bffffffbffff9bg23/bbfffdg",
  "13/bbg20/bfbbfffbg36/bfffffbffffb9g22/bbfffcfdffffff9ffffffffefddffffdfffff9g21/cg265/",
  "bfffffffffbfffffffdg17/bg21/bfdbffffdfffffbg18/bg33/bbfffffffffdfdg21/dfdg11/1g11/9fff",
  "ffffffdg48/bfffffbg17/bg53/bfffffffbg26/bfbffffbbfffbbbg10/bbbffbbfffffbfbg28/bg15/bbf",
  "fffbg260/5g10/7g11/9fffffd5ffffbg30/7ffff77g16/dg153/eg23/effffffbffffbg11/eg41/bbffff",
  "bfffffefffff"]

/-- Packed bitset 48 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask48 : Nat := sunMask% [
  "g240/cffffffffdfffffffffbg19/dffabfbffbffffffffbfffbf9g11/bg11/bffdfffffdffbfffbffffff",
  "fdffcg134/5g16/bg12/5ffffbbg34/75g170/dg18/b9fffffdfffbfbffffbg10/dffdg16/dfffffffffbf",
  "dfffdfffffbfffff9g509/abfffffbffff8bg23/bbfffdbbbg10/bbg22/bbfffffbg20/dffdfffffffffbb",
  "fffffbffffb9g22/bbfffdfdffffff9g16/bfffdfdg21/cg125/effbffcfffffefffffeg13/1fffdfdfffa",
  "fbbg14/cfdg17/57ffff57g17/bfffffbffdg25/bfffffffffbfffffffdg17/bfffffbg15/bf7fffff57ff",
  "ff7g18/3g20/dg12/bg10/dg23/dffdfffff9fffffbg20/dffbg45/bg23/bg31/7g21/bg34/bbbffffbbff",
  "fbbbg10/bbbffbbfffffbfbg44/bbffffbg254/dfffff5fffffffffbfffffbbfffff9fffffd5g21/bg13/7",
  "ffff77g16/9g153/eg35/bg11/eg41/bbffffbfffffefffff"]

/-- Packed bitset 49 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask49 : Nat := sunMask% [
  "dff9fffffdg10/3bfffbbg12/7fffffffffbffffffb3ffddd5g14/bg18/ddg189/bffffffffbg20/bfffff",
  "fffbg11/bfffbg145/5g16/bg12/5g40/71g15/dfbg308/bfffffff7g33/bg31/dfffefffffffdg57/efff",
  "ffag23/ag260/bg27/bg23/bbfffddfffffffdffffbg12/dg10/bg27/dffdg10/bbffffbffffbbg22/bbff",
  "fcfffffffb9g22/bffffdfffffbg10/cdg264/bbg34/bffffdg19/bffffdfffffdffffdg13/bfffdffffff",
  "bg22/bbfffffffffdg23/cfddfffff9ffff1g11/9bffffffffcffbg45/bg23/bg11/dfdg17/dg15/dfffff",
  "bfbfffff9g33/bbffffbbg15/bbfffffbfbg20/effbffffbg15/afffffag253/9dfffff5fffdffffff7g11",
  "/9ffffff5g28/9g11/77g15/ddg153/eg35/bg11/eg29/ag11/abffffbfffffefffff"]

/-- Packed bitset 50 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask50 : Nat := sunMask% [
  "g240/eg47/effffffffbfffbfbg23/bg11/bfffbg145/5g29/5g40/7g35/7g135/cfdg10/bbfffff9fffff",
  "ddfffffffffbg16/cg13/dfffffffffefbfffcffbffeg73/7g69/eg12/bbfffffffffeg30/bbfffffffffe",
  "fffffefffffffbg15/ebg275/bfffffbffffdbg23/bbfffdbbbg10/bg12/9ffffffffdf9g27/dffdffffff",
  "fffbbfffffbffffbbg22/bbfffdfbfffcffdg16/bfffdfbg10/bg10/cg125/effbffefffffeg74/7g17/bg",
  "34/bg17/dg17/bfffff9g17/7fffff57ffff5g18/3g44/dfdg21/dfddffdffdffffffffefffffff5ffffff",
  "fffcg19/dg28/bg23/bfffffff7fffffdg39/bfbfffff9g27/bbffffbbfffebbg15/ebfffffbbbg28/bbg1",
  "4/efffffeg253/9dfffff5fffffffffbfffffbbfffff9fffffd5g21/bbfffff9g11/7g17/dg23/9ffffffd",
  "ffffdg10/bg23/bfffffbbbfffbfbfffffbffffbg12/dg10/bg33/eg35/eg11/eg41/ebg10/efffff"]

/-- Packed bitset 51 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask51 : Nat := sunMask% [
  "bfaffag12/b7a7fffe8ffaffffffbbbfffffffffb3f7fef2affffeaffa9f9dfbf6a7fbbf8ffaffffff9fcd",
  "fbfffffff777ffffffffd22ffag120/8f8ffafffd5ffecfceabffeag12/bb9dffefeffeabffeeffaff2dbb",
  "ddfffffffeeaff3ffffffafff6adf3d5bff2dfffa6f6affffefcf8f428fddeaffffffaf9fdeabffeag18/a",
  "eaffeg12/caedfaffffffcaaffbbfbffb8f9ddaafffeffaafeeffefefcbcdfacfcfdefffdfbf7f556ffffd",
  "af7e7f7faaffaf2ff72f3f55fffaffafbfffag14/efdeffffffff35dfffbffbff2753fff556f26ff2f375f",
  "bffff73g127/7f76eca8febbff7fbf2af6af28fefffffffbfbffbfbffeaf6e7f6cffdfa8g11/afc762cfd7",
  "6eaf8d6fff9566afeff283c7eaf28f6ag12/aeeffea6e7fff6ef7ffeeffeb7f7ffffffffbffffff777f6ef",
  "fffeffeffff7f7f3ffffffaffffebff777g19/7fff3afafefeeffefffbffffbbfffffbfffaaafffffffffa",
  "bffeffffffffaaffffbbfffffffffebefffafffefbfbfffefefefffffffaag11/abg250/ef777dfcfffaaf",
  "ffbfbef7f8bfffbfffffffabffbabf7fbfaaff3daadfbfffffffbb7f3ffffff8ff5ffafbf7ffb9f7ffef77",
  "f8fc7ffdfdf73ffffffdefdefaf8febfaafeffffffffa8feg13/bbfffbfabffbdfffdfcfcddg13/9f9fdb8",
  "f8dcffefddfabeffb8bcffbcfcfeg121/effdffefffffafefffefe7g10/5fffbfddffafeg15/efedffafcf",
  "ffffffffef45ffef75g10/5dffafefffbf55ffffdfffffdffff7fffffbbffffbb7ffffffffbf9fffbb9fff",
  "bfbg11/bffffbbg10/7f7ffbf1f7fff575ffff75fffffdfbf777fbf57fffbffdfbfafefffffff8b8fceefe",
  "7e6fbaf6fbbff66dfd7dffbaffeffffeeffffffdbadce8ffddfeba7f7af25579f17ffbf1547ff1546g13/b",
  "af4e9fadg21/aaffag13/bbffbbbfffbf667f6ceedfe9fbdffc6e7f7bf2dfaffffffdf65f7f665f6a2e7f2",
  "9b65faf22ff2g18/bbb7fbf2afeff23f66ffffffaaafefa3f7fbff37f3g12/e2a7f7ff3f63afbfeaff7fff",
  "f22f66aaefffa367eae66f66g124/dfffff77fffffff7fff7f7ff7ff7ff77ffff5g14/7fff7ffffdfffffd",
  "g11/d7g10/dff7ff57f7ff77g12/bf9deadff5cfbfffcafbb7faf3bfff979f6fdfd55fbfffeafffffff33f",
  "fbfbbffe9f9ffad3f7ffff154fff154f9f35fbf31ffeb3f76abbffeaf7ff6eff9fdbf6f5fefb9fdbg25/ab",
  "ffbf3f7efff2ffbfbbfffff9ddfffaffffff76ffff77afffffffa2ffef6776ef747eef6ff4fafafeafffff",
  "fafffeafeefeeffffffa3ef72ffbfffffaffba3ffeaf2eff6eaafeabfbffbf3bffbafafe2afffeaffaff3f",
  "2af77aafff2ffffffe2ff63"]

/-- Packed bitset 52 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask52 : Nat := sunMask% [
  "g240/8ffffffffdg26/bf9dffefffffbfffffffbffffbbdg10/bg15/df7fffff3g15/cfdg132/5g16/bg12",
  "/5ffffbg35/75g170/dg18/b9fffffffffbfbffffbg10/dffdff9g13/dfffffdfffbfdg15/dg30/efffffe",
  "g461/effffdfffffeafffffbffff8bg11/eg11/abfffdbbdg10/bg23/bfffffffff8g17/defdfffffffffb",
  "bg10/b9g22/abfffdfffffcfddg16/bfff9fdffffeg16/cfdg123/effdffefffffeg19/dfffbfddffag23/",
  "bfdg11/55ffff75g23/dffffdg22/bbfffffffffbfffffbf9g17/bffffbbg15/bf7fffff5g21/bff7g20/d",
  "g12/bffffbbffffdff7g26/9ffdfffff7ffbff7fffff7g32/dffdg21/ag22/bbfffffeffffdefdg14/bffd",
  "ffffffffdffffffeg10/9ffdg26/bbbffffbbffffbbg10/bbfffbbf7ffff37g17/7ffff7g11/7g15/bg253",
  "/bdfffff5g22/9fffffd5g22/bfffffdffffff7ffff55g16/1g23/bffffef7g33/efffffff7ffff3fffffb",
  "fffffbfffffbg22/e3g21/ag11/eg25/bfffffbfffbg11/efbfffbfbfffffffffbg18/ebg15/eeffff"]

/-- Packed bitset 53 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask53 : Nat := sunMask% [
  "g489/5g11/7ffffbg12/5ffffbg41/bg23/75g140/db9g10/bbffffbbfffffffffbfbffffbg16/9g13/dff",
  "fdfdg21/dfffffffdg15/aeffffaefffffefffffeg52/ag402/effffdfffffeafffffbffffabg16/abffff",
  "fag41/bg262/effdffffffffaffffffff7g14/bfddffag17/effdffbfdg11/5fffeg25/55g128/bg11/9bg",
  "16/bbffffdff7g26/9ffdfffff7ffbfffff9g14/7g20/9g47/bffffff7f7ffcffdff9g11/bg18/7f7fffff",
  "fffdffdg26/bbbffff3bffff33g10/bbfffb3f7ffff37g22/7fffbfbg10/33g10/37g251/bdfffff5g10/b",
  "7g10/bfffffd5g16/3fffffbg17/dg17/3g23/bffff7f7fffbbg28/afffff7f7g16/bfffffbg22/a3g10/7",
  "7fffffffffefbfffffffffeffffffeg18/bfffffbfffeffffff6ffffefbfffffbg15/eg12/7bg16/effff"]

/-- Packed bitset 54 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask54 : Nat := sunMask% [
  "g240/eg18/bg28/eg12/bg41/ag145/5g15/afffffefffffff5g40/7g22/bg148/cfdg10/abffffag17/bf",
  "ffffeffffcffdffcg13/dfffffdfffefbdg14/cffffffeg23/efffffefffffeg24/7g63/efbfffeeg11/bb",
  "fffffbffffabg22/bbffffbbfffffffffefffffefffffffbg16/ag263/eg11/afffffbffffcbg16/efffff",
  "fabfffdbbdg10/bfffffffffdffdfffffffffbbffffeg23/effffffdffffbbg28/bfffffabfffdfffffcfd",
  "dg14/df9fffcf9dfffffffffbg12/dg126/dffefffffeg19/dffffffdg28/dg11/dg35/dg83/7fffff57ff",
  "fff7g17/7g20/cg23/dg29/cffdffffffffefffffdf57ffffd5g51/bg23/bfffffef7ffdffdffffffffdg1",
  "7/dff5fffefffffaffffdffdg27/bbffffabffffabg15/ebffffffbg17/bg11/bg16/affffeg253/9dffdf",
  "f5fffffffffbfffffbbfffdf9fffdff5g16/bffffbbfffdf9g53/9ffffef5g39/bf7ffff3ffffbffffff9d",
  "g27/abffffeg11/eg16/effffffeg28/eg11/ebg35/afffffag11/effff"]

/-- Packed bitset 55 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask55 : Nat := sunMask% [
  "ffaffag43/bf7fffaffffffafffdf9dfbffa7fbg12/dfcdfbg19/a2ffag363/dfffff5fffffffeffeff7fa",
  "affefffffffff5g13/eg14/eg11/bg11/eff7fffdfeg17/7g132/ca9ffbfffffbfaaffbfag17/bfffbfeef",
  "ffcffdffcg11/efcffbffdfffefcdffffbdffffffffcffffffaaffbg13/efffefeeffffeeffffeeffefff7",
  "g16/77f6eg14/7f3ffffffeffffefff7f7g391/ef7ffdffffffafffbffffffebg23/efff3dbfdfffffffff",
  "bf7f3ffffffcff5fffffffffbg265/dffffffffefffffffeg18/dg28/cg11/cfffeg14/dg286/affag23/b",
  "fe67f6cffdffffffffceefffff2ffaffffffdff5f7fefdfeffffffdfe5fag25/bbffbfaaffffabffeg12/e",
  "bfffbfffffbg12/eaafffffbffbefbffafffffffaaffeffffffefeffag248/bffadff5g10/bffaffffffff",
  "bfffdff5g16/7ffbffbg17/dfffff37ffdffffbfffffeg11/afffffeffbffffef5fffbbg34/bf7g16/9dg2",
  "7/aag11/c7ffffffffefeffaffffffeffffffeeffeffffffebeff6g12/ebfffffafff6g11/bffffffefeff",
  "aeffffeffeff3fbg17/afff3"]

/-- Packed bitset 56 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask56 : Nat := sunMask% [
  "ffb9fbg14/7ffff9bg11/b1fffffffffbffffffb3fffb51f9g27/dfdffffffffddfffffdg145/efffffeg2",
  "5/bfffefffbfafbfbg23/bfafffffffffbfefffbfbg11/ag125/efff5f5fffffcffeffaffeffffdfff4fff",
  "5g13/ag15/df9ffffffff7fffffeffaff7ff7fdefffffeffafffffffd7ff3g134/cg10/bag12/9ffffffff",
  "fbg30/dfffffcfffffa9ffff9fffff8g10/bag22/b6ffffbefffffeg23/effbg13/b6ffbffffffff6fffff",
  "fff7g23/3ffdg11/dfffff3ffffdbffff92g28/b3g10/dg12/0fffffeg10/bg12/3g134/5g45/3fffffbff",
  "fffffdf9fffffffff7fff3fffff9f5fffbfffffdfffffffff9fff5g14/dffdfbfffbf9fffff9fffdfff9g1",
  "5/bbffbf9bbfbfff9fbfbbffbfffffffffdfffffffffd9g32/effeffffbbfffffaffffbbg16/bfffbfbbff",
  "affaffcfff9fdg14/bffbffa9fffdfbfdfbbffafffffff9eg126/bg10/eg24/bg28/eg11/effffff7g10/e",
  "ffffffbg10/eg23/3g10/dffffffbbg16/bffffd1g17/3fffff57ffff53fffdfbg11/3fffdffffffbffaff",
  "fffffdeffeffeff6fbag11/bg14/6fffffffd45f6fff9fbfdg12/13fbff55f7ff9bfeg13/90ffag25/9bg2",
  "2/bfffbfff7fefdfdfcfffffffdfffdff3ff4ffffffff75f5fdfffefbbbfffff1fag25/bbffff9affff9af",
  "feg13/bfffffbbbg15/98ffffffffeffa9feffc9ffffbfffffcffffffffef99g245/9dfbfff5fffdfffdfb",
  "7ff3f9bffffdbff5fff5g21/bfff7ff9ffff9fffbff3fffffbg10/ddffdffdffffffffbfffff3ff9ffffff",
  "dffffdg10/dg23/bfffffbabfff9cbffffebg17/dfffffffffd8ffffbabfffffffff9fffffffffag17/eg1",
  "1/6g17/3fffffafffffafffffbg11/afffffafffff7g11/ag11/3"]

/-- Packed bitset 57 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask57 : Nat := sunMask% [
  "ffb9g16/7ffff9bg12/7fffffffffbffffffb3fffbf3g233/bfffbfbg35/bg149/5g16/effffdfffffff5g",
  "40/7g16/defffffeg280/beg29/eg16/bg48/dg11/dfffffbffffdbfffffeg28/bbg29/eg10/bg275/bfff",
  "ffdfffff9g23/bbffff9bbfffff9fffbbg12/dfffffffffd9g40/bbfffffaffffbbg22/bbfffffaffffff9",
  "g22/effffdfbfffbg11/dg264/bg10/dg24/bffffdg30/dffffdg13/bfffdffffffbg17/effffbag35/cdf",
  "ffff9g17/bg11/bg45/9g23/bg11/dfdfffffffffdg23/dfffffbfbfffffdg27/bfffff9affff9ag16/bff",
  "fffbfbg15/9cg12/9ffffcg11/eg257/9dfffff5fffdfffffb7ffff9bffffdbffffff5g21/bffffff9ffff",
  "9ffffff7g16/ddg23/9ffffffdffffdg41/abfffffbffffebg17/dg10/afffffebg134/"]

/-- Packed bitset 58 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask58 : Nat := sunMask% [
  "ffbffbg14/7g17/b5fffffffffbffffffb7fffffffbg27/dg163/efffffeg29/efffffafbg27/ag11/efff",
  "ffbg11/bg125/efff5fffffffefffffbffeffffffff6fff5g40/7ffffffffbfffffffdffffffeffag11/3g",
  "134/dg10/bag12/dfffffffffbg30/dfffffdfffffadffffbfffffeg10/bag22/bffffffefffffeg23/eff",
  "bg13/bfffbffffffff7g32/3g20/bfffffbffffbag28/bbg23/bfffffeg10/bg12/bg262/bfffbfffffff9",
  "g23/bbffbf9bffbfffffffbbffbfffffffffdfffffffffdbg40/bbfffffaffffbbg22/bbffbffbffffffdg",
  "16/bffbffedfffdfffffbfffbfffffffdeg191/eg11/effffff7g10/eg17/eg23/7g40/ddg17/7fffff57f",
  "fff57g17/7fffdfffffffffeg11/effeff6ffeg26/6g15/dfffdg12/57g28/5g28/bg23/bfffbfffffefdf",
  "dfefffffffdfffffffff6fffffffffdfffdfffefbfffffffdfag25/bbffffbaffffbbffeg13/bfffffbbg1",
  "6/bag11/bffeffeg11/effffffffeg248/9dfbfff5fffdfffffb7ffbfbbffffdbffffff5g21/bffffff9g1",
  "1/bg16/dg15/bffffffff9ffffffdffffdg34/bffffffaffff9ffffffeg29/afffffeg10/dfffffffffag2",
  "9/6g17/3fffffeg11/bg11/bfffffag17/ag11/3"]

/-- Packed bitset 59 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask59 : Nat := sunMask% [
  "fffbg35/7g16/b3ffff7bg225/bfffffffbfffbfbg35/bg149/5g16/eg12/5g29/dg10/7g16/defffffeg1",
  "49/cg10/bag12/dfffffffffbg30/dg11/abg10/bg34/beffffbg47/bg66/bfffffbfffffeg29/bg29/eg2",
  "04/3fffffbg23/7fffffbfffffbg39/bfffffdfffff9fffffffdg15/bbffff9bbfffff9fffbbg22/dbg35/",
  "efffffbfffffaffffbbg22/bbfffffaffffffdg27/dfbfffbbg275/7g10/dg48/7ffffff7ffffdg18/7g28",
  "/effffbag42/bg17/7g11/bg45/9g23/bg11/dfdfffffffffdg23/dfffffbfbfffffdg27/bfffff9affff9",
  "ag16/bfffffbfbg15/98g17/cg11/eg258/dfffff5fffdfffffb7ffff9bffffdbffffff5g21/bffffff9ff",
  "ff9g23/dg262/"]

/-- Packed bitset 60 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask60 : Nat := sunMask% [
  "fffffbg14/7g18/7g16/b7ffff7g30/dg17/dg145/eg31/bfffefffffafbg27/eg11/efffffbg11/bg125/",
  "efff5fffffffeffefffffeffffffff6fff5g40/7g11/7ff7g19/dfff7g134/dg10/bag12/dfffffffffbg3",
  "0/dg11/adffffbfffffbg11/ag22/b6ffffbffffffeg23/eg16/beffbg17/7g44/bfffffbffffbg29/bbg2",
  "9/eg10/bg12/bg180/7g15/dg13/7fffffdf7g19/dg144/bfffffag28/bbffbfffffffffdg27/dfffffbbf",
  "fbfffffff9eg263/7g59/7ffffff7ffff57g17/7fffdfffffffffeg14/efffffeg26/6g33/7g28/7g28/bb",
  "g22/bfffbfffffefdfdfffffffffdffffff3ffeffffffff7ffffdfffefbbffffffdfeg25/bfffffbaffff9",
  "ag16/bffffffbg16/98g17/cdffffbfffffeffffffffef99g246/dfbfff5fffdfffffb7ffffbbfffffbfff",
  "fff5g21/bffffff9g11/bg16/dg15/bfffffbg125/bg29/7g17/3fffffbg11/bg11/bg11/7g11/bg11/3"]

/-- Packed bitset 61 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask61 : Nat := sunMask% [
  "ffbffag14/7g18/7fffffffffbf7fefab7ffffbffffa9df9ffbff9g13/efdf9fffffffb55fbffd5fffa1ff",
  "8g125/bg11/efafffag25/bfffefffffafbg11/eg15/afffffbg11/ag11/ag125/afff5fffbfffaff6ffbf",
  "aeffffffff4fff5g13/ag13/aeff9faeffdg11/bffeff3fbfdfcfb7ffbfffffffafff3g127/efffffb9ff9",
  "fbfffbfaaffffag17/bfffbfeeffffffdfffag12/cff9fffffffeadfffabffdffcdfbfffffbfaaff9g19/a",
  "6ff3fafffffeeffffff7g11/7fffb67fbfbfffffafffffbeff3ffffffff77fffff7f7g19/bfff3ff8ffffe",
  "ffffff9ffffbbfffffbffffaag28/bbg23/bffffeeg10/affffffdfffffbg126/dg31/dfffdg13/7fff7f7",
  "g17/dfffff7fff7fffff5f5fffffffff5g13/dg134/dff9fbbffbffag22/bfffbfbaffbffffffffcdg16/b",
  "ffbffcdfffffdfdfbcffbffeffffbcg245/ddg16/7g18/dg22/dg17/7fffff77fffff5fffffdffff55ffff",
  "f7ffffdg17/dffffffff7g11/7g17/7g15/dfffffff7fffff7ff77ffffd5f7fffdg10/ddffff7g29/ag26/",
  "bfe67f6ffedfffffffffeeffdff2ff0ffffffffe5f5fefdfefeedffffe5fag23/efbbffffaaffffaaffcg1",
  "3/bffffffbg16/aaffdffffffffbffefecdfffaaffefacdffffedfefb9g245/9dfafff5fffffffcff3ffaf",
  "fbfffffbffffff5g16/3ffbffbfffff9ff9ffffffffbfffff37g13/cffdffafffffbfffffeff8ffffef5ff",
  "ff9g17/3g16/bf7ffff27fffbcffffaadg17/7fffffffffaaffffe55ffffc7fffefffffffffag13/efffef",
  "ffffffbfff6g13/bfff3fafff2fffffffbfffbfafffffffffafffffafefff3fafffffefff2fffffffafff3"]

/-- Packed bitset 62 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask62 : Nat := sunMask% [
  "ffbffbg43/bf7fffbbfffffbg30/dg163/efeg29/bfffefffffafbg11/eg15/eg17/bg11/ag125/efff5ff",
  "fffffeffeffffaeffffffff6fff5g13/eg14/eg26/7fbfffefbg15/7g127/effffffdg10/aaffffeg17/bf",
  "ffffeeg23/cg11/adfffabfffffeg10/aag22/eeffffefffffeeg23/7ffbg17/bg17/7g23/3fffffffeg11",
  "/bbfffffbffffaag28/bbg29/eg10/ag12/bg180/7f7g27/7fffffdf7g163/bbfffffag22/bfffbfbbffbf",
  "fffffffcdg22/cdfffffffffbeffbffffffffcg305/dg17/7fffff77fffff7g17/7g61/7g15/dg13/7ff77",
  "ffffd5f7g77/bfef7f6fffdfffffffffefffffffffafffffffff5f7fefffefefffffff5fag25/bbffffaaf",
  "fffabffeg13/bffffffbg16/aag14/effeffffbbg14/eg248/9dfbfff5g16/bfffffbffffff5g16/bffbff",
  "bfffff9ffbffffffffbg32/bffffffff9ffffff5ffffdg34/bf7ffff2ffffbcffffffdg27/aaffffeg11/e",
  "fffffffffag29/6g13/bfff3fffff6g11/bfefffffffffafffffefffff7fafffffefffafffffffefff3"]

/-- Packed bitset 63 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask63 : Nat := sunMask% [
  "ffbffag45/7g10/bfffff9dfbffbffbg15/dfbffffffff55ffffd5ffff3g368/efff5fffffffeffefffffe",
  "ffffffff6fff5g13/eg14/eg23/eff7fffdfeg17/7g134/9ffbfffffbffag29/eg23/cffbffffffffaffff",
  "fbfffffcffbfffffbffaffbg57/7g19/3g15/7f7g303/dg13/7g33/7fffff5f7fffffffff5g496/dg59/dg",
  "17/7fffff77fffff7g10/57fffff7g154/ag29/67f6fffdg10/efffff2ffeffffffffe5f7fffdfeffeffff",
  "fe5feg368/bffafff5g10/bffaffbfffffbffffff5g16/7ffbffbfffff9ffbffffffffbfffff37g13/effd",
  "ffafffffbfffffeff9ffffff7ffffbg17/3g18/7ffff7g11/bdg28/afffff55ffffc7g13/ag17/eg11/6g2",
  "3/7g11/bg11/afffffefffff3g11/2g11/3"]

/-- Packed bitset 64 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask64 : Nat := sunMask% [
  "fffffbg14/7g18/7g11/7fffff7ffffbg30/dg10/ddfffffdg145/eg35/efffffeg47/bg11/bg125/efff5",
  "fffffffeffffffffeffffffff6fff5g13/eg41/7g23/7g134/dg11/ag29/eg23/cg11/adffffbfffffcg11",
  "/ag23/7g11/eg23/effbg14/effbffffffff7ffffffff7g317/7fff7g29/7fffff5f7fffffffffdg514/7g",
  "41/dg17/7fffff77fffff7g17/7g154/bg30/7fefffdg19/6fffffffff7f7g15/5feg26/bfffffafffffaf",
  "feg38/ag14/effcdffffbfffffeffffffffeff9g246/dfbfff5g16/bfffffbffffff5g19/bffbfffff9ffb",
  "ffffffffbg23/dffffffffbg20/dg47/cfffffeg29/bg26/bg29/6g17/3fffffag11/bg11/afffffefffff",
  "7g11/ag11/3"]

/-- Packed bitset 65 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask65 : Nat := sunMask% [
  "fffffag45/7g10/bg11/bg20/bffffffff55fbffdfffff1g218/bg11/bg11/bg125/efff5fffffffefffff",
  "fffeffffffff6fff5g13/eg14/effdffeg17/eff7g158/9g11/ag29/eg23/cg11/afffffbfffffcg11/ag6",
  "2/bg17/3g17/7g267/dg35/dg13/7fff7f7g27/7fffff5f5fffffffff5g13/dg519/dg22/dg17/7fffff77",
  "fffff5g172/bg29/77f6fffdg19/4fffffffff5f5g17/eg371/bfff5g16/bfffffbffffff5g16/7ffbffbf",
  "ffff9ff9ffffffffbg20/dffdffbfffffbg15/7ffff9g17/3g18/7ffff77g10/adg28/bfffff77ffffcg14",
  "/ag29/6g17/3fffff3g11/bg11/afffffefffff3g11/2g11/3"]

/-- Packed bitset 66 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask66 : Nat := sunMask% [
  "f0f9afff438464fdceeeefef2f6fag18/13151ba2263aeeefff8a8cf806a498028f18130418028418fffff",
  "f175519135599f204186fff92f2fc10ea9f9aefaefafeafba622f32f31511fb9dbb620410e2663fff9fbff",
  "bfdfb62a632620f10720414fffffff66cf46e44146b4490f20450g120/0f4f92ffffff020f10aaaebaf2e6",
  "f2222f32ffffffeeccfcffffffa22f32cacdffaaccfc02a530020f108a8e9802f410f2263a82f6510355d0",
  "f284144f1fb6d3f515520f16faafbefaa7367a2f3fd3351def8dbcca9d9cf22f36ffffffca8ffc62a736da",
  "8f9f4205f4428514f26514f245fc4345b4fa95144f4fdffffc5f474fdfefeefff7e67f676f7ff755dfcfcc",
  "ff47645ff7667fefefffcfccfff7f67f474f5f47545f47c45fffeeff676e7ffffffff7555fffffff8afcd8",
  "ca8fd8afaebafaaebaaaafbafb9f99bfbfbb8a8f9aaaeebaca8dbf8a8ef9cefcdc8a8f9c8a8c98aa8c9ffa",
  "acbf8acc988bec98fa8c980f0f9ff6f414860f94aeaefaf6af72262f72979515ffffff061c10a62672cf8d",
  "bf8fccf817bd1106ff1f070410068410ff241fcecc98ffdf98f6049fff2f9ffafc1ffb3f1ffaaebffbbf3f",
  "fa2f3ffb7d1ffafcfffe6c5ffa2e3ffabdbffaacfffeec5ffa3f1fff2c1ffaae5ffafc1ffa6d9ffb6c9ffa",
  "2f3fffffb222f632afff32fffffffeaebffa2f32b73733afaeba223f32a22632eaafffaaaefa22ae32223f",
  "3233663f62aff2f66f766276322766b2f33733ffffde66f6f646fff6fefefef7f7f766ff76d7f755effcfc",
  "46f454g12/eefffe46f45446ff7446f45fc6f454f7f555c7f454d7f5f5f6f4d42ffff236f6724f5f54eabe",
  "faf2b672223ff29315f19b9df9021450e23672cafdffffffff02b450f2ff5082155022b67af33450135551",
  "4756d4f21551g120/7ffff622f61022ff50eafebffaf632f6ff76bbff99effefcaffe98g12/aafef833f73",
  "1affff0ffffff22ff94f2f61033f71363f692faf61f0f4f9302f490226f32aeeebafaeebaf77f339bdd118",
  "aceb8064412a2e6f2cacdff8acff802fc11f64f540264100fc414f274100a4f144744d4ffffff4f5ff656f",
  "654f67f54eefefff6f676ffffffd75f55eedcfc465454e67f76cedffffedcfc46f4564f5f54cefcdc46f45",
  "5fffcdc4654f44754d4fedfdcg120/0f0f9206f410ffffffaeaefaf6a6b2ffffffff1711dedcb80604f0a6",
  "6632ce9dff8efcfa06a410062f100605104fc454f634102667b30744f8f62f32g12/666f76baaefaf2a637",
  "2a3f36931511ca8cbf0324f0ffffffcaefbf8a8ff802a410131f11020498f2c410f224108acc980344f2f6",
  "4454ffffff0af530ffffffaaaefaf2af323f3f33df55558a8cb8031610ffffffeabfbffe8cfa02f410f20f",
  "10f20490068411fa2c12036418134490f60514g120/af2ffa0ff4580f0f5fffaefaffa6ffaf2f7fdf15598",
  "f8cf8ffffffaf267befafffffffff4fe4dc0fcfd84f04598f8f58ff2458ffcc580f5cd8fff45c8f8fdb8af",
  "cf9bfbffbfffffffaaefbaabffbdfdddd8a8cf98a9cdfaffefbcefdffca8cf9ffffff8a8fdg14/aacd9ced",
  "cdf8bcdd9ffffff8f8f9a0af6120fff12faaefeffffffa22f329f9d9b8aacfa02041fa2263feaafbf9b9df",
  "b02ac320f0f12820496f28412f33d13026612fffffff20c13"]

/-- Packed bitset 67 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask67 : Nat := sunMask% [
  "f0f9afff418464f5ceeeefef2f6fag18/13151ba2263aeeefff8a8cf802a418020f18130418028418fffff",
  "f135519135599f204186fff92f2f410ea9f9aefaefafaafba622f32f31511fb9dbb620410e2263fff9dbff",
  "bfdfb62a632620f10720410fffffff664f4624410634490f20410g120/0f0f92ffffff020f10aaaebaf2a6",
  "f2222f32ffffffceccfcffffffa22f32ca8dbf8a8cf802a510020f108a8c9802f410f2263202f411035590",
  "f204104f1f9653f515520f16faafbef2a736722f3fd31515cf8dbcca9d9cf22f36ffffffca8dfc62a736da",
  "8f9f4205f4428514f22514f245f44345b4f215144f4fdffff45f474f5fefeefff7e67f676f7fd7555fcfcc",
  "ff47445ff7667fefefffcfccfff7f67f474f5f47545f47c45fffecdf67667ffffffff7555fffffff8afc98",
  "8a8f98afaebafaaebaaaafbafb9f99bfbfbb8a8f9aaaaebaca8dbf8a8cf9cefcdc8a8f988a8c988a8c9ffa",
  "ac9f8acc988bcc98fa8c980f0f9ff6f410060f10aeaebaf6af32262f32971511ffffff061410a62632cf8d",
  "bf8f8cf817b51106ff1f070410068410ff241f8ecc98ffdf98f6041fff2f9ffafc1ffb3f1ffaaebffbbf3f",
  "fa2f3ffb3d1ffabcfffe6c5ffa2e3ffabdbffaacfffeec5ffa3f1fff2c1ffaac1ffafc1ffa6d1ffb6c9ffa",
  "2d3fffffb222f6322fff32fffffffaaebff22f32b33733afaeba223f32a22632eaafbfaaaefa22a632223f",
  "3233263f22a7f2f66f762276322366b2f33733ffffde66f6f646fff6fefefef7f77766ff76d7f555cffcfc",
  "46f454g12/eefffe46f45446ff5446f45f46f454f7f55547f45457f5f5f6f4542ffff232f6724f5f54aabe",
  "faf2b672223ff29315f19b9df9021450a23672cafdffffffff02b450f2ff5002155022b672f33450135551",
  "4754d4f21551g120/7ffff622f61022ff10aafebff2f632f6ff76bbff99effefcaffe98g12/aafef833f71",
  "12ffff0ffffff22ff10f2f61033f71323f692f2f61f0f4f9302f410226f32aaeebafaeebaf37f339355118",
  "accb8024412a266f2cacdff8acff802f411f64f540244100fc410f27410024f104744d4ffffff4f5fd656f",
  "454f65f54eefefff6f676ffffffd75f55cedcfc465454e67f76cedffffedcfc46f4564f5f54cedcdc46f45",
  "5fffcdc4654f44754d4fedfdcg120/0f0f9206f410ffffffaeaefaf6a632ffffffff15119e9cb80604f0a6",
  "2632ce9dbf8efcfa06a410060f100605104fc454f634102667330744f0f62f32g12/666f76baaefaf2a633",
  "223f329315118a8cbf0304f0ffffffca8dbf8a8ff802a410131f11020410f28410f224108acc980344f2f6",
  "4454ffffff02f510ffffffaaaebaf2af323f3f33df55558a8cb8031410ffffffeabfbffa8cfa02f410f20f",
  "10f20410028411f22412034410134490f20510g120/2f2ffa0ff4580f0f5fffaefaffa6ff2f2f7f9f15598",
  "f8cf8ffffffaf267befafffffffff4fe45c0f0f580f04590f8f58ff2458ff44580f54d8fff45c8f8fdb8af",
  "cf9bfbffbfffffffaaefbaabffbdfdddd8a8cf98a9cdfaffefbcefdff8a8cf9ffffff8a8fdg14/aacd9ced",
  "cdf8bcdd9ffffff8f8f9a02f4120fff12faaebaffffff222f329f9d9b8a8cfa02041fa2263fca8fbf9b9df",
  "b02a4120f0f12020412f28412f33513024412fffffff20413"]

/-- Packed bitset 68 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask68 : Nat := sunMask% [
  "afaffag12/efeffef6f7fag18/b3b7fbf6f7feeeefff9f9df9e6a5f98f8ff89f95f98a8dfbfffffff7d5f9",
  "93ddfbfea7f8efff9af7fd77ee9f9fefbffafeffbae2bf32fffffffb9dbbe7b73af2f77fffbfbg13/efbf1",
  "aff9514fffffff6fdf4fed514ebddfafad558g120/8fffbaffffff8f9f9caaffbag18/eeedfeg12/caedff",
  "ffcdfccaadb99b9f998f9f98aafffbfaafbefffffd8bddfaffcf9ccffffef7f557d6ff96feafbffea7b6fe",
  "af3ff7f53fefadfeefbffef6aff6ffffffcfeffceeafbfdfbf9fcfbff4cead9ffff514f6e5fcc7fdfffff5",
  "14dfffdfffff5fdfdfdg11/7fffffffffdfdfdfdfffffff7fffff7fffffffdfdg15/dfdf5fdfdfdg11/7ff",
  "fffffffdf7g12/eca8fdbffeffafaafbafaafbfffffffbfbfbbabafbafeeffecaafbf8f9ffbffffff8bcf9",
  "f8fdfdaaa8ffffaafbfffcffacfeffefa8fbag18/afeffeffef76efef769fb5ffffffffeffffefff776cff",
  "dbfffeff8dfbdb19fff1fafbff89fbd9dffaddg12/afffd9g133/afffb2g13/aefb2b7f7bfafffbaf7ff7f",
  "f3f773eeefffafeffee2eff3f3ffb3bff77feaeffbf6ef76f2f732g18/eefff6fefff6fefffefffff7efff",
  "fedfffffeffdfeeffffeg17/efefdf5efff7fffff7ffefdddfffd55fffd5fdffdfffeffd4fffffffef7f7f",
  "ffff5fafffbfbf7fffafffbfbfffffbfdfbfbf7fbfafff3g13/ef5f5fffff7fff7f5fafffbfbf5fdg13/bf",
  "5f1g125/effffffaafffaeaffbffaffbafffffebbffbfeffffeeffffeg12/affffaffffffaffffeffffffa",
  "afffffefffefbffbbebfffbfaffbfefffdbffffffe2efffafeffefffffff7fff3bfdddfaaefffa7e7fafff",
  "fffeaedffafcffaf2fdf3f7cfd7efffd6bffddff2f5fffaffdeefcdfeg246/bfaff2eefffeg13/eaffag12",
  "/defdfabfaffaf6e7f6cebdff8ffffaffffff87aff8ffffffdffdfdfffffff6e7f39fedfafeaff2g18/bab",
  "ffaf2a7b7fabf76ffffffeaafbfa3a7fbg18/e3a7f3f3bf73afbfbaffffbbf2a776faffbfa3effafeeffef",
  "fffffeef7f6fffffffbbffbf2aff2bfbf33fff75feaafbfe7f77effffffeabfbfff8ffaffffbff38f12fff",
  "7f8afaf99faaf9ff7e75cbbcffag126/afaffacff55f8f8fdfffaffaffe7ffffaf7fdf955fdfddfbffffff",
  "ffbf7befafffffffffcfe5fdffcfdfff955f8f8ff9ffeffeffcd58fffffffff57c9fffdbdefdffbfbffbg1",
  "2/babffbffffff9afdfbfbbffffffffbfeffffdf9dfdffffffdfcg16/abffffedddfdfcdffffffff8faf9a",
  "ffffff8fffb2feeffeffffffa3efb2dfbd9ffeedfff3a7fff2ffffefafbf9f9dfbc2adb38faf92ff9596fa",
  "8ffbf3bd97faf792fffffffa8d93"]

/-- Packed bitset 69 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask69 : Nat := sunMask% [
  "g25/6g23/3f7fff6fffffeffffdffdfff7f7ffffffffdffdg27/eg11/7fdffeeg11/effffe6g23/6f7g29/",
  "dfffffffff6g13/dfffeg124/cffffeffffffcffffceffffeg18/eefffeg12/cefdfffffdfccffffdfffff",
  "fcffffcfffffffefffeg17/dfffffffff5f7fffffefffffffff7fefffffffff5fffffdfefffffeg17/cg17",
  "/cg29/7g131/eg11/efbfffefbg10/bffffffbfffefffffefbffff9g11/bfffffdffffefffffffbg40/ag1",
  "0/eeffffedffdg19/edffdffffffffdffffdffffffaffffcg23/eg373/ef7f7fffffffafffffbf7fffag13",
  "/dfffbf7fffefff7g15/5f5g19/bg21/5g240/eg11/eag17/7ffffbfffffabg16/eaffffag17/eg760/eff",
  "f5g13/eg15/5fffffdg29/5fdg23/eg18/bg11/bg17/bag10/bag53/ag22/effffeffffffeffffefefffef",
  "fffffe7fff6g19/6ffffeg12/7fffffffff7g13/7fff7g17/7"]

/-- Packed bitset 70 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask70 : Nat := sunMask% [
  "ag24/7f7g20/b7f7ffffffffeeffffbffffff6f7ffffffffbg18/7g11/ef7ffeffffff7fdffeeg17/7g23/",
  "6f7g41/dg11/dfffefdg122/effffeffffffeffffeeffffeg18/eefffeg12/eefdfffffdfcfeg33/dfffdf",
  "ffffffdfffffffff5f7fffff6fffffffff7fefffffffff5g13/efffff7g29/4g21/dfffff5f5g131/eg11/",
  "efafffffbg17/bfffefefffefeg16/bbffffbffffeg25/eg22/bg10/effffffbffdg13/efffffefffdffff",
  "fffcg12/bffffcg23/eg138/effff6g18/b7f7ffeffffef7fffff3f7f7ffffffaffffefffffff3fff7bg16",
  "/ef6fff7g19/efff6feg28/effffeeffffeg17/efefdg25/5g13/efffdfffffffef7f7fffff7fafffffbf7",
  "fffbfffffbg17/efff7g15/7fffffff7g15/5fdg15/5f5g240/eg11/e2ffffbg12/7ffffbfffffabffffe7",
  "f7feg12/affffef2g15/eg23/eg493/ef7f6fffffffbfffff2g13/7ffffffffeff7fefffffffefffffffff",
  "efffffff3fff7fffffcg13/7fffdfffffeg131/efff5g13/eg15/5g77/5fdbg41/bg89/effff6fefffefff",
  "ffff7g17/7f7fff6ffffeg12/7g27/7fefff7g11/7"]

/-- Packed bitset 71 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask71 : Nat := sunMask% [
  "ffaffag43/3f7g10/efffbf9df9f7a5fbffffffbfb7g15/7d5ffb3fffbffaff8g240/affffaffffffafbff",
  "eg24/efeffeg12/ebefffffeffffbaffbffffffafbffafffffffbaffeffffffabfffaffeffefffffff7f5f",
  "ffffffeffffffffaffefffffff7f5ffffaffefffffeg14/effdffafffffbfffffbg12/dfcf7eg14/7g132/",
  "eb9ffbfffffffbaffbfbg10/bfbffbffffffffefffebffffaf9fffffffffafcfffeg12/bbfffffcffbffff",
  "fffbaffbg29/eeffffebff5g17/7f6effdg11/df3ffffffaffffag399/7g17/7fffbg15/bg11/3g27/7fff",
  "ffffffbg21/3g252/ebg17/7ffffbffdffafefffe7f7g14/bfcg15/eg12/3f5ffffffffefcdg274/affag2",
  "3/af7e7f6effdffag11/afaff8g19/7e7f3ffedfag366/afbffafff5g17/7ffffbffffff5ffffdffbg11/b",
  "ffbg17/dfffffb7g16/dffbg11/ebffffbfffdffbfbffbg12/bfbfffffffffbffffbfbg18/9dfdg25/bbff",
  "fffddffffcdffffffffafeffaffffffag17/a3eff6ffffffffeffff3f7fff3ffffefefffbffffbf3ffffaf",
  "effafff7feg11/7fbf7f3fffffffbeff3"]

/-- Packed bitset 72 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask72 : Nat := sunMask% [
  "eg48/7f7ffffffffefffffbffdfff7f7ffffffffbfffffag12/7f5fff7g17/7g23/3g23/3f7g39/7fdf5ff",
  "f5f7fffffffbg124/affffeffffffaffffeg24/effffeg12/ebfffffffffefbg16/ag10/eg11/effffffef",
  "fffef7f5fff7fff6fffffffff7f6fffffff7f5ffefffffeffffef7fff6g11/eg199/bg10/bfffffebg11/b",
  "g16/bfffffafffffag58/6ffffffbff5ffffffffeffffffff7f6effdfffffffcffffffbfffffaffffebg18",
  "4/7bfffffeffffef7fffff3f7f7efffffaffffeg11/7ffffffeffffff7fff6f3f7f6g87/dg23/df5fffdg1",
  "3/dfffffffff7fffffff7fffffffff7fffbfffffbg21/7g23/7g35/7g125/effffffaffffefffffffbfffe",
  "ffffffbbffffeffffeeffffeg12/effffeg18/ag10/efffffffbfffffbffffeg11/e3g22/bfffffafffffe",
  "7f7fefffffffbffffaffffeg12/effffebffffff7f7g13/eg511/bg16/efffffeg12/bg28/ag149/afffff",
  "fff5ffbg26/5g50/eg28/dbg11/bg29/bg28/dg48/affffeffffffag18/3fff7g13/3f7fff3ffffefffffb",
  "ffffff3ffffbg22/7fbf7feg11/7"]

/-- Packed bitset 73 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask73 : Nat := sunMask% [
  "effffffffeffeg14/7g20/7ff7ffffffffeffffffffdfffff6ffffffff7fffffeffeg23/5ffeffffef3fff",
  "7fffffffffefffffffef3g11/bffff73f7f7f7f6g25/5f3feg11/ef4fffffffffef4fbf7g122/effffefff",
  "fffeafffeeffefeg18/eefffeg12/eaffffeffefefag16/eafefffffefeg13/afeffeffffefff5f7fffff6",
  "fffffefff7f67ffffffff5ffeffffdeffffefffff6g24/7ffff6g21/dfffffdfdg127/bg10/eg12/bg17/a",
  "fffffefffffag11/efffffbg10/eag11/ag16/eg17/eg10/67ffff7fff7ffffffff6ffefefff6f7efffffe",
  "ffefeffffff7g10/eeffefffff7g13/eg131/effffffeffff6fffffffefefffffffff7f7ffeffefe72fff6",
  "f2f6f6ffffffeffffeffffff73fff77fffffeg10/6f2fff6fffffffbf7f7fffffffefef6feg31/efc7efff",
  "6g17/efffcff7fffff7eg13/df5fffff4fffdf5fefef5fffffff6fef6fffff4fafefef2fef6f3fff7f3fff",
  "ffbfffdf3fff7f2fff6g15/efff7fff5f7fff6fffefffffcf4g13/efdf5g129/7f7fbfffffbfffffef6f6f",
  "ffff7fbffffeffefeeffefeg12/eg23/eafffffffff6fbfffffbfffffaf6ffeg11/e2g11/afefeg12/eaff",
  "ff66fefef3f7fffbffffeffffeg12/76fef6effefffff6g11/efeg246/effffefffcfeffffffeefefef6f6",
  "g11/7fffffefc66f4f7ffffffeffffffffcfeg11/d7ffff7g13/6g11/efff7g127/af7f7ffffffeafefff2",
  "g13/7ffeffffd6ff6f7fffffffafffffffefffff7fff3fff5f6feffeffffffffef7f7fffdfffefdfef7f5g",
  "125/efff4g11/efeg15/5g43/d7ffeg11/6g17/4fdg25/afffffbg29/efffffffffdg29/dfeg16/effffef",
  "af6f7effff6fafffefffffff3fff7g13/6f6fff2ffffeg12/2fefffffffff2fefffag11/afff6fffffffef",
  "ef7"]

/-- Packed bitset 74 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask74 : Nat := sunMask% [
  "eg59/eg29/eg26/dffeffffff7g23/7g17/7f7fffff6g27/7feg23/eg128/effffeffffffeefffeeffefeg",
  "18/eefffeg12/eeffffeffefffeg16/eeg28/effffefff5f7fffff6fffffffff7g11/5ffefffffeg40/6g2",
  "1/dfffffdfdg151/bg17/bg11/eg11/efffffbg10/eeg273/effffffeffff6g19/7f7ffeffffef7fff7fff",
  "6ffffffffeffffefffffff3g21/ef7fff7g23/7feg33/efffffeg17/efffcg23/df5fffffdfffffffefffd",
  "fffffff7fff7fffff4fafefefbfefffbfffff3fffffbfffff3fff7g21/efff7g13/efffffdf5g15/df5g24",
  "0/eg11/e2g28/eaffffe7fefeg12/effffeg15/efefffeg17/efeg495/7ffffffffeafefff3g13/7ffefff",
  "ffeff6fffffffffefffffffefffff7fff3fffff7feffeffffffffefff7fffffffeg133/efff5g11/efeg15",
  "/5g77/5fdg131/7effff6fefffefffffff7g17/7f7ffffffffeg12/6g11/7fffffeg11/efff7g11/7"]

/-- Packed bitset 75 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask75 : Nat := sunMask% [
  "eg11/eg47/eg14/eg14/eg29/effffef7fff7g37/7fff7g31/7g15/6g11/4g126/effffeffffffeefffeef",
  "fefeg19/efffeg12/eeffffeffefffeg16/eefffffffffeg27/5f7fffff6fffffeg15/5fffffffdg41/7g2",
  "1/dfffffdfdg127/bg10/eg12/bg17/bg11/eg11/efffffbg10/eeg273/effffffeffff6g29/ef3fff7fff",
  "6ffffffffeffffefffffff3g21/7fffff6fffffffbf7f7g11/7feg33/eg23/efffeg25/7fffffefffffffe",
  "fef7g249/7f7fffffffbg17/bg71/bfffffbffffeg11/e6g13/eg15/efffff7g16/effffeg13/efefeeg20",
  "/efeg495/7ffffffffeafefffbg25/7fffffffffefffffffefffff7fff3g10/effffffffefff7g141/efff",
  "5g11/efeg15/5g59/6g17/4fdg61/efffffffffdg31/eg136/"]

/-- Packed bitset 76 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask76 : Nat := sunMask% [
  "eg50/7ffffffffeffffffffdfffff6g14/effeg33/7fff7g37/7f7f7f7f7g25/7f3g15/5g13/bg124/efff",
  "feffffffebfffeg24/effffeg12/ebffffeffefefbg17/bfffffffefeg18/effffefff5f7fffff6fffffff",
  "ff7f6fffffffff5ffefffffeffffefffff6g29/7g29/dg151/bg17/bg11/bg17/bg10/ebg28/eg28/6ffff",
  "f7fff7ffffffffeffefffffeffefffffeffefeg17/efffffffff7g13/eg131/effffffeffffeg19/7f7ffe",
  "ffffef7fffef3f7ffffffffeffffefffffff3g10/eg10/ef7fffeg23/7g35/efffff6g17/efffcg23/df5f",
  "ffff5g11/dg25/bfefffbfffffbg55/efffffdg153/bg23/bffffeffffeeffffeg36/ebfffffffffefffff",
  "ffbfffffbffffeg11/e7g28/efffffe7fefeg12/effffeg13/7fff6fffffffff6g13/eg511/bg22/effeff",
  "fffffffbfffffffeg17/effeffffffffeg149/5g29/5g43/dg35/dg71/dg48/effffefff7f7fffff6g13/3",
  "fff7g19/3ffffeg24/3fefffbg11/bfffeg11/7"]

/-- Packed bitset 77 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask77 : Nat := sunMask% [
  "eg47/7ff7ffffffffeg14/6ffffffff7fffffeffeg23/7ffeffffef7g21/eg19/3f7f7fff6g27/3feg11/e",
  "f6g11/4g126/effffeffffffeffffeg42/eeffffeffefffag17/afffffffffeg13/bfeg11/5fffffff6fff",
  "ffffff7f67ffffffff5fffffffdg11/6g24/7ffff7g27/dfdg151/bg17/bg11/eg11/efffffbg10/eag11/",
  "ag261/effffffeffffeg19/7f7fffffefef3fffffff6feffffffeffffeffffff73ffff7fffffeg16/eg57/",
  "efe7g22/efffeff7fffff7g16/7fffff7fffffffffeg271/7fffff7fbg53/ag17/bfffffag16/eg14/eg20",
  "/77fffffff7ffffffffeffffeg17/efffffffff7g13/eg246/effffefffdg15/7f6g11/7fffffefc77f5f7",
  "ffffffeffffffffcfeg12/7ffff7g25/eg185/efffffffeg17/effeffffffffeg15/eg129/efff5g29/5g4",
  "4/7ffeg29/4fdg61/efffffffffdg31/eg136/"]

/-- Packed bitset 78 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask78 : Nat := sunMask% [
  "fffffag45/7fbffffffffefffbf9df9ffa5fbffffffbfb7ffbff7fbffffffff55fbbf7ffbff0ff8g14/dg2",
  "0/7ffffffffdg12/7ffffdg12/7f7fffffdfff7g11/dfdffd5f7ffdfffffdg123/affffaffffffaf3ffag1",
  "4/bfffffffffeffffeg12/eg10/effb7fbeffff6afbffaaff7f3ffbffebff7f3af7ffag11/efff5fffffff",
  "effffffffa7f6ff3ffffff5ffffaffcfffffeff6ff6ffffffffeffcffefffffbfffff3fffffaff7fffdfcg",
  "17/eg132/ef9g11/ag15/bfbfffffffffefefffefcfffaf8fffffffffafcfffafffffbf8fffffafffbfcff",
  "fafffffffag20/cg11/2fffff6bff5ffffffffeffff3aff7faeffdfffffdf8fffdf3bfffffaffffabff5f5",
  "fffdg145/ag26/6ff7ffffffefeffefffffffff7f3efefffefeffafffffbeffff3ff77ffefeff3ffeffeff",
  "f7f3g21/7g17/7f7g17/dfffff7g21/dfffffff7fff7fffff5f5fffdfdfff5g13/dg245/effffffaffffag",
  "11/2fffff6bfffffeffffeeffffeg23/7fffffeffffffag10/ebffffbg141/7ffff7g12/7g34/dfffffddg",
  "10/7g12/5fffffdffff55ffff7fffffdg132/dg16/affeg17/dfffffeaf67f6efbdffaffdfefff5f7af2ff",
  "4ffffffefe5f5ffffffbf67ffff6ffeg152/efffffbfffffffffafafffeg11/efbfffffag11/ag11/affff",
  "fafffffefffbg131/affffbfff5ffff1g11/afffefaffffff5ffffeff9ffffffaf6ffbffag15/afcfffef3",
  "7ffefeffdffefffffcffbaf7ffbffffffaffffffffdffbffffbg24/afcff9efffffaffffffffdffefedf9f",
  "fffffefcg18/dfdffddffefcffbffffffaffffaffffffag17/ef6ff6bfffffefeffffff7ffafffffefefff",
  "bffffbffefffaf6ffaaf7ffeffe7f3ffffffbff7faffffffff6ff3"]

/-- Packed bitset 79 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask79 : Nat := sunMask% [
  "fffffag45/7g16/9df9ffb5fbffffffffb7fffffffbffffffffd5fbfffffbffbff8g365/efff5fffffffef",
  "fffffffaffefffffffff5ffffaffefffffeffeff6ffffffffeffdffefffffbfffffbfffffaff7fffdfcg17",
  "/eg134/9g11/ag17/bg11/eg11/dg11/cg11/8fffffbfffffcg11/ag20/cg11/6fffffefffdg17/7fefffd",
  "fffffffdfffdf3g11/afff5f5g293/7g23/7g21/dg17/df5fffdfdfffdg13/dg489/7g52/dg30/5fffffdf",
  "fffd5g160/affeg23/effe7f6fffdg11/5f7fffffcfffffffff5f5ffffffffe7ffffeffeg371/bfff5ffff",
  "9g11/bfffffbffffff5fffffffbg11/bffbg17/dfffffb7g16/dffbg81/dg34/ddffffcg14/ag26/eff6ff",
  "ffffffeg26/bffefffffeffafffffeffeff3g11/affffffffeff3"]

/-- Packed bitset 80 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask80 : Nat := sunMask% [
  "g51/7g10/efffbf9dffffa5ffffffffbfbfffbg13/d5ffbfffffffag60/7ffffdg36/dfdffd5f7ffffffff",
  "dg123/affffaffffffafbffeg24/effffeg12/eg10/effbfffffffffeffffeffffffffbffffffffbaffffa",
  "g11/efff5fffffffeffffffffe7f6fffffffff5g13/effeff6ffffffffeffeffeg44/eg134/9g11/ag29/e",
  "fffefcfffff9fffffffffbfcfffafffffbfafffffbfffffdfffbfffffffag32/6fffff7fff5ffffffffeff",
  "ff3fff7ffeffdfffffff8ffffffbfffffaffffabg154/ag36/effffefffffffff7f3efefffefeffeg11/3f",
  "fffffefeffbfffffffff7f3g65/7g21/dg23/dfdfffdg13/dg245/effffffaffffag18/bfffffeffffeeff",
  "ffeg29/effffffag16/bg200/ddg29/dffffd7g160/effeg23/effffffeffdffeffffeg33/7g166/bfffff",
  "ffffbfffffeg11/efbfffffag11/ag11/efffffbfffffffffbg131/affffbfff5ffff9g11/bfffffbfffff",
  "f5fffffffbg11/bffbg17/dfffefbfffeg13/dg15/bg11/bffffbg24/bffffbg20/effdffffffffcg23/df",
  "ffffefffffffffaffffaffffffbg22/7bg23/efffffbffffbffffffaffffaaffffefffffbfffffffff7fag",
  "11/3"]

/-- Packed bitset 81 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask81 : Nat := sunMask% [
  "fffffeg45/7g16/9dfdffbg29/55g10/1g368/efff5fffffffeffffffffeg12/5g13/eff6ff6ffffffffef",
  "fdffeg11/7fffffeff7g23/eg134/9g11/ag29/efffffcfffffcg11/cg11/8fffffbfffffcg11/ag20/cg1",
  "7/6fffdg17/7fafffdfffffdfdfffff3g11/efffdfdg273/7g43/7g45/dfdfff5g13/dg489/7g17/7g34/d",
  "fffffddg10/7g12/5fffffdffff55g160/ag26/efffffffffdg13/7fffff4ffffffffe5f5ffffffffeffff",
  "ffffeg206/eg11/eg11/eg140/bfff5ffff9g11/bfffffbffffff5g16/7ffbffbg41/dffbfffffbg74/eg3",
  "5/dfffffcg14/ag29/6g35/bg11/afffffefffff3g11/ag11/3"]

/-- Packed bitset 82 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask82 : Nat := sunMask% [
  "fffffeg45/7g16/bdffffb5g28/ddg10/9g248/affffffffbffag29/eg26/bffffffff6fffffefffffbffb",
  "ffffff7f3fffffag11/efff5fffffffeffffffffe7g11/5g13/effeff6ffffffffefffffeg20/7g23/eg13",
  "4/9g11/eg29/efffffcfffffag11/cg11/afffffbfffffdg11/ag38/7g17/3fffffbg29/eg317/dfffff7g",
  "21/dg23/dfdfffdg13/dg542/dffffffdg23/7fffffdffffd5g143/dg16/eg20/dfffffefffffffffdffff",
  "fdfffff7g17/7f7fffffffff7g166/bg29/bfffffbg11/eg11/eg152/bfff5ffff9g11/bfffffbffffff5g",
  "22/bg17/dg23/dg32/bg29/dg20/effbg29/dffdfffffeffbg11/ag29/7g35/bg11/afffffefffff3fffff",
  "ffff7fag11/3"]

/-- Packed bitset 83 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask83 : Nat := sunMask% [
  "6ffffeg42/7f37ffffffffefefffffbdffffa4ffffffff7fbfffeffefeffffffff55fd7f7fffff1ffcefff",
  "fafffffeg14/affe7fbffbffffffff9ffb7f95f1ffe6ffff9g15/6faff0ffbef6ffffffffecf4ffd5f57g1",
  "31/6ffffaffffff6fbffag24/effffeg12/efffffeffefeffbfff6ffff6fffffefffff3ffb6fafff6f36ff",
  "ff2ffbfff6ffffefff5ff7f5ffeffffffffe7f67f7ffffff5ffefcffdefdffffffff6g14/efffffcfff7f7",
  "ff7fffff7fffffeffffff6feffffffffcg134/9g11/ag17/bfffffafffffefffffcfffffag11/cg11/afff",
  "ffafffffdg11/afff7g28/6fffff7fff7ffffffff6ffef3fffefbefffffeffefaffffff6fffff7ffff2eff",
  "efafff7g145/affffffeffffeg17/bffbfffeffffeff3ffaff76ffefefffefaffeffffff6ffffb7f7effef",
  "affeffeffefff6fag21/efe7g34/c7ffff4g17/efffcff7fffff7ffeg11/df5fffcf5g11/cfffffffffeg1",
  "7/efffffffbg23/bg23/bfffffbfffefffffdg19/bg120/7ffffeffffff6ffff8g11/7fffff7g11/ceffff",
  "cg29/cffffffeg10/0fffffb7g11/6ffffffff6ff6f7g17/7ff7ffffffefefff6feefeffe6ffffffffefef",
  "feg12/7ffff6fffffffff7ffffffffefeffeg44/5g12/effff7g12/cffffffff6f5ffffffefffff7fffffc",
  "ffff56ff6fffffffdg123/6ffffefff4feg14/e6feg17/def64f5ffffffeffffffffcfefff7g17/7f7ffff",
  "ffff77g166/bg11/bfffeffeffffffffefbfffffaeg10/afffffbeffffeeffffaeg145/bfff5ff7f1g11/b",
  "fffff3fffff55ffffaffbffffffff67ffffag15/7fcffd7ffffbffaffbffaffbffdffdg11/deffffbg11/b",
  "g24/effff9g20/effbffffffffcg20/9ffdfffefeff9ffffffeffffafff6g25/3g24/eg17/effffafffff6",
  "fffff2fffff3fff6fag11/7"]

/-- Packed bitset 84 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask84 : Nat := sunMask% [
  "eg47/7fb7ffffffffefefffffbfffffa7ffffffff7fbfffeg14/7ff7fffffff9ffffffffbg20/bfffffbg1",
  "1/9ffbfffffffff7ffff9g20/5g15/df5ffffff7g131/effffaffffffefbffeg24/effffeg12/efffffeff",
  "ffeffbg20/bffbffefffffbeffffaffffffeffffefff5ff7ffffeffffffffe7f67ffffffff5ffefeffdeg1",
  "0/6g14/efffffffff7g34/eg134/9g11/ag29/efffffcfffffbg11/cg11/afffffag17/eg32/6fffff7fff",
  "7ffffffff6g10/beg10/affffff7g10/afffffbg149/affffffeffffeg24/effffefffffefff7ffffffffe",
  "feffeffffff7ffffb7fffffefefffffeffefff7fbg59/d7ffff7g21/dff7g20/df5fffdf5g11/dg59/bg23",
  "/bfffffbfffffffffdg19/bg125/effffffeffffag29/eeffffeg29/effffffeg10/efffffbg24/6g29/ef",
  "efff6feffeg12/efeffeg12/7ffffefffffffff7ffffffffefeffeg255/5feg14/effeg17/dffeffffffff",
  "feffffffffdfeg33/7g166/bg11/bfffeg13/bfffffag11/efffffbfffffefffffag146/bfff5ffff9g11/",
  "bfffffbffffff5ffffeg35/cfff7fffffffaffbffeg20/dfffffbg11/bg24/eg25/effbffffffffcg20/df",
  "fffffefefffffffffeffffafff7g25/7g24/eg17/effffafffffefffffbfffff7fff7fag11/7"]

/-- Packed bitset 85 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask85 : Nat := sunMask% [
  "6g47/7ff7ffffffffeg14/7ffffffff7fffffeffeg14/7g11/effffag23/eg17/bfff7f3fff6g29/eg11/e",
  "g140/6ffffaffffff6ffffag24/eg17/efffffeffeg25/bfff6fffffff36ffff3ffffff6ffffefff5ff7ff",
  "ffefffffffff7f67ffffffff5ffeffffdeg10/6g24/7ffff7g18/6g10/dg269/6fffff7fff7g11/efffffe",
  "fbfffffffffefag17/afffefbfff7g145/affffffeffffeg24/effffefffffafff6ffffffffeffffefffff",
  "f7fffff7ffeffeg16/bg24/7g34/e7g22/efffeff7fffff7g22/7g252/7ffffeg11/bg11/7fffff7g11/ee",
  "ffffeg36/eg16/bg12/7g11/6g29/efffff6ffefefff6ffffffffeffffeg12/7ffff6fffffffff7fffffff",
  "feffffeg246/6ffffefffdg17/6feg17/deffcffffffffeffffffffcfeg216/effeg17/eg17/eg157/bfff",
  "5ff7g26/5g44/7ffffbfffffbg23/deffffbg65/bg36/eg131/"]

/-- Packed bitset 86 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask86 : Nat := sunMask% [
  "effffeg42/7ff7ffffffffefefffffbfffffb7ffffffff7fbfffeffffeg11/d7fffffffbffcfffffbg20/b",
  "g20/bg14/9g20/dg15/dg140/effffaffffff6ffffag24/eg17/eg10/effbfff6ffff6fffffefffffbffff",
  "fffff7f36ffff2ffffffeffffefff5fffffffeffffffffe7ff7ffffffff5ffeffffdeg10/6g14/efffffef",
  "ff7g34/eg134/dg11/eg29/efffffcfffffeg11/cg11/eg11/dg11/eg248/ag41/efffffffff7ffffffffe",
  "feffeffffff6ffffb7fffffefeffeg71/dg27/dff7g20/dfffffdf5g11/dg245/effffffeg34/eeffffeg2",
  "9/effffffeg16/bg201/dffffffff7g20/dffffd7ff7g140/dg16/eg20/dfffffdg15/dfefff7g29/7g166",
  "/bg15/eg11/efbfffffag11/efffffbfffffefffffbg146/bfff5ffff9g11/bfffffbffffff5fffffffbg3",
  "0/7fdg23/dffdg11/deg16/bg24/effff9g23/bg32/dfffefeffbffffffeffffafff7g25/7g24/eg22/aff",
  "fffefffffefffffffff7fag11/7"]

/-- Packed bitset 87 in the quad geo5r02neg z certificate. -/
noncomputable def certificateQuadGeo5R02NegZMask87 : Nat := sunMask% [
  "6g47/7ff7ffffffffeg14/7ffffffff7fffffeffeg14/7g11/effffag41/bfffffffffeg29/eg11/dg140/",
  "6ffffaffffff6ffffag24/eg17/efffffeffeg25/bg11/36ffff2ffffff6ffffefff5ff7ffffefffffffff",
  "7ff7ffffffff5ffeffffdeg10/6g24/7g23/6g496/affffffeffffeg17/bg11/efffffafff7ffffffffeff",
  "ffeg12/7ffeffeffffeg36/7g34/dg27/dg23/dfffffff7g11/dg245/eg11/bg29/efffffeg53/bg12/7ff",
  "ffffff7ff6g29/efffff6ffefefff6ffffffffeffffeg12/7ffffeg18/effffeg57/eg17/cg17/eg11/dff",
  "fffeg143/dg17/eg23/efdg15/cfeg216/effeffffffffeffffffffeg17/eg157/bfff5g29/5g17/7g26/7",
  "ffffbfffffbg23/deg41/effffbg60/eg11/effffafff7g25/3g24/eg34/efffffffffefag11/7"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R02NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R02NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R02NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R02NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R02NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R02NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R02NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R02NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R02NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R02NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R02NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R02NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R02NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R02NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R02NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R02NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R02NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R02NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R02NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R02NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R02NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R02NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R02NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R02NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R02NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R02NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R02NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R02NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R02NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R02NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R02NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R02NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R02NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R02NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R02NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R02NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R02NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R02NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R02NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R02NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R02NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R02NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R02NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R02NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R02NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R02NegZMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R02NegZMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R02NegZMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R02NegZMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R02NegZMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R02NegZMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R02NegZMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R02NegZMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R02NegZMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R02NegZMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R02NegZMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R02NegZMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R02NegZMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R02NegZMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R02NegZMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R02NegZMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R02NegZMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R02NegZMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R02NegZMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R02NegZMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R02NegZMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R02NegZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R02NegZMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R02NegZMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R02NegZMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R02NegZMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R02NegZMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R02NegZMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R02NegZMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R02NegZMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R02NegZMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R02NegZMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R02NegZMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R02NegZMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R02NegZMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R02NegZMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R02NegZMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R02NegZMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R02NegZMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R02NegZMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R02NegZMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R02NegZMask86
private noncomputable def m84 : Nat := certificateQuadGeo5R02NegZMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 18321, 63853, 42340, 42359, 132544, 27189, 43556, 24934, 53826, 118291, 43621, 41268,
    35972, 43614, 74711, 24957, 232911, 107767, 33969, 188222, 18792, 27319, 108, 204505, 100466,
    7528, 150226, 85122, 41251, 18522, 26215, 7563, 190168, 46776, 111923, 139967, 125759, 33231,
    42430, 78426, 175498, 54781, 150342, 134430, 19328, 78987, 71852, 19614, 26388, 151713, 7777,
    139987, 47029, 200346, 32829, 220008, 26247, 144245, 31524, 180325, 118366, 211859, 43816,
    94750, 246100, 131518, 8989, 48329, 70789, 19390, 1298, 7814, 210544, 7712, 218277, 203797,
    211893, 34063, 198869, 8962, 43976, 33304, 206337, 1077, 36131, 135245, 43955, 34426, 109881,
    106361, 69222, 47595, 19674, 127186, 131570, 135221, 26287, 48090, 64937, 986, 77452, 48231,
    19545, 200273, 54499, 21222, 64952, 100769, 54831, 106135, 100948, 94712, 1228, 54578, 74970,
    43991, 20396, 101959, 216544, 127212, 156644, 1815, 184076, 20543, 161986, 188631, 136793,
    36944, 244741, 27823, 89083, 182489, 69380, 49262, 161371, 21662, 140289, 50438, 2678, 89532,
    140039, 90298, 71286, 180494, 142938, 102555, 77417, 80247, 151842, 2950, 244725, 55874,
    46878, 195484, 79627, 128965, 168562, 199283, 200663, 227076, 183404, 55591, 3138, 195691,
    223425, 136412, 56048, 9573, 44385, 41486, 168373, 119983, 242444, 195803, 26644, 49957,
    169448, 239805, 161399, 76334, 113216, 156933, 106716, 231054, 118584, 11272, 101711, 227149,
    72206, 267294, 28749, 58070, 58134, 72235, 145730, 244570, 145436, 57201, 102463, 270264,
    12527, 83872, 58343, 25467, 37897, 231556, 195550, 121728, 37511, 155392, 67011, 41830,
    181130, 12750, 80578, 11721, 163964, 200906, 107084, 3949, 131836, 200433, 114753, 247998,
    65108, 134554, 56552, 87557, 120580, 151080, 56640, 127750, 218367, 199843, 27948, 56100,
    161971, 9687, 243213, 216629, 101580, 256061, 200592, 122096, 112258, 72518, 46637, 121022,
    95275, 140315, 122349, 112296, 218400, 112333, 109764, 74546, 227105, 218351, 37413, 93130,
    114666, 77684, 99162, 44674, 44698, 12610, 86517, 102931, 114549, 216668, 33355, 244773,
    107035, 4244, 120455, 214913, 65375, 95375, 240808, 55838, 32837, 79669, 142771, 200495,
    36556, 242073, 47090, 71053, 24765, 48654, 21491, 9791, 161584, 229742, 49702, 169740, 183028,
    118599, 102366, 195737, 57287, 209953, 94958, 240796, 44324, 10584, 149798, 262808, 270276,
    184892, 59399, 220092, 90917, 157695, 14104, 91148, 270296, 218553, 254621, 227001, 256300,
    134396, 81182, 269003, 240334, 5007, 81225, 238927, 67533, 149918, 238943, 216233, 241291,
    270313, 168675, 165686, 60076, 268159, 219950, 29054, 193463, 158122, 241407, 14875, 233009,
    86836, 229581, 175189, 213155, 233542, 264226, 5630, 249365, 170968, 270329, 270348, 15033,
    116078, 245039, 158259, 130475, 245055, 197828, 270353, 137890, 245093, 61059, 124101, 251440,
    73153, 270372, 270395, 29123, 175245, 237536, 265410, 81891, 218716, 61208, 241464, 81912,
    39470, 51665, 67843, 75857, 61350, 133530, 214613, 246910, 270408, 233557, 87927, 253131,
    213373, 270418, 153511, 51868, 244519, 116557, 270447, 263441, 233434, 43340, 270459, 208717,
    264738, 138252, 104420, 104440, 217638, 168753, 124711, 245248, 158808, 218971, 108416, 40049,
    239341, 143637, 244460, 239378, 104682, 265283, 237845, 117165, 62064, 270471, 23270, 245270,
    73389, 202829, 23362, 82738, 224958, 270489, 141529, 213693, 167489, 156142, 245356, 138865,
    105077, 255283, 255966, 209113, 270501, 52801, 82942, 156227]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [270518, 139008, 139039, 245395, 225053, 45269, 246071, 243020, 245504, 270543, 199931, 172460,
    107467, 245548, 163285, 91839, 270555, 198137, 245567, 35217, 270568, 179663, 245592, 236814,
    270589, 245626, 179678, 151401, 250897, 95774, 163386, 187168, 203385, 76981, 270600, 270611,
    240026, 42254, 267106, 63444, 183581, 197361, 163549, 242665, 245747, 270626, 261998, 270651,
    245766, 244337, 53643, 63691, 23812, 83592, 180130, 139588, 163635, 73517, 245785, 253767,
    270660]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [214866, 74660, 31127, 26162, 32779, 35451, 68799, 105817, 210829, 142348, 30828, 205343,
    128596, 76755, 204540, 24009, 236, 78794, 53973, 149137, 100447, 41280, 210523, 312, 78670,
    45766, 64217, 18551, 18436, 78739, 285, 43575, 23988, 85643, 83679, 139883, 360, 43825, 63989,
    88756, 28307, 64042, 135303, 237232, 180380, 68866, 64449, 32852, 46521, 180273, 7892, 71827,
    19625, 64371, 85560, 220165, 139791, 1149, 71813, 24550, 100793, 140016, 172743, 36051,
    252829, 27511, 189852, 55037, 204548, 128053, 94336, 100883, 112155, 255986, 36160, 64358,
    144906, 204665, 161814, 7668, 34033, 204400, 106118, 106321, 28055, 85823, 48260, 100695,
    212323, 107798, 211952, 108547, 72790, 64904, 33618, 109127, 214319, 134827, 194391, 41624,
    65424, 142374, 19861, 156363, 30894, 118441, 108484, 21415, 164858, 161583, 10161, 79777,
    106677, 183371, 3394, 92783, 135991, 243178, 190309, 94449, 44671, 102444, 57393, 220532,
    229768, 56455, 198338, 110881, 220455, 37965, 114743, 70731, 1134, 73729, 107786, 26452,
    54360, 180428, 1323, 64406, 139971, 225944, 76187, 9039, 44032, 79586, 184160, 96186, 45931,
    66287, 45839, 180556, 112872, 72171, 142483, 21288, 190705, 128746, 163875, 108543, 168272,
    119738, 166134, 127242, 66419, 212709, 20017, 89204, 165460, 253817, 216572, 189128, 113246,
    37673, 57996, 77608, 122272, 90078, 95245, 50455, 44633, 12408, 37301, 2892, 58254, 132020,
    95289, 70120, 66128, 42705, 107049, 3869, 215201, 94494, 136744, 107118, 102659, 255773,
    44897, 207339, 81104, 14261, 238969, 254296, 70271, 29012, 252994, 146621, 189729, 222676,
    243539, 118816, 260692, 264267, 217433, 227659, 233269, 78216, 141404, 219981, 270682, 196916,
    253394, 264345, 254540, 213760, 105337, 174645, 259521, 17541, 179603, 175301, 255441]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [63818, 63968, 111626, 18756, 105834, 100523, 121800, 83709, 118282, 183191, 8780, 7371, 53811,
    19633, 24370, 181412, 176264, 74689, 8350, 27558, 212266, 133209, 176484, 44108, 18901, 85762,
    2146, 48623, 219833, 7380, 18805, 189140, 71648, 85141, 72356, 176126, 173504, 72667, 102393,
    110147, 41581, 99268, 15418, 132399, 217564, 39882, 151306, 111856, 264254]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47279, 63968, 111626, 18860, 23913, 1239, 100523, 206422, 53811, 118282, 47792, 8781, 181412,
    176264, 140000, 8800, 18494, 176484, 48623, 219833, 175905, 112384, 18805, 189140, 71648,
    133209, 44108, 18901, 101446, 56119, 10193, 112236, 99104, 218428, 26683, 136220, 90384,
    155717, 213190, 15418, 132399, 217564, 39882, 246384, 104517, 111856, 246249]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [63818, 23981, 111626, 18756, 105834, 121800, 43663, 83709, 53890, 8780, 41235, 48937, 181412,
    48074, 74689, 8350, 27558, 56154, 212266, 133209, 18901, 144285, 259992, 85762, 219833,
    112384, 340, 210529, 8800, 144256, 242307, 114028, 56119, 176126, 34646, 211441, 140284,
    72667, 102393, 20226, 99268, 155717, 22653, 196610, 15418, 174017, 217564, 238463, 209568]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [23981, 111626, 23913, 100523, 18536, 53890, 1239, 41235, 43663, 19633, 47331, 176264, 48074,
    74689, 8350, 56154, 140284, 27558, 19129, 8800, 144256, 48623, 96839, 175905, 112384, 80612,
    19695, 128728, 18901, 30570, 72132, 114028, 55620, 56119, 102318, 198761, 86530, 136220,
    99268, 155717, 22653, 246556, 15418, 236452, 202912, 243005, 125569]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [31127, 47279, 23913, 68799, 105817, 23981, 134906, 53973, 30828, 78739, 78794, 78670, 18436,
    64226, 205343, 85641, 204540, 100447, 63895, 83679, 45762, 18549, 23988, 88756, 149137, 18494,
    141818, 43573, 100523, 43825, 63989, 64042, 32852, 71827, 46521, 18901, 7867, 206422, 227051,
    1239, 69656, 36059, 7892, 88799, 140016, 139791, 252829, 19625, 79050, 88073, 193995, 172743,
    127501, 140000, 200143, 76187, 43156, 27511, 212323, 24272, 19831, 214319, 70818, 142374,
    139971, 36160, 8781, 109190, 55037, 107798, 189140, 19695, 24961, 27541, 100695, 113699,
    121870, 174901, 204665, 27971, 28036, 204400, 88560, 24390, 180456, 194391, 8893, 144906,
    65499, 113960, 200501, 55957, 214404, 108547, 55744, 37673, 56455, 199623, 110881, 214483,
    107049, 31819, 129338, 71819, 54946, 33618, 8200, 125834, 180428, 134827, 1323, 1389, 24413,
    188576, 206250, 19861, 161479, 206032, 135471, 174889, 74062, 218867, 184253, 101446, 198307,
    197606, 48623, 2323, 219535, 21415, 212709, 20017, 106689, 49236, 3394, 270695, 122272,
    145700, 77628, 114809, 96519, 182583, 136126, 128164, 44671, 29913, 57407, 220532, 175905,
    229769, 218428, 220338, 136220, 198338, 151825, 42705, 112384, 237277, 73729, 66203, 34033,
    135250, 54360, 182994, 77033, 135329, 9039, 184160, 206509, 181655, 45931, 66273, 45839,
    121963, 86037, 189407, 101301, 2224, 21288, 188795, 211952, 128788, 101466, 140560, 254436,
    151768, 128746, 9510, 163875, 166134, 56119, 114207, 71902, 195611, 36733, 141941, 165460,
    65698, 151946, 176606, 189501, 86404, 95245, 21837, 200857, 46097, 66787, 231540, 2892, 58254,
    129065, 200871, 30525, 95289, 57381, 218313, 149724, 218929, 58758, 79565, 100283, 155672,
    145582, 136744, 136767, 2962, 107118, 255773, 217027, 81104, 204484, 155717, 157753, 246054,
    223033, 270704, 254296, 70271, 29012, 14738, 222676, 236137, 118816, 246801, 60738, 227446,
    178509, 270722, 270737, 231960, 266336, 217433, 226222, 243093, 15418, 132399, 6118, 233281,
    39882, 243740, 246384, 104517, 112680, 270682, 198660, 147872, 111856, 74330, 236452, 239438,
    144210, 264254, 253394, 221604, 240148, 254536, 225024, 246022, 228221, 192173, 202912,
    243005, 148184, 213760, 105337, 174645, 125569, 214112, 255441, 218233, 218246, 221909, 53504,
    159669, 223296, 53686, 149071, 270765, 265079]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35451, 214866, 41280, 18860, 31153, 222, 18767, 210829, 180273, 28307, 139883, 180380, 53811,
    76755, 237236, 176264, 85560, 64449, 200234, 47792, 253794, 128596, 46497, 135303, 64371, 360,
    24550, 64776, 112829, 99759, 127242, 156820, 7380, 18805, 28055, 176414, 106342, 134539,
    101941, 227089, 113246, 190309, 71648, 133209, 71807, 1149, 88880, 85823, 106539, 8016, 64406,
    32916, 41624, 65424, 255986, 8106, 19272, 21239, 79586, 176983, 10103, 211976, 37089, 20819,
    57036, 215039, 50455, 176958, 44633, 177160, 114714, 26683, 90384, 252935, 252994, 126139,
    189729, 249406, 233275, 62287, 138712, 126822, 167796]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [47220, 35451, 18578, 210829, 134956, 18767, 7463, 35957, 100459, 53811, 176264, 53890, 105919,
    78719, 142102, 96066, 88880, 176414, 99759, 85560, 68889, 361, 64594, 8016, 222097, 135178,
    1781, 64776, 44108, 144393, 43942, 200319, 71875, 34471, 69798, 20819, 58667, 215039, 73719,
    7380, 133209, 71807, 106539, 134971, 21239, 134539, 200410, 56573, 56179, 183992, 200614,
    21784, 200838, 50455, 176958, 114540, 85041, 270771, 254593, 185115, 252994, 217386, 14925,
    202131, 239136, 241565, 110475, 6607, 62287, 126493, 91779, 209362, 91906, 254517, 105721,
    193202]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26162, 35451, 214866, 74660, 210829, 312, 28307, 128596, 76755, 134929, 180273, 41235, 237232,
    180380, 139883, 85560, 53890, 48074, 44108, 46497, 176264, 68866, 135303, 161814, 64371,
    105919, 361, 24550, 74689, 27558, 105899, 189852, 73746, 204548, 44633, 102444, 154691, 80608,
    64594, 1139, 28055, 128053, 48260, 64406, 41624, 19129, 8515, 80286, 79586, 180556, 176983,
    172096, 142483, 110933, 168272, 56154, 127242, 142607, 113246, 37089, 57996, 92783, 198761,
    50455, 237994, 122547, 37301, 254593, 162494, 262936, 137751, 252994, 233275, 246181, 196916,
    27129]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [47220, 26162, 18578, 134956, 18767, 35957, 139883, 134929, 180223, 53890, 41235, 85560, 105899,
    78719, 105919, 76755, 361, 64594, 94853, 96066, 176414, 44108, 106342, 74689, 144395, 36441,
    41624, 56573, 10046, 69796, 37089, 215039, 154691, 133207, 71807, 7674, 64406, 8106, 19129,
    79586, 20343, 200410, 110933, 56179, 183992, 26830, 206079, 114540, 80608, 232987, 270771,
    184901, 99413, 185115, 162494, 137751, 14925, 202131, 124696, 196837, 270794, 270807, 91779,
    165132, 91906, 27129, 83477, 105721]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [214866, 18386, 74660, 32779, 26162, 111626, 105817, 23981, 53855, 205343, 236, 83709, 340,
    76755, 43051, 204270, 128596, 200076, 312, 78670, 73528, 7478, 210523, 53890, 78739, 18428,
    100510, 139883, 180273, 41235, 68866, 47331, 42394, 285, 88756, 237232, 200326, 180380,
    204548, 64371, 27511, 144906, 43663, 1139, 85685, 225924, 27558, 8688, 47427, 19831, 107740,
    1254, 64406, 18975, 71621, 135125, 121924, 212323, 53798, 87346, 142374, 225944, 36160,
    220165, 144256, 20253, 26434, 48074, 1247, 164807, 74689, 113699, 32852, 121854, 56154, 28841,
    26348, 204402, 135250, 214319, 1323, 36441, 210529, 55620, 197606, 136427, 27971, 57393,
    212266, 154691, 57510, 80612, 73729, 77144, 66203, 25036, 85823, 100695, 200243, 101104,
    172104, 114028, 142483, 211952, 118441, 56119, 1904, 199573, 184097, 189128, 57996, 92783,
    120035, 140284, 96839, 86404, 176959, 10400, 58165, 190309, 200871, 65988, 122417, 88220,
    97065, 112384, 50532, 93212, 36123, 48116, 33618, 106321, 48260, 190500, 44032, 80286, 79586,
    96186, 242307, 30894, 114014, 112872, 48432, 10046, 127917, 194248, 151768, 128746, 113367,
    168272, 166134, 114207, 101247, 127242, 66419, 246121, 122440, 20017, 237048, 113246, 176126,
    163921, 77608, 122272, 211441, 37264, 44633, 89559, 212484, 162083, 102393, 136126, 95289,
    238505, 172159, 79546, 56455, 79565, 66128, 37925, 58772, 34754, 36824, 107049, 12755, 136736,
    99268, 175400, 201520, 219556, 162494, 155717, 99523, 256512, 60019, 262936, 70271, 261394,
    201880, 137751, 60106, 22653, 222676, 207980, 60739, 246556, 171020, 103561, 260692, 108763,
    231884, 264267, 238156, 196614, 270825, 248484, 174092, 246181, 260907, 141404, 138320,
    247147, 23186, 104604, 180946, 117135, 124787, 169375, 16601, 74328, 196916, 208954, 264345,
    128507, 233583, 233146, 192173, 17417, 105337, 174645, 243145, 260664, 214091, 241957, 40896,
    198419, 87107]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [68824, 35451, 68765, 24009, 204540, 63818, 119115, 30413, 68799, 45762, 193380, 18756, 210829,
    360, 142348, 41280, 68894, 105881, 53973, 85206, 8800, 68804, 18436, 28307, 172751, 139895,
    19625, 28120, 31127, 43575, 100447, 41381, 34033, 100793, 134827, 139971, 255986, 70696,
    232958, 108547, 10785, 34646, 36003, 71813, 107786, 128053, 180428, 194391, 8350, 144285,
    76187, 85762, 171962, 127074, 21415, 212709, 133277, 94449, 260816, 220532, 76612, 20226,
    38720, 94556, 185616, 217433, 232074, 153523, 263149, 62015, 40134]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [35451, 24009, 204540, 18436, 45762, 142348, 18536, 68799, 360, 210829, 23913, 41280, 30828,
    43573, 28307, 18551, 53973, 135303, 100447, 199252, 31127, 105919, 34033, 128053, 172743,
    139895, 140016, 54259, 64358, 19625, 204665, 128728, 134827, 70696, 139791, 72132, 108547,
    21415, 10785, 94449, 198338, 71813, 180428, 18901, 76187, 154587, 45839, 163875, 212709,
    36733, 145700, 140714, 102318, 58254, 220532, 175905, 229769, 70120, 136220, 42705, 107118,
    38720, 254294, 243539, 118816, 217433, 246268, 263149, 40134, 202912, 243005, 125569]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [68824, 68782, 35451, 68765, 23878, 87178, 63818, 18448, 24370, 193380, 119115, 18756, 68804,
    77052, 8800, 105881, 68894, 85206, 41280, 43575, 54405, 28307, 19625, 28124, 35916, 194391,
    76191, 109197, 43090, 232958, 10785, 22180, 76612, 85558, 183843, 26452, 87410, 93813, 8237,
    7699, 144285, 121894, 106581, 101437, 127074, 88957, 140256, 80660, 140714, 10423, 169845,
    133277, 106986, 25415, 220532, 72772, 184465, 20226, 185616, 270847, 5730, 227530, 232074,
    264402, 263149, 259842, 62015, 233116, 16851]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [68782, 68765, 23878, 87178, 193380, 18448, 119115, 68804, 23913, 53973, 77052, 100447, 68894,
    31127, 85206, 83785, 199252, 70696, 229660, 35916, 43573, 85558, 54405, 79199, 28307, 76191,
    121894, 18551, 134827, 43090, 135092, 232958, 21415, 10785, 10423, 2767, 22180, 183843, 93813,
    128728, 8237, 70926, 36051, 18901, 72132, 128829, 28124, 88957, 36735, 145700, 140714, 106986,
    229769, 30640, 185616, 245878, 232074, 264402, 246268, 143456, 147754, 202912, 243005, 159411,
    125569]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [87178, 214866, 31127, 47279, 23913, 26162, 68799, 23981, 105817, 30828, 64226, 53973, 134929,
    100447, 105899, 120566, 205343, 53890, 18551, 76755, 149137, 141818, 43573, 7463, 35916,
    41235, 85558, 68866, 180380, 200235, 237232, 139883, 73746, 168513, 204548, 69656, 88799,
    19129, 128068, 1247, 214319, 121877, 144906, 8688, 105919, 32852, 121870, 18901, 43164, 24272,
    48074, 106342, 180456, 223109, 24413, 83785, 210529, 199252, 54259, 74689, 128728, 64406,
    36051, 19173, 229660, 56154, 28036, 19059, 100883, 77033, 113960, 56573, 204665, 151919,
    92783, 140284, 145700, 161814, 50836, 57510, 80612, 64594, 20253, 66203, 34033, 87346, 134827,
    154587, 85216, 80286, 72132, 211952, 27933, 218867, 55620, 163875, 128829, 219535, 56117,
    136427, 142607, 49236, 151946, 206764, 37089, 48822, 57996, 198761, 95245, 41728, 58173,
    132012, 30525, 220533, 229769, 20196, 129338, 36123, 135250, 180428, 78436, 9039, 45918,
    79586, 20315, 222019, 180556, 66322, 172096, 21288, 188795, 10046, 177253, 254436, 197606,
    168272, 166134, 56179, 1904, 36735, 20017, 155385, 3394, 140714, 188374, 44622, 229852,
    136126, 231540, 29913, 99185, 175905, 154691, 220338, 136220, 149724, 135582, 79565, 44788,
    136249, 34754, 29921, 100283, 112384, 50540, 4302, 136744, 232987, 10607, 184829, 164734,
    201520, 81104, 241219, 146418, 162494, 155717, 223011, 60019, 262936, 60037, 137751, 103365,
    222676, 118816, 207995, 270859, 245878, 39256, 270875, 119621, 246181, 39886, 243740, 252713,
    124696, 112680, 247227, 40134, 270880, 270794, 254536, 202912, 243005, 192203, 182927, 245961,
    217977, 105369, 197171, 159411, 91906, 63266, 203336, 270907, 270925, 125569, 228449, 270941,
    256329, 27129, 118081, 198419]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [74660, 111626, 134906, 204540, 128596, 43663, 73528, 78670, 100523, 361, 63895, 88756, 23988,
    180273, 47331, 46497, 18494, 64042, 85643, 27511, 53855, 45762, 78739, 1139, 150379, 142374,
    139791, 19625, 113699, 172743, 252829, 212323, 27971, 53798, 19831, 33618, 100695, 18975,
    225944, 36160, 76187, 55957, 108547, 21415, 223479, 57393, 110881, 193995, 71819, 204400,
    28055, 85823, 48260, 1323, 27558, 188576, 144256, 47047, 41414, 206032, 132983, 45839, 11863,
    114028, 142483, 101301, 128746, 114207, 71902, 65698, 163921, 122272, 237994, 176959, 161851,
    46097, 2892, 58254, 95289, 122417, 56455, 198338, 86567, 99268, 254296, 70271, 261394, 201880,
    22653, 270737, 233281, 141404, 167370, 192173, 174645, 218246]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [90, 134906, 18767, 63895, 100523, 361, 78670, 18494, 47331, 78739, 88756, 23966, 23988, 45762,
    85641, 43825, 105864, 27511, 83679, 94853, 69094, 139791, 252829, 8781, 212323, 144395,
    106150, 43919, 8893, 172743, 142374, 76191, 206422, 58017, 70882, 133207, 19831, 33618,
    200204, 194391, 188576, 198307, 110933, 21415, 37673, 122547, 154839, 74233, 110881, 50521,
    71819, 24961, 125834, 24390, 36441, 27612, 88086, 200143, 134971, 47047, 75291, 20343, 41414,
    206032, 45839, 267252, 128788, 174889, 128632, 2323, 114207, 71902, 183992, 189501, 80462,
    163921, 122272, 77628, 26830, 46097, 238601, 128164, 2892, 58254, 212501, 95289, 57407,
    114540, 21034, 189912, 198342, 136767, 157753, 223033, 70271, 143227, 270737, 233281, 193052,
    104517, 118936, 40045, 239438, 192173, 165132, 218233]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [32779, 18386, 74660, 68782, 73528, 18448, 78670, 361, 53855, 180273, 47331, 78739, 68894,
    88756, 119115, 105864, 1139, 7486, 35876, 45622, 144395, 27511, 212323, 43663, 43051, 112141,
    76577, 18975, 142374, 76191, 48936, 53798, 68844, 33618, 85823, 8237, 79195, 139895, 225944,
    144256, 21415, 109730, 223479, 57393, 212266, 84964, 125834, 48260, 70926, 36160, 121894,
    242307, 114028, 118441, 114207, 101247, 246121, 122440, 65698, 163921, 177100, 46089, 58017,
    121031, 161851, 109540, 112343, 4213, 95289, 65988, 260816, 122417, 30640, 98825, 198342,
    37925, 155584, 99268, 59798, 261394, 201880, 264402, 143456, 147754, 180917, 260907, 197976,
    40045, 124787, 169375, 91779, 174645, 165132, 40896, 218233]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [90, 74660, 18386, 46497, 47403, 361, 53855, 24196, 100523, 45622, 18448, 18494, 43825, 23988,
    176371, 206404, 119115, 47331, 212323, 23966, 7486, 105864, 94853, 69265, 69094, 53798, 43663,
    18767, 172743, 76191, 139791, 35876, 33618, 93813, 144395, 43919, 8237, 79195, 27612, 121894,
    2323, 21415, 109730, 70882, 71819, 28055, 48260, 181114, 36441, 19394, 8895, 132814, 70926,
    70698, 144256, 47047, 72328, 206032, 114028, 101203, 110933, 101247, 183992, 80462, 58017,
    121039, 109540, 46097, 238601, 128164, 2892, 144506, 21011, 30640, 66032, 189912, 198342,
    37925, 86567, 22248, 155584, 99268, 38598, 178028, 261394, 257702, 264402, 193052, 253309,
    239438, 270951, 258365, 26005, 16739, 46422, 91779, 165132, 218233]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [18325, 47220, 18361, 42340, 105809, 47279, 132544, 18549, 23966, 214250, 100459, 35974, 85641,
    176241, 43600, 18767, 361, 27319, 142102, 134956, 64021, 64207, 232911, 136, 85530, 71512,
    30828, 141818, 42810, 100523, 188546, 180223, 64163, 200098, 161271, 242242, 74862, 128023,
    69094, 121836, 47724, 149225, 75090, 121870, 88799, 174901, 128068, 211859, 79120, 200344,
    107798, 87317, 246011, 203708, 71842, 100841, 139793, 139791, 211504, 270961, 43164, 19590,
    78987, 206422, 168513, 140000, 139910, 88073, 106305, 135245, 54022, 43919, 105960, 100708,
    135022, 19028, 7892, 24961, 106135, 8895, 69656, 1228, 953, 76997, 64594, 48329, 193995,
    34033, 71819, 180456, 144395, 32852, 176346, 131570, 931, 100769, 133207, 19674, 33618,
    113492, 20253, 77144, 19695, 135250, 94853, 182994, 106539, 77033, 135221, 88880, 34063, 1239,
    36441, 43976, 134827, 48307, 88086, 96137, 165279, 1615, 200410, 129079, 113960, 195569,
    36612, 56573, 77342, 135722, 21288, 218867, 204665, 198307, 142607, 24593, 49236, 206648,
    120979, 101772, 132878, 136056, 26830, 102502, 232708, 177210, 195550, 22058, 69535, 107035,
    120455, 86147, 100283, 84998, 219029, 72328, 218321, 171485, 183628, 206982, 20343, 98897,
    206032, 134552, 25125, 172595, 56552, 112849, 267252, 200918, 36528, 79686, 34461, 108484,
    101498, 20525, 56703, 56154, 2417, 56179, 206265, 31870, 36735, 183992, 106767, 151946,
    109975, 243167, 201027, 83863, 216149, 200743, 172888, 80462, 58009, 96819, 183257, 21769,
    72206, 198761, 86438, 58070, 28810, 89702, 86487, 184456, 175905, 189912, 74233, 198338,
    79565, 214483, 96647, 46166, 151825, 56485, 50521, 4302, 102619, 160100, 2950, 34804, 10607,
    47047, 131838, 78436, 33240, 154587, 140428, 20315, 184160, 142170, 101124, 133692, 128788,
    174889, 128632, 49844, 127752, 110933, 128848, 56117, 56687, 242444, 49959, 206724, 169632,
    149468, 50031, 96665, 160041, 49345, 87690, 89865, 102716, 65790, 149474, 200946, 195714,
    114337, 108624, 4032, 20735, 212631, 72595, 57046, 235281, 180646, 229870, 111440, 141989,
    90298, 142938, 218428, 199623, 86567, 204287, 226751, 22248, 31819, 12833, 66177, 163856,
    76863, 188795, 254436, 181687, 150465, 88134, 113844, 199070, 86075, 180570, 183369, 169976,
    189501, 12886, 220389, 133766, 75199, 211437, 136030, 188374, 80152, 203785, 206833, 11577,
    131756, 25654, 238676, 240932, 240252, 261072, 270979, 271005, 58990, 184744, 252866, 145972,
    218473, 257437, 235811, 169009, 90825, 140947, 142978, 4629, 229552, 271017, 93421, 59397,
    257471, 254566, 149829, 250366, 226097, 59629, 201589, 222943, 143088, 143116, 254470, 185115,
    271038, 38635, 59836, 162494, 180753, 84258, 166936, 256292, 217158, 271052, 81225, 73022,
    195114, 271070, 223033, 91320, 254296, 88506, 268159, 243395, 102982, 111026, 243420, 226196,
    81398, 243449, 212217, 271086, 255031, 155909, 167020, 218610, 51046, 254408, 134290, 243529,
    222660, 152916, 217329, 253041, 158143, 252392, 81746, 75789, 202131, 271091, 39128, 103443,
    202178, 271112, 126184, 39388, 61182, 61187, 81891, 86883, 153280, 235084, 61238, 243648,
    243093, 271123, 81912, 81945, 227659, 216246, 130778, 214613, 143330, 233413, 239136, 147229,
    257702, 147242, 147291, 6221, 243740, 241765, 255198, 34936, 33757, 112680, 158810, 271149,
    204099, 270951, 204134, 148039, 68215, 202793, 73389, 124918, 228771, 224913, 82707, 62232,
    82738, 228797, 138747, 225006, 211160, 240156, 233150, 29389, 153797, 209105, 148164, 202912,
    153824]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [93459, 271163, 225634, 271170, 91432, 271197, 105196, 165871, 271208, 153963, 97940, 217905,
    148371, 84448, 271220, 171287, 63058, 182927, 230758, 46422, 217977, 271233, 254633, 91779,
    165132, 218019, 172580, 74819, 172471, 91906, 163478, 179820, 98433, 179858, 63444, 154290,
    176016, 148901, 83438, 139363, 240175, 204198, 218233, 141663, 42280, 271250, 271274, 118121,
    35296, 244003, 98528, 18123, 41052, 244026, 42788, 53643, 105721, 244047, 245785, 27144,
    76457]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [68799, 42359, 23981, 31127, 27197, 23913, 18578, 43825, 7528, 96066, 70642, 46784, 83679,
    206314, 7463, 41268, 18840, 18494, 78719, 78670, 64042, 43556, 18953, 35957, 43573, 100447,
    150226, 149137, 41251, 53973, 7380, 45762, 109881, 227051, 55037, 85169, 206250, 71827, 94750,
    54831, 198869, 7712, 27499, 26247, 134430, 106084, 169106, 252829, 8989, 19625, 43955, 172743,
    246100, 47555, 200143, 197433, 79099, 200319, 43808, 28036, 71807, 19394, 222097, 8106,
    134971, 46811, 150366, 46521, 19614, 19481, 73729, 211893, 48231, 88560, 43942, 131806,
    150342, 151713, 65499, 69380, 189140, 70900, 24272, 24390, 8960, 194391, 106361, 134498,
    19861, 134539, 159905, 169757, 184076, 27971, 106689, 184113, 25467, 70053, 187652, 102931,
    220338, 95375, 155487, 7674, 36131, 8200, 48090, 74386, 180428, 8016, 46842, 19084, 74970,
    200180, 7867, 21239, 75291, 41414, 161479, 45931, 66273, 125845, 216544, 200501, 214404,
    219535, 26644, 101394, 256061, 49262, 11934, 206521, 161371, 200614, 69850, 98927, 254581,
    198893, 215127, 163921, 80131, 30966, 21784, 2665, 215039, 21837, 83872, 99185, 114540,
    218313, 102606, 20197, 163964, 155672, 200906, 102653, 240808, 129338, 986, 1077, 19059,
    27541, 200204, 54499, 64952, 45918, 114767, 32990, 254379, 2102, 45839, 86033, 200665, 127226,
    48432, 242073, 172662, 55591, 9095, 160469, 119738, 2323, 56100, 197497, 71902, 212709, 74750,
    141937, 48739, 200592, 182489, 89169, 156404, 69796, 21491, 49975, 149566, 88994, 230932,
    161584, 144460, 12000, 249778, 87456, 162056, 163846, 12921, 114335, 50173, 50189, 10329,
    95245, 114809, 200857, 140350, 37897, 71286, 21034, 154839, 58406, 136220, 149724, 44774,
    85041, 136744, 177237, 237277, 28928, 177490, 223665, 134048, 201186, 170211, 145949, 222555,
    262808, 220092, 13697, 166772, 14096, 81104, 254621, 204484, 244604, 155717, 185145, 157753,
    252971, 141133, 244611, 33414, 270704, 133919, 194813, 205717, 253057, 14925, 196573, 231960,
    15201, 178692, 255102, 218726, 271292, 197902, 253109, 253150, 116557, 39897, 108827, 124894,
    202829, 221604, 40288, 31310, 141529, 254536, 192173, 243005, 213760, 217866, 203008, 97934,
    17068, 40576, 87034, 95724, 91773, 253652, 139187, 253710, 253726, 254517, 240612, 159669,
    18173, 203526, 139588, 193202]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [16, 74659, 134906, 47232, 18796, 74711, 205343, 88756, 118291, 182411, 53890, 68889, 105919,
    63895, 188222, 78739, 8118, 100948, 64503, 176264, 189708, 24957, 34426, 24413, 36160, 167938,
    194408, 64776, 44108, 100695, 69220, 27511, 65135, 211966, 188971, 20819, 58667, 96519, 71279,
    63989, 19831, 26285, 21222, 142374, 79627, 183404, 74062, 48623, 108547, 161986, 136793,
    77628, 215199, 200838, 176958, 57381, 42705, 254862, 270771, 201721, 252994, 14875, 217386,
    213155, 241464, 15418, 233281, 110475, 161184, 62287, 255283, 199931, 105337, 209362, 163549,
    94576]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [74659, 87178, 121800, 74836, 142309, 33510, 74711, 47232, 78725, 73598, 47331, 206488, 182411,
    47403, 219444, 189708, 68889, 8236, 54370, 70746, 188324, 27200, 182293, 89018, 189634, 24956,
    8334, 44108, 100233, 64503, 86002, 211072, 63989, 53921, 24238, 99743, 8118, 86054, 108547,
    176881, 160661, 194433, 183289, 19831, 26285, 25028, 24567, 100948, 48213, 48343, 181105,
    118425, 24413, 21222, 231215, 70818, 106028, 129100, 177253, 151919, 48623, 214442, 79503,
    220498, 58667, 215199, 107917, 57036, 200838, 96519, 177160, 98836, 201011, 204299, 252994,
    22652, 51577, 62287, 253930, 153974, 171301, 148611, 175331]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 90, 134906, 18792, 74711, 88756, 35916, 47331, 26215, 105919, 41235, 189708, 105899, 63895,
    53890, 47403, 24957, 34426, 200273, 78739, 24238, 64776, 8118, 118425, 69222, 27612, 94712,
    211952, 177253, 136793, 219478, 96519, 232987, 54946, 19831, 26287, 48343, 70818, 8717,
    200433, 79627, 183404, 151919, 119983, 161986, 2678, 154691, 66996, 34754, 42705, 234120,
    99413, 137471, 137751, 14875, 233009, 213155, 241464, 147268, 271304, 110475, 124696, 252721,
    270794, 255283, 139039, 199931, 105337]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [90, 74659, 87178, 35440, 47232, 73548, 73598, 27200, 47403, 35916, 78725, 105899, 206488,
    219444, 47331, 189708, 105919, 70882, 64776, 182293, 68889, 24138, 89018, 44622, 189634,
    53890, 24957, 8334, 27612, 226958, 41235, 76794, 182496, 92472, 199592, 107917, 66996, 232987,
    183291, 34426, 99743, 68945, 48343, 118425, 223109, 225979, 8717, 190500, 200433, 86002,
    168562, 101959, 177253, 86054, 151919, 101203, 214442, 49154, 34193, 140216, 203812, 231534,
    267949, 164210, 215199, 58699, 28749, 129568, 271304, 161184, 62287, 270794, 265913, 139039,
    99697, 175331]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [87178, 35440, 68799, 90, 107635, 74659, 31127, 27197, 47232, 74680, 7528, 7463, 27200, 47403,
    64093, 18840, 200, 70642, 43825, 43573, 18494, 74836, 139715, 73548, 83679, 64046, 68925,
    43558, 46784, 96066, 180233, 149151, 18953, 41270, 78670, 47331, 24956, 53973, 7380, 35957,
    73598, 45762, 89018, 206488, 219444, 24138, 109881, 8236, 55037, 78725, 7712, 252829, 227051,
    189634, 189708, 7745, 26247, 8334, 36129, 183289, 19284, 106084, 200143, 27499, 46521, 182496,
    19625, 200319, 92472, 176484, 68945, 64534, 132814, 231215, 222097, 189486, 134498, 69380,
    44622, 142142, 70900, 1077, 54944, 99743, 92613, 24567, 223109, 43942, 79099, 19614, 134539,
    69796, 144359, 106300, 54815, 48090, 24390, 181105, 118425, 19394, 74970, 134971, 244725,
    219508, 41414, 223413, 254226, 206549, 113991, 36513, 71043, 214404, 79446, 55699, 92869,
    194433, 199592, 215127, 231534, 80131, 3482, 77634, 70053, 142223, 219087, 22089, 102592,
    20197, 200906, 102652, 155487, 1056, 106514, 109859, 27541, 206390, 8200, 200204, 48343,
    46842, 180300, 47555, 46811, 46855, 190500, 45918, 254379, 181655, 66273, 9067, 86002, 125845,
    48432, 190704, 172532, 169757, 200520, 86054, 145052, 151919, 79409, 9095, 109527, 2323,
    56100, 71902, 212711, 49154, 176908, 140220, 19811, 89205, 182489, 88994, 203812, 162056,
    163846, 214464, 50189, 219308, 163921, 267949, 136003, 215199, 107917, 136844, 200857, 216740,
    200976, 187652, 114540, 58406, 11611, 203878, 66069, 149724, 120700, 177490, 129568, 267224,
    59408, 137421, 204484, 155717, 133919, 253057, 14925, 233028, 260432, 271313, 267243, 253109,
    39897, 52469, 52598, 271329, 62287, 253417, 40288, 31310, 141529, 82792, 243005, 29424,
    163018, 205611, 40576, 171301, 91773, 225276, 18173, 175329, 163635]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [42359, 70708, 24018, 121800, 23981, 54831, 41251, 94750, 182411, 212306, 188324, 19481, 24496,
    68889, 246100, 141860, 100447, 94336, 21239, 33069, 99185, 163964, 53921, 88560, 26285, 25028,
    64776, 85169, 114767, 55429, 194248, 11934, 86420, 98836, 155672, 201011, 240808, 145949,
    222555, 254264, 13697, 166772, 158148, 254536, 203287, 253710, 193202]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [23899, 70708, 24018, 74704, 7346, 41251, 18860, 31337, 7519, 212306, 19480, 203635, 182411,
    36453, 24170, 24496, 68889, 194031, 27612, 226958, 184587, 26285, 64776, 94336, 85169, 54938,
    21239, 46026, 33069, 63989, 53921, 88560, 25028, 120801, 74422, 9541, 87652, 155622, 233348,
    225993, 66032, 58795, 195858, 145949, 222555, 254264, 33414, 253710, 193202]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [23913, 24018, 23981, 41251, 26268, 105919, 54831, 105899, 108199, 36453, 139883, 68889, 70882,
    194031, 27612, 168562, 58017, 226958, 141860, 206404, 8717, 21239, 56986, 99185, 66992,
    163964, 48231, 83785, 85169, 100242, 114767, 1904, 9725, 155385, 28749, 127926, 66032, 155672,
    57626, 134048, 81104, 254621, 205717, 138713, 254536, 268445, 193202]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [23899, 23913, 24018, 74704, 7346, 18860, 108199, 31337, 105919, 19480, 105899, 34493, 24496,
    70882, 194031, 27612, 226958, 168562, 184587, 26285, 85685, 85169, 142352, 54938, 33069,
    99185, 181440, 19173, 141860, 206404, 114767, 74422, 2379, 9725, 87652, 155622, 80078, 89984,
    58017, 66032, 218442, 251230, 254264, 67857, 138713, 254536, 223264, 163626, 193202]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [214866, 87178, 68799, 42359, 23981, 90, 31127, 23913, 27197, 7528, 206314, 43825, 35916, 18494,
    41235, 68862, 7463, 105919, 43558, 47403, 150226, 43573, 149137, 205343, 134929, 105899,
    189710, 24138, 206488, 54371, 219444, 47331, 76794, 144245, 182496, 198869, 134430, 19328,
    8717, 54831, 19394, 7908, 134498, 24340, 53890, 109881, 150342, 85169, 43816, 70882, 28036,
    24238, 48260, 8016, 128728, 106361, 43685, 78939, 19173, 48343, 27612, 83785, 210529, 188952,
    27499, 168562, 66203, 24272, 132814, 64952, 79586, 184076, 136793, 69380, 231534, 2665, 58017,
    93968, 44622, 169883, 66996, 1077, 19059, 34426, 19545, 25050, 74970, 85216, 45918, 114753,
    161479, 222019, 101959, 216544, 177253, 210926, 55591, 119937, 101203, 128829, 199843, 1904,
    69796, 155385, 10300, 161371, 76353, 204585, 12921, 267949, 4132, 200857, 28749, 220533,
    220338, 20196, 102653, 986, 20259, 8200, 190500, 75291, 254379, 72132, 79627, 125845, 200663,
    55620, 151919, 163875, 56640, 9095, 161971, 136427, 34193, 257114, 140216, 182489, 21491,
    161584, 219478, 37089, 112060, 87456, 98927, 198893, 80131, 129362, 161814, 229742, 206079,
    26901, 37897, 25492, 86505, 99185, 71286, 154691, 37511, 26968, 149724, 41830, 163964, 112384,
    155672, 119782, 136744, 232987, 129338, 240266, 271355, 222559, 262808, 220092, 99413, 90932,
    81104, 254621, 241219, 155717, 73025, 137751, 238988, 50986, 239017, 212291, 119680, 205717,
    213149, 193463, 86836, 207995, 213155, 202157, 270859, 6012, 254141, 215355, 271304, 193052,
    230396, 160822, 158930, 271361, 270794, 16795, 265913, 82868, 254536, 243005, 239738, 192203,
    139039, 264027, 68421, 244262, 40576, 109345, 91773, 197171, 159411, 271377, 99697]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [26162, 18578, 74711, 78719, 41251, 24957, 83679, 100447, 139883, 96066, 35957, 24934, 18953,
    64042, 41268, 53973, 119884, 200319, 78670, 200273, 26247, 42430, 79099, 19625, 19481, 8960,
    1298, 69222, 79195, 47559, 200143, 134971, 94750, 140284, 71807, 26287, 48074, 54360, 48090,
    24390, 200180, 200433, 41414, 169757, 49262, 58699, 70053, 231556, 136767, 3949, 211893,
    36131, 74386, 74689, 43991, 194391, 94712, 172743, 142374, 32990, 45931, 45839, 183404,
    242073, 197606, 218367, 119983, 21415, 71902, 26644, 113216, 101580, 256061, 200592, 12000,
    254581, 125928, 162056, 163846, 30449, 50189, 163921, 122272, 101711, 21784, 2678, 154839,
    102606, 42705, 200910, 107084, 2962, 216492, 251180, 170211, 13697, 157753, 233009, 116557,
    202829, 31310, 192173, 95622, 17068, 118081, 254517]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35440, 24018, 18578, 18840, 27200, 108199, 43541, 83679, 41251, 24957, 78719, 35957, 18953,
    78725, 139883, 182293, 100447, 45762, 41270, 200319, 64042, 27255, 96066, 183291, 26247,
    111939, 134971, 252829, 131806, 200143, 79099, 19625, 65499, 180270, 71807, 48090, 43942,
    222097, 180300, 47555, 211559, 134539, 41414, 184113, 120655, 70053, 102592, 70900, 36131,
    43955, 99743, 24567, 223109, 46842, 226958, 200180, 206404, 32990, 45839, 127226, 218367,
    21415, 256415, 71902, 26644, 49154, 9725, 135903, 156404, 88994, 12000, 69450, 162056, 163846,
    50189, 163921, 122272, 164210, 200839, 44698, 66032, 11696, 200906, 155487, 13170, 267224,
    157753, 253057, 253150, 209029, 16739, 138713, 31310, 141529, 17068, 254517]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26162, 35440, 30250, 182293, 76755, 24957, 27255, 18864, 41251, 7486, 35876, 100447, 53973,
    18953, 210859, 144256, 139883, 71491, 79099, 24934, 119884, 45630, 93813, 200273, 42430,
    180270, 74711, 108199, 47559, 26255, 200143, 18448, 69265, 48090, 74689, 64448, 106150, 1298,
    69222, 175883, 41414, 45931, 86339, 36131, 48074, 99743, 100883, 8962, 214319, 48047, 223109,
    94712, 65435, 154514, 206404, 200433, 80286, 133815, 183404, 9573, 218367, 26644, 9725,
    119157, 12000, 163902, 254581, 125928, 159954, 162056, 101711, 140284, 44698, 260097, 66032,
    216668, 57476, 71106, 200910, 50564, 107084, 99268, 170211, 97132, 238943, 146521, 261394,
    207748, 219950, 14875, 233009, 116557, 16739, 229150, 7224, 118081, 261998, 29562]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [107635, 30250, 35440, 47254, 43541, 35876, 83679, 24957, 27255, 78725, 139883, 96066, 176271,
    35957, 71491, 119884, 183291, 45630, 18448, 7486, 69222, 79099, 200319, 108199, 35427, 220041,
    47952, 47559, 134971, 211559, 34492, 180270, 18776, 48090, 24567, 64448, 106150, 180300,
    100826, 206404, 41414, 120655, 86339, 184587, 102592, 68928, 74386, 48047, 223109, 222097,
    175883, 219508, 32990, 133815, 10716, 189380, 127226, 2379, 9725, 237258, 119157, 69450,
    163894, 50189, 154769, 73821, 174989, 122272, 140284, 260097, 66032, 57476, 155581, 120121,
    11696, 200910, 50564, 31005, 199084, 251180, 177554, 254786, 59345, 259074, 72899, 253057,
    14875, 233009, 169341, 116557, 209029, 16739, 167627, 83492, 29562]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [87178, 30250, 35440, 107635, 90, 24018, 23913, 27197, 27255, 7463, 200, 31337, 181440, 47403,
    35427, 63939, 27200, 24157, 73548, 43541, 83679, 45630, 139715, 105919, 96066, 47293, 47427,
    47331, 78725, 105899, 24138, 139883, 35394, 180233, 35957, 229726, 219444, 206488, 182496,
    189634, 134498, 200319, 108199, 183291, 226958, 259992, 33657, 24340, 100510, 71807, 48343,
    31501, 76263, 211559, 107649, 108132, 79099, 72112, 180270, 25050, 222097, 180300, 7745,
    134975, 206404, 70882, 181290, 19545, 54831, 181103, 109881, 131806, 27612, 109491, 168562,
    136701, 986, 100872, 70906, 19394, 46842, 94712, 19173, 75291, 222019, 65499, 155385, 169883,
    66992, 184587, 102592, 232987, 71656, 77452, 19059, 27541, 24567, 43942, 27570, 219508,
    114767, 72132, 145052, 267269, 25160, 49154, 9725, 34201, 9252, 69796, 204577, 131940, 194433,
    114335, 45867, 231534, 267949, 10329, 56986, 58017, 200839, 11496, 26936, 99185, 26960,
    181368, 120121, 11696, 92656, 20259, 92613, 48090, 223109, 190500, 200463, 32990, 254379,
    9067, 86002, 133815, 125845, 10716, 189380, 74422, 48540, 86054, 151919, 101203, 79409,
    168272, 109527, 2379, 212182, 79446, 176908, 165460, 112236, 176633, 88994, 144460, 219478,
    87652, 239838, 79849, 98927, 94173, 50189, 219308, 89984, 163921, 122272, 58676, 107917,
    212671, 206079, 80556, 34245, 260097, 216740, 37897, 187652, 66032, 136235, 149716, 46978,
    67122, 155487, 256426, 238712, 207166, 177554, 129568, 129597, 201196, 254786, 267224, 72899,
    229919, 72918, 13716, 157691, 180734, 141034, 137421, 157753, 271399, 203948, 130230, 39044,
    253057, 14925, 252605, 246161, 169341, 215355, 124283, 232372, 188043, 270794, 209029, 16739,
    138713, 271410, 16795, 31310, 265913, 159024, 82868, 138892, 254536, 139039, 52925, 243873,
    268445, 62614, 29424, 163018, 176061, 40576, 141585, 139186, 183536, 139352, 99697, 63633,
    159709, 163630]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [74659, 64093, 18840, 46784, 64042, 74680, 26268, 31127, 24956, 47232, 23981, 74836, 7528,
    149137, 73598, 43558, 43825, 89018, 18494, 43685, 68799, 53890, 1077, 68945, 78939, 189486,
    200143, 100826, 106084, 252829, 69380, 83785, 74970, 154524, 26247, 134539, 41414, 2117, 1904,
    92869, 200906, 36129, 8200, 47555, 85169, 45918, 66273, 200665, 199843, 71902, 163846, 2665,
    129362, 127926, 114540, 58406, 20197, 163964, 155672, 102653, 120700, 271355, 123017, 81104,
    254621, 205717, 218980, 141527, 205611, 91773, 99681, 18173]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27180, 74659, 45753, 64093, 18840, 23899, 71491, 205929, 31127, 64042, 19045, 74704, 47232,
    24956, 74680, 74836, 176271, 53789, 43825, 19755, 141860, 69536, 46784, 73598, 200135, 100826,
    252829, 64988, 68799, 149151, 18494, 1077, 881, 19284, 74970, 231215, 154524, 46811, 134539,
    2117, 140179, 80078, 26203, 106514, 36129, 8200, 68945, 24390, 194031, 47555, 142352, 54938,
    41414, 66273, 200555, 192819, 92869, 12092, 203865, 218442, 155581, 20197, 90471, 271355,
    123017, 218980, 110653, 246301, 255467, 267330, 18173]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47254, 45753, 43038, 214866, 19045, 35876, 69536, 71491, 23981, 43825, 18616, 18494, 176271,
    68799, 128728, 19755, 43685, 154524, 188952, 134929, 149137, 189710, 180337, 73598, 106150,
    47559, 175883, 43558, 74970, 31456, 24442, 41414, 2117, 140179, 155522, 50639, 66928, 48187,
    69265, 64448, 48047, 83785, 27499, 85169, 64988, 85216, 171488, 200663, 1904, 74482, 2669,
    129362, 50564, 102653, 259074, 81104, 254621, 205717, 207995, 264027, 246301, 83492, 99681,
    267330, 29562]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27180, 47254, 74659, 45753, 43038, 214866, 23899, 35876, 24170, 19045, 71491, 74704, 69536,
    18616, 141860, 53789, 176271, 19755, 149151, 74836, 180337, 73598, 252829, 64988, 134929,
    24390, 47559, 150361, 24442, 2117, 140179, 203865, 66928, 189710, 1056, 858, 48187, 69265,
    192638, 64448, 175883, 142352, 171488, 192819, 149428, 190745, 57784, 50639, 12092, 72447,
    74482, 222469, 216193, 129362, 71253, 72720, 218442, 20197, 90471, 197722, 123017, 262187,
    146465, 221642, 68391, 154027, 246301, 267330, 29562]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [32779, 26162, 132544, 74660, 18386, 78322, 214866, 119115, 35916, 78670, 139883, 18448, 71491,
    47331, 24934, 53798, 193267, 77044, 64151, 76755, 53855, 33983, 119884, 41235, 85558, 64217,
    68925, 85122, 41251, 7486, 118291, 43600, 100466, 35974, 68866, 29659, 53937, 45622, 193263,
    48060, 84964, 8200, 150342, 154574, 54173, 19432, 29813, 132778, 131817, 74989, 43156, 263774,
    214319, 47573, 33231, 128707, 127046, 109197, 70789, 8171, 85823, 74689, 64448, 176284,
    233595, 7777, 24326, 27499, 121894, 31409, 183869, 135221, 111210, 175883, 105986, 149176,
    28055, 93813, 8237, 64937, 242242, 29768, 237232, 190454, 88375, 25087, 210859, 210529,
    180380, 48116, 66203, 36441, 54578, 223109, 113189, 180355, 100657, 204548, 8688, 36334, 8329,
    8446, 1239, 70926, 26388, 79120, 19373, 48090, 135250, 48213, 48047, 24567, 106321, 48260,
    74182, 135697, 152191, 77342, 183404, 190500, 160029, 3006, 21254, 1615, 56552, 180556,
    135742, 36528, 258106, 109398, 10046, 145052, 55620, 151919, 242413, 168373, 119983, 56119,
    135539, 136427, 79300, 194040, 164807, 8744, 84998, 135369, 165404, 72356, 171962, 80286,
    134552, 242258, 206548, 114014, 154707, 3146, 151768, 128750, 88122, 134804, 163790, 215105,
    176996, 9573, 28124, 21386, 26644, 49959, 163823, 145006, 35656, 188982, 69822, 199573,
    220179, 237040, 161419, 114052, 149468, 163894, 133261, 258673, 243196, 69904, 74546, 102393,
    66887, 260816, 86469, 162097, 80174, 142919, 121728, 169891, 55838, 9039, 144140, 30598,
    128121, 65108, 260801, 172670, 156644, 27938, 114207, 101247, 101387, 2456, 66419, 20565,
    109674, 161399, 9252, 56731, 101597, 46048, 183992, 21499, 9794, 161584, 145607, 92824,
    240758, 50623, 108603, 125928, 113397, 145661, 197641, 80354, 128106, 114381, 2566, 21672,
    93009, 184429, 10423, 58165, 37342, 94438, 90168, 136126, 223479, 4213, 238507, 44674, 206926,
    145474, 212266, 145774, 110173, 129468, 114545, 155392, 38036, 37925, 84128, 50927, 80612,
    136736, 32892, 10160, 80348, 119988, 86207, 145175, 157042, 96706, 56923, 195002, 189952,
    237103, 37191, 159980, 11240, 155662, 156967, 3390, 21648, 140256, 177132, 34660, 109730,
    187587, 56986, 3451, 140714, 58017, 169726, 127926, 12408, 41728, 121031, 136528, 133292,
    149535, 106994, 183642, 57287, 120658, 25426, 76891, 30640, 97025, 94958, 135582, 67021,
    90320, 98855, 136691, 90366, 58470, 151829, 11721, 4262, 50532, 145559, 119782, 31981, 12818,
    222923, 195558, 194969, 65552, 165288, 10906, 190195, 154680, 44507, 190812, 151513, 92994,
    89338, 86285, 49558, 50342, 96409, 102220, 112981, 96839, 136813, 10355, 197664, 50836, 31736,
    209953, 86517, 119718, 233370, 240796, 114733, 120139, 93212, 50564, 11802, 49735, 240808,
    99268, 50591, 114856, 238696, 240874, 238710, 177509, 271432, 240959, 244376, 240979, 240242,
    233892, 75449, 97144, 271454, 271463, 184753, 241046, 219742, 233993, 182642, 241068, 241075,
    241097, 271483, 86672, 97261, 97267, 170342, 177602, 97317, 177621, 173596, 115372, 133380,
    13760, 260281, 260878, 204819, 137159, 119459, 207421, 129810, 157572, 244854, 146315, 197807,
    27002, 157658, 271492, 241212, 271508, 123311, 170655, 217100, 178005, 81108, 97706, 178028,
    155717, 261371, 154948, 240334, 257519, 97804, 137606, 271535, 241283, 155807, 115579, 60019,
    91320, 261394, 201880, 241315, 22653, 128291, 178217, 152819, 32141, 14568, 243466, 103168,
    271543, 224148, 237370, 173015, 108407, 271557, 115798, 118683, 263362]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [271580, 271595, 5257, 155134, 225807, 222951, 241352, 265391, 158100, 118765, 271601, 103365,
    14739, 222676, 263394, 25839, 265163, 213141, 14830, 250516, 241407, 170887, 118791, 193001,
    213155, 270859, 60784, 245039, 103561, 34856, 213240, 103571, 124101, 264635, 29140, 178665,
    238257, 234242, 265188, 67733, 130671, 61210, 271623, 232563, 265204, 241484, 224573, 271639,
    271658, 175720, 15496, 241532, 143389, 232074, 264402, 191801, 271678, 23160, 143456, 121659,
    246196, 257717, 51941, 271693, 147338, 162571, 260762, 112575, 250126, 241610, 150045, 241616,
    242183, 82195, 113051, 168445, 104062, 116585, 253168, 104136, 260789, 241648, 158678, 241695,
    241702, 191859, 202465, 147754, 233434, 271705, 138227, 264728, 190064, 238132, 33145, 116934,
    42069, 39886, 138320, 121347, 259320, 23203, 104604, 190364, 143608, 226369, 259358, 111068,
    117135, 138459, 147988, 230468, 118954, 270951, 23270, 131172, 188058, 269921, 270794, 155272,
    188479, 198051, 241798, 264772, 240148, 241812, 264345, 233583, 233150, 109321, 186730,
    228161, 229308, 271724, 248613, 117458, 148198, 271740, 264045, 241881, 151329, 17009, 168812,
    198287, 241919, 35112, 213835, 62782, 91571, 241923, 84504, 231172, 263633, 148438, 17225,
    271751, 53189, 117687, 150181, 17344, 255358, 125283, 188497, 235405, 42164, 87035, 87040,
    40607, 91779, 165132, 148648, 143833, 95729, 63221, 198137, 150221, 263744, 261859, 17588,
    203336, 151401, 107527, 159486, 239779, 125530, 163390, 270925, 194762, 187168, 179722,
    248882, 218159, 183536, 241957, 163549, 198419, 261998, 92243, 198221, 271764]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [16, 18321, 63853, 68765, 23878, 68782, 42359, 42336, 23981, 232911, 204270, 43556, 193380,
    205343, 100510, 73528, 24035, 43621, 68894, 47317, 41268, 18428, 105864, 200076, 68844, 36003,
    105919, 74711, 183671, 7567, 43663, 27260, 188222, 70664, 53890, 47595, 175498, 43051, 111923,
    77083, 210544, 225944, 135092, 163720, 8780, 83709, 85206, 109881, 119336, 225924, 139987,
    121924, 27861, 32829, 47403, 1187, 24621, 26255, 125745, 220165, 76191, 54781, 135211, 48231,
    26287, 106104, 127186, 43090, 43816, 33909, 20253, 73729, 133209, 1139, 131570, 26350, 87410,
    48074, 100883, 94712, 161986, 26434, 1228, 54405, 200273, 100948, 107740, 8962, 34078, 54499,
    79199, 112857, 108300, 35632, 24795, 212564, 161771, 36944, 244749, 163921, 169844, 102555,
    183843, 48132, 134232, 34063, 190245, 198869, 21222, 64952, 85760, 245814, 232958, 114028,
    200495, 120580, 194248, 113367, 56039, 49028, 109169, 101229, 136793, 113216, 145700, 140701,
    183028, 10400, 72235, 109764, 65947, 162087, 216706, 106986, 93130, 41782, 79565, 28869,
    58772, 88220, 22180, 76612, 80247, 112384, 12755, 155584, 140389, 125891, 231600, 285, 36123,
    69187, 204402, 1254, 43918, 69220, 200433, 85936, 218303, 151060, 65471, 128908, 169088,
    79586, 114753, 183307, 9343, 79669, 112872, 142771, 106581, 127917, 47090, 48597, 111998,
    136412, 56640, 199843, 166134, 101518, 9724, 88385, 94802, 20614, 113779, 57996, 231054,
    86365, 95173, 72518, 140284, 237994, 126031, 89532, 42651, 244570, 106274, 93091, 96922,
    57201, 172159, 11520, 99184, 21011, 57393, 71286, 98825, 36824, 80578, 136289, 93189, 59887,
    269003, 99523, 73022, 59954, 166247, 60076, 137751, 271790, 262997, 14875, 185616, 51484,
    247444, 118845, 111747, 265234, 171032, 260692, 264267, 158385, 61091, 223222, 81912, 75859,
    185957, 248484, 180917, 270459, 208717, 164455, 189328, 138252, 260907, 196801, 252713,
    247108, 33753, 197976, 263176, 198678, 244460, 75942, 62064, 160262, 169375, 251663, 110601,
    155248, 202819, 217821, 16851, 180987, 156142, 181003, 128507, 192117, 52801, 215442, 32598,
    243020, 199935]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [68824, 31147, 27189, 111626, 128596, 87178, 236, 312, 24370, 139770, 88756, 105881, 68804,
    150226, 7528, 127168, 41280, 64371, 204505, 36160, 108, 47427, 180273, 211893, 665, 42394,
    192583, 135245, 26452, 34426, 28307, 131518, 134430, 151488, 215963, 200663, 69748, 28891,
    18522, 77452, 54823, 131641, 7699, 101437, 118584, 77608, 80660, 95275, 190309, 12527, 72772,
    136767, 70271, 130475, 5730, 130574, 6526, 259842, 62015]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [27189, 23913, 111626, 87178, 88756, 120566, 68804, 312, 19328, 150226, 204505, 7528, 180273,
    53973, 19173, 64371, 199252, 109140, 36160, 665, 48329, 112143, 182423, 131518, 139967,
    229660, 31524, 108, 35876, 43573, 18522, 36131, 135245, 34426, 43991, 83785, 134430, 8490,
    200663, 128829, 174989, 42394, 77452, 54823, 111320, 76577, 10642, 216674, 109584, 56014,
    197606, 41486, 218367, 219535, 184076, 118584, 190309, 12527, 229769, 34754, 158122, 233542,
    130475, 245878, 51868, 164080, 40045, 247227, 188459, 245346, 172460]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [68824, 31147, 111626, 128596, 63819, 24077, 68804, 24370, 88756, 183191, 71702, 94120, 127168,
    36160, 35418, 181468, 64371, 190389, 131518, 74376, 35876, 109140, 45783, 200663, 28891,
    24216, 112143, 151488, 19585, 69327, 215963, 69748, 174989, 126080, 136767, 41280, 182423,
    111320, 221992, 76577, 1421, 46540, 101437, 216674, 106656, 90013, 258497, 25395, 126044,
    190309, 120077, 41770, 56441, 96951, 129300, 78598, 247823, 164088, 6526, 259842, 46308,
    62015, 188459, 247903, 159056]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [43039, 27189, 63819, 87178, 142103, 100523, 24077, 33510, 68804, 71702, 64207, 41280, 35418,
    8396, 8548, 35876, 181468, 78773, 999, 128053, 190389, 94120, 182423, 54823, 83785, 229660,
    19585, 845, 181578, 133974, 112924, 96570, 136767, 48099, 77452, 112143, 168483, 94337,
    111320, 221992, 76577, 54785, 10642, 216674, 128829, 10817, 141934, 90013, 258497, 174989,
    238606, 56441, 129300, 34754, 78598, 231336, 215230, 164664, 196499, 164088, 259842, 46308,
    186515, 188459, 16772, 245567]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30250, 42359, 76175, 87178, 23981, 134929, 204270, 7463, 35876, 105899, 205343, 200076, 64207,
    105864, 85594, 134770, 43051, 47351, 105919, 53890, 68844, 18864, 322, 83709, 83692, 47514,
    69104, 8396, 135211, 34426, 47685, 176359, 36301, 20253, 111923, 36187, 113614, 175490, 19129,
    33997, 8962, 18607, 109881, 71585, 210544, 176371, 19173, 203664, 79209, 219444, 32829, 74711,
    43918, 79195, 74862, 18901, 76191, 229660, 131523, 121924, 43816, 92479, 8717, 1187, 54831,
    111320, 36051, 92656, 112141, 48074, 1228, 48278, 144395, 1298, 181114, 27612, 183799, 121836,
    144906, 194381, 131570, 87410, 43976, 100883, 92435, 144256, 180428, 69222, 94712, 83785,
    65435, 131374, 26255, 85169, 9358, 68983, 134819, 132814, 108219, 46878, 10642, 211576, 48936,
    163800, 27823, 142142, 200273, 55001, 76577, 100632, 78436, 65471, 45918, 79586, 55874,
    247998, 149347, 36521, 245814, 227076, 108300, 181687, 200555, 112924, 109169, 56154, 36944,
    140633, 151798, 141934, 84057, 80434, 183028, 109540, 38030, 96558, 93130, 236924, 58339,
    184456, 102555, 87346, 1254, 128728, 35572, 44114, 200433, 85216, 151060, 244725, 114753,
    20315, 135451, 76863, 2192, 101959, 169940, 120580, 161526, 133976, 141888, 56039, 219535,
    136793, 155385, 212427, 106789, 76353, 92856, 120513, 87456, 145165, 94173, 189874, 65853,
    145671, 50696, 50202, 89942, 106847, 145360, 232702, 177100, 258497, 174989, 89532, 229852,
    128549, 65947, 195660, 99160, 120081, 182313, 144506, 58287, 20965, 41527, 201084, 21011,
    220533, 229769, 166421, 26968, 149716, 67026, 41830, 66112, 79565, 96033, 106477, 112384,
    4302, 218303, 9877, 73652, 101118, 190693, 114028, 242073, 134441, 101191, 48597, 136402,
    41486, 166134, 161971, 48654, 239805, 9777, 160057, 112060, 119157, 28206, 145338, 159964,
    215495, 198466, 66567, 77567, 184335, 165531, 66619, 200808, 86091, 256077, 215516, 93902,
    169671, 87208, 156784, 44528, 231054, 46089, 140284, 145700, 247410, 140315, 112343, 169844,
    96922, 136632, 10491, 11584, 97004, 218428, 198342, 44788, 38053, 110897, 180681, 195843,
    128178, 197722, 77830, 93244, 271800, 58936, 122843, 170211, 240266, 58990, 172936, 241016,
    157187, 259069, 152439, 90640, 170259, 242486, 172944, 146109, 271814, 4759, 218522, 99781,
    251303, 157558, 238837, 201520, 260324, 59798, 146418, 162494, 207639, 271824, 271052, 5003,
    265694, 216233, 164664, 168700, 137751, 172813, 146749, 214971, 231785, 271848, 76922, 248394,
    262997, 14875, 170968, 39223, 118845, 15112, 270722, 181990, 245093, 231924, 248484, 121761,
    6047, 61522, 82159, 248525, 52049, 271868, 271880, 15826, 202434, 271889, 232321, 239341,
    247227, 265283, 198021, 188459, 82705, 221558, 251717, 186617, 105017, 156142, 159056, 138950,
    213713, 52801, 156227, 7224, 139039, 259454, 206223, 271163, 240127, 148337, 91544, 17044,
    164500, 262466, 225091, 242613, 95676, 159270, 271911, 163112, 98044, 268811, 164536, 182927,
    105307, 17439, 243020, 110783, 17498, 245567, 125409, 63266, 240553, 108913, 240575, 230791,
    270941, 218233, 100415]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [16, 18321, 63853, 68765, 68782, 31127, 27189, 23913, 120566, 68894, 73528, 100510, 193380,
    232911, 7528, 7567, 163720, 43556, 41268, 27319, 53973, 47595, 139967, 47403, 19328, 211859,
    150226, 149137, 188222, 48231, 125745, 144245, 128068, 43573, 18522, 43621, 118366, 73729,
    1139, 48003, 134232, 106361, 131518, 46776, 108, 18551, 36003, 183843, 48329, 168483, 54405,
    100948, 107740, 43991, 18975, 85658, 216544, 101229, 161986, 163921, 72235, 106986, 155584,
    986, 36123, 69187, 26350, 19059, 36131, 135245, 182423, 190245, 77033, 64406, 127186, 64952,
    225944, 131488, 195484, 242307, 200663, 216674, 163875, 142513, 218367, 164376, 199843, 24765,
    24795, 184076, 101518, 9724, 122440, 184097, 3394, 118584, 11272, 109764, 99169, 99185, 57393,
    80578, 80247, 12755, 3949, 215230, 60037, 60076, 158122, 247444, 245878, 197976, 244460,
    169375, 175822, 202819, 180987, 243005, 246071, 32598, 222082, 91742, 172460, 260664, 125569]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 18325, 63853, 31127, 68799, 68782, 27189, 90, 107635, 47279, 23913, 120566, 47403, 24136,
    7528, 27319, 43573, 7563, 232911, 100523, 24196, 100447, 41268, 168513, 149137, 19328, 128068,
    42340, 150226, 47595, 70698, 9012, 144245, 229702, 23966, 188222, 94853, 125759, 139783,
    43558, 48231, 135245, 48003, 27433, 119263, 18551, 189710, 133207, 33618, 101357, 114448,
    18767, 986, 36123, 100769, 48329, 78926, 77033, 127186, 32852, 64952, 46776, 72328, 163875,
    218367, 164376, 199843, 56703, 184076, 140216, 3394, 118584, 30956, 90063, 229742, 169740,
    72235, 99133, 99185, 71286, 98825, 220338, 100283, 155584, 97682, 32093, 215230, 214527,
    60037, 60780, 127735, 271361, 254536, 210480, 243005, 246071, 32598, 159411, 253692, 40733,
    125569]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 18321, 63853, 43039, 68765, 68782, 27189, 63819, 33510, 24077, 142127, 70664, 100523,
    193380, 47317, 18428, 7567, 41268, 183671, 77083, 78773, 88344, 180301, 43558, 73528, 181468,
    43621, 189710, 47595, 48132, 48231, 242710, 119263, 188222, 47403, 199818, 74376, 54785,
    43663, 1139, 32939, 85658, 54332, 8548, 36003, 48099, 73729, 133209, 65398, 26350, 134232,
    27435, 168483, 221992, 125759, 131488, 19585, 194248, 10775, 95200, 2898, 57393, 36123, 69187,
    183843, 24557, 78926, 131836, 176611, 128904, 169088, 44366, 242307, 76237, 232958, 216674,
    48532, 47090, 111998, 101229, 49202, 3394, 12313, 100315, 72235, 162087, 106986, 207025,
    177225, 98825, 129300, 34749, 76612, 80578, 155584, 231600, 78590, 260376, 59954, 166247,
    215230, 81305, 60076, 116037, 247444, 196499, 158385, 259842, 147879, 169375, 271929, 40249,
    202819, 236537, 32598, 40733, 270901]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [18321, 43039, 35440, 31127, 68782, 107635, 68765, 90, 63819, 23913, 47279, 70664, 24196, 47323,
    85530, 100523, 31516, 69145, 53920, 69187, 126696, 47403, 24136, 1337, 42336, 23966, 78773,
    54491, 33618, 189710, 48099, 65398, 45695, 54571, 221992, 199273, 36123, 133207, 134232,
    168483, 71758, 32939, 242710, 119263, 139967, 195452, 54332, 8548, 36003, 183843, 24557,
    78926, 74376, 46776, 30787, 27637, 54258, 229702, 72328, 106600, 164376, 101357, 88385, 50031,
    98927, 177034, 177290, 120655, 44565, 95200, 42628, 114448, 2898, 140382, 34749, 986, 100769,
    26350, 19059, 113492, 32852, 8056, 181087, 98897, 161745, 133815, 76237, 48532, 254436,
    163875, 128876, 55721, 140216, 12313, 114629, 231540, 58230, 25515, 177225, 204287, 3932,
    269398, 137233, 260376, 215230, 247444, 242230, 259842, 197976, 215605, 202732, 271951, 95600,
    40733]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [181196, 18321, 68765, 23878, 68782, 42336, 63819, 23981, 193380, 142103, 53920, 312, 18895,
    43669, 181468, 183671, 47317, 100523, 43621, 18428, 78722, 105864, 73528, 43192, 24077, 78773,
    188222, 200076, 36003, 18864, 70664, 27260, 74711, 43663, 26215, 35418, 53890, 92514, 71702,
    41280, 225944, 54968, 8396, 94120, 47595, 121550, 29796, 47685, 54785, 74376, 85752, 121924,
    8548, 35876, 69187, 904, 48132, 1187, 24216, 106096, 111320, 176451, 76191, 845, 33909, 43051,
    87410, 134232, 24621, 617, 119336, 128517, 203708, 43090, 47403, 48074, 54405, 34078, 183843,
    20253, 33997, 54491, 1228, 128053, 94337, 55001, 43918, 79199, 100576, 30787, 69013, 108219,
    56039, 24795, 109169, 96570, 73729, 65398, 92803, 92656, 26350, 112143, 168483, 85206, 127186,
    221992, 76577, 83785, 114028, 1722, 111998, 80494, 183028, 169844, 216706, 285, 48099, 131570,
    24557, 182423, 34063, 87346, 54571, 54030, 8962, 36354, 31501, 69220, 35572, 76263, 1421,
    8056, 54277, 85760, 65440, 84732, 242307, 2173, 106600, 181578, 120580, 10775, 127504, 135787,
    136412, 142513, 106656, 164376, 150474, 10817, 194988, 88385, 94802, 135939, 109963, 25262,
    119285, 102716, 102730, 88604, 84057, 90013, 231054, 174989, 145696, 72206, 100315, 233349,
    145419, 12436, 66812, 170035, 57130, 46653, 42682, 2898, 172853, 96951, 999, 100786, 1254,
    65435, 131836, 128904, 9358, 205348, 73654, 25125, 149347, 133815, 112872, 36521, 86021,
    106581, 232958, 216674, 142207, 242073, 127917, 47090, 34265, 48597, 128846, 88134, 55721,
    184082, 20600, 45481, 66469, 106789, 184311, 56295, 112060, 119157, 154620, 84807, 79895,
    215495, 177290, 198476, 180602, 108647, 258497, 188354, 12313, 177105, 140284, 89532, 65947,
    93082, 129065, 172926, 106986, 93130, 44671, 127264, 69996, 56441, 129446, 11520, 99184,
    11582, 57393, 122417, 71286, 97004, 98825, 219086, 181368, 195843, 260731, 260130, 244443,
    137144, 260261, 123109, 41982, 38467, 175106, 217076, 218522, 271961, 14489, 255016, 166999,
    25821, 130380, 180813, 185616, 116037, 247444, 196499, 111747, 260692, 158385, 5928, 15253,
    120310, 52070, 164088, 180917, 270459, 186351, 250097, 260907, 205051, 190236, 259842, 46308,
    263176, 147879, 198678, 75942, 169375, 251663, 186515, 271978, 196937, 233117, 188459, 155248,
    16772, 257890, 259454, 95600, 251801, 63077, 246233, 199935, 17484, 260929, 240575]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 31147, 23987, 42359, 100510, 64371, 43825, 68824, 68804, 24370, 7567, 204270, 118403,
    43556, 83709, 194391, 26434, 71756, 111923, 125745, 220165, 215963, 27861, 169940, 244749,
    10400, 244570, 238606, 126044, 36123, 1139, 100954, 109881, 119842, 54499, 101092, 245814,
    127074, 108300, 3130, 194248, 86365, 95173, 20776, 109764, 190309, 120077, 14875, 223222,
    260891, 224833, 23236, 202819, 247903]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [30250, 76175, 42359, 33510, 205343, 134929, 64207, 142127, 176233, 7567, 27435, 71585, 119263,
    139987, 204270, 83709, 26434, 71756, 113614, 78926, 111923, 219444, 215963, 36123, 45695,
    100954, 72088, 1337, 89196, 169940, 238606, 57201, 1139, 48231, 109881, 27637, 176359, 41646,
    79586, 10642, 101092, 245814, 2192, 34461, 194248, 181685, 134441, 101191, 161526, 133974,
    184262, 35632, 166134, 128876, 258990, 109540, 229848, 109764, 101857, 172159, 10491, 184456,
    166421, 140382, 197722, 216842, 77830, 254786, 240266, 238837, 14875, 223222, 81912, 271868,
    221554, 202819, 253417, 40733]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [30, 111626, 23987, 64371, 142127, 68824, 54524, 46791, 204270, 41343, 27435, 43556, 68804,
    180282, 7567, 181054, 119263, 83709, 26434, 48152, 1337, 215963, 47299, 118403, 169940,
    151822, 244570, 126044, 34716, 1139, 109127, 100954, 119842, 20277, 125745, 182975, 257390,
    141878, 9916, 101092, 194248, 181685, 112924, 244749, 128876, 9826, 86365, 37786, 109764,
    190309, 58257, 120077, 101857, 247713, 184357, 140382, 265007, 73180, 260895, 268386, 68089,
    221554, 260913, 87064, 40733]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [30250, 27180, 111626, 76161, 23987, 87381, 33510, 85530, 203652, 68824, 204270, 94727, 180270,
    142127, 180222, 64207, 83709, 181054, 180282, 48152, 78926, 27435, 71758, 113614, 215963,
    28418, 18608, 131448, 31405, 100954, 199818, 1337, 119263, 27637, 219444, 88110, 89196,
    176611, 169940, 126044, 101843, 47299, 866, 72088, 176359, 41646, 141878, 156629, 9916,
    108301, 176751, 181685, 184511, 258990, 56825, 109540, 229848, 65973, 58261, 120077, 247713,
    220533, 184357, 166421, 140382, 197722, 260853, 29068, 14875, 73180, 85351, 260646, 191847,
    144745, 221554, 260913, 87064, 40733]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [181196, 18321, 30250, 68765, 27180, 68824, 68782, 87178, 42336, 63819, 312, 53920, 43669,
    183671, 33510, 31390, 47323, 85530, 78722, 150226, 142127, 70664, 47299, 181468, 100523,
    105864, 134929, 36003, 35418, 24077, 176563, 31516, 54966, 18608, 47403, 113614, 195465,
    54785, 195452, 83709, 78773, 69187, 33997, 134232, 32939, 74376, 111923, 141836, 176359,
    121550, 219444, 47468, 24136, 1228, 74862, 85658, 176451, 47685, 76191, 85752, 35876, 180270,
    74711, 48132, 87410, 111320, 176371, 27637, 54491, 71585, 71758, 47559, 36051, 54258, 54332,
    94120, 1187, 31405, 94337, 94712, 119263, 229702, 108219, 65398, 92656, 112141, 78926, 100883,
    55001, 199818, 1337, 221992, 30787, 65440, 176611, 112924, 197516, 47087, 24557, 27435,
    181114, 79195, 35572, 65435, 8056, 131836, 211576, 36521, 72170, 169940, 1747, 181685, 88134,
    109169, 260715, 25262, 160057, 102716, 87456, 189874, 177290, 180602, 109540, 42628, 170035,
    162087, 2898, 129444, 25519, 184456, 220533, 161944, 140382, 12669, 45695, 181103, 100786,
    31501, 69220, 132814, 76577, 78436, 85936, 98770, 65471, 156629, 114753, 247998, 242307,
    133823, 45838, 112872, 77245, 245814, 106581, 232958, 216674, 181354, 48936, 108301, 10775,
    134441, 101191, 195690, 127504, 133976, 136412, 184262, 55721, 239795, 184511, 140216, 88385,
    19810, 106685, 109963, 76353, 56291, 112060, 119157, 166373, 84807, 198476, 177100, 188354,
    12313, 174989, 145696, 140697, 87240, 100315, 37828, 66812, 229848, 96558, 216706, 114629,
    58257, 57375, 21011, 97004, 177225, 149716, 181368, 195843, 195865, 128178, 197722, 271800,
    252231, 240266, 4759, 269398, 271997, 260376, 102965, 14489, 272007, 222662, 14875, 230125,
    116037, 170968, 247444, 245022, 196499, 111747, 5760, 171102, 82159, 52182, 205051, 259842,
    147879, 113095, 75942, 239420, 198021, 62097, 196937, 233117, 221558, 124987, 259454, 52925,
    95600, 53028, 148359, 240555, 240575, 40733]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [76175, 204270, 7563, 203652, 53890, 18428, 181054, 73528, 193380, 904, 69145, 43808, 26215,
    200076, 18895, 43663, 47595, 229660, 205343, 24621, 43192, 48074, 128517, 121924, 84732,
    64207, 36123, 106096, 8962, 617, 56039, 194988, 236924, 56441, 57393, 20253, 866, 128053,
    54030, 34078, 127186, 43918, 76263, 1421, 79586, 20315, 101092, 127917, 47090, 161526, 111998,
    164376, 10817, 49202, 141934, 212427, 154620, 3394, 247410, 233349, 183028, 98825, 260731,
    59455, 123109, 218522, 99781, 238837, 38669, 32090, 158385, 271868, 263176, 169375, 186515,
    271978, 16772, 240127, 251801, 63077, 246233, 110783, 245567, 270901]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [40, 47254, 90, 76175, 35440, 107635, 374, 69145, 18804, 121924, 229660, 199273, 691, 71003,
    92613, 254436, 50031, 239847, 98927, 84057, 238601, 181632, 19059, 866, 48074, 77116, 30535,
    113492, 76263, 20315, 98897, 76863, 3061, 48532, 56039, 161971, 141934, 120655, 183028, 93286,
    137233, 72959, 263426, 39223, 242230, 271868, 240127, 110783, 17498, 53402]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [40, 84, 76175, 35440, 374, 18428, 203652, 92514, 69145, 27260, 180282, 18499, 18895, 43663,
    904, 121924, 181054, 26215, 193380, 24621, 199273, 128517, 69013, 54277, 71003, 7372, 73528,
    43192, 131448, 106096, 47595, 35502, 2173, 127818, 267, 45818, 92803, 866, 48074, 128053,
    8962, 43918, 76263, 1421, 41646, 173092, 86029, 111998, 56039, 3214, 194988, 135939, 233349,
    260731, 195945, 123109, 175106, 72959, 130380, 180813, 32197, 29068, 263426, 236216, 263176,
    169375, 251801, 63077]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [40, 47254, 84, 23898, 35440, 374, 18895, 92514, 69145, 180282, 18750, 111261, 43663, 18804,
    24621, 30549, 92803, 78938, 18499, 181054, 47595, 199273, 691, 71003, 239847, 23966, 131448,
    2173, 9965, 194988, 127818, 238601, 45818, 181632, 19059, 866, 77116, 113492, 1421, 98897,
    3061, 254436, 47090, 3214, 140179, 119293, 152278, 120655, 93286, 72959, 263426]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [42340, 35440, 90, 107635, 203626, 87178, 30250, 71491, 134929, 47331, 83679, 35876, 119115,
    23966, 180270, 139883, 142127, 18608, 18571, 27255, 47403, 64023, 105864, 189710, 105899,
    68925, 64217, 42810, 100523, 45630, 100459, 35972, 85530, 43614, 24138, 18819, 43669, 7486,
    27271, 68928, 77096, 180428, 121870, 215078, 151625, 69145, 47730, 64845, 47745, 8396, 229702,
    43808, 19394, 74862, 78872, 150361, 139838, 45803, 33987, 106305, 24567, 25073, 8237, 27612,
    175883, 36051, 92435, 87317, 47550, 135081, 131477, 100769, 119263, 176359, 121894, 47676,
    69265, 99743, 64448, 113492, 111923, 54332, 219444, 36334, 48278, 176274, 176371, 19173,
    206488, 92656, 19059, 48260, 111320, 48307, 94712, 182496, 257381, 190454, 24340, 108219,
    24557, 54831, 176150, 48047, 26388, 79120, 77433, 33618, 986, 32916, 70926, 85823, 92613,
    223109, 27823, 164878, 9269, 200430, 183992, 135369, 79586, 114767, 20343, 98897, 135451,
    222019, 3061, 190693, 168272, 188631, 242444, 55721, 260715, 109923, 239805, 140203, 151798,
    140216, 84702, 155385, 189128, 219478, 48204, 181103, 64988, 98770, 79344, 55077, 72328,
    156629, 180515, 206032, 134754, 134554, 101086, 176701, 108239, 231221, 48532, 1747, 200683,
    25160, 175859, 200555, 101203, 9541, 112205, 242413, 41486, 145114, 212182, 10160, 49957,
    20587, 106759, 9794, 88998, 144460, 87652, 50031, 58605, 188829, 121031, 227105, 182313,
    94933, 133030, 96033, 38053, 140879, 155581, 99882, 34804, 50587, 33242, 96137, 32990, 176581,
    9067, 260801, 149347, 133815, 101104, 192795, 79686, 181354, 183404, 188787, 49817, 169940,
    254436, 88122, 34267, 133976, 9095, 88134, 128848, 77512, 20565, 176606, 133235, 160057,
    50639, 204577, 49465, 151991, 98927, 94163, 120655, 154769, 165531, 106847, 37704, 111408,
    127611, 197580, 44565, 190862, 90103, 128549, 21914, 156730, 238601, 69937, 57305, 102881,
    260097, 85008, 149716, 66996, 98855, 3807, 12703, 204287, 184587, 160100, 180681, 225414,
    41864, 66181, 71944, 206548, 120513, 163894, 145165, 189874, 177034, 145338, 75199, 145359,
    66551, 226767, 154635, 114077, 12138, 111404, 98998, 57967, 193686, 200828, 169696, 190296,
    86339, 216193, 120989, 187587, 140284, 96839, 169726, 129362, 10355, 102318, 4132, 136844,
    133185, 11438, 198774, 114448, 184346, 41770, 83876, 57375, 267518, 28843, 184456, 177355,
    96634, 97033, 157027, 26960, 95311, 135582, 111306, 144186, 50927, 95380, 119782, 102617,
    50564, 31973, 25654, 101191, 101357, 102004, 11068, 120949, 93902, 207006, 99021, 87208,
    96392, 57981, 95123, 80434, 177066, 102841, 56986, 3451, 140697, 108664, 37828, 93968, 96558,
    238645, 198487, 10491, 206833, 136188, 44287, 30050, 30640, 218428, 66032, 169895, 181368,
    238659, 131756, 21166, 12833, 195843, 151532, 157100, 238696, 184642, 114937, 238712, 84891,
    207166, 271800, 75449, 177571, 235767, 272021, 254680, 222559, 272036, 13533, 13541, 142978,
    272059, 229357, 259074, 13716, 244443, 123087, 243305, 133364, 4759, 238758, 269398, 272071,
    272082, 228641, 13813, 177865, 238812, 137233, 217076, 175459, 248180, 97520, 146286, 238822,
    137278, 160183, 146315, 238837, 168333, 272110, 157695, 180734, 201613, 137421, 14096, 201632,
    272120, 176101, 59746, 222637, 271070, 238943, 164946, 129952, 60002, 185294, 170720, 230869,
    230958, 180773, 137751, 71355, 194106, 226196, 14448, 133451, 238988, 181924, 239017, 178226,
    218614, 248994, 272134, 155035, 259911, 272154, 222660, 267586, 51088, 121128, 173015]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [271557, 60425, 60451, 150571, 217259, 266470, 199889, 155999, 158100, 130358, 272169, 14739,
    60661, 170843, 192956, 231796, 170854, 171911, 14875, 258469, 233009, 187764, 218657, 51484,
    39128, 51589, 230125, 60780, 141198, 238408, 227487, 15112, 116120, 256677, 265176, 60901,
    272189, 116199, 111493, 171102, 248484, 246161, 239136, 191753, 187867, 215355, 257702,
    107280, 103945, 272203, 222746, 194734, 239177, 272221, 242230, 112589, 272237, 221418, 52139,
    15826, 202434, 147488, 191859, 208551, 268365, 239242, 223046, 264663, 52294, 32260, 182718,
    70385, 260532, 246216, 239276, 241730, 167281, 234545, 71418, 272251, 104606, 190364, 230418,
    215605, 141468, 16491, 124741, 239331, 215438, 40084, 158857, 239375, 196905, 239407, 180965,
    147988, 272263, 204107, 272283, 272289, 31287, 82707, 23315, 272311, 209029, 16739, 138713,
    226875, 16795, 270489, 192055, 216446, 239461, 230597, 272328, 167537, 143761, 254536, 138950,
    132537, 272343, 243001, 7224, 117435, 107436, 52925, 117477, 160420, 271170, 217905, 254157,
    225091, 186888, 225754, 253471, 84504, 179446, 259483, 175477, 148438, 17243, 194647, 264844,
    150181, 62967, 151391, 62988, 199510, 171287, 17343, 105283, 167767, 245942, 272352, 245953,
    53274, 40576, 87035, 109345, 272373, 17498, 197171, 40632, 91906, 239577, 40684, 240555,
    40733, 195435, 91986, 239631, 209460, 267096, 221852, 268041, 167858, 239647, 83417, 83492,
    92172, 198726, 181389, 40921, 181158, 267330, 29562, 262039, 268049, 149024, 108989, 40992,
    41034, 272389, 53606, 240077, 92348, 192574, 180170, 76459, 223312]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [18386, 47279, 26151, 214866, 23913, 35916, 63939, 205343, 18448, 41235, 7463, 24157, 107767,
    119884, 134770, 85594, 35427, 29679, 53890, 105919, 18776, 88730, 24196, 31337, 109448, 73570,
    19432, 33908, 64594, 48003, 71585, 111210, 70857, 19545, 242242, 7827, 28086, 8717, 75098,
    8169, 8895, 18735, 32852, 210859, 210529, 47685, 19028, 19213, 100841, 237236, 255812, 18767,
    106150, 1299, 188952, 47559, 33231, 85169, 43164, 189847, 19129, 189179, 72112, 88907, 1247,
    113189, 27499, 220041, 70882, 48116, 43976, 74689, 88375, 43919, 69222, 65435, 46776, 85622,
    193401, 134498, 858, 19674, 1228, 132814, 233595, 206404, 8200, 144395, 181114, 128728, 36441,
    18901, 43747, 139783, 3231, 33567, 100883, 74962, 180355, 240220, 77342, 204451, 56703,
    239820, 34492, 106118, 94853, 47952, 35572, 160636, 171962, 9877, 133217, 216141, 36612,
    168562, 245814, 135742, 151919, 163875, 140599, 56640, 101498, 56687, 101387, 206265, 141934,
    106685, 9791, 159944, 190195, 119157, 220389, 12047, 200946, 89338, 99133, 102502, 46162,
    110897, 11721, 25050, 55001, 83785, 76263, 151060, 181087, 144140, 1559, 161479, 56573, 10086,
    55620, 141888, 108484, 128829, 155610, 110933, 161971, 56117, 48654, 135539, 142607, 188756,
    46048, 169632, 92824, 152230, 112060, 28501, 149484, 133261, 159954, 114312, 145671, 80354,
    89942, 197564, 174967, 37157, 145684, 120966, 177100, 95200, 174989, 136056, 136528, 4172,
    108344, 132012, 133292, 231540, 238505, 183642, 86469, 201084, 37897, 25476, 99185, 41830,
    58495, 106477, 22209, 28263, 20196, 71106, 50540, 101914, 4302, 136736, 102653, 11809, 84998,
    171475, 66216, 195558, 9864, 20315, 254379, 76863, 36528, 181685, 106658, 1824, 109169, 9725,
    79300, 9254, 189501, 57785, 237258, 87690, 198466, 114358, 128106, 92958, 37175, 129231,
    131628, 166113, 110966, 57920, 165476, 50342, 37775, 102220, 73821, 96819, 181217, 90063,
    2665, 58017, 109540, 184429, 229852, 58230, 214383, 96922, 144504, 120658, 236924, 162097,
    86505, 110173, 233370, 24908, 11729, 46193, 200910, 240808, 240229, 166485, 240252, 58936,
    240266, 58990, 244153, 59455, 272407, 196168, 99781, 240297, 197807, 157658, 260324, 222943,
    166221, 178028, 38635, 162494, 143148, 261371, 271052, 240332, 239894, 213012, 5134, 172813,
    212279, 152829, 259221, 50986, 238997, 255031, 84326, 224141, 272423, 272433, 271595, 112460,
    146897, 260428, 248394, 217329, 255538, 14803, 193463, 14855, 118791, 39223, 158259, 127335,
    22902, 178576, 178604, 245061, 245081, 258639, 6012, 6047, 116557, 249490, 260762, 234343,
    52049, 164002, 272462, 52175, 202465, 216286, 52251, 196716, 52260, 272479, 121307, 178932,
    197932, 143582, 272488, 259842, 239978, 259358, 111068, 247227, 265283, 202732, 158876,
    144726, 198021, 239438, 249702, 271149, 148035, 153692, 270794, 186617, 232440, 159056, 82868,
    256874, 193949, 52801, 167627, 239738, 139039, 217866, 248613, 240496, 240127, 105196, 107445,
    271220, 248679, 242636, 163132, 272500, 179526, 268811, 209307, 46369, 91779, 117973, 230791,
    183536]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [47220, 18325, 18361, 31127, 68799, 47254, 105809, 26162, 32779, 42359, 23981, 68862, 76755,
    68876, 30828, 232911, 149137, 64163, 27319, 41251, 18864, 18494, 85641, 144245, 43573, 19328,
    128068, 132544, 141818, 154514, 176346, 263774, 168513, 231440, 24934, 142102, 200273, 200098,
    26255, 18551, 135211, 48329, 19695, 73565, 105986, 43558, 85558, 26287, 48090, 194969, 119988,
    74711, 65398, 135245, 135221, 135250, 20259, 931, 109881, 77033, 64952, 121836, 47047, 135356,
    154587, 45918, 46878, 113960, 180556, 9573, 201027, 84057, 102253, 183257, 80131, 247410,
    188374, 80152, 71286, 57476, 100283, 112384, 31005, 129338, 81108, 155717, 32093, 214527,
    60037, 178217, 255016, 205717, 158143, 210974, 207995, 271951, 127735, 271361, 210480, 153823,
    264045]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [47220, 18325, 18361, 45753, 47254, 68799, 105809, 23981, 68862, 176271, 43541, 19045, 47427,
    27319, 30828, 64167, 180412, 18549, 85641, 43825, 232911, 161271, 176346, 76755, 78987,
    128068, 142102, 141818, 43573, 19695, 200108, 19328, 168513, 149137, 188546, 176241, 19590,
    135211, 183291, 27541, 77116, 180456, 139910, 121836, 43558, 136, 26203, 135245, 48187,
    180337, 88880, 54571, 31501, 88086, 418, 211559, 199004, 200410, 49236, 201027, 74482, 122272,
    57476, 47087, 100870, 48329, 66203, 71819, 135250, 20259, 54491, 931, 48343, 77033, 20276,
    64952, 180300, 43780, 47047, 135356, 154587, 156661, 45918, 163856, 220259, 36502, 113960,
    10716, 114029, 267269, 20525, 2379, 184511, 36735, 96665, 56869, 58009, 183257, 80131, 28810,
    177210, 74233, 136235, 102592, 112384, 199084, 177554, 272515, 271005, 152627, 81104, 223035,
    203948, 205717, 189651, 202090, 158143, 210974, 252392, 271951, 271361, 228797, 264027, 95600,
    63058]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [18325, 23879, 74660, 68799, 47254, 32779, 45753, 26162, 23898, 23981, 42359, 176204, 18864,
    47299, 100466, 41251, 74989, 126696, 18804, 54491, 31516, 76755, 68876, 221992, 132548, 24934,
    85777, 69187, 48090, 85558, 78926, 8187, 168483, 30535, 1337, 8056, 20259, 26287, 77116,
    54571, 161271, 79064, 29768, 30787, 139822, 30387, 105986, 34080, 26203, 8329, 65398, 48187,
    71758, 78938, 74376, 121836, 27637, 263774, 135356, 194969, 101093, 9573, 83852, 166373,
    119988, 177290, 21672, 258497, 74546, 136126, 2898, 223479, 106994, 114508, 231590, 100870,
    66203, 135221, 135250, 109881, 64937, 199273, 45918, 160029, 76237, 180556, 56039, 168373,
    2357, 101247, 128876, 237040, 161584, 28206, 87456, 194900, 180596, 44674, 161944, 121062,
    111476, 114856, 199084, 197722, 241016, 260878, 215230, 178217, 247444, 250126, 260789,
    271951, 186761, 95600]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [47220, 18325, 18361, 23879, 45753, 47254, 105809, 23898, 222, 180249, 64151, 176204, 19045,
    41251, 47297, 47293, 64167, 85641, 18895, 30419, 85777, 225945, 141836, 18551, 43541, 111261,
    85558, 176241, 176346, 181632, 19695, 139822, 105986, 76755, 142102, 76807, 27637, 30549,
    108199, 183291, 29768, 30387, 418, 34080, 26203, 100870, 78926, 26285, 8187, 27541, 77116,
    54571, 73555, 1337, 200098, 118357, 43780, 199866, 112236, 177290, 258497, 102592, 8329,
    65398, 48187, 20259, 54491, 180438, 199004, 34442, 200537, 34157, 30619, 127752, 26755, 2379,
    128876, 184511, 140179, 237040, 180570, 239834, 201027, 74482, 180596, 80131, 58083, 203865,
    28810, 177328, 114508, 197476, 57476, 28272, 111476, 31005, 197722, 223670, 177554, 141149,
    223035, 130013, 91368, 178217, 212289, 210974, 224874, 221551, 271951, 228797, 258621, 192086,
    186761, 95595, 95600, 261744, 161092]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [47220, 18325, 18361, 45753, 43038, 47254, 47279, 132548, 23913, 27319, 63939, 18549, 19045,
    7463, 47427, 43541, 64139, 176241, 176271, 47297, 85641, 47293, 119884, 24157, 18776, 26203,
    53890, 18895, 64167, 18767, 108199, 142102, 53848, 176204, 105919, 176346, 75090, 35427,
    242242, 30427, 19028, 180300, 31456, 180412, 19480, 31337, 32852, 19755, 169465, 33657,
    246011, 100841, 182977, 72112, 76755, 88907, 48029, 200108, 7745, 47559, 139791, 149225,
    135292, 133207, 19695, 48003, 931, 43164, 69105, 24442, 70882, 858, 100870, 19674, 183291,
    26285, 27541, 19545, 36441, 132814, 200410, 181290, 180337, 94853, 88880, 43976, 182994,
    106150, 31501, 8895, 1443, 268093, 96208, 220259, 80291, 195577, 36612, 156941, 159944, 57785,
    122272, 102502, 181632, 48187, 77116, 106135, 106539, 77033, 20276, 69656, 54932, 181087,
    200463, 133941, 9877, 199004, 56573, 267252, 140179, 199070, 9725, 141934, 112236, 169632,
    239834, 177423, 96665, 152230, 201027, 131940, 220389, 95038, 200946, 74482, 2669, 136809,
    203865, 149300, 34245, 66928, 26936, 37897, 99185, 177210, 126721, 25547, 197476, 136235,
    57476, 180233, 70906, 20259, 54491, 144393, 1299, 76263, 78436, 154587, 180438, 171485, 9864,
    254379, 36502, 101093, 114029, 21323, 11903, 79758, 200541, 151919, 34157, 140599, 141888,
    106658, 235268, 110933, 56117, 189011, 149406, 113844, 149428, 176908, 86075, 176633, 180570,
    109975, 84022, 49402, 216149, 194283, 198466, 96819, 181200, 20756, 212631, 267949, 58017,
    50823, 164210, 136056, 28810, 80556, 204465, 84101, 222529, 67122, 102592, 100283, 71106,
    112385, 31005, 199084, 84908, 76423, 212738, 177554, 271005, 59006, 226798, 145972, 250257,
    268006, 257437, 90825, 140947, 59345, 136949, 72899, 184888, 257241, 90932, 141034, 222943,
    223923, 152627, 262187, 268017, 181151, 271052, 178097, 223035, 22621, 130057, 217329, 210974,
    202135, 224874, 221551, 245270, 188043, 124918, 226402, 270794, 228797, 91419, 240496, 95600,
    153946, 29424, 226924, 261744, 272539, 163018, 46369, 160358, 91779, 246301, 150221, 183536,
    139316, 148907, 268075, 245785]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [105809, 23981, 24018, 214866, 35957, 68862, 69536, 73548, 128068, 141818, 71512, 30828, 78725,
    43825, 210529, 189634, 43685, 98640, 222097, 109021, 220039, 47087, 135245, 161271, 188952,
    139910, 211504, 136, 18448, 149137, 188546, 64594, 48329, 71819, 128728, 88086, 88799, 169490,
    85216, 36735, 177100, 35394, 77144, 1247, 47952, 113189, 47047, 84998, 75291, 161479, 113960,
    204451, 184511, 106740, 9814, 194433, 183257, 206079, 96647, 102653, 251180, 240266, 183060,
    59619, 239894, 252392, 93459, 264027, 63058, 172471, 42280]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [27180, 7315, 105809, 24018, 27200, 214866, 200, 73548, 24170, 85570, 35957, 69536, 53789,
    141818, 30828, 176292, 74836, 189634, 71512, 222097, 136, 78725, 100510, 24961, 109021, 35394,
    7407, 64594, 1056, 48329, 73598, 88799, 150388, 139910, 85827, 9429, 36735, 28819, 188546,
    77144, 1247, 192638, 45460, 190745, 194433, 219308, 222469, 183257, 72595, 72720, 154839,
    96647, 90471, 197722, 201366, 31310, 221642, 93459, 194630]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [23879, 105809, 23898, 214866, 188223, 41251, 180249, 222, 69536, 100686, 107767, 178, 74836,
    19432, 34080, 18448, 111261, 85777, 83951, 68945, 126833, 47468, 47087, 1247, 128728, 188952,
    92489, 118357, 144142, 133217, 65675, 30007, 154839, 220039, 77144, 8187, 176485, 54571,
    47952, 1337, 113189, 30549, 85216, 140469, 245814, 204451, 184511, 125935, 177100, 96464,
    95200, 206079, 177328, 107021, 22288, 197722, 261134, 183068, 239894, 178165, 255031, 255621,
    272555, 271951, 153692, 95595]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [27180, 7315, 24018, 27200, 23898, 180249, 69536, 24170, 35957, 7519, 100686, 47468, 222097,
    176292, 178, 189634, 111261, 126833, 139910, 27637, 18448, 98640, 54623, 36735, 28819, 220039,
    42844, 150388, 131383, 85827, 118357, 9429, 177100, 159876, 154839, 74836, 47087, 76780,
    47952, 1337, 113189, 165256, 218301, 184511, 190745, 205406, 194433, 50093, 220409, 157042,
    96464, 95200, 177328, 107021, 177366, 22288, 90471, 197722, 201366, 183068, 260324, 239894,
    152791, 272555, 188206]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [40, 18325, 18386, 45753, 68824, 27180, 47254, 214866, 132548, 23898, 73548, 18804, 53937,
    18895, 222, 374, 47299, 100466, 180282, 64151, 176204, 141818, 47323, 111261, 41251, 119884,
    35916, 26203, 178, 180249, 71003, 29966, 126696, 77044, 76755, 28086, 30549, 210989, 79064,
    31337, 85777, 8169, 54491, 77116, 242242, 88344, 111210, 30387, 27637, 237232, 75014, 94120,
    68876, 43976, 71585, 47559, 33231, 418, 8002, 732, 18448, 53798, 18767, 858, 181632, 113189,
    210859, 74376, 69187, 29768, 78938, 47685, 30787, 27499, 76191, 47468, 88907, 176485, 25065,
    36441, 105986, 263774, 180355, 220041, 65398, 48116, 78926, 1337, 76807, 132814, 35572,
    221992, 71758, 133217, 9965, 30619, 10148, 8329, 182423, 73555, 55001, 106150, 181114, 65435,
    199273, 55838, 9877, 21254, 127752, 239820, 19810, 106685, 46048, 161419, 9777, 259886,
    239834, 119157, 166373, 177290, 12311, 122349, 184429, 13059, 231540, 2898, 183642, 121062,
    25616, 11721, 20196, 33737, 231590, 3932, 164807, 30535, 107740, 100883, 144393, 47952, 19295,
    9054, 144140, 171485, 66216, 195558, 200477, 206983, 160029, 180556, 36521, 72170, 101093,
    216674, 36542, 134804, 140599, 56640, 21386, 235268, 56117, 56687, 2379, 101247, 71903,
    184511, 140179, 149428, 141934, 176908, 48777, 56731, 199866, 159945, 34492, 177423, 190195,
    96248, 112060, 194900, 96309, 180596, 177100, 73699, 174989, 57013, 2669, 136813, 197664,
    58083, 109540, 11350, 42628, 4187, 229848, 132012, 251126, 96920, 90366, 11729, 111476, 71106,
    93212, 136736, 197722, 251139, 223670, 58936, 122853, 59006, 272568, 133887, 272407, 259150,
    146464, 85453, 5134, 262371, 178217, 212279, 152819, 247444, 103561, 22902, 5760, 178575,
    260762, 250126, 259842, 239978, 259358, 151309, 111068, 254038, 247227, 179257, 186761, 95595,
    91419, 95600, 105196, 240015, 53028, 198287, 91779, 143833, 161092, 68493, 239761, 248863,
    187182]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [181196, 68782, 26162, 26151, 74660, 32779, 31390, 74989, 53920, 72112, 188952, 8056, 176563,
    47883, 106321, 161584, 125928, 74546, 127818, 136126, 99133, 45818, 70882, 66203, 48132,
    134232, 45695, 1254, 64937, 181087, 20315, 245814, 168373, 161971, 48654, 194040, 237040,
    220389, 223479, 260878, 196168, 14855, 118791, 263426, 39223, 208519, 260789, 175790, 240127,
    53402]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [26151, 63939, 64163, 35936, 105919, 47293, 18499, 43541, 19045, 54700, 74989, 43156, 180223,
    24157, 108199, 183671, 188952, 176346, 7463, 48025, 159836, 70882, 134472, 72112, 21361,
    107767, 135284, 20259, 8895, 212173, 181087, 156616, 107021, 110897, 102592, 45818, 19545,
    19382, 68945, 931, 1299, 76780, 1254, 1443, 135356, 180438, 1559, 140469, 245814, 34442,
    10086, 151919, 161971, 88384, 176633, 180570, 220389, 80131, 90063, 173505, 46125, 31005,
    84908, 177554, 261134, 196168, 123490, 178165, 255031, 212289, 178333, 170865, 14855, 39223,
    119800, 191816, 61522, 52049, 164002, 202465, 259971, 254544, 210487, 261744]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [181196, 68782, 26160, 63819, 74660, 31390, 183671, 74989, 211882, 78722, 47366, 181468, 53920,
    108199, 48025, 54785, 8427, 54258, 18499, 181054, 8056, 176346, 176563, 47883, 127818, 24934,
    151740, 156616, 197516, 34304, 239847, 125928, 45818, 66203, 48132, 866, 134232, 76780, 64937,
    128918, 232958, 168373, 194040, 180570, 161584, 114439, 90128, 223479, 208519, 175790, 53402]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [181196, 26160, 26151, 74660, 31390, 47293, 35936, 74989, 211882, 53848, 78722, 181054, 183671,
    108199, 54700, 72112, 18499, 180223, 19045, 48025, 8056, 134472, 69297, 194353, 176563, 43541,
    203640, 159836, 135284, 151740, 176346, 64790, 34304, 239847, 71526, 45818, 70882, 8427, 866,
    68945, 1299, 76780, 1254, 8895, 181087, 180438, 128918, 156616, 181586, 72005, 56086, 223337,
    173505, 84908, 177554, 170865, 119800, 191816, 208519, 259946, 259971, 259405, 186828, 250872,
    272577, 260024, 40553, 53402]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [40, 18325, 45753, 43038, 47254, 132548, 23898, 23913, 19045, 188223, 73548, 18804, 183671,
    53937, 111261, 18895, 47297, 41251, 176241, 47293, 180282, 119884, 43541, 159836, 180249,
    85777, 142102, 24157, 26203, 24196, 176204, 53848, 108199, 18767, 178, 180223, 105919, 211882,
    100686, 74836, 180300, 19432, 29964, 47468, 176346, 75014, 71585, 230976, 30549, 27637, 34080,
    732, 72112, 18448, 42844, 135284, 181632, 88907, 54700, 54491, 113189, 47559, 8002, 92489,
    69105, 35427, 858, 48025, 77116, 134476, 212173, 169465, 24442, 220008, 76755, 70882, 180337,
    1443, 69187, 8169, 48187, 19545, 176485, 43976, 68945, 106146, 1299, 35572, 71758, 194353,
    245793, 180355, 181087, 9877, 220259, 30007, 220039, 100870, 48116, 8427, 78926, 27541, 54571,
    931, 128728, 47952, 1337, 19755, 180438, 9725, 56738, 177423, 57785, 220389, 110991, 180233,
    47087, 8329, 19674, 8187, 25050, 19382, 168483, 106135, 107740, 55001, 144393, 76780, 1254,
    8895, 963, 69297, 199273, 54932, 135356, 32834, 156661, 218301, 176963, 171485, 200477,
    140469, 101093, 156616, 11903, 181586, 21361, 10148, 2379, 83852, 34304, 65675, 199866,
    169632, 259886, 56784, 96248, 76380, 71179, 108619, 12113, 177290, 177100, 96819, 96464, 2669,
    161827, 173505, 58070, 58083, 122349, 145211, 13059, 90136, 251126, 109560, 99133, 177366,
    83951, 181114, 19295, 76263, 55838, 55843, 9864, 30596, 160029, 210602, 55916, 55556, 194881,
    200537, 127752, 1838, 145088, 3231, 101247, 101387, 169448, 184511, 140179, 149428, 176908,
    106685, 223329, 176633, 180570, 56759, 189501, 152230, 89874, 107892, 200946, 74482, 11110,
    50173, 215127, 180596, 106892, 12311, 73699, 95200, 172118, 58017, 136056, 109540, 11350,
    46125, 4191, 229848, 108344, 3642, 47071, 214383, 96920, 2898, 25630, 107021, 222529, 109233,
    11696, 102592, 11729, 100283, 10591, 112385, 220454, 93212, 31005, 22288, 240909, 197722,
    251139, 84908, 76423, 223670, 212738, 177554, 261134, 59006, 151207, 140947, 183068, 59345,
    72899, 146192, 253847, 259118, 239894, 146464, 85453, 123490, 178097, 178165, 157882, 212279,
    178333, 170865, 221077, 215832, 202135, 247444, 119800, 22902, 191816, 112550, 67925, 224728,
    241610, 164002, 186123, 259946, 253168, 160584, 259971, 259358, 259391, 95595, 91419, 95600,
    29424, 261744, 268124, 260024, 40553, 246301, 161092, 190143, 253692, 68493, 179692, 259636]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [18386, 26151, 47279, 222, 7463, 35916, 107767, 64151, 27293, 64167, 73555, 47685, 105986,
    246011, 63939, 31337, 181290, 30785, 28086, 65398, 242242, 85827, 237236, 20259, 96028, 88882,
    30535, 221992, 19800, 46048, 125935, 216149, 19695, 183291, 32852, 111210, 74376, 9054,
    144142, 1559, 66216, 195558, 254379, 268093, 76237, 151919, 56086, 204451, 188756, 141934,
    88384, 106716, 112236, 9777, 96665, 112060, 119157, 50101, 42659, 233370, 67122, 11721,
    231590, 11809, 196168, 223035, 5130, 146621, 178217, 202465, 217666, 143582, 259842, 247227,
    124787, 91779, 268075, 245785]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [47220, 7315, 18958, 47279, 189634, 47427, 53973, 27180, 69536, 24170, 64167, 63939, 64587,
    18549, 31337, 24390, 181290, 200108, 242242, 7745, 30785, 182977, 85827, 195577, 46048,
    109975, 131940, 50093, 125935, 183291, 20259, 88882, 182994, 19743, 32852, 192819, 141934,
    88384, 112236, 140226, 159944, 96665, 194433, 220409, 220425, 181200, 20756, 114864, 268101,
    222051, 223035, 152791, 91779, 268075]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [18386, 68824, 24018, 26149, 18958, 222, 18625, 100466, 35936, 27180, 63939, 132943, 53798,
    26214, 64151, 31337, 107767, 18499, 78722, 65398, 24540, 73555, 30787, 85827, 28086, 55487,
    77044, 151740, 88882, 25065, 76807, 221992, 74376, 105986, 237236, 142326, 30619, 19800,
    46048, 50093, 69515, 47323, 45818, 96028, 111210, 216674, 134804, 44142, 56086, 195592, 9777,
    181319, 159945, 112060, 119157, 220409, 192705, 96309, 11405, 42659, 20196, 240824, 20208,
    231590, 11809, 259694, 32047, 207693, 5130, 5173, 178217, 189756, 259842, 104785, 250872,
    91779, 272607, 266264]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [47222, 24018, 18958, 189634, 64151, 27180, 188568, 63939, 18447, 18679, 73555, 18549, 69536,
    78722, 64167, 18499, 105986, 31337, 24540, 181290, 221992, 85827, 47323, 64587, 10691, 46048,
    109975, 50093, 145505, 183291, 54815, 88882, 190244, 19743, 200108, 100662, 8855, 133217,
    195577, 76237, 48467, 44142, 195592, 88384, 112236, 9777, 96665, 194433, 50101, 220409, 96309,
    134007, 181200, 240824, 20208, 231590, 233821, 197738, 222055, 5130, 5173, 178217, 189756,
    203310, 266264]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,7,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,5,-8) (1,1,0) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,3,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,1,-8) (1,1,0) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,7,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,5,-8) (1,1,0) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,3,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,3,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,1,-8) (1,1,0) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,1,-4) (1,1,0) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,-1,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,-3,-8) (1,1,0) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (1,0,3) (7,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,-5,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (1,0,3) (5,-7,-8) (1,1,0) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-1,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-3,-8) (1,1,0) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-1,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (1,0,3) (3,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-5,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-7,-8) (1,1,0) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-3,-4) (1,1,0) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,7,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,5,-8) (1,1,0) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,3,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,1,-8) (1,1,0) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,7,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,5,-8) (1,1,0) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,3,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,3,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,1,-8) (1,1,0) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,1,-4) (1,1,0) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-1,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-3,-8) (1,1,0) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-5,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-7,-8) (1,1,0) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,-1,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,-3,-8) (1,1,0) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-1,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (1,0,3) (-5,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,-5,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (1,0,3) (-7,-7,-8) (1,1,0) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (1,0,3) (-3,-3,-4) (1,1,0) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (1,0,3) (-1,-1,-2) (1,1,0) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (1,0,3) (0,0,-1) (1,1,0) R02.union 0 :=
  done0

end Sun273568.Quad.Geo5.R02.NegZ
