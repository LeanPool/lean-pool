/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R00Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R00.PosZ
/-- Packed bitset 0 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask0 : Nat := sunMask% [
  "f283ff00ffff10eaff02c2fff997ff0482ff42c3ff00c3ff46f6ff1f93ffa88affc4cfffffffff44c7ff0a",
  "86ff0082ff4096ff11f7ffffffffbbbbff32f3ff10f3ffffffff1297ff9897ff14b3ff52d3ff90b3ff5fd7",
  "ff33b3ff9f9bffffb3ff999bff98bbffd097ff32bg10/097ff54dfff57d7ff0ff3ff00f2ff36faffffffff",
  "09f7ff05f2ff62f6ff00ffff46f6ff51f3ffaafeff88f2fffbfbff0ffaff88ffff00f2ff40f2ff89feff00",
  "fffff3f7ff379fff20ffff30efff2f8fff28ffff248fffffffffa88fff66cfff399ffff88fffa48fffb9bf",
  "ffa89fff75fffff08fff60cfff208fff288fff739fff02ffff11ffff50faff8afaff88f7ff04f2ff62f2ff",
  "80f2ff66f6ffffffff99fbff82f2ff99fbfff0f2ff22f6ffaafaff40faff00f6ff04f2ff13f3ffffffff03",
  "f2ff13eaff0382ff6dd7ff15d3ff43c3fff98aff47d6ff1193ff898aff8582fffffffff182ff01a6ff01f2",
  "ff5982ff1187ff0f82fff3b3ffbb9bffa8faffb8faffaa8afffccffffc8affeacaffb99fffefceffbf9bff",
  "a8feffaa8affb9dbffe88affa89effa88afff99fffa8aeffb99bffbb9fff02d3ff27f2ff10faff62b2ff19",
  "9fff0492ff4fd2ff1193ff46d6ff119bff889aff809fff9ddbffffffff0196ff22bfff40f2ff00ffff2092",
  "ff33f3ff46f7ff02ffff10faff02f2ff0ff7ff05fafff2f2ff00f6ffffffff11f3fffefafff0f2ff99ffff",
  "00faff00ffff31f3ff40f2fffcfefff0faff3bf3ff0283ff00f2ff33eaff8a8aff8df7ff159fff4ac2ff00",
  "82ff4ec6fff3b3ff888aff99f3ff999bff008fff89aeff08a2ff4882ff2886ff2082ff57d7ff8a8bffc4f6",
  "ffd4eeff9292ffccc7ff8482ffc2c2ffd6c6ffeeefffd5d7ff8a8aff8082ff9d9bfff0f2ffa6a6ff8082ff",
  "e3faffc4c6ff8086fff393ff0283ff18f2ff1feaff22a2ff18c7ff0f82ff42cfff0086ff56c6ff11f3g14/",
  "dddg15/44d6ffffffff0086ff3fb3ff1393ff22e3ff22f3ff76eeff2fe2ff2ae7ff26e6ff62e2ff22effff",
  "eefff33f3ffaaeeffa6efffbbfbfff3f3ff22e6ff33f3ff73f3ff62e6fff2e2ff33f3ff2acbff41faff10e",
  "aff8682g14/c3d2ffffffff46c6ff1193ff889aff80f3ff99dbff0882ff0086ff22f2ffffffff0086ff0c8",
  "2ff139bff4683ff04f2ff16eaff26afffffffff8c8fffffffff1f93ff4ec7ff15d3ff8c8aff8682ff9d9bf",
  "f0f8fff44f6ff4482ff44c6ff0f96ff04f2ff1793ff62a7ff02f7ff12efff0287ff0a87ff0796ff42e6ff4",
  "6c6ff66e6ff1397ff9a8effc2a6ff9fffff0286ff0686ff028fff4387fff6a6ff0286g14/4ff2ffffeeff4",
  "fc7ffffffff4f92ff4ff6ffffffff4fc7ff7f93ffcffeffcf82ffdf9bff4f82ff4f86ff5f8affff82ff4f8",
  "fff4f82ff5f93ff828fff40ffff11efff02ffff088fff048fff42ffff409fff46cfff199fff889ffffffff",
  "f999fff22afff088fff408ffff4cffff2afffffffff939g123/3fa3ff2ff2ff3feaff2fa6ff3fafff2faff",
  "f6fe2ff3faaff6fe6ffffffffafaaffafa2ffbffbffffffff3fb6ff3fb3ff6fa2ff2fa6ff2ff2ffffb3ff0",
  "ff3fffff2ff1ffbff0f92ff8f9fffff9bffffffff0f92ff4fd6ff1f93ff8f9aff8fbfff9f9bff0f92ff0f9",
  "6ffffffff4f92ff4f96ff1f9fff1f93g242/1283fff0f2ff10eeff56c6ff988fff14a2ff56c6ff988aff56",
  "c6ff5193ff989fff9082fff99bff14f3ff54c6ff1082ff5082ff5186ff1182ff1393ff"]

/-- Packed bitset 1 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask1 : Nat := sunMask% [
  "f283ff00ffff10eaff02c2fff997ff0482ff42c3ff00c3ff46f6ff1f93ffa88affc4cfffffffff44c7ff02",
  "86ff0082ff4096ff11f7ffffffffbbbbff32f3ff10f3ffffffff1297ff1897ff14b3ff52d3ff10b3ff5fd7",
  "ff33b3ff9f9bffbfb3ff999bff98bbff1097ff32bg10/097ff54dfff57d7ff0ff3ff00f2ff36faffffffff",
  "09f7ff05f2ff62f6ff00ffff46f6ff11f3ffaafeff80f2fffbfbff0ff2ff88ffff00f2ff40f2ff89feff00",
  "fffff3f7ff379fff20ffff30efff2f8fff28ffff248fffffffff208fff66cfff319ffff88fffa48fffb9bf",
  "ffa89fff75fffff08fff60cfff208fff208fff739fff02ffff11ffff10faff8afaff08f7ff04f2ff62f2ff",
  "00f2ff66f6ffffffff99fbff82f2ff99fbfff0f2ff22f6ffaafaff40f2ff00f6ff04f2ff13f3ffffffff03",
  "f2ff13eaff0382ff6dd7ff15d3ff43c3fff98aff47d6ff1193ff898aff8582fffffffff182ff01a6ff01f2",
  "ff5182ff1187ff0f82fff3b3ffbb9bffa8faffb8faffaa8afffccffffc8affeacaffb99fffefceffbf9bff",
  "a8feffaa8affb9dbffa88affa89effa88afff99fffa8aeffb99bffbb9fff02d3ff27f2ff10faff22b2ff19",
  "9fff0492ff4fd2ff1193ff46d6ff1193ff889aff809fff9ddbffffffff0196ff22bfff40f2ff00ffff2092",
  "ff33f3ff46f7ff02ffff10faff02f2ff0ff7ff05f2fff2f2ff00f6ffffffff11f3fffefafff0f2ff99ffff",
  "00f2ff00ffff31f3ff40f2fffcfefff0f2ff33f3ff0283ff00f2ff33eaff8a8aff0df7ff159fff42c2ff00",
  "82ff46c6fff3b3ff888aff91f3ff999bff008fff89aeff00a2ff4082ff2086ff2082ff57d7ff8283ffc4f6",
  "ffd4eeff9292ffccc7ff8482ffc2c2ffd6c6ffeeefffd5d7ff8a8aff8082ff9d9bfff0f2ffa6a6ff8082ff",
  "e3f2ffc4c6ff8086fff393ff0283ff10f2ff1feaff22a2ff18c7ff0f82ff42cfff0086ff56c6ff11f3g14/",
  "dddg15/44d6ffffffff0086ff3fb3ff1393ff22e3ff22f3ff76eeff2fe2ff2ae7ff26e6ff62e2ff22effff",
  "6efff33f3ffaaeeffa6efffbbfbfff3f3ff22e6ff33f3ff73f3ff22e6fff2e2ff33f3ff22c3ff01f2ff10e",
  "aff0682g14/43d2ffffffff46c6ff1193ff889aff80f3ff99dbff0082ff0086ff22f2ffffffff0086ff048",
  "2ff1393ff0683ff04f2ff16eaff26afffffffff8c8fffffffff1f93ff46c7ff15d3ff8c8aff8682ff9d9bf",
  "f0f8fff44f6ff0482ff44c6ff0f96ff04f2ff1793ff22a7ff02f7ff12efff0287ff0a87ff0796ff42e6ff4",
  "6c6ff66e6ff1397ff9a8eff82a6ff9fffff0286ff0686ff028fff4387fff6a6ff0286g14/4ff2ffffeeff4",
  "fc7ffffffff4f92ff4ff6ffffffff4fc7ff7f93ffcffeffcf82ffdf9bff4f82ff4f86ff5f82ffff82ff4f8",
  "fff4f82ff5f93ff028fff00ffff11efff02ffff088fff048fff42ffff009fff46cfff119fff889ffffffff",
  "f999fff22afff008fff008ffff4cffff2afffffffff139g123/3fa3ff2ff2ff3feaff2fa6ff3fa7ff2faff",
  "f6fe2ff3fa2ff6fe6ffffffffafaaffafa2ffbffbffffffff3fb6ff3fb3ff6fa2ff2fa6ff2ff2ffffb3ff0",
  "ff3fffff2ff1ffbff0f92ff0f9fffff9bffffffff0f92ff4fd6ff1f93ff8f9aff8fbfff9f9bff0f92ff0f9",
  "6ffffffff4f92ff0f96ff1f9fff1f93g242/1283fff0f2ff10eeff56c6ff988fff14a2ff56c6ff988aff56",
  "c6ff1193ff989fff9082fff99bff14f3ff54c6ff1082ff5082ff5186ff1182ff1393ff"]

/-- Packed bitset 2 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask2 : Nat := sunMask% [
  "ffd7fff8g10/66f3ffffffffef8eff73dfffedcbg10/93fffd9fffe6eg10/5f7ff6afffffbeafff7d6fff9",
  "g11/bbbfffffffffbg17/bg11/3dffff7g11/3ffffffdg10/bg11/3fffffbg11/bdffff7dfffffdg123/77",
  "fffffbffff7fffffffefff6ag16/ef8g10/b9ffffe9fffe6affffbg10/7ffffffbefffffdfffebaffffecf",
  "ff7fdg10/dffff75ffffeefeffeff7fffffeff77f3ffe7f3g15/dfffffff3fffffbfffcfbff7efefffffaf",
  "ff7feffeffefffff6fffffbg135/bffffefbffffefffffebafffffbffffbg11/bbfffefeffeebbfffbfbff",
  "fafbfffffeg14/eafefffffffffbbfff77f7fffffffff1fffff6b2fffbffffec9aff7fd3g15/b9bfffefaf",
  "fe6fffffddfffffffffe1b6fffbfffff7f7ffe8fffffabbff7ff7ff77f7g15/6f2fffff7ffedfefffbffff",
  "e5f7g15/efafff6fffffdg10/60g11/7f6fffffffffcffff7bf3fff7fffffffbfff3g23/bfbfff7fbfffff",
  "ffff3fbg11/bfffdfffff0fffffbg17/efffff0g17/cg11/6ffffeeffffedfffffbg23/effffe7fffffdff",
  "fff0ffffe6fffffbfffff7fffffdfffff0fffffbfffff7f7fff8faff7fffff6ef6ff7af7fffffaff7bffff",
  "f7f7fffffffff3f7g15/dg19/6ffffffffe8fefffff7fffbf3g14/77ffff6fe3g15/3fbffefeg10/3f3fff",
  "eefffe6eg17/effffff3fff7ffffeaeefff2efff7fffff7fdffffffeffffffffe6e6g15/7d7g15/7f7fffe",
  "deffe7g11/ef7ff6ff6fffff6g16/d6ff7fdg10/dfbff7fffff67g11/dg25/3fffdfaffe7fffffdfbfffff",
  "fff67f6g11/6ffeffefff5g17/ag17/bffffefdffffbffffeg12/bdffffeg17/affffeefeg10/dffffefeg",
  "44/ef9fff7g29/efafffff9g11/ag11/cfffef9fffffcfff7f9g243/7ff7fffffeffffffff6ff6ffffffff",
  "efefff7ff7ff7fbg17/ag23/b7fffff7g10/eefffff6ffffb7g11/eg34/dg11/dfffffdeg10/dg24/effff",
  "deg10/dg243/7ffffffffaffffffff7fe6g10/aaffffd7g16/97ffff9fffffe7ffffdbfffff3ff7fe6ffff",
  "e6ffffceffffeeffff82ff7ff3ff"]

/-- Packed bitset 3 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask3 : Nat := sunMask% [
  "fffffff8g10/eeg16/73fffffdg17/dg22/7bg17/9g53/7fffff7g11/7g184/77fffffbg16/7g30/bg46/e",
  "g30/dffffeeffffeg17/eg18/dg22/7g17/eg198/eg58/77g11/9fffffefffffbfffffdffff7g18/bfffff",
  "eg23/9g16/edg16/77g17/eg11/dfffffbffffe5g40/71g275/7g16/eeffff7ag10/7bg17/3g46/e8g29/7",
  "g23/7g17/7g64/7g17/eeg64/7g53/eg65/7g17/eg24/ag17/bg11/bffffeg12/bfffffeg436/eg17/7g56",
  "3/"]

/-- Packed bitset 4 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask4 : Nat := sunMask% [
  "fffffff9g10/77g16/77fffffdg35/5ffff7bg17/9g11/bg41/7fffff7g11/7g53/7g131/7fffffbg47/bg",
  "53/eg22/75ffffeeg22/e7g17/dg22/7eg16/eg150/bg17/eg29/eg17/ag35/bffff77g11/1fffff6fffff",
  "bffffeeg23/bfffffeg11/dg11/dg16/edfffffag10/77g17/6g10/edg10/e5g17/eg11/dg10/60g28/7bf",
  "ffff7g11/3g23/bfffff7g11/3g17/dfffff0fffffbg17/efffff0g17/cg11/6g17/bg23/eg17/0fffff6g",
  "17/dfffff0fffffbfffff7g16/6effff7bg10/7bg17/3g17/dg28/e8g11/bg16/77ffff7g18/7g17/7g53/",
  "7g10/7g17/e6g17/7g17/7fffffeg17/effffeg29/7g17/7fffff67g64/67g16/effffff7g40/eg11/eg36",
  "/effffeeg412/6g23/7g521/7g29/7fffff"]

/-- Packed bitset 5 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask5 : Nat := sunMask% [
  "f7f7ff11g10/37f3ffffffff9dbfff57ffff9dffff57f7ff1fb3ffffbg15/75ffff1bb7ffb7f3ffdbffff1",
  "1g10/bbbbfff7f7ff51f3g14/df97ffdcbbffd3f3fff7b7ffffffff73b3ffdf9bffffbbffd9g18/bg10/19",
  "fff74dfffdfdfffffffff95ffff3g11/3fffffdfffff77ffff77ffff77fffff7g10/bg11/7fffff9dfffff",
  "5ffff57ffff9dfffff5g11/7dffff1fffff9ffffffag10/ecg10/d8g10/b9g10/eaffff9bfffff9ffff5ff",
  "fff4cfffffdffff6fffff88ffffbdg10/1fffff9fbfffefafffff7fffdfbfff7f3fff7f6fff7f7ffffffff",
  "fdfffffffafff9fffff1fffff2f6fffffafff2fffff0g11/bf3g14/1bfbffffe2ff7ff7ffdffffff3f3fff",
  "faeff57f7ff13b3ffffbbffefeefffffffff3afff6fe6ff0ff2ff5be2fff3bfff4fafffffb3ffffdfffaff",
  "affb9fbfffeeeffffdffffccafffbdfffbddfffffffffbffbffecfeffffffffbbffffe8cffff8feffaefaf",
  "fffdg15/bbdfffdg11/99ffffffbaff9f9fffaebaffdfdbg14/9bbbffffffffabbfffdddfffffffffcddef",
  "faebfffcafbff8dffffeebfffbbffff57f7ff0fffff99fbff26f3ff1ff7ffadfbfffff3ff95g10/93f3fff",
  "efbfffafbff99ffffb8ffff00g10/63f3fffffffffaffff3bf3fff7f7fff7f6fffbfffffefafffff7fffdf",
  "ffffff7fff7f6fffff7fff3f3fffffafffffffff9fffff0fffff9fefffcf7fffff7fffefffff0fffffff7f",
  "fdfdfffcdf6ffdfffffb6f6ffffd7ffbebeffd3dfffd7deffffffffd7d7fffedfffabbeffbffffff0fffff",
  "6b6ffafbeffe3feffdddffff0fffffb97ff57f7ff39faff1ffbff2ef2ff1ff7ffaffaff53ffff0ff6ff57f",
  "7ff53f7g14/ddg16/44f6ffffffff80ffff7fffff1bf3ffffffff7ff3ff7fffff3ff3ff3ff7ffbfffff7ff",
  "3ffbg44/7ff3fffff7ff3ff7g11/bffbff7fdfff77fbff9ffffff7f7g14/d3d3ffffffff57ffff33d3ffdd",
  "9bffbbfbff9fffff39ffff9597ff37f3ffffffff73bfff5fbfff1b9bff57d7ff1ff3ff1ffbff27afffffff",
  "ff9cg10/5fd7ff5ff7ff97d3ffccfaffaebaff9d9fff2f8fff64f6ff4ff2ff46c6ff4f9fff44ffff9f93ff",
  "ffffffcg17/dfffffcfdfffdfffffcg13/dfffffffffefeeffdfffffffcfffefceffcfcfffcfcg27/4ff2f",
  "fffffff6ff7g17/7g14/7f93ffcffeffffaaffff9fff7f9fff4f86ff5fceffffc2ffef9fff4fcfffdf9g24",
  "3/7ff7ff3ff3fffffbff2ff7ffbfbg12/3ff3faeff7g11/efaaffffffffbg11/3fb6ff7ff7ffefeaff2fbg",
  "11/b3ff5ff7fffff2fffffbff6ff7ff9f9fffffdfffffffffdfd6ff5ff7ff1ff3ffffffffafffff9f9ffff",
  "f9fff1f97ffffffff6ff2ff6f9fffff9fff1f93g242/7ff7fffff2ff9fffff7fefffffffffbfaaff5fd7ff",
  "ff8eff5ff7ff5f93ffdf9fffbffbffff9fff3fffff5fe6ffbf9effffeeff5fdfff7fafff5fd3ff"]

/-- Packed bitset 6 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask6 : Nat := sunMask% [
  "f7fffff9g10/77g16/77fffffdg35/dffff7bfffff7g10/7bg11/bfffff7fffffbg29/3g17/3g17/bg29/3",
  "fffff7g131/7fffffbg47/bg11/efffffbg11/7fffff6g11/7fffffeg29/eg17/7g23/dg17/dfffffeg11/",
  "7g155/bfffffeg11/cfffffbfffffdg17/cg11/bfffffafffff8g29/bg17/bg16/eeg23/bg10/effffffdg",
  "10/edg16/edfffffeg11/7g11/bffffe6g10/edg11/dg17/efffffefffff9g10/e0g11/7g17/bfffff7g11",
  "/bg17/dg23/7g17/9fffff0fffff9fffffeg11/efffff0g17/dg11/6g17/bg23/eg17/0fffff6g11/7ffff",
  "fdfffff0fffffbffff77fffff9ffff7fffff7effff7g11/7bg17/3g17/dg16/76g11/0g10/7bg16/7fffff",
  "7fffff7g65/7g11/7g17/7g18/7g17/7g17/7g34/77g10/77g10/7fffff77g10/7fffff67g11/cg23/7fff",
  "ffcffffeefffffdg10/66g11/7ffff6ffffff5g16/eg23/eg11/eg41/efffffeg47/eg83/eg275/6g71/7g",
  "11/6g17/7g65/eg17/7g275/7g83/7g29/7fffff"]

/-- Packed bitset 7 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask7 : Nat := sunMask% [
  "fff7g14/bffbg14/77ffff9dffff5g30/dg10/b7f3ffdfffff3g11/bbfbfffff7g27/dfbfffbg17/bf3fff",
  "ffbfffffbfff9g35/dg46/7g11/7g17/bg17/9dfffffdffff5g12/dg11/7g18/eg23/cg10/b9g10/eeffff",
  "bbg10/7fffff6cfffffdffff6fffffa8g28/efafffff7fffdfffff7fffffffefff7f7fffffffffdfffffff",
  "afff9fffff5fffffefffffffafff2fffffeg11/bfbg39/bfffffffeffdfffffbbfffffffbffeffefffffff",
  "ffbg10/affaffdbfaffffffffeffffffffbg22/eeg11/affffffffbg11/bffbfffffeffffffffbbfffffbf",
  "ffffbg28/bfffffdg23/9f9fffeebaffffdg15/bfbbffffffffabffffdddfffffffffcddfffbfffffcafbf",
  "fffffffeg11/d7f7ffeg11/aeffff9fffffedfbffffffff9dg17/efbfffafbff99fffffdffff80g13/bg14",
  "/bbfbfff7f7fffffeg11/afffff7fffdg13/efffff7fff7f3fffffafffffffff9fffff0fffff9fffffcf7f",
  "ffffffffefffff0g29/eg17/3g17/7g11/bg11/0fffff7g11/3fffffdfffff0fffffbffff57f7fffffeff7",
  "fffffbefeff9ffffffffaff73ffff9ffefff7f7fff7f7g14/ddg16/7cfeffffffff94g10/9bfbg14/7g11/",
  "bg11/7fffffbg47/bfffff7fffff7g11/bffbff7fdg34/3dfffffffff57ffffb3d7ffdfffffbbg11/bffff",
  "bfdffff7f7ffffffff77ffff5fbfffdfdfff57f7ffffffff7fffffffag10/dg16/5ff7ffffffffddfaffaf",
  "bfffbfbfffffffff65g10/47ceff4f9fff45ffffffdfffffffffeg17/dfffffeg11/cg13/dg12/effdg17/",
  "efcfffdg41/eg37/93fffffeffffaaffffdg11/8fffffdfffffdbffefbfffcfcfffdf9g243/7g17/afffff",
  "bfbg15/bfeeff7g13/aeg20/7fbfff7ff7ffffffff2fbg11/bfff5ff7fffffeg14/dfdfffffdfffffffffd",
  "fdeffdff7fffff7g26/5g11/7ffeffffdg255/7ffffffffeg10/eg11/aag14/dff7ffffffffdf9g11/9fff",
  "ffffff5fefffffdeffffeeffffffff7fafffdfdbff"]

/-- Packed bitset 8 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask8 : Nat := sunMask% [
  "8f22863f22a18f6088ffaf8ffffffc0f2fc15ffd900f20f40f2cf00ff1842f208g24/00f208c8feff15ff3",
  "94ff2099afb88f9d331fffffffbf311ff5f11fdd33bf953f1fffffff95315fffffffd5b19ffdb9dfbfbbff",
  "9d719g13/95331fd5ffdfd5f91ffdf99fbdb9940f22ffbfaaf14f28f0ff20f2ff22f44f6ff11f39f20f20f",
  "62f66f10fb1f44f66faafabf13f71fffffff00ffff44f6ff4ffaff8cffcf4ff28f9efb8f20622163f22330",
  "62116f66652426236022f1313391ffffff6f2a41602b31f02f01aaaabfb1371fffffff302ff1f46645602a",
  "f9e66f456f2211fffffff00220f3f373f0a2f0fff208fffffff11bf3f733b3f04200f02240f00f18f0f200",
  "fafabff11f19fffffff00ff4f40210f00af8f40f0fff0201fa9bc8f4f6f4ffffff10f200ffffff6ff76651",
  "f3f111f39500f20141f24000fb3051f31feefeg20/0ff20042fef8f5ff116ff2019afb8a324f206bfa22ff",
  "ffff2f42106466766042f8315391315f13f062402f4b10644646aaefbf315719fffffff9dffd305208644e",
  "ffaefffa6f4201bedf88ccceffeffeffdceedfcfcfdfdccfffeefeffdddfdfdccedfccfedfcccfdfffffff",
  "efeeffdddfdfffffffcdcfffdcdfdfccfefffccfdfcffedffeffff01062463ff231022008f8a8804022ae2",
  "22f21113b1104f10f0224000fb90622222aafabf111f39ffffff000ff82f2222ff0af80f0f00ffffff9bbb",
  "99g120/00122163f2a232b2220ff200f412227a32f31153f5005a00c033c0755f5fdb9f99aababf111739f",
  "fffff457ff4323222401af8041f00fffffffafb8810f2617ff23610f2219ff20014f32251f2f811f39110f",
  "2f051f248d4ff5450f200bafabf5df75dffffff54fff410f22050fafc14ff0fdff20f9aff882223af63f32",
  "25467441f47008c8bff4803f11153912043004f236fffffff488340eeefff511719ffffff004ff1888b985",
  "f5ffd262f224f03019a9ba83317f177ffb31b37931f179f5757f75397f1331791dffffd5737d9135f9f531",
  "791bbffbfff1799ffffff931ff1f31791ffffff1f1f915f1791dfdffd01f2f06ff222113f00ff22a32722a",
  "2c9faf831139111521041624f014b10414228abaafff3373bg12/2ff222450af8451f004ff201dfdfcf0f0",
  "6326ff7f21f27001f1715ffc6224f16ff1ff7910f460f4f264f1fff114f0600efaebf1f1f19ffffff0ffff",
  "00f060f4f0ef88f0f10fff601bfbfaaffffff6bf626fa220c4f42000e0222ffffff1b13d5fb533f4e22c01",
  "a0b114afa44baaaff1b171dfffffffa0ff00e0a00fb1bf90e0f044f06019e9fa8g120/a00f2063f2a37232",
  "221f131904022fc402f0111395106a00f2224200ab18g12/1f3719fffffff3aff2a62322c88ff8ffffff4f",
  "0611fafb8a0f0f606ff2621f6a402f06401f0262ffffffff13d10f42405f2240ff2bf24f024fbfbbg14/4f",
  "4ff44f46444f0af80f0f4c6f03419f9bc894022ff7f222ff2a201f03201603f2dccefe9fdbf9104220d022",
  "e210fb30fffffffaaaff55777dffffff180ff0544664500afc766f6f7f02319a9ba88a8baa63f22298ab8a",
  "1f1f1306122fffffff1513936ff646f32262f00f12e88a8aaaafbf11179bfffffff26ffff00242400afa6c",
  "4f47ef8a8f9adb8a120ff063fff2302ff00f0ff0050ff2409ff0fffff188cff84f2fff000ff0404ff0aaaf",
  "ff1f9ff9ffffff008ff0cccfffffffff840ff85f1ff19f9ff822a23a63f22698aaa90fa204f4f22a66e6ff",
  "1193b100ca0840a240408f10f28200bbbbff31f759ffffff5ceff4f19711e88af8159f316faf63da9b88"]

/-- Packed bitset 9 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask9 : Nat := sunMask% [
  "f22863f22a10f2080ff2f8ffffff40f2f811ff9900f20f40f24f00fb1840f208g24/00f208c8faff15ff19",
  "4ff2099afb88f95331fffffff97311ff5f11fd5333f953f1fffffff95311fffffff95b11ffdb99fbfbbff9",
  "5719g13/95311fd5ffdfd5f11ffdf99fbdb9900f22ffbfaaf10f20f0ff20f0ff22f44f6ff11f39f00f20f6",
  "2f26f00fb1f44f64faafabf11f71fffffff00ffff44f6ff4ffaff8cff8f4ff20f9afb8f20222163f223302",
  "2116f66452422236022f1313391ffffff6f2241202b11f02f01aaaabf31371fffffff202ff1f46645602af",
  "9646f456f2211fffffff00220f3f333f022f0fff200fffffff113f1f333b3f04200f02240f00f10f0f200f",
  "afabff11719fffffff00ff0f00210f00af8f40f0fff0201fa9b88f4f6f4ffffff10f200ffffff4ff76651f",
  "3f111f39100f20141f24000fb1051f31feefeg20/0ff20040faf8f5ff114ff2019afb88204f2063f222fff",
  "fff2f42106446766042f0315391315f11f062402f4b10644644aaefbf315719fffffff9dff9205200644ef",
  "faefffa6f4201badb88ccceffeffeffdceedfcfcfdfcccfffeefeffdddfdfcccedfccfedfcccfdfffffffe",
  "feeffdddfdfffffffcdcfffccdfdfccfefffccfdfcffedffeffff00022063ff231022008f8a88040222622",
  "2f2111391004f10f0224000fb10622222aafabf111f19ffffff000ff02f2222ff0af80f0f00ffffff9b9b9",
  "9g120/00122163f2223232220ff200f412226232f31113f1005200403340555f5fd99f99aababf111719ff",
  "ffff455ff4223222401af8041f00fffffffafb8810f2217ff23210f2011ff20014f32251f2f011f39110f2",
  "f051f24054ff5450f200bafabf55f75dffffff54fff410f20050faf814ff0f5ff20f9afb8822232f63f322",
  "5467440f03008c8bff4003f11113910043004f234fffffff400300eeefff111719ffffff000ff1888b985f",
  "5ffd262f224f03019a9b881317b173f7b31337911f179f5757f75317f1131791dffffd5337d1131f9f5317",
  "91bbffbfff1799ffffff131ff1f31791ffffff171f915f1791dfdfdd01f2f06ff222113f00ff2223272222",
  "c9faf811139101521041224f010b10410200abaafff3373bg12/2ff222410af8051f004ff201dfdfcf0f06",
  "306ff7f21f27001f1711ff06224f16ff1ff7910f460f4f264f1fff114f0600afaebf1f1f19ffffff0ffff0",
  "0f060f4f0ef80f0f10fff601bfbfaaffffff6bf222fa22000f02000e0222ffffff1b1391fb531f4a22400a",
  "0b114af200aaaaff1b1719fffffffa0ff00a0200fb1bf90e0f004f02019a9b88g120/000f2063f22332322",
  "21f131104022f4002f0111391004200f02240000b10g12/1f1719fffffff32ff2222322c88ff8ffffff4f0",
  "211fafb880f0f606ff2621f22400f02400f0262ffffffff13d10f42404f2240ff2b724f024fbfbbg14/4f4",
  "ff44f46444f0af80f0f404f03419f9bc810022ff3f222ff22201f03201403f2dccefc9f9bf910422050226",
  "010fb30ffffffbaaaff55577dffffff100ff0544664500af8766f6f5f02319a9ba8888baa63f22298ab8a1",
  "f1f1304122fffffff1113934ff646f32262f00f12c88a8aaaafbf11171bfffffff00ffff00202400afa444",
  "f47cf8a8b9a9b8a000ff063fff2102ff00f0ff0050ff2401ff0fffff188cff84f2fff000ff0400ff0aaaff",
  "f1f1ff9ffffff000ff0cccfffffffff040ff05f1ff19f9ff822a23263f22298aa890f8200f4f22266e6ff1",
  "1939100c20040a240008f10f08200bbbbbf11f719ffffff44cff4f19311c88af8159f116faf239a9b88"]

/-- Packed bitset 10 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask10 : Nat := sunMask% [
  "f9fbfb77ff7g19/ddfbff57fffd99ffdf59f3dfffffff5ffbd9g24/15f3dfdbffff37fffbffffffbbfbfbf",
  "bfbfbfffffffff777ffffffffdffbfdfbfbfffffffbg18/dbddfbfbfff9ffd9g16/73fffffdfffff1fffff",
  "fffdffdg12/7g11/3fff7fddffff53ffdfbbffff73ff7fb1ff5f77ffffbbffffdbffdfffffff99ffff55ff",
  "ff5g24/9fbf9f7ff67feef77g10/73feeefffbfbd9ffffffffbb51f0ab75fffffffeeffff9bfdffffffff5",
  "fffdf4ee47ffeafdf6fff5g13/9fffff7f777fef6f6g13/dfbfff7f3f7f8fedef3f3f7fffffff2fed6ffff",
  "fff9ffdffffffff2fffefffa76f2fffef4g11/afbfefdg10/7ff7ffffffff7fffffddfbfff3f3fffffeff5",
  "5f7ff22fffff3fbffeefeg20/0ff2ff52fefff5g10/befbg122/dddg10/eeeffffffffdfdfffeefeffdfdg",
  "15/eccfdfffffffefefffdddfdfffffffcdcfffdeffdfceg17/effff999fffe7ff6ffff77fffffff9f9f7f",
  "efabffffd3ff98ffdff1bf5fa0fbdff2fbfffafbff999fffffffff809fffbfb37fffcbg14/bbbbg122/9f9",
  "ffdeff6e6fff666ffffffffdff7fffeffffdff58fdeccffb7f7ffdf5fdf9fddafbeff9f9ffdffffffdffff",
  "cbfb666effefe8f9ff5g10/ec99fbf97ffeff7ef6e7ffffff9ffffbdffafa53ffd19ffefe51f3dff4ffdf5",
  "6fed4fbfaffddffddg12/5ff2e2ffffff54g10/9afff8bfbbff6fff767fe776ffffffbfbfffefbfff7ff3f",
  "fbfffff7fb37fffffffefaffaeg17/7feffbbfbffb7g17/bfbbfbffdff97fffff7ff7f7g12/dffffffbd7d",
  "fdfffff5fb7d93bdfdfdb9fd3bbfffffffff9ffffff9bfff9ffb7f3ffffffdf9ff9ffffffdfdffdfdfbf96",
  "ff6667fff66g12/cdfafa77f7ffdddeff5ff37fffffff47faf8afaaffffbffbg12/2ff27a67cefc459ff8f",
  "fffffffdfefffffffeffffeffffeeg12/cfffffdfffddcfdfcg12/dffffffeffeffdfdfddg12/cfdecfdfd",
  "ffdcfdffcg18/7ff66fffe66g19/5bf3ddffffffdfbbd93f8bf95ffedfbbaaffbb9fddfffffffb8ff95fdf",
  "5ffbdbf99f9ffdffffff9f9fe9g240/9f9ff9fff77fffff66ffffff9fdf73fffffffff3d19fceccdfbf53f",
  "fffffcf8adfbffbg14/cffffcffffffefeafa8f9ffcffffffff9bf99f9bfffff66ffffeeeffffff9f9ff3f",
  "fceffffffff9fceecdfb3f73ffb70ffffffffeg15/1f8ff85fc6667ffafe7g143/e7fff6g12/bfbffbeebf",
  "fffffff3bbffffffbfffa2bff2e6fff6aabfffbg11/afbffafeg10/a6fffaffffffbfbfffffbfffffff66f",
  "fefeg14/eeg10/dcfccfdff55fccfdffe9fd0ffbffffdffd9fffffffcfffcfd9fdbfeeffafddff1fffffff",
  "e9fea"]

/-- Packed bitset 11 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask11 : Nat := sunMask% [
  "g36/dfffffdfffffdg11/dg85/dffffffbg35/bg46/dg137/eg17/eg35/eg23/eg42/eg17/bfffffbfffff",
  "eg17/eg53/bg35/bg11/effdg14/bffeffeg20/affafffffeg17/bg122/dfdg12/effffffffdfdfffeffef",
  "fffdg27/efffffdfdfffffffffcfffffdg29/dfdfffeg17/9fffffeffbffffdbff9g20/bfffffbff9fdfff",
  "ffffff8g13/dbg14/bffbg124/dg12/eg17/effffdfffffdeg23/effff9g24/eg20/dffffffffeg14/9fff",
  "fffffaffdfffff9ffeffdg23/dg17/dffeffffffffdg11/9g47/bg47/bg23/bfffffffdg45/dg11/dfffff",
  "bg17/bg17/dg23/effeg20/effag10/dfffdg11/cffaffafbaffffbg15/effaffffceffcg23/eg23/effff",
  "fdfffffcg23/effeffdg17/cfdeg86/dfffffbfbbffbf9g11/bfffdfdfffffdbg14/9f9g267/bg14/bffff",
  "eeg14/efffffbffbg28/eaffeg17/dffffffffeg14/df9fffffdeffffffff9fdeffdg35/9fbg12/ag292/e",
  "g11/cg47/dfffffeg21/"]

/-- Packed bitset 12 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask12 : Nat := sunMask% [
  "g36/dffffddfffffdg100/bg39/bfffffffbg17/bg158/eg17/eg20/dffbbg18/dg12/dfffefffffeg35/e",
  "g23/bg23/eg53/bg32/dg17/dfffffbg14/eg23/afffffeg17/bg136/efffffffffdfdfffeg35/efefffdf",
  "dfdfffffffcfffffdg35/efffeg13/9fffffeg11/9fffdfffffffbffbfffffbfffffbffbf9fffffffffafb",
  "fffbfbfffffcg15/bfbbg132/eefffeg22/dffdg18/dffffdffffffffdfffffffffdffffcfffffffffefeg",
  "17/dg24/9ffffbdffffadfffff9fffffdg11/dffeffffffffdg20/efeffffffdg11/9ffffbg14/eg15/eg1",
  "1/bg22/beg23/bffffbg18/bffffbg40/dfffffffdfffffbfffffdfffffbg17/bg17/dg47/dg13/dfffdg1",
  "1/dffbffbfbfffffbg15/bffbffffdfffdg28/eg28/dg35/ddg14/deg10/dffcg51/bfdg10/ddffbbfbfff",
  "fffffbbffffdfddg14/dfffffdbfbg14/9g267/9fdffbfffffffffbd9ffdfddffffdbffffffcffeffbffbg",
  "28/eafacfdffcg22/eg13/df9ffbffdfffffffff9fdffddfffffbffbg26/dffffcdfdeg152/eg23/eg29/e",
  "fffffeg17/eg17/eg27/eeg20/eg11/dfdg18/cg11/9g11/cffdfffffeffaffdffdg11/b"]

/-- Packed bitset 13 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask13 : Nat := sunMask% [
  "fffffff7g23/dffff77ffff9bffff5dg10/dg29/b5ffffdbffff3g11/bbfbg45/bg19/bfffffbfffdg77/d",
  "ffff73g10/77fffff3g10/bbffffdg11/9bfffff5ffff5g30/7g23/eeffffbg17/3bg10/eeffffdbg10/7f",
  "ffff4g11/6g23/7fffffff7g15/dfffff7fffffbfefff7f7fffffffffefefffffffffdg11/6g11/6fffff4",
  "g11/bfbg17/7ffffffff7ffffffdfbfff7fffffffeff55f7ff33fffffffbffeffeg20/2ff2ff5bfefff5g1",
  "3/bg146/dfffffeeg24/dfffffffffefffffdddfffffffffcfdfffffffffceg28/e7fffffff7ffffffff9f",
  "9fffefabffffdfff9bfffff5fffff7fffffefbfffafbff9d9fffffffffa2g12/dg15/bbbbg131/6fffff7g",
  "10/dg11/dfffffdeg10/dfffff9g11/bg18/efffffeg29/eff7ff7ffffffff9g11/73ffff9ffefff5f7fff",
  "7fffffefffffbfbffddg28/d4g10/9bg16/7g11/bg11/7fffffbfffff7ff7g38/bfffff7g17/bffbg39/bd",
  "fffffffff5fffff3bdfffdf9fffbbg16/bbfffffff7ffffffffdg11/dfdfffffffffeff7ff7g18/dfbffff",
  "ffffdfdfff5ff7ffffffffcffbffafbbffffbg22/7cfff459g11/dfffffffffeg23/eg11/cg23/effeffdf",
  "dg15/efdeffdfdfffffdg24/7fffff7g38/bf9bfffffeffbfaaffbf9g11/8fffffdfffffdbffbfbg11/9g2",
  "52/7g14/bg17/bfeg15/efaeffbg29/efeeffafbg24/6g14/dfdfffffdfffffffffdfdeffdff7ff7g29/5f",
  "dfffffffff7ffeff7g289/eg11/cg17/9g29/9fffffefffffdg15/"]

/-- Packed bitset 14 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask14 : Nat := sunMask% [
  "g36/7fffffbfffff7g41/3g23/bffbfbg250/77ffef7g11/73ffefffffffd9g14/af7fffffffffefffffbf",
  "dg16/efffffafffffff5g27/eg17/bg11/eg17/eg30/7g22/bg17/7ffffffff7fffffdffbg11/eff5fffff",
  "2ffffffffbfffffeg20/2ff6fffffeg14/bffbg146/dfffffeg35/efffffdfdfdfffffffcfdg39/efff6ff",
  "ff7ffffffff9fff7fefffffffdfff9fffdfffff5fag17/9f9fffffffffag13/cg15/bfbg252/eff7ff6fff",
  "fffff9ffffbdffffb7fffff9ffeff5g11/5ffffffffaffdg20/7f2ffffff5g11/9ffffbg89/bffbffbg20/",
  "bbfbg30/dfffffffffdfdfffffdffffdbfffdfdfffffbg17/bg10/bg54/dffbffffffffdfdfffdg11/dffb",
  "ffbfbfffffbg23/dfffdg28/eg28/dg18/dg14/dfddg15/effffdffdffdffeg21/7ffffe6g25/dg11/dff8",
  "ff9fffeffffaaffff9ffdg14/dfffffdbf9g14/9g253/7fffff6fffffff9fdf73g11/3bfcfccffff57ffff",
  "ffcffeffbg17/effffeg11/b8fdffcg21/67ffffeffffffffdf9ff3ffcfffffffff9fceecdfffff3fff70f",
  "fffffffeg15/1fbffag12/7g267/66ffffeg15/eg11/cfccffff77ffeffffffff4ffbffffffff9g11/eff9",
  "ffbffeffaffdff1ffffffffbffb"]

/-- Packed bitset 15 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask15 : Nat := sunMask% [
  "fffffffff7g20/dfffff5fffffdfffdg43/5g44/7g17/bg25/bfffbfffffbfffffffbg15/7f3g21/bfbg12",
  "6/efff777f6f7g13/effefdbfbbd9ffffffeffef5efaffffffff9ffffffbf3f5fffffff3faff3fffeffff6",
  "eg29/7ffffeeg16/9bfffffbffffcefffffeffff9g19/7fffffffffafffffdf7fffffffffcg12/bg17/7g1",
  "4/dffbfbdffff7cffecf4ffef62fff76fffffffffeg23/6fffffefefffff3ffffff9ffbg152/effeffdfff",
  "dg31/dfdfdfffffffcfffffdffffffffeg30/7ffff6eg16/eg10/cfdfffff4fffffdffffefffffeffff9f7",
  "g15/367fff4effffeg11/bg129/effff67ff66g21/5ff5effeeecfffc47fff5fdffffdffffffffdffdffff",
  "ff6f7ff67f7676ff7efeff5ff5g10/edfffffffff67f7fff6g13/dffefe1ffbff9ffefb5ffe6fdfff7f5ff",
  "efffffaffdg11/5ffff71ff772fffffe5g11/9ffffag14/67g17/bffff5bffffdff9g15/bg10/57fdg11/3",
  "ff9ffafffffdg14/9bf8g30/dffffbbfffdfffffffdffffd9fffdfdfffffbg28/bg23/dfffffffff77fff7",
  "f7g13/dffbffbf1fffbfdfffdfff7fbfffffdffbffbfbfffff377g13/bff77fffdfffdg28/eg21/effffff",
  "dg11/cffffff9fffff9ffffffffbfd9g14/befffffff9ffeffbffffffffbfeag249/7f77f766g15/eefcff",
  "5fd7dffedcfffe464fef5cg26/eff6ff7777ffcffeg16/eeg10/7g29/d1afcfc8ffff44ffffffcfffffbg1",
  "7/effff6ffffffffeffa8f4ffcg26/eeg16/cfffffffff9fcef8dffefe3ffff1ffffffffaag14/5f6ff6df",
  "deffffffff7f6g24/777ffefeg24/7fffeeffffe66ffbffffffafabfeffffff7g17/7f7fffefeffeff7g10",
  "/eeffffffeg23/eg17/eg11/eg11/bffffbffffffaffff3eg11/affffbffffffbffffbg120/"]

/-- Packed bitset 16 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask16 : Nat := sunMask% [
  "g36/dfffffdg146/bg25/bg21/bfbg134/eg20/dffbbd9fffffffffefdffag19/dg16/efffffeg35/eg16/",
  "9g11/dffffffeffffbg29/bg17/dg12/bg32/dg11/dfffffdffeffbg14/eg23/efffffeg14/bg155/effff",
  "fdg35/dfdfdfffffffcfffffdg81/dg21/9g17/bfffffcfffffeg11/bg134/efffeg22/dffdffffffcfffc",
  "cg11/dffffffffdfffffffffeffffefffffffffefeg16/edg35/ebg14/eeg10/eg26/bffffag18/bffffag",
  "14/eg23/dbffffdffbg26/dg14/bffdffag20/dbfbg30/dfffffbfffdfffffffdfffffbg11/bg83/dfffff",
  "bfffffffdfffdg14/bffbfbfffffbg15/bfffffffdfffdg28/eg28/dg11/eg24/dg15/efffffffdg16/eg2",
  "56/eg16/effcg15/efeefeffeg26/effeffffffffcffeg16/eeg40/d9ffdfd9ffffceffffffefffffbg31/",
  "effbffcffcg27/eg16/dfffffffffdfdff9dffefebg29/dffffedfdeg152/eg23/eg29/eg23/efffffeg11",
  "/eg137/"]

/-- Packed bitset 17 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask17 : Nat := sunMask% [
  "g189/bg25/7g21/bfbg131/7g23/dfffbfbg11/dffbg17/bfdfffffffffbff3g39/7g22/9g11/dg11/9g29",
  "/bg17/dg12/bg32/dffffbfffff7dg10/7g53/7ffffff9g161/dfffdg131/dg21/9g23/7g17/bg252/7g29",
  "/bg49/7fffff7g23/bg38/7bfffffffdg15/bg10/77g13/7g11/dg14/bbfdg36/bfffdfffffffdg17/bg62",
  "/7g20/dfffffff1fffffffffdg14/bffbfbfffff37g22/dg61/dg11/dffffff9fffff9g35/9g14/bg278/d",
  "ffdff7g11/7g35/7ff7ff7ffdg61/dfffdfd9ffffd5g12/bg22/7g11/bff5ffdg44/dg11/dff9dg10/9g24",
  "/5ffff7ffdfffffffff7g251/bffffbg120/"]

/-- Packed bitset 18 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask18 : Nat := sunMask% [
  "g36/7g98/7g77/7f7g155/7ff6g20/dffffd9g11/dffag17/3fdg12/3fffeffff6eg34/eeg16/9bg10/ceg",
  "40/afffffdg11/cg12/bg17/7g14/dffbg11/eefffffffag14/eg23/efffffeg14/9ffbg152/efffffdg35",
  "/dfdfdg58/7g28/cfdfffffdg21/9g17/37ffff4g17/bg252/eff7fffeg19/5fffff9ffeff5g11/5ffffff",
  "ffaffdg20/7f2fffffe5g11/9ffffbg14/6g18/bg10/dg29/57g13/7ff9g23/9bg38/bfffdfffffffdffff",
  "fbfffffdfffffbg83/dffbffbfffffbfffffdfffffbfffffdffbffbfbfffffbg23/dfffdg28/eg28/dg18/",
  "dg16/ddg15/efffffffdffeg13/eeg400/d1afcfc8ffffd7ffffffcfffffbg22/7g11/b8f4ffcg27/eg16/",
  "cfffffffff9fcef8dfffff3ffff9ffffffffeag14/5f6ff6ffdeffffffff7f6g375/"]

/-- Packed bitset 19 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask19 : Nat := sunMask% [
  "g36/7g98/7g43/bfffffffffbg25/7g23/bg131/7ff6g25/d9g11/dffaffffffff9ffffffff3fdg12/3fff",
  "fffff6g30/7ffffeg17/9g23/9g29/ag17/cg12/bg17/7g20/dg77/9g155/efffffdfffdg31/dfdfdg58/7",
  "g36/dg21/9g17/3fffff6fffffeg11/bg295/eg16/bg19/7fffff2fffffeg17/bg14/7g59/77fdg11/7ffb",
  "ffffffffdg14/bbfdg35/bbfffdfffffffdffffddfffffdfffffbg28/bg54/dfffffffdfffffffffdg11/d",
  "ffbffbfbfffffbg23/dg32/eg28/dg11/effffff9g14/bff9g14/bffffffff9ffeg11/bfeag252/7f77g16",
  "/effcg17/74g31/eff6ff7fffffcffeg16/eeg40/d9g10/d5ffffffcfffffbg17/effff6g11/bff4ffcg26",
  "/eg17/dg15/dfffff7ffff9ffffffffag15/5feff6ffdfffffffff7f6g24/7f7ffeg26/7g21/bffbfeffff",
  "ff7g19/7fffffeffeff7g252/"]

/-- Packed bitset 20 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask20 : Nat := sunMask% [
  "64ff4d80ff5f4eff4f04ffcb88ffc92fff4b02ff4989fff910fff911ff5988ffd926ff6bccffcf40ff4900",
  "ffff20ff4f44fffd08ff69ffffff9bffdb55ff51d1ff5f51ff5fddffd9d9fff975ff53f3ff51f3fff355ff",
  "5151ff7fdfffd97fff73ddfff9d9ffd951ff75f9fff951ff5151ff7971ff51d9ffdb0cff418cff570cff4f",
  "fffffff9ff512cffc38affcb6bffeb1aff4119ff5188ffc92eff6bfcffcd0fff4188ffe1a9ff4108ff4f08",
  "ff65f8ff41ffffff15ff5fa0ff5f88ffff04ffff10ff4f64ff4f02ff4f11ffef14ff4f99ffdfffffff66ff",
  "6f8cffcf02ff4f00ff6f20ff5f55ff5f44ff6ff0ff4f99ffdf4ffff1c0fff740ffffcefff951fff1ffffff",
  "42fff141ffff52fff1f1fff1c9fff966fff3ecfff941fff140fff160fff3f0fff1eaffff51fff9d9fffdff",
  "ffffc6ff5f00ff4f0fffcf00ffff64ff6f0aff4f09ffef11ff4f55ff7fa8ffcf26ff6ffcffef00ffff19ff",
  "7f20ff4f00ff4f11ffff0fff5ffdffdf84ffe9ffffff80ffcfc4ffcf90ffcda4ffcb82ffcd91ffe9ffffcd",
  "9fffd9ccffcdafffebaeffeba2fffbf0ffe9ffffffc4fffdb0ffe991ffdd99ffd904ff4380ff5700fffff4",
  "ffc100ffc324ffc302ff41f9ffe932fff351ff518fffc926ff6fddffddffffff88ffef20ff6900ff4105ff",
  "6122ffe3ffffff44ff458fff5781ff4f04ffc100ff6124fff30fff4181ffe3g12/88ffcfa6ff638cffc9cf",
  "ffcd00ff61ffffff22ff6bg12/bbfffb94ff49b2ff7732ff6f15ffd1b6ff6334ff4312ff4133ffe310ff41",
  "15ff51baffeb77fff7fcffc910ff6132ff637cff5f10ff4156ff65f0ff4f9bffd915ff51ccff5700ff4f04",
  "ffc100ff4125ff438afff91bffef99ffcf11ff51fcffcd27ff63aeffeb40ff4141ff6121ff4101ff4519ff",
  "7500fff199ffd904ff4f80ff5f04ffff26ffef00ff6ff4ff4f0aff5f0fffeff0ff4ff7ff5f88ffcfffffff",
  "cdffcff0ff5ff3ff7f20ff4fc8ffcf00ffff00ff5f99ffff04ffe184fff704ffef64ffe526ff6324ff670e",
  "ff6905ffe134ff6595ff718cffe966ff67ffffff04ff61f6ff652cffe104fff106ff6104ff619fffff46ff",
  "f586ff5702ff4f26ffc18fffc9ffffff13fff1ffffff16ff4113ff518affcb27ffe38effc902ff4f0fff69",
  "22ff6322ff4122ff6f0ffff19bffd916ff4180ff5728ff5f45ffd3ffffff3cff4bg12/10ffcf11ff5988ff",
  "c926ff638cffd903ff4100ff61ffffff44ff4f00ff6101ff4199ffdb4fff47e6ff7744ffcf44ffc744fff7",
  "64ff4746ff6745ffe756fff755ff77ccffcff7fff7ccffcff4ff4764ff67ecffcfccffcf44ff67fcffcfdd",
  "ffdfa6ff6380ff77f0ff4f84ffc191ff51a6ff6382ff4591fff190ff4191fff9a8ffc9a6ff638cffc988ff",
  "41a8ff61a0ff4180ff41a2ff6382ffcff9ffd9g240/0fff498fffdfffff4f0fffcf0fff49g10/d91ffff91",
  "ffffd1fff598fffc92fff6b8fffc98ffff92fff692fff49ffffff0fff690fff499fffd94fff65cfff574ff",
  "f4fcfffc5cfff556fff474ffff5cffff55fff455fff55ffffff6fff67ffffcd4fff4f4fff656fff45cfffc",
  "dcfff6dffffffdfffdg121/04ffff88fff720ffff14fff120fff924ffff02fff101fff1ffffff11fff989f",
  "ff926fff39cfff9fffffff4fff5f2fff320fff101fff144fff599fff92fffe3ffff772fff4g13/2fff6f2f",
  "ff49ffffff3fff413fff7fefffc92fffe3afffc92fff412ffff1ffff41afff512fff612fff41bfffd9"]

/-- Packed bitset 21 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask21 : Nat := sunMask% [
  "64ff4d80ff5f46ff4f04ffcb88ffc92fff4b02ff4989fff910fff911ff5988ffd926ff6bccffcf40ff4900",
  "ffff20ff4f44fffd00ff69ffffff9bffdb55ff51d1ff5f51ff5fddffd9d9fff975ff53f3ff5173fff355ff",
  "5151ff7fdfffd97fff73ddfff9d9ffd951ff75f9fff951ff5151ff7171ff51d9ffdb0cff418cff570cff4f",
  "fffffff9ff512cff438affcb6bffe31aff4119ff5188ffc92eff63fcffcd0fff4108ff6129ff4108ff4f08",
  "ff65f8ff41ffffff15ff5fa0ff5f88ffff04ffff10ff4f64ff4f02ff4f11ffef14ff4f99ffdfffffff66ff",
  "6f8cffcf02ff4f00ff6f20ff5f55ff5f44ff6ff0ff4f99ffdf4ffff1c0fff740ffffcefff951fff1ffffff",
  "42fff141ffff52fff1f1fff1c9fff966fff3ecfff941fff140fff160fff3f0fff1eaffff51fff9d9fffdff",
  "ffffc6ff5f00ff4f0fffcf00ffff64ff6f02ff4f01ffef11ff4f55ff7fa8ffcf26ff6ffcffef00ffff11ff",
  "7f20ff4f00ff4f11ff7f0fff5ffdffdf84ffe9ffffff80ffcfc4ffcf90ffcda4ffcb82ffcd91ffe9ffffcd",
  "9fffd9ccffcdafffebaeffeba2fffbf0ffe9ffffffc4fffdb0ffe991ffdd99ffd904ff4380ff5700fffff4",
  "ffc100ff4324ff4302ff41f9ffe932fff351ff518fffc926ff6fddffddffffff88ffef20ff6100ff4105ff",
  "6122ff63ffffff44ff458fff5701ff4f04ffc100ff6124fff30fff4101ffe3g12/88ffcf26ff638cffc9cf",
  "ffcd00ff61ffffff22ff63g12/bbfffb14ff41b2ff7732ff6f15ffd136ff6334ff4312ff4133ffe310ff41",
  "15ff51baffeb77fff7fcffc910ff6132ff6374ff5f10ff4156ff65f0ff4f9bffd915ff51c4ff5700ff4f04",
  "ffc100ff4125ff438afff913ffef99ffcf11ff51fcffcd27ff63aeffeb40ff4141ff6121ff4101ff4511ff",
  "7500fff199ffd904ff4f80ff5f04ffff26ffef00ff6ff4ff4f02ff5f0fffeff0ff4ff7ff5f88ffcfffffff",
  "cdffcff0ff5ff3ff7f20ff4fc8ffcf00ffff00ff5f99ffff04ff6184ff7704ff6f64ffe526ff6324ff6706",
  "ff6105ffe134ff6515ff718cffe966ff67ffffff04ff61f6ff6524ff6104fff106ff6104ff619fffff46ff",
  "f586ff5702ff4f26ffc18fffc9ffffff13fff1ffffff16ff4113ff518affcb27ff638effc902ff4f0fff61",
  "22ff6322ff4122ff6f0ffff19bffd916ff4180ff5720ff5f45ffd3ffffff34ff43g12/10ff4f11ff5188ff",
  "c926ff638cffd903ff4100ff61ffffff44ff4f00ff6101ff4199ffdb4fff47e6ff7744ff4f44ffc744fff7",
  "64ff4746ff6745ffe756fff755ff77ccffcff7fff7ccffcff4ff4764ff67ecffcfccffcf44ff67fcffcfdd",
  "ffdfa6ff6380ff77f0ff4f84ffc191ff51a6ff6382ff4591fff190ff4191fff1a8ffc9a6ff638cffc980ff",
  "41a0ff61a0ff4180ff41a2ff6382ff4ff9ffd9g240/0fff498fff5fffff4f0fffcf0fff49g10/591ffff91",
  "ffffd1fff598fffc92fff6b8fffc90ffff92fff692fff49ffffff0fff690fff499fffd94fff65cfff574ff",
  "f4f4fffc54fff556fff474ffff54ffff55fff455fff55ffffff6fff67ffffcd4fff4f4fff656fff45cfffc",
  "d4fff65ffffffdfffdg121/04ffff80fff720ffff14fff120fff124ffff02fff101fff1ffffff11fff189f",
  "ff926fff39cfff9fffffff4fff5f2fff320fff101fff144fff599fff92fff63ffff772fff4g13/2fff6f2f",
  "ff41ffffff3fff413fff7fefffc92fff63afffc92fff412ffff1ffff412fff512fff612fff41bfffd9"]

/-- Packed bitset 22 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask22 : Nat := sunMask% [
  "f6ff4df8g10/eeffefffffffefffcb73ff59fdffff76fffff7ff5ffdffd9ffffffefffeff5ffdd71fffffe",
  "ffeffdffff78ff6dfffffffbfffb7ffffdfdg21/dffffdff7ff5df7ffff77ffddf7ff7fffffddfffffffdf",
  "ffdffffff75ff7g17/7ff5ffdffdffdg121/77ff7feafffffbg10/7effcfeeffcfffff7f7fffefffffcffb",
  "g20/dfffff6f7fff7ffeff7fffff5fe7ff7ff3ffdfffffdffffff7effffffdffffeeffff7ffff1g12/65ff",
  "ff76fff5f7fff9fdfff9ffffffeffffbf7fff37dfff5fffffbfdfff7eg12/dg137/dg11/efffffcfffbfff",
  "ffffdg15/bfcg15/bfefffbfdfffbfffffffdfffffcg11/dffff66ffcffffffff1ffffffffeb7bffd3ecff",
  "fb7fff71ffffff76fff7fbfff9ffffc9fffffffdffddfffffff9fffffeff6bfdff5765fffffaffefffffff",
  "67ff6feffffff1ff5ffeffeffeffefedffffffff5fe5ffeg14/cffeffffffffdffcfffffef71ff7g11/6g1",
  "4/bfffff6g11/3g17/dffff7bffff77ffff7efffff7g17/dfffff0fffffbfffffefffffdffff76fffff0ff",
  "fffbg11/cffffffffdffefffffeffdffdffdg17/dffffffffcffdg14/0fffff7g17/dfffff0fffffbfffff",
  "6ff4g13/eeffef7affeffdffff7bff7fffffeff6fffff7ff5g13/edffcff3g11/eff6fffffff60g11/bg17",
  "/5g10/7ffffffdffff7ffffbfdg11/7fffffdfffbg19/7ff7ffffffbffffff77ff7ff5g10/6effffefffff",
  "fbffdg20/bg10/7efffffbff5fffffcg14/affff7fff7fffff6fffffff6eff6ffffffffbffdf76ff67g10/",
  "7feffffbfffffffeffebg12/7efffff7ff7bfeffefffffffeffffbffff6bg16/6f6fff6ff7ffefffffff6f",
  "ffc7eeg16/7ffff7fcffdg13/76fff7f7fff7fcffcfffffffeffffff4fff775ff77feffffffffcffffff7g",
  "12/efff67g10/5feg15/ebffff55g10/e7fffff9ffffe9ffffffefffcfffff41ffff77ffff73ffff67efff",
  "67ffffcfffffdbg256/7g12/bg28/7bfffffbg11/bg10/7bffff7g24/b6fff6g11/7fefffefeffffdefffe",
  "f7ffff7g17/5g16/edffff6fffff77g10/efffffedg282/efffff7ffff9ffffff7ffff5g18/effff9fffff",
  "37ffff9fffff3g11/5g11/9"]

/-- Packed bitset 23 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask23 : Nat := sunMask% [
  "f7fffff9g10/eeg10/effffffbfffffdg11/7fffffdg22/7bg17/9g71/7g184/77fffffbg16/7g17/7g12/",
  "bg28/7g17/eg30/dffffeeg22/eg18/dg22/7g180/efffffeg29/eg58/77g11/1g11/bffffecg23/bg29/9",
  "g16/edg16/77g17/eg10/edg10/e5g17/cg22/71g275/7g16/eeffff7afffffdfffffbg64/e8g29/5g10/7",
  "ffffffdg11/dg11/7fffffdg58/7g83/7g17/eg17/77g16/eg83/eg24/eg23/eg29/eg538/7g29/eg449/"]

/-- Packed bitset 24 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask24 : Nat := sunMask% [
  "f6fffff8g10/eeg16/77fffffdg11/7fffffdg17/5ffff7bg17/bg11/bg11/dg29/7g17/7g17/dg35/5g13",
  "0/77ffffeag16/7eg29/bg28/7g17/e7g29/dfffffeg41/dg17/7g185/efffffeg29/eg17/eg40/eeg11/9",
  "g11/bffffeeg41/dg11/9g16/edfffffag10/67g17/eg10/edg10/edg17/cg11/dg10/71g29/bfffff6g11",
  "/3g17/dg23/7g17/dfffff0fffffbg17/6fffff0g17/cg11/efffffefffffdg29/cg17/0fffff7g17/dfff",
  "ff0fffffbfffff6g16/eeffff7ag10/7bg17/7g16/edg28/60g11/bg28/7g11/7g65/77fffff7g10/6efff",
  "feg72/effff7g17/6eg16/76g16/eg12/eg23/7fffffeg10/eg29/7ffffff7g10/efffffeeg23/eg29/eg1",
  "7/eg112/eg29/eg377/6g23/eg455/"]

/-- Packed bitset 25 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask25 : Nat := sunMask% [
  "ffff5d99g10/bg11/bfffdb57ff5d9ffff95dfffdffffff9dffddffffffddffff77fffd1bffff35ffdf57f",
  "ffd3bff7bffffffbbfffbf7ff77d9ffdf5fff5ffffffbdbfffbfdfffbf3ff53fffffbffffff73ff7fdfffd",
  "fffffffddfffbg17/b57ff5ff1ff7f71fff3ddffffffff478dffdg17/75fcffcfbfffffefffef7fff77fff",
  "fdd8cffcdaeffefffffcd2ffff5fcfffdadff470fff4f6fff67fcfff5fffffff7ff5ff9ffdff8g11/eff6f",
  "feffcffbffdfffffefffff5ffbg11/effeffdffcffffffff0fffff4ffffffff5ff4ff6ff8fffff9fffffff",
  "ff5f9fffff8fffffefffbfbfff1fffffff7fff3fffffff7fff5fffffffdfff9fffffffdfffbf1fff1f6fff",
  "ffffffbf2fff3fafffffffff9f9fffdffffffcfffff9ag10/eeffffeeffffbfffffcfffffdg12/effffeeg",
  "11/affff9bffffaefffffaffff9bffffeg23/a8ffcffeffeffeffedbcffcfb3ffddbfffe9ffffddbfffd9e",
  "cffcdffffffbffffbe2fffbf8fff9g11/dg12/b9ffffceffcfffffff88fffffeffef9bffffaeffff9bfffd",
  "g17/d8fffcdaeffefddffddffffff88ffffbdffffdeffcf8dffedeag10/47ff4f8fffdfc9ff5faeffef0ff",
  "f6facffff5fff5f8fffeg13/acffefaeffef8dffcfefffff10g10/22ff6g13/bbffffd6ff6fbfffff3bff6",
  "fbffffbbeff7bbcfffbd7ff7dffffeb5dff7df7fffbbeffebfffffffdffe9f0ffffbbfffb7cff7f5fff7df",
  "6ff6df0ffffdffffff7ff5ffdfffffeff6ffeffeffeff6fffffeffbffffffffeg11/5ffcffcfffffefffff",
  "eff0fffff7ffffffffeff3ffeff9ff7ff0fffff9ffff46ffcf99ffdf0fffffaeffef9affffffffcf5bffdf",
  "8fffeff5ffdff7ffdf9cffcfffffffcdffcff5g10/6cffcfffffff00ffffd1ffff99g16/3g11/3fffffbff",
  "fff3ffffbbfffff7fff77g11/bg24/3ffff33ffff37fff73fffff3bfffff4efff58fffdf8fffcfaeffebaf",
  "ffebffffff93g10/57ff5d33ff5f9effcbafffef9fffc922ffff2ffff926ff632fff4f62ff6f4ffff19bff",
  "f9feffef9fffffeeffdfeffffbffffffbcffcbg12/ddffdfbbffd9ccffcbaeffff8dffd9affffdecfffdff",
  "ffffceffcf9affe9c9ffff9fffffcfffcfefffffefffcfffffffdfffffefffcfdfffffcfffeg25/dfffdff",
  "fffffefffffefffcfcfffffffffeg13/effff79fffffffff4fefffefffff71afffebdfff55ffffffdfffdf",
  "bffff9afffc9afffefafffcbeffff5affffbffff77dfff79afff67cg10/9g240/6fffefffffdfffff4faff",
  "fefbfff6bg11/b9ffff95g11/8fffcfafffef8fffc9fffff96ffff96fff4fffffff8fffe9fffff99ffff94",
  "fffefffffdfcfffcfefffefcfff75ffffcfffffffdffffdffffff7fff55ffffffefffffffffcdffffff4ff",
  "ffd7fff57efffefcfff6dffffffdg245/6fffefffffff2fff4g17/eg17/553fff7fefffc9ffffffbffff92",
  "ffff37ffff9ffff43afff732fff61effff9fffff9"]

/-- Packed bitset 26 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask26 : Nat := sunMask% [
  "fffffffdg28/77g10/7g12/dg17/7ffff7bg16/7bg11/bfffff7fffffdg17/bfffffdfffff3g17/3g17/dg",
  "29/1fffff5fffffdg125/7g29/eg23/bg35/eg11/7fffffbg23/dfffffeg29/7g11/dg17/7fffffeg11/6f",
  "ffffeg11/dg137/dfffffeg11/cg29/cg17/efffffcg29/dffffeeg11/9fffffefffffbffffeeg41/dg10/",
  "edg11/effffedfffffbg10/e7ffffeffffff9ffffeeg10/edg10/eg18/cg10/edg11/0g10/e6g17/bfffff",
  "6g11/bg17/dg23/7g17/dfffff0fffffbfffffeg11/6fffff0g17/dg11/eg17/bg23/eg17/0fffff7g11/7",
  "fffff9fffff0fffff9ffff76fffffdg11/efffffbg10/7bg11/7fffff7g17/dg17/eg10/70g11/9g16/7g1",
  "1/7g11/7g59/7fffff7g17/6effffeg11/eeg17/3g10/77fffff3fffffeg17/affff6ffffffeg10/66g11/",
  "bfffffeg16/eg12/eg29/eg10/eg11/eeg10/eeg22/efffffeg35/eg41/eg11/eg41/eg53/eg29/eg275/e",
  "g29/7g53/eg17/6g83/6g11/eg263/7g83/7g35/"]

/-- Packed bitset 27 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask27 : Nat := sunMask% [
  "g18/bg16/b77ff5d9ffff95dg10/dfffddg12/7g11/35ffdfdfffff3bfffbffffffbbfffbffff77g18/dg1",
  "5/5g17/7fdfffdfffffffdg30/dfffffdffffddg32/7ffdg16/7fff7fffffdfddffffbfffffffffdf7g11/",
  "bdff5f5fff5ffffffffdg11/7ff5g23/7ffefffffbffffffffefffff5ffbg11/effeffdffdffffffff7fff",
  "ff4ffffffff5ff7fffffafffff9fffffffff7g13/efffffffff3g19/7fff7fffffffdfff9g13/5fff1f6ff",
  "fffffffbf6fff3feg11/dfffdg30/eg17/dg17/eg12/bg10/affffffbffff9bg38/effffffffdfffffbffd",
  "g11/dfffffdffdffcg14/bg35/9ffffdfffdg17/ef9bffffeeg34/afffffddffdfffffffcfffffbfffffde",
  "ffcffffffffbg10/d7ff7fefffffffff7faeffef9fff7fecffffffff5f9g18/effeffeffef9dffdfffffff",
  "92g10/e3ff7g13/bbfffff7g29/cg17/dg11/eg11/dfffff0fffffbfffffcg11/efffff0g14/5g11/7ffef",
  "fefffff7ffffffffbffffffffeg11/5ffeffcfffffeffffffff0fffff7g11/3ffeff9fffff0fffff9ffff5",
  "7g10/7fffffbeffef9bg10/7bffdf9ffffff5ffdff7ffdg13/ddffdg17/dfffffff10fffffbffff99g16/7",
  "g11/3g11/7fffffbfffffffff7g12/bg24/bfffff7ffff3g12/bg10/5eg11/aeffeg14/bg10/5ffffdbbff",
  "5fffffffafffeffffffb2affff2ffff92eff73ffffff6ag10/dffffdg18/effffbfffffffcfffbg12/ddff",
  "ffbfffffdcffebaeffffbffffbaffffdeeg11/effefdffffbfdg16/eg17/dfffffeg11/dg29/dfffdfffff",
  "ffefffffefffffdg28/7g10/7feg21/55g12/bffff9ffffffbfffefbfffdbeffff5g10/77ffff7baffff7g",
  "11/9g256/7fafffefbfff7bg11/bbffffbg16/efbfffeg18/befff7fffffffag17/5g17/efffffdfff77g1",
  "2/dffffdg10/75ffffffeg10/dffffff4ffffdffffffefffefeffffdg252/7g51/55ffff7fffffc9ffffff",
  "bffff93ffff37ffffdffffdbfffffbfffff1g11/b"]

/-- Packed bitset 28 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask28 : Nat := sunMask% [
  "3ffbf3b3fb777fff7f33ff73b3fb73bbfbfb77ff7fb3fff37fff77ffffff33fbf333fb7ff7ffff3ffb7ff3",
  "fbf333ff7fb3fbfb3bfff3ffffffbbfbfb4f0842ffffff6d445fc404f2c8c8fac889ca601f42626e6655fd",
  "f76262624f08d2f00246d711fb6f8042575fff62ff72c0104af9bffbffffffc898eaffffff80004fffffff",
  "f22f6f00804f88a9cfa88fcf6f66ef77ff7fa8f8cf000cdf28024f9551df6f804ffa88ff241f7f0f004g21",
  "/104ff00f45fccecff00440f00042fecdccf8cfd8fffffff5fd5ff0004ff018f0f00244f513d9ff8040f2f",
  "0f0f01f50f20840f02ff0fffffff898f86fa666c088466cc44f408446ffffffc889cc608f4442c46455fd5",
  "5f080f4608cd46f8254ffffff6f884476a2f6609f54f2a266c08ff4ffffffd8f8ec0ff04f82f14ffdf55f2",
  "0f44f40f04f88f9cf22ff6f4ff44f55fd5f22f66f80f8df64f66f97f1df2ff14f13f3ff2fff5f22ff6f00g",
  "10/8cf8efff88fafd88cffffffff98ccbf9a8cafffffff98fcafbdccbfdfddfffb9dbfb98dafffffffd99d",
  "bff99fbfb89fafbbffaf98ccag13/998eb1f1f5f81106f6c544f01144f00f04f8a9bff303f4g13/24104f0",
  "018ff20f34f9511df2f904f8a9cff31ff7f00104g19/9f004f80844fef6c4f80864f800f4f8889cfa81f4f",
  "8244cfd5fd5fa0004fb22affa8124f9511ffbff04f82f0ffa03f5f80044fa22fffffffffabbaef0f004fc4",
  "444d6c454f00844800005a88afcae5cf4cf2444855fd5dbd99f9eafafa3003ccf511dfffffff0200f8201f",
  "58c4444c2a2ffeffffff889ce8g120/1f11518000446cc4ff0824608008f2888dc8744f4402544055fd5f6",
  "444440009dff002449d99ddffffff0f00f0ff1f504f4444001ff0ffffff889cf88fa8e88f00e46f4fef0f4",
  "c600ff0628f89ef2fff68ff44637ffd752f00608f88ff2ff264df55fdff806f1f08f02f1f700ff0600f0ff",
  "fffffff8f98f8ffc5448800fc6f444f080f4f88084ac889c8391f5f4e45445dff552814420808d228f246b",
  "ff3fb2f804f2a00f82a1f504f444g14/cdcec8ff9e88dc9eceecdffcc8fe8bfbfffcc89e8ac8fe9aeefead",
  "dfdffac89e88cf9faae9becbfbffbaf89e88f89f8fffffffc89e89c8ff8ffffffff99e88f00e2a222e66c4",
  "4cf44f5c44000c28889ca218fc013ffd177fff72102c1ffffff2ff6c49515d92f80c04644f4afbffa1119d",
  "1008ff2ffffffa898e80f20459195556c644f445c45001053888dc966ff67f2544fddffddf400412008f12",
  "00245b511d96fc6f58a8cf9711f51f888e9a32ff7ffffffc89aef0f0ff0c00ff46c4fff840ff0111ff3ff8",
  "fff200ff90a4ff055fff5200ff2000ff02ffff49f1ff9af8ff8121ff0ffffff33fff3000ff1ffffff8f9ff",
  "98fc8f89151d56c444f1555d16f626f8ac9c8ffffff06f44855fdf5715151f048f0fc46449551db7ff1516",
  "3e2f2205f50f04240f4fff6ffffff88d9e88f04c0ff0454fe444f92f4408004429f9fdbb37f73864fc0f5f",
  "f55ffffff800cdfb047449515d9ef8c40e6f6f6a03f50a22662810ff0ffffffaabeee4f02608f02566f464",
  "f0f06f00f0242ff8bc8ffffff8f4640dfffdd2ff240ff4fd4af02449f13d96f82c00f32f02f1f502f22622",
  "f2ff2g12/8f98c8e4444c6cc54f5004f080005688a9c8320f4002f440g12/0018d5f44244f551df2f8860f",
  "fffff311ff15644c4fc4ff5ffffff8f98ecg120/2f0042f530446d646ffffffffdfcca8dabc8ffffff0744",
  "40d5ff5525225f8588d02703449715f92f80600720f0fd9fd8070050f50ff0ffffff8db8e8"]

/-- Packed bitset 29 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask29 : Nat := sunMask% [
  "3ffbf3b3fb777fff7f33ff7333fb73bbfbfb77ff7f33fff377ff77ffffff33fbf333fb77f7ffff3ffb7ff3",
  "fbf333ff7f33fb7333fff3ffffffbbfbfb4f0042ffffff6c445f4004f2c888fac889ca601f4262666255fd",
  "f76222624f08d2f00246d511db6f8042575fff62ff72401042f99ffbffffffc898eaffffff80004fffffff",
  "f22f6f00004f8889cfa88fcf2f666f77ff7fa8f8cf0008df20024f9511df2f804ffa88ff201f5f0f004g21",
  "/004ff00f45fccccff00440f00042fccdccf88fd8fffffff5fd5ff0004ff018f0f00244f511d9ff8040f2f",
  "0f0f01f50f00040f00ff0fffffff898f86fa266c080446cc44f408444ffffffc889cc608f4442c44455fd5",
  "5f080f44088d46f8254ffffff6f804462a2f6609f54f2a266408ff4ffffffc8f8ec0ff04f80f14ffdf55f0",
  "0f44f00f04f88f9cf22ff6f0ff44f55fd5f22f26f00f8df64f64f95f1df2ff14f13f1ff2fff5f22ff6f00g",
  "10/88f8efff88faf988cffffffff98ccbf988cafffffff98fcafbdccbfdfddfff99dbf998dafffffffd99d",
  "bff99fbfb89fafbbffaf988cag13/998eb0f1f5f80104f6c544f00144f00f04f8899ff201f4g13/20104f0",
  "018df20f34f9511df2f904f8a98ff31ff5f00104g19/8f004f80004fef444f80044f800f4f8889cfa01f4f",
  "82444fd5fd5fa0004fa22affa0124f9511dfaff04f82f0ffa01f5f80004fa22fffffffffaabaef0f004fc4",
  "444d6c454f00044800005a888fc8644f4cf2444855fd5db999f9aafafa20034cf511dfffffff0200f8201f",
  "5844444c222ffaffffff8898e8g120/1f11518000446c44ff0004400000f28889c8644f4402544055fd5f6",
  "444440009dff002449d99d9ffffff0f00f0ff1f504f4444001ff0ffffff8898f88f88e88f00646f4f6f0f0",
  "4600ff0628f89ef2fff60ff44615ffd752f00608f88ff2ff264df55fdff806f0f00f02f1f700ff0600f0ff",
  "fffffff8f98f8ff45448800f46f444f080f4f0800428889c8391f5f4e45445dff552810400808d028f244b",
  "ff3fb2f804f0a00f0281f504f444g14/cdcec8ff9e88c89ececcdff8c8de8bfbfff8c89e8ac8fe9aeefead",
  "dfdffac89e88cf9f8ac9becbfbbfbaf89e88e89f8fffffffc89e88c8ff8ffffffff99e80f00c0a222e66c4",
  "4cf44f5c40000c28889c8200fc013ffd177fff72000c1ffffff2ff2c49511d92f80c04644f4afbffa1111d",
  "1000ff0ffffff8898e80f00419111556c444f4444450010538889c966ff67f2544fddfdddf000410008f12",
  "002459511d96fc4f58a88f9311f51f888c9222ff3ffffff8898ef0f0ff0800ff46c4fff000ff0111ff3ff8",
  "fff200ff1024ff055fff5200ff0000ff02ffff49f1ff9af8ff8021ff0ffffff33fff3000ff1ffffff8f9ff",
  "98fc8f89151556c444f1155512f626f88c9c8ffffff02f44055fdf5315151f048f0f446449551d93fd1512",
  "262f2205f50f04040f0fff0ffffff88d9e88f0440ff0454fc444f80f4408004429f9fd9b33f73824f40d5f",
  "f55ffffff800cdfa007449515d9af8440e6f6f6a01f50a22662800ff0ffffffaabeea0f02408f02546f464",
  "f0f06f00f0242ff8bc8ffffff0f4640dfffdd2ff240ff4fd42f02449f13d92f82400f12f02f1f502f22622",
  "f2ff2g12/8f88c8c444446c454f0004f00000528889c8200f4002f440g12/0018d1f00244f511df2f8040f",
  "fffff311ff1444444f44ff5ffffff8f98e8g120/0f0040f500446d444ffffffffdf8ca8d89c8ffffff0744",
  "4055ff5525005f0508d02503449511d92f80400700f0fd9fd8050050f50ff0ffffff8d98e8"]

/-- Packed bitset 30 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask30 : Nat := sunMask% [
  "fffffff7ff77ffffffbbfffbffffffbffffb77ff7fbffffb7ffff7ffffff73fbf3fffffff7g16/37ffffb7",
  "fbff3bfff3ffffffbbfbfbg126/efffeffffffffbffffffff7ffcffcfbbffdfefffff77ff7ffcffdf44fff",
  "faaffefd7ffdffffffffaffffa4ff7f0fff4g26/76f6ffeeeeff9fffff17b7ffeefcffbffdg14/46b7ffff",
  "ffffcefcff57fdffffffff2fffff47fffff6e5ff47g10/9fbfffffffff7eef7fee6fff99fdffffffffd9bd",
  "ff7ff77ffcefff7fff7fffffff0aed5ff8addg13/6afffffbf57f2e277fabg10/9fbfdffffffeg17/ddfff",
  "facfbffbbffffcffeffddffffeeffffd8faffecfeg20/afffffaaffff99g10/bdfbg10/eeeffffffffddfd",
  "ffdg11/bdfdfffdffbfdffdfffbbdbg14/bffbffffffff8fffffbfffffceg15/99bg14/eefefff9dfdf99f",
  "bffaebfffbbffdg13/af9bdfffffffa9fbcfdddfdfffffffcedfffbdffff8afbcg25/e7e76fefff7f999fd",
  "f9f7f7fac8bffbf5f5f9fdffffdff5fa62b7ff2fbffa8fbcf951fffffffffa2g10/af474g13/bbbbg10/66",
  "6f7f676f9fbff91f337bffaffbffff7fffeffb5fff7dbfbbf9fffafbffefedff37ffffffff1faff97f7f7f",
  "df666dbf3fffffffff9fbff9g129/eef7ef6ff99fff991fbffffffcb7fffd59ffef9f5ffdff4ffdf50fbdf",
  "f8fafdddffddg16/d3dffecd10fff9ffffff99fff9ffffffff77ff7f7fffffffff3ff3fbbfbbff3g11/7ff",
  "f7fffffffffbg21/3f3ffbbfbffb3ff37bg12/bfbbfbffffffef66ff6f666ffb9fdfbbff7beeffef3b5f5f",
  "ffffff5fff552e1f5fffffffaffecffff7fbffffff2a1ff96e3f734f5e4g15/dffdffffffefefefeffffff",
  "f9ffbbffffffdfbebbg11/ddffffbdcbf9cdfbfbaf9bedbfbffbffffffbf9ff9ffffffffcfed9d9g11/9ff",
  "fffffffef6ee76f6effdfffdddfffffefffcf7ffffddffffd7fffff7f5ff5ffffffeffecddfdfddg12/eff",
  "fffdfdffdefdff7g21/7f7ff66fffffffdfb33f3fffffff7fff7g11/df70bf9f3fbf3fbaafff757f9fffff",
  "ffb8ffbf75ff7fbdbf9f33g10/b9bg14/7e6fffffffffddffffffcfff77fffddfdffd55fffd766fff544ff",
  "dfffffddffffdffffff565g10/7ffff5f5ffdffffffdg133/777ffff66f9fffd99f3773g10/739fcff9fff",
  "ff7ffffffcf0edfbfefcdg12/efffffef7f5faf66638f1ff1g20/66fffffeef9f9ff99f3373ff8bcffffff",
  "f9fcefbdfffdf3ffb51ffffffbfcafdff9fd9ffffff1f3ff97f5f57ffffff3f3g264/667eff66g13/adbbc",
  "g13/ddff55affb7fcf9fd1bf9bdd9f97f9ffffff9fbff9fd9fdbaffafbfd9ff1ffffffddbbf9"]

/-- Packed bitset 31 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask31 : Nat := sunMask% [
  "g36/77ffffbfffff7g16/bg24/37g10/3ffffbffffffbbfffbg130/eg17/7ffefffffbffdfefffff7fff7f",
  "ffffdfccffffaaffefffffdffffffffaffffadff7f4fff4g29/effeg11/dff7ffefffffbg17/7ff7ffffff",
  "ffeffeffdffdffffffff2fffff6g11/6g11/bg17/eg17/dfffff7fff7fffffff7fff7fffffffcfffdg19/6",
  "g11/2fffffeg11/bfffdg30/ecfffffbg10/ddg11/cffffeeg22/affffffaffff9dg10/bg30/dg26/dffff",
  "fdg56/bg17/eg10/9dffffeefffffbg16/bg11/abffffddffdfffffffcfffffbdffffdag28/efffefffff7",
  "fffffff9fff7fecg10/9ffffffdffdff7fffffefffffaffef9dg10/b2g28/bbg14/efffff6g11/7bfffffb",
  "g11/bg11/9fffffbg28/7fffff7g18/dg130/ef7eg10/9dfffffffffb7fffd59ffff9f5ffdff7ffdffefff",
  "ffaffffddffddg17/bffffff54g10/9bfff9g12/7g11/3g11/7g11/7fff7g36/bbffffb7fff7bg12/bffff",
  "bffffffefffff7fffefffffffbffffbfffffffbffdfffffff5fffdd3fffdfffffffafffeffffffbffffff2",
  "afff9fefff3g23/dg31/dfffbg12/ddffffbffff9cdfffbafffffbffffbffffffbg15/efddg22/eg17/dff",
  "fffeg11/dg23/efffefdfffdg13/efffffdg52/3g11/7g17/9g29/bfffff7fffff9g274/6fffffffbfff7b",
  "g11/bbffffbg12/efffffbfffeg13/efffffefff7fffffffaffffbg28/efffffffdffff7g12/dfffffdfff",
  "ff7fff75g24/5ffffd7fff77g274/efffffeg31/dfff55ffff7fdfffd9g11/9ffffffdffffdffffdbfffff",
  "bfffff1ffffffdffff9"]

/-- Packed bitset 32 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask32 : Nat := sunMask% [
  "g36/7fffffbfffff7g53/3ffffbffffffbffbfbg130/eg17/7fffffffbfffdfefffffffff7fffffdf4ffff",
  "fafffffdfffdg17/7f4fff6g29/7g17/7g11/dg17/7g17/dg22/eg29/ef7ffeeg16/9bfffffff7ffceffff",
  "fff7fffffffffef5g20/afffffff5fffff7g16/bfdg264/dfffffeg35/efffffdfdfdg19/cg29/efff6fff",
  "ff7fffffff9fff7fefffffbfdfff9fdfffffff5fag11/afffff9fdfffffffffag13/4feg13/bg255/ef7ff",
  "6ffffffff9ffbfffffffb7fffff9ffeg14/5ffffffffaffdffffdg17/3ffffff5g11/9ffff9g14/7g18/bg",
  "28/bg23/7ffbffbffbffff7g15/bbfbg24/bffffbffffffbfffdfffffffdffffdbfffdfffffffbg17/bg10",
  "/bg23/dg24/bffffffffbffbg11/dfffffbfffffdffbffbfbg29/dfffdg91/dfddg20/dffdffdg24/7ffff",
  "66g10/33f3g11/7g11/dff2ffffffff7ffeeffffdffdffffffff8ffbff5ff7ffdff9ff7g11/9g253/7ffff",
  "e6fffffff9f3773g11/3bfcff9fffff7ffffffcf0effbg17/eg17/8f5ffdg21/6fffffeffffffffdf33f3f",
  "fcfffffffff9fcefbdfffff3fff7fffffffffeag14/1f3ffbffdfffffffff7f7g265/67ffffeg15/bg19/5",
  "5ffff7fff9ff1ffbffffffff9g14/9fdbfffffbg14/bff9"]

/-- Packed bitset 33 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask33 : Nat := sunMask% [
  "g10/7fffffffbffffbg11/b7fff7fbffffb7g47/bfffff3g11/bffffbg148/7g11/dfffffff7fff7fffffd",
  "fffffffbfffffffffdg17/7f5fff5g29/7g17/7fffffdfffffdg17/7g17/dg54/7g29/7g11/7g47/7g178/",
  "dffffffbffffdg24/bg66/bfffffbg23/bg11/bg69/7fbfffff9fff7fbfffffffff5f9g23/bfffff9g11/b",
  "g11/bfff7g13/bg15/7g12/bffff7bfffffbffff7g11/7g41/7g24/9g132/7fffffbffffb9fffffffffdb7",
  "fffdf9fffffffffdfffffdg13/dfffdg17/dbffffff1g11/9ffffbg12/7g11/3fffffbfffff7g11/7fff7g",
  "43/3fff7bg12/bg17/7fff7g12/bffffff7fff5fffffff5fff5d3fff5fffffffbg17/3fffffffff737fff5",
  "g18/dg23/bg24/dfffffbg11/bg17/bg17/dg41/dg47/dg23/dg52/3g11/7g53/7fffffbg274/7fbfffff9",
  "fff7bg10/7bbffff9g18/bg27/5fffffff9ffffdg40/77ffffdfffffffdfffffdfffdf7g29/7fffffffff5",
  "7g312/dfffddbg17/9ffff9g16/dbbffffbfffffdffffffdffff9"]

/-- Packed bitset 34 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask34 : Nat := sunMask% [
  "g11/7g24/7fffffbffffb7ffff7g42/bfffff3g11/bffbfbg156/bg15/7fffffffdfffffbfffffffffdg17",
  "/7fffff5g29/7g23/dg23/7g17/dg54/7g29/7g22/ddffbg25/7fffff7fffbg12/bg166/dfffffffdg45/d",
  "g17/dg27/bfffffbfbg33/bg77/9fffffbfffffbf5fff9fdfffffffffbfff7fffffffbfffff9fdffffffff",
  "fbg13/7f7g13/bg15/7fff77g16/bffbg18/bfbg17/bg17/7f7fffffffbf3g14/bg132/7ff7ffffffff9ff",
  "bffffffff7fffff9fffffffffdfffffdfdfffdfffffffdfffddg17/3dffffd5ffffdffffffdffff9g14/7g",
  "18/bg52/3ffbg10/7bg14/bbg31/bffffffbg11/dffffdbfffdfffffffbg17/bg10/bdfffdg18/dg33/bg1",
  "4/dfffffbfffffdfffffbg17/bg17/dg28/7g12/dg11/7g11/7fffffffdg15/dfdg21/dfdg35/77g11/bfb",
  "g11/7g14/3g17/dg11/bffbff5ff7fffffbff3g11/9g15/7g23/7g11/7fffff7g29/7g17/7g152/7ffffff",
  "ff9fbffbg11/bbfdff9g12/dfffdfbg29/bfff7bbf3g41/bbfbff9bdfffffff9fdffbdfffdf3fff7ffffff",
  "fffdbg14/3f3ffbff5f57g296/bfdg17/ddffffffffdfddffbbfffffff9g14/dfdbfffffbg14/bbfb"]

/-- Packed bitset 35 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask35 : Nat := sunMask% [
  "g30/bffbff7fff7g53/7fbfffff3g11/bffbfbg130/eg13/3ff37fbfefffbfdfdg11/7fffffff4f6eff2f6",
  "f7f9fffdfffffffffcfffff7f7fffff6g29/77ffffeg11/73ffffdfffffd9g23/9ffff7fffffdg12/3ffff",
  "fffffefbfffff5fffffffffeffffffffeffef67feeg14/df9bdd7fbf7g15/9fff7ffff57faf7g23/76ffff",
  "7fcfcff5ffffffdffafcg130/eg29/dg11/dfffffdfffdg11/dfdg21/cfeg15/dg19/efffffffbffbffaff",
  "fffbg59/ag29/eff6fffffe6fffffff9fdf7f8fffdfbf7f7g11/5fafff7fbffeffaff67f9f5fffffffffaf",
  "ffffff7fff8f4eefafefffffffffbg11/eff66f7f6fffffffff7f777fffaffag18/bfbfffeffaff3f23fff",
  "fb7g10/affaff7f7eef6e6e6f6ffeffffffffbffbg129/76ffffeg11/bf3g10/7g11/7fffff7ffffbfffff",
  "2fffffffdg11/7ffff72fffe6cg15/ef9g14/7g18/bffffff7g15/9fffff9ffffff3ffff57fdffffffffdf",
  "f7ff9fffffff7dg14/9bfdfffffffffefefffeefffffffdffffbdffff8bfffdfffffffdffffdbfffdfdfff",
  "ffbffeg14/bg10/bdffeeg16/eecg30/dffbffbfdfffffffffdfffffbfffff9ffbffbfbfffffbg23/dg31/",
  "e6g14/9ffbffffdaffffdg17/dg15/1fd9g14/bfffff5ff9ffcg11/bfeag132/7g23/7g17/7g11/7fffffd",
  "fdfffffffff5fdfffffffff7fffff5fcfffffffffdfdg12/7f7ffeeeg10/77fffeg15/dffff7ff5f5fffff",
  "fdff667fff77g10/eff7ff7f7fffefeg17/eg11/77g12/9f1f73g11/3g10/55ffffffcf8fffbf7f7g13/ef",
  "fff6ffffffbfff7baf6ff6g27/effffffff5f13f3ff8bg14/dfffff3g13/22g14/1f3ff2ff5ff7ffffff7f",
  "6g21/eff66effefefffffffbf3b7fffebfaff3f77g18/2f3af7ff627fff77g16/7ff3ffeeeeff6ff7g252/"]

/-- Packed bitset 36 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask36 : Nat := sunMask% [
  "g30/bfffff7g77/bffbfbg130/eg16/77fffffffbfffdg11/7fffffff5g11/9fffdg17/7fffff7g29/77g1",
  "6/73g10/d9g34/dg12/3g11/bfffff5g23/6ffeg17/9bffffbg26/5ffbg25/76ffff7fffcg12/bfcg130/e",
  "g87/efeg49/eg95/eff7ffffff7fffffff9fff7fag21/5fag11/afffff9fdfffffffffafffffff7fffff4f",
  "eg13/bg255/eg16/bf3g39/bfffffffdg17/2ffffecg17/9g14/7g18/bg28/bg11/77g13/7ffbfffffff7g",
  "15/bbg26/dfffffdfffffbfffdfffffffdffffdbfffdfdfffffbg17/bg10/bg23/dg30/dffbg14/dfffffb",
  "fffffdfffffbg64/6g17/bg10/dg35/d9g23/9ffeg13/eag370/7g13/9f1f73g11/3g10/57ffffffcf9fff",
  "bg17/effff6g10/7baf6ff6g36/5f13f3ff8bg14/dfffff3g13/ebg14/1f3ff2ffdg11/eg375/"]

/-- Packed bitset 37 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask37 : Nat := sunMask% [
  "g30/bffbff7g77/bffbfbg130/eg19/bg41/9g58/7ffffeg24/9g23/9g10/dg12/3g17/5g23/6ffeg17/9b",
  "g22/9ffffffff5ffbg26/6ffffffffcg12/bfcg130/eg41/dfffffffffdg11/dg23/eg51/eg141/dg16/7f",
  "fffdg17/7fffff4fffffeg265/eg58/bfffffffdg11/7fffff6fffffcg17/9g14/7g18/bg28/9ffffff7ff",
  "ff57fdg11/7ff9ffffffffdg14/9ffdg35/bbg11/dffffdbfffdfffffffbg28/bg23/dg30/dffbffffdfff",
  "ffffffdfffffbfffffbfffffbfbg29/dg32/eg62/bfddg14/bffffffffdffeg11/bfeeg251/7ffefeg15/e",
  "g15/dffff7ffffdg27/eff7ff7fffffeg19/eg12/7g29/bg11/5ffffffef9fffbg17/effff6g11/baf6ff7",
  "g44/9bg14/dfffff3g13/abg16/3ff2ffdfffffffff7f6g21/efffeeg26/3ff7g18/2fffffffefffff77g1",
  "6/7ff3fffffeff6ff7g252/"]

/-- Packed bitset 38 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask38 : Nat := sunMask% [
  "g30/bfffff7g59/bfffff3g11/bffbfbg144/bg11/bg15/7fffffffdfffffbfff7fdg21/7fffff7g29/7g1",
  "8/bg11/9g23/dffff7fffffdg12/bg17/dg23/7g20/9bddffbg26/5ffbf7g23/7fffff7g16/bg174/dg21/",
  "dfdg21/dg45/bfffffbg119/dfffffff7g19/7g10/77fdf5g21/df5g31/7fff7g17/bffbg20/bfffffffff",
  "3f33ffffb7g16/7f7fffffff7f7g14/bg189/bfffffffdg11/7fffff3fffffdg17/9g14/7g18/bg35/7fff",
  "ff7g16/bfffffff7g15/bg32/bdfffffbg11/dffffdffffdfffffffbg17/bg10/bdg22/dg30/dffbffbg11",
  "/dg11/dfffffbg64/7g14/dffbffffdbg38/dfdbg20/5ffbffdg14/bg132/7g23/7g17/7g29/7g11/7ffff",
  "f7g147/7g13/bf9ffbg11/bg18/dfffffbf7f7g25/bfff7bbf7g41/9bfbff9bg14/dfffff7g13/73g16/3f",
  "f3ffdff7g34/7g27/3ff7g18/7f7ff7ff7f7fff77g16/7ff3ffffffff7ff7g252/"]

/-- Packed bitset 39 in the quad geo5r00pos z certificate. -/
noncomputable def certificateQuadGeo5R00PosZMask39 : Nat := sunMask% [
  "g30/bffbg230/bfffffffefffbfdg29/efff9g13/eg49/eg12/bg11/9g23/9g10/dg12/bg17/dg26/eg17/",
  "dfdfffbg26/dffbg35/cffdfffffffffbfdg172/dg21/dfdg21/eg157/eg17/dg39/dg23/efffffeg324/b",
  "fffffffdg17/eg23/9g33/bg22/9fffff9ffffffbfffffffdg14/9g43/eg18/8bg11/dffffdffffdffffff",
  "fbg28/bg22/ecg30/dffbg14/dg17/bg79/bfffffffdeg22/dg15/bfddg14/bg11/eg13/eeg192/dfdg191",
  "/9ffbg11/bg20/9fffbg17/eg16/bafeg41/9bfbfffbg14/dg19/abg16/bffaffdg11/eg47/effbffbg29/",
  "eg26/bffeffeffeg255/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R00PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R00PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2880/"])
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R00PosZMask2
private noncomputable def m5 : Nat := (sunMask% ["g2880/"])
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := certificateQuadGeo5R00PosZMask3
private noncomputable def m8 : Nat := certificateQuadGeo5R00PosZMask4
private noncomputable def m9 : Nat := certificateQuadGeo5R00PosZMask5
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R00PosZMask6
private noncomputable def m13 : Nat := certificateQuadGeo5R00PosZMask7
private noncomputable def m14 : Nat := certificateQuadGeo5R00PosZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo5R00PosZMask9
private noncomputable def m15 : Nat := (sunMask% ["g2880/"])
private noncomputable def m16 : Nat := (sunMask% ["g2880/"])
private noncomputable def m17 : Nat := certificateQuadGeo5R00PosZMask10
private noncomputable def m18 : Nat := certificateQuadGeo5R00PosZMask11
private noncomputable def m19 : Nat := certificateQuadGeo5R00PosZMask12
private noncomputable def m20 : Nat := certificateQuadGeo5R00PosZMask13
private noncomputable def m21 : Nat := certificateQuadGeo5R00PosZMask14
private noncomputable def m22 : Nat := certificateQuadGeo5R00PosZMask15
private noncomputable def m23 : Nat := certificateQuadGeo5R00PosZMask16
private noncomputable def m24 : Nat := certificateQuadGeo5R00PosZMask17
private noncomputable def m25 : Nat := certificateQuadGeo5R00PosZMask18
private noncomputable def m26 : Nat := certificateQuadGeo5R00PosZMask19
private noncomputable def m27 : Nat := certificateQuadGeo5R00PosZMask20
private noncomputable def m27c0 : Nat := certificateQuadGeo5R00PosZMask21
private noncomputable def m28 : Nat := certificateQuadGeo5R00PosZMask22
private noncomputable def m29 : Nat := certificateQuadGeo5R00PosZMask23
private noncomputable def m30 : Nat := certificateQuadGeo5R00PosZMask24
private noncomputable def m31 : Nat := (sunMask% ["g2880/"])
private noncomputable def m32 : Nat := (sunMask% ["g2880/"])
private noncomputable def m33 : Nat := certificateQuadGeo5R00PosZMask25
private noncomputable def m34 : Nat := certificateQuadGeo5R00PosZMask26
private noncomputable def m35 : Nat := certificateQuadGeo5R00PosZMask27
private noncomputable def m36 : Nat := (sunMask% ["g2880/"])
private noncomputable def m37 : Nat := (sunMask% ["g2880/"])
private noncomputable def m38 : Nat := (sunMask% ["g2880/"])
private noncomputable def m39 : Nat := (sunMask% ["g2880/"])
private noncomputable def m40 : Nat := certificateQuadGeo5R00PosZMask28
private noncomputable def m40c0 : Nat := certificateQuadGeo5R00PosZMask29
private noncomputable def m41 : Nat := certificateQuadGeo5R00PosZMask30
private noncomputable def m42 : Nat := certificateQuadGeo5R00PosZMask31
private noncomputable def m43 : Nat := certificateQuadGeo5R00PosZMask32
private noncomputable def m44 : Nat := certificateQuadGeo5R00PosZMask33
private noncomputable def m45 : Nat := certificateQuadGeo5R00PosZMask34
private noncomputable def m46 : Nat := certificateQuadGeo5R00PosZMask35
private noncomputable def m47 : Nat := certificateQuadGeo5R00PosZMask36
private noncomputable def m48 : Nat := certificateQuadGeo5R00PosZMask37
private noncomputable def m49 : Nat := certificateQuadGeo5R00PosZMask38
private noncomputable def m50 : Nat := certificateQuadGeo5R00PosZMask39
private noncomputable def m51 : Nat := (sunMask% ["g2880/"])
private noncomputable def m52 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28, 18320, 35380, 26148, 111625, 68, 47253, 134850, 131352, 134875, 108095, 134882, 134909,
    96014, 105863, 134915, 134930, 134955, 47406, 53998, 343, 371, 298, 313, 177, 131462, 109147,
    134970, 106090, 26418, 598, 108149, 134982, 7823, 19000, 135002, 135021, 135033, 135041, 481,
    7915, 135061, 94628, 135072, 135095, 26320, 106073, 127014, 135106, 135132, 135139, 119893,
    135162, 134785, 19204, 46519, 135177, 19632, 135187, 46828, 135210, 135226, 100940, 106288,
    1174, 135242, 135257, 54824, 135278, 135285, 94858, 94329, 100899, 88875, 134225, 135297,
    128733, 106354, 46916, 1037, 45823, 135323, 48085, 1444, 19072, 108126, 106111, 8745, 111661,
    64453, 47937, 69278, 135334, 135355, 135372, 135383, 1551, 135394, 135415, 134540, 135429,
    135454, 135459, 135486, 135491, 34146, 135504, 135523, 110928, 56658, 111150, 33670, 135536,
    135552, 90251, 135581, 93140, 135589, 95324, 90344, 110927, 120124, 3891, 113337, 135604,
    107103, 135629, 135641, 41655, 19865, 28337, 135655, 135668, 133816, 94894, 135680, 45937,
    135700, 133830, 2188, 135717, 135737, 135755, 2255, 135770, 135790, 135802, 21364, 135815,
    1881, 135839, 72043, 101392, 2449, 135848, 46002, 37012, 135870, 96204, 135880, 135902,
    135914, 92583, 112227, 135927, 135937, 110053, 44539, 135964, 135979, 21739, 112283, 135987,
    136010, 136025, 136034, 136059, 136070, 129411, 21860, 20857, 2722, 33081, 21891, 136095,
    30047, 136101, 2811, 136121, 136134, 77691, 89642, 136159, 86452, 136163, 136181, 57426,
    70098, 136193, 11614, 136213, 136228, 21076, 37946, 110880, 136250, 77731, 136265, 95355,
    107018, 136282, 4245, 4269, 136298, 136305, 136329, 36505, 112858, 3068, 136347, 136356,
    48894, 31234, 132650, 126707, 65581, 87587, 136382, 136393, 72185, 101457, 47089, 66372,
    136405, 106647, 56138, 136420, 136445, 55325, 106749, 108467, 136450, 136479, 112257, 119386,
    12332, 4119, 101730, 3444, 136488, 2682, 136510, 3552, 136515, 136531, 11347, 102365, 136551,
    136575, 136590, 136594, 106932, 3684, 94451, 114650, 109785, 136610, 66875, 136625, 136644,
    136670, 86542, 136686, 136696, 136716, 36825, 80587, 107054, 78543, 136728, 136745, 136756,
    72146, 136780, 109401, 3112, 108279, 127096, 128830, 136796, 48665, 29872, 49586, 136810,
    136825, 12386, 136841, 57089, 102419, 94940, 136857, 97018, 136869, 136882, 136907, 136922,
    136935, 136954, 136964, 136987, 137000, 137013, 137034, 137047, 4700, 137065, 137077, 137098,
    137107, 137130, 137139, 4773, 137160, 137179, 137185, 137204, 137225, 137240, 137258, 59481,
    137275, 137284, 137310, 132168, 137317, 137329, 137344, 137371, 137387, 91070, 137406, 137422,
    14099, 137425, 137449, 97758, 137462, 137480, 137489, 137518, 137523, 137538, 137552, 137582,
    137597, 91258, 137615, 22569, 137628, 137636, 137662, 137671, 137690, 137701, 137714, 137740,
    137752, 137762, 132355, 137789, 137801, 111777, 22909, 137818, 25894, 137827, 137848, 137866,
    137879, 137897, 137906, 137921, 137945, 137966, 137968, 137988, 138007, 103704, 138016, 23072,
    138037, 138054, 138078, 138080, 103801, 51733, 138106, 138119, 138138, 138144, 138175, 138180,
    138205, 6493, 138215, 138224, 138247, 138267, 31061, 138280, 107329, 138301, 138304, 138331,
    138348, 138362, 43007, 138368, 138393, 23216, 117098, 138413, 132922, 107373, 138430, 138435,
    138460, 138476, 138483, 138507, 138525, 138541, 138553, 138574, 138589, 138595, 138609,
    138624, 138650, 29332, 138670, 138675, 138697, 138710, 138723, 138740, 131255, 138767, 138768,
    138790]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [138800, 138816, 138833, 138848, 138870, 138893, 138898, 138915, 68306, 138937, 138945, 138964,
    138989, 139001, 7236, 139009, 139036, 139040, 139071, 139075, 139088, 139119, 42180, 139120,
    139150, 139167, 139174, 139185, 139205, 23493, 53502, 139225, 42236, 139240, 139253, 139270,
    139287, 139311, 139313, 17875, 139337, 139357, 139372, 63489, 139379, 139396, 139408, 139438,
    139449, 139461, 139479, 139496, 139509, 139527, 139543, 139567, 139576, 139587, 139600,
    139631, 139638, 139655, 139673, 139685, 139707]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [7270]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 24 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [7270]
private theorem eq3 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [45750, 43031, 132551, 105816, 107638, 94607, 27201, 24381, 35887, 88742, 18703, 87329, 45664,
    139712, 43670, 18430, 29680, 85490, 41213, 78718, 139728, 139759, 139766, 149, 47344, 85632,
    105892, 112805, 24199, 43697, 85569, 95972, 88708, 88038, 77008, 33905, 26194, 43721, 47284,
    105854, 31158, 87314, 94677, 45635, 139780, 26376, 139796, 106176, 8837, 139819, 127172,
    41373, 139833, 139848, 8991, 139869, 139886, 223, 45629, 139897, 139913, 139927, 100465,
    48263, 139941, 88798, 139964, 18598, 94309, 70825, 139978, 139994, 140003, 1962, 94347, 1306,
    134818, 54864, 131785, 112136, 69261, 928, 96146, 113194, 48389, 140024, 25120, 140032,
    100776, 996, 140059, 34021, 131569, 48167, 92570, 94664, 46544, 28311, 20361, 140072, 37677,
    48839, 80470, 99055, 140094, 83898, 87418, 87348, 1334, 26474, 140098, 132811, 140121, 20320,
    98756, 1622, 140130, 111700, 134813, 2317, 140149, 35509, 140170, 140180, 140192, 140221,
    94821, 140231, 140252, 140271, 36756, 140283, 140291, 95223, 108328, 3551, 140306, 41748,
    133295, 140322, 133296, 44717, 26935, 140351, 140364, 140379, 25587, 90383, 99245, 22247,
    67158, 49732, 140396, 140410, 47989, 106119, 1351, 45702, 89037, 140425, 140432, 2017, 140449,
    140470, 140486, 140502, 140527, 140543, 108236, 133759, 9487, 48488, 140553, 1776, 140565,
    140587, 71161, 140592, 140616, 42864, 132971, 1833, 45972, 49949, 140634, 101412, 140648,
    65672, 140658, 55823, 140676, 89987, 20141, 140702, 140719, 35665, 89486, 49711, 46971,
    112316, 3635, 2793, 140729, 126032, 140751, 3776, 140760, 140770, 140793, 140801, 20991,
    110145, 140825, 140835, 85296, 140853, 21099, 4231, 140868, 34738, 28281, 89771, 140889,
    140904, 140923, 140940, 133870, 3929, 2981, 129333, 4588, 140944, 90925, 140973, 140987,
    140992, 141013, 134088, 141029, 141045, 141071, 141077, 141092, 141108, 97766, 141124, 14217,
    141138, 141153, 141178, 141191, 141208, 141231, 141232, 141249, 141276, 141293, 141303,
    141319, 141343, 141353, 141370, 141387, 104439, 45183, 141399, 141421, 126416, 82641, 141431,
    141441, 141471, 104760, 141472, 35016, 141492, 141513, 141526, 141543, 141562, 40544, 141568,
    141592, 98196, 117991, 141604, 141620, 141641, 92143, 141654, 141671, 141683, 141701, 141722,
    92259, 141740, 141744, 141772, 53709, 141782, 141803]
private theorem eq4 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [7270]
private theorem eq5 : m4 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [7270]
private theorem eq6 : m4 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [63793, 47229, 42361, 26168, 43523, 7280, 78314, 83676, 24111, 35371, 43538, 141809, 71488,
    43505, 69052, 70643, 85672, 43045, 89011, 141835, 70867, 141852, 141869, 55034, 141880, 48299,
    43987, 88081, 48310, 88070, 141893, 141912, 141933, 141945, 141963, 106760, 41531, 141976,
    141998, 57455, 102644, 59634, 22526, 81202, 142006, 142023, 142046, 142056, 142067, 40965,
    41027, 142093]
private theorem eq7 : m4 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63793, 47229, 43523, 71488, 141809, 24118, 43191, 121, 69052, 85672, 142097, 142122, 141835,
    70867, 77151, 89011, 142139, 48299, 121447, 88070, 131454, 34126, 19389, 1108, 106540, 64401,
    142147, 88081, 48310, 142163, 48876, 142191, 142206, 141893, 128847, 128996, 141914, 141933,
    41531, 114513, 57455, 142208, 142230, 107064, 37575, 102644, 59634, 142249, 81202, 5024,
    142270, 142280, 142298, 142056, 142067, 88278, 18142]
private theorem eq8 : m4 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [105816, 94607, 31158, 68871, 27201, 139759, 35887, 24381, 43574, 87329, 142316, 111249, 43191,
    142122, 18703, 24118, 196, 100524, 105854, 78718, 18745, 69052, 47424, 41213, 139886, 24199,
    71488, 121, 352, 8790, 19014, 19180, 132928, 139994, 141835, 70697, 54547, 142328, 142349,
    139978, 26248, 475, 139819, 127172, 139780, 142354, 100465, 34060, 20296, 140024, 47671,
    34126, 134464, 142371, 139913, 128543, 29721, 94677, 128701, 54887, 48167, 69261, 24639,
    34075, 113194, 112820, 127029, 94701, 77151, 1108, 48263, 26474, 131785, 47989, 19389, 64620,
    106540, 48044, 132811, 996, 73560, 142397, 101279, 55519, 142191, 142206, 101445, 142414,
    128847, 3182, 101027, 20545, 10205, 142430, 140072, 108343, 131703, 31759, 140094, 140801,
    102882, 140337, 101878, 50482, 11670, 128660, 142447, 140059, 1334, 140121, 142460, 140432,
    2048, 114756, 3018, 1622, 129103, 140486, 125853, 140130, 142473, 140527, 9954, 142482, 27930,
    142510, 69730, 140565, 141893, 9550, 142520, 119954, 142529, 142555, 142575, 128996, 36708,
    107817, 142590, 87622, 101412, 140648, 142602, 142619, 142637, 48718, 142647, 122613, 48839,
    118591, 25340, 142667, 24802, 142684, 31710, 140729, 112121, 142697, 140322, 22017, 140364,
    57455, 142208, 102528, 110177, 142716, 142726, 142749, 57495, 35698, 102558, 34746, 35726,
    67145, 50543, 142766, 102644, 133870, 108501, 87418, 89037, 142772, 133759, 142795, 10755,
    106626, 48488, 140555, 142813, 118534, 1776, 140616, 142820, 140149, 132971, 112923, 49086,
    113382, 10804, 94821, 140676, 140231, 80093, 21768, 35665, 132877, 106453, 108328, 89486,
    142846, 3635, 142851, 142879, 110115, 10432, 142884, 142908, 3776, 140770, 37500, 142912,
    114513, 142941, 22042, 66081, 142955, 22232, 142974, 140396, 129333, 140944, 142981, 142995,
    143015, 143025, 143046, 143056, 59634, 143076, 14074, 143095, 143113, 142249, 141071, 143120,
    141077, 143145, 143163, 5024, 129939, 143180, 5164, 115593, 141153, 142280, 143187, 141208,
    143202, 143216, 143234, 143250, 143271, 143281, 15330, 141319, 143308, 130759, 143320, 51755,
    143329, 143345, 132384, 143372, 143386, 143401, 78654, 107287, 143412, 143434, 143448, 143461,
    143483, 143498, 141387, 104439, 141399, 143518, 82641, 143523, 6729, 143549, 143553, 143579,
    141431, 68067, 143596, 143615, 143630, 6850, 143636, 104736, 143648, 143670, 142067, 143682,
    62307, 131241, 143707, 143715, 112721, 143740, 7012, 143750, 143770, 143777, 143801, 141551,
    143809, 63172, 143830, 143848, 117991, 143871, 143882, 141671, 143890, 143907, 143935, 88278,
    143946, 143957, 41012, 18138, 143970, 143988, 144015, 144027, 141764, 144043, 108442, 144055,
    53709, 144073, 144080]
private theorem eq9 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [7270]
private theorem eq10 : m9 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7270]
private theorem eq11 : m9 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [63793, 47229, 45750, 43031, 132551, 107638, 45664, 85490, 105892, 85632, 47336, 33905, 43697,
    87314, 77008, 139712, 144101, 8991, 144116, 63890, 149, 45635, 74679, 70825, 140003, 139848,
    88070, 133296, 140032, 47284, 223, 142139, 131569, 92570, 94347, 1351, 144143, 144149, 131454,
    36474, 19156, 1306, 64401, 140098, 48389, 48310, 144165, 101294, 77251, 108236, 134813, 2317,
    56194, 140221, 140658, 44717, 25587, 94190, 140868, 90383, 144185, 140889, 144200, 141029,
    141092, 141108, 141276, 142056, 144213, 141513, 63378, 141604, 144238, 141620, 92143]
private theorem eq12 : m9 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [45664, 73523, 83676, 18451, 100438, 64120, 113320, 47336, 47344, 74679, 29618, 111881, 139728,
    108064, 43670, 64237, 43697, 63890, 88708, 88742, 30290, 461, 417, 131569, 47520, 8137,
    107661, 87314, 139927, 144246, 144257, 46494, 1236, 94347, 144283, 144101, 77008, 43931,
    144295, 48123, 34021, 92570, 1194, 928, 45635, 134362, 29787, 144116, 27356, 25002, 77117,
    1306, 139848, 88070, 106613, 45963, 109908, 223, 68980, 131454, 1068, 142139, 19368, 94664,
    36474, 48367, 48389, 139964, 108106, 139796, 144314, 132584, 140425, 144143, 144165, 101294,
    140170, 88576, 144321, 140283, 2670, 144341, 33098, 144361, 94191, 102958, 90383, 144372,
    50884, 50546, 129317, 140410, 25021, 24277, 144386, 21225, 144412, 144427, 66309, 69329,
    34282, 49037, 42864, 3193, 109512, 127234, 144435, 65256, 112889, 144463, 144476, 49683,
    46971, 4152, 118470, 144491, 10424, 110104, 106979, 144505, 21985, 44709, 122416, 25587,
    144517, 144539, 96042, 144185, 144557, 144571, 144580, 144595, 141092, 141108, 141189, 111766,
    39344, 144615, 144626, 23091, 144645, 144658, 144684, 144690, 144707, 141471, 117132, 144721,
    144742, 144758, 144779, 144213, 105046, 144794, 144809, 63378, 63419, 141604, 144238, 144817,
    144842, 105554, 68648, 144861, 144868, 125736]
private theorem eq13 : m9 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [35370, 105816, 26169, 35382, 131352, 35887, 111881, 71488, 7415, 105854, 29618, 192, 219,
    43574, 100490, 241, 106009, 43616, 78758, 106049, 24199, 108064, 313, 46494, 68871, 47426,
    100438, 134909, 142349, 7647, 30290, 105871, 108198, 107680, 88031, 24639, 8193, 64620,
    100688, 131794, 19072, 47578, 1273, 118331, 109004, 127014, 64268, 19014, 100822, 113157,
    94642, 107661, 47076, 142139, 31183, 34075, 131373, 43680, 132817, 127029, 109147, 30396,
    27561, 105935, 504, 144884, 142371, 131462, 31262, 8137, 106176, 106073, 70697, 19180, 417,
    132928, 1088, 118431, 1330, 131401, 132756, 594, 108149, 19632, 43931, 144905, 48359, 144101,
    144925, 36394, 144295, 106526, 106540, 108106, 19770, 128701, 29787, 24468, 139848, 108222,
    20296, 71834, 139927, 8287, 8699, 25021, 108126, 106111, 132781, 118412, 1194, 24277, 106153,
    144933, 1068, 73560, 106288, 1223, 34060, 34126, 24618, 106547, 114572, 144951, 135454, 45963,
    57725, 144967, 111150, 101392, 112889, 9757, 109937, 144321, 112246, 48829, 1517, 144314,
    144412, 142397, 128957, 1612, 1622, 144986, 36890, 106380, 55519, 106588, 106609, 109401,
    109908, 131559, 112923, 109512, 26526, 144435, 9208, 145003, 9230, 21515, 108178, 29872,
    112227, 106259, 140676, 145023, 135372, 135383, 2043, 114756, 135668, 3018, 1655, 125853,
    111976, 145024, 109896, 128797, 108277, 142813, 142206, 3129, 65581, 1744, 145055, 140565,
    128741, 111997, 21350, 141893, 34282, 145065, 142414, 131908, 135802, 145079, 110928, 101037,
    145097, 145119, 125811, 36708, 113852, 135839, 72043, 101526, 24606, 145123, 112930, 20082,
    145151, 106798, 10912, 11979, 112000, 145162, 11010, 145172, 125913, 106830, 34523, 145187,
    2594, 114601, 28662, 145210, 2722, 129040, 2809, 128163, 112121, 106946, 106277, 101858,
    144505, 144361, 80173, 37500, 136644, 58374, 120864, 142941, 145222, 13078, 106478, 90382,
    121587, 145235, 89797, 142974, 131839, 128927, 145248, 133816, 111683, 21311, 106636, 101445,
    145278, 142820, 112198, 112025, 106659, 111674, 135856, 106416, 109991, 145287, 112055,
    145300, 106804, 122455, 145326, 12106, 145337, 134563, 145352, 109056, 129193, 3991, 145371,
    145380, 145404, 106910, 106453, 96526, 21856, 4152, 145412, 99114, 108343, 106962, 129062,
    112359, 31759, 145439, 142908, 145440, 145465, 145479, 21004, 86522, 121731, 86121, 145492,
    145507, 101878, 144539, 96034, 102958, 108376, 144372, 145535, 145537, 34773, 70957, 145554,
    145576, 107064, 129317, 142447, 136756, 118481, 145597, 96187, 10804, 140648, 142430, 145602,
    106774, 133240, 12887, 112068, 145623, 145635, 145656, 145676, 145695, 72456, 118461, 108652,
    112976, 145711, 136825, 108328, 145721, 106913, 112297, 110868, 118470, 136590, 145733,
    108361, 30504, 145747, 65323, 102880, 22017, 136183, 145771, 110177, 22073, 58753, 136694,
    3820, 95347, 107010, 24909, 107054, 108398, 112387, 145782, 3977, 106860, 145802, 145815,
    49586, 110979, 102300, 21768, 2670, 126015, 108663, 136841, 144341, 112316, 136103, 145834,
    132021, 34746, 107101, 99275, 132057, 145848, 145870, 145878, 145898, 119676, 145910, 145930,
    145941, 145962, 13211, 145981, 145998, 146012, 59068, 4322, 13290, 146029, 146038, 38214,
    146056, 146069, 146080, 146106, 115344, 146117, 146131, 146158, 146161, 146185, 146201,
    146222, 146237, 44982, 143015, 123058, 137098, 137107, 146241, 137147, 115431, 146261, 146287,
    146291, 146308, 132172, 146332, 77964, 146350, 146358, 144580, 14099, 143120, 146375, 146389,
    146409, 146423, 146432]
private theorem eq14c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [146454, 129918, 97820, 146475, 146491, 5055, 143180, 146510, 115582, 146518, 146539, 146545,
    115593, 146568, 142280, 137690, 146580, 146600, 146614, 146628, 102964, 146653, 146665, 74582,
    107152, 146680, 14615, 112413, 146693, 146715, 146720, 112423, 146744, 146755, 146772, 146785,
    146806, 146829, 107177, 115847, 146836, 132292, 115862, 115882, 123777, 146855, 146869,
    146880, 146910, 146924, 146935, 143202, 146950, 60830, 130513, 146968, 111045, 146990, 146996,
    147020, 143271, 110362, 147034, 137925, 147048, 137988, 15262, 147069, 147081, 147093, 110434,
    103748, 147111, 103766, 147124, 74801, 147149, 144615, 147162, 147174, 147196, 147205, 147226,
    27058, 23112, 147237, 82097, 103924, 138144, 147260, 147267, 147288, 108798, 138175, 147302,
    112535, 147315, 147329, 112551, 147359, 147369, 15659, 147382, 147395, 147413, 147427, 147446,
    147469, 147480, 132453, 147491, 147506, 147521, 147541, 147567, 147576, 147592, 147609,
    147630, 82308, 30129, 6273, 147634, 147654, 147677, 147686, 147710, 147722, 147729, 107317,
    143475, 132472, 138180, 147759, 34915, 16140, 138224, 141387, 147772, 147782, 134306, 138362,
    147802, 147814, 147831, 147841, 147860, 110497, 62007, 147884, 133604, 107369, 143636, 147891,
    147913, 113090, 131135, 147924, 147945, 147962, 147969, 104787, 147999, 148011, 144742,
    148017, 16632, 148032, 35004, 68192, 148051, 148078, 148088, 148096, 62307, 148123, 16730,
    138736, 104980, 131241, 148137, 143707, 143715, 148153, 107418, 138898, 68306, 7142, 148171,
    148182, 75999, 35077, 107439, 148205, 110706, 148219, 148228, 108889, 113106, 148241, 148267,
    91473, 107442, 148275, 148289, 148308, 148332, 148338, 148364, 148368, 148387, 148412, 148429,
    148441, 148448, 148471, 148493, 148499, 29499, 148512, 148536, 148547, 148562, 117715, 148587,
    148600, 139119, 148609, 148633, 148647, 148660, 105374, 63172, 148684, 148688, 148708, 46458,
    139205, 148724, 148740, 112764, 148755, 107543, 148780, 107565, 148790, 108970, 148806,
    148820, 111085, 111103, 63369, 148841, 148855, 148870, 68601, 148891, 148906, 148926, 148933,
    23742, 148959, 148961, 148977, 144842, 105554, 149001, 149020, 149031, 149041, 18138, 112776,
    94293, 144868, 29591, 149061, 149076, 108463, 107627, 149103, 149114, 149135]
private theorem eq14c450 : m14c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [7270]
private theorem eq15 : m14 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [7270]
private theorem eq16 : m14 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23897, 78315, 70, 47255, 31150, 78327, 26148, 27201, 41213, 53807, 73523, 47336, 121, 63890,
    134915, 134955, 68916, 149142, 78718, 26271, 107671, 43191, 134882, 18451, 18745, 24381,
    142122, 18824, 298, 118292, 113486, 142316, 24118, 74718, 47473, 1236, 118276, 106217, 352,
    1108, 475, 134970, 105985, 127041, 69141, 128077, 1174, 77117, 64327, 135069, 149153, 64787,
    68980, 19389, 134464, 135132, 461, 47641, 144116, 47937, 134222, 105973, 112820, 142354,
    149181, 128543, 73626, 26320, 69627, 135242, 48085, 106351, 48259, 139978, 126682, 135041,
    149192, 46565, 135033, 118386, 149212, 149222, 108168, 69278, 149232, 94701, 98684, 140059,
    111661, 128733, 100709, 139833, 25002, 36474, 141835, 149258, 8761, 107795, 129103, 142510,
    142520, 128761, 49464, 48123, 27356, 69291, 113194, 1422, 85802, 132584, 140425, 135394,
    41655, 55397, 149274, 101294, 140519, 11868, 135700, 126707, 66372, 135491, 21364, 3193,
    34479, 113380, 110009, 149292, 75182, 140801, 149304, 142912, 149315, 57455, 149333, 3891,
    45823, 19368, 1037, 48044, 132811, 131810, 1996, 19865, 149344, 149374, 112858, 142473,
    133830, 135717, 132650, 3112, 27930, 149386, 47089, 106647, 48614, 101346, 24784, 149404,
    149410, 149431, 142619, 135902, 89114, 122613, 49995, 149444, 101998, 149463, 102760, 149477,
    112962, 107896, 108307, 132667, 50261, 118591, 12332, 112283, 101715, 149495, 149510, 136051,
    132007, 76384, 142851, 131703, 133272, 149524, 149539, 140364, 114513, 96984, 142208, 136686,
    110880, 4245, 22232, 107117, 135629, 112865, 72146, 136347, 136356, 31234, 101147, 128996,
    1881, 114235, 149557, 149583, 79953, 149594, 113398, 149605, 110045, 149631, 57929, 149640,
    25340, 140719, 28713, 89486, 28742, 102851, 41719, 136515, 34680, 149663, 149665, 149686,
    140729, 57123, 37408, 136610, 149705, 106979, 109795, 10432, 77691, 111010, 113146, 21985,
    93993, 136193, 149715, 144517, 149736, 26540, 4269, 149748, 136298, 113337, 102660, 122727,
    22299, 149764, 149787, 140944, 149793, 149812, 149824, 149850, 13792, 137225, 149867, 59528,
    22500, 149883, 97758, 149894, 91258, 149917, 5024, 137662, 149922, 123677, 113416, 51043,
    14596, 149936, 149952, 74596, 39008, 107228, 149982, 137897, 149987, 15330, 150005, 143386,
    107287, 150021, 150046, 61585, 67953, 104439, 144645, 39923, 138348, 68067, 118929, 6850,
    31079, 117132, 16559, 138483, 143648, 150063, 112721, 150079, 6970, 143740, 107400, 47210,
    150084, 150099, 150127, 150135, 17065, 150159, 150161, 150182, 150207, 143830, 143850, 150218,
    144817, 143946, 42319, 92323, 139600, 108442, 139631, 125736]
private theorem eq17 : m14 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [28, 45, 9, 18320, 7311, 111625, 139759, 108095, 74679, 177, 27224, 107638, 134, 150227, 7425,
    105892, 69052, 636, 144283, 45785, 343, 135162, 139889, 135187, 46916, 134785, 126701, 150255,
    64601, 8426, 48167, 54824, 94858, 150259, 12310, 20137, 95324, 100776, 1375, 100940, 134818,
    1392, 89037, 2017, 135429, 9954, 142795, 135504, 136796, 101046, 13052, 26828, 127923, 140306,
    10424, 106932, 2793, 20934, 142697, 114472, 66875, 37946, 11751, 42489, 142766, 37575, 150282,
    143056, 129837, 150289, 61032, 150309, 143320, 103867, 144626, 138848, 150321]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [9, 45, 23864, 121795, 7352, 7400, 119116, 134, 107638, 7473, 27224, 18532, 150227, 31377,
    118319, 134875, 7439, 27241, 18615, 100465, 18875, 150349, 134850, 100422, 29705, 105892,
    100594, 64601, 131420, 112833, 18844, 64210, 33291, 24981, 64453, 150357, 135162, 34089,
    135187, 120847, 150380, 150397, 139889, 131528, 126701, 101484, 77748, 150255, 64233, 8426,
    54824, 108249, 107731, 100785, 28316, 150408, 2017, 150423, 10651, 144427, 66327, 2258,
    135504, 150436, 122679, 12310, 101842, 150458, 11749, 100776, 8864, 106322, 28048, 914,
    100940, 135278, 134818, 1392, 128007, 74998, 72363, 150259, 9954, 101434, 108238, 106392,
    150477, 2329, 101046, 69427, 56260, 150488, 102733, 102740, 150509, 107865, 122467, 12118,
    102172, 26828, 114821, 140306, 4169, 10424, 11404, 106932, 2793, 69926, 37946, 150522, 22222,
    21146, 42489, 37575, 35758, 132076, 150532, 150552, 150289, 123701, 150562, 107191, 150586,
    107203, 150596, 112500, 144626, 150618, 113019, 150631, 150645, 78270, 150670, 150672, 150702,
    150704, 111830, 150735, 150321]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [28, 18320, 23864, 111625, 108095, 87329, 113320, 74679, 134875, 94607, 134938, 177, 47344,
    134362, 144283, 54446, 69052, 47520, 121447, 108135, 343, 46916, 131569, 140024, 135187,
    134850, 96014, 48167, 98659, 24184, 100756, 139913, 135162, 139796, 64237, 88070, 71057,
    33291, 69633, 135297, 150739, 94677, 134785, 135072, 144427, 140231, 12310, 50404, 144491,
    110095, 79560, 95324, 111471, 50884, 50546, 64601, 100940, 21225, 128007, 89037, 144143,
    144165, 142191, 26608, 69329, 142795, 34302, 135504, 150753, 101046, 127234, 142637, 106749,
    35665, 132877, 144476, 50822, 150778, 136594, 142697, 58267, 90251, 44296, 37946, 150522,
    99245, 67145, 95418, 150794, 150808, 150822, 150282, 143056, 22569, 141153, 60762, 112500,
    144626, 150846, 23091, 150672, 150852, 82641, 143553, 143630, 144758, 143777, 144794, 150868,
    150891, 63378, 139287, 143957, 98539, 41012]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45, 42360, 23864, 111625, 121795, 107638, 74671, 108095, 47377, 118319, 113320, 63973, 53862,
    18844, 18532, 31199, 107762, 27224, 100430, 18875, 108265, 105892, 64210, 100581, 111916,
    27241, 64601, 24248, 69052, 48167, 24981, 109128, 131420, 98659, 100594, 134362, 34089,
    131528, 35663, 134850, 71528, 1953, 106192, 100920, 108249, 107731, 111924, 134799, 139796,
    78478, 106119, 28316, 128007, 47520, 108135, 150259, 144427, 101434, 69329, 2258, 79381,
    101564, 150436, 102740, 102034, 28489, 122467, 102172, 101842, 150458, 100776, 131569, 48077,
    106322, 100947, 134818, 45709, 9370, 144165, 27907, 66327, 26626, 101598, 50616, 111347,
    150907, 107865, 66737, 72471, 122660, 12310, 50404, 50820, 150778, 114821, 4169, 11404,
    110095, 111000, 58267, 150522, 21146, 95418, 132076, 150917, 87851, 150532, 150928, 150794,
    150822, 132910, 150289, 14470, 150950, 150562, 60515, 107191, 107203, 60762, 130468, 111766,
    112500, 144626, 113019, 150960, 150631, 111830, 150852, 82641, 150321, 150978, 94068, 150997,
    151012, 150891]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [45, 23897, 23864, 78315, 18338, 78327, 35452, 7325, 31150, 107638, 47336, 100430, 18532, 68916,
    121795, 18615, 78718, 107671, 42806, 100465, 18844, 63973, 24363, 27241, 27224, 43191, 149142,
    73523, 107762, 105892, 24381, 18875, 24952, 63890, 7439, 35473, 108095, 69066, 18451, 64210,
    64233, 106217, 69561, 111916, 34089, 64327, 151031, 108135, 112833, 68980, 64601, 100920,
    131420, 128007, 100594, 24248, 150357, 34001, 396, 890, 100581, 475, 112820, 47641, 108265,
    35495, 64971, 107714, 69627, 28048, 69278, 111661, 34104, 108168, 71528, 8864, 19368, 109128,
    77117, 48259, 28316, 105973, 100531, 111924, 69111, 73626, 1953, 71151, 69291, 107731, 149258,
    85802, 131528, 107795, 120847, 101236, 35663, 19809, 72407, 111347, 110095, 77748, 106192,
    19693, 106307, 106121, 106322, 77152, 914, 108249, 34129, 100785, 113194, 131810, 64817,
    151042, 132584, 19901, 129103, 113975, 101198, 101484, 113380, 101564, 112222, 49995, 89841,
    102740, 79927, 112962, 102150, 102172, 132007, 102375, 37408, 111000, 22168, 100776, 48123,
    25002, 100936, 100880, 45709, 132811, 35612, 131841, 151063, 150423, 89163, 149274, 149374,
    112858, 11868, 135700, 108238, 71027, 30622, 48614, 128133, 101046, 10784, 106713, 57768,
    102690, 110009, 107865, 75182, 122467, 113398, 108307, 132667, 131631, 102193, 12310, 101725,
    26828, 102336, 127923, 109541, 4169, 58170, 65955, 57143, 101842, 111010, 113146, 13128,
    11700, 106488, 149748, 4303, 48232, 29753, 28342, 55397, 66327, 135737, 136356, 101147, 3112,
    101017, 151073, 79771, 128086, 101350, 26626, 34479, 49194, 107832, 37027, 101598, 101998,
    42476, 113256, 102760, 50111, 107876, 107896, 79953, 102109, 110045, 37994, 128109, 102806,
    72467, 50404, 149510, 132684, 114821, 28738, 41719, 149686, 57123, 151096, 106979, 28768,
    69532, 133033, 22222, 26540, 21146, 113337, 95418, 151111, 151129, 22299, 132076, 132734,
    151140, 151163, 151169, 31267, 151195, 150532, 151204, 150794, 151228, 151241, 123193, 151255,
    59547, 14471, 107134, 113416, 115685, 113003, 14627, 22743, 74596, 107191, 107203, 107228,
    103533, 111766, 112500, 32218, 103877, 113019, 150960, 107259, 78226, 151264, 61585, 151289,
    111830, 104439, 39923, 108421, 151302, 113073, 31079, 104675, 105090, 151326, 151334, 17065,
    151358, 151365, 94068, 151386, 150997, 113135, 107501, 107516, 40706, 151398, 151418, 151424,
    108442]
private theorem eq22 : m14 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [9, 7352, 70, 119116, 7473, 47022, 142122, 7400, 24118, 18824, 94701, 135162, 29705, 31377,
    35540, 54146, 151452, 151456, 25146, 4231, 33291, 8426, 54824, 1108, 74702, 19096, 135187,
    2017, 101339, 21364, 111409, 112283, 149705, 1174, 27691, 19389, 1236, 106351, 106128, 150380,
    139833, 36250, 150408, 19865, 72146, 9954, 132650, 106392, 34186, 9140, 112956, 102733,
    150509, 150907, 28579, 89337, 140719, 136051, 11404, 2793, 35758, 122727, 151476, 4411,
    140944, 51043, 107287, 104343, 104513, 6850]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [33843, 42360, 35860, 35431, 70, 24933, 105904, 35398, 100507, 134, 19051, 7473, 71711, 112805,
    24118, 31377, 19068, 8949, 100615, 35540, 54146, 77129, 25146, 79936, 1108, 8226, 69014,
    101339, 106226, 100866, 27691, 107777, 54824, 106351, 151491, 36250, 112902, 75310, 108303,
    106392, 111337, 9140, 43222, 107756, 106433, 112956, 84826, 150907, 28579, 151512, 102787,
    112283, 11404, 106932, 57171, 4231, 28896, 101900, 111730, 22862, 39594, 107287, 82119,
    104343, 104513, 6850, 104702, 105403, 107520, 107583, 105751]
private theorem eq24 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [42360, 47255, 70, 35860, 111625, 27201, 142122, 141809, 112805, 18824, 24118, 47377, 94701,
    53862, 113320, 31377, 98659, 151452, 77129, 135242, 107777, 1108, 48085, 112144, 461, 112902,
    78478, 2017, 57089, 149705, 77674, 3891, 140059, 19389, 69014, 36250, 109020, 135394, 132650,
    75310, 121981, 56597, 49928, 35524, 107756, 150907, 89337, 140719, 150778, 122727, 151527,
    149787, 140944, 150822, 59528, 51043, 151536, 60525, 82119, 6850, 104700, 143850, 150891]
private theorem eq25 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [42360, 63811, 18389, 35860, 35431, 111625, 18824, 24120, 100507, 47377, 7473, 112805, 29705,
    113320, 74702, 24290, 78421, 71711, 69052, 100615, 77129, 4231, 53862, 47915, 107777, 19389,
    24566, 8226, 19096, 112902, 78478, 84826, 111409, 57089, 100866, 54400, 112144, 110856, 69014,
    64651, 19482, 109020, 85002, 132650, 75310, 65597, 34186, 9140, 107756, 129126, 28579, 45857,
    112283, 150778, 109763, 132092, 151564, 129811, 26977, 102976, 107938, 22862, 82119, 113044,
    104343, 31061, 62050, 104702, 40470, 151576, 71456, 151584, 73481]
private theorem eq26 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [63793, 47229, 70613, 78325, 68, 47253, 105816, 105854, 111881, 134915, 134938, 94607, 134892,
    134899, 100422, 134850, 134867, 142122, 223, 7647, 47494, 35458, 18824, 47451, 47344, 134362,
    144283, 108135, 131515, 70867, 131476, 47671, 151611, 64345, 151628, 151639, 54174, 139848,
    54138, 149232, 47552, 94677, 135124, 70753, 151654, 144257, 128680, 121447, 140003, 135069,
    127172, 151666, 151682, 64817, 151707, 64517, 108208, 88070, 151720, 88365, 142139, 135259,
    128733, 135208, 140059, 131569, 48167, 8745, 135311, 151732, 94347, 94664, 106354, 92570,
    106128, 100940, 135264, 100899, 34021, 48044, 140410, 87422, 1108, 64401, 48389, 131454,
    132959, 54824, 928, 106540, 19156, 24639, 112865, 140130, 151745, 77251, 142191, 142482,
    133759, 10755, 76871, 151761, 151782, 151795, 151814, 48718, 141933, 142647, 135914, 106749,
    140658, 149444, 144463, 136145, 97018, 142716, 127309, 102558, 151828, 99245, 93161, 99877,
    151845, 107064, 50546, 140396, 133870, 135355, 140121, 145023, 89037, 151871, 79589, 131858,
    89062, 151878, 135680, 144427, 66309, 140543, 48488, 27930, 142510, 151894, 87587, 136393,
    128801, 1776, 151914, 140616, 106647, 142820, 49037, 140149, 42864, 49086, 145099, 65256,
    151928, 83990, 72400, 151941, 151958, 135937, 98799, 110953, 151982, 73806, 66498, 76360,
    49363, 49466, 151992, 145172, 152007, 34506, 96315, 152026, 66586, 152045, 120916, 86266,
    131978, 152050, 152075, 145815, 152090, 152104, 152115, 66741, 65928, 102834, 140770, 44709,
    135566, 11587, 136644, 57455, 142208, 25587, 66085, 152132, 140853, 152155, 134603, 96042,
    149736, 34738, 142955, 111297, 80587, 3868, 50884, 140923, 136752, 9036, 152172, 134540,
    144947, 113922, 152180, 133830, 10043, 140565, 141893, 152202, 49885, 132971, 112923, 119954,
    74723, 2351, 88576, 21429, 109920, 135848, 28152, 20572, 46002, 152223, 79320, 140072, 109957,
    152227, 152254, 149583, 152262, 129148, 56834, 152274, 119995, 92882, 50085, 145635, 107896,
    21610, 50678, 125979, 57885, 152302, 131952, 152313, 50261, 110963, 49547, 145695, 152322,
    50353, 140032, 152351, 136181, 44767, 79560, 37946, 145517, 152367, 152377, 144185, 35726,
    131759, 140904, 136309, 73665, 101279, 142813, 1768, 152397, 28131, 3193, 109512, 107817,
    113382, 10912, 95069, 110018, 2531, 152411, 57939, 151512, 149640, 140760, 90251, 84197,
    152417, 152446, 152450, 152465, 152494, 152497, 152527, 152528, 152551, 152574, 67332, 4559,
    152580, 144200, 152592, 59634, 137406, 143095, 152614, 144580, 84237, 142249, 152632, 152641,
    141045, 141071, 14112, 152658, 152684, 146413, 141092, 152696, 143145, 141108, 149894, 152710,
    152726, 137662, 137671, 152744, 142006, 141153, 137714, 152761, 142046, 152778, 152788, 67633,
    123627, 111035, 152812, 152824, 113420, 152845, 152850, 152879, 152882, 152906, 152925,
    152934, 152945, 146806, 51212, 152972, 152981, 153002, 74596, 132288, 153017, 153037, 153050,
    153057, 153084, 153089, 153115, 85086, 153121, 153147, 153152, 153180, 143250, 153192, 153215,
    153228, 153244, 153256, 73189, 153266, 153295, 138007, 153310, 103718, 138037, 153314, 143308,
    153335, 153344, 153361, 153377, 153399, 143345, 153409, 23091, 153432, 153443, 153458, 153472,
    153501, 153504, 147288, 51861, 153532, 153541, 153563, 67884, 153576, 132416, 153596, 112578,
    70343, 153602, 147446, 153624, 153643, 153657, 143648, 142067, 144213, 148088, 153665, 153695,
    138710, 68273, 138740, 131241, 153697, 153723, 7012, 153729, 126648, 153751, 153775, 153787,
    153798, 143777, 153822, 153829]
private theorem eq27c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [153850, 153856, 153881, 52932, 153890, 17000, 153913, 153928, 153947, 153956, 153983, 112745,
    153989, 154010, 154016, 154043, 154054, 154074, 154083, 154100, 154117, 154138, 154155,
    154166, 154187, 154196, 154217, 154235, 150978, 154244, 154267, 53245, 148600, 143871, 63378,
    95823, 139311, 154282, 143882, 154289, 141641, 154304, 154328, 92143, 154343, 154352, 141683,
    148961, 154383, 143890, 68648, 154398, 98539, 154412, 154431, 154437, 154461, 144027, 141764,
    139587, 139631, 139638, 154467, 144073, 154493]
private theorem eq27c450 : m27c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [45750, 43031, 107638, 111625, 132551, 96014, 71488, 69052, 78718, 92551, 64094, 45664, 87329,
    142097, 85607, 24111, 31377, 43523, 83676, 35887, 141809, 139886, 154503, 47284, 177, 105892,
    112805, 43697, 68918, 85632, 43632, 95957, 92405, 46503, 33905, 77008, 70643, 85672, 149,
    108095, 74679, 45635, 70825, 154517, 94628, 87314, 54836, 134497, 144933, 139994, 119893,
    151452, 135033, 55038, 154536, 83772, 139759, 47406, 29644, 140024, 154552, 149222, 107680,
    1334, 150397, 154564, 92463, 64007, 135106, 141835, 139819, 92436, 26376, 1099, 94858, 107731,
    48299, 8817, 131785, 112136, 24652, 47937, 1444, 89011, 132811, 139913, 69809, 136625, 106288,
    1174, 88875, 46916, 135242, 47989, 106121, 94329, 45702, 88081, 136329, 1622, 80300, 65672,
    94398, 37703, 41531, 140351, 45819, 45685, 48263, 142147, 113194, 70923, 154588, 140449,
    154597, 98756, 140486, 78404, 135700, 48876, 108236, 133685, 142795, 135523, 135880, 65681,
    94821, 48839, 84021, 154611, 108606, 145187, 154638, 79525, 154653, 154666, 154674, 99014,
    133017, 50398, 140094, 86460, 21990, 110145, 142941, 70098, 154698, 94190, 95324, 22247,
    67158, 2981, 135629, 100774, 996, 135323, 28311, 48310, 140425, 122005, 20361, 135459, 144165,
    9438, 112858, 45937, 154705, 26744, 135737, 48456, 87573, 3164, 140587, 134813, 135790,
    142414, 145079, 111150, 1881, 55694, 141912, 136420, 140634, 2449, 140192, 49168, 154721,
    140648, 96204, 154743, 140231, 154760, 49304, 25266, 131949, 109409, 50145, 154782, 96738,
    65308, 154798, 154815, 78480, 96367, 88490, 2638, 133296, 10494, 154824, 142912, 136163,
    136857, 141976, 43297, 154834, 66074, 136228, 144149, 77731, 50870, 72312, 136298, 154861,
    94506, 154872, 136745, 49732, 102644, 107103, 50584, 154881, 80865, 154907, 154918, 154937,
    90725, 141029, 123350, 141077, 146423, 97758, 137480, 97762, 137538, 141124, 154955, 146454,
    154961, 154989, 5164, 142023, 137709, 141178, 154992, 155014, 155038, 130233, 155050, 155064,
    155083, 155102, 86750, 155110, 115862, 155132, 39008, 121185, 155141, 78137, 155153, 141319,
    142056, 155174, 147369, 155198, 155200, 155217, 155245, 155260, 155270, 141526, 150084,
    155281, 155306, 108889, 150161, 53149, 98108, 155324, 141604, 141620, 139396, 139438, 139461,
    141701, 63592, 139509, 92263, 149027, 139600, 141803]
private theorem eq28 : m27 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [18320, 28, 26168, 42361, 85490, 35371, 43505, 41213, 18430, 78314, 85507, 139728, 27201, 7280,
    24381, 26194, 43721, 85124, 96146, 139978, 141869, 26418, 8987, 141852, 141945, 1426, 1306,
    1351, 46544, 46519, 141880, 135372, 134553, 155338, 136356, 140553, 83898, 155359, 140825,
    11614, 129333, 81124, 81202, 155372, 137906, 141513, 17875, 68623, 41027, 139567, 141782,
    139655]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [18320, 28, 85490, 27201, 139728, 68871, 43574, 47336, 24381, 43721, 134955, 139712, 139978,
    26418, 34126, 96146, 135226, 1306, 127014, 46519, 77151, 106111, 64620, 48085, 111661, 1351,
    46544, 140098, 19072, 135372, 101294, 136356, 140555, 101445, 135486, 2317, 142575, 155378,
    83898, 122416, 136193, 11614, 155399, 113337, 80262, 129333, 59903, 46711, 137906, 148123,
    141513, 139240, 17875, 53521, 155423, 41027, 155433]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat := [7271]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [7271]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [111625, 96014, 74679, 24118, 71488, 139886, 78718, 69052, 43191, 45664, 142349, 100560, 134955,
    43574, 64094, 68871, 47381, 109453, 35887, 108095, 64120, 24381, 241, 83676, 139759, 68918,
    27201, 47336, 47473, 54887, 64327, 461, 112833, 139978, 26248, 139819, 155449, 8370, 142316,
    154517, 142371, 47578, 139994, 119893, 141835, 70697, 107680, 77117, 21225, 139913, 598,
    77151, 140024, 105985, 142354, 119278, 73560, 94628, 8790, 100684, 1174, 69278, 24652, 36474,
    132811, 105973, 100756, 98684, 34126, 48085, 1334, 70923, 996, 112136, 19389, 64620, 1037,
    111661, 113194, 47989, 29721, 144143, 136329, 49791, 101294, 140527, 106626, 10096, 56012,
    135486, 9550, 128830, 142575, 128996, 155468, 109206, 106806, 75182, 140080, 110131, 142912,
    140351, 57495, 3827, 111719, 155486, 108501, 135242, 48263, 135334, 144314, 142460, 1551,
    155499, 140425, 45911, 122005, 114756, 1622, 142473, 55519, 136356, 126707, 79381, 127096,
    142206, 101445, 155504, 149386, 145055, 135491, 56051, 142414, 142520, 120860, 135523, 135839,
    72043, 136420, 25203, 49153, 154721, 142637, 135880, 122613, 49995, 101998, 140231, 48839,
    154760, 75151, 155533, 69443, 112008, 145656, 145187, 69869, 128158, 155546, 66880, 142941,
    136193, 11614, 102528, 135581, 155559, 110177, 77739, 11670, 155580, 78515, 110927, 22232,
    78543, 155599, 3918, 128660, 107103, 129333, 45819, 98756, 144165, 140486, 112858, 135700,
    135717, 135737, 2255, 132650, 56597, 108279, 155605, 140170, 101027, 56658, 111150, 128135,
    136796, 1881, 141914, 2449, 96204, 145602, 155630, 25266, 56305, 133250, 50145, 149605,
    155645, 37196, 106860, 66681, 78480, 96367, 133017, 134244, 155663, 140801, 80173, 136163,
    140364, 122416, 66971, 21072, 136250, 67145, 155679, 102644, 135629, 154926, 155680, 155703,
    13445, 149785, 137387, 137422, 123350, 155714, 137523, 146454, 155731, 59899, 5013, 146491,
    155748, 46711, 155774, 155781, 155806, 5164, 155818, 155830, 132235, 137690, 137701, 155841,
    137752, 155870, 155885, 22690, 155014, 155888, 155914, 155925, 51043, 155951, 130241, 155050,
    155963, 150570, 155110, 115862, 39008, 155983, 51384, 155996, 156002, 156019, 137906, 156039,
    137921, 15330, 103704, 144615, 156061, 51733, 132384, 144626, 143386, 156075, 138144, 143448,
    147315, 147369, 156082, 147395, 156097, 156112, 138595, 144758, 62307, 141526, 143707, 112721,
    138816, 156141, 156144, 6970, 156169, 105046, 138893, 35791, 156184, 156203, 156213, 133110,
    156228, 143801, 156247, 148241, 156260, 150161, 156274, 156288, 156310, 139240, 139270,
    156328, 63419, 156341, 17875, 141620, 139438, 144817, 139496, 144842, 105554, 53521, 144861,
    139600, 155433, 53709, 125736]
private theorem eq33 : m27 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [18320, 28, 43031, 45750, 107638, 132551, 87329, 43523, 112805, 43697, 121, 77008, 85632, 45635,
    33905, 142097, 144101, 55038, 144116, 47284, 18451, 87314, 31158, 135106, 26376, 46519,
    135033, 136625, 110145, 149, 47406, 106288, 88875, 135226, 94858, 48310, 142430, 140868,
    106111, 48299, 64453, 34075, 1351, 142147, 1444, 19072, 154588, 9859, 135459, 48876, 108236,
    134813, 34146, 128847, 140676, 86460, 70098, 94190, 144149, 90383, 136728, 154872, 144575,
    141029, 14099, 141077, 97758, 137988, 142056, 155245, 141513, 141604, 139337, 139461, 139509]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [87329, 41213, 29618, 63890, 107671, 18745, 106009, 121, 177, 31158, 131352, 73523, 141809,
    106049, 85607, 18892, 85632, 18451, 92405, 92551, 74035, 19180, 47520, 106288, 131420, 45635,
    24184, 417, 135072, 149222, 144295, 88031, 48197, 94858, 134970, 144246, 85802, 33905, 144116,
    48123, 88875, 46916, 1194, 47937, 109147, 87314, 144101, 73626, 69627, 25021, 34060, 48299,
    46519, 135033, 106613, 87562, 109908, 47406, 64601, 135226, 24277, 48077, 106111, 34075,
    94329, 1444, 1422, 150397, 118331, 144933, 156352, 142795, 47089, 128847, 140648, 142430,
    142619, 112889, 140676, 76379, 49535, 154666, 156372, 149304, 144517, 94191, 111471, 90382,
    4245, 3891, 102660, 68980, 27356, 135323, 150739, 20296, 132584, 19865, 135454, 45937, 77323,
    2188, 109401, 3112, 106227, 156386, 135802, 21364, 24784, 156413, 56297, 156426, 127111,
    125913, 112962, 145352, 156445, 2594, 50777, 88490, 86452, 26928, 114513, 70098, 95355,
    150522, 144372, 136728, 156459, 146056, 144575, 141029, 14074, 14099, 143120, 143163, 22569,
    129939, 156469, 143180, 115593, 149922, 156483, 123677, 155038, 149952, 146836, 156509,
    156515, 156538, 143271, 156551, 137988, 130759, 112535, 155172, 82273, 143715, 143750, 68306,
    156572, 156578, 139253, 144234, 139461, 139509]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [7271]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [7271]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [7271]
private theorem eq38 : m27 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [7271]
private theorem eq39 : m27 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 1, 4) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [78315, 111625, 42360, 78327, 131352, 27201, 111881, 78718, 53862, 108095, 73523, 43191, 47377,
    47402, 47424, 100507, 113320, 85553, 35975, 68918, 88031, 18824, 106049, 108064, 24118,
    107671, 243, 134892, 142316, 53998, 74035, 100430, 134775, 100465, 46494, 19389, 54400, 69278,
    118417, 64401, 106547, 475, 48232, 131420, 98659, 132756, 128007, 64327, 18941, 134429,
    108106, 121447, 135226, 88565, 36474, 74702, 134222, 100756, 134362, 74109, 71688, 85617,
    111916, 113200, 24184, 74767, 149157, 47641, 142354, 108135, 134497, 26248, 461, 47520,
    128680, 112833, 1953, 48259, 100702, 113157, 110840, 149192, 85802, 64817, 131476, 47667,
    1414, 144246, 79163, 156604, 144116, 101071, 111661, 118331, 134799, 69141, 135033, 100684,
    64971, 73626, 21225, 54446, 54730, 27771, 149222, 131454, 132959, 27356, 128077, 109020,
    68980, 48123, 131432, 139796, 48077, 29721, 131569, 24566, 77117, 77151, 69291, 131794,
    132584, 55388, 133216, 156352, 1612, 113975, 11868, 156614, 87562, 133759, 128801, 122445,
    136454, 144463, 55119, 156634, 73665, 131858, 134755, 66282, 144165, 134514, 111958, 106613,
    109401, 132650, 70943, 55289, 156386, 109904, 79771, 108493, 131901, 9550, 156651, 109512,
    142619, 48732, 156413, 155468, 48829, 101644, 48839, 156658, 69247, 128903, 132595, 65139,
    149374, 112865, 144427, 140502, 140527, 156680, 106565, 77323, 66327, 109900, 136356, 135768,
    106636, 121981, 27930, 142510, 79381, 120818, 145278, 111993, 112025, 156689, 120860, 48614,
    101372, 136796, 49928, 142575, 113380, 136420, 101252, 33681, 142590, 20572, 49194, 151814,
    141933, 135902, 122613, 49995, 151941, 101649, 49363, 156715, 112008, 111347, 102740, 49464,
    102034, 145352, 129027, 49683, 41719, 122552, 58170, 110095, 57089, 156731, 110104, 136101,
    57123, 112113, 77674, 134271, 140322, 80173, 149304, 37500, 12615, 109809, 140364, 136181,
    156743, 94191, 131743, 58791, 120450, 145554, 95364, 155679, 131841, 151857, 111976, 133170,
    131879, 135717, 101147, 109650, 20510, 101037, 145119, 128996, 112222, 156753, 101598, 110953,
    109206, 145326, 75182, 101687, 113398, 134563, 155645, 156781, 131631, 134244, 156789, 50777,
    95131, 66737, 89391, 102280, 50822, 156805, 150778, 131686, 149686, 102390, 114630, 131701,
    156821, 106962, 151096, 145439, 58267, 134449, 144505, 65997, 156838, 156856, 156865, 149333,
    44296, 102514, 44747, 144517, 133033, 95347, 111471, 150522, 111719, 136706, 77764, 26540,
    156880, 156910, 113337, 156921, 145235, 125888, 136309, 155486, 102660, 140425, 144143, 56597,
    156940, 89114, 150436, 149583, 127111, 113256, 133765, 102760, 28489, 128109, 111409, 156958,
    133017, 149640, 156968, 134576, 156989, 28713, 136510, 126028, 109541, 58726, 110073, 132007,
    142851, 156998, 142697, 136610, 66880, 110129, 20170, 157010, 136646, 157034, 102528, 67016,
    69532, 134595, 96034, 42701, 13120, 152375, 132719, 132034, 131759, 131949, 145174, 107876,
    157051, 112098, 110045, 2531, 120942, 49535, 114374, 66681, 151512, 156372, 50808, 149495,
    132877, 136070, 157067, 77739, 133868, 95418, 157074, 134614, 132061, 157093, 132092, 157117,
    157127, 157141, 157159, 134059, 157176, 133884, 13224, 132110, 157184, 152446, 157206, 157224,
    157245, 129711, 157253, 13445, 152580, 157269, 87851, 157285, 157297, 157320, 157340, 157357,
    157362, 157388, 72906, 149793, 157393, 150822, 157417, 137065, 123058, 157434, 157443, 157458,
    133379, 157484, 132910, 38452, 143056, 157498, 157509, 133043, 134088, 157530, 157536, 157557,
    157581, 133891, 157586, 97568]
private theorem eq40c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [157602, 157617, 157635, 157661, 157675, 157690, 22472, 146358, 157703, 157727, 157732, 67503,
    143163, 157744, 157774, 137552, 132185, 59899, 157776, 157800, 149917, 141142, 129939, 156469,
    73030, 91284, 157812, 157829, 133070, 157854, 157867, 134650, 157886, 133424, 14470, 157893,
    157906, 155925, 113416, 157933, 109269, 157941, 157960, 133075, 103150, 157982, 157984,
    130178, 158008, 146715, 155050, 152945, 60445, 78066, 158030, 150562, 107177, 152981, 158039,
    158061, 107203, 158064, 146902, 158087, 153115, 158107, 51408, 73920, 39061, 158127, 158136,
    158151, 158172, 158179, 158199, 158223, 158224, 134676, 158251, 60762, 141208, 149982, 158256,
    132374, 143202, 111766, 158279, 158295, 143234, 112500, 137879, 158306, 158332, 158345,
    146996, 158361, 158382, 158388, 158409, 158416, 158434, 158451, 78125, 158465, 22993, 61177,
    158490, 158496, 156551, 158527, 137945, 158530, 61211, 158545, 142298, 15330, 158568, 130725,
    103704, 138033, 158584, 144626, 143386, 23091, 51847, 113019, 153443, 32254, 158599, 158618,
    158633, 103936, 158647, 147315, 15599, 158662, 113044, 147413, 158687, 158701, 132472, 158716,
    150672, 138215, 158722, 158741, 158753, 158777, 104374, 124667, 104439, 107333, 124678,
    144645, 158790, 150852, 116960, 147839, 158813, 158817, 108421, 158844, 113073, 31079, 158856,
    62038, 104700, 158873, 147962, 158884, 143652, 158907, 133643, 144758, 158924, 158937, 144213,
    62239, 158948, 158968, 158982, 131205, 104967, 133651, 159005, 159015, 159035, 159052, 31312,
    159061, 143750, 159083, 159092, 159117, 143777, 111605, 40480, 71443, 68329, 159124, 127487,
    153822, 139001, 159138, 159156, 125126, 153898, 159182, 159197, 159205, 112749, 159218, 35117,
    150159, 159232, 159256, 159279, 159288, 159311, 159324, 86999, 159328, 150978, 117715, 154267,
    156310, 159356, 159367, 63099, 17405, 159389, 53283, 159396, 83351, 144809, 159412, 159426,
    125377, 150891, 159441, 159465, 112760, 159487, 159499, 127997, 159511, 159535, 159548,
    159563, 63338, 159579, 159588, 159607, 148855, 139253, 63378, 159622, 159636, 139368, 144817,
    159649, 141654, 141671, 143946, 53550, 105615, 159674, 92317, 159687, 159711, 125711, 144861,
    144027, 159717, 155433, 159738, 159744, 125736, 159769, 159783, 159797, 159817]
private theorem eq40c450 : m40c0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1,
  0) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat :=
  [23864, 35370, 47255, 70, 74671, 35382, 70613, 71488, 7374, 83676, 29618, 121, 47336, 18451,
    134850, 142122, 24197, 159831, 35887, 70718, 100438, 43574, 134899, 63890, 64120, 69052,
    134955, 313, 47451, 125765, 118319, 142349, 68871, 31199, 352, 48197, 126837, 100920, 47473,
    48085, 134464, 47578, 144283, 118368, 24468, 118412, 48167, 34060, 144880, 135132, 19014,
    19650, 24277, 64620, 504, 135069, 19180, 105985, 144101, 928, 142371, 105973, 112820, 105935,
    29787, 70753, 119278, 149212, 140059, 25002, 128062, 1108, 1330, 149232, 119339, 141835,
    128035, 149181, 139927, 131497, 139848, 88100, 144905, 24639, 135041, 94701, 98684, 135242,
    100940, 106540, 111220, 154536, 69627, 34075, 139978, 131810, 159851, 54936, 142473, 101160,
    135839, 101998, 2809, 25021, 1194, 24618, 48367, 132811, 43931, 66309, 142482, 77486, 3112,
    108277, 57725, 142406, 140149, 128847, 119954, 21429, 140648, 151795, 83990, 112889, 9780,
    159867, 133272, 31759, 149549, 159874, 144361, 140801, 142912, 11614, 145492, 50546, 64601,
    87422, 1037, 48044, 113194, 107795, 145023, 144314, 159894, 114756, 96187, 135429, 3018,
    129103, 1655, 133830, 159917, 159923, 69329, 109155, 106647, 142820, 142520, 132971, 112923,
    3193, 142555, 72043, 88576, 65256, 49229, 159937, 145151, 145602, 106774, 33041, 106806,
    110009, 149282, 159957, 57885, 128158, 145782, 159975, 131978, 102162, 152082, 3444, 159990,
    108361, 109785, 106979, 160004, 111010, 113146, 90233, 122416, 142941, 136193, 152367, 111297,
    67145, 50884, 102636, 140396, 122202, 160020, 48488, 101445, 141893, 152202, 110928, 28131,
    111674, 74723, 154760, 145287, 160046, 160048, 77529, 11010, 56305, 34506, 112962, 122498,
    145635, 79953, 149592, 108307, 132667, 69869, 154798, 96367, 72456, 152322, 119170, 28662,
    72471, 160078, 102300, 12360, 136825, 136590, 37408, 112359, 149707, 142884, 26928, 99192,
    142208, 160082, 136265, 144372, 3868, 70957, 107064, 140923, 160101, 129317, 160126, 155703,
    149787, 160139, 140944, 160151, 160162, 141013, 160190, 59528, 146350, 160198, 143120, 146491,
    97842, 84302, 137662, 115593, 141153, 132235, 128288, 22690, 123677, 74582, 51043, 60286,
    152882, 146836, 115862, 153037, 81618, 160223, 160228, 22912, 15136, 137921, 160254, 134697,
    156061, 51755, 132384, 150846, 88651, 147359, 153624, 31061, 134733, 82641, 144707, 6850,
    117132, 107369, 62069, 160257, 144721, 160274, 62307, 143707, 160292, 133110, 160315, 62561,
    153928, 160330, 17065, 150161, 151365, 148512, 160337, 160357, 143850, 68474, 117878, 68629,
    92143, 160378, 139479, 149020, 53521, 98539, 139631]
private theorem eq41 : m40 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0) c41
  = m41 := by decide +kernel
private noncomputable def c42 : List Nat :=
  [47229, 63793, 23897, 105816, 105854, 45664, 106009, 31158, 134938, 96014, 134875, 47344, 177,
    109147, 134970, 8287, 24381, 131462, 127014, 417, 47494, 34021, 106288, 139913, 151682,
    134915, 94607, 1174, 140024, 8137, 127029, 94642, 144933, 151707, 18892, 46519, 26608, 43962,
    25056, 144386, 135264, 94628, 108208, 144257, 140486, 135802, 106798, 156426, 3317, 57895,
    102958, 99245, 36825, 4245, 3891, 19368, 128733, 20296, 100822, 142460, 134540, 160384,
    151745, 77343, 106227, 127207, 135486, 140170, 24784, 71057, 142430, 96204, 140676, 152227,
    12106, 145656, 106860, 156445, 78480, 3991, 145371, 97018, 86121, 95324, 144539, 80587, 22232,
    99275, 156459, 146106, 160405, 152614, 14099, 5013, 91258, 155748, 155888, 155951, 146785,
    146869, 39008, 143271, 138144, 15659, 132453, 143715, 150079, 68306, 160427, 148241, 160443,
    148471, 160457, 68648, 139600]
private theorem eq42 : m41 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -1, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [44, 26169, 23897, 105816, 107762, 31150, 132551, 105854, 192, 113486, 106009, 18532, 7415,
    64189, 63973, 74718, 121795, 71513, 105871, 64218, 131528, 112805, 18867, 131373, 111924,
    71528, 19368, 68969, 24381, 69588, 1174, 108249, 100531, 109147, 94642, 107661, 108265, 45784,
    78478, 134915, 27241, 106217, 1088, 107777, 109128, 134818, 100581, 144933, 108222, 35663,
    100774, 45709, 131462, 417, 100822, 113885, 101019, 135802, 160466, 49059, 24784, 36708,
    150907, 122467, 101725, 145733, 30504, 128163, 106277, 101842, 1068, 106288, 106121, 106322,
    100947, 107731, 28316, 128927, 71027, 21350, 72002, 55787, 140676, 106798, 56813, 50616,
    12106, 107865, 3317, 57895, 3989, 145371, 122660, 114821, 28742, 21856, 4169, 106946, 111000,
    150458, 144539, 66155, 99275, 150917, 146106, 150532, 137107, 100117, 107191, 146869, 39008,
    160486, 150960, 112535, 104021, 15659, 132453, 143475, 111830, 16226, 134306, 160503, 62007,
    143715, 107418, 150321, 107439, 160512, 160529, 160443, 148471, 46458, 150997, 151012, 107501]
private theorem eq43 : m41 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -3, 8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [47229, 44, 33848, 63793, 53774, 105816, 139886, 105854, 31158, 47344, 71513, 132551, 47303,
    53840, 160546, 112805, 24381, 47709, 134970, 34088, 47494, 151707, 154544, 151682, 34021,
    121548, 108208, 160574, 1174, 21195, 19368, 94347, 8745, 160466, 57895, 65304, 99245, 48334,
    106121, 107731, 128733, 48369, 151745, 142813, 127207, 56051, 140170, 49168, 96204, 149444,
    109957, 49304, 56297, 154611, 65783, 114281, 145656, 21610, 58621, 119858, 71245, 80587,
    155599, 80262, 57574, 84712, 153361, 150960, 160580, 15785, 143715, 105034, 156169, 160427,
    148241, 105260, 160512]
private theorem eq44 : m41 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -1, 8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [33848, 44, 23897, 107762, 53785, 53833, 128605, 47303, 132551, 71513, 53872, 63973, 160546,
    29680, 113486, 134938, 53854, 71528, 64022, 107680, 64218, 160604, 134915, 24088, 105863,
    112805, 100531, 19368, 107661, 132928, 18867, 64189, 69588, 43962, 19156, 151682, 45784,
    151707, 160612, 113758, 154544, 139964, 160637, 121548, 108265, 113181, 34725, 18888, 160574,
    21195, 109128, 8745, 112144, 134818, 45709, 160649, 151745, 21350, 135802, 49059, 49168,
    56730, 160662, 150907, 122467, 57895, 114774, 145733, 57572, 54945, 106121, 47923, 100947,
    72081, 107731, 135311, 128733, 48369, 100822, 31527, 160684, 48904, 127207, 134815, 101019,
    56051, 160466, 133001, 28410, 109957, 49304, 56297, 56813, 50616, 154611, 25287, 71245,
    122660, 101725, 129436, 160697, 10405, 24818, 160716, 106277, 58247, 111000, 101842, 67087,
    144539, 80587, 66155, 80262, 84712, 78559, 160721, 146785, 160751, 160766, 107191, 160772,
    34879, 160486, 160799, 150960, 132453, 143475, 111830, 160811, 160821, 134306, 117156, 160843,
    143715, 107418, 160857, 160512, 150997, 107501]
private theorem eq45 : m41 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -3, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [44, 23864, 23897, 35370, 63811, 35382, 7325, 35452, 74671, 132551, 121, 105871, 63973, 24197,
    107762, 64022, 35887, 100438, 35431, 107680, 64189, 18532, 69066, 71528, 71513, 43574, 159831,
    29618, 121795, 112805, 69052, 64218, 69561, 18451, 53854, 78352, 105854, 24363, 63890, 18867,
    18888, 100920, 24952, 131373, 45784, 160870, 19014, 131462, 132928, 106217, 19368, 24277,
    68969, 100531, 100822, 107661, 77072, 160612, 18765, 47915, 504, 105973, 47578, 111924, 78374,
    19770, 131379, 131528, 25002, 24639, 72081, 106540, 131497, 77129, 27241, 64601, 54945, 34060,
    108249, 1330, 45709, 100581, 100594, 112820, 29787, 24486, 1088, 24618, 26734, 134818, 131810,
    43931, 108265, 159851, 64976, 78478, 28342, 113349, 113758, 106798, 106946, 34725, 100776,
    100866, 64892, 107777, 77152, 109128, 47923, 100947, 34129, 112144, 132811, 160883, 19632,
    107795, 131839, 113885, 3018, 113181, 101135, 108277, 112889, 112246, 101998, 42556, 106774,
    129126, 107865, 79953, 101725, 120055, 96880, 37350, 106277, 106979, 67113, 69627, 1194,
    106121, 111313, 128729, 113194, 28316, 78461, 128120, 1655, 74191, 56577, 127207, 118532,
    134815, 57725, 140149, 132971, 26626, 160902, 106416, 89178, 160662, 159867, 145151, 20690,
    11979, 50616, 112068, 10998, 122467, 108307, 132667, 57895, 102172, 102193, 119858, 71245,
    106910, 102336, 109763, 12473, 133272, 112359, 31759, 111000, 101842, 111010, 113146, 58761,
    57541, 50910, 101913, 160101, 1273, 73592, 131593, 2043, 128927, 79602, 84685, 129103, 101111,
    36890, 101432, 160912, 109159, 71027, 77486, 21350, 140616, 141893, 3193, 111674, 72407, 9780,
    145287, 11010, 112962, 72433, 145337, 3317, 159975, 113277, 28662, 72467, 122660, 108652,
    102300, 80667, 129399, 28738, 112297, 108361, 37408, 109785, 129260, 132021, 3726, 67087,
    108376, 24909, 70957, 66155, 107064, 99275, 151527, 80723, 132076, 114957, 132734, 150532,
    160943, 149812, 100117, 160955, 160975, 151255, 59528, 160987, 160993, 132235, 102964, 161015,
    74582, 107152, 107938, 115862, 107191, 81618, 34851, 15136, 161025, 161048, 130803, 112535,
    112572, 75883, 132453, 111830, 31061, 134733, 134306, 132527, 62006, 124756, 107369, 62050,
    68150, 112698, 107418, 126660, 150321, 134330, 151576, 117528, 151334, 17082, 160443, 161061,
    161085, 161088, 161114, 74818, 150997, 113135, 107501, 161128, 68474, 161142, 161157, 161178]
private theorem eq46 : m40 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1, 0) c46
  = m46 := by decide +kernel
private noncomputable def c47 : List Nat :=
  [26169, 70, 47255, 18389, 105816, 71488, 134955, 139728, 105892, 313, 68871, 192, 98684, 7415,
    106009, 29680, 94642, 34104, 139869, 140059, 106192, 1108, 48085, 100785, 19180, 132567,
    49168, 35663, 10912, 34523, 149592, 50546, 135242, 64620, 24311, 132781, 79051, 78389, 131661,
    3129, 112923, 31839, 10804, 113852, 151795, 154798, 145371, 96488, 150458, 149787, 146106,
    51043, 112413, 161185, 16236, 6850, 40470, 17065, 150161, 148471, 143850, 117878, 151398]
private theorem eq47 : m46 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -5, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26169, 18338, 35860, 18389, 42806, 105816, 313, 68873, 100490, 192, 53872, 105892, 106009,
    24088, 31183, 35540, 33587, 27598, 24381, 111638, 34104, 50870, 7415, 106192, 890, 1223,
    64620, 8211, 132567, 33929, 35663, 10912, 112976, 42683, 106307, 8193, 100785, 100969, 24311,
    64651, 132781, 19482, 131661, 77227, 20412, 55221, 112923, 31839, 42891, 102690, 87488,
    131978, 145371, 72498, 102375, 161201, 28952, 151241, 26977, 14627, 112415, 130262, 74596,
    111045, 82119, 67935, 131089, 104675, 40470, 105218, 71456, 161229, 107565]
private theorem eq48 : m46 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, -7, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [33848, 53785, 47255, 128605, 53872, 239, 134955, 53833, 68871, 313, 151707, 98684, 24088,
    29680, 7875, 78421, 139869, 161233, 69755, 50870, 21195, 43962, 48085, 8745, 31183, 151682,
    33929, 66309, 128874, 49168, 149592, 131978, 112976, 71818, 48167, 134225, 48197, 128062,
    64620, 160637, 160649, 79051, 154536, 77227, 55221, 56051, 28131, 112923, 133001, 65256,
    49304, 56813, 154798, 152082, 72498, 96488, 129436, 132701, 160716, 150458, 78559, 51043,
    130262, 130304, 6850, 133110, 150161, 53338, 161253, 117878]
private theorem eq49 : m46 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -5, 8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 24 m49 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [2, 26169, 18389, 42806, 47255, 69540, 127057, 78343, 100490, 47303, 53872, 64378, 27598,
    105892, 68871, 29680, 900, 64397, 7875, 111638, 78421, 34104, 69755, 37425, 48085, 8211,
    24311, 127235, 128874, 106192, 71818, 106307, 128062, 8745, 161266, 132567, 79051, 85223,
    131661, 132976, 101080, 55221, 31839, 133001, 101390, 109957, 56813, 11026, 131978, 72498,
    129378, 136841, 132701, 42683, 150458, 50870, 102621, 72817, 114849, 129514, 132894, 115622,
    51043, 112415, 130262, 130304, 67935, 104387, 40470, 133110, 82971]
private theorem eq50 : m46 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -7, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [7271]
private theorem eq51 : m40 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -1, 4) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [7271]
private theorem eq52 : m40 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, -3, 4) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,3,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,1,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,3,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,1,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-1,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-3,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done18 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-1,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-3,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,3,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,1,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done38 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,3,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,1,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done27 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done39
private theorem done42 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done41 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-1,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq41 done42 done43
    done44 done45
private theorem done47 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done46 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-3,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq46 done47 done48
    done49 done50
private theorem done51 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-1,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,-3,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done40 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done46
    done51 done52
private theorem done0 : Certified 19 23 dirs19 dirs23 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done40

theorem complete : Certified 19 23 dirs19 dirs23 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo5.R00.PosZ
