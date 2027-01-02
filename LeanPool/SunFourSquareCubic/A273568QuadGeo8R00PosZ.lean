/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R00Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R00.PosZ
/-- Packed bitset 0 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask0 : Nat := sunMask% [
  "2feffff0f3ff44f7ff60cfff22f3ff21c3ffa8cbffffffff31f3ff44c7ffc6c7ff08c3ff23e3ffffffff45",
  "c3ff0fc7ff6ff3ff10cg33/10c3ff008fff1f93g20/23a2ffaaaaff0192ff02f2ff119fff8882ffc4c6fff",
  "6e6ff00faff8c8aff0a96ff4f82ff008g11/bbff4fd3g14/18a2ff5197ffffffff45f6ff649fff42f6ffc9",
  "9effefbeffc096ff44f6ff4896fff096ff44dfffeafeff62f6ff66b6ffe2b6ffffffff559fffffffff6fb6",
  "ff5fd7g14/d1f7fff28ffff293fff3f2fffffffff2f2fff7d7fffa8afff2d2fff2f2fff2a6fff2a2fff2aa",
  "fff2e6fff686fff68ffff28ffffff2ffff9g11/aaffff92g15/292ffffffff1093ff02ffffa08fff00faff",
  "2ba2ffa8aaff0892ff0ff2ffffffffc082ff04f2ff33f3ffffffff54cfff8affff4f92ff048fffffffff2f",
  "afff8f9ag14/54d6ff2fa2ff3fb3ff6ff6ff3fefff2ff2ff2fe2ffbfbbff2g13/afffffa3ffffffff2fe2f",
  "fbfa2ffffa2ff2fafff6fa2g14/2fa2ff3fb3g14/3fa2ff00c2ff10d3ff00f2ff218fff0ff2ff33a2ffa88",
  "efff192ff02ffff4086ff8082ff018affe6e6fff6e6ff0482ffffffff4f82ff119fffffffff3fb3ff0f9g1",
  "5/1982ff1193ff1193ff55f7ff33bfff91f3ff3193ffffffff1193ff11f3ffdb9bff9193ff1993ff33f3ff",
  "f1f3ff159fff9797ff7f93ff119fffffffff7fb3ff9f93g14/1193ff82a2ffffbfff02faff22afff02f2ff",
  "03b2fffaaaffffffff02ffff03a2ff82a2ff0fa3ff66f6fff2a2ffffffff02a6ff4fa2ff02afffffffff2f",
  "f2ff0ff2g14/52aaff3ae2ff3fb3ffffffff2aafff2afaff2ba2ffaaaaff2fb2ff2bf2ff2aa2ffaaa2fffa",
  "a3ff6eefffffffff2ea2ffffbfff6fa2ff2fafffffffff2fa2ff2fb2g20/1182ff1093ff18f6ff74cfff12",
  "f6fff18fffb88aff11faff11f2ff1882ff98c2ff1082ff33f3ff3082ff1482ff36a6ff5f93ffd89fffffff",
  "ff3fa2ff1ff6g14/1193fff19fffd5dfff15ffff319g15/b9fffff19fff11ffff9f9fff919fff119fff33f",
  "fff119fff17dfffffffff5f9fff119fffffffff3fbg21/3fbfff00c2ff50b3ffcff6ff64cfff00f2ff0182",
  "ffa88aff0093ff00f2ff088fff8082ff1082ff22f3ff0f86ff0482ff0286ff5fd3ff8c8fffffffff2fa6ff",
  "0f92g14/3082g147/8c2fff09bfff9fafff2affff2f2fff383fff8fafff1b3fff2f2fff4c6fff4cefff082",
  "fff2e3fff082fff4f2fffef6ffff82fff2ag17/92g15/483fffffffff897fff8f6fffdcffffaf7fffb8fff",
  "f88efff8b6g10/8efff886fff886fffae6fffe86fffc86fffec6ffff86fff88g11/b7ffff96g15/a86ff88",
  "8aff33bffff0f2fff4cfff00f2ff01d2ffaaaaff0092ff20f2ff159fff80c2ff00a2fff2e2ff0092ff2f86",
  "ff0286ff4f82ff8c8g15/1f93g14/32a6g11/3ff2ff2ff2feffffff2ff2fe2ffafeaffffffff6ff2ff2fef",
  "ffffe2ff6fe6ff6fe6ff2ffaff2fe2ff6fe6ffeffeff2fefffffffff2fe2ff2ff2g14/3fe2ff8882ffffff",
  "ff88faffa08fff80f2ff8182ffa89aff9092ff80faff8082ffc4c6ff8092ffa2e2ffa2aaffa486ff8affff",
  "cf82ff80g10/bfaaff9f93g14/d48afff08ffff9dffff1f6fff28ffff0f6fff586fff98efff0dffff8f6ff",
  "f096fff4c6fff896fff6e6fff086fffffffffa86g10/bg11/a6ffff96g15/aaeg146/0882ff1093ff44f6f",
  "f648fff00f2ff0982ffffffff809fff00f6ff008aff8a8bff00c2ff22e2ff0382ff0582ff02c6ff6fa2ff0",
  "18fffffffffafeaff0f9g15/9c8fff02a2ff12b7ff4ff6ff22affff2f2ff23a2ffaaaaff02baff02f2ff02",
  "a2ffffffff02a2ff3bf3ff8afaff06e2ff8aafff4fa2ff03ag11/a2ff1ff3g14/12a2ff22a2ff18d3fffff",
  "2ff31cfff22f2fff982ffa89aff00f3fff1f3ff5393ff80f2ff22a2ff23e2ff208fff4482ff428eff6fa2f",
  "f44g10/3fa2ff0f92g14/1282ff45c7ff5fd7ffcfffff75g10/5dd7ffffffff45d7ff67f7ff45c7ffc5c7f",
  "f45c7ff67e7ffffffff45d7ff57cfff4fd7g14/efefff4fd7g20/6eefffdddfff4cffffefcfff45ffff45c",
  "fffeccfff47dfffcfffff44cfffffffff44efff77ffff44cfff44cfff46cfff6fefffc4cg11/efff6g17/5",
  "4cfff1fb3ff999bff11f3ff319fff11f3ff1193ffb99bff1193ff11f3ff119bfff19fff11d3ff3bf3ff55d",
  "7fff593fff397ff7f93ff119g11/b3ff1f9g21/8382fff293ffaafaff228fff0ff2ff23f6ffaa8eff0292f",
  "f02f6ff0282ff9793fff6c6ff2ae2fff282ffffffff0a86ff4f82ff069fffffffff2fa2ff1fd2g14/92c2f",
  "ff0c2ffffd3fff0f2ffffdffff4f6fff3c2fff8fafff0d2fffffffff0c2fff8c2fff0cffff7e6fff8cafff",
  "ffffff3d7ffffe2fff0cg11/e2fffff2g15/0c2ff1193ff91fbff51f3fff1dfff1ff3fff993ffbf9bfff1d",
  "3ff11f3fff193fff3b3fffffffff3f3ffffffff5593ff1397ff5fd7ff119g17/d7g14/11b3ff"]

/-- Packed bitset 1 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask1 : Nat := sunMask% [
  "2feffff0d3ff44f7ff20cfff22f3ff01c3ffa8cbffffffff11f3ff44c7ffc4c7ff00c3ff22e3ffffffff05",
  "c3ff0fc7ff6ff3ff00cg33/10c3ff008fff1f93g20/23a2ffaaaaff0092ff00f2ff119fff8082ff44c6fff",
  "6e6ff00f2ff8c8aff0296ff4f82ff008g11/b3ff0f93g14/1082ff5197ffffffff44f6ff609fff40f6ffc9",
  "9effefbeff4096ff44f6ff4096fff096ff44dfff62f6ff62f6ff66b6ff62b6ffffffff519fffffffff6fb6",
  "ff5fd7g14/51f7fff28ffff293fff2f2fffffffff2f2fff7d7fffa8afff292fff2f2fff2a2fff282fff282",
  "fff2e2fff282fff68ffff28ffffff2ffff9g11/a2ffff92g15/292ffffffff1093ff00ffff208fff00f2ff",
  "23a2ffa88aff0092ff0ff2ffffffff8082ff00f2ff33f3ffffffff44cfff8affff4f92ff008fffffffff2f",
  "afff8f9ag14/54d6ff2fa2ff3fb3ff6ff6ff2fafff2ff2ff2fa2ffbfbbff2fbg11/afffffa3ffffffff2fe",
  "2ff2fa2ffffa2ff2fafff6fa2g14/2fa2ff3fb3g14/3fa2ff0082ff1093ff00f2ff208fff0ff2ff23a2ffa",
  "88afff092ff00ffff0082ff8082ff0082ff66e6fff6e6ff0482ffffffff4f82ff119fffffffff3fb3ff0f9",
  "g15/1182ff1193ff1193ff55f7ff33bfff11f3ff1193ffffffff1193ff11f3ff999bff9193ff1193ff33f3",
  "fff1f3ff159fff1397ff5f93ff119fffffffff3fb3ff1f93g14/1193ff02a2ffffbfff02f2ff22afff02f2",
  "ff03b2fffaaaffffffff02ffff02a2ff82a2ff0fa3ff66f6fff2a2ffffffff02a6ff4fa2ff02afffffffff",
  "2ff2ff0fb2g14/12a2ff2aa2ff3fb3ffffffff2aafff2af2ff2ba2ffaaaaff2fb2ff2af2ff2aa2ffaaa2ff",
  "faa3ff6eefffffffff2ea2fffbbfff6fa2ff2fafffffffff2fa2ff2fb2g20/1082ff1093ff10f2ff74cfff",
  "10f2fff18fffb88aff10f2ff10f2ff1082ff9082ff1082ff33f3ff1082ff1482ff32a6ff5f93ff989fffff",
  "ffff3fa2ff1ff2g14/1193fff19fff55dfff11ffff319g15/b9fffff19fff11ffff9f9fff919fff119fff3",
  "3ffff119fff159fffffffff5f9fff119fffffffff3fbg21/3fbfff0082ff1093ff4ff6ff64cfff00f2ff01",
  "82ffa88aff0093ff00f2ff008fff8082ff0082ff22f3ff0f82ff0482ff0286ff5f93ff888fffffffff2fa2",
  "ff0f92g14/1082g147/082fff093fff8fafff2affff2f2fff183fff8fafff193fff2f2fff4c6fff4c6fff0",
  "82fff2e3fff082fff4f2fff6d6ffff82fff2ag17/92g15/083fffffffff897fff8f6fffccffffaf7fff98f",
  "fff88efff896g10/8efff886fff886fffae6fff886fffc86fffec6ffff86fff88g11/b7ffff96g15/886ff",
  "888aff33bffff0f2fff4cfff00f2ff0192ffaaaaff0092ff00f2ff119fff8082ff0082fff2e2ff0092ff0f",
  "82ff0286ff4f82ff888g15/1f93g14/32a2g11/3ff2ff2ff2feffffff2ff2fe2ffafeaffffffff2ff2ff2f",
  "efffafe2ff6fe6ff6fe6ff2ff2ff2fe2ff2fe6ffeffaff2fefffffffff2fe2ff2ff2g14/3fe2ff8082ffff",
  "ffff88faffa08fff80f2ff8182ffa89aff8092ff80f2ff8082ffc4c6ff8092ffa2e2ffa2a2ff8482ff82ff",
  "ffcf82ff80g10/afa2ff9f93g14/9082fff08ffff89ffff0f6fff08ffff0f6fff186fff88efff09ffff0f6",
  "fff096fff4c6fff096fff2e6fff086fffffffff286g10/bg11/a6ffff96g15/88eg146/0082ff1093ff44f",
  "6ff208fff00f2ff0182ffffffff009fff00f2ff0082ff888bff0082ff22e2ff0182ff0582ff0286ff6fa2f",
  "f018fffffffffafaaff0f9g15/988bff02a2ff12b3ff4ff6ff22affff2f2ff23a2ffaaaaff02b2ff02f2ff",
  "02a2ffffffff02a2ff33f3ff8afaff06a2ff8aafff4fa2ff03ag11/a2ff1ff3g14/12a2ff22a2ff1093fff",
  "ff2ff208fff22f2fff182ffa89aff00f3fff1f3ff1193ff80f2ff22a2ff22e2ff008fff0482ff0286ff6fa",
  "2ff44dfffffffff2fa2ff0f92g14/1082ff45c7ff5fd7ffcdffff75g10/55d7ffffffff45d7ff67f7ff45c",
  "7ffc5c7ff45c7ff67e7ffffffff45d7ff47c7ff4fd7g14/efefff4fd7g20/66efffdddfff44ffffefcfff4",
  "4ffff45cfffeccfff44dfff4fffff44cfffffffff44cfff77ffff44cfff44cfff46cfff6fefff44cg11/ef",
  "ff6g17/54cfff1f93ff999bff11f3ff319fff11f3ff1193ffb99bff1193ff11f3ff1193fff19fff1193ff3",
  "3f3ff55d7fff593fff397ff5f93ff119g11/b3ff1f9g21/0282fff293ff8afaff228fff0ff2ff03f2ffaa8",
  "aff0292ff02f2ff0282ff9393fff6c6ff22e2fff282ffffffff0286ff4f82ff029fffffffff2fa2ff0f92g",
  "14/1282fff0c2ffffd3fff0f2ffffdffff4f6fff1c2fff8fafff0d2fffffffff0c2fff0c2fff0cffff7e6f",
  "ff8cafffffffff3d7ffffc2fff0cg11/e2fffff2g15/0c2ff1193ff11f3ff11f3fff19fff1ff3fff193ffb",
  "f9bfff193ff11f3fff193fff3b3fffffffff3f3ffffffff1593ff1397ff5fd7ff119g17/d7g14/1193ff"]

/-- Packed bitset 2 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask2 : Nat := sunMask% [
  "fffffff3g11/6efffe6g22/75fffff4ffffe6ffff7fffff6feg17/dfffeg41/7feffffdffffffdg29/bbff",
  "fbfbfffffffff9fffff9g29/bdfffff9g23/dg41/dfffeg17/eddffff5fffffdfffffdffff7dffffefffff",
  "67ffff6g29/6fffffffdg28/bg17/6f2g15/bfafffff6fff6fffffafffff6fbfff2e6fffffffff7fffffag",
  "31/eg16/bg22/b9fffedfefffffffffeffffeabbffeffafffffffffdfffffcfafffbg11/dfffffaffffffb",
  "g17/bffffffeg16/deff7feeg14/7fffff6ffeg10/bfff6g38/efffffeg26/6fag21/7faeff6fdeffffdff",
  "fffffff6fcfffeffeffffffffeffeffffd6ff6g23/efe7ffffe6ff7ff6g52/c6fffffffff3g10/7fbffffd",
  "fbg21/3fbfffbg10/7ff7fff3f3fff7f7ff77ffffffdfff7f9g15/7ff7ffffdg17/9bfffff6g15/6effff6",
  "f6g11/efffffffff6g11/6fffffff7fff6f6fff6e6fffffffffefeffffeg18/7fffffeg16/effffbf3g15/",
  "bfffffffaffffffffeabfffffffffebf2fffbffffeafffffaf3fffeefffffffffeff2g10/ag15/efaeffff",
  "feg26/7g11/7edffffeg11/efeffffffff7df6fffffffffcffff7cf6ff7ff7ff7ef7ff7df6ffffffff7fdg",
  "17/eefffffeg14/7ff7fff19ffff7dfffffffff73g23/19fff75g11/bfffff9g16/77g10/7fdg17/bg467/",
  "dg11/cg16/ebefffeg17/dfffffcfefffeeeffffcefffdfffffedeffffag17/bffffffeg17/efffcfeff77",
  "g16/74f6fffffffffefeff74f6ff75f6fff5g10/75f6ffffffff76f6fffff6g76/effffff6g20/eff6g20/",
  "efeeffefffffeff6ffeffeffeg17/eff6fffffeg16/eeffec86g14/eacffff7f7fffffffffafefff3dfffe",
  "1g11/4fffffff6ffe2e6ffeeefffe7ffffeaffffef8g17/efffffdg17/cefffaeffffbg17/efefffffffff",
  "bfefffafffffff6fffafffffefffffafeffffe6g15/afeg22/eg23/eeg146/6f86ff73g10/66afff64fag1",
  "4/e89fffecfeffffffffeaffff60fafffae2ffffffff7df3ffeafeff6fag15/efeeffffdg17/8ffff3f3g1",
  "5/7bffff7f3fffffffffbbbffffbbfff3fffff7g11/bfbfffbf3g11/3fffbg24/b7g22/bffffbfffffbg11",
  "/bdg16/bfffffbg17/bfffffbg12/dg10/bffffffbg17/bfffffdg22/5cg16/7g23/5dffff7fffff7fffff",
  "7g23/7ffffffdfffffdg45/efeg15/efefff75g16/77ffffeffffff6g11/4ffff77ffff6fefff77ffffeef",
  "fff6feg17/eg27/7fb7g14/7f9g16/bbfff7197fffffffff1fffff1fffff9ffff7bffff77f7fff5f7g28/b",
  "7ffffdg22/7b3g15/68fff6g13/bfff66d7ff66f7fffffffff7g10/efeffffeg10/eedg21/6ff7ffffdg17",
  "/cfffffe3ffffdg11/dffff6f6g15/edafffffffffefbfffffffffefffff7e6g16/dfffffeg17/e6fffffe",
  "g21/9fbfffbg12/dffffffbg10/bfffffdffff9fbfff9fbfffbg25/bfffbffffffdg23/dg21/"]

/-- Packed bitset 3 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask3 : Nat := sunMask% [
  "g19/7fffffeg46/7g23/eg41/7ffffffdg41/bg47/bg101/5g16/7g11/77g34/7g54/eg41/6fffff7g17/e",
  "g76/eg23/eg239/eg17/eg132/7g10/7g30/3g16/7ffffff7fffff7g34/7g48/7fffffeg23/6g23/7fffff",
  "6g112/ebg17/ag16/eg29/eg95/7fffff7fffff7g59/7ffffff1fffff7g35/3fffff5g17/9g653/dg35/ef",
  "ffffcfffffdg142/eg35/efffffeg23/eg47/ebg17/eg11/1g23/7fffffeffffeffffffbffffeg48/ag23/",
  "eg41/eg245/eg17/cfffffdg17/cg77/3g17/7g29/3g17/bg221/7g17/7g23/5fffff7g118/7dg16/77g23",
  "/cffff77ffff7fffff7ffffffeg70/7g23/79g23/bg10/77g65/7g17/7g29/6g41/eg77/eg17/eg23/efff",
  "ff7g71/9g47/dg94/"]

/-- Packed bitset 4 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask4 : Nat := sunMask% [
  "g19/6ffffe6g23/dfffff6ffffeg11/7g23/eg41/7ffffffdg41/bg11/9fffff9g125/dg11/dfffffdffff",
  "7dg10/7g35/7g54/6g29/6fffffefffff6fffff7g11/7fffffeg71/bffffedg22/eg12/dfffffcg23/eg76",
  "/eg17/eg71/eg29/7g23/eg126/7g17/dg23/3fffffbg10/7ffffff7fffff7g34/7g48/6g29/6g11/6g11/",
  "7fffff6g11/eg53/bg46/ebfffffbffffebg22/eg29/eg77/7g17/7fffff7fffff7fffff7g53/7ffffff1f",
  "ffff7g11/3g23/1fffff5g11/bfffff9g17/7g635/dg23/cg11/efffffcg11/dg11/dg11/eg142/efffffe",
  "fffffefffffeg17/eg48/bg17/bg11/3g11/7g11/7g95/eg17/bg11/efffffefffffeg239/efffffcg17/c",
  "fffffdg11/efffffcg77/3g17/7fffff7g11/bg11/3fffff7g11/bg221/5g17/7g23/5fffff7fffff7ffff",
  "f7g106/75g16/77g11/6g11/4ffff77ffff7fffff77g95/bfffff9g11/9fffff9fffff9g77/7g17/6g23/e",
  "fffff6g11/7g17/eg11/eg77/7g17/eg11/eg11/efffff7g71/9g47/9fffff9fffffbg82/"]

/-- Packed bitset 5 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask5 : Nat := sunMask% [
  "7ffffff4ffff75fffff4cffff6ffff6feg15/75fffff4ffffe6ffff6cffff7g17/efcfffeg41/7feffff1b",
  "fffff9bg29/bfff99bfffafffff9fffff897fff6f7fffff7fff1g18/8bg22/d7g16/a3ff55f7ffffffff5g",
  "12/7f6g14/cdfefffffffffdf6fff5f6ff55g10/77f7ff67f6ffeffeg20/6ff6ff5ff7g27/a93g15/2f2ff",
  "f7f7fffacaffffdafffff3fff2f6fff2b6fff6fefffff7fffffffff68fffffeffffff2g22/9ag16/d2ffff",
  "ffffdf9bffbffffffbaffffcffffabfaffbffbffaabbff8ffbffffffffdd9fff9cfaffbg11/dccfffcffff",
  "fcfdg21/afbag14/dfdeff3fffff7fbg18/eff6feeffffffffeg29/bfffffbfffffffeeffefefffffaeg14",
  "/afaeffbfbg15/3ffeff77f7ffdcdfff77fffff5cffffffefff7e6fffddffffddefffffffff4f6ffffffff",
  "45fefffff7fff7f7ff44c6ffffffffcfc6g20/7fdg17/c6fff1f3ffd1f3ff55fffff3fffff9f3ff77f7g14",
  "/91fbfffbg10/1ff3fffff3fff3f3ff35dfffdfdfff7fd3g14/7ff7g20/9fdfff9fbfffffbfff17fffff6b",
  "fffffffff1fb7ffffefffffffff06fffff7ffffd6b6ff0ff7ff7ff7fff7b7g10/eeff4fa6g17/6fffffeg1",
  "4/5fafff3bf3ff7fb3fffffffffafffffafaff2ffaffaafbffafffff2bf3fffaf2ffbbb7ffffffff7g11/6",
  "fe6ffffffffeffeg14/afaaff2fbag26/7ff7ff7g19/efffffeeffffffff7ff7fffff6fffffeff7ff6ff7f",
  "f7ff7fffff7fe6ffffefff7ff7g16/e6ff7ff6g14/7ff7fff3bffff7dfff37fffff39g22/b9fff33g10/bb",
  "bfff77ffff3g11/77dfffffffff7fdg15/3fbg21/3fbfffd7ffffdfffffdffffffecffff2f2ff03f2ffbbe",
  "afffa9bfff2fffffbffff9f9fffffffff3ff3ff1fb7ff168fffcfceff5fd3g14/6fe6ff8f9g15/3f82g147",
  "/dfffffcdffffdffffffeg11/effffcfffffdfffffefffffcfffffcfffffcg11/ddffffcg12/dg41/dg10/",
  "ab7fffffffffdcffffbf7fffbaffff8cffffabg16/997fff8f7fffff7ffff97fffc87ffffcfffff87g16/b",
  "7ffffb7g16/9fff99bbff73bffffdg11/0f2ff03f2fffeeeff98daff24f3fff5ffff9fdfff00f2fffff7ff",
  "3193g14/4f86g20/9f93g14/3fag12/7g10/effffff2ffafe3ffafeg24/6ffeff6fffff7ffbffbffafe2ff",
  "efffffeffeg14/bfe2ffaff2g14/bfeeffbdg11/dfffff19ffff1f7ffb3b7ffb9dffffddfffb1g11/7f7ff",
  "bff7ffbff7ffb3bfffb7b7g10/97g20/bfb7g16/9g10/bg11/bbffffefefffff7fffbeefffbfffffaf7fff",
  "efefffef6fffef6fffff7fffff7g34/afffffbg17/aeg146/19b7ffd89bfffffffffc9ffff8f3ff0be2fff",
  "fffff989fff2af7ffffffff8a9fff08f2fffff3ff1bffff0df2ffcfceff6fa6g14/afeaff4f9g15/dfcfff",
  "53bfffdfffff5ffffff2bffff2g10/bbffff8fbfff8afffff7g11/6ffff3fffff9bffff0eefffffffff6fa",
  "g21/1g17/5g150/5g17/7g23/ddffff7fffff5fffff7fffffdg17/5dfffffcg23/efffffdg33/ddffffffc",
  "ffffdg11/eefffdfdfffdffffffcg11/cg11/dffffdccfffdfcg23/eg21/dffffffff7fffffffffdffffff",
  "9ffff7f7ff13b7ffb9ffff99bg10/1fffff9ffff99ffff3fffff55d7fffff7g10/97g16/b7g26/b3b3fff3",
  "b3ffbfffffffaffffff2ff33f6fffaeefffeffff32f7fff3f7ffb7b7ffffffffbffffff3f3g32/3fa2g22/",
  "e3fff3fbffffdbfff5ffffffdffff5fefff3fbfff8fbfff8dafffffffffafaffffdefff8g24/dfffffeeg2",
  "3/ag20/99bfffd9ffffddfffffdfffffffbfffbbbffbffffff9fbff99fbfff9fbfffbbg23/bfffdg47/dff",
  "fff"]

/-- Packed bitset 6 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask6 : Nat := sunMask% [
  "g19/6fffff6g23/dfffff6fffff6ffff7dffff7g17/efffffeg41/7ffffffdg41/bg11/9fffff9g82/7g42",
  "/dg11/dfffffdffff7dg10/7g35/7fffff7g48/6g29/6fffffefffff6g17/6g77/bfffffdg35/dfffffdg1",
  "7/dg100/eg71/eg23/7g101/eg54/bg11/3fffffdg23/1fffffbg10/7g12/7g34/7g48/6g29/6g11/6g17/",
  "7g65/bg17/ag16/eaffffefffffebfffffbfffffbg22/eg29/efffffeg29/7g65/7fffff7fffff7g35/7g1",
  "7/7ffffff3fffff7g11/3g23/bfffff7g11/bg23/7g59/7g35/bfffffbfffff3fffffbg34/eg23/efffffe",
  "g354/eg17/dfffffcg77/dg23/cg11/efffffcfffffdfffffdg11/dg160/efffffefffffeg66/bfffff7g2",
  "3/3g11/7g23/7g83/eg17/bg11/efffffefffffeg220/7g18/efffffcg17/dfffffeg11/effff7eg10/7ff",
  "fff7dg10/eg17/eg29/73g17/3fffff7g11/bg11/bfffff7g16/7g11/7g35/7g17/7g150/5g17/7g29/7ff",
  "fff7fffff7g23/5g83/dg29/eg11/cg113/9fffff9g11/dfffff9fffff9g77/7fffff7g35/efffff6g11/7",
  "g83/7g23/7g11/efffffeg11/eg11/eg77/9fffffbg41/9fffff9fffffbg82/"]

/-- Packed bitset 7 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask7 : Nat := sunMask% [
  "g12/7ffffffefffff7ffffeg24/6fffff6ffff7fffff7g23/eg41/7ffffff9g41/99ffffefffff9fffff9g",
  "13/7g22/8g41/a7g14/dg12/7f6g14/cdfefffffffffdfffffdffff5dg10/7ff7ffffffffeffeg20/7ff6f",
  "f5ff7g27/bfbg15/6f6g10/eag11/3fff2fffff6fffff6fffffff7fffffffff7cg12/2g22/deg16/d2g21/",
  "bbffffdffffbbffffbffbffbbbfff9ffbfffffffffdffff9dfbffbg13/dfffdfffffdfdg39/dfdfff3g26/",
  "effeg11/eg29/bfffffbffffffffeg11/eg14/effeg20/3ffeff7ff7ffffffff7fffffffcg24/eg11/7g17",
  "/7fffff7ffdfc6ffffffffcfd6g20/7fdg17/c6fff9fbfffdfbffddfffffbfffffdg22/99fbfffbg10/9ff",
  "bg14/bfffffdffffffffbg38/bg24/6g29/6fffff7fffff6g17/7bg11/efffffag41/efff3bf3fffff7fff",
  "ffffffafffffafaffbffbffafffffafffffabfbfffbf3fffbg10/7g11/6fe6g26/afaefffffeg165/bg10/",
  "3ffffff39g22/b9fffb3g11/bffff77ffffbg11/77dg11/dg15/bfbg23/bfffd7g10/dffffffecffffffff",
  "f8bfafffbfbfffffffff2fffffbg16/bff3ff9fb7ff978fffcffeffffd3g14/effeffdfdg17/87g297/bg1",
  "7/bf7fffbfffffbfffffag17/9fffff8f7fffff7ffff97ffff8fffffcfffffc7g16/b7g22/9ffffdg23/cf",
  "effdffeffffeefffcfefffcfffffdg10/dcfeg26/dfeeg20/dg43/effffff2ffbffbffafeg36/7ffffffff",
  "afeaffefffffeffeg17/7fffff6g14/bfeeffbg19/bffffff7ffbfffffbg32/7ffbff7ffbfbfffffbg11/b",
  "7g23/7g16/bg10/bg17/efeg23/7fffefefffefffffef6fffff7fffff7g34/eg23/eeg146/1ff7fffdfbff",
  "fffffffe9ffffcf3ffaffafffffffffc9g16/effff3ef2ffffffff1fffff4df2ffffffffefa6g14/bfffff",
  "ffdg15/dfcffff3g10/dffffff2bffff2g10/bbffffafbfff8afffff7g11/6g10/9bffff8g35/dg17/dg16",
  "8/7g29/7fffff7fffff7g30/cg63/dfffffffeg21/dfdfffdg35/dfcfffdfdg23/eg21/dg18/dffffffbff",
  "fffffffbbffffbbffff99bg10/dfffff9ffff99ffffbg25/bg17/bg28/7f7fffbf7g10/affffff6fffbfef",
  "ffffefffefffff3f7fffffffff7g17/3f7g35/6g22/effff7g11/dffffffdffffffeg15/efefffffffffef",
  "efffffffffcg24/dfffffeeg44/99fffff9ffffddg13/bfffbfbffbffffffffbff99fbfff9fbg28/bfffdg",
  "47/dfffff"]

/-- Packed bitset 8 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask8 : Nat := sunMask% [
  "fffffff9f33140fe2f64f6f5f1f22522f22335f3f1ffffff20f221ffffff22f3231ff26140f32113ffbfff",
  "ffff2ff6230af221ffffff18f225fff66fffffff10f22312fff144f6f508f208f95311ffffff2f32f1f002",
  "0000f20028f200fdcedf9fca88ffffff00f200ffffff444744131ff1ffffff0f06000f0200ffffff100280",
  "5f5f5f100221f40242a88ff802a20846f64dff575f44f65f746745ffffff44fe456c4645cccedf4f4645ff",
  "fffff4576555f75d4447675757d5456645ef4665ff464ffffffff757555f4645545665444f474f7ff545c6",
  "c542f6fffbdf99ffffffeaae8ff2860842f64862c608ffffff62f62affffff62b60852f60842870aff97bb",
  "43c608ffffff4aa608ffffff42f60a4f8f48f286b853971b438ff842860891f31bfd531333ff3ffffffff1",
  "f31399ff9b3f5313dddfdf1f1313ffffff11131311f3131313931317931f53539f17335f57d7ffffff99fb",
  "9bffffff331f33b9bb9f111ff31193131ff308ff733354f34f242201f6222344f7fc244200cccedf241200",
  "ffffff04f200fef2262627239717910502400f06008e0600ffffff0402820f02411402212f02228c8ff804",
  "920800f218f9531141f29ff02211f40f109aff9c715f15ccfedf2f2232ffffff00f21010f210000310575f",
  "d70102102f26328a4210ffffff5882108f8ad9300230220252100ff0fcc6f480f208fd731100fa0f22628f",
  "f26262ffffff30f200ccceff014200g12/1ff2f800470fffffff23e2220f47800a4200ffffff404f004f47",
  "44ffffff004f024f4ff400d60088ff89f95f1122ff2fe43f21f01f0f11ff11315f11ccefdf000ff1ffffff",
  "101f0110ff41001f01373fb3010f010f0f0f0a0f0bffffff888f9d1f1f51f40f330f0f23080fff44cfc522",
  "f22afb733362ff2f33ff33f262f233fb332262f2eeeeff2222faffffff33f333ffffff22a32affffff2f66",
  "222f26226e6666ffffff2622622f2262b32222222a222a2ff222a232e6f6fffff77f66f66f66e66ff7ff7f",
  "ffffff66e66feeeeff67e66fffffff66f6ef76f66f66e76f77ffff67e67f6fe66f6ef76fffffff76e66f6f",
  "fe6f76e66f66ee6f66efff77f77ffbfb99fff7553ff33fa22f05f3020ff6f6f4664220eeeedf222f00ffff",
  "ff223200b2f2002203003337b3674644fffffffe4644ffffff3202f43f135ff202203202f2220ff0228200",
  "84f20afd575700f20f206a03ffffff01f202315313cfcfdf623f22ffffff11930210f20220430f1717f3f1",
  "0f020f16024a0202ffffffaa8a8b0f0a4a110f3a000242808ff20482f2g145/1ff59f95f31f0ff3ff02f01",
  "ff0f02f0ff00f4ff00fccfdff00f00fffffff81f08f0ff04f22f22f75fd5f1ff20ff0f10fe4f44fffffff4",
  "4f46fffffff11f3ff00f02f00ff0f08f0008f308ffffff44ff4ffffffff0431000ff14315311cecfdf4447",
  "44ffffff01938410f30400034ff71793010f004f47448a0300ffffff115b130f0340ffffff000303200ff0",
  "22a32200ff0fff5f13f0ffff20af01f40f4044ff44724f00fccfdf000f00ffffff081f0050ff0f000f0833",
  "3fb3g12/2f8f04ffffff000f000f0f48988fa8001f02898ff802ff0004f628fdf73104f62f246621fc2628",
  "15f731357f31ccefff042620ffffff04362154ff64042f309737b10526200ff6200e36a0ffffff04a620ff",
  "266294262f062622042ff014a6208fff1bffffff8ff21faf2217ff02138ff213af4713dfcedg13/8f1633f",
  "ff2138f031fbf37f38f121bffffffaf0313ffffff8f8a9b8f02d3dff3338f02138ffff38f8a53f2f22af9d",
  "b11f0f60fff3311f40a10f0f200f45644fffffff81200fffffff23223f4f6f4ff034ff757d5f30200fffff",
  "ffa3204fffffff88208ff0340f00220f00202f01ffff2a22200ff08f95f1301ff0f202f01f88f88ffffff2",
  "04f00cccfdfcccfecffffff201f0010ff08100f02g19/a0f0fffffff001f000f0f40326f2f000f42000ff0",
  "46cfc41ff31df973111ffa0ff22211f022001ff280306220fdefdf32a222ffffff98ba88b0f20010231013",
  "379151f288ffffff1f2200ffffff5022409fb351ffffff3fb333112ff114a2008ff308f9d31180f30fa023",
  "0ff043f0cfff44a84340eeefff889baaffffff889b88f4f74f840b00d317b1f1f310ffffff8a0300ffffff",
  "ca03008ff340900f31a6b322800ff080f30064f64cfd5755g13/ceeecf4f64464464fffffff755f5dfffff",
  "f64764474f64464f744775fd565f644ef46456e4646ffffffe446c46ff64474466464464f745ff465d644f",
  "ffffff9531122f32f222305ffffff33f337317331cccfdf222f22ffffff01931031f31511531f331f91010",
  "b001f07800a0304ffffff0003040f034010032035131f000ff1888fc8acfafcffffff8cff9facaacdfdaa8",
  "c9ffb9dacca8ccecedfff8e8cffffff9cfafcfcfa9c8f8b8c9fff9d8d8a9c8f9e8f8e8a9cffffff8c8a8ca",
  "f8acc9c8aac8c8a8e8c8fffcc8a8c01f208ffffff01f20f632f01f5464401faf0314304fdeedf010200fff",
  "fff111f0f11f6801103017777f701f2000f56401b0280ffffff1113311f0240ffffff0102022f2ff223f2f",
  "222f63afb77bfffffff2f2633f2263222f7333f7733feeeff232632ffffff333733ffffff2227323377b32",
  "7f632ffffff3b3733fffffff22632ff2672f22f3232263232ffffffa632c2f208ff531140f20f68260ff44",
  "64440ff006042f0ccfedg13/c89e8f50f2304003005317934d82004f06004a02f2ffffff400200ffffff50",
  "022041030a676ffec082c019ff08f9ffb91bf28ffb6223f9224039f200f96600ddeedf192af0ffffff1f32",
  "4199ffff193302ffffff3922001f2600g12/19a2101f3ff1f9222099aa8a192ff059a200"]

/-- Packed bitset 9 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask9 : Nat := sunMask% [
  "fffffff9f33100f22f64f6f5f0f22122f22331f3f1ffffff00f221ffffff22f2231ff22100f32113f7bfff",
  "ffff2ff6230af221ffffff00f221fff26fffffff00f22300fff144f6f500f208f95311ffffff2f22f1f002",
  "0000f20020f200cccedf8f8a88ffffff00f200ffffff4447441317f1ffffff0f06000a0200ffffff000200",
  "5f575f100220f00202888ff800820044f64dfd575f44f64f646645ffffff44f645644645cccedf4f4645ff",
  "fffff4564555f7554447455757d54546454f4645fe464fffffff5557554f4645544665444f474f4ff544c6",
  "4542f6fffbdf99ffffffeaae8ff2860842f60862c608ffffff62a62affffff42960852f608428708539799",
  "438608ffffff4a8608ffffff42f6084f864852862853971b428ff842860811f31bf9531333f33ffffffff1",
  "f31399fb9b3f5313dddfdf1f1313ffffff11131311f3131113131317931f13131f17135f5757ffffff999b",
  "9bffffff111333999b9b111ff31193130ff208ff733304f20f242201f6222244f6f4244200cccedf040200",
  "ffffff04f20036f2222623221717910502000f06000e0200ffffff0402000f02401402200f02028c8ff804",
  "820000f218f9531100f21ff02211f00f1088fa98315311cccedf2f2232ffffff00f21010f2100003105757",
  "d50102102f26320a0210ffffff0002108f8ad8100230000212000ff0f4c6f400f208f9531100f20f20620f",
  "f26222ffffff20f200cccedf004200g12/1ff2f000430fffffff2362220f46000a4200ffffff004f004f46",
  "44ffffff004f020f4ff000c20088ff89f95f1122ff2f202f01f00f0f11ff11315f11cccfdf000ff1ffffff",
  "001f0110ff01000f01333fb3010f010f0f0f0a0f01ffffff888f891f1f51f00f210f0f03000fff44cf4522",
  "f22afb733322ff2f333333f222f233f3332262f2eeeeff2222f2ffffff333333ffffff222322ffffff2322",
  "222f26226e6666ffffff2222222f2262322222222222222ff222a22266f6fffff77f66f66f66e66ff7f77f",
  "ffffff66e66feeeeff66e66fffffff66f66f76f66f66e76f77f7ff67e66f6fe66f6ee66fffffff66e66f6f",
  "e66f76e66f66e66f66efff77f77fbbfb99ff575533f31f222f01f2020f66f6f4224200eecedf220f00ffff",
  "ff22120032f2002203003337b3674644ffffff6e4644ffffff2202f03f135f3202202202f2220ff0228200",
  "00f20afd575700f20f202203ffffff00f202315313cccedf222f22ffffff00120210f20200030f1317f3f1",
  "0f020f06020a0202ffffff888a8a0f0242100f22000202000ff20082f2g145/1ff19f95f11f0ff0ff02f01",
  "ff0f00f0ff00f0ff00fccfdff00f00fffffff01f00f0ff00f22f22f75fd5f1ff00ff0f00fe4f44fffffff4",
  "4f44fffffff11f3ff00f02f00ff0f08f0000f308ffffff44f74ffffffff0030000f300315311cccfdf4447",
  "44ffffff00130010f30000030ff317910103004f47440a0300ffffff1113110f0340ffffff000302000ff0",
  "22a32200ff0ff95f11f0ffff202f01f00f0044ff44204f00cccfdf000f00ffffff001f0010ff0f000f0033",
  "3fb3g12/0a0f00ffffff000f000f0f40988fa8000f02888ff800ff0004f628fd773104f62f242621f42620",
  "15f731357731cceeff042620ffffff04362054f6640427201737b10526200ff6200e2620ffffff042620ff",
  "266014262f042622042ff004a6208fff1bffffff8ff21faf2213ff02138ff213af4213cfcedg13/8f12139",
  "ff2138f031fbf37b38f0213ffffff8f0213ffffff8f8a9b8f02539ff2338f02138ffff38f8213f2f22af95",
  "311f0f20fff3311f00200f0f200f44644fffffff00200fffffff23222f4f6f4ff030ff757d5f10200fffff",
  "ffa0200fffffff00200ff0240f00220f00202f00ffff2a22200ff08f95f1100ff0f202f01f88f88ffffff2",
  "04f00cccfdfcccfccffffff001f0010ff00000f00g19/a0f0fffffff000f000f0f40322f2f000f02000ff0",
  "44cf441ff319f973111ff20f302201f022001ff200306200dceedf322222ffffff98ba8810f20010230013",
  "379111f200ffffff1a2200ffffff1022001f3351ffffff333333102ff010a2008ff308f9531180f30fa023",
  "0ff003f0cff744a04300eeefff888b88ffffff889b88d4f74f800300931791f1f300ffffff8a0300ffffff",
  "8003008ff340900f20a22322800ff080f30064f64cfd5755g13/ccecc64f64464464fffffff755755fffff",
  "f64564474f64464f7447757d565f6446f46446e4644ffffff6446446ff64474466464464f644ff464c644f",
  "ffffff9531122f32f202301ffffff33f333315311cccfdf222322ffffff00130011f31111131f131791010",
  "3000f07000a0300ffffff0003000f034010032011131f000ff0888b888cfafcffffff8cfa8facaa8dfc8a8",
  "c9dfb9dacca8ccccedffc8a8cffffff8c9afc9cfa8c8c8b8c9f9f9d8d8a8c8f8e8f8e8a8cffffff8c8a8c8",
  "f8acc9c8aac8c8a8e8c8fff8c8a8c01f208ffffff01f20f212f01f5464401f2f0214200cdcedf010200fff",
  "fff011f0f11f2000103007777f701f2000f06000b0200ffffff1113110f0240ffffff010202232ff223a2f",
  "222f63afb773fffffff2f2633f2263222f632337733eeeeff222632ffffff333733ffffff2227323337b32",
  "3f632ffffff3b3733fffffff22632ff2672322f3222263222ffffffa63240f208f9531140f20f60220ff44",
  "64440ff006042f0cccedg13/c89a8f50f2004003005317914102004f06004a02f0ffffff400200ffffff50",
  "0220400202666ff640820019ff08f9fb9919f20f3b2223f9220019f200396200ddeedf1922f0ffffff1932",
  "0099faff192300ffffff1922001f2600g12/1922001f33f1f9222099aa8a192ff019a200"]

/-- Packed bitset 10 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask10 : Nat := sunMask% [
  "fffffff9f33100f62f64f6f5f1f22522f22335f3f1ffffff20f221ffffff22f3231ff26140f32113ffbfff",
  "ffff2ff6230af221ffffff10f225fff66fffffff10f22312fff144f6f500f208f95311ffffff2f32f1f002",
  "0000f20020f200fdcedf9fca88ffffff00f200ffffff444744131ff1ffffff0f06000f0200ffffff100200",
  "5f575f100221f40242a88ff802a20046f64dff575f44f65f746745ffffff44f645644645cccedf4f4645ff",
  "fffff4576555f7554447675757d54566456f4665ff464ffffffff757555f4645545665444f474f7ff545c6",
  "4542f6fffbdf99ffffffeaae8ff2860842f64862c608ffffff62f62affffff62b60852f60842870aff97bb",
  "43c608ffffff4aa608ffffff42f60a4f8f48f2863853971b438ff842860811f31bfd531333ff3ffffffff1",
  "f31399ff9b3f5313dddfdf1f1313ffffff11131311f3131313131317931f53531f17335f5757ffffff99fb",
  "9bffffff331f33b9bb9f111ff31193131ff308ff733314f34f242201f6222344f7f4244200cccedf241200",
  "ffffff04f200f6f2262627231717910502400f06000e0600ffffff0402020f02411402212f02228c8ff804",
  "920000f218f9531101f21ff02211f40f109aff9c715715ccfedf2f2232ffffff00f21010f2100003105757",
  "d70102102f26320a4210ffffff5002108f8ad9300230220252100ff0f4c6f400f208fd731100f20f22620f",
  "f26262ffffff30f200ccceff014200g12/1ff2f000470fffffff2362220f47000a4200ffffff404f004f47",
  "44ffffff004f024f4ff400d60088ff89f95f1122ff2f243f21f01f0f11ff11315f11ccefdf000ff1ffffff",
  "101f0110ff41001f01373fb3010f010f0f0f0a0f03ffffff888f9d1f1f51f40f330f0f23000fff44cf4522",
  "f22afb733322ff2f33ff33f262f233f3332262f2eeeeff2222f2ffffff33f333ffffff222322ffffff2f66",
  "222f26226e6666ffffff2622622f2262332222222222222ff222a23266f6fffff77f66f66f66e66ff7ff7f",
  "ffffff66e66feeeeff67e66fffffff66f66f76f66f66e76f77ffff67e67f6fe66f6ef76fffffff76e66f6f",
  "f66f76e66f66e66f66efff77f77ffbfb99ff77553ff33f222f05f3020ff6f6f4664220eeeedf222f00ffff",
  "ff22320032f2002203003337b3674644fffffffe4644ffffff3202f43f135f7202203202f2220ff0228200",
  "04f20afd575700f20f206203ffffff01f202315313cfcfdf623f22ffffff11130210f20220430f1717f3f1",
  "0f020f16024a0202ffffffaa8a8b0f0242110f32000242000ff20482f2g145/1ff59f95f31f0ff3ff02f01",
  "ff0f02f0ff00f4ff00fccfdff00f00fffffff01f00f0ff04f22f22f75fd5f1ff20ff0f10fe4f44fffffff4",
  "4f46fffffff11f3ff00f02f00ff0f08f0000f308ffffff44ff4ffffffff0431000ff14315311cecfdf4447",
  "44ffffff01130410f30400034ff71793010f004f47440a0300ffffff1153130f0340ffffff000303200ff0",
  "22a32200ff0fff5f13f0ffff202f01f40f4044ff44724f00fccfdf000f00ffffff001f0050ff0f000f0033",
  "3fb3g12/2f0f04ffffff000f000f0f40988fa8001f02898ff802ff0004f628fd773104f62f246621f42620",
  "15f731357731ccefff042620ffffff04362154ff640427301737b10526200ff6200e3620ffffff042620ff",
  "266214262f062622042ff014a6208fff1bffffff8ff21faf2217ff02138ff213af4713dfcedg13/8f1633f",
  "ff2138f031fbf37f38f1213ffffffaf0313ffffff8f8a9b8f0253dff3338f02138ffff38f8253f2f22af95",
  "311f0f60fff3311f40210f0f200f45644fffffff01200fffffff23223f4f6f4ff034ff757d5f30200fffff",
  "ffa3204fffffff00200ff0340f00220f00202f01ffff2a22200ff08f95f1301ff0f202f01f88f88ffffff2",
  "04f00cccfdfcccfecffffff201f0010ff00100f02g19/a0f0fffffff001f000f0f40326f2f000f42000ff0",
  "46cf441ff31df973111ff20ff22211f022001ff200306220fdefdf322222ffffff98ba8830f20010231013",
  "379151f200ffffff1f2200ffffff5022401f3351ffffff3f3333112ff114a2008ff308f9531180f30fa023",
  "0ff043f0cff744a04340eeefff889baaffffff889b88f4f74f840300d317b1f1f310ffffff8a0300ffffff",
  "c203008ff340900f31a63322800ff080f30064f64cfd5755g13/ceeecf4f64464464fffffff755f55fffff",
  "f64764474f64464f744775fd565f6446f46456e4646ffffff6446446ff64474466464464f745ff465d644f",
  "ffffff9531122f32f222305ffffff33f337317331cccfdf222f22ffffff01131031f31511531f331791010",
  "3001f07000a0304ffffff0003040f034010032035131f000ff1888fc8acfafcffffff8cff9facaacdfdaa8",
  "c9ffb9dacca8ccecedfff8e8cffffff9cfafcfcfa9c8f8b8c9fff9d8d8a9c8f9e8f8e8a9cffffff8c8a8ca",
  "f8acc9c8aac8c8a8e8c8fffcc8a8c01f208ffffff01f20f632f01f5464401f2f0314304fdeedf010200fff",
  "fff111f0f11f6001103017777f701f2000f56401b0200ffffff1113311f0240ffffff0102022f2ff223f2f",
  "222f63afb773fffffff2f2633f2263222f7333f7733feeeff232632ffffff333733ffffff2227323377b32",
  "7f632ffffff3b3733fffffff22632ff2672f22f3232263232ffffffa63242f208ff531140f20f60260ff44",
  "64440ff006042f0ccfedg13/c89e8f50f2304003005317934502004f06004a02f2ffffff400200ffffff50",
  "0220410302676ff640824019ff08f9ffb91bf20ffb6223f9224039f200f96600ddeedf1922f0ffffff1f32",
  "4199ffff193302ffffff3922001f2600g12/1922101f3ff1f9222099aa8a192ff059a200"]

/-- Packed bitset 11 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask11 : Nat := sunMask% [
  "g10/7f77ff7ffefffff7ffff2eg28/afff6f3fffef6fff7f3g11/efffef3fff6g17/7g20/efffff9f779f9",
  "d77fffffffffbef1fffefef4f6fffffffffdceffffffeg10/666ffffffffe776fbbffbfffffffffeeeff9e",
  "6g15/df7ffff6e5fffffffbfffbfeaf78ffffffffdf5f55ffdff5ef57ffffff45feffffffffcdcedg15/df",
  "6555ffddefefff7ff7f74de665effeedffdf4g13/dff655ffd765ffffffeffff7g13/bdffbg13/2f6fe57f",
  "7g14/e2f76fffffffefb6fc57f6cc6fa77affd7ff47c679ffffff5ba649g12/df8f58ff9ef9ffffffefbff",
  "afecf48ddffffffdbfbfbg11/dffffbbg10/dddfff9f9bffffffff9f9fff99fbfbbfbbfbdfdfffffffffdf",
  "dfffdfdg21/bfbffbffffffbbbffbfd9ffb3ffb7ffffbfbfffffff6faf3f6fa7766g10/eefefff6fbeffff",
  "fffaffe66ffffff2fff73fffffff7fe66ffffeffffe6bg12/effa63bffaebffffffbffffaffff6a33f37bf",
  "bf37373fffff0aa53f5ff5ffag10/cdfedg19/11fbda7fa372fffff7a7b272effefe9bd25g13/9f9bdb3f8",
  "272g13/ccff6f9fbf9fdfbd9ddffdffbffdffbfbg14/dddfff99dbdg13/9ffbf9bg11/bffbfbdfdffdfbdb",
  "d9g12/dfdffdg23/b99ffd9ffdf5133ff7ff6ff67f0ff7f11g16/889fffffffff9f9ff554ffc5afbffb3ff",
  "ff3ffffffefdfcf1b8f4bg12/9f9f59ff8f73ffffffbabffffccfc53bf37ffff3777bff7ffbff77faf2f63",
  "bfbfffffffffefeffabbbffffffffbff777ffffff6fe77effffff6fe667ffffff7ff66g15/a2e7bfba6fff",
  "fffffafff6g18/7ffffff7ee6ff7ff7g13/efeeffe7e7g14/76f6ff7fe77f7fffff67e67feffeeffff77g1",
  "6/e6fffe6ffffffffefffffffff7ffbfbfdfff7f73ffffff3bff5fffffff7g16/b3g12/b7f5f7f7f53fb3f",
  "7ffffff77d7fdffffffffd7g14/bf9bffffd3g16/bff7d5ffdffdffdfb3fffff8eacbffffff01f2fffffff",
  "fcfdfffe2bfefffffff9f97c633f7f3afe3ff1fb7f3f58fe3cffece5bd3dbg12/8ffaca9f8ffaffffffa2b",
  "ff2fc8ff2g145/dfffdfddf75fffffff4ef67ffff76f6g11/cg20/ecf4fff4fffff6ffdff5fdffe4fffffc",
  "ffdf6dg31/6fffefddf75g13/5ff5ffffffff1f757f0g11/eeg17/97c4f4f7f4ffa77fff97ffff8f64ffff",
  "ccfb87c9g14/9741g13/3bffffeaf6211ffdfffdf53f1g11/4fff644g11/ccfdf808f4fffffff9fdf5550f",
  "fcfffffffbbbff3g12/3f8f4dg12/8fff4f9f8fe8ffffffabbffafeff4137f7fbffff7f17ff7ff6ee61fef",
  "67f17f7g15/6af6fffffffcfb66f56ffe42faf76bfbff327a6facfffed9ff6e9g14/aff2bfa67fffffffa6",
  "bff2feafef9fff5bffffffdfffdfffff57fff3579ff3ffffffffdfdfdg13/bfb77ffff3ffbfb37fbfb7f3d",
  "f9f7fffffffbf935bg14/d7f7dff373ffffffbffff3ff9fdbfffffff9df55f1ffdfffbfd1f6fe77f4f6g15",
  "/8974g10/667fcf6f5ffa77fffd7d5f78f7ffffffffbbeedg14/8f41ff8f61g13/eafeg145/1ff7fdg13/e",
  "bafbf0f3f61ff2fffffffffdefffb2a3ffffffff9fbefeb2f2f2ffffff1bfff155f2f8ffffff3fa2fbg12/",
  "9ffbg14/bfbff3fceff4fffffbf9dfd99fff5ff0bfcff2fffecg11/efefff889fefffffffff9fdcf4ffcfe",
  "fff76dbfffff5ff72ffffffbbaf6bg17/29ffff9ffffffa2fff6fdff447ff7fffddff5g13/cfefefcf6g15",
  "/ddg12/7f57cf7f5ffffff7fdff56df6f5efdeff7ff7g17/6f47fc6f5fffffffefff6fffff4g19/7fff5ff",
  "fffff3f3g15/2eg12/7fef1f3f5fffffffbfff1f59bfafffffcffe7fdg14/8bf8ff83f1fffffff6bff3fc8",
  "ff8bg11/9dfffffcafedfdfffe9g11/dfcfffffffefffffff9ffffcfcfffcbfaffebffffd9dcffcffdfef9",
  "f9ffdg14/8fefbfafeeffffffbebffffe8fec91f35ffffffff1ff5fffbf57f7f77791fbfffffffffdffdg1",
  "3/9fff5fd9ffddbfb37ffff7f7fff375dfffdd9bb3g16/b775g31/bg12/af73f3fffe22g12/efffa3af7ff",
  "fffffbfbf7g13/3bfffb2fff72ffffff3bbf7bg14/af73ffaf72ffffffbbffffffef72g145/9ffddf9fffd",
  "fbffdfffeeeffffafef9faffffffffddeedf99bbffffffffbfbeef99ffffbfbbfefffffffdaefcffffddg2",
  "6/aaecffffffbbbffefdffcc"]

/-- Packed bitset 12 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask12 : Nat := sunMask% [
  "g10/7f77ff7ff6fffff7ff7f26g28/afff6f3fffef6fff7f3g11/efffef3fff6g17/7g20/efffff9f779f9",
  "d77fffffffffbef1fffefef4f6fffffffffdceffffffeg10/666ffffffffe776fbbff3fffffffffeeeff96",
  "6g15/df7ffff665fffffffbfffbfeaf78ffffffffdf5f55ff5ff5ef57ffffff45feffffffffcdcedg15/df",
  "6555ffddefefff7ff7f745e665effeedffd74g13/dff655ffd765ffffffeffff7g13/bdfdbg13/2f67e57f",
  "7g14/e2f76fffffffefb6fc57f6cc6fa77affd7ff47c679ffffff5ba649g12/df8f58ff9ef9ffffffefbff",
  "afe8f48ddffffffdbfbfbg11/9ffffbbg10/dddfff9f9bffffffff9f9fff99fbfbbfbbfbdfdfffffffffdf",
  "dfffdfdg21/bfbffbffffffbbbffbfd9ffb3ffb7ffffbfbffff7ff6faf3f6fa7766g10/eefefff6fb6ffff",
  "fffaffe66ffffff2fff73fffff7f7fe66ffffeffffe6bg12/affa63bffaebffffffbffffaffff6a33f37bf",
  "bf37373fffff0aa53f5ff5ffag10/cdfedg19/11f3d23fa372fffff727b272effefe9bd25g13/9f9bdb3f8",
  "272g13/ccff6f9fbf9fdfbd9ddffdffbfbdffbfbg14/dddfff99dbdg13/9ffbf9bg11/bffbfbdfdffdfbdb",
  "d9g12/dfdffdg23/b99ffd9ffdf5133ff7ff6ff67f0ff5f11g16/889fffffffff9f9ff554ffc5afbffb3fb",
  "ff3ffffffcfdfcf1b8f4bg12/9f9f51ff8f73ffffffbabffffccfc53bf37ffff3777bff7ffbff77faf2f63",
  "bfbfffffffffefeffabbbffffffffbff777ffffff6fe77effffff6fe667ffffff7ff66g15/a267bfb26fff",
  "fffffafff6g18/77ff7ff7ee6ff7ff7g13/efeeffe7e7g14/76f6ff7fe77f7fffff67e67feffeef7ff77g1",
  "6/e6fffe6ffffffffefffffffff7ffbfbfdfff7f73ffffff3bff5fffffff7g16/b3g12/b7f5f7f7f53fb3f",
  "7ffffff77d7f5ffffffffd7g14/bf93ffff93g16/bff7d5ffdffddfdf33fffff8eacbffffff01f2fffffff",
  "fcfdfffe2bfefffffff9f97c633f3f32fe3ff1f97f3f58fe3cffece5b93dbg12/8ffaca9f8ffaffffffa2b",
  "ff2fc8ff2g145/5fffdfddf75fdfffff4ef67ffff76f4g11/cg20/ecf4fff4fffff6ffdff5f5ff64ffdffc",
  "ffdf6dg31/6fff6fddf75g13/5ff5ffffffff1f757f0g11/eeg17/97c4f0f7f4ffa77fff97ffff8f60ffff",
  "ccfb8749g14/9741g13/3bffffeaf6211ff5fffdf53f1g11/4fff644g11/ccfdf808f4fffffff9f9f5550f",
  "fcfffffff3bbff3g12/3f8f4dg12/8fff4f9f8fe8ffffffabbffafeff4137f77bffff7f17ff7ff6ee61fef",
  "67f17f7g15/6af6fffffff8fb66f56ffe42faf72bfb7f307a6f2cfffed1ff6e9g14/aff29fa67fffffffa6",
  "bff2feafef9fff5bffffff9fffdfffff57fff3579ff3ffffffffdfdfdg13/bfb777fff3ffbfb37fbfb7f39",
  "f9f7fffffffbf935bg12/dfd7f7dff373ffffffbffff3ff9fdbfffffff9df51f1ff5fffbf51f6fe77f4f6g",
  "15/8974g10/667f4f6f5ffa77fffd7d5f78f7ffffffffbbecdg14/8f41ff8761g13/eafebg144/1ff3fdg1",
  "3/abafbf0f3f61ff2fffffffffdefffb2a3ffffffff9fbefeb2f2f2ffffff1bb7f155f2f8ffffff1fa2fbg",
  "12/9fb3g14/bfbff3fceff4fffffbf9dfd99fff5ff0bf4ff0fff6cg11/efefff889fefffffffff9fdcf4ff",
  "cfefff76dbfffff5ff72ffffffbbaf6bg17/29ffff9ffffffa2bff2fdff407ff7fffdd7f5g13/cfefefcf6",
  "g15/ddg12/7f57cf7f5ffffff7fdff56df6f5efdeff7ff7g17/6f47fc6f5fffffffefff6fdfff4g13/bfff",
  "ff7fff5fffffff3f3g15/2ag12/7f6f1f3f5fffffffbfff1f59bf2fffffcffc7fdg14/8bf8ff83f1ffffff",
  "f2bff3fc8ff8bg11/9dfffffcafedfdfffe9g11/dfcfffffffefffffff9ffffcfcfffcbfaffe9ffffd9d8f",
  "fcdfdfef9f9ffdg14/8fefbfafeeffffffbebffffc8fec91f35ffffffff1ff5fffbf57f7f77791fbffffff",
  "fffdffdg13/9fff5f99ffddbfb37ffff7f7fff375dfffdd9bb3g16/b375g31/bg12/af73f3fff622g12/ef",
  "ffa3af7fffffffbfbf77g12/3bfff32fff72ffffff3bbf7bg14/af73ffaf72ffffffb3ffffffaf72g145/9",
  "ffddf9fffdfbffdfffeeeffffafef9faffffffffddeedf99bbffffffffbfbeef99ffffbfbbfeffffffbdaa",
  "fcdfffddg26/aaecffffffbbbffefdffcc"]

/-- Packed bitset 13 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask13 : Nat := sunMask% [
  "g30/eg121/dg24/eg10/deg17/eg34/9g41/eg33/cffeffffffffcfdeg16/dfffdg17/effeffeffeg28/dg",
  "69/eg13/bg21/efcg11/bg23/9g17/cfffdffffffffbg20/bg17/9ffbg14/9fffffbg17/dfffffdfdg41/d",
  "g12/bg17/bg14/eg20/effffffffbg14/eg26/effaffbffbg29/bg10/ag24/eg20/9g17/afbaffffffff9f",
  "dbg14/bfbbffbfbag16/dg30/bg20/9ffbg14/9ffbffbg11/bffbffdfdfffffdbg44/dg29/dg17/8g13/bf",
  "ffdg29/dfbg54/bg17/affbffbg14/affbg32/eg31/aaffbfbag184/bg27/bg13/bfffffffffbg41/bfbg2",
  "7/dg29/8ffaffffffffcfdfffeg13/9fffffffffbfffff9fbfffff8fffcffeffffdbg14/effeff9f9g173/",
  "dg89/dg41/dg65/9g17/9fffff8g11/9g17/bg89/dfffdg47/eg59/9g19/eg15/dg17/bfefffdfffffbg19",
  "/efffbg19/efffdg29/9g41/bfffffbfbfffff9fffffffffbf9g21/dg19/dg11/dg11/bg29/dg12/eg16/d",
  "g41/bg17/eg147/dg29/9ffbg32/bg11/9fffffdffbffffffffbffbg17/bg46/bfffffffffeg11/efffffa",
  "g272/bg35/bg46/ebffffdbg40/eg21/dfdg39/dfffffffdg23/eg27/dg19/bfffffffffbg35/dfffffbg2",
  "5/bg17/bg47/ag27/afeg11/bg53/eg23/eg174/bg20/9ffbg10/bg81/"]

/-- Packed bitset 14 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask14 : Nat := sunMask% [
  "g30/ag33/efbfffefefffffbg70/dg17/dg20/dg71/dffffffffdg17/9g20/efffffffffcffeg28/dfeddf",
  "ffffefefffffffffdg13/dfdg13/dfffddffdfedffffffeg59/efffefffffffeffffcdfffeeefeffafffff",
  "fdfdg14/dg14/8ff8ffbff9ffffffefffffffefeadffffffffbg20/bg17/9f9bffffffffdfffff9ffffbbf",
  "fffbdg13/dg47/dffbfffffffffbfbfffffffffafbfffbg14/effffffffbg11/eeeffffffag28/bg40/eaf",
  "ffffffffbg10/eadfffffdg13/cffedg19/9g19/bbg10/dbdg13/9f9bdfbfbag16/cffffffffdfffffbg10",
  "/dffffbg14/dfdfff9fdbg14/9ffbfbbg11/bffbffffdffdfffbf9g12/dfdffdg23/bdg47/ag17/dfffffe",
  "g41/9g38/bg17/affbffbg14/afbbg20/efeffeg38/aaefffbaeg183/bg93/bfbg27/dg29/8ffag14/efff",
  "efffffffdfdfffbfffffafeg11/dffffffecfffdfdg13/9ffbdf9fdg353/eg17/dfdcffffffffeg11/dfff",
  "fffffcffdfd9g14/dfd9g68/eg15/dfdg51/cfffeg13/efffffffffeg24/bg26/ag20/ebfeffeffffffbfb",
  "g14/bg17/abfbg17/efffdg21/dfffffdf9ffbg35/bffbfffffbfffffdf9g11/9bdg15/dfffdffbfbg14/d",
  "fdbg20/bffdg26/9fdg11/efffffffffeg11/9g11/bffdg14/9ff9ff9fe9g162/dffffdg17/bfffbff9ffa",
  "g26/dffefebffefag27/bg17/bg25/eg11/bffffffffbfefffffffeg11/efefffefbfeg12/eg11/eg42/bg",
  "21/eeg65/dg53/cffdffdg17/dg33/bg16/eg18/bg25/efffffdg14/8bf8ff9ff9g14/effcg30/dg11/dfe",
  "fffffffeg18/effeffeffffffdfffffffffeffffffdg14/efefffffeeg17/ddg19/bg39/dfffffdg28/dff",
  "bbg16/bffdg44/affbg24/afag33/bg31/ag23/effag171/bg20/bfbbg14/dg27/dg27/bbfdg17/d"]

/-- Packed bitset 15 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask15 : Nat := sunMask% [
  "g12/77fffffefffff7ffff6g35/7fffff7g72/9g41/ddg18/7g11/7g22/9g41/ag15/ddfffff5eg21/cdfe",
  "g20/5dg10/7ff7ffffffffeffeg23/6fffff7g27/bg17/6f6ff77f7g14/eff7g10/b6ff77feff7ff7fffff",
  "fff67cg11/a7g16/efffffdeg16/cg12/bfffbg11/dffffbbg11/ddfff9fbbg10/9fff9dfbffbg17/dffff",
  "fdfdg41/9fff3ffbfffffbg17/aff6g11/effefffffbg11/effffffff7g26/eg14/effeg26/77f7fffffff",
  "f77fffff6effff7g16/cffeg20/57fffffff7fffffffff7f7ffeffeffdfd6g22/dg17/cffff9fbfffdfbff",
  "ddfffffbg28/99fbg14/9ffbffbg11/bffbffdfdfffffdbg63/6g10/5dg16/eebg15/5g25/dfffdf9g23/d",
  "g17/dfff3bf3fffff7fffffffffbfffffafaff3ffbg14/abbbg11/7ffffffff7ff7ffffffff6fe7g28/a6f",
  "ffffeg165/bg10/3ffffff3bg10/7g17/3g12/bffff7ffffbg11/7fdg27/bfbg23/bfffd5fffffdfffff7g",
  "16/01f2g14/e2bg11/dfffffffffbff3ff1fb7fff5afffcffeffdfd3g20/dfdg17/8g304/dg11/9f7fffbg",
  "11/eg18/d7fffcf7fffff7ffffd7ffffcg11/cg18/7g22/efffddg23/cffffcg12/cdfffeeag11/dffffcg",
  "12/bg17/ag21/dfdg21/bff7g23/6ffbff7g29/6g20/afffffefffffbffeg23/6g20/bg26/7ffbg32/7fff",
  "ff7ffbff7ffbfbfffffbfffffffffbfb7g23/7g16/bg10/bfffffbffffffbg12/7g15/abg12/6fffff6fff",
  "ff7fffff7g34/ag23/ag147/5ff7g15/efffff0f3ff1ffag15/2f7g14/b3f3fffffffffbffff75f7ffffff",
  "ffbff6g56/9ffffff0bffff3g16/efffffc89g16/4g10/dbfffffdg10/bfbg21/dg186/7g13/7g15/7g13/",
  "7fff5f7g15/7g12/e7g16/efffffd7g32/dfffffffeg21/dfdg39/dfcg11/dg17/eg23/cffff1f3fffffff",
  "ff1ffffffbffff7f7ff91g11/dg22/d9ffffbffbfffff7g16/b3g16/b7g33/bg12/ag10/3g17/3ag11/bg1",
  "6/bg18/bg41/eg148/9fffff9fffffbg13/bfff9fbfffffffffdffffb9bbg10/bg23/bg57/"]

/-- Packed bitset 16 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask16 : Nat := sunMask% [
  "g30/6g45/7g17/eg52/77bg14/bef1g20/deg52/9eg16/df7ffffeg16/af78g20/eff7ffffff4ffeg32/5g",
  "26/eedg18/dff6d5fff7e5g66/eg17/5ffffefffffbffffffffdg11/affbg14/cff8ffbff9g17/ag30/bg1",
  "3/dfff9f9g15/9ffffbffbbfbdg13/dfffffdg21/bfbg17/9ffb3ffb7g16/af3fffa7g13/effeg30/77g23",
  "/bg16/77bffbfbg16/ea7ff37g15/ee5fffff5g13/cffedg19/1fffffffb37fffffffffbbg10/d2g14/9f9",
  "fdfbfaag16/cffffffbfbg16/dg19/dfdfff9fdg15/9ffbfbg12/bffbffffdffdffdbf9g12/dfdffdg23/b",
  "g23/7g24/afbg15/5g16/bffffffffdfffffdg17/9ff9ff9ff3g14/dff53ff37g22/aff3ffbg14/afbg24/",
  "77g39/a6e7bfba6g41/6g22/effffeg15/7ffeffffff7g40/e6fffeg19/7g21/bff5g62/dg12/7g14/bf9f",
  "fffff7g16/bff7g30/2ff2g14/efffeg22/3ff9ffffbfffffffffeefffd7g20/9fcffbg14/effbg357/7fe",
  "fff77fffffffffdfffffffdeffcff9g14/d751g20/effa7g43/dfdg36/bg14/ag19/4fdf8fe8g16/45bff7",
  "g19/bfff6g43/7fffff7ffffffbg14/6g19/3bff6g20/bfff7bg16/57ffff5f9g11/dfdfdg22/7fffff77f",
  "bffffbdf9g11/97g16/d7f7dfff73g14/9fdbg20/bff1g26/bfcg18/7ffbg11/9g11/bffdg14/8ff1ff8fe",
  "1g14/bg147/7g19/bffbfffbff1ffag32/bffffbg26/aag40/eff6g20/bfffffffffeg11/efffffefbg47/",
  "eg21/bg21/76g177/3g16/eg18/3g13/9g11/effe7fdg14/8ff8ff8ff1g18/bg19/efedffffffbg11/dfdf",
  "ffffffeg25/bffffddfdfffffffefffdffdg14/cfefffefeeg17/dbff37g15/bf5ffff77ffffbg32/dg27/",
  "ddffb3g16/b775g44/bf73ffffff2g17/afaf7g25/bffffbbg13/bffbg14/af73g20/ef72g164/eeeffffa",
  "fffffeffffffffdffedfbfbg43/dg27/aeecg16/ec"]

/-- Packed bitset 17 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask17 : Nat := sunMask% [
  "g18/6ffeffffff7f2ff66g25/7ff76f5ffe6ffff7ffbg14/eeg16/77g16/66g16/7fdfff7ffffffff7f3ef",
  "1ff9f7ffff666ffffffffdeffffdeefffffffcfff6g46/eeedf5f7f9ffef9fff777bffffbg24/7f6fe5fff",
  "fffcffedg16/6efffffffff5fed5ff7ffff47ffffffffdf77fffffeedg14/57d7dfffc5ff57f5ffefe7eff",
  "ff7g32/af7f4fff6g17/6fffffffeffffc5fff6effaffafffffbffdf7g23/7fff8f68ffbff8g18/dff7dff",
  "ff7f7g15/37fdfffdg11/dfff377fffffff5f57d75ff773ff13f3dfffdfff777fffbffbg24/7f1fffffbbf",
  "ffffff3ffffff5ffffffffbfbffffff2ffaf1fffa7ffffffeffffffeffedffffeffffffffdfffcdg11/7ff",
  "ffdd9ffb7ffffed9g12/4ffec6ffffff1ffbf1bffef3affffbffffff5ff7dffff3g10/6a5fff8f5g13/cff",
  "fdg13/cff65f3fff7fff13ffdfffdfff337fffbg15/dfcfdf8f8fdfffffff3fb37g18/dfffffbffffffbff",
  "fdffffbg16/dfffffdg15/bffbfbg12/bffbffffffd9g14/dfddffdfddg35/3ffffffef7ff5g26/bg15/5f",
  "fff7g11/bbf1g21/cfdfff9f1ff9ff1ff3fffffbag20/3f3g14/e2ff3ffb73g14/beffffffff7ff777ffff",
  "ffffa7g10/777fffaefag14/67e7ff2f62bf22ffbfaaeabffff3g28/6g19/effeffffeg15/7ffeffffeg13",
  "/7fffeg15/7fee6fffff6fffeeffffeeefeg20/7f7ffffffaffff7g18/effeg16/76f6ffffffff27f2bfff",
  "fbff77g20/7f66ffbfbfffff3ff27fe6f6g62/7fefffffff7ffffffffaeeff63fffffffbff7ffffffeeag1",
  "2/efeeeffffffbff6ffaffeefeeffffbg320/dfff6ffff6ffffffefdfffff775fffffff6ff7d47ff77eff5",
  "7g10/5f7ffffffeg12/7f7f77ffdf54ffffff7ff777g12/5g10/3g14/ag17/eg15/4f5f6dg12/bffffbg24",
  "/cf4f74ff4ffc9f8ff8bfff72bffffbffffff7ff7g22/e6g22/e6ffffffff6ffeff7fffffffeffeg15/efe",
  "g12/7g10/effeeffffe6feeg11/dfffdg13/efff57ffff5f8ffe53ffffffdfffdg13/eff777fff2f3g12/d",
  "ffb7g19/cffedfffffd3dff3f3bffb7fbffff3g26/3ff1ffffdfffffceg14/bfcfffffffff7fe7fffff6ff",
  "0g11/1g23/efdcff0ff0ff0ff0ffbfeag23/3ffffff2f2f41g20/cfdfffcfefffffff6f5f451g10/3g30/4",
  "ffffc9f9f533fffff3faf6aeffff7ffffff5ffffdg14/bffbffebff1ffaf2g14/aeffffffffdffefebffef",
  "2fffbf9g32/6efdffbff1ffffff3fbbf7bffff3g24/ef2b7ffffbffefff76ffffffeg22/effff7ffffff6f",
  "ffffffffb7g19/ef6ff7ffffffbfafffffbb76affff7ffffff7ff7fdfffff7g14/effffff7f6g24/7ff7fd",
  "7ff7f7g11/dg24/ef57f6efffff7f47f57fe7g35/bg11/3f7g14/2g12/7fffff3ffff57fffffff9g11/ag1",
  "4/5ff5ff0ff0ff0ff0g11/3g11/dg12/afaafdffaaff9ffbdfffffffcfcedfff8fcfffffffdffefcffffff",
  "ff8bfcbfffdd9fdbfffffecg13/cffedfaf8fcfff8afcbfbbffag11/dff7ddg14/3f5ffff75ffffbf3g10/",
  "dg13/dfff5fdff7f7fff7g18/d9g12/df7775ff3ff1ffffffffbb7g31/3f3f7g11/7g15/2f7fffffff7f7f",
  "7g13/bfffffbfff7g21/7fffff2f7fffffff3fef7fbg159/ddg14/eaefffabffffffceffffffffeeffffae",
  "g11/eefffffffffbbg17/edcg14/eedcbfbffdffaafcbfaeeeg12/"]

/-- Packed bitset 18 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask18 : Nat := sunMask% [
  "g18/6ffeffffff7f2ff66g25/7ff76f5ff66ffff7ffbg14/eeg16/77g16/66g16/7fdfff7ffffffff3f3ef",
  "1ff9f7ffff662ffffffffdeffffdeefffffff4fff6g46/eeedf5f7f9ffef9fff777bffffbg24/7f6fc5fff",
  "fffcffedg16/6efffffffff5fe55ff7ffff47ffffffffdf77fffffeedg14/57d7dfffc5ff57f5ffefe7eff",
  "ff7g32/af7f4fff6g17/6fffffff6ffffc5fff6affaffafffffbffdf7g23/7fff8f68ff9ff8g11/bffffff",
  "dff7dffff3f3g15/35fdfffdbffffffdfdfdfff377fffffff5f57575ff373ff13f3dfffdfff777fffbffbg",
  "24/7f1fffffbbfffffff3ffffff5ffffffffbfbffffff2ffaf1fffa7ffffffeffffffcffedffffefffffff",
  "fdfffcdg11/3ffffdd9ffb7ffffed9g12/4ffec6ffffff1ffbf13ffaf3affffbffffff5ff7dffff3g10/2a",
  "5fff8f5fbg11/cfffdg13/4ff65f3fff7fff13ffdfffdfbf337fffbg15/dfcfdf8f8fdfffffff3fb37g17/",
  "ddfffffbffffffbfffdffffbg16/dfffffdg15/bffbfbg12/bffbffffffd9g14/dfddffdfddg35/3ffffff",
  "ef7ff5g26/9g15/5ffff7g11/b9f1g21/cfdfff9f1ff1ff1ff3ffbffbag20/3f3g14/e2ff3ffb73g14/bef",
  "fffffff7ff777ffffffffa3g10/777fffaefag14/6767ff2f62bf22ffbfaaeabffff3g28/6g19/effeffff",
  "eg15/7ffeffffeg13/7fffeg15/7fee6fffff6fffeeffffeeefeg20/7f7ffffffaffff7g18/effeg16/76f",
  "6ffffffff27f2bffffbff77g20/7f66ffbf3fffff3ff27fe6f6g62/7fefffffff7ff7fffffaeaff63fffff",
  "ffbff7ffffffeeag12/efeeeffffffb7f6ffaffeefeeffffbg320/dfdf6ffff6ffffffefdfffff575fffff",
  "ff6ff7d47ff776ff57g10/5f7ffffffeg12/7f7f77ff5f54ffffff7ff777g12/5g10/3g14/8g17/eg15/4f",
  "5f65g12/bffffbg24/4f4f74ff0ff89f8ff83fff72bffffbffffff7ff7g14/7fffffffe6g22/e6ffffffff",
  "6ff6ff7fffffffeffeg15/efeg12/7ff7fffffffeffeeff7fe6feeg11/dfffdg13/efff57ffff5f8ff253f",
  "fffffdfffdg13/eff777fff2f3g12/9ff37g19/cffedfffffd3dff3f3bff37fbffff3g26/3ff1ffffdffff",
  "fcag14/9fcfffffffff7fe7fffff6ff0g11/1g23/cfdcff0ff0ff0ff0ffbfeag23/3ffffff2f2f41g20/cf",
  "dfffcfefffffff6f5f451g10/3g30/4ffff49f1f533fffff3faf62effff7ffffff5ffffdg14/bffbffabff",
  "1ffaf2g14/aeffffffffdffefebffaf2fffbf9ffffffdg25/6ef5ffbff1ffffff3fbbf3bffff3g15/bffff",
  "ffffaf2b7ffffbffefff76ffffffeg22/effff7ffffff6fffffffffb7g19/ef6ff7ffffffbfafffffbb76a",
  "ffff7ffffff7ff7fdfff7f7g14/effffff7f6g24/7ff7f57ff7f7g11/dg24/ef57f6efffff7f47f57fe7g3",
  "5/bg11/3f7g14/2g12/7f7fff3f7ff57fffffff9g11/ag14/57f5ff0ff0ff0ff0g11/3g11/dg12/afaafdf",
  "faaff9ffbdfffffffcfcedfff8fcfffffffdffefcffffffff8bfc9fffdd9f9bfffffecg13/cffedfaf8fcf",
  "ff8afcbfbbffag11/dff7ddg14/3f5ffff75f9ffbf3g10/dg13/dfff5fdff7f7ff77g18/d9g12/df7775ff",
  "3ff1ffffffffb37g31/3f3f7g11/7g15/2f7fffffff7f7f7g13/bfffffbfff7g21/7fffff2f7fffffff3fa",
  "f7fbg159/ddg14/eaefffabffffffceffffffffeeffffaeg11/eefffffffffbbg17/edcg14/eedc9fbffdf",
  "faafcbfaaeeg12/"]

/-- Packed bitset 19 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask19 : Nat := sunMask% [
  "g30/bfffeg29/efffffefffffffbg15/eg75/9g23/dg65/dg47/efffffffffdffeg18/efffffffffdfedff",
  "ffffffcfffffffffdg25/dfdfdfffddffdffdffffffeg37/bg25/efffffffeffffcffffeeffeffafffffff",
  "fdg29/8ff8ffbff9g18/dg29/dg19/bfffffffffdg13/dfffdg43/9g30/bfbfffffffffafbfffbg14/efff",
  "dg13/dfffcg17/df9ffbffffffdg13/dffeceffffffdg11/eg20/bg10/eadfff9fdg13/cfffdg13/cffedf",
  "bfffffffdbg10/bbg26/df9fdg30/dfffffbg10/dffffbg16/dfffffdg15/bffbfbg12/bffbfffffffdg14",
  "/dfddffdffdg132/cfffff9g17/eg20/bg17/affbffbg16/bg23/eg18/efeg14/efefffafeeffbag206/ef",
  "feg17/efeg45/effbfbfffffbffeg70/eg21/ebg17/eeg13/efeeeg345/dg37/dcfffffeffdg11/dg29/df",
  "dcg35/bg48/cfffedg12/bg40/cg51/eg49/eg41/efffeg20/dg21/dfffffdg13/dfffdg22/bfbg12/dg23",
  "/dfffdfffffffdffbfbg38/bg13/eg29/effffffeffcg37/dcff9ff9ff9ff8g29/bffffffffefcdg20/cff",
  "fffcfefffffffefdfcdbg10/bg35/dffffffbg11/eg31/bfffffffff9ffag29/efebffefefffbg34/eefdf",
  "ffffdg44/bg21/eg22/eg11/eg30/efefffffffffbfbg26/dg59/dg42/efdffeffffffffdffdg51/bg16/a",
  "g18/bffffdg20/eg17/dff8ff8ff9ff8g48/9g11/dg34/ebfffff9g29/bg10/cg18/dffffdg14/bg39/dg3",
  "4/dg12/dffffdffbffdg44/bg29/bg33/bg31/bg192/eefffbbffffffeg10/effffbg12/eeg29/dg16/edc",
  "bfbffdfffafcg18/"]

/-- Packed bitset 20 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask20 : Nat := sunMask% [
  "g33/7g44/bg32/7g52/3fffff9g23/dg65/dg47/7ff5ffffffdg20/7g17/7g14/df77g22/57d7dfffd5ff5",
  "7f5g44/bg47/bg11/dg29/9ff9ffbff9g18/dff7dffff7f7g18/dg15/dfff3g18/7f7ff77f7dfffdg37/7f",
  "3g14/bg29/5g22/dg30/7ffffdf9fffffffffddg12/5fffdfffffff5ffff5g18/7ff7g16/7fdfff9fdg13/",
  "dfffdg27/33ffdfffffff33ffffbg21/df9fdg36/bg10/dffffbg16/dfffffdg33/bffbfffffffdg14/dfd",
  "dfffffdg47/7g47/7g12/bg23/dg16/3ffffffbg20/3f3g15/3ffbffbf3g14/bg24/7g19/bg23/7ffb3g13",
  "/3g114/7g44/7f7g11/7g54/bfffffff77g22/77ffbfbfffff3ff3g68/7g24/bg10/7ffffffffbg23/bff7",
  "ffbg341/7g14/77dg16/7ffff77g10/5g21/7f7ff7ffdfd7g50/bg83/7fffff5ffdg12/bffffbffffff7ff",
  "7g23/7g80/7g35/dfffdg17/d7ffffdffffff3ffffffdfffdg22/3f3g12/dg23/dfffdffffff3dffbfbg11",
  "/3g26/7fffffffdg45/3g37/dfff1ff9ff1ff9g29/3g32/dg32/7g42/3g16/7g26/bfffffffff9ffbf7g14",
  "/bg24/bfdg32/7ffdffbff5g17/7g41/7g84/bfbfffffffffbffff7ffffff7ff7fffffff7g21/7f7g33/7f",
  "7g38/dg11/dffdg51/3g16/3g18/7g25/bg14/7ff5ff1ff1ff1ff9g11/3g33/bffbffbg12/dfffffdg25/b",
  "fffffbffbffffffdg17/dfbfffdffffbffffffffbg175/3g29/3g27/bfffffbg31/3g192/bfffffbg22/bg",
  "61/ddbfbffdfffbg20/"]

/-- Packed bitset 21 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask21 : Nat := sunMask% [
  "g21/effffffffeff7g41/7g17/eeg69/bff9ff9fffffffefffffffffdg71/dffffffffbg38/6fe7ffffffc",
  "ffeg32/5fffffffcg18/eedg18/dfffc5ff57f5g44/ag39/5g19/dg29/cff8ffbff9g45/bg18/dfffbg15/",
  "dffffbff9bffdfffdg39/bg21/7g20/af1fffag14/effedg30/7ffffdg11/ddg24/9ffbf9g18/7g19/eedf",
  "ff8fdg13/cfffdg19/7fffffff13g10/bbg26/9f9fdg47/dg21/dfffffdg33/bffbfffffffdg23/dg35/7f",
  "fffffff7ff5g26/bg15/7g19/9g29/1ffdff1ff3g27/7f7g14/e3ffbffbg16/bg23/a7g40/2fe6bfabg42/",
  "eg19/efffffffeg15/7fffffffeg17/eg25/efffeg30/7g13/7g18/eg71/bfbfffff3ff2g68/7feg21/6bg",
  "17/eeeg26/6ffag375/7feff57g10/dg29/dfd6g24/7g10/7g14/ag89/4ffcdf8ff9g18/7g26/6g38/7g26",
  "/eg29/eg42/d7ffffdg13/dfffdg22/3g14/dg34/7dff3f3g38/7ff5g10/eg15/bfcg18/6ff4g11/9g29/0",
  "ff0ff0ff0g29/7g38/efeg13/7g10/7g36/bfbff33g23/7g19/bffbfffbff9ffag32/bffffbg44/bff1g44",
  "/bfffffffffeg11/eg34/eg42/bfag21/7g25/effffff7g32/7ff7f7g42/efffff7f47f5g51/3g16/2g18/",
  "3g25/eg20/0ff0ff0ff0g38/aaffffaaff9ffbffffffffdfdeffffffeg25/bfffffdfdffffffeeg19/bf8f",
  "efffaffeg38/3fdffff7dffffbg32/dffffffff7g18/ddg20/3ff5g44/3g29/2g27/bfffffbg31/2g191/e",
  "eeffffbffffffeg10/effffag23/bbg46/aafcg18/"]

/-- Packed bitset 22 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask22 : Nat := sunMask% [
  "g33/7g41/7g35/7g17/7g34/bfffff9fffffffeg77/efdfdfffbg43/6fe7g27/7g22/77ffffffffdg25/57",
  "d7dfffc5ff57f5ffffe7g38/afffdg43/bffffffffbffdg29/cff8ffbff8g27/7g17/3ffdfffdg11/dfff3",
  "g20/3ff33f7dfffdg37/7f1fffffbbg23/bfbfffffffffbf1fffbg14/efffdg35/ddbffbffffffd9g12/5f",
  "ffceffffff1ffbf1bffff3g12/7g19/efdfff8fdg13/cfffdg27/b3ffdfffdfffbbffffbg15/dfcfff8f8f",
  "dfffffff3fb3g25/bg10/dg21/dfffffdg33/bffbffffffddg16/ddfffffdg35/3ffffffff7ff5g26/bg32",
  "/bff9g29/1ffdff1ff3g27/7f7g14/e3ffbffbg16/bg23/b7g19/ag14/e7ffffafe2bfa3ffffebeag34/eg",
  "19/eg65/7fffefffffeg34/7g13/7g18/eg65/7f6fffbfbfffff3ff27feff6g62/7g18/beefffbfffffffb",
  "g10/eag12/efefefffffffff6ffaffeg353/77dg18/eff77g10/dg21/7ffff7ffdff6ffffff7ff7f7g12/7",
  "g25/eg81/ef6ff6ff4ffcdfcffdfffff6g12/7g26/7g80/7g20/7g36/d7ffffdfffffdfffffffdfffdg22/",
  "bf3g12/dffbg20/dfffdfffffd3dffbfbfffbg34/7fffffffdfffffcg36/6ff7g38/eff0ff0ff0ff0ffbfe",
  "eg23/3g38/eg63/bfbff33fffff3fafeag32/bffbffffff9g44/bfdg32/6ffdffbff1ffffff7ffff7g32/e",
  "g21/eg65/efefffffffffbfafffffbff6g45/7g37/7g36/ef57f6efffffffcffdg51/3g16/2g44/ag14/7f",
  "f5ff0ff0ff0ff0g38/efffffebffbffbdfffffffffdfffffcfdg25/bfffdg29/dfbfdfdfffcbffbffbg34/",
  "3fdfffffdffffbg37/7g22/d9g12/df77f5ff3ff1ffffffffbbg322/ebeffffbffffffdg15/ag23/bbg36/",
  "dcbfbffdffebfcbfafeeg12/"]

/-- Packed bitset 23 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask23 : Nat := sunMask% [
  "ffffff51ffd348ffc344ffcf60fff322ffeff0ffcf4ffff701ffc336ffe322ffe3c8ffcf0fffe32affc3ff",
  "ffff4cffc780ffc3g30/80fff36fffcf08ff4955ff554cff45g18/8fffc900fff132ff6311ff4188fff904",
  "ff4f05ff6913ff5100ff5ff6ff6781ff45g12/2fffcbffffddffffff00fff12fff414fff4d55ff554dff45",
  "45ff5f45fff5ffffffcfffcdc5ff47f5ffc555ff4545ff454dff4ffffffd47ff45ffffff67fff7g18/4fff",
  "4d4fff45ffffff4ffff56fff45fffffff5ff550cff4d04ff4f44fff504ff5ffffffd14ff450fffc514ff45",
  "0cff4504ffff04ff65fffffff4ff4566ff6fa4ff55g12/0fff4f4fff4fffffff04fff52fff4588ffc9ffff",
  "ffc8ffc998ffcfccfffdaaffef88ffc988ffc989ffc998ffc9bdffd988ffcf9effe98afff9f8ffcfccffcf",
  "88ffc9g12/9fffc9efffcdffffff88fff9efffc9f8ff4951ff71ccff450fff4f48fff100ff4f80ffcb00ff",
  "4308ff5110ff4120ff6104g10/02ff41f6ff6776ff6789ff41g12/0ffff9cfffcdffffff88fff92fff414f",
  "ffffdfffdd4fff474fff4fcffff76fff6fcfffcd4fff45g10/c5fffff5ffffff4ffff5ffff45dfff454fff",
  "47cfff45g12/cfffcd4fff45g12/6fff4501ff4951ff554dff4500ff5f50fff104ffff80ffc9ffffff02ff",
  "4f30ff41ffffff0fff4f15ffffa2fff3ffffffccffcfa2ff6bg12/1fff594ffff5ffffff02fff12fff49f4",
  "ff4bf5ff51feffebf4ff4ffffffffcff4ff4ffc9f4fff1f4ff55f4ff45f4ff65f4ff4ff4fff1f6fff1f6ff",
  "61f4ff67f4ff49g16/49ffff55g11/9ffff4f30ff697fff7d39ff7924ff6f62fff92aff6fffffffa8ffe92",
  "2fffbf0ff6921ff6922ff6f74ff6d66ff6d64ff6f75ff7fb8ffeg13/afffeb6fff6dffffffaafff9g12/5f",
  "ff574fff47ffff4f4ffff74fff4fffffcfffffff6fff67ffff474ffff76fff4f6fff674fff474fff5f6fff",
  "67cfff47g12/4fff4f4fff47ffffff4ffff77fff7f00ff4955ff5508ff4b00ff4ff2fff3f0ff4fccfffd11",
  "ff5100ff4510ff438afff940ff4f04ff614fff6100ff49f4ff47c4ff65g12/8fffc9g12/13fff12fff41f1",
  "ff6df1ff71fdfff1f5ffeffbfff3f1ff6ff1ffe9fffffff1ff61f1ff61ffff71fffffff7ff63f3ff61f7ff",
  "61f5ff67f5ff61g16/69ffffedfffffff1fff1ffff61f8ffcdf1ff5ffcffc1f4ff4ff4fff5f9ff5ff0ffd9",
  "f1ff43f0ff41f2ff73f2ff63f4ff4ff7ff6ff2ff4ff0ff41f4ffc7f2ffc1g16/49g13/4fff5ffff41g144/",
  "00ffc951ff5108ff4100ff4f62fff33fff6fa0ffcd00ff4380ff4110ff4101fff100ff4f04ff6102ff410f",
  "ff6144ffcfc0ff41g12/0fff494fff65ffffff13fff1afffcbf8fff9d9g16/c8fff98affffbafffbf8fff9",
  "88fff998fff99ffff988g10/8efffb88fff9ccffffcffffdg18/cffffdffffff88fff9affff988ff5fd1ff",
  "51f8fff184ff6fe2fff381ff6f80ffc988ff4180ff4191ff4381ff4188ff4fc6ff6582ff41c0ff41ccffcf",
  "88ffc9g12/8fff6fcfff45ffffffb1fff9afffc92efffb73fff32afff32affff7ffff323ffffbbfffb67ff",
  "f722fff7ffffff22fff33fffff26fff322fff322fff3eeffffa2fff3g12/6g10/7ffffff32fff36ffff72a",
  "ffebffffffabffebffffffeaffff3fffffafffeb2affe32affe33affe32affe36effefaefff32affebffff",
  "ff6effe7g18/2fffeb7ffff7g12/2fffeb00ffcf51ff59f9ff4144ff4fc8fff3ffff4f81ffcb44ff4544ff",
  "4510ff4facffc9f8ffcf24ff7122ff4140fff14cff4784ff41g12/0fff49cfff45ffffff22ffff6fff4504",
  "ff5d55ff554cff45f4ff4f44fff52fff6f84ffed04ff4504ff45ffffff04ff4504ff4f15fff506ff4715ff",
  "5fcdffcf84ff45g12/8fffcfffff45ffffff0cfff52fff4510fff9ffffff09ff4100ff4f62fff122ff6f80",
  "ffc901ff4100ff4315ffd100ff5100ff6f04ff630aff410cff4144ff4793fff1g12/0ffff95fff57ffffff",
  "08fff16fff45g145/0fffbf9ff71faff61f0ff6ff4fff1f8ff6ff9fffbf0fff1f1ff69f2ff63f0ff69f1ff",
  "6ff5ff61fffffff0ff61f6ff67f5ff75g16/69ffff65g11/dffffff90ff4951ff5918ff4110ff4f50fff11",
  "1ff5fffffff11ff4110ff4932ff6310ff4110ff5f15ffff52ff6154ff5554ff47b2ff51g12/9fffc9dfff5",
  "5ffffff10ffff3fff41f8ffcbdfffd9f9ffc98fffcff8fffba8ffcf98ffdf88ffc9fffffffcffcdf8ffc98",
  "8ffcf8cffe9aaffc9fffffffcffcf88ffcdg16/ebg12/88fff9afffebf0ff4bf1ff5ffcff43f2ff6ffffff",
  "bf0ff4fffffcbf0ff43f0fff3f1ff43f0ff43fffffffcffebfffffff1ff53feff67f0ff43g16/4fffff47f",
  "ffffff0fff3ffff4704ff4955ff714cff6f0fff4f44fff155ff5ff4ffc91cff41f6ff639effc904ff4104f",
  "f6f05ff61fffffff4ff4145ff4794ff43g12/8fff4b4fff45ffffff06fff92fff4188ffc9d9ffd988ffc98",
  "8ffcfc8fff988ffcf99ffd98fffcd88ffcbf8fff988ffd988ffcffcffe9faffc9aaffebcdffcg19/8ffff9",
  "ffffcdffffff88fff9efffc9"]

/-- Packed bitset 24 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask24 : Nat := sunMask% [
  "ffffff51ffd308ffc344ffcf40fff322ffeff0ffcb4ffff700ffc332ffe322ffe388ffcf0fffe302ffc3ff",
  "ffff44ffc780ffc3g30/00fff36fffcf00ff4955ff554cff45g18/8fffc900fff122ff6310ff4188fff900",
  "ff4f05ff6113ff5100ff5ff6ff6781ff41g12/0fff49ffffddffffff00fff12fff414fff4d55ff554dff45",
  "45ff5f45fff5ffffffcfffcd45ff45f5ff4555ff4545ff4545ff4ffdfffd47ff45ffffff67fff7g18/4fff",
  "4d4fff45ffffff4ffff56fff45fffffff5ff550cff4504ff4f44fff504ff5ffffffd04ff450fff4514ff45",
  "04ff4504ffff04ff65fffffff4ff4566ff6f84ff55g12/0fff4d4fff4fffffff04fff52fff4588ffc9ffff",
  "ff88ffc988ffcfccfffdaaffef88ffc988ffc988ffc998ffc999ffd988ffcf8cffe98afff9f8ffcfccffcf",
  "88ffc9g12/8fffc9cfffcdffffff88fff9afffc9f0ff4951ff514cff450fff4f40fff100ff4f80ffc900ff",
  "4100ff5110ff4100ff4100g10/02ff41f6ff6766ff6781ff41g12/0ffff9cfffcdffffff88fff92fff414f",
  "fffddfffdd4fff454fff4f4ffff56fff6fcfffcd4fff45g10/45fffff5ffffff4ffff5ffff454fff454fff",
  "47cfff45g12/cfffcd4fff45g12/6fff4500ff4951ff514cff4500ff5f40fff100ffff80ffc9ffffff00ff",
  "4f10ff41ffffff0fff4f15ffff22fff3ffffffccffcfa2ff63g12/1fff594ffff5ffffff00fff12fff41f4",
  "ff49f5ff51feffebf4ff4ffffffff4ff4ff4ffc9f4fff1f4ff51f4ff41f4ff45f4ff4ff4fff1f6fff1f4ff",
  "41f4ff47f4ff41g16/49ffff55g11/9ffff4f20ff697fff7d39ff7920ff6f60fff922ff6fffffffa8ffe92",
  "2fffbf0ff6921ff6922ff6f64ff6d66ff6d64ff6f65ff7fa8ffeg13/afffeb6fff6dffffffa8fff9g12/5f",
  "ff574fff47ffff4f4ffff74fff4fffffcfffffff6fff675fff474ffff74fff4f4fff674fff474fff5f6fff",
  "67cfff47g12/4fff4f4fff47ffffff4ffff77fff5700ff4955ff5508ff4100ff4ff2fff3f0ff4fccfffd11",
  "ff5100ff4110ff4188fff900ff4f04ff610fff4100ff41f4ff47c4ff45g12/8fffc9g12/11fff12fff41f1",
  "ff69f1ff71f9fff1f5ff6ff3fff3f1ff6ff1ffe9fffffff1ff61f1ff61ffff71fffffff7ff63f3ff61f1ff",
  "61f5ff67f1ff61g16/69ffffedfffffff1fff1ffff61f8ffc9f1ff5ff8ff41f4ff4ff4fff5f1ff5ff0ffd9",
  "f0ff41f0ff41f2ff73f2ff63f4ff4ff7ff63f2ff4ff0ff41f4ff47f0ff41g16/49g13/4fff5ffff41g144/",
  "00ff4951ff5108ff4100ff4f62fff32fff6f80ffc900ff4100ff4110ff4101fff100ff4f04ff6102ff410f",
  "ff4144ff4f80ff41g12/0fff494fff45ffffff11fff1afffc9f8fff9d9g16/c8fff988ffffaafffbf8fff9",
  "88fff998fff99ffff988g10/8afff988fff9ccffffcffffdg18/cffffdffffff88fff9affff980ff5fd1ff",
  "51f8fff180ff4fe2fff380ff4f80ffc980ff4180ff4191ff4181ff4180ff4fc4ff6582ff4180ff41ccffcf",
  "88ffc9g12/8fff4fcfff45ffffff91fff1afffc922fffb73fff32afff322ffff7ffff322ffffbbfffb66ff",
  "f722fff3ffffff22fff32fffff26fff322fff322fff3eeffffa2fff3g12/6g10/7ffffff22fff36ffff72a",
  "ffebffffffaaffebffffffeaffff3bffffafffeb2affe32affe33affe32affe36effef2efff32affe3ffff",
  "ff6effe7g18/2fffeb7ffff7g12/2fffe300ff4f51ff51f8ff4144ff4f40fff1ffff4f80ffc944ff4544ff",
  "4510ff4f88ffc9f8ffcf04ff7102ff4100fff144ff4780ff41g12/0fff494fff45ffffff22fff36fff4504",
  "ff5d55ff554cff45f4ff4f44fff52fff6f84ffcd04ff4504ff45ffffff04ff4504ff4f15fff506ff4515ff",
  "5fcdffcf84ff45g12/8fffcfffff45ffffff04fff52fff4500fff9ffffff08ff4100ff4f40fff122ff6f80",
  "ffc900ff4100ff4111ff5100ff5100ff4f04ff6102ff4100ff4144ff4791ff51g12/0ffff95fff55ffffff",
  "00fff16fff45g145/0fff9f1ff71f8ff61f0ff6ff0fff1f0ff6ff1fff9f0fff1f0ff61f2ff63f0ff61f1ff",
  "6ff5ff61fffffff0ff61f4ff67f1ff71g16/69ffff65g11/5ffffff10ff4951ff5118ff4110ff4f50fff11",
  "1ff5fffffff10ff4110ff4132ff6310ff4110ff5f15ffff12ff4154ff5554ff4790ff51g12/9fffc95fff5",
  "5ffffff10ffff3fff41f8ffc9dfffd9f8ffc98fffcff8fff988ffcf88ffdf88ffc9fffffffcffcdf8ffc98",
  "8ffcf8cffe98affc9fffffffcffcf88ffc9g16/ebg12/88fff9afffebf0ff4bf1ff5ff8ff43f2ff6ffffff",
  "3f0ff4fffffcbf0ff43f0fff3f1ff43f0ff43fffffffcffebfffffff1ff53f6ff67f0ff43g16/4fffff47f",
  "ffffff0fff3ffff4304ff4955ff510cff4f0fff4f44fff115ff5ff4ffc904ff41f6ff639cffc904ff4104f",
  "f4f05ff61fffffff4ff4145ff4784ff41g12/0fff494fff45ffffff04fff12fff4188ffc9d9ffd988ffc98",
  "8ffcfc8fff988ffcf99ffd98fffc988ffc9f8fff988ffd988ffcffcffe9faffc9aaffebcdffcg19/8ffff9",
  "ffffcdffffff88fff9afffc9"]

/-- Packed bitset 25 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask25 : Nat := sunMask% [
  "g18/76fffff6fff7fffffffcg10/efffff76fffff2ffffeafffffffffbg12/6ffff7effff7g36/7ffffffd",
  "ffdfffffddg29/bfbg11/9fffff9g11/dfffbg41/bg23/9ffffff75fffdg10/5ffdg17/dffcff5ffcf75ff",
  "fffdffff7dff4fffffff7fff4ffffffff7fff7g22/7f7fff75g17/5g10/7ffffffff6ff6ff6fff7g16/6ff",
  "fffeff6g11/6fffff7ff7ffffffff6ff67f6ff6ffffff7g16/7fffffeg18/7g19/bffdfeffffdfffffffcg",
  "10/efffeffffffffdfffffcffdffffffbeefffffeffeffcffcfffffd9g17/befffeg13/effff9ffff6b7ff",
  "f7fffffff7fff7f6ffff3g11/b6fff7bg18/6g11/efff6fffff677fffe7ffff63g42/6g10/dffffff6fff7",
  "feg17/efff77g34/7fffff7fffffffefff75g18/6ffff5g18/75ffddf7g10/7bff7ffdfff9g19/3ff5ffbg",
  "10/7fff5ff5fffffbg11/dffffffff7bg16/7ffffffdg17/dfdff5g14/6ff4g14/dg11/6ffdff5fffff6ff",
  "ffffff6ff5fffffeg11/4ff67fffffdg16/7g25/7bfffbg12/7g10/bg18/ebfffffbfffffbfffffag10/6f",
  "ffff6effff7g28/b6g45/6ffffff7g36/7fff6f7fff7f7fff6f7fffff7fff77ffff77g16/7f7fff6g13/7f",
  "ffffe2ff6ff7ff7fffffffe2ff6g13/eefffff3ff7feaff6ffffffffaffffeaff6g11/6fe6ff6g56/7ffff",
  "f7ff7dg17/3g11/bfffffff3ff7ffbg17/7ff7bfbffffffff73f7ff77ffff7g17/7ffffffdg17/5g433/8f",
  "ff9g18/ecg11/efffbf8fff9f9fffffdg10/eag10/eeg45/dg12/effffbfffffff7ff7ffffffff7ffffe7f",
  "ffbffffffeg11/e3ff6ff3g10/ebff6fffffffebff6fe7ffefefffefefffeg17/7fffff77g12/effffbeeg",
  "16/eaffff7ffff7g12/7ffff7f2g11/6ffff7fffff77ffffeeffff6ffff7eeg33/7g12/6ffff7fafffbg19",
  "/eg17/afff3fffffffefffffefffffefffffffffbfeg63/bfdfffffdg17/dfffbfffffffdfffffdfffffdf",
  "ffffdg17/dg15/bg29/bfffffdg17/dffffddfdffddfffffffeffcffefffdg13/cffcffdffdffffffffeff",
  "fffcfffffdffffffffcffffffffdffcffffffdg22/edg18/71fff9g12/62ff5f66fff5ffffffecffff6fff",
  "6160ff5f75g10/73ff7f75ff7febffcffffffff5ff47fffff1g17/b7fff77g12/6ffff5g145/5fffffdff7",
  "ffffffff7ff7g14/dfffff5fff7f5ff7ff7fffff5ffffffff6ff5ff7g17/67ffff77g23/7g19/cfffbf5ff",
  "7ffffffffeffef75fff3g12/73ff61ffff6ff2g10/78ffff75ffff7effff77fff774ff67ffff73g17/bfff",
  "ff7g12/7ffff1fffffbfffffdg10/dffffffbfffffffdfffff9ffdffffffffdfffff9ffdff9ffdffdfffff",
  "fffdg36/bg23/bf7ff5bg13/6ff6ffffffbg11/bffffc7f7g11/7ffdg12/bg13/eff67g22/7fffff67g17/",
  "766ffebfffffdffffff6ffffff6fff1g13/effcdfffffffeg10/66ffef77fffbfffffff7ffff7ffff7ffff",
  "f3g17/b6fffeg19/e8ffe9fdfffdg12/effff9g12/efffedf9fffff8fffff8g17/affefeeffefedg27/bff",
  "ffedg18/"]

/-- Packed bitset 26 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask26 : Nat := sunMask% [
  "g19/7fffffeg64/efffffeg41/7ffffffdg41/bg29/dg119/5g16/7dg10/7g41/7g42/7fffffeg41/6g17/",
  "6fffffeg76/eg12/eg10/eg18/cg17/efffffeg28/eg47/7g17/7g263/7g47/7g96/7g29/6g23/7g17/eg1",
  "00/eg18/ag16/eeg34/eg89/7fffff7fffff7g41/7g24/3fffff7g35/bg23/bg653/cg35/efffff8fffff9",
  "g17/ag124/eg35/efffffefffffeg47/eeg16/ebg29/3g23/7ffffefffffefffffeeg53/ag23/eg17/eg23",
  "/eg245/eg17/cfffffdg17/cg77/3g17/7g29/3g17/bg239/7g23/5fffff7g101/7g16/7dg41/8fffffdff",
  "ff7ffffff7fffffeg46/7g48/9g23/bg77/7g17/7g29/7g41/eg77/eg17/eg23/6fffff7g70/e9g22/eg24",
  "/dg34/eeg58/"]

/-- Packed bitset 27 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask27 : Nat := sunMask% [
  "g18/76fffff6g28/7ffffff6fffffbg22/efffffeg41/7ffffffdg41/bg11/9fffff9g125/dg10/7dfffff",
  "dffff7dg10/7g41/7g48/6g29/6g11/6fffff7g11/6fffffeg71/bg17/eg10/eg12/dfffffcg17/efffffe",
  "g28/eg41/7g23/eg101/7g17/7g101/7g41/7bfffffdg23/3fffffbg10/7ffffff7g89/6g29/6fffff7fff",
  "ff6g11/7fffffeg11/eg53/bg46/ebfffffbfffffbg22/eg35/eg95/7fffff7fffff7g35/7g17/7ffffff3",
  "fffff7g11/3g23/bfffffbg11/bg23/7g635/8g23/cg11/efffff8fffff9fffffdg11/ag11/eg112/eg17/",
  "eg11/efffffefffffefffffeg47/eeg16/eag29/2g11/6g16/eeffffefffffeeg53/ag23/eg17/ag11/eff",
  "fffefffffeg227/dg11/efffffeg17/cfffffdg11/efffffcg77/3g17/3fffff7g23/3fffff7g11/bg221/",
  "dg17/7g29/7fffff7fffff7g89/dg17/dg29/eg11/cg23/eg95/9g11/dfffff9fffff9g77/7g17/eg29/7g",
  "11/7g29/eg53/7g23/6g17/eg11/eg11/6fffff7g11/7g59/9fffffdg41/9fffff9fffff9g82/"]

/-- Packed bitset 28 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask28 : Nat := sunMask% [
  "g12/6ffff7f6fffff2fff3eafffff2ffffefffff63ffff76fffff2ffffeaffff7ffff3g12/efffffeffff7",
  "g36/7ffffff9ffd9ffffdg29/d9f8fffdf6ffeff1ffe9f9fffff5g17/8ffffffffefffffc5g16/ebg22/d1",
  "5fffff55ffdf4fff5ff5ff5ff5g10/efffcdcdffcfffffffddffedf5ff4f4dffcfffffff6fff67ffffffeg",
  "23/4fff5d5fff55g12/7fff7g12/78fffedfffffff6fffd8efffffffffd9ffffd0fffefb6ff6dfeffff06f",
  "fffffff77fffffffeffedefffefaffff5g16/7fffff6g13/2fff65g12/eeffeff9ffcffcffffaaffffb8ff",
  "cff8ffcf8fffcffffffffdffff98ffdfbffffbcafffbfcffcfffffcf9ffffbg18/efffeg13/efffcbfbff7",
  "bfbfffbfeff67ffff7ffafff3eeffffb3fffbeeffef2aff7ffffffff2ff6g13/22ff63feffefffffefffff",
  "63g12/effffbg18/3fff637g11/6fff77ffff7g13/effffdcg29/7ffff7ffff77dfffffdfffffcfff7g13/",
  "dffffd5fff75g16/7555ffdddfffdf5dff5ff3fffffdfff5dfffffbfffd9ffffff93ff5fbbfff9ffffff1f",
  "ffdf3fffffb3fff3ffffffdfffffbfff7bg12/5fff5dg18/3ffffbffff5bf5ff53feffeff4ff4g14/5ffc9",
  "fffffff6ff7ff4ff6df4ff6fffffcffffff7f6fff1g10/efffff4bg16/59g22/4f3bff7g14/eff6fffffff",
  "ag11/aaffefaafffffaff6ffbff6fffffff7fff7f6eff6feeffeg25/afffef6fff6g25/5ffff75fffc7fff",
  "f4ffffff7g10/efffffff7fff6fffff6g13/7fffff5fff47dfffdfffffefdfff77g12/5fff4fdfff47g12/",
  "7fff7f91ff5bf7ff770cff4ff0ff4ffffffffbffffecfffd99ffdd00ff4f9ffffbfaffff42ffcg13/c8ffc",
  "9ffffefcffff5g12/9fffc9g18/2fff61f5fffdf1fff3fdfff5fdffeffbfff3fffffff5ffedfffffff1ffe",
  "ff9ffe9g17/3f3ffe1ffffe9ffffeffffff9g16/edffffedg16/e1fbfffff3fffffffff7g11/7fbfffff3f",
  "ffbfbfffff3fffff3fffff3fffff7g11/3fffffbfffbg11/bg41/bg145/5ffd9ddff570cff4ff4ff4ff7ff",
  "f3bfffffbfffffbeg10/9ffff9fdfffff4ffff3fff7386fff18fffedcfffcfcfff41g12/1ffff96fff67g1",
  "2/afffcbfdfff9g19/cfff9cefffffefffbfcfffdeeffffddfffdffffffccg10/eefffbffffffcfffffcff",
  "ffdg18/cffffdg12/effffbg10/77fffff7g12/efffffefffefffffffefff6fffff7fffff6fefffeffffff",
  "7efff67efffffefffefefffeg13/efff6fffff67g12/efffefbffffbf7fff7fffffffbfffffffff3bbg17/",
  "3g11/3ffffbfffffbffff3b3fff3fbg10/bg28/7g19/bfffbg19/eg17/afffffbfffffefffffafffffefff",
  "ffffff3fafffbg35/bfffff7g162/1ffffdddg11/4fffff4fffdafffffbfffffacfffdf6g11/effff15g10",
  "/07fff79dffffcfffffag17/8g23/6ffff591fff9ffffff0dff47f1ffcff3fff9ffffffb1ffd989ffed01f",
  "f4f15fff9ffffff45ffef3fff730bff4f8dffffffffcfbffff3g12/2ffff95fff57g12/6fff65g145/dfff",
  "ffdff77ffffeff7ff7ffdfffdfffffffdg11/7ff6ff7ff6ff7ff7ff5ffeg17/efffffefffff75g17/dffff",
  "f5g19/bfffbd9fffbdcffedf8ffeff8fff9fbg10/dbffffdfffeffeffefffffffd8g10/deffeddcfffddff",
  "feffffff9g12/dfffedg22/e9f9ffdfdffffffdffddffffdffbffffbbffffb9ffff99fffdfffffffdfffdf",
  "9ffdf99ffdfbg10/dg12/bg48/1ff5bf1ffdffcffdffaff7ffffffbfaffffffffdbfcffdff1ffffffff7bf",
  "5ff5g12/bg40/5g23/77f7fffff5ff77ccff6fffff4ffffff5dffffffcffcddcffcdffffffdeffedfcffef",
  "c4ffeg14/cffcfdfffffffffc7g18/cfff45g18/99fffdd9ffff8cffedfeffeffffff9fbg14/ef99fffff9",
  "fffff8g20/efaaffebcg33/edg16/e9"]

/-- Packed bitset 29 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask29 : Nat := sunMask% [
  "g19/6fffff6g22/ebfffff6fffff6fffffbffff7g17/efffffeg41/7ffffffdg41/bg11/9fffff9g82/7ff",
  "fff75g17/5g17/dg11/dfffffdffff7dg10/7g35/7fffff7g48/6g29/6g11/6g17/eg77/bfffffcg11/dg1",
  "0/eg12/dfffff8g17/eg34/eg161/7fffff7g95/eg23/7g42/bfffffdg23/bfffffbg23/bg83/6g29/6fff",
  "ff7fffff6g17/6g65/bg40/efffffebfffffbfffffbg22/eg29/efffffeg95/7fffff7g59/7ffffff3ffff",
  "f7g11/3g23/bfffffbg11/bfffffbg77/7g47/3fffffbg377/dfffffdg35/eg17/dfffffcffff7g41/7fff",
  "ff7g24/dg23/cg11/efffffcg11/dg11/eg11/eg100/eg41/efffffefffffefffffeg17/eg48/bg29/3g11",
  "/7g107/eg17/ag11/efffffefffffeg11/ag215/dg11/efffffcg16/ecg17/efffffdg10/eg11/efffffeg",
  "17/eg30/bg17/3fffff7g16/efffffe7fffff7g11/7g10/ebffffeg35/7g17/7g150/dg17/7g29/7fffff7",
  "fffff7g101/efffffdg29/eg11/cg11/eg101/dfffff9g11/dfffff9fffff9g77/7fffff7g11/eg23/efff",
  "ff7g11/7g83/7g35/efffffeg11/eg11/6g77/9fffff9g41/9fffff9fffffbg82/"]

/-- Packed bitset 30 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask30 : Nat := sunMask% [
  "g12/7ffffffefffff7ffffeg17/effffff6fffff6g28/efffffeg41/7ffffff9fff9g37/9g11/9fffff9ff",
  "fff7g26/efffffe5g41/15fffff5fffffdfffdff5ff5ff5g14/efcdffcffffffffdfffffdffcf5dffdffff",
  "fff6fff67ffffffeg27/7f5fff75g43/6g29/6fffffefffff6fffffffff7fffffffefffdg11/7g41/5g19/",
  "bfffffdffffbbfffffbffdff9ffdf9fffdffffffffdffff99ffdfbfffffdg17/dg45/dfffff7g24/3eg11/",
  "efffeg17/eg13/bfff63ffffefffffefffff63g12/effffbg18/3fff6b7g11/7fffffffff7g19/cg39/7fd",
  "fffffdfffffcfff7g19/7fff7g17/7fddfffddfffdfddfffffbfffffdfffdg18/9bffdffbg10/9fffdfbg1",
  "0/bffffffdfffffbffffbg36/bffffbg10/57fffffff6ff6g14/dffdffffffff6fffff6fffff4ffffffffc",
  "ffffffffefff3g10/efffff4bg16/7bg22/4f3bff7g14/eff6fffffffbg17/abfffffbfffffbg10/7fff7f",
  "ffffffefffeg25/afffefefff6g25/5ffff7dfffdfffff4ffffff7g42/7fffff5fff57g10/efdfff77g16/",
  "6fffffeg13/7fff7ff3ff7fffff77bfff7ff3ff7g20/bffffb3ff7ffffffffbfffff3g46/bg23/bfff77f5",
  "fffffdfffffdfffffdffeg14/dg11/1ffeff9g21/3fffff1ffffe9ffffeffffff9g22/edg16/e3g295/dff",
  "df1dff5ffffffff7fff3bg11/beg17/dfffff4ffff3fff7f9efff19fffeddfffcfffffe1g12/bffffb7fff",
  "7g17/cbfdfff9g19/cfff9cg12/dffffeefffffdg10/dcg10/eefffbffffffdg10/dg18/dffffdg17/bg14",
  "4/bffffbg23/7bg35/bfffffbffffbbffff3g12/bg28/7g43/eg29/efffffefffffefffffffff3g210/5ff",
  "ffdddg11/4fffff4fffdbg12/cfffff6g11/effff15g10/1fffff9dg10/bg17/bg30/3fff9ffffff5fff5f",
  "f3ffcff7fff9fffffffbffdf8fffefc7ff4ff7g22/2bff4f8g11/bffff3g17/bdg17/7fff65g163/7ff7g1",
  "4/dg11/7ff6ff7fffff7ff7fffffeg17/efffffefffff77g23/7g24/dfffffdfffffffffeffffffdg12/df",
  "ffffffffeg30/ddffffddfffeffffffdg16/eg23/edffffdfdffffffdffdfffffdfffffffbbfffff9ffff9",
  "9g17/9ffdf99ffdfbg10/dg12/bg48/7ff7g17/7ffffffbfbg11/efffff3g11/7ff7g12/bg64/77f7fffff",
  "fff7ffdff7fffff6ffffff5fffffffdffeffeffeffffffffeg11/cffeg14/cffeg12/7g22/6g19/99fffdd",
  "dffffddg15/dfbg16/99fffff9fffffbg28/dg34/dg17/d"]

/-- Packed bitset 31 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask31 : Nat := sunMask% [
  "ffffffca8fcf44c44ff8a44f62af6f20f47ff98ccfffffff8f864f44c4cfffffff40844f4fc46fffffff8c",
  "fdff2084cf22af6f848fff80c44g10/66f81a44fffffff05844ffbfb7341004f00004ff000404f8f4cffff",
  "fff988ca01104fffffff00004fffffff9f11530f0060ffffff8c8ff82222e2041045511ff1f24240808440",
  "affafa800140ffffff0f004077ff77444f46ccccdff44f46ccccff64f4fffdccce44544fffffffcccccfff",
  "ffff445f444f44644f4466ffffff4454c5444c45454ff4444454dc44444f4644464644ffffff67666633fb",
  "f7c888fa8888fff0f0f87284fc44f4fff988fa1191ff8082ff8080f8ffffff008ff00ff0f00880f0cecdfc",
  "0080f822a3f301fff00fc4f0f2ccf08f8af811b9f1ffffff05d0f033ff73c0004ffffffff4464644f14600",
  "f05ffb88ce10104f8f1f4g13/0800420f01e24c4447ffffff00f0e200006b2f2ff20040f2ffffff2f22e22",
  "000f2ffffff05004233fb7fe8a8fa9539fff208f0f0884428f94ff988ca00184f80084f00084fffffff4f4",
  "c444f4c64080840aeebfa0008c0f32f63800ff0444a40c00c401f9b51a10841ffffff15084233fb7342004",
  "2223feff6c444428044a2f2cfffccce8f10cff7644f02004fffffff4200480f00600a02409e89e846c4e40",
  "21049131ff14f44408284400f8240024140ffffff170060bbfbfbcfc8ca99d9fff8c8cfffffffccfcfffbc",
  "8ca98d8cf88c8cf88c8c8ffffff8fc8c89fcce88fcaca8cc9e88cc9c888c8c988cff8d9f9ddccccf8fffff",
  "f99d9dfffffffafebeaffffff64106324126ff4106175f175fffffffd99fb24ff6fa4106f64106dffffff6",
  "4546fffffff2c1063ffdde92450e12410612c1ff1acd8e9f41d612f12f124506fffffff25106533fb7363a",
  "26222a27fffffffe2a2e622fa6ffffaea26b26faabaeff2a6eaffffff2fa2627fa6622aa266aeabea22e6e",
  "22aa3632faffe22e2f2a2a66aafa262feaaeafffffffff26233fff7ca8cfe8a8ceff3146442846602f46ff",
  "b8cef02146fa226ff02846cffffff0204640f046f0a04649e8dec020cf4820465020ff406446492f464ff4",
  "664020465ffffff07056cf3fbf3e400f22222fff202f04080f5f0ffffffc8fa00f0ffa0f0ff0100f8fffff",
  "f0000f0g12/cccdfc0010f00400ff191ff10040f89115f10f12f00000f0ffffff4f20f137fbf3c888ca002",
  "8fff008c2ffffff22f2ffffffff0110cf8020cf0821c9ffffff2222e22f22e20800f0fec9e800f2c04444c",
  "5400ff000c0c0ffffff0f02c088c8daffffff1500c0f3fbf3f200fff000ffff40f0f080f4f0fcfff98cfaf",
  "89afff020fff110f8fffffff000f0ff08f0f804fffeabfaf444f4f000f1f00ff0f040f0f8fcf8fffffff26",
  "2f2fffffff722f2g144/3ffbf3c8c8ca08404fffffff40c05600f04ffbeaea12504f80404f8840c9ffffff",
  "6444fc0f4068f840f08ecfe840f0c2024f41104ff1004240885cf00f525055d151ffffff25404077fb7766",
  "0442f62f6ffcf04054a0f4cffccfffaaeffd99dfd4004f44004cffffff4400f4ffffff6e2262cccdec4400",
  "c0440041440ff0c44f40f40440cffac8c42f40fffffff7226277ff7766f667fffffffefeff66f66766f66f",
  "fffeef76ff6fe6f66f66f76fffffff6ef6676ff6676efe67eeffff66f6e7eefeef66fff766f677e6f6676f",
  "f67fe6f667ffffff67f6ef37fb735331539fb9dffb315553b35513f9ffffffff533f5ff3395f933f5fffff",
  "ffff31711ff1791b39519fb9ff1f31d133315113fff11371519335515f3351133151ffffff17395133fbf3",
  "c88ccecceccfffffff44a0c444f4cff988caffffffc8a8cf0808c9ffffff4444f48f01e00800d0cc89f888",
  "f8ca1113f1008ff0caf8c88004c00f02c00020c0ffffff0520c0ffffff62f262f2226ff33777g13/baaea6",
  "2326fe2226f62226effffffeabafa7fa2626a226feeabfa6222ef6a226be22ffa62f262e226626f226f722",
  "362ffffff67626277fff75102c23f22fff00fc250f0c410f0cff988cb1f10cff2f2ef1111d9ffffff1155d",
  "9fffffff808cfbc8de81200d01000cf100ff05644cd908cf01f02cf3500c0ffffff1500c0fbfbf7c004468",
  "f014ff00044f488448ff05ff988ce8fb8cfd0004f91115dffffffc44445ffffffa8114f8c89ec8008c4820",
  "045888ff4cfcccdffffff9f8acda00244ffffff8f004433fbf34000f2fffffff111f14080f408f0fff9c8f",
  "a0010ff8010ff4000f8ffffff3337f3g18/8040f02623f3000ff00042f0c4f4f60f02f00000f8fffffff5f",
  "0f0fffffff2226af0004ff20850ff88ccf0f06ff988dbf4544ff22f6ff4c44cfffffff10048fffffffc004",
  "0feabeafff2c0f44445f0fff8f04040f00440ff02c0f11041fffffff5204cbffb735fc8e21fc84fffc8405",
  "fe8441ff84fffffff1fd8ffffc84f1fcc68g18/1fd848dfcfec1ff8c01fca511fcfff1fc840bfcccf1fcb4",
  "01fd951ffffff5fc8c0bbfb77f90066c9004ff90244fdc4468df14ff99dff8910ff99ffff8f824cffffff8",
  "90f548f0064c90044ffffff8940cca90045890ff4995155f904448f8ffc890845g12/33fb7f600f422000f",
  "ff2226261f06420f04fff88ca34104fa00c4f31f179g12/2f00602b0041acc9e82000c03003416e7ff6285",
  "0c0a00440ffffff200040ffffff254f40f7ff77cfccee44cceff44c644fcc64fffffffdfdee445c6ffffff",
  "fccccecffffff4c4c64ffffff4e4c6fcccdee444ce4ff4c65c4ffffc44c64f44cf4ff4e64f44c64ffffffc",
  "dccecfbfb77c820c2080f5ffa22626c80f408f04fffffff08104f88016f88f0f8ffffff0800400f026a080",
  "04feeefee8880c04c4f4f4f4ff4084040ffffff8f0240888cc8ffffff8d0140"]

/-- Packed bitset 32 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask32 : Nat := sunMask% [
  "ffffffc88ccf44c44ff0844f62a66f00f44ff98ccfffffff8f844f44c44fffffff00844f4fc46fffffff8c",
  "fdef0084cf22a66f008fff00c44g10/64f00844fffffff05844f33fb7340004f00004ff000404f8f44ffff",
  "fff988ca00104fffffff00004fffffff1f11510f0060ffffff8c89e82222e2000041111ff1f04040800440",
  "afaaea000040ffffff05004077ff77444f46cccccff44f44cccccf44f4fffdccce44544fffffffcccccfff",
  "ffff444f444f44644c4444ffffff4444c4444445444ff4444444c444444f4644444444ffffff67666633fb",
  "f3c888fa8888fff0f0f04080f444f4fff988fa1191ff8080ff0080f8ffffff008ff00ff0f00880f0cccdfc",
  "0080f022a2f300fff00fc0f0f084f08f8af81191f1ffffff0580f033fb7340004ffffffff4444640f04600",
  "f04ff988ca00104f8f0f4g13/0000420f00624c4446ffffff00f0c20000430f0ff20040f2ffffff2f22620",
  "000f2ffffff05004233fb7fc888ca11195ff008f0f0884400f84ff988ca00184f80084f00084fffffff4f4",
  "c444f4c64080840aeabea0008c0f22a63000ff0004840800c401f1b51000840ffffff05084033fb7342004",
  "2222f6ff6444442804402f04fffccce0f104fc6444f02004fffffff0200400f00600a00408e89e84644c40",
  "20041131ff10f40408204400f0240020040ffffff070040bbfbfbcfc8ca99d9dff8c8cfffffffccfcfff9c",
  "8ca88d8cf88c8cf88c8c8ffffff8fc8c88fc8e88fc8c88cc9e888c8c888c8c988cff899d9d988ccf8fffff",
  "f99d9dfffffffafeaeaffffff64106324106ff41061759175fffffffd99fb24ff6fa4106f241069ffffff6",
  "4546fffffff2c1061ac99e92410e1241061241ff1acd8e9a414612f12f124106fffffff25106133fb7362a",
  "26222a26fffffff62a26622f26ffbaaea22b26faaaaeff2a26affffff2fa2622fa2622aa262aeabea22a2e",
  "222a2632faff222e2f2a2a6622fa262aaaaeafffffff7a26233ff77ca8cee8a8ceff2046442846402f46ff",
  "b8cee02146fa226ff02046cffffff0204640f046f0a04648e8dec0204e4020465020ff402446482f464ff0",
  "664020464ffffff07046433fbf34000f22222fff000f04080f4f0fffff988fa00f0ff80f0ff0000f8fffff",
  "f0000f0g12/cccdfc0000f00000ff111ff10040f09115f10f02f00000f0ffffff0500f033fbf3c888ca000",
  "0cff000c0ffffff22f2efffffff0010cf8000cf0000c8ffffff2222e22f22e20800f0fc89e800f0c04444c",
  "5000ff00040c0ffffff0f02c08888c8ffffff0500c0f3fbf3f000fff000ffff00f0f080f4f0f0fff988faf",
  "898fff000fff000f8fffffff000f0ff00f0f800fffeabfaf444f4f000f1f00ff0f040f0f8fcf8fffffff22",
  "2f2fffffff722f2g144/33fb73c8c8ca00404fffffff40c04400f04ffbeaea00504f80404f004048ffffff",
  "4444f40f4060f840f08cc9e800f0c0004f41004ff00040408044f00f4240115151ffffff05404077fb7344",
  "0042662f6ff4f0404480f4ccf8cfffaaeadd99dfc4004f440048ffffff4400f0ffffff6e2262cccdec4400",
  "c0440041440ff0444f40c40440cffac8440f40ffffff67226277ff7766f667fffffffefeef66f66766f66f",
  "fffeef66f66fe6f66f66f66fffffff66f6676ff6676ef667eeffef66f6e7eefeef66fff766f667e6f6676f",
  "f66766f667ffffff67f66733fb735331539bb9dff3315153b15513f1ffffffff133f5f93315f133f5fffff",
  "fff331511f31711b31519fb9ff1331d1133151133ff11371519335511f3351133151ffffff17315133fbf3",
  "c888cacccccfffffff4080c444f4cff988caffffff8888cf0000c8ffffff4444f40f00e00800c08c89e888",
  "f8c81111d1000ff088c8c88004c00f02c00000c0ffffff0500c0ffffff62f26262226ff33373g13/baaea6",
  "2326fe2226f62226affffffeaaaea6f22626a226feeabea6222ef622263622ff2626262e226626f226f622",
  "262ffffff67226277fff75000c23f22eff00fc050f0c410f0cff988ca1f10cfb2f2ef1111d9ffffff1111d",
  "1fffffff800cf9c89e81000c01000cf100ff05444c49004f01f02cf1000c0ffffff1500c0b3fb77c000468",
  "f004ff00044c080448ff04ff988ce8f98cf80004f91115dffffffc44444ffffff88004f8c89ec8000c4800",
  "045800ff4ccccccffffff8f8acc800044ffffff85004433fbf34000f2fffffff111f14080f400f0fff988f",
  "a0010ff8000ff0000f8ffffff3333f3g18/0000f02222f3000ff00040f0c4f4f40f02f00000f0fffffff5f",
  "0f0fffffff22262f0004ff00040ff88ccf0f04ff988caf4544ff22f6ff4444cfffffff00040fffffff8004",
  "0feabeafff0c0f44445f0fff0f04040f00440ff0240f00040fffffff500403ffb735fc8421fc84fffc8405",
  "fc8441ff84fffffff1fd8ff9fc84f1fc848g18/1fc840dfcdec1fc8c01fc8411fcfff1fc8409fcc4f1fca4",
  "01fd951ffffff1fc840bbfb77c9004689004ff90044cdc44489f04ff999df8910ff99ffff89004cffffff8",
  "90f448f0064890044ffffff8900c4890045890ff4995155f904448f8afc890044g12/33fb7f600f422000f",
  "ff2226260f04420f04ff988ca20104fa0004f31f159g12/2f0060280040ac89e82000c0200041666ff6204",
  "040a00440ffffff200040ffffff250f4077ff77ccccee444c6ff44c644fcc64fffffffdccee445c6ffffff",
  "fccccecffffff444c64ffffff4c4c6fcccdec444ce4ff4c6544ffff444c64c44cf4ff4e64f44c64ffffffc",
  "dccec3bfb73480042080f4ffa22624880f408f04fffffff08104f88004f08f0f8ffffff0800400f0060080",
  "04feeefee0800c04c4f4f4c4ff4084040ffffff0f02408888c8ffffff0d0040"]

/-- Packed bitset 33 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask33 : Nat := sunMask% [
  "ffffffca8fcf44c44ff0a44f62af6f20f47ff98ccfffffff8f864f44c44fffffff40844f4fc46fffffff8c",
  "fdff2084cf22af6f048fff00c44g10/66f01a44fffffff05844ff3fb7341004f00004ff000404f8f44ffff",
  "fff988ca01104fffffff00004fffffff1f11530f0060ffffff8c8ff82222e2041045511ff1f24240800440",
  "affafa000140ffffff0f004077ff77444f46ccccdff44f46ccccff64f4fffdccce44544fffffffcccccfff",
  "ffff445f444f44644f4466ffffff4454c5444445454ff4444454d444444f4644464644ffffff67666633fb",
  "f7c888fa8888fff0f0f07284f444f4fff988fa1191ff8082ff0080f8ffffff008ff00ff0f00880f0cecdfc",
  "0080f022a3f301fff00fc4f0f2c4f08f8af811b1f1ffffff05d0f033ff7340004ffffffff4464644f14600",
  "f05ffb88ce10104f8f1f4g13/0000420f01624c4447ffffff00f0e20000632f2ff20040f2ffffff2f22622",
  "000f2ffffff05004233fb7fe8a8fa1539fff208f0f0884420f94ff988ca00184f80084f00084fffffff4f4",
  "c444f4c64080840aeebfa0008c0f32f63000ff0444a40c00c401f1b51210841ffffff15084233fb7342004",
  "2223f6ff6444442804422f24fffccce0f104ff7644f02004fffffff4200400f00600a02409e89e84644e40",
  "21041131ff14f44408204400f0240024140ffffff170060bbfbfbcfc8ca99d9fff8c8cfffffffccfcfffbc",
  "8ca98d8cf88c8cf88c8c8ffffff8fc8c89fcce88fcaca8cc9e88cc9c888c8c988cff8d9f9ddccccf8fffff",
  "f99d9dfffffffafebeaffffff64106324126ff4106175f175fffffffd99fb24ff6fa4106f64106dffffff6",
  "4546fffffff2c1063ffdde92450e1241061241ff1acd8e9f415612f12f124506fffffff25106533fb7363a",
  "26222a27fffffff62a26622f26ffffaea26b26faabaeff2a66affffff2fa2627fa6622aa266aeabea22e6e",
  "222a3632faff622e2f2a2a6622fa262feaaeafffffffff26233fff7ca8cfe8a8ceff3146442846602f46ff",
  "b8cef02146fa226ff02046cffffff0204640f046f0a04649e8dec0204f4020465020ff406446492f464ff4",
  "664020465ffffff07056cf3fbf36400f22222fff202f04080f5f0ffffffc8fa00f0ffa0f0ff0100f8fffff",
  "f0000f0g12/cccdfc0010f00400ff111ff10040f09115f10f12f00000f0ffffff4f20f137fbf3c888ca002",
  "0fff000c2ffffff22f2ffffffff0110cf8020cf0021c9ffffff2222e22f22e20800f0fec9e800f2c04444c",
  "5400ff00040c0ffffff0f02c088c8daffffff1500c0f3fbf3f200fff000ffff40f0f080f4f0f4fff98cfaf",
  "89afff020fff110f8fffffff000f0ff00f0f804fffeabfaf444f4f000f1f00ff0f040f0f8fcf8fffffff26",
  "2f2fffffff722f2g144/37fb73c8c8ca00404fffffff40c05600f04ffbeaea12504f80404f004049ffffff",
  "6444f40f4060f840f08ecfe840f0c2024f41104ff10042408054f00f5250555151ffffff25404077fb7766",
  "0442f62f6ff4f04054a0f4cffccfffaaeffd99dfd4004f44004cffffff4400f4ffffff6e2262cccdec4400",
  "c0440041440ff0444f40f40440cffac8442f40fffffff7226277ff7766f667fffffffefeff66f66766f66f",
  "fffeef76ff6fe6f66f66f76fffffff66f6676ff6676ef667eeffff66f6e7eefeef66fff766f677e6f6676f",
  "f67f66f667ffffff67f66f37fb735331539fb9dff3315553b35513f1ffffffff533f5ff3315f133f5fffff",
  "ffff31711ff1711b31519fb9ff1731d133315113fff11371519335515f3351133151ffffff17315133fbf3",
  "c88ccecceccfffffff44a0c444f4cff988caffffffc8a8cf0000c9ffffff4444f40f01e00800d0cc89f888",
  "f8ca1113f1000ff0caf8c88004c00f02c00020c0ffffff0520c0ffffff62f262f2226ff33777g13/baaea6",
  "2326fe2226f62226effffffeabafa7f22626a226feeabfa6222ef622263622ff262f262e226626f226f722",
  "362ffffff67626277fff75102c23f22fff00fc250f0c410f0cff988cb1f10cff2f2ef1111d9ffffff1155d",
  "1fffffff800cfbc8de81200d01000cf100ff05644c59004f01f02cf3500c0ffffff1500c0f3fb77c004468",
  "f014ff00044f480448ff05ff988ce8fb8cfd0004f91115dffffffc44445ffffffa8114f8c89ec8000c4820",
  "045800ff4cfcccdffffff9f8acda00244ffffff8f004433fbf34000f2fffffff111f14080f400f0fff9c8f",
  "a0010ff8010ff4000f8ffffff3337f3g18/0040f02623f3000ff00042f0c4f4f60f02f00000f8fffffff5f",
  "0f0fffffff22262f0004ff20050ff88ccf0f06ff988dbf4544ff22f6ff4444cfffffff10040fffffffc004",
  "0feabeafff2c0f44445f0fff0f04040f00440ff0240f11041fffffff5204c3ffb735fc8621fc84fffc8405",
  "fe8441ff84fffffff1fd8ffffc84f1fcc68g18/1fd840dfcfec1ff8c01fca511fcfff1fc840bfcccf1fcb4",
  "01fd951ffffff5fc840bbfb77f90066c9004ff90244fdc4468df14ff99dff8910ff99ffff8f024cffffff8",
  "90f548f0064c90044ffffff8940c4a90045890ff4995155f904448f8ffc890045g12/33fb7f600f422000f",
  "ff2226261f06420f04fff88ca34104fa0044f31f179g12/2f00602b0041acc9e82000c0300341667ff6205",
  "040a00440ffffff200040ffffff254f40f7ff77cfccee444c6ff44c644fcc64fffffffdfdee445c6ffffff",
  "fccccecffffff444c64ffffff4e4c6fcccdee444ce4ff4c6544ffff444c64f44cf4ff4e64f44c64ffffffc",
  "dccecfbfb77482042080f5ffa22626c80f408f04fffffff08104f88016f08f0f8ffffff0800400f0262080",
  "04feeefee0800c04c4f4f4f4ff4084040ffffff0f0240888cc8ffffff0d0140"]

/-- Packed bitset 34 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask34 : Nat := sunMask% [
  "g12/47fffffefffff7ffffeefefffffeffffffffcff7ff5ff6g14/7ff7ffffffffcfffff6ffefff7g25/eg",
  "14/cff6fffbff73fffffff2ff6fff7f7fff8f7dfffffff9feebf99eefffffffff666g10/7ffff777ffffff",
  "ffddffdff6ee7f71ef5fddg11/a76ffffefbg15/679f7ff7fffffffcdffdff56f4ffdeeffedfeffffeecfc",
  "dfecfffffffdfeeefffffff5dffddffffff6fe667ffffff6f7ee7fffffff56fffffffffdff65dffe745g12",
  "/eff66g13/88fffff0fefff6e6ffccfeffff8afb999bffa2a3ff9faff9ffffff11fff97ff3fbffffffcfcf",
  "ff5fdffdf3a3f3d5fffdffffffffcef19f9af9g12/8dd2f1bbfffbg13/dffdffdfbffbbfbfffb9bdff99fd",
  "f9f9fdg13/99fbdbbfbffbdfdfdfffffffdfffffffdg21/bfbffbg13/d9bdb3bfb7ffffffff5fffffafaff",
  "f0ca55ecfffffdcecfccdecf885bdg19/7f7f7f5e4e4dffefffef4ec5f36ff3g12/cf4e419fdbd9g12/9df",
  "a4b77ff7fffffff66fffff6ee5ff6cf5fffffffffdfdfcffedfffffff5f667ffffffff6f7dffff7fffe667",
  "fffffff4fceffff56ffdf5fffffffffdfd75f7fc65g15/d67fbbfffbffffffddfffffbg11/dffffffdfdbb",
  "bffff99dfdf9ffff9ffffff9fffd9bffffbffffffbffffbdfdfddfbdff9dddffdffffffdfdffdg18/bffff",
  "bg12/aeffeff47f6g14/ddffbffffffae336f7f3f6dffffff74f6efffffff2e9e63ffffeb6f5ee5f712f37",
  "f5ffdffffffff9f79bf1af1g12/ad92653bfb73ffffff2aff7ffffffffaeaf7aafbfffffafbffffffaabbf",
  "fffa6fbg12/7fb77f2ba667efefef7ffff7ffffff7feg11/a6ebbfaa6g16/2fbg12/8effeff7fe6ff68677",
  "8efefffffeffcedfefa627ff3ff66dfffffff6f6f53fb7ff4e5f65dfcffd4f6ef5f7f7f5564ffdffffffdf",
  "fe65ff4ff5g12/9f976ff3fbf3ffffff22fffff26g10/8ffffffcafb88fbffa0f3ff9faafbffffff10f2f1",
  "g12/ddcffdfffffff782ff5d5ffdffffff9f17f11ff2g14/cfb2f1f7fff7fffffff0fffff8eaeffffffffa",
  "fag15/22fefff23e9g14/33ffff26f1ffffe9fffee5f746f5fcfffdg14/82e9g13/d93e1f3g11/6ffffff6",
  "efff2e6f7fffffffbaefbfbbffff22fffff37g16/3ffffb27ffffaffbff6ffffbaefbf67g35/b6fbg144/3",
  "ffffbffffff08ff4ffffffff1d357dcfffffbfbffbafbffcccfef9f63e9ffffff74f7fd3f737ffac7f18fc",
  "fed5fffc7f34ff1544ffdffffff9f5ff11f535g13/addbcbg13/eg11/caffdcfffffffefeffdbfdffeafef",
  "ffafedffffffdcg10/eebfebffffffcfefcdffeffdg16/cbdfffd9g16/eb7fff77g13/efefffef677eg17/",
  "e6ff6g13/7effe77ff77f6efe67efffffeffee7fffeff7g15/67fff67g16/eefbffff3ffffff9ffffffb7f",
  "fff3b7f59bg10/dffffff33fff9f3g12/7fffff7fb9b3ff3dfbfffdf7ff5f737f1d7fffdffffffdf77f5ff",
  "f7f1g12/9fbff9g13/cffcffffffffeag22/8afcfff7feffffffff4fff7ff3ffffa5fd9fd8g10/31ff1f6c",
  "ffdffffffff8fc1ff1fd1g14/bfe7g13/3ff6ff37f7g14/baffbefffefe3afefffafeffffffffbfffb7fff",
  "7b6baf6fefaffbffffffff2ffff76fffffffffefaf63ff2f6g13/efffef7ffff7ffffff3ffffff47ffff0f",
  "3fd9ffafff99bfbffdffff2f3ffff3bf9ffffff11f7f9fffffffa4effbdffff7f6efffb22ff546ffffffff",
  "f9f9fffff4g15/ddd6f5fbfff7ffffff8fff4ff06fcff7df5dg12/8fbfefd44f4f9f7f7dffffffd4ffc5ff",
  "ffffaa1f4f8d8g10/32ff7dfcffdg12/9fffdg13/cfdf45g157/2ff6ff6ee7fff8bfdf8fbfff9aafbfffff",
  "ff3af6fffe66ffffffff1f2e9fffffffefef1ffabebfffee5f7f7f5g14/86f1ff82f1g13/db77dbffbfbff",
  "ffff9fffcfffeacfffeaffbffbffffffff9fdaffffffcfdffeedg18/bffef9dfcfeddffecdffdbf9dfcfff",
  "ffffffbfcecfffefebg12/dfdac9bbfb77fffffff9ff5fff7f5ffff777fdfbfff9bffff9bbff99ffffdff7",
  "7dffffff99ffddffbbfffb3f75ffffffdf7fddfb33ffdd7ffdffffffff3755g173/7ffffff44fffffc7fff",
  "ffcef5fffffffdg16/dffefdffffff5cfef5ffffff4f4effcddg11/4ef7ddg12/4ef5ffcef5g12/cddefdf",
  "bfbffffffff98ffdffeeeefffeafdf8faffffffff98facfb9bbff9ffag14/bfbbffffaecfffefefdffecdg",
  "26/aeedg12/9dffcd"]

/-- Packed bitset 35 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask35 : Nat := sunMask% [
  "g12/47fffffefffff7ffffeefefffffeffffffffcff7ff5ff6g14/7ff7ffffffffcfffff6ffefff7g25/6g",
  "14/cff6fffbff73fffffff2ff6fff7f7fff8f7dfffffff9feebf99eefffffffff266g10/7ffff777ffffff",
  "ffddffdff6ee7f716f5fddg11/a76ffffefbg15/67177ff7fffffffcdffdff56f4ffdeeffedfeffffeecfc",
  "dfecfffffffdfeeefffffff55ffd5ffffff6f6667ffffff6f7ee7fffffff56fffffffffdff655ff6745g12",
  "/eff667g12/88fffff0fafff6e6ffccfeffff8afb999bffa2a3ff9faff9ffffff11fff13ff3fbffffffcfc",
  "fff5fdffdf3a3f355fffdffffffffcef19f9af9g12/8dd2f1bbfffbg13/dffdffdfbffbbfbfffb9bdff99f",
  "df9f9fdg13/99fbdbbfbffbdfdfdfffffffdfffffffdg21/bfbbfbg13/d9bdb33fb7ffffffff5fffff2faf",
  "ff0ca55ecfffffdcecfccdecf805b5g19/7f7f7f5e4e45ffefff4f4ec5f36ff3g12/cf4e419fdbd9g12/9d",
  "fa4377ff7fffffff66fffff6ee5ff6cf5fffffffffdfdfcffedfffffff5f667ffffffff6f7dfff77fffe66",
  "7fffffff4fcefff756ff5f5fffffffffdfd75f7fc65g15/d67fbbfffbffffffddfffffbg11/dffffffdfdb",
  "bbffff99dfdf9ffff9ffffff9fffd9bffffbffffffbffffbdfdfddfbdff9dddffdffffffdfdffdg18/bfff",
  "fbg12/aeffeff47f6g14/d9bfbffffffa6336f7f3f6dffffff74f6efffffff2e1663ffffeb6f5ee5f712f3",
  "7f5ffdffffffff1f713f12f1g12/ad92653bfb73ffffff2aff7ffffffffaa2f7aafbfffffafbffffffaabb",
  "ffffa6fbg12/7fb77f2ba667efefef7ffff7ffffff7feg11/a66bbfa26g16/273g12/8effeff77e6ff6867",
  "78efefffffeffcedfefa627ff1ff66dfffffff6f6f53f377f0e1f65dfcffd4f6ef5f7f7f5564ffdffffff9",
  "ff665ff4ff5g12/9f976ff3fbf3ffffff22fffff26g10/8ffffffcafb88fbffa0f3ff9faafbffffff10f2f",
  "1g12/ddcffdfffffff702ff5d5ffdffffff9f17f11ff2g14/cfb2f1f7fff7fffffff0fffff8eaeffffffff",
  "afag15/22fefff23e9g14/33ffff26f1ffffe9fffee5f746f5fcfffdg14/02e1g13/d93e1f3g11/2ffffff",
  "6efff2a6f7fbfffffbaefbfbbffff22fffff37g16/3ffbfb27ffffaffbff6ffffbaefbf67g35/b6f3g144/",
  "3ffff3ffffff08ff4ffffffff1d357dcfffffbfbfbbafbffcccfef9f63e9ffffff74f7fd3f737ffa47f18f",
  "cfe95fffc7f34ff1544ffdffffff9f5ff11f535g13/addbcbg13/eg11/caffdcfffffffefeffdbfdffeafe",
  "fffafedffffffdcg10/eebfebffffffcfefcdffeffdg16/cbdfffd9g16/eb77ff77g13/efefff6f677eg17",
  "/e6ff6g13/7effe77ff77f6efe67efffff6ffee7fffeff7g15/67fff67g16/eefb7fff3ffffff9ffffffb7",
  "ffff3b7f59bg10/dffffff33fff9f3g12/7ffbff7fb9b3ff39fbfffdf7ff5f337f1d7fffdffffffdf77f5f",
  "ff7f1g12/9fbff9g13/cffcffffffffeag22/8afcfff7feffffffff4fff7ff3ffffa1fd1fd8g10/31ff1f6",
  "cffdffffffff0fc1ff1fd1g14/bfe3g13/3ff6ff37f7g14/baffbefffefe32f6fffafeffffffffbfffb7ff",
  "f7b6b2f6fefaffb7ffffffb2ffff76fffffffffef2f637f2f6g13/efff6f7ffff7ffffff3ffffff07ffff0",
  "f3f59ffafff99bfbff9ffff2f3ffff33f9ffffff11f7f9fffffffa0effbdffff7f6efff322ff546fffffff",
  "ff9f9fffff4g15/ddd6f5fbfff7ffffff8fff4ff06f4ff79f55g12/8fbfefd44f4f9f3f7dffffffd4ffc5f",
  "fffffaa1f4f8d8g10/32ff7dfcffdg12/9fffdg13/8f9f45g157/2ff6ff6ee7fff8bfdf8fbfff9aafbffff",
  "fff3af6fffe66ffffffff1f2e9fffffffef6f1ffabebfffee5f7f7f5g14/8671ff82f1g13/db37dbffbfbf",
  "fffff9fffcfffeacfffeaff9ffbffffffff9fdaffffffcfdffeedg18/9ffef9dfcfeddffecdffdbf9dfcff",
  "fffffffbfcecfbfefebg12/dfdac9bbfb77fffffff9ff5fff7f5ffff777fdfbfff9bffff9bbff99ffffdff",
  "77dffffff99ffddbfbbffdb3775ffffffdf7fddfb33ffdd7ffdffffffff3755g173/7ffffff44fffff47ff",
  "fffcef5fffffffdg16/dffefdffffff5cfef5ffffff4f4effcddg11/4ef7ddg12/4ef5ff4ef5g12/cddefd",
  "fbfbffffffff98ffdffeeeefffaafdf8faffffffff98facf99bbff9ffag14/bfbbffffaecfffefefdffecd",
  "g26/aaedg12/9dffcd"]

/-- Packed bitset 36 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask36 : Nat := sunMask% [
  "g12/6ffffffefffff7ffffeeg16/eg41/eg54/bfffbg37/9g14/eg35/effffff5g41/9g12/cfffdff5ff5f",
  "fdg14/efcdffcg11/efffffff5dffddffffff6fffe7ffffffefffeg23/7fffff65g30/abg11/6g22/ag17/",
  "77fffdfffffbg23/bg17/bg18/bffff9g25/dffffbbfffffbffdff9ffdf9fffdg13/99ffdfbffffbdfffdf",
  "ffffffdg51/db3fff7g14/efffff6fff7eeg10/eeffefaeg22/7fff7ffeffeg11/effffff3g17/bg18/bff",
  "f6b7fff7fffffff6fffffffff5g17/dfcfffdg11/7g11/dg19/eg29/7fff7g17/7ffbfffbffffffddfffff",
  "bg11/dffffffffdfffffff9bffdffffff9ffffff9fffddbg17/dg10/9g36/bffffbg12/eeffeff6ff6g14/",
  "dg10/eeff7fffff6dffffff7fffefffffff6efff3ffffffefffeffffff3g16/7bfffff7g16/e53bff7g20/",
  "afff7bbg16/abg22/7fff7fffffffefffeg29/efffff6g31/dfffefffff6g19/dfffeg11/6g13/7fffff5g",
  "39/6g19/dfff7ff3fffbffffff3ffffff3g22/bbfffff3fffffffffbffffff77fff5g17/dg24/bffffbg23",
  "/5f7g11/dfffff9ffeffffffffbg17/3ffefffffebg23/3ffffebffffeffffff7g22/eg18/3g300/08ff4g",
  "14/efffffbffffbag15/bffffff74fffd3fff7ffafff58fffeddfffcffffff1g12/bffffbg18/bfffcbg13",
  "/eg11/cfffdcg12/dfffffefffffffffdfffffffcg10/effffbffffffdg10/dg18/dffffdg162/bffffbg2",
  "3/7bg47/bffff3g17/3g23/7g17/bg16/effffffffeg23/affefffffeffffffffeg11/eg38/ebfffff7g16",
  "/e7g144/7g18/cfffff0fffd9g18/2g16/31fff9fffffffbffffbdg28/bg23/dffffdg12/8fff5ff0ffcff",
  "7g16/afffefdcffcg14/4ffefffffffeaffeffdg52/dfff6g161/eg12/dfdfffffdg14/6fffff6ffffffff",
  "5fffdg16/efffffeffffff5g23/5g30/dfffffffffeg19/dfffffffffefffffeg24/ddffffddfffeffffff",
  "dg16/eg19/dfffedfbg11/9ffdfffffdffffffffdfffff9fffff9g15/dffffffd9ffddg11/dg217/cg15/5",
  "fffffffdg21/dfffffffcfff5g13/dg15/7g41/dfbg10/98fffffeffeffffffdf8g11/8ffcfb9g38/efdff",
  "fdg29/edg16/cd"]

/-- Packed bitset 37 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask37 : Nat := sunMask% [
  "g12/6g62/7g17/eg54/7bg20/8f7dg14/deeg51/1ef5g16/7ffffefbg16/79g12/cfffdfffff5g19/cffec",
  "g19/5ffffdg21/eeg19/dff65dffe765g44/eg21/ag17/5ffffdfffffbffffffffdg11/affbg14/cff9ff9",
  "ff9g17/bbffffbg21/bg16/dfdf9fdfdg13/9ffffbffbffbdfffdg15/dg21/bfbffbg14/9fdb3ffb7g16/a",
  "fffffa77g12/effecf8g33/ddfffffffffecdfffff3g12/dfff559ffbf9g16/4b7fff7g16/e5fffcf5g13/",
  "cffedg45/eeffff57g14/dfdfdfffeeg16/dffffffffbffffffdg35/9fdg15/9ffff9fffffbffffffbffff",
  "fffdfddffdff9g12/dffffdg23/bg48/af7g15/7g16/bffffffffdfffff5g17/9ffdff1ff3g14/dff5g12/",
  "2fff7fffffffffeff7g18/ag25/b77g39/a7efbfab6g41/6fffdg15/dfffefffeg27/dg13/eg21/dfff6ff",
  "fcg19/6ffffbfbg36/eg43/dg11/a2g14/bf17f1fff2g19/5g50/7feg21/7bfffffffbfffffffffeefff5f",
  "f7g20/8aebg14/9ff3g300/4fff4g49/7ff7fffff77fffffff9fdfffffffcfffdff7g12/9fdff3g22/ebg2",
  "6/affdg53/bg14/effdg16/efdffff9g16/efffff7g22/6g20/efff7g18/7g21/efffffeg19/7fff67g19/",
  "bffffbffffffdg13/b7f7g12/dg26/7fffff7ffbffffbdfbg11/bg17/77f7fff7f3g14/bffbg16/cg35/cg",
  "18/7ff7g11/9g29/8ff1ff1ff1g14/bfe7g144/7g11/7g16/dg36/7ffffdg26/6eg14/dg28/7g12/8fff5f",
  "ffffdfffdffdg12/efffffdfdg47/6ff7g40/55g170/8ffdg20/eg18/3fdg11/9g11/dfffffdg14/87f1ff",
  "8ff1g14/bffdbffbfbffffff9ffffffffaffffeag14/dfdeffffffeg25/bffff9dfdffffffeefffdbf9g12",
  "/bfceffffefebg16/e9bffb7g11/7fffff5ffff777g36/dffffdfffbg22/37g16/3775g180/4g13/cefdg3",
  "6/5ffef5ffffffdfffffdfdg11/4ef7g20/cef5g14/dffdg16/dffffeeffffafdg12/dffecfbg25/bbg46/",
  "aeedg16/cd"]

/-- Packed bitset 38 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask38 : Nat := sunMask% [
  "g12/7g135/7bg10/7g24/bg16/7g42/7g41/9g12/dfffdfffff5g17/dg25/5fffdfffffff7g35/dfff5dff",
  "ff55g30/bg29/bfffffbg10/dffffff1g71/bffffdg22/dg25/9fffdg13/9fffdfbffffbdfffdfffffffdg",
  "51/dbffff7g24/5g10/dfffffff9g29/5fff5dg17/bg12/dfff5ddfffddg12/9fffdb7g21/dg17/dg17/7g",
  "23/7fffffffdg23/dfffdf7fff5g31/dg27/dfbfffff9g17/9fffdfbg17/dg10/bg36/bffffbg59/dfffff",
  "f7g11/7ffff3g17/3g17/9g23/d3fff7bffffff3fff7g31/bg10/bg12/7fff7f7fff7g36/bg36/9g35/bg2",
  "2/7bfffffdffff7g17/7g12/dg10/7g12/dg53/bg10/bg60/7g82/9g23/1fffff9g35/dg17/9g41/bg59/b",
  "g41/bg144/3ffffbffffff1fff5g25/bg16/9ffffff7fffff3fff7ffffff19ffffddg23/9ffff97fff7g17",
  "/dbg29/dg29/dffffffdg23/dg29/dffffdg162/bffffbg23/7g47/bbg46/7g34/dg35/dg65/dbffffd7g1",
  "62/7g11/7g16/dg36/5g89/9fffdg25/bfffffdg29/bfffdf9g39/dg13/dfffdg174/dg11/bg16/7g12/bg",
  "17/bg11/7g17/dg36/9g29/bg40/9dffffddg10/bg12/bg23/dffff9g22/dg36/dffffff9fffdg246/5g29",
  "/dffffff5ffff7g29/7g23/7g30/dg16/dg12/bfffffbg41/dg34/dg17/d"]

/-- Packed bitset 39 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask39 : Nat := sunMask% [
  "g12/5g35/dff7fffff7g26/dfffff7g58/bg20/bg17/bg53/9g17/bffffffffbg30/dfffdfffff5g17/dg2",
  "5/5fffddg18/7f7ff7g21/75dfff755g60/bfffffbg17/5g23/7g29/9g23/bffffbg16/dffffbg10/dffff",
  "fbfff9fdfdg13/9fffdbffbffbdfffdfffffffdfffffffdg21/bfbffbg14/9fdf3ffb7g16/bfffffb57g10",
  "/dfffffff9g33/ddg17/3g12/dfff5d9ffbd9g15/bdb7g21/dfffdf5fffffffffdfdg15/777g11/dg19/5f",
  "ffffff57g40/dg15/dg27/dfbfffff9fdfffbg11/9fffd9fffffbffffffbfffffdfdfffffdffbg90/bf77f",
  "f7f3fffffffff7ff7ffffffffbffffbffffff7f5ff7ff57f77g13/9ffdff1ff1g14/bg15/3fff7g12/7g18",
  "/bfffffffb7fbg18/bg11/7ffff7ffffff7g13/b7fbbfbbg17/bfbg26/dg23/7g20/5ffffffdffffdfffff",
  "fdf7ff7fffff7g12/dffffdff5g17/dffffffff7g48/bffffbg39/7ff7g17/3ff7g25/7g50/3bfbg14/3ff",
  "ffffffbg11/7g26/9bfbg14/9bfbg300/1fff5g25/bfffffdfffffbffffbffffff7ff7fffff37ffffffbff",
  "ffff5ffff7g18/9ffffb9ffbdg16/bfbg29/dg90/dffffdg162/bffff7ffffffbg37/7g18/7fffff7ffbg1",
  "3/7ff7ffbg17/77fffff7f7g14/bg19/dg35/dg18/7ff7g23/3ff7g14/9ff9ff1fd1g14/bg59/bg41/bg17",
  "/bffbff3g21/7ffff7ffffff7g14/7fdffffffffdg17/7fffffffff7ff7fdg20/7fffff77g14/dg41/9fff",
  "5fffffdfffdg15/bfbfffdf5f7fbf7f7g39/7g25/dg17/dg171/bffdg27/7g11/bf9g11/9g11/7g20/97f9",
  "ff9ff9g14/bffdg12/9fffdffffbfffffbg14/bfffffffffdg25/bffff9dfffffdfffffffdbfbg12/bfdfd",
  "ffffffbg15/bd9g22/dg25/bg17/dfffddfffbg22/bg17/bfddg194/dff5g36/5ffff5ffffffdg19/5ff7g",
  "23/5g47/dg12/bfffffbfffffbg19/bg47/bffdg16/dd"]

/-- Packed bitset 40 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask40 : Nat := sunMask% [
  "g12/4ff66ffffeff6fff7g19/aff67feff6eg16/77fffffffdfffffffffeg16/66g16/eeg17/7bffffffff",
  "666ffffef9ef8f7cg10/efffbfefffffff3ff6g11/77bg30/dfdfffffeeef9f9f7fbffefaff777g25/cfce",
  "dfffff47g14/cfcg13/efeeeg11/7dff5f75fffeeeg10/e5ffffffdfcfffdf5755dfff44ff46f4ffe7e6g3",
  "6/7faffeffffffffcfffffffffafeg20/dffffffdffff8ffdg15/5fffffffdfffffcff89f9ff83ffffbg17",
  "/bg16/dfdffbg10/dfffffbfffdfdfdg18/bff9bffdfffdg39/bbfbffbbfbg12/3ffbg17/af1fffa56g10/",
  "cfaffbefcffeff3ffa6g18/dfffeccbffbffffffc8g12/cffecdffffff1ffbf1bffbf3g12/7ffb7fffffff",
  "ff7ffffffe5f4f8f5fffffffffdfdfag11/bfb3g12/7fff9b7f9ffedfffbbffffefffffffff5fdfffdfcf7",
  "f8f8fdfffffff2f637g16/bffffffffbffbfffffecg15/efefbffbefafceefafebeafffffffffeecffdffd",
  "fffeeebffbffffcfc8ffffffffcfffffffddeffff8g36/2ff6fffffef5g24/af76ff7f3g12/6g11/efbffd",
  "fffff5ff5g20/1ffdff16f1fffeg26/3ffb7fffffffefa7f6g18/afffefffb7fafffffffff76fffb77fbff",
  "feeg10/e2ffffff7fefffffe7f7ffafeabfa3ffffebeag34/67g18/efffefefffff6fff7g11/67ff7f7g15",
  "/7ff7ffffff7fffffff7f67ffff77ff7fffeg22/7g17/5g14/cfffag11/2fb6fag24/dfdg15/dfdfffdf4e",
  "ff9f1ff1ff3ff23f2ef2g12/7ffffbffffff6f6ffffffffbg24/ef7eef6f2beg10/aeeff7ffffffefag10/",
  "eag12/efeeefffffffff2afbefeefeg350/775feg14/7feff577ffffffeffdfffffffc6ffffff7fdfffff7",
  "f77ff5ff6ffdfff7ff777g12/7fff7g19/5feg11/efeg15/6f6eg22/eedfdfffff4fe4g12/ef6f67ff4ffc",
  "dffffdefff66g12/7fff7g22/6g20/efff7g18/7fffff7fffeg13/7ffffff7ffffffff777ffff77fff6ffe",
  "ff677g12/3ffb73ffffff9ffbdfffff555fbf55g14/bfffffffffbf3f7g10/3f1fff37f9fffdbdfbbffff3",
  "fd1ffffff5fffffdfffddff3f515ff3f13ffb7g27/efcg11/dg23/cfffffeg12/4ff5g11/9fffffffeafff",
  "fffffcg11/0ff0ff0ff0ffaffag26/6feffffff7g14/efffefbfefefefefefbfeg27/bg21/efffe7efafe2",
  "7fffff7f6feag12/7g11/7f6effffffdf7ffed4g21/effff7g24/edfffffffff6fffffffff5fefffff6edd",
  "dffff5ffffff7feff6g24/8f4f5fffffd7ffdffdg12/afbfffdf4f7fbf7f7g11/75g20/9fdfffffffdfcff",
  "fcfefddffffffff8ffdffbf76g15/bf3g18/4f82f4ffffffffcfffffffff8fffff6fa2fafffffffff7f3g2",
  "0/cfffffffff7fefffcf56f5cfffff9fcaf92f3g29/73fffffbffff8ffcg20/6fffffe7fefffffffff3fdg",
  "11/8g11/0g14/57fdff0ff0ff0ff0ff3bf7g12/bffbffffffff1fca7ffffaff7feag14/bffbffffcf4f7fe",
  "eeg19/bffedg19/dfcfffdffedfbfcfcfffcbff3ffb7g17/77ffffffff73ffffffd5fff757g14/bbg11/77",
  "g11/75ff3b7g17/ddg12/df7775ff3f55dfbffdff3b77g171/effffffffcffefcg24/effefefffffffffef",
  "4ffffffdffeffdg17/dfffffcffef7fffffffffef4fffffeg15/bg10/cfdffffaeffffafcg12/bfbbefbfe",
  "fefbffag16/9bg18/eg16/eddffffffff8ffcbfaeeeg12/"]

/-- Packed bitset 41 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask41 : Nat := sunMask% [
  "g12/4ff66ffffeff6fff7g19/aff67f6ff6eg16/77fffffffdfffffffffeg16/66g16/eeg17/7bffffffff",
  "466ffffef94f8f7cg10/efffbfefffffff3ff6g11/77bg30/5fdfffffeeef9f9f7fbffefaff777g25/cfce",
  "dfffff47g14/cfcg13/efeeeg11/75ff5f75fffeeeg10/e5ffffff5fcfffdf5755dfff44ff46f4ff6766g3",
  "6/7faffeffffffffcfffffffffafeg20/9ffffff9ffff8ffdg15/5fffffffdfffffcff89f9ff83ffffbg17",
  "/bg16/dfdffbg10/dfffffbbffdfdfdg18/bff9bffdfffdg39/bbfbffbbfbg12/3ffbffffffffdffffffff",
  "af1fffa56g10/cfaffbefcffeff3ffa6g18/ddffeccbffbffffffc8g12/cffe45ffffff1ffbf1bffbf3g12",
  "/3ffb7fffffffff7ffffffe5f4f8f5fffffffffdfdfag11/3f33g12/7fff137f9ffedfffbbffffefffffff",
  "ff5fdfffdf4f7f8f8fdfffffff2f637g13/bffbfbffffffbfdbfffffacg15/cfefbffbefafceefafebeaff",
  "fffffffeecffdffdfffeeebffbffffcfc8ffffffffcfffffffddeffff8g36/2f76fffffef5g24/af56ff7f",
  "3g12/6g11/efbffdfffff5ff5g20/1ff1ff16f1fffeg26/3ff37fffffffefa3f6g18/afffefffb7fafffff",
  "ffff76fffb77fbfffeeg10/e2ffffff7fefffffe7f7ffaf6abfa3ffffabeag34/67g18/efffefef7fff6ff",
  "f7g11/67ff7f7g15/7ff7ffffff7fffffff7f67ffff77ff7fffeg22/7g17/1g14/cfffag11/2f36fag24/d",
  "fdg15/5fdfffdf46ff9f1ff1ff3ff23f26f2g12/7ffffbffffff6f6ffffffbfbg24/ef7eef6f2beg10/aea",
  "ff3ffffffefag10/eag12/efeeefffffff7f2afbefeefeg350/575feg14/7feff577ffffffeffdfffffffc",
  "6ffffff7fdfffff7777ff5ff6ffdfff7ff777g12/7fff7g19/5feg11/efeg15/6f6eg22/eedfdfffff4fe4",
  "g12/ef6f67ff4ff4dffffdefff66g12/7fff7g22/6f7g18/efff7g18/7fff7f7fffeg13/7ffffff7ffffff",
  "ff777ffff777ff6ffeff677g12/3ffb73ffffff9ffbdfffff555fbf55g14/bfffffffffbf3f7g10/3f1fff",
  "37f9fffdb9fbbffff3fd1ffffff5fffffdfffddff3f515ff3f13ff37g27/efcg11/dg23/cfffffeg12/4ff",
  "1g11/9fffffffeaffffffffcg11/0ff0ff0ff0ffaffag26/6feffffff7g14/efffefbfefefefefefbfeg27",
  "/bg21/efffe7ef2fe27fffff7f2fe2g12/7ffff7ffffff7f6effffffdf5ffed4g21/effff7g24/edffffff",
  "fff6fffffffff5fefffff6edddffff5ffffff7f6ff6g24/8f4f5fffff57ff9ff5g12/afbfffdf4f7fbf3f7",
  "g11/75ffffffbg13/9fdfffffffdfcfffcfefddffffffff8ffdff3f76g15/bf3g18/4f82f4ffffffffcfff",
  "ffffff8fffff6f22fafffffffff7f3g20/cfffffffff7fefffcf56f5cfffff9f8af92f3g29/53fffffbfff",
  "f8ffcg20/6fffffe7fefffffffff3f9g11/8g11/0g14/57f5ff0ff0ff0ff0ff33f3g12/bffbffffffff1fc",
  "a7ffffaff7feag14/bffbffffcf4f7fee6g19/9ffedg19/5fcfffdffe5fbfcfcfffcbff3ffb7g17/77ffff",
  "ffff73ffffff55fff757g14/bbg11/77g11/75ff337g17/ddg12/df7775ff3f559fbffdff3b77g171/efff",
  "fffffcffefcg24/effefefffffffffef4ffffffdffeffdg17/dfffffcffef7fffffffffef4fffff6g15/bf",
  "fffffff9fcfdffffaeffffafcg12/bfbbefbfefefbffag16/9bg18/eg16/eddffffffff8ffcbfaeeeg12/"]

/-- Packed bitset 42 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask42 : Nat := sunMask% [
  "g12/7fffeg11/7g46/77g17/eg54/bfffffffff7fffffff9ff9ffdg86/dffffffffbg30/dfffdfffffc7g1",
  "4/efeg30/dg22/e5g18/dfffd5ff67f4g44/affeffffffffefffffffffeg22/dg11/9g32/cff8ffbff8g23",
  "/bg21/bg43/bffbfffdfffdg39/bg21/3ffbg17/bf1fffb77g12/efffffeg33/ddg10/c8g24/9ffbf9g18/",
  "7ffb7g17/5fff8f5g13/eg31/bbg11/bffffeg21/9f9fdg28/bg18/dg25/bfdg20/dg12/bffbffffffd9g2",
  "3/dg47/5g24/ag34/bg32/9ffdff1ff3g30/3fff7fffffffffe7f6g18/ag25/b77g18/3g20/afeabfa3g42",
  "/6g19/efffffeg27/7g41/7g48/5g14/efffeg71/bf9ff1ff3ff2g68/7feg30/bg10/eag26/6bfbg375/7f",
  "eff777g17/d6g20/5ff6g24/7g25/eg13/eg75/4ffcdffffdg18/7g26/7g20/eg22/7fffff7g17/7g23/7f",
  "ff7g20/bfff7bffffff9fffdfffff55ffff55g39/7fffff77fbffffbdg31/7ff5dff7f1g34/cg35/cg18/4",
  "ff7g41/0ff0ff0ff0g34/effffff7g18/efffffefefeg61/efafe27g23/7g11/7g16/dg62/7g21/dffff5g",
  "36/9fff5fffffdfffdffdg12/efffffdfdg71/8ffdg56/efffffffffeg20/7f7g20/eg21/cfffffdfcffdg",
  "33/7g10/affeg20/6g18/3fdg11/9g11/2g20/0ff0ff0ff0g18/bffbg17/bffffebg24/cg25/bg35/bfcfc",
  "fffeg25/7g10/7ffffffdffff777g41/5g22/ddg20/3f55g197/cg41/4ffffffdfffffdg40/4g34/dffffb",
  "effffbfcg18/bg25/bbg18/eg27/affcg18/"]

/-- Packed bitset 43 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask43 : Nat := sunMask% [
  "g16/eg77/eg17/eg17/eg28/7fffffff9fffffdg84/dfffffbffffbfff7g26/dfffdfffffc7g14/efeg30/",
  "dff5g19/edg14/57d7dfffc5ff47f5ffffe7g38/affeffffffffcg32/dg11/9ffdg29/cff8ffbff8g23/bg",
  "21/bg10/dg32/bffbbffdfffdg39/bfffffbbg14/3ffbg17/bf1fffbf7g12/eg34/dffffddbffbffffffcd",
  "g12/cfffcdffffff1ffbf1bffff3g12/7ffbg18/dfff8fdfffffffffdfdg33/9bffdfffdfffbbg20/dfcff",
  "f8f8fdfffffffaf73g17/bffffffffbffbffffffcg17/efffffffffcg20/cg12/bffbffffefccg16/ddeff",
  "ff8g36/bg10/5g59/bffdffffffffdg20/1ffdff1ff3g44/e7f6g40/efffffffbg15/eeg14/e7ffffafeab",
  "fa3ffffebeag34/eg19/eg69/eg13/eg40/7g18/eg67/6fffbfbff3ff3ff27f6ff6g62/7g18/beeg11/bg1",
  "0/eeg12/efefefffffffff6ffbefeg353/77dg18/eff57g10/dfffffffdg18/7ff5ff6ffffff7ff7f7g12/",
  "7g25/eg13/eg67/ef6ff7ff4ffcdffffdeffff6g12/7g26/7g95/7ffeff7g19/bffffffdffbdfffffd7fff",
  "ff7g39/bf3g12/dffbg20/dfffdfffffd3dffbfbfffbg30/cg54/4ff5g41/0ff0ff0ff0ffaffeg28/eg33/",
  "eg65/bff37fffff7f6feag12/7g28/7g80/6ffddffff5ffffff7ffff7g24/9g13/dffdg62/bfdg13/efeg1",
  "1/8ffdffbff6g50/cg32/7g36/cf57f5cfffffdfcffdg33/3fffffbfffffffeg20/6g44/eg14/77fdff0ff",
  "0ff0ff0ff7g15/bffbg11/bfffffbffffebg22/cfdg25/bfffdg29/dfbfdfdfffcbffbffbg29/bffffffdf",
  "fff7d7g41/5g22/ddg12/df77f5ff3fd7dfbffdff3bg318/dffffbfffffbfcg20/eg23/9bg36/ddfffffff",
  "f8ffcbfafeeg12/"]

/-- Packed bitset 44 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask44 : Nat := sunMask% [
  "g12/dff7g35/7fffff7g17/7ffffffffdg82/9g47/bg53/bg30/dfffdfffff5g17/dg30/dff7f7g18/7g22",
  "/5dff77f5fff7f7g114/7g17/9fffff3g22/bg16/dffffbg10/dfffffbfffdfdfdg18/bffbfffdfffdg39/",
  "bffbffbbfbg12/3ffbg17/bf9fffb57g10/dfffffffdfffff3ffb7g23/ddg10/dbg24/bffbf9g18/7ffbg1",
  "8/dfffdf5fffffffffdfdg13/bff3g17/bff9fffdffffbg14/7g11/bg11/bf737g25/bg29/bg11/bg16/dg",
  "12/bg10/bg23/9g47/dg26/77ff7f3g12/7g13/bffffffff5ff7g20/9ffdff1ff1g30/bfff7g12/7g26/b7",
  "fbfffffffff7ffffffffbg16/3ffffff7g13/bffbbfbbfffffbfbg34/7g69/7g25/7fff7g59/dg15/3fb7g",
  "26/dg37/3g44/bg26/7fffff3bg25/bg11/bg26/3bfbg375/7fffff77g17/d7g30/7ff777g12/7fff7g51/",
  "7f7g57/7ffddffffdffff7g157/bg11/9g65/9fffffdfffffff7g23/3fffdg39/dg35/dg18/5ff7g20/bg2",
  "0/1ff9ff1ff1ffbg59/bg11/bg59/bffbffffff7f7ffbg12/7g28/dg26/7g35/7g21/dffffdffffff7ffff",
  "7g24/9fff5g12/dg18/df7f7fff7f7g35/dg27/bfffffbf77g17/3g20/b3f7ffffffffdfffffffffdfffff",
  "7fb3fbfffffffff7f3g20/dfffffffff7g11/dg13/bg30/7g13/dg20/7ffffff7g37/3g20/1ff9ff9ff9ff",
  "3bg14/bffbg17/bfffffbg14/bfffffffdfdg25/bg35/bfdfdfffffffbffbg18/7g10/7ffffffddfff77g2",
  "8/77g12/dfffbg40/3f5fdfbffdff3b7g186/dg41/dffffffdg46/dg47/dg12/bfbfffffffffbg19/bg47/",
  "bffdbfbg15/"]

/-- Packed bitset 45 in the quad geo8r00pos z certificate. -/
noncomputable def certificateQuadGeo8R00PosZMask45 : Nat := sunMask% [
  "g16/eg67/dg45/eg36/9fffffcg41/bg53/bg30/dfcfdfffffcg15/cfcg30/dffdg19/efffffffffcg13/c",
  "dffeg47/eg23/eg27/dg23/dg13/cfffffffffbg22/bg16/dffffbg10/dg32/bffbfffdfffdg39/bfffffb",
  "bfbg12/bffbg17/bf9fffbfeg12/efffeg30/dffffccbfffffffffccg24/bffbf9g21/bg22/ag47/bbff9f",
  "fffffffbffffeg21/afafffffffffaffbg17/bffffffffbg25/efefbffbefffefeg18/cg12/bffbffffefe",
  "effffffffdfffffffffeffffcg47/dg59/bg11/dg20/9ffdff9ff9g30/bg13/affeg22/eg17/efffffffbf",
  "ffeeg32/afeabfabffffebeag34/eg19/efffeg79/eg40/dg78/dfdg17/bffafffffeg26/eg37/eg16/bee",
  "g11/ag10/eeg26/ebfbefeffeg371/effdffffffffeg10/dg21/dffeffdg47/eg11/efeg41/eedg31/cffc",
  "dffffdffffeeg138/eg20/bffffffffdfffdfffffdg46/bfffffbffdfffdfdg17/dg15/dfdffbfffffbg30",
  "/cg35/eg18/cffdg29/cg11/9ff8ff8ff8ffaffeg26/efeg21/efffefffefffefeg63/bffbg11/bg26/eg8",
  "7/dfefffffffffdffffdg36/9fefdg12/dg41/dg20/bfdfffffffffeg17/affdffbffeg17/bg32/cg53/eg",
  "11/efffffffffcg50/bfffffffeg65/cg20/9ff8ff9ff8fffbg14/bffbg10/cffffffbffffebg14/bffbff",
  "ffcfcg25/bg25/cfffffffffbfdfdfffcfffbffbg36/dfffffdg42/dg46/dfdfbffdffbbg187/cg41/cfff",
  "fffdfffffdg40/cg162/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R00PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R00PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g4320/"])
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := certificateQuadGeo8R00PosZMask2
private noncomputable def m5 : Nat := (sunMask% ["g4320/"])
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R00PosZMask3
private noncomputable def m8 : Nat := certificateQuadGeo8R00PosZMask4
private noncomputable def m9 : Nat := certificateQuadGeo8R00PosZMask5
private noncomputable def m10 : Nat := (sunMask% ["g4320/"])
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := certificateQuadGeo8R00PosZMask6
private noncomputable def m13 : Nat := certificateQuadGeo8R00PosZMask7
private noncomputable def m14 : Nat := certificateQuadGeo8R00PosZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo8R00PosZMask9
private noncomputable def m14c450 : Nat := certificateQuadGeo8R00PosZMask10
private noncomputable def m15 : Nat := (sunMask% ["g4320/"])
private noncomputable def m16 : Nat := (sunMask% ["g4320/"])
private noncomputable def m17 : Nat := certificateQuadGeo8R00PosZMask11
private noncomputable def m17c0 : Nat := certificateQuadGeo8R00PosZMask12
private noncomputable def m18 : Nat := certificateQuadGeo8R00PosZMask13
private noncomputable def m19 : Nat := certificateQuadGeo8R00PosZMask14
private noncomputable def m20 : Nat := certificateQuadGeo8R00PosZMask15
private noncomputable def m21 : Nat := certificateQuadGeo8R00PosZMask16
private noncomputable def m22 : Nat := certificateQuadGeo8R00PosZMask17
private noncomputable def m22c0 : Nat := certificateQuadGeo8R00PosZMask18
private noncomputable def m23 : Nat := certificateQuadGeo8R00PosZMask19
private noncomputable def m24 : Nat := certificateQuadGeo8R00PosZMask20
private noncomputable def m25 : Nat := certificateQuadGeo8R00PosZMask21
private noncomputable def m26 : Nat := certificateQuadGeo8R00PosZMask22
private noncomputable def m27 : Nat := certificateQuadGeo8R00PosZMask23
private noncomputable def m27c0 : Nat := certificateQuadGeo8R00PosZMask24
private noncomputable def m28 : Nat := certificateQuadGeo8R00PosZMask25
private noncomputable def m29 : Nat := certificateQuadGeo8R00PosZMask26
private noncomputable def m30 : Nat := certificateQuadGeo8R00PosZMask27
private noncomputable def m31 : Nat := (sunMask% ["g4320/"])
private noncomputable def m32 : Nat := (sunMask% ["g4320/"])
private noncomputable def m33 : Nat := certificateQuadGeo8R00PosZMask28
private noncomputable def m34 : Nat := certificateQuadGeo8R00PosZMask29
private noncomputable def m35 : Nat := certificateQuadGeo8R00PosZMask30
private noncomputable def m36 : Nat := (sunMask% ["g4320/"])
private noncomputable def m37 : Nat := (sunMask% ["g4320/"])
private noncomputable def m38 : Nat := (sunMask% ["g4320/"])
private noncomputable def m39 : Nat := (sunMask% ["g4320/"])
private noncomputable def m40 : Nat := certificateQuadGeo8R00PosZMask31
private noncomputable def m40c0 : Nat := certificateQuadGeo8R00PosZMask32
private noncomputable def m40c450 : Nat := certificateQuadGeo8R00PosZMask33
private noncomputable def m41 : Nat := certificateQuadGeo8R00PosZMask34
private noncomputable def m41c0 : Nat := certificateQuadGeo8R00PosZMask35
private noncomputable def m42 : Nat := certificateQuadGeo8R00PosZMask36
private noncomputable def m43 : Nat := certificateQuadGeo8R00PosZMask37
private noncomputable def m44 : Nat := certificateQuadGeo8R00PosZMask38
private noncomputable def m45 : Nat := certificateQuadGeo8R00PosZMask39
private noncomputable def m46 : Nat := certificateQuadGeo8R00PosZMask40
private noncomputable def m46c0 : Nat := certificateQuadGeo8R00PosZMask41
private noncomputable def m47 : Nat := certificateQuadGeo8R00PosZMask42
private noncomputable def m48 : Nat := certificateQuadGeo8R00PosZMask43
private noncomputable def m49 : Nat := certificateQuadGeo8R00PosZMask44
private noncomputable def m50 : Nat := certificateQuadGeo8R00PosZMask45
private noncomputable def m51 : Nat := (sunMask% ["g4320/"])
private noncomputable def m52 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28, 26576, 52532, 37508, 166777, 52, 69621, 10011, 157758, 199362, 199389, 142046, 199403,
    69726, 79182, 231, 531, 266, 281, 199408, 64673, 107817, 69868, 142071, 199435, 53393, 37591,
    199444, 157820, 10205, 140005, 10448, 193312, 161, 66889, 157840, 345, 199459, 37746, 27888,
    69004, 199482, 199217, 28452, 199497, 37760, 199504, 199527, 199540, 678, 161285, 199561,
    28023, 68359, 199577, 66794, 199590, 199606, 920, 942, 199625, 107261, 199643, 109394, 199655,
    108308, 199675, 11466, 196028, 199692, 10975, 27440, 199708, 10986, 11307, 29270, 198145,
    28432, 44054, 1604, 158901, 11990, 36004, 158414, 70613, 70744, 29297, 199724, 158083, 1444,
    150816, 72796, 1321, 35270, 100977, 64958, 3701, 150847, 28228, 95221, 158121, 158294, 199737,
    158159, 147238, 161410, 199237, 35072, 35963, 199745, 193877, 147433, 158215, 95406, 199772,
    28573, 199788, 37983, 72772, 158002, 96103, 139351, 68523, 199799, 29396, 130135, 2455,
    199813, 101650, 199838, 199845, 199864, 13079, 199872, 199888, 199918, 199923, 65245, 199936,
    199966, 55463, 153533, 82757, 199981, 65730, 50318, 143665, 85472, 149384, 31934, 159591,
    196245, 166468, 199984, 66428, 200012, 193943, 200020, 200035, 177382, 142193, 200055, 200072,
    29500, 200089, 200105, 200124, 200128, 200153, 158465, 194039, 2004, 159036, 200160, 68608,
    159077, 16391, 151134, 2769, 200185, 160835, 200202, 46188, 200213, 200234, 2244, 2260,
    200242, 36311, 195868, 188139, 200266, 200275, 5349, 158568, 200289, 128833, 54479, 109549,
    200310, 140149, 140169, 200322, 81526, 158681, 200338, 72145, 200357, 200378, 200397, 166339,
    48647, 200404, 158743, 66833, 151757, 137418, 200426, 200433, 200462, 132073, 200466, 200480,
    4514, 200509, 65601, 35730, 200521, 200529, 200546, 131076, 143512, 29081, 36615, 200565,
    164344, 36637, 15663, 200589, 144331, 102278, 164411, 200599, 200614, 47107, 113456, 38483,
    200637, 117206, 200644, 131332, 74009, 200656, 5048, 17641, 140569, 200681, 200697, 200713,
    200734, 200747, 200760, 50345, 51257, 5199, 31953, 5257, 116595, 167647, 74262, 64971, 200768,
    200793, 200802, 193897, 68403, 169820, 200818, 200847, 200854, 200878, 189689, 189699, 200894,
    200909, 2528, 200912, 185894, 200936, 200952, 179309, 200971, 187060, 200987, 161545, 201005,
    116254, 69459, 201017, 196169, 81990, 96331, 197607, 201039, 201045, 82973, 201065, 178053,
    201083, 201096, 201115, 201127, 2999, 201144, 163151, 201153, 201170, 81442, 201185, 109554,
    201204, 40715, 127005, 140351, 201225, 158643, 201235, 73166, 140353, 151590, 170405, 30029,
    201263, 30038, 142376, 201267, 201288, 73805, 72561, 201306, 3248, 84875, 131000, 15545,
    201321, 36602, 201330, 96940, 162296, 201346, 188546, 136869, 50239, 101474, 201369, 153369,
    49013, 201389, 153453, 201402, 46653, 17504, 201411, 103826, 201432, 158856, 193643, 201440,
    4983, 85488, 201457, 201483, 201503, 201519, 30572, 201521, 161641, 201543, 67626, 153075,
    201567, 201580, 201588, 151274, 117421, 201609, 68595, 186905, 201627, 201646, 201662, 201664,
    201680, 163418, 201709, 201717, 31318, 3202, 151862, 110227, 201737, 144153, 30221, 30233,
    82693, 167561, 167612, 3631, 117926, 201748, 201771, 201789, 201806, 201809, 201834, 201851,
    201866, 201886, 201893, 201910, 201929, 201948, 57037, 201953, 201978, 201988, 202004, 202027,
    202033, 202058, 202079, 202086, 202102, 202122, 202138, 202153, 87008, 6503, 202161, 202183,
    202194, 202221, 202226, 148197, 202242, 202270, 202277, 118648, 202290, 202311]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [141307, 202331, 202348, 57411, 202366, 202382, 202384, 202405, 202418, 202446, 202459, 202471,
    202495, 20140, 202501, 202512, 202531, 202558, 202575, 202582, 202592, 87425, 202620, 202636,
    202642, 103888, 202657, 138164, 202679, 202690, 141400, 191455, 202719, 202722, 202746, 87733,
    202765, 202780, 7586, 202787, 7662, 202804, 202821, 202847, 7760, 202850, 51419, 202879,
    202891, 202899, 202925, 202931, 202959, 202965, 202977, 203004, 203023, 203031, 203045,
    203065, 203086, 203100, 203105, 203129, 203137, 203152, 192282, 203168, 203186, 203200, 33175,
    203216, 203233, 203259, 203268, 203280, 203304, 155036, 197023, 203326, 203336, 203344,
    203365, 8195, 203382, 51603, 203397, 203418, 23409, 59690, 203439, 203448, 203464, 203475,
    174006, 33477, 59789, 203503, 203506, 203525, 203544, 203558, 203572, 155935, 203592, 121109,
    203609, 203623, 169047, 9092, 203640, 203648, 203669, 203687, 203710, 203716, 203739, 203755,
    203768, 203787, 9348, 203805, 203818, 203830, 165357, 168806, 203842, 203866, 9475, 156205,
    203886, 203890, 203918, 203932, 186288, 91061, 203951, 111052, 203962, 91126, 203980, 203992,
    204010, 204025, 204042, 204053, 204074, 204094, 204096, 204124, 121297, 204136, 204147,
    204166, 91327, 204185, 77115, 204200, 60538, 196372, 204221, 204235, 204247, 156530, 204265,
    9701, 204287, 204292, 204315, 204323, 204348, 99985, 204359, 168150, 204372, 204384, 204403,
    204417, 160296, 204437, 204457, 204476, 204484, 33903, 204496, 204523, 204539, 204549, 204570,
    204582, 204602, 204619, 162857, 204625, 68175, 204642, 204670, 204678, 141643, 204690, 204718,
    138575, 204724, 204743, 204767, 204780, 204790, 204808, 204827, 146910, 204841, 204863,
    204869, 204887, 204900, 204921, 61292, 204933, 204951, 204960, 204983, 141836, 205003, 205009,
    205026, 66235, 205054, 205058, 93562, 52476, 205084, 205088, 205105, 205128, 205141, 205152,
    205172, 205188, 205202, 205222, 205237, 205256, 205271, 205287, 26428, 175636, 26484, 205309,
    205320, 205332, 205359, 169143, 205375, 157710]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [9942]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 24 30 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [9942]
private theorem eq3 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63943, 66870, 195207, 89, 157736, 160678, 157775, 139839, 205382, 26943, 129702, 64518, 42928,
    34439, 34717, 296, 26757, 205392, 79137, 128470, 27219, 125505, 69664, 161233, 45174, 26915,
    205408, 115360, 205425, 205445, 69888, 94370, 61580, 42672, 139302, 78956, 111561, 477, 69816,
    157777, 52768, 53701, 128565, 205465, 79312, 205476, 49441, 11487, 205501, 157984, 10517,
    79915, 68327, 205519, 774, 61693, 149899, 49566, 205528, 904, 11752, 205538, 66941, 95409,
    1339, 205560, 205573, 143, 205584, 205607, 1626, 79566, 205625, 26982, 28431, 11208, 205635,
    205656, 205673, 70385, 79691, 11162, 80359, 101605, 189537, 1184, 205681, 158959, 185730,
    53735, 150772, 70965, 1514, 101594, 107959, 205696, 70643, 51121, 1575, 1380, 195349, 196117,
    158244, 125771, 140328, 124516, 1236, 205716, 197575, 46278, 205731, 54446, 205755, 31016,
    143134, 68689, 4735, 205761, 110306, 205789, 205798, 205818, 70757, 139037, 142821, 161508,
    196086, 43942, 136619, 205835, 11414, 1654, 205853, 63205, 205871, 205885, 205903, 205914,
    205923, 12679, 130400, 2550, 13809, 14833, 205941, 81352, 72966, 178847, 83008, 74321, 158616,
    30989, 187767, 167346, 140615, 72119, 67454, 109767, 161942, 205959, 205969, 205984, 206008,
    4473, 206031, 196211, 4638, 31472, 206046, 206049, 140894, 143521, 105741, 4882, 66863, 56483,
    36791, 132474, 206071, 144427, 139141, 206091, 144462, 206108, 206124, 206130, 206147, 141015,
    117911, 131422, 136919, 206169, 206184, 206206, 206216, 129924, 115881, 206234, 39541, 12023,
    1712, 12611, 14719, 5312, 85603, 127024, 1889, 206251, 12727, 206259, 206278, 206301, 71137,
    206308, 196063, 206328, 12831, 12841, 54845, 206345, 206361, 206368, 206397, 206410, 71683,
    206431, 206432, 97533, 84361, 43986, 206456, 101341, 164030, 206473, 158542, 206488, 206498,
    151353, 194068, 29754, 30940, 168520, 55693, 206515, 128658, 206539, 54939, 206546, 36355,
    206569, 72086, 136590, 206578, 72129, 206594, 206617, 143984, 206634, 190172, 31341, 30115,
    41078, 143393, 127115, 206642, 4537, 4562, 206665, 38412, 28633, 5585, 206683, 143554, 206698,
    206704, 206735, 5602, 131272, 17398, 206751, 206753, 206774, 63778, 126339, 206791, 206804,
    206822, 56203, 56214, 137648, 5066, 131425, 5114, 74091, 30625, 194350, 206841, 206856, 84318,
    56819, 206877, 206884, 145257, 206904, 206920, 56907, 206933, 206944, 206968, 206976, 137998,
    207002, 207015, 207035, 145974, 145989, 207053, 207066, 207085, 207102, 207115, 207125,
    207137, 207161, 207180, 57664, 207188, 207207, 87597, 207230, 146210, 207233, 207258, 207270,
    207287, 207308, 183357, 58365, 207317, 207336, 207358, 207374, 207386, 207405, 207413, 207428,
    207452, 207458, 207480, 58871, 207497, 207507, 8939, 8978, 155813, 207521, 76934, 207542,
    207556, 198088, 207575, 207595, 207612, 207626, 207641, 207649, 207673, 207693, 207709,
    207724, 207741, 207748, 207772, 60374, 60392, 207788, 207792, 207820, 160314, 78342, 207834,
    165656, 207849, 207857, 207884, 207891, 207911, 207924, 34177, 207946, 207953, 122662, 207983,
    207995, 208014, 208030, 208041, 208057, 208067, 208086, 208103, 157662]
private theorem eq4 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [9942]
private theorem eq5 : m4 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [9942]
private theorem eq6 : m4 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [93889, 69613, 63081, 37528, 70215, 100828, 103046, 63957, 10323, 208113, 208140, 78794, 139332,
    208145, 103187, 95046, 11638, 26632, 208173, 79930, 112271, 128614, 37992, 10208, 69833,
    168472, 208184, 103401, 78919, 158231, 158276, 125791, 208201, 128582, 208216, 65700, 208224,
    1588, 168453, 96119, 70805, 163806, 1769, 64906, 161336, 70730, 71074, 208240, 28135, 136948,
    67083, 3875, 117404, 54302, 160904, 55677, 136571, 208265, 13290, 208287, 208290, 132671,
    5088, 16335, 208313, 74136, 66632, 208325, 133695, 142503, 57447, 208347, 119895, 208364,
    208381, 208397, 186151, 208407, 208428, 208440, 208449]
private theorem eq7 : m4 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [93889, 69613, 70215, 193343, 103046, 100828, 208474, 139332, 208490, 208113, 78794, 26632,
    34534, 103187, 208145, 95046, 112271, 11638, 69833, 128614, 63975, 208497, 198429, 10208,
    70730, 125791, 96119, 150893, 161336, 169228, 103390, 208525, 128582, 71456, 132569, 65700,
    158231, 35099, 70805, 70977, 28135, 169233, 193971, 142907, 30813, 71269, 160904, 162061,
    208287, 208528, 152905, 17456, 208549, 132671, 101518, 16335, 133695, 208561, 208582, 208593,
    208612, 208440, 208630]
private theorem eq8 : m4 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [157736, 78794, 139839, 63975, 45174, 26943, 100727, 116, 100828, 161233, 64502, 34439, 69816,
    240, 208653, 26704, 34534, 157878, 193343, 27301, 208668, 150242, 42672, 34717, 208490,
    115360, 205445, 27033, 78956, 111561, 161385, 196412, 189453, 139332, 157806, 195984, 79491,
    157777, 208680, 189119, 11752, 904, 139933, 208696, 205656, 205625, 11014, 208713, 166795,
    150500, 150426, 70385, 79607, 208725, 49395, 208742, 205573, 70151, 52890, 66389, 95046,
    79579, 28008, 158036, 39541, 79915, 49423, 205562, 11162, 150772, 158096, 189537, 151027,
    208767, 208782, 163833, 195349, 169228, 95409, 38112, 147163, 103141, 11814, 196003, 150712,
    161514, 101605, 161336, 205853, 205871, 80215, 79691, 189305, 1575, 70965, 80359, 158244,
    150893, 205696, 103390, 208785, 195291, 30813, 178847, 110306, 117268, 30558, 208812, 150809,
    168453, 208824, 208846, 54033, 158951, 198303, 208850, 12679, 208875, 13809, 208890, 193600,
    84390, 208896, 208915, 28970, 208929, 205755, 72178, 206617, 186014, 46209, 161584, 151912,
    51121, 206774, 205798, 208944, 206108, 206130, 148718, 117294, 208963, 74158, 66632, 208980,
    1348, 158231, 169233, 28431, 209006, 209010, 209038, 12727, 2512, 209054, 130401, 196063,
    206345, 206368, 197628, 209056, 186366, 194049, 209074, 55626, 209102, 158328, 2755, 209105,
    209125, 38026, 50048, 209144, 209160, 2239, 194068, 29754, 74321, 128658, 158616, 125818,
    187767, 209181, 209187, 209210, 209220, 205984, 206012, 132000, 209235, 113266, 31424, 73853,
    139493, 31472, 206665, 209261, 209269, 209282, 170481, 131129, 209310, 209320, 152775, 98187,
    209340, 209350, 206767, 209367, 206091, 132628, 126339, 206822, 209388, 56214, 209397, 117911,
    16205, 131422, 131439, 39132, 209421, 140328, 1679, 150923, 1726, 2310, 107281, 12611, 209434,
    189984, 197458, 142907, 209442, 206278, 38196, 71137, 206308, 71586, 12841, 109517, 209467,
    193554, 101750, 206432, 97533, 209474, 164030, 29662, 158542, 206488, 209496, 81352, 115036,
    160906, 209512, 162061, 198537, 72994, 117451, 30940, 209534, 209538, 83038, 158605, 209565,
    82369, 82436, 54939, 36355, 209574, 72086, 72129, 209591, 140283, 209615, 143984, 209625,
    61953, 55122, 30115, 41078, 31402, 127115, 65585, 209635, 167209, 159464, 28640, 143521,
    140490, 206683, 209655, 209668, 98153, 167592, 206704, 62383, 198765, 190280, 209693, 209711,
    17492, 3546, 29228, 209723, 136918, 101518, 30625, 5216, 98392, 74177, 209736, 209744, 209772,
    209781, 56907, 209803, 206933, 209818, 56969, 209826, 209844, 209864, 209886, 145425, 209890,
    209909, 32232, 206960, 19672, 209924, 209943, 207066, 209963, 207102, 208582, 209973, 209989,
    210004, 194599, 210025, 210040, 191360, 210048, 194676, 195606, 210078, 210083, 210099,
    210118, 210141, 210148, 210172, 210183, 207405, 210202, 58896, 210212, 210224, 210245, 8039,
    159944, 8148, 210267, 210279, 210299, 210307, 210327, 155691, 8978, 207542, 168111, 210336,
    198088, 210362, 210377, 210393, 210401, 207699, 197180, 210421, 207741, 207748, 210435,
    186857, 24185, 210453, 207792, 77103, 177838, 165945, 210473, 77247, 77413, 210491, 210505,
    210523, 210543, 78342, 165637, 122364, 165656, 210558, 207857, 122403, 207891, 210560, 135790,
    210579, 210607, 210609, 210628, 210652, 207983, 165823, 210661, 210686, 208041, 210697,
    210709, 208103, 157681]
private theorem eq9 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [9942]
private theorem eq10 : m9 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [9942]
private theorem eq11 : m9 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [93889, 69613, 63943, 66870, 195207, 160678, 157775, 79137, 103046, 296, 38824, 49441, 139302,
    205392, 128582, 198429, 10208, 210731, 49566, 208474, 210741, 210762, 79566, 205538, 205673,
    143, 26915, 64542, 205528, 52768, 11487, 128614, 210772, 112271, 205635, 208525, 27219, 94370,
    96119, 1339, 108727, 70805, 68327, 56140, 144427, 139141, 210795, 4968, 208113, 70789, 28215,
    12023, 158256, 70730, 11415, 70991, 1654, 205681, 95548, 129906, 3729, 189554, 1236, 205923,
    1889, 198502, 2491, 12848, 206399, 206410, 71269, 14833, 95739, 71349, 83008, 13278, 30989,
    167346, 140615, 71456, 161942, 206594, 97660, 152905, 132474, 206071, 210812, 206791, 205818,
    35807, 98431, 98768, 207015, 207035, 145989, 210831, 207161, 207188, 172016, 207436, 60374,
    210843, 24089, 34177, 207953, 122658, 210858, 93501]
private theorem eq12 : m9 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [66777, 94216, 26915, 157775, 139302, 69664, 104073, 103046, 79022, 64518, 79137, 38824, 129702,
    94301, 195240, 208474, 161216, 108727, 10319, 43618, 63142, 94545, 208113, 205408, 68238,
    11618, 94833, 210870, 42865, 37716, 49467, 210731, 157830, 210741, 28215, 70805, 1835, 193470,
    70643, 189510, 143, 198429, 205607, 42859, 210881, 210901, 210914, 205528, 52768, 205476,
    210935, 210772, 28087, 206234, 210950, 28400, 70991, 68327, 80160, 53735, 193909, 64619,
    128614, 70789, 151064, 196100, 158256, 49952, 210975, 40632, 80727, 206361, 12848, 2684,
    210979, 198586, 210995, 53126, 211019, 153339, 144427, 139141, 211025, 211053, 4968, 206169,
    51242, 1536, 49880, 1113, 1125, 46251, 168472, 11415, 95548, 1236, 14719, 112940, 2491,
    194000, 211069, 211081, 103435, 158454, 206410, 169183, 74292, 151304, 211099, 52839, 71349,
    96480, 163404, 128850, 71917, 167334, 49780, 206515, 152193, 12598, 105369, 167393, 130266,
    54987, 205959, 4475, 147496, 211109, 143432, 51009, 159411, 168638, 108078, 28633, 211133,
    151900, 143554, 159504, 181572, 56141, 211139, 211154, 152905, 132474, 205761, 15996, 210812,
    97040, 211177, 205818, 113495, 105192, 147576, 124790, 149095, 5127, 63262, 113563, 113576,
    211198, 211212, 206904, 206920, 86726, 38582, 145455, 191133, 211217, 211234, 211256, 211270,
    197895, 207161, 207188, 58365, 154619, 186144, 211284, 192403, 211301, 211315, 169301, 207556,
    37252, 211329, 23695, 192982, 211344, 210843, 178897, 33734, 211361, 9682, 77158, 162834,
    207967, 210858, 211383, 211407, 163014, 208630, 211422]
private theorem eq13 : m9 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [157736, 37529, 52534, 157758, 112, 139, 10055, 64502, 27251, 161237, 157777, 157806, 38824,
    157937, 10495, 34439, 161216, 281, 68238, 199389, 208653, 100727, 161385, 150242, 193326,
    161302, 43618, 64673, 69868, 79022, 157830, 160752, 42637, 27301, 63142, 128495, 27323,
    189261, 10511, 27610, 189453, 205607, 161486, 211433, 10795, 210935, 42859, 210741, 211453,
    211461, 53546, 34804, 175740, 205528, 195984, 157984, 104122, 674, 161285, 193877, 27888,
    64619, 163833, 158096, 196003, 158203, 49880, 150712, 209421, 49952, 150446, 94822, 11866,
    1303, 158036, 27529, 150622, 28573, 42867, 150535, 100934, 101029, 103311, 45401, 42801,
    11618, 150809, 28215, 1406, 35963, 206234, 161365, 189483, 211480, 140060, 179238, 49395,
    10980, 160744, 49467, 185737, 69384, 161410, 150772, 1232, 11170, 44652, 150517, 890, 49423,
    166009, 211494, 28023, 168453, 53992, 161514, 1113, 158131, 42972, 199586, 208725, 46013,
    211511, 35425, 80003, 208782, 161435, 29297, 34973, 158167, 79763, 158231, 1526, 150893,
    39616, 1796, 211521, 45288, 68501, 158919, 189305, 158083, 158246, 28594, 205871, 49652,
    150500, 2286, 1446, 151051, 158418, 35270, 1211, 68537, 28400, 158276, 54033, 196145, 200854,
    193992, 40632, 211543, 206488, 50048, 209144, 2858, 200234, 103650, 14147, 167104, 136719,
    211563, 158653, 209187, 70613, 66428, 189598, 195270, 193924, 193943, 189618, 211581, 211586,
    211602, 211623, 208850, 190009, 189699, 2483, 195291, 209442, 211069, 80727, 197580, 211642,
    211658, 211673, 158454, 104668, 161545, 158489, 211691, 211099, 211710, 199864, 13079, 151183,
    159126, 151230, 164097, 201127, 196079, 168524, 211718, 151485, 167317, 158616, 168528,
    142285, 209181, 158667, 151569, 136596, 159160, 29337, 80912, 193909, 2453, 194000, 211737,
    200886, 29480, 130401, 130418, 147363, 211747, 178077, 71524, 165847, 166986, 42899, 211760,
    71611, 71617, 211780, 211798, 169919, 186366, 186369, 159022, 169183, 151074, 49744, 151441,
    211809, 38026, 211828, 211840, 201045, 209160, 186692, 160906, 2959, 167005, 117451, 211860,
    28970, 54479, 152156, 211877, 54525, 158630, 14238, 211897, 211904, 158693, 54987, 211922,
    153119, 180858, 159215, 167434, 95976, 211941, 117989, 45341, 143295, 211964, 211979, 211988,
    189846, 212013, 212025, 188475, 212035, 159311, 212051, 140765, 212068, 83663, 29048, 209282,
    170481, 151900, 36615, 190257, 65673, 206747, 206767, 205761, 85345, 209711, 212083, 212097,
    212127, 167625, 105192, 5000, 212132, 51223, 199984, 13456, 195380, 189984, 209054, 212152,
    158978, 200142, 81887, 101750, 68624, 161454, 3955, 159069, 209474, 160827, 212160, 158542,
    201083, 209220, 72232, 212186, 168579, 163428, 40176, 212196, 16501, 167146, 168622, 212208,
    212227, 212242, 186409, 212271, 212276, 195315, 212288, 164528, 153197, 212305, 212323, 53098,
    143377, 3127, 4204, 108427, 56380, 166288, 163222, 159340, 84795, 46209, 159349, 161584,
    72561, 31424, 72623, 212340, 159411, 194213, 194230, 212355, 209635, 167209, 209261, 108078,
    48928, 196226, 168656, 28640, 46571, 3385, 151912, 212374, 36663, 15626, 212397, 15663, 3498,
    167592, 152017, 117111, 190476, 212407, 211139, 164752, 199936, 85322, 212431, 132628, 212434,
    208944, 206804, 205818, 132678, 3546, 56214, 158858, 117268, 69424, 63478, 144500, 159540,
    113542, 30572, 63495, 3673, 114981, 167393, 212461, 212475, 158705, 193710, 31162, 152261,
    177072, 212492, 212504, 31256, 138798, 113163, 180948, 140393, 212519, 73548, 105534, 212540,
    161575, 186014, 5452]
private theorem eq14c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [29032, 212552, 54627, 147496, 212567, 210995, 130960, 131000, 143432, 181056, 167198, 35730,
    212582, 41167, 140490, 3426, 212598, 167246, 212620, 159504, 209340, 85157, 30330, 212636,
    212652, 212671, 190280, 212676, 15996, 113456, 210812, 212690, 199981, 31809, 209399, 55519,
    31875, 74024, 159556, 136918, 124790, 141050, 5643, 5127, 153577, 5139, 159599, 212705,
    161641, 168676, 200793, 193580, 97552, 162082, 212725, 151757, 61953, 55122, 151761, 5498,
    212749, 31472, 51025, 159449, 152576, 212754, 212771, 30433, 30558, 50354, 51242, 74262,
    212798, 190589, 212802, 194372, 212819, 190630, 212842, 212861, 212871, 212893, 212905,
    212912, 212942, 212956, 18305, 212973, 195497, 212988, 213002, 118336, 213008, 213024, 213049,
    213063, 213074, 213100, 98638, 213105, 213121, 213141, 213165, 213169, 197850, 56685, 213184,
    213201, 213217, 213243, 213255, 105890, 213279, 213281, 213308, 5940, 6013, 213324, 213331,
    213357, 6080, 213371, 213388, 201910, 213399, 69115, 6154, 86726, 213422, 213425, 137906,
    6267, 6291, 213448, 6305, 191096, 213469, 195522, 19274, 197873, 213487, 213488, 202062,
    213508, 191133, 213524, 67680, 213538, 213555, 213578, 191181, 194550, 213589, 195538, 171854,
    19672, 213608, 138046, 133649, 213631, 213632, 213658, 213664, 213689, 213696, 213726, 213742,
    213757, 209930, 213772, 211256, 202366, 32309, 213790, 213806, 202446, 213821, 202471, 213828,
    211270, 213843, 20150, 213862, 213878, 118756, 182630, 87494, 36949, 194576, 213897, 213907,
    197903, 194611, 213927, 194635, 57624, 194651, 213947, 202657, 213960, 213976, 213985, 214009,
    214025, 191360, 214038, 191455, 214062, 195606, 195629, 202719, 214071, 214088, 207310,
    214105, 153681, 214121, 214130, 167717, 20679, 214152, 214165, 214187, 214203, 153754, 214212,
    159658, 214225, 159688, 172260, 214247, 214266, 214280, 153846, 74938, 214288, 214312, 196348,
    154004, 214328, 214341, 214359, 214377, 167786, 214387, 191786, 214404, 167800, 159744,
    161109, 7150, 58052, 214417, 7206, 214436, 106294, 214455, 214477, 7596, 214489, 159833,
    214498, 214525, 67942, 214539, 210137, 202850, 33000, 210148, 7796, 183510, 69527, 214544,
    44479, 7874, 207405, 172880, 214575, 214580, 214599, 214617, 214625, 214645, 47511, 214658,
    214676, 22092, 214698, 214708, 203137, 214724, 214751, 214756, 165139, 214771, 214791, 210212,
    22244, 214801, 214831, 214833, 154939, 214856, 166613, 214871, 22276, 214888, 214904, 210224,
    168725, 188848, 214912, 214936, 33309, 214952, 214966, 129403, 214987, 215000, 215009, 215034,
    215055, 215063, 203344, 76005, 215081, 215088, 215113, 215120, 215150, 215162, 215181, 215187,
    215211, 215230, 215238, 215253, 198041, 155283, 76335, 215279, 167952, 186540, 215281, 215307,
    187938, 215313, 168031, 215338, 215345, 99444, 215375, 215383, 215402, 215423, 47537, 177769,
    215435, 23057, 160000, 215445, 155543, 215463, 215481, 215494, 160028, 51695, 215519, 155582,
    53245, 215521, 215543, 8748, 215557, 8817, 210279, 215580, 8918, 169301, 215590, 215605,
    215628, 215640, 215649, 207542, 215669, 203558, 9038, 215695, 215696, 160034, 9085, 215727,
    215736, 215744, 215770, 215785, 192982, 215800, 215822, 215835, 168785, 160051, 215851,
    215859, 168806, 215882, 215897, 91061, 215918, 215925, 215940, 38696, 215956, 215970, 215997,
    216001, 204074, 216021, 216042, 33652, 193148, 216058, 193154, 210453, 165449, 156374, 216074,
    33734, 216090, 216101, 216116, 216139, 77141, 156485, 156501, 179853, 114693, 216153, 216169,
    216190, 9682, 160132, 216203, 216220, 216224, 216253, 77314, 216269, 216276]
private theorem eq14c450 : m14c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1,
  0) c14c450 = m14c450 := by decide +kernel
private noncomputable def c14c900 : List Nat :=
  [216294, 9877, 156624, 216309, 216327, 134094, 216351, 216363, 216372, 216386, 174739, 48738,
    216409, 216416, 139722, 24722, 216433, 216452, 216468, 51880, 51907, 174792, 160177, 216491,
    160208, 216505, 216512, 216532, 216552, 216564, 122018, 216581, 43491, 216605, 216619, 216631,
    216647, 216658, 216672, 216688, 25027, 216704, 25041, 216734, 25138, 176643, 216745, 216752,
    25239, 216778, 204403, 160282, 134828, 216786, 160318, 204457, 52169, 60923, 160366, 160383,
    216814, 168240, 160408, 216828, 216846, 138954, 122395, 210558, 216854, 216867, 216880,
    216901, 216919, 216931, 216948, 216965, 216991, 217002, 161173, 37351, 37368, 161755, 33975,
    217022, 135353, 160437, 217027, 160454, 217055, 48046, 165718, 163340, 217068, 217084, 217094,
    163683, 204716, 217113, 217124, 217148, 217157, 37414, 34167, 217173, 217195, 135800, 34193,
    204983, 217203, 217221, 217233, 217256, 217277, 217295, 211407, 78533, 217305, 122835, 217325,
    163014, 185538, 217338, 217352, 210686, 217368, 217385, 217406, 205222, 217418, 205237, 26378,
    217439, 157618, 160654, 157647, 157681, 160671, 217455, 168369]
private theorem eq14c900 : m14c450 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1,
  0) c14c900 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  ((c14c0 ++ c14c450) ++ c14c900) = m14 := (fastChain (fastChain eq14c0 eq14c450) eq14c900)
private noncomputable def c15 : List Nat := [9942]
private theorem eq15 : m14 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -1, 4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [9942]
private theorem eq16 : m14 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -3, 4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [69623, 54, 45166, 114807, 37508, 9988, 10011, 199403, 63975, 100676, 37679, 169422, 217462,
    27096, 199362, 34717, 208668, 27033, 108750, 37591, 345, 199444, 205445, 69761, 266, 104073,
    42672, 53393, 107817, 208490, 34534, 115360, 163745, 150295, 26704, 42841, 196412, 111561,
    45356, 240, 129712, 193343, 161255, 217478, 157878, 94833, 217500, 157857, 186881, 39106,
    217512, 217530, 68341, 217549, 100853, 210772, 11990, 147180, 37760, 205617, 10665, 94931,
    188221, 161272, 125610, 189119, 205853, 139933, 205465, 199497, 107194, 189541, 80121, 217566,
    150562, 920, 217572, 193410, 39541, 80034, 150471, 160771, 39394, 196100, 68523, 43823, 11713,
    217599, 217600, 29254, 101594, 169228, 168472, 1726, 158159, 189510, 101232, 1348, 195349,
    112316, 161336, 37983, 12067, 70643, 103141, 100977, 28056, 158121, 158414, 49591, 217620,
    95046, 205505, 11466, 169233, 158959, 37716, 217636, 942, 161492, 158002, 108874, 158256,
    95406, 199788, 80160, 80215, 107281, 199799, 217661, 211083, 71586, 158465, 209105, 169255,
    217670, 217688, 217710, 217715, 104427, 217734, 208846, 79915, 200012, 200035, 217752, 61841,
    209010, 200909, 200912, 198185, 167278, 200153, 38227, 2004, 217762, 55626, 43051, 158328,
    217778, 209496, 160835, 52839, 200202, 217793, 151199, 4040, 208929, 209565, 17802, 124670,
    205755, 140633, 217816, 217834, 217842, 171145, 217867, 194153, 55831, 217874, 201737, 167231,
    217898, 211133, 102228, 217906, 17504, 17686, 101518, 39132, 196086, 28431, 217926, 206278,
    2528, 200105, 209467, 198353, 189291, 217938, 12848, 197628, 209056, 206432, 200160, 97533,
    72921, 158523, 16391, 151134, 177034, 2755, 167087, 2161, 2239, 30940, 167292, 96480, 200303,
    201153, 217963, 158580, 81442, 43096, 105354, 209591, 73166, 151389, 72178, 167385, 168570,
    217979, 162101, 95961, 217988, 147666, 36453, 140701, 218001, 190386, 152384, 102124, 123408,
    97905, 218018, 159319, 167472, 73703, 153299, 218039, 4475, 218062, 160996, 218072, 218083,
    188546, 218100, 218123, 153395, 179399, 218143, 209350, 56141, 200629, 206100, 201432, 218154,
    161621, 193641, 74009, 153556, 218172, 5048, 17641, 200760, 5216, 158881, 74158, 74586,
    113563, 208980, 199724, 170101, 218181, 209434, 200847, 218202, 196063, 29617, 218209, 29662,
    193600, 201115, 72994, 195868, 2986, 209534, 158605, 82369, 151538, 152193, 12523, 72145,
    201235, 218239, 44239, 218246, 168937, 130651, 218270, 218287, 118022, 196177, 218303, 55779,
    105479, 195425, 112480, 74450, 125279, 50787, 50872, 159284, 16782, 218308, 218324, 206012,
    201263, 73805, 48997, 113266, 139516, 31496, 168638, 44906, 159464, 170453, 218349, 218362,
    218368, 152622, 218385, 153339, 50208, 167550, 98096, 209310, 218414, 209655, 218426, 209668,
    218443, 218459, 218473, 206091, 141007, 103826, 148718, 40489, 201440, 29228, 117911, 218491,
    85488, 153022, 5199, 74177, 50400, 218505, 218524, 195463, 218543, 218558, 218562, 218582,
    218599, 181874, 218613, 141112, 126470, 218626, 196715, 181969, 218654, 198831, 218666,
    218680, 197823, 86369, 198863, 144919, 218698, 218707, 218725, 218741, 218765, 218780, 209744,
    218796, 206904, 209844, 218807, 218817, 218835, 209886, 145425, 145455, 218848, 218870,
    202122, 218884, 114066, 218906, 218924, 209909, 32232, 218931, 218958, 202348, 218971, 202382,
    202384, 202405, 202418, 218988, 218996, 219017, 219036, 98845, 202636, 219051, 219065, 219080,
    219102, 172051, 219111, 219126, 219137, 172210, 187227, 219157, 219169, 161068, 219193,
    219202, 41654, 219221, 194754, 119159]
private theorem eq17c0 : m14 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [75088, 219238, 219254, 210099, 202804, 210118, 202909, 219272, 202945, 203168, 219287, 219309,
    166180, 124234, 8014, 219312, 219336, 219352, 173262, 8039, 219371, 219378, 219400, 219415,
    219431, 129606, 219451, 155691, 219458, 199332, 198088, 203609, 210362, 219473, 219489,
    203640, 203648, 219509, 219520, 174203, 203747, 99734, 114649, 219549, 219552, 204166, 197240,
    211361, 156530, 77158, 219578, 99956, 204287, 77413, 219591, 219600, 219630, 47845, 219643,
    24810, 219653, 219668, 219684, 219698, 77702, 219715, 219731, 100169, 219753, 219764, 219791,
    219793, 219817, 219836, 219852, 219861, 78213, 78244, 219875, 92475, 219890, 52100, 219911,
    219921, 210505, 219947, 219957, 219981, 210543, 219984, 204496, 204549, 220006, 64340, 52446,
    207930, 204863, 210609, 211383, 93562, 205128, 220027, 220039, 208630, 220053, 220070, 205332]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1,
  0) c17c450 = m17 := by decide +kernel
private theorem eq17 : m14 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0)
  (c17c0 ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [9, 28, 45, 26576, 166777, 108727, 100828, 161, 66777, 10065, 220083, 78794, 157820, 160678,
    199435, 199459, 66953, 231, 199482, 186589, 26915, 199217, 326, 220111, 199692, 150274, 450,
    11752, 199655, 421, 2292, 11114, 220116, 11814, 69365, 28228, 904, 220139, 66889, 147238,
    11673, 49582, 1575, 11163, 28516, 28087, 1612, 29270, 150816, 1835, 95409, 11256, 11307, 808,
    13524, 220144, 13809, 2769, 209125, 15597, 55952, 15647, 209723, 31934, 159571, 311, 68473,
    150794, 139351, 35072, 28347, 1125, 46251, 1428, 80359, 28358, 12320, 52890, 36004, 1184,
    28695, 70744, 12043, 1321, 1748, 64958, 107120, 147259, 1864, 193897, 39888, 188250, 3834,
    180461, 36214, 179388, 12841, 200124, 13789, 12942, 159077, 28915, 197269, 54369, 13948,
    220161, 2188, 46188, 199918, 196531, 190408, 15435, 14485, 200480, 200509, 158785, 201346,
    29081, 152643, 147823, 220176, 159525, 30455, 117294, 116587, 16205, 85472, 50345, 152111,
    201789, 220205, 220220, 220225, 58368, 220245, 220257, 220282, 203304, 8148, 194985, 155773,
    9018, 220299, 169047, 220312, 24356]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -1, 8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [9, 45, 180163, 10040, 220083, 27079, 10079, 157775, 160678, 27224, 175727, 66777, 199435,
    27019, 326, 45783, 45761, 26804, 128543, 49433, 157820, 26915, 27776, 161315, 94194, 94347,
    199459, 199482, 186589, 80128, 27148, 69365, 220111, 94297, 220325, 157844, 104095, 450,
    49717, 220345, 11206, 11673, 12136, 70777, 2292, 12043, 220360, 107176, 421, 150274, 168385,
    109270, 68473, 150459, 220376, 150794, 49582, 28662, 35100, 199745, 193470, 158928, 989, 812,
    220389, 150487, 43827, 147259, 220403, 220144, 66889, 193448, 158378, 11163, 28087, 1835,
    11256, 95511, 136632, 180478, 54848, 12447, 38311, 128907, 152542, 28626, 220423, 30455,
    152997, 220438, 159571, 30702, 1125, 193490, 1517, 46251, 28358, 196117, 49601, 150997,
    151009, 1184, 39140, 36020, 1748, 220456, 149113, 39888, 13524, 188317, 130366, 198303, 12361,
    3834, 220468, 108897, 180461, 36214, 179388, 189199, 13779, 12942, 201627, 197269, 220494,
    220504, 220161, 159117, 14901, 46189, 220514, 220536, 14390, 17911, 72395, 220558, 180931,
    125884, 4129, 3102, 5422, 82624, 193770, 68714, 14485, 200509, 66582, 151801, 158785, 55922,
    15647, 30248, 55524, 85472, 220565, 152111, 220579, 220220, 196258, 220603, 220619, 220626,
    159632, 153717, 179679, 154245, 220642, 167875, 32958, 220665, 58642, 161669, 33365, 220687,
    155056, 22677, 220694, 76232, 220715, 194985, 155773, 9018, 156190, 24194, 33787, 24356, 9721,
    220720, 220739]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -3, 8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [28, 26576, 166777, 78794, 66777, 69664, 108727, 69816, 139839, 100828, 161, 157775, 94474,
    157820, 208113, 199435, 10205, 140005, 78956, 198429, 103046, 66889, 10448, 231, 142046,
    199459, 450, 199482, 220757, 94301, 10319, 79198, 199217, 199504, 66389, 128614, 70805,
    208824, 150487, 205573, 157844, 52890, 11752, 112162, 79579, 830, 205476, 150816, 12043,
    208785, 37902, 220116, 11814, 205562, 199675, 112521, 193470, 95409, 38112, 103390, 220768,
    71294, 200599, 205798, 152997, 147238, 70929, 139351, 70789, 193490, 28228, 29270, 80359,
    151064, 36004, 1186, 208767, 199737, 3725, 95425, 28432, 107120, 220796, 188250, 206361,
    81352, 210979, 201144, 220814, 220828, 12598, 117206, 65730, 209723, 66632, 1125, 46251,
    158901, 1321, 199643, 193897, 46156, 2512, 40667, 12841, 206345, 151304, 178053, 107202,
    199918, 55660, 198586, 35628, 128850, 195310, 167334, 127005, 208265, 168917, 206621, 206634,
    130926, 125908, 66847, 190172, 41078, 66582, 200529, 220843, 201346, 152595, 29081, 220176,
    220862, 209693, 30455, 16201, 85472, 220565, 30591, 220868, 50345, 220884, 220905, 201866,
    19909, 220924, 207188, 51398, 21576, 220940, 108610, 220245, 220257, 220944, 192282, 7994,
    161669, 33365, 155056, 8148, 210311, 220966, 203525, 220984, 220993, 204124, 220720, 204570,
    165637, 141626, 221014, 204642, 122403, 207891, 221038, 207967, 205009, 210607, 211422,
    205256]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -1, 8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45, 63080, 166777, 108719, 180163, 69697, 78794, 45215, 160678, 100828, 175727, 160722, 157775,
    78854, 94053, 27019, 27148, 27776, 26804, 161315, 94474, 49433, 326, 104095, 124455, 150274,
    199231, 94194, 112521, 107176, 205476, 161401, 147238, 150792, 12043, 11752, 166948, 104170,
    157844, 52890, 49717, 150487, 830, 221043, 221057, 193448, 196123, 39035, 150406, 43827,
    28347, 35100, 95370, 196137, 193470, 39140, 11256, 95511, 80458, 221080, 989, 107120, 46070,
    147259, 221103, 140605, 220814, 158378, 70789, 1517, 46251, 28358, 95238, 70520, 150820,
    49646, 36020, 38112, 150630, 95425, 195258, 199540, 208785, 11761, 11814, 205573, 136632,
    193897, 220796, 180478, 179388, 220504, 169727, 14901, 168496, 209538, 167334, 208265, 160973,
    17911, 128907, 97952, 68714, 152542, 221107, 98128, 30455, 45591, 117294, 152997, 220565,
    152111, 158211, 193490, 70807, 151064, 94616, 205835, 1186, 71077, 70367, 52705, 180795,
    13524, 36136, 220468, 108897, 180461, 36214, 103435, 221130, 221141, 101783, 45488, 220161,
    221167, 159117, 107202, 195310, 221177, 221189, 96649, 31112, 220514, 193727, 189775, 35714,
    3102, 5422, 82624, 221202, 193770, 130926, 137406, 14481, 55151, 151801, 221218, 105061,
    220843, 152595, 190212, 85012, 63652, 55525, 17649, 85472, 30591, 220868, 221240, 194497,
    220579, 221255, 201953, 206968, 159632, 153717, 221274, 221280, 154245, 220225, 167875, 21576,
    220940, 221311, 194819, 161669, 33365, 203336, 220687, 155056, 211300, 8148, 89673, 221312,
    173500, 161699, 194985, 9018, 220984, 33787, 220720, 220739, 195978, 156780, 221339, 168183,
    175070, 221014, 204642]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -3, 8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [45, 114807, 52556, 9965, 45166, 9988, 160678, 157775, 180163, 94053, 34717, 100676, 52609,
    27079, 34635, 63590, 160722, 63975, 27148, 27019, 10079, 100778, 34680, 26804, 115360, 27776,
    104073, 94833, 326, 199444, 524, 53393, 217462, 100809, 42672, 112082, 163745, 107176, 34571,
    150291, 161315, 69365, 42841, 150259, 94297, 161255, 104095, 94194, 27294, 157844, 150274,
    49219, 221346, 157857, 217530, 52631, 161272, 100967, 52796, 160690, 107194, 220325, 49345,
    94961, 94715, 205625, 45356, 49433, 125610, 161401, 160810, 205853, 12043, 104170, 193448,
    49368, 39354, 221057, 168385, 1368, 70777, 150469, 11713, 221043, 46070, 193410, 160771,
    11256, 39033, 220360, 45925, 104402, 101594, 49646, 114912, 80128, 150406, 49146, 11384,
    52924, 101232, 28345, 70520, 95368, 158121, 46697, 189541, 161336, 49717, 989, 107120, 150459,
    189508, 27735, 43827, 39331, 217572, 158378, 193490, 95511, 199788, 150630, 70643, 80160,
    112043, 52705, 28056, 11128, 35100, 151064, 115881, 150868, 108874, 168472, 158294, 104609,
    37983, 1726, 128736, 158159, 188263, 104583, 220403, 123544, 13915, 167334, 110036, 159496,
    98128, 68814, 104427, 12202, 150794, 39394, 94616, 12067, 46709, 189646, 114935, 220468,
    152143, 158465, 2004, 220161, 14901, 221363, 151528, 50605, 162101, 40165, 221385, 189775,
    127463, 82624, 167472, 53118, 14481, 151801, 160996, 167550, 159482, 218426, 158831, 30278,
    167612, 4889, 29205, 45591, 159571, 152111, 150733, 158211, 150956, 1517, 150859, 28374,
    150820, 158256, 95406, 193470, 158414, 39140, 112372, 95425, 158959, 80989, 116033, 13524,
    61841, 198303, 36136, 49734, 167278, 198353, 197628, 3926, 54850, 159036, 167071, 112439,
    166830, 167087, 2883, 151199, 167292, 96480, 221404, 62297, 151503, 158580, 169949, 152193,
    158681, 160928, 105354, 14335, 168443, 31112, 95961, 159176, 167411, 160973, 218270, 112721,
    96749, 17911, 17923, 194153, 160984, 105429, 128907, 115087, 74443, 50797, 217874, 97952,
    218018, 109021, 152488, 68714, 110176, 159395, 221218, 41119, 152542, 105076, 167231, 195338,
    196624, 221423, 152622, 30252, 161458, 221437, 38528, 63652, 161621, 193641, 30455, 153556,
    55525, 104734, 152975, 152988, 30497, 152997, 153008, 153040, 74136, 163962, 29254, 217734,
    140314, 128724, 151009, 150985, 64958, 49591, 11761, 218181, 221453, 193897, 221471, 170671,
    188317, 193962, 130366, 40667, 221475, 35519, 221497, 209056, 67146, 13779, 151101, 29617,
    167036, 159117, 193600, 160835, 169255, 189337, 52839, 50073, 195868, 13180, 72024, 49780,
    152173, 168917, 12523, 49708, 221189, 151389, 72178, 168570, 152238, 140633, 159197, 168937,
    151616, 151645, 163632, 196177, 167462, 140712, 4129, 162190, 195425, 74450, 5422, 152441,
    159284, 16782, 159319, 193770, 50932, 153321, 137406, 125908, 197686, 48997, 5475, 16992,
    196221, 113285, 167508, 105061, 151830, 168638, 158785, 4717, 159466, 167522, 28626, 152595,
    55922, 50208, 110252, 209310, 36637, 153353, 151971, 190460, 101475, 97139, 39823, 152947,
    163278, 40489, 30482, 17649, 85472, 158875, 17686, 5199, 74586, 98434, 195463, 221515, 221534,
    144631, 181882, 181912, 171384, 221551, 190734, 221559, 18535, 113768, 194477, 221568, 195506,
    5689, 194497, 220579, 221591, 221602, 221618, 218737, 221639, 221657, 221665, 209844, 182259,
    194537, 182274, 218817, 221687, 171734, 114066, 19490, 32232, 206968, 221701, 221720, 221733,
    221755, 195587, 57570, 220619, 220626, 221773, 167690, 20635, 159620, 153717, 221274, 187227,
    161068]
private theorem eq22c0 : m14 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [154202, 161653, 154245, 167823, 167875, 41750, 221311, 154518, 194819, 58642, 154590, 167911,
    161669, 168751, 8039, 159963, 155056, 211300, 155146, 155163, 155202, 76232, 167927, 167938,
    167983, 168754, 221776, 168034, 168781, 23371, 221801, 194985, 155773, 155890, 121109, 37263,
    163541, 90662, 168115, 219511, 221823, 156190, 77158, 33787, 220739, 186347, 114757, 221824,
    160167, 219600, 169315, 221845, 156780, 168183, 77702, 43476, 221868, 134392, 221887, 42314,
    221896, 160268, 47968, 52155, 160347, 160395, 221905, 165637, 221014, 220006, 168854, 25650,
    52293, 221928, 221942, 161202, 160602, 169378, 161777, 37485, 175586, 157521, 157597]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m14 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [9, 54, 10040, 27193, 66777, 34534, 27224, 129712, 27096, 477, 208490, 45761, 45783, 199482,
    69342, 221952, 199459, 80121, 193343, 139933, 1566, 220345, 128543, 94347, 10369, 27704,
    53498, 11673, 26704, 220376, 158398, 199606, 221977, 95046, 221988, 168426, 157878, 28662,
    196117, 199745, 222012, 80034, 159090, 94474, 107817, 222028, 28229, 1835, 36020, 42749, 812,
    217600, 2367, 200012, 222034, 3763, 217752, 217661, 81850, 200153, 13895, 17766, 222063,
    151693, 152078, 205465, 30702, 49904, 11990, 195349, 28358, 68523, 105254, 158928, 49999,
    150940, 217599, 217636, 149113, 39888, 30789, 12361, 3834, 81837, 206432, 14832, 72921, 16391,
    158328, 209105, 2899, 67421, 30940, 220558, 96009, 105479, 201263, 4475, 200509, 31496,
    222074, 15647, 218543, 218599, 218666, 218707, 209744, 222082, 209909, 202636, 222104, 159632,
    219202, 154147, 166890, 45679, 222115, 222129, 99266, 219458, 222157, 59847, 156042, 203642,
    222169, 24194, 44522, 24356]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -5, 8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [49203, 53380, 63080, 54, 26644, 52583, 34534, 27193, 45783, 45761, 10369, 1566, 53498, 104351,
    11673, 53888, 168426, 49257, 150379, 168406, 196117, 11582, 26704, 150682, 39458, 108301,
    39606, 100746, 157874, 10289, 112153, 69444, 158398, 28229, 81850, 158176, 70871, 28358,
    222176, 71052, 49999, 150940, 158029, 160875, 104156, 12820, 158328, 2790, 151149, 17766,
    72967, 13217, 169207, 152185, 217688, 151693, 31496, 115153, 117294, 49865, 28662, 36020,
    105254, 80458, 158928, 1224, 107890, 81837, 54262, 14832, 13895, 108915, 159090, 13972,
    161888, 164442, 200202, 151164, 2899, 67421, 95842, 168496, 54902, 168549, 17817, 151558,
    46436, 222194, 17851, 16473, 178991, 96009, 105479, 65446, 162284, 4475, 151739, 125968,
    151783, 41141, 98089, 168651, 83705, 152014, 16127, 218154, 152078, 74663, 154147, 166890,
    21506, 45679, 58590, 51419, 219458, 156042, 222214, 165369, 24194, 44522, 168836, 222232,
    168168, 221331, 51933, 157157, 160615, 157665]
private theorem eq24 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, -7, 8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [69623, 54, 63080, 53380, 166777, 27096, 34534, 78854, 205445, 69697, 208490, 45761, 208145,
    94386, 10289, 196123, 139933, 53498, 70831, 53888, 168406, 80121, 124455, 94474, 199231,
    112153, 163052, 196137, 193343, 157878, 38894, 107817, 158002, 196086, 142187, 195258, 109447,
    217661, 72967, 102228, 196100, 169228, 205835, 36020, 95046, 108888, 222254, 830, 200012,
    217752, 199801, 220796, 200912, 12820, 200153, 221167, 209496, 209565, 217688, 205755, 222268,
    36453, 222286, 221107, 152014, 152078, 112521, 49904, 70807, 195349, 158901, 80458, 71077,
    71052, 107890, 217599, 217600, 222303, 109348, 70444, 80698, 170153, 196063, 103435, 81222,
    206432, 200174, 72921, 209105, 95842, 30940, 4040, 168496, 168549, 167368, 193727, 218303,
    96009, 105479, 221202, 201263, 4475, 73805, 113266, 84893, 98089, 117294, 195445, 113588,
    218543, 222306, 6197, 209909, 179661, 219202, 222323, 194866, 220715, 219458, 220984, 168132,
    165369, 91505, 222342, 221339, 222355, 169330, 210505, 100206, 157159, 169368, 222382]
private theorem eq25 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -5, 8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63080, 53380, 26597, 166777, 52583, 27096, 34536, 78854, 78773, 100828, 69697, 94386, 26916,
    10369, 94923, 104351, 27930, 166948, 27704, 163052, 53888, 100746, 112153, 168406, 104379,
    48527, 157874, 94474, 199231, 163818, 196123, 39606, 124455, 10289, 129525, 69444, 79721,
    195258, 95046, 150682, 108301, 81850, 169196, 189746, 151693, 28662, 28229, 195349, 105254,
    71052, 222012, 160875, 36229, 12820, 151149, 72967, 128848, 13217, 169207, 152275, 189900,
    221107, 152014, 117294, 193339, 112521, 49904, 158901, 70831, 115825, 80458, 71077, 150940,
    107890, 70444, 80928, 80698, 147357, 103435, 158999, 81222, 168493, 206432, 14832, 13972,
    151164, 67421, 95842, 16403, 222387, 168496, 168549, 82437, 151558, 167368, 170753, 117539,
    193727, 178991, 72395, 109568, 96009, 195414, 221202, 169272, 222402, 125968, 151783, 105665,
    41141, 98089, 38430, 222074, 194275, 83705, 82690, 218096, 98338, 195445, 152078, 168961,
    43348, 113588, 222425, 113786, 222441, 222104, 191456, 161052, 219202, 88122, 45679, 76020,
    109118, 194866, 168082, 195045, 156042, 220984, 168132, 165369, 222232, 168168, 222355,
    169330, 169107, 92566, 78344, 157157, 107733, 169355, 169368, 222382, 157665]
private theorem eq26 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, -7, 8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [93889, 69613, 102997, 114805, 52, 69621, 157736, 78794, 157775, 139839, 199372, 199379, 143,
    208490, 69986, 27096, 69755, 10495, 69782, 208113, 42672, 365, 43672, 139302, 78956, 198429,
    115360, 208474, 103046, 205445, 139332, 79137, 157777, 69664, 127352, 161233, 69816, 222450,
    94961, 103187, 205528, 222475, 95445, 161472, 129165, 103153, 210881, 222486, 205573, 193396,
    70151, 222504, 95046, 128614, 222520, 42972, 70345, 70367, 222536, 221047, 127275, 222551,
    210762, 79915, 45971, 222566, 44693, 205562, 168429, 222589, 79566, 94545, 79579, 208525,
    79866, 96119, 158096, 95409, 150772, 70965, 107959, 80359, 101605, 38112, 1321, 158959, 1236,
    209421, 193490, 70805, 189537, 11415, 70744, 3725, 35072, 125791, 72772, 28228, 163806, 95221,
    161336, 193470, 208824, 167015, 100977, 161492, 158211, 139351, 101594, 158244, 205696,
    140328, 161414, 103390, 95548, 205853, 205885, 28431, 147238, 29254, 196003, 3701, 52890,
    222596, 206345, 81222, 206399, 222609, 222625, 96533, 142966, 217686, 222644, 36355, 222671,
    72086, 222674, 56140, 206753, 112847, 210812, 126339, 186444, 14644, 117206, 222703, 131392,
    17649, 137673, 163653, 212705, 168676, 153606, 98431, 46156, 205923, 147288, 221463, 147300,
    12679, 222716, 222724, 222747, 222755, 2512, 193544, 222776, 71568, 222788, 109517, 200987,
    209467, 193554, 222803, 101750, 71253, 71269, 116254, 186905, 74292, 200160, 68624, 222818,
    201627, 177962, 159069, 222840, 206488, 221153, 193600, 209496, 222861, 71349, 159126, 164463,
    84390, 194068, 200289, 163149, 128817, 209538, 211877, 209565, 167334, 127005, 130464, 222870,
    187767, 96621, 206617, 137045, 212451, 222884, 101958, 130665, 95976, 101980, 166841, 222908,
    83294, 222917, 198598, 152386, 111638, 189820, 127328, 222929, 222947, 143976, 222960, 222987,
    223007, 139467, 223016, 223024, 101459, 126208, 73699, 223052, 132378, 153466, 36791, 51121,
    110306, 209367, 205798, 139141, 208549, 55463, 206108, 103826, 4968, 223064, 147576, 74057,
    85496, 201457, 206169, 201503, 223082, 223096, 206184, 5127, 54738, 194350, 74136, 74158,
    98384, 66632, 113576, 66428, 35466, 218181, 46131, 200768, 12611, 223107, 223120, 223144,
    140222, 197458, 189703, 147440, 209442, 3823, 211662, 223160, 187060, 14812, 223172, 206410,
    223194, 223209, 223225, 159038, 71718, 223238, 185772, 211689, 206473, 211706, 179447, 209105,
    178053, 200202, 160904, 161926, 14055, 29754, 222056, 168520, 223260, 54479, 3026, 209534,
    223267, 158605, 223288, 201185, 206515, 128658, 158616, 125818, 223303, 208287, 72129, 223327,
    220828, 151586, 151608, 189353, 223331, 29917, 223347, 176067, 136788, 111908, 212504, 178984,
    112782, 35715, 180948, 223369, 223378, 140729, 96876, 96887, 223406, 223419, 72465, 3136,
    4204, 223432, 102155, 44296, 140425, 16826, 190476, 212652, 223442, 211177, 38483, 85345,
    109964, 210795, 158858, 223457, 73974, 193641, 200656, 223482, 17633, 200734, 97197, 223502,
    49851, 168946, 193864, 223510, 223520, 209020, 198299, 205716, 223551, 223553, 223569, 167051,
    223592, 55660, 223615, 200266, 158568, 128850, 223630, 223645, 223653, 131592, 46866, 217816,
    14372, 162136, 96716, 96728, 167165, 97895, 72435, 181431, 44350, 56231, 197785, 213012,
    221240, 213074, 223664, 223690, 98638, 213121, 223706, 223717, 223741, 197848, 223755, 218698,
    223767, 223787, 223796, 148010, 223811, 223831, 223855, 218707, 223856, 127934, 223887,
    133678, 223898, 223913, 133695, 223928, 202309, 213742, 223942, 223965, 223975, 223990,
    224006, 209924, 208561, 224021, 224040]
private theorem eq27c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [118685, 224062, 224068, 224086, 202384, 224097, 207053, 224121, 114237, 224131, 20059, 224154,
    126554, 213843, 202512, 224175, 148301, 221701, 224181, 224196, 207137, 224214, 207161,
    207188, 207207, 224227, 87597, 214038, 224254, 191487, 214062, 195606, 224261, 224281, 224300,
    182821, 87733, 224305, 224329, 224342, 153702, 74709, 214152, 224358, 224383, 224388, 224409,
    224426, 224437, 214266, 224463, 224467, 166481, 224493, 191580, 74850, 224511, 196327, 224515,
    224539, 224551, 196908, 224570, 74965, 224587, 224604, 224622, 119131, 88032, 224628, 224651,
    99012, 224658, 164903, 224681, 224697, 214387, 224708, 224734, 119260, 58052, 224745, 191870,
    224757, 224777, 224791, 224811, 224829, 21991, 224843, 224857, 224878, 22036, 47533, 224881,
    224907, 224927, 224936, 214708, 224955, 207497, 58896, 224973, 220952, 219287, 22238, 203218,
    224988, 168725, 120075, 7994, 225001, 192403, 225016, 75860, 225034, 225046, 33312, 215034,
    225069, 225074, 225102, 225109, 225121, 211301, 225142, 194855, 76095, 225154, 225180, 215181,
    76179, 225189, 225203, 225220, 225246, 76273, 225250, 225266, 225292, 225306, 225326, 114506,
    225332, 225358, 225360, 225390, 225398, 225421, 225424, 225448, 225471, 207741, 207748,
    225480, 204145, 225488, 99814, 225507, 208593, 225521, 225537, 156443, 207792, 216117, 225553,
    225578, 165518, 225599, 225609, 186333, 210473, 225617, 114738, 225636, 77458, 216327, 225648,
    225675, 225694, 216363, 225701, 225717, 225738, 216416, 121820, 219643, 225755, 225767,
    225783, 77702, 24849, 225800, 219731, 225811, 225836, 225846, 225856, 225884, 225893, 225914,
    225920, 225951, 225963, 225983, 225994, 226011, 226029, 226040, 226052, 226071, 226095,
    226099, 141796, 204726, 139770, 226122, 207891, 226132, 61241, 226159, 207967, 122658, 226173,
    226177, 26112, 226199, 205009, 226210, 226238, 210607, 226254, 93501, 226260, 226278, 226298,
    205105, 226308, 226323, 211407, 38721, 226339, 226365, 226381, 208630, 149877, 226384, 148633,
    226403, 26484, 226419, 208059, 226446, 157662]
private theorem eq27c450 : m27c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [66870, 63943, 160678, 26632, 166777, 195207, 157758, 142046, 94126, 226455, 136231, 125527,
    45761, 100678, 100828, 69833, 94020, 208497, 10448, 68215, 94370, 64480, 161, 157840, 108727,
    69362, 208145, 53393, 199444, 205584, 385, 27219, 123069, 64673, 142071, 10205, 44620, 48520,
    193312, 345, 49441, 115684, 68308, 211461, 52768, 226472, 10609, 79204, 222028, 198481, 79934,
    226494, 11466, 128582, 70215, 123164, 139370, 112271, 199497, 70329, 80121, 205635, 26828,
    70730, 28432, 199641, 199540, 69726, 205425, 217478, 70955, 211480, 10975, 94167, 95406, 960,
    226505, 208696, 79737, 205538, 79691, 11162, 11990, 150816, 36004, 158414, 222176, 70641,
    115702, 175779, 35963, 44054, 1604, 35099, 158901, 199745, 1186, 113456, 70757, 70918, 161508,
    158036, 193877, 64906, 70613, 63205, 147433, 97385, 218202, 130399, 116287, 206578, 109767,
    161942, 201717, 14366, 128912, 200599, 47107, 226524, 226528, 206091, 1380, 129980, 129924,
    158231, 196117, 147418, 206234, 64887, 226558, 124516, 199772, 199788, 35271, 28135, 193897,
    5312, 177382, 97372, 193971, 140598, 197575, 46278, 2550, 127743, 226564, 12841, 3927, 14833,
    164030, 82288, 83008, 226590, 200322, 206539, 81526, 72119, 143137, 147647, 226592, 226623,
    130624, 40828, 127294, 73347, 226633, 211990, 226640, 226657, 73464, 226686, 73567, 98001,
    159330, 102278, 118130, 132474, 206774, 144427, 218466, 226691, 200637, 226717, 132671,
    131332, 205818, 56214, 137622, 137647, 200713, 149094, 200760, 226735, 208313, 142821, 53992,
    80374, 1636, 205835, 70977, 200802, 68403, 117372, 205914, 2455, 101650, 210968, 116666,
    226739, 200072, 206259, 2528, 139391, 205731, 200089, 196063, 200936, 226755, 189192, 97533,
    196169, 96331, 159077, 226777, 209125, 158542, 2144, 199864, 226785, 209160, 81352, 14910,
    116716, 2898, 201115, 199916, 178847, 226809, 107923, 35612, 30940, 16408, 226830, 208929,
    74321, 83038, 81442, 66513, 17810, 226842, 71456, 226860, 206594, 209591, 81590, 74336, 95592,
    103789, 220536, 226874, 226894, 74371, 218001, 226907, 130755, 226923, 131889, 96818, 105479,
    152429, 97884, 226931, 66554, 130784, 73683, 73720, 226958, 85271, 143609, 124995, 206071,
    199936, 65706, 226965, 206791, 206822, 65730, 117911, 137648, 74075, 131425, 5114, 74091,
    16335, 206841, 206856, 97216, 167647, 198827, 226989, 5687, 196825, 227003, 227021, 227032,
    227040, 227067, 98768, 227078, 202290, 227093, 57415, 202368, 207066, 207102, 227112, 210831,
    227135, 191455, 207270, 207287, 202744, 227138, 227158, 227178, 227196, 227212, 227216,
    227240, 227256, 227277, 227291, 75146, 227296, 75155, 191764, 162553, 227319, 227333, 7255,
    227357, 119895, 119913, 203045, 203100, 227373, 203137, 208397, 227380, 120364, 173500,
    227407, 227417, 227428, 227452, 227471, 215307, 227485, 227493, 227507, 121318, 227529,
    204136, 227538, 134463, 227553, 216505, 227580, 122018, 134648, 227589, 227609, 219817,
    227617, 227636, 122186, 227659, 135735, 135748, 210858, 227670, 227684, 227706, 227724,
    207983, 205084, 207995, 205152, 205222, 122897, 205237, 227741, 205256, 136099, 26428, 227759,
    227773, 208086, 227787, 208103, 227792]
private theorem eq28 : m27 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 3, 4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [26576, 28, 37528, 63081, 774, 34717, 37591, 125124, 79026, 199408, 208173, 10011, 140005,
    205408, 37746, 11335, 28023, 89, 11483, 208140, 49566, 68359, 103401, 296, 321, 196137,
    208201, 37992, 10166, 196086, 208184, 64958, 161365, 68327, 227817, 227825, 56197, 70885,
    150847, 71064, 1444, 29270, 196100, 125771, 158121, 1654, 227841, 1795, 1339, 217752, 136538,
    67083, 200878, 117404, 161545, 55677, 116367, 149157, 13290, 73090, 144462, 227859, 74033,
    50345, 227876, 5257, 206216, 84318, 227888, 227913, 227926, 208381, 60374, 178902, 207788,
    227949, 208428, 146910, 148918, 122774, 227962]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 7, 8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [26576, 28, 774, 157806, 37591, 34717, 199435, 140005, 199403, 199408, 10011, 89, 100727, 37746,
    205408, 11335, 28023, 49566, 296, 68359, 205392, 64502, 321, 157820, 64958, 1339, 29270,
    150893, 158121, 169228, 37983, 68327, 199708, 1889, 144392, 56197, 1514, 1444, 196086, 158256,
    1654, 1712, 200878, 197628, 161545, 2260, 167346, 97660, 130266, 190280, 227969, 85281,
    144462, 200644, 35807, 84318, 227989, 227913, 202679, 203200, 146910, 204960, 228007]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 5, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat := [9943]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 7, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [9943]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 5, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [166777, 10011, 142046, 64502, 108727, 94126, 34534, 34717, 69701, 157840, 63975, 100678, 345,
    69761, 208668, 26705, 100727, 150295, 157806, 94452, 208653, 150259, 64673, 100828, 199403,
    53393, 199444, 94216, 10205, 48520, 161805, 195240, 150348, 140005, 193343, 168385, 10882,
    193312, 176830, 228025, 80121, 70329, 147180, 211480, 226505, 205673, 79607, 189483, 960,
    150533, 150458, 228040, 11014, 228055, 199540, 112162, 217572, 678, 68523, 95033, 10986,
    126948, 28023, 195349, 1636, 199643, 830, 11466, 79691, 158901, 150816, 198145, 208846,
    189554, 217599, 158036, 151064, 150893, 29297, 28432, 37716, 80215, 139898, 158002, 189305,
    196123, 158121, 36004, 226558, 199788, 11814, 70918, 150712, 11162, 1604, 11990, 199745,
    193877, 169228, 37983, 217600, 164030, 97660, 168570, 47107, 55525, 228077, 30591, 150792,
    196100, 158406, 115904, 208767, 199737, 218202, 2483, 200072, 228091, 158465, 206432, 95739,
    209474, 218209, 16391, 82288, 163422, 81526, 228099, 209210, 171145, 176143, 109568, 195425,
    200599, 206071, 113456, 226691, 136911, 200637, 211025, 55519, 50345, 228117, 5199, 228130,
    70789, 196086, 158256, 95406, 64971, 193897, 68403, 5312, 177382, 220796, 228146, 228165,
    208875, 211081, 112641, 200912, 206308, 103435, 71586, 206361, 71294, 96331, 159077, 158542,
    199864, 226785, 151183, 228177, 162061, 198537, 228207, 117451, 210979, 167296, 228223,
    211567, 201699, 143136, 72145, 209615, 81590, 228227, 220524, 220536, 218244, 143192, 180864,
    228255, 228269, 228281, 31226, 152326, 226637, 226657, 139441, 97905, 50787, 217874, 98001,
    147748, 4332, 228295, 200614, 199950, 209693, 206791, 137573, 65730, 205818, 56214, 228308,
    117911, 137647, 137662, 84188, 199724, 35933, 70991, 160810, 71054, 147433, 14719, 169820,
    13456, 200012, 200035, 200847, 13525, 2455, 228327, 101650, 116666, 147354, 209054, 206278,
    2528, 200089, 196063, 96303, 12841, 52941, 200153, 197628, 228345, 161547, 97533, 3955, 55626,
    158328, 2755, 209125, 2144, 160835, 81352, 46188, 200234, 36311, 178847, 208915, 30940,
    208929, 217963, 81442, 43104, 72055, 158643, 152193, 103733, 209591, 201235, 130266, 130624,
    130651, 226874, 95601, 228358, 123726, 159244, 218001, 31256, 194153, 228373, 228392, 131889,
    96818, 105479, 123408, 116931, 3104, 66554, 97947, 221202, 169272, 152441, 152905, 85365,
    228414, 209388, 228426, 41293, 72715, 35807, 149095, 31961, 5216, 74177, 97216, 218654,
    218666, 218680, 5687, 196825, 56685, 196836, 56754, 227040, 213279, 202290, 211234, 145935,
    228433, 207102, 228461, 209973, 202558, 228464, 228495, 227112, 210004, 182670, 210040,
    191456, 228500, 207270, 214187, 227202, 228512, 228536, 228552, 228570, 228578, 228598,
    228618, 228630, 191706, 75155, 162553, 194782, 228641, 227319, 228658, 203045, 203100, 165117,
    228676, 203137, 89160, 210212, 154920, 187919, 8014, 159944, 8094, 203336, 228698, 8148,
    219378, 228706, 219415, 228732, 227452, 228749, 228758, 228773, 121297, 210843, 210453,
    211361, 77158, 165945, 228788, 77413, 228815, 134096, 100169, 228820, 216497, 92009, 228835,
    228857, 228877, 228881, 219861, 216745, 122104, 219875, 216778, 228907, 227636, 228916,
    122186, 228934, 204933, 228948, 210628, 228007, 228970, 207983, 207995, 168294, 210661,
    228984, 157537, 210697, 229007, 169143, 229009, 168357]
private theorem eq33 : m27 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, 4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [26576, 28, 66870, 63943, 160678, 195207, 157758, 10448, 37591, 69833, 104073, 52768, 142071,
    208497, 68327, 321, 157820, 229034, 112271, 199435, 210772, 205635, 10975, 208696, 199675,
    69726, 10143, 69362, 68359, 210741, 199497, 79934, 49441, 199708, 205538, 49566, 27219, 94370,
    29270, 70730, 45174, 1444, 128582, 65245, 132474, 201402, 131332, 74009, 199408, 1348, 95238,
    80374, 70613, 142803, 28256, 151027, 28573, 1726, 35270, 28135, 222176, 169233, 1339, 97372,
    81023, 1889, 193971, 140598, 30813, 206259, 197575, 2004, 14833, 201115, 199918, 2260, 81377,
    28970, 83008, 200322, 71456, 72186, 158343, 190280, 206774, 144427, 206091, 206822, 199981,
    101518, 31934, 98768, 207035, 57411, 202368, 20140, 119895, 210202, 89256, 227501, 34177,
    135748, 210858, 227670, 208030, 205237, 205256, 185569]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 3, 8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [127256, 27033, 69362, 157758, 142071, 161, 38824, 37591, 10319, 125527, 10448, 104073, 27132,
    136231, 161385, 199435, 157937, 45174, 79022, 107779, 124455, 27440, 199408, 208145, 128495,
    80003, 27776, 210935, 49952, 229034, 112202, 103141, 161255, 210772, 1444, 95238, 49610, 1186,
    158159, 150471, 69726, 157820, 199504, 217478, 107194, 217636, 229043, 210870, 210741, 211461,
    199497, 49441, 53942, 229063, 205835, 1726, 95425, 115702, 11713, 128582, 158580, 68359,
    125610, 1348, 168453, 163833, 42865, 169233, 158523, 209074, 209160, 81377, 71917, 206574,
    12598, 105369, 167434, 229082, 55831, 218018, 132474, 208944, 131332, 74009, 229100, 200760,
    113563, 70929, 112521, 43690, 70520, 70532, 196137, 70613, 28573, 35270, 200802, 112389,
    193943, 189984, 142907, 116682, 40632, 194000, 80727, 221130, 114966, 2004, 2684, 68595,
    198205, 29617, 38026, 209144, 169255, 201115, 164105, 5349, 195310, 83038, 50605, 229116,
    72186, 167393, 229132, 95592, 44239, 160973, 130755, 196177, 211990, 73466, 140393, 196207,
    167474, 113184, 130825, 218324, 190280, 211139, 171045, 65245, 211154, 83997, 144427, 226528,
    206091, 199981, 201432, 30433, 40489, 51206, 140569, 136918, 63495, 51242, 51257, 124575,
    74262, 197827, 207035, 202382, 202446, 211270, 197895, 229151, 202679, 87758, 229152, 153767,
    229170, 154004, 102645, 227333, 210202, 229185, 99191, 186144, 210224, 8039, 75827, 120364,
    192554, 178897, 229205, 156530, 204372, 134094, 103991, 156764, 229216, 229245, 219791,
    227609, 219817, 25239, 229257, 210579, 211383, 163014, 205237, 205256]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 1, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [9943]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 3, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [9943]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 1, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [9943]
private theorem eq38 : m27 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 3, 4) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 24 30 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [9943]
private theorem eq39 : m27 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 1, 4) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [166777, 63080, 114807, 157775, 63975, 78854, 69697, 69722, 193343, 94386, 157844, 193312,
    104073, 100678, 128495, 27096, 157937, 79182, 161216, 199372, 208668, 34534, 195240, 150259,
    157791, 199191, 107779, 42672, 365, 10319, 161255, 163745, 94452, 45356, 124455, 68238, 94474,
    79198, 163052, 217512, 199231, 79354, 210870, 150348, 94715, 217478, 115547, 205476, 229276,
    107194, 210772, 198481, 168385, 100853, 188221, 199497, 193396, 70147, 39019, 158244, 125610,
    94961, 151064, 198145, 199724, 158002, 158378, 112521, 189305, 42865, 80283, 189503, 27735,
    70710, 195349, 94616, 95548, 49954, 163791, 107120, 80003, 34903, 35156, 37902, 108888,
    150502, 150792, 70831, 95238, 101594, 205835, 158276, 112202, 175784, 129465, 150487, 112162,
    79573, 196041, 142093, 150426, 205625, 158211, 158901, 70609, 211511, 95046, 150664, 70379,
    166948, 830, 108301, 79763, 115881, 196100, 196123, 70520, 158418, 195258, 217599, 221043,
    217572, 107261, 211494, 109436, 101232, 11618, 38112, 11170, 150406, 100956, 70871, 196086,
    169228, 104609, 71077, 229280, 128724, 108809, 150630, 150712, 193490, 193879, 226558, 112325,
    95507, 150533, 71519, 70807, 150762, 158131, 11415, 70634, 128744, 95425, 115904, 161365,
    180497, 130094, 81650, 228146, 209034, 197468, 200089, 211081, 112641, 229302, 209467, 71611,
    38227, 168528, 223303, 105369, 167385, 1236, 196145, 193897, 193924, 189628, 229319, 193962,
    220796, 148748, 198665, 148773, 189712, 200954, 221130, 200975, 206345, 81222, 194039, 186366,
    196173, 161454, 223238, 163871, 151296, 201035, 220504, 39741, 169255, 160904, 166264, 229331,
    151475, 221404, 221363, 167317, 167334, 169207, 151519, 127005, 229350, 228099, 229371,
    161949, 201235, 229116, 12598, 152216, 151586, 72178, 168570, 188263, 188285, 200020, 116076,
    81743, 116682, 193524, 229377, 229400, 229409, 229429, 103435, 206361, 175861, 223172, 161547,
    116254, 95739, 221141, 193580, 55626, 71774, 193595, 197478, 2821, 178956, 217778, 229445,
    220161, 2858, 2864, 107202, 151183, 180016, 151199, 180622, 229463, 229472, 168496, 112465,
    151459, 195310, 13201, 158580, 28984, 72084, 140258, 142147, 143136, 96649, 223319, 167393,
    229496, 228227, 95961, 15038, 180864, 160973, 101958, 205957, 229514, 229533, 130926, 229548,
    229560, 151783, 229573, 139516, 221218, 152542, 229586, 151850, 170459, 152590, 229603,
    152622, 153339, 29081, 56420, 218420, 108860, 126328, 152864, 226954, 199950, 226528, 220862,
    212432, 217906, 228414, 17504, 229621, 40489, 73993, 194312, 113542, 212705, 228165, 196063,
    229633, 223194, 198227, 221167, 14014, 36311, 199258, 72994, 208915, 195868, 196079, 128833,
    82369, 168917, 152193, 229657, 209615, 170753, 168579, 111873, 220524, 44239, 229671, 109834,
    171145, 72296, 95601, 83131, 101990, 229692, 164528, 83294, 72395, 194153, 152372, 109568,
    16666, 195425, 3102, 97905, 3136, 221202, 169272, 222402, 159284, 159319, 167474, 229701,
    229714, 73805, 72598, 115131, 130960, 196221, 198375, 118109, 159425, 44906, 105089, 229733,
    196226, 189365, 3337, 229755, 169295, 218385, 193819, 85012, 151944, 229762, 221107, 190460,
    229776, 161458, 229793, 152017, 229813, 229838, 229846, 153453, 55366, 211154, 17435, 206753,
    196641, 229870, 206091, 140983, 211025, 226965, 212099, 137573, 132693, 124775, 129505,
    193643, 55525, 72715, 117911, 51223, 152997, 124790, 97197, 72760, 194000, 52996, 105390,
    229879, 130651, 193727, 29939, 229895, 228269, 229917, 196177, 229929, 116482, 176143, 74397,
    96009, 195414, 140393, 143377, 229942, 218018, 193759, 101459]
private theorem eq40c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [152465, 140425, 130825, 170405, 149967, 50954, 147496, 229958, 212749, 41119, 4717, 98059,
    167231, 196624, 222074, 200556, 152593, 190212, 201369, 98153, 221437, 229981, 201389, 229998,
    97003, 17348, 230005, 152905, 51121, 83997, 210812, 98304, 230019, 199981, 4937, 98338,
    228310, 117294, 195445, 63495, 149095, 141083, 193864, 196245, 153614, 199984, 74210, 74586,
    74262, 163960, 30849, 167005, 223288, 217715, 153105, 189820, 123408, 116931, 176144, 74443,
    198728, 40272, 98001, 212540, 230036, 194275, 230050, 97040, 30591, 5127, 112899, 113563,
    230079, 102374, 102393, 199274, 98438, 194372, 221515, 221534, 230084, 230098, 144664, 198788,
    195479, 171415, 18335, 230126, 230141, 230157, 181954, 230167, 198397, 113768, 198831, 230179,
    221240, 198843, 144861, 213074, 230207, 194497, 198863, 198878, 118442, 198889, 230213,
    230228, 230246, 222306, 213217, 230258, 150171, 56794, 230279, 213279, 230301, 230319, 230326,
    230342, 230355, 107586, 221628, 230378, 230388, 56819, 230401, 218757, 230421, 220905, 213329,
    86530, 230433, 230449, 86611, 230479, 86624, 209803, 230481, 86726, 209864, 188658, 201953,
    230504, 111731, 182274, 218835, 221685, 201978, 145455, 218878, 230512, 230533, 86931, 133531,
    198912, 230554, 171833, 230565, 114066, 114105, 206968, 195569, 230580, 230605, 102471, 98710,
    230613, 230632, 223885, 230644, 223990, 98784, 145945, 230666, 213806, 202446, 218988, 219017,
    230674, 230692, 230704, 230729, 230745, 228495, 230763, 171907, 220924, 57570, 197895, 230776,
    6692, 230795, 207188, 213976, 207207, 230815, 87611, 230830, 191422, 172046, 191456, 194688,
    230846, 191491, 196319, 230857, 230878, 74684, 230895, 221274, 230905, 153767, 230920, 230939,
    214225, 195920, 196327, 230952, 230971, 161058, 230986, 219202, 231005, 75088, 228630, 231015,
    154004, 75127, 231024, 231053, 231065, 231076, 231089, 199011, 231118, 75263, 227319, 231124,
    224791, 187880, 231146, 231158, 231179, 231198, 110720, 231200, 231230, 32741, 167846, 231238,
    231252, 195953, 88448, 199037, 231272, 231287, 231300, 75613, 231318, 191999, 115292, 231328,
    231358, 114382, 220642, 202780, 231370, 231384, 231393, 231423, 231435, 231441, 179698,
    221311, 231460, 231479, 162584, 231499, 214544, 177667, 154590, 207386, 167889, 180093,
    231504, 7854, 231534, 231539, 231557, 231573, 231588, 103929, 22036, 231615, 99109, 231620,
    224907, 231643, 231648, 231676, 214724, 231691, 99191, 231707, 210212, 186952, 183703, 231723,
    154893, 154899, 231743, 51492, 154972, 214888, 214904, 188852, 192372, 7956, 203269, 214938,
    231754, 161669, 75827, 231761, 231789, 231796, 192481, 76020, 203382, 231813, 231831, 8291,
    231852, 231868, 231875, 231900, 197080, 231912, 76189, 128183, 99337, 231930, 228728, 225203,
    76355, 227452, 108190, 215313, 129606, 228773, 76421, 173671, 168781, 231945, 231953, 194939,
    220966, 231976, 231988, 221801, 169301, 194961, 194985, 155803, 232005, 203506, 232022,
    232044, 41943, 232053, 76983, 121109, 77055, 232064, 195028, 203609, 232084, 210362, 232099,
    232120, 90662, 195060, 192928, 220984, 215744, 198121, 222214, 184437, 232138, 184459, 184475,
    232149, 203739, 193031, 9419, 232169, 111062, 232179, 232197, 232212, 232232, 232240, 232262,
    184657, 232286, 232293, 232315, 204053, 91165, 232320, 193130, 232350, 232358, 91285, 210453,
    219552, 197250, 232370, 232389, 207792, 232414, 216101, 216137, 9516, 232417, 156481, 196372,
    211361, 232438, 216153, 216169, 91429, 232457, 195172, 232474, 69306, 232487, 232505, 222342,
    225617, 204315, 232526, 220720, 232537, 232552, 9860, 232561, 225679, 232590]
private theorem eq40c450 : m40c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1,
  0) c40c450 = m40c450 := by decide +kernel
private noncomputable def c40c900 : List Nat :=
  [162800, 169315, 91819, 156697, 77600, 232604, 77626, 232617, 77650, 232627, 232642, 128385,
    232661, 156764, 232677, 156780, 221339, 168183, 219684, 92009, 232697, 185183, 169091, 77948,
    232717, 232733, 78021, 232736, 216706, 232764, 78161, 232778, 149715, 232784, 232815, 78235,
    25239, 232822, 129322, 232845, 226071, 204403, 221896, 232854, 219947, 60833, 232865, 204433,
    219981, 232884, 232908, 219984, 33903, 204496, 232925, 122364, 232928, 162859, 221014, 42403,
    210558, 232954, 232960, 216880, 232977, 232998, 233020, 233035, 161173, 233042, 157159,
    233059, 157196, 233087, 233096, 233105, 233132, 233151, 233165, 92992, 169368, 233180, 233185,
    233215, 233224, 233246, 233249, 233275, 233281, 149823, 146864, 204767, 229257, 226159,
    100356, 233308, 233325, 204939, 205026, 93463, 226278, 233333, 211383, 233356, 233375, 217295,
    211407, 233386, 221942, 161202, 160602, 66281, 165962, 233394, 163022, 102980, 161777, 233416,
    233431, 61477, 175543, 26263, 220039, 233449, 217385, 226384, 205287, 233456, 233480, 233496,
    157537, 227775, 233513, 233526, 226446, 205359, 169143, 169164, 157662]
private theorem eq40c900 : m40c450 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1,
  1, 0) c40c900 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  ((c40c0 ++ c40c450) ++ c40c900) = m40 := (fastChain (fastChain eq40c0 eq40c450) eq40c900)
private noncomputable def c41c0 : List Nat :=
  [54, 69623, 108719, 52534, 102997, 78773, 78794, 208490, 64502, 34437, 103118, 175727, 233543,
    281, 199379, 100828, 208653, 94216, 45215, 103046, 69816, 199444, 205445, 240, 69755, 38824,
    64673, 115360, 43672, 199403, 100727, 53393, 160752, 157878, 26705, 107176, 161805, 48520,
    42637, 69761, 129729, 157806, 157830, 205607, 27776, 150295, 217549, 193344, 104195, 175760,
    210741, 34804, 128596, 233563, 211433, 217500, 80359, 139933, 103153, 211472, 193369, 175740,
    27906, 79336, 176830, 64619, 199788, 42859, 205528, 226472, 147180, 150820, 208725, 70345,
    11752, 233583, 163715, 160771, 1636, 11587, 189510, 193410, 104435, 168453, 52890, 208782,
    80160, 208785, 49678, 96103, 35963, 150893, 196137, 193470, 70991, 35425, 150471, 70789,
    158036, 49629, 158121, 1186, 80418, 103390, 37716, 44681, 35072, 161336, 112294, 158959,
    226480, 79915, 233589, 28023, 158256, 158414, 70367, 210901, 103141, 196003, 199237, 45387,
    205853, 169233, 28431, 11713, 11814, 199801, 233615, 200912, 158454, 233623, 2755, 209146,
    193600, 43104, 217686, 222268, 212754, 39386, 233639, 208767, 11466, 200012, 85595, 63343,
    218202, 211747, 114966, 200987, 193554, 200153, 220768, 159022, 206432, 72921, 163592, 209105,
    209496, 167087, 71349, 103650, 198537, 107354, 233651, 117451, 209538, 209565, 208265, 123344,
    201699, 220828, 229132, 217979, 217816, 193710, 36453, 209235, 53126, 201737, 220843, 142424,
    151912, 218083, 233674, 167592, 85345, 212083, 35807, 85527, 35933, 158231, 95406, 107273,
    12611, 193909, 209434, 223120, 189580, 193992, 2483, 195291, 3823, 40667, 206278, 71586,
    71200, 167278, 71294, 200174, 97533, 151101, 29617, 222840, 158554, 233683, 163120, 200234,
    228177, 162061, 81377, 164463, 84390, 178795, 198586, 30940, 4040, 200289, 208929, 233703,
    72129, 209591, 233721, 162101, 218239, 176067, 217842, 233733, 233754, 190386, 73466, 233766,
    166337, 36509, 153299, 61953, 210995, 31424, 4518, 159409, 194230, 233781, 29048, 217898,
    160996, 140915, 132268, 102228, 206704, 190514, 175830, 233806, 228295, 65244, 211177, 200629,
    206100, 233821, 158856, 4968, 161621, 153556, 233835, 74057, 85496, 206169, 5643, 51242,
    228117, 5199, 193840, 74177, 209421, 169820, 13456, 200847, 80698, 189984, 189667, 209442,
    2512, 96303, 158465, 206410, 3955, 159069, 71755, 158542, 208896, 96480, 217963, 209534,
    169748, 201204, 205755, 233841, 233868, 233883, 180852, 167135, 31169, 159215, 167434, 212208,
    112721, 211947, 228255, 233903, 228358, 228373, 226637, 223406, 50787, 111924, 4204, 152441,
    196207, 108427, 98041, 140765, 117714, 222286, 49825, 161584, 41078, 5475, 113266, 64222,
    233909, 211109, 84911, 194213, 113369, 218062, 108078, 209271, 221423, 233934, 140490, 159496,
    56439, 159504, 233946, 233962, 136911, 38483, 147870, 206152, 205818, 56214, 223457, 41293,
    105192, 17633, 233978, 179967, 112849, 5216, 74158, 212988, 218654, 213002, 233988, 234000,
    218680, 213105, 213121, 223796, 234023, 211198, 218741, 234040, 234048, 206904, 234070,
    113973, 6165, 209826, 234083, 19146, 6212, 209844, 234109, 234125, 218817, 234134, 86923,
    218884, 234149, 234175, 202138, 110500, 234179, 234194, 6503, 213589, 202226, 32232, 125333,
    114175, 227099, 224062, 224121, 20059, 211270, 228464, 213862, 234218, 234231, 234244, 202679,
    224261, 224305, 224329, 234256, 234272, 214152, 214187, 219137, 182906, 234292, 32663, 224418,
    234314, 191706, 222323, 162553, 161653, 234329, 210099, 234346, 234358, 210118, 69527, 51464,
    234380, 165161, 219287, 214801, 210224]
private theorem eq41c0 : m40 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0)
  c41c0 = m41c0 := by decide +kernel
private noncomputable def c41c450 : List Nat :=
  [234395, 192403, 8039, 225102, 33365, 8148, 219378, 219415, 225189, 225276, 8817, 161699, 59670,
    234407, 234423, 234438, 219520, 234455, 184499, 177786, 234468, 234484, 106615, 234496,
    160061, 234520, 215859, 225344, 234537, 234556, 204166, 225537, 77103, 62795, 197429, 77158,
    179887, 234561, 234585, 234601, 228815, 234609, 134094, 134096, 216343, 216386, 219600,
    234630, 225755, 219653, 234651, 51907, 100169, 228820, 234669, 216540, 234685, 234692, 219764,
    228881, 234717, 219817, 219861, 210505, 210523, 161166, 160318, 210543, 25456, 160366, 134998,
    204619, 204642, 234735, 234739, 234759, 168854, 234781, 234798, 234808, 234820, 148521,
    234835, 66183, 234854, 169347, 165738, 165760, 234866, 234895, 207967, 234906, 226173, 217256,
    217277, 234917, 205105, 226308, 226323, 226365, 234938, 34284, 234957, 234968, 234985, 235007,
    175698]
private theorem eq41c450 : m41c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1,
  0) c41c450 = m41 := by decide +kernel
private theorem eq41 : m40 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0)
  (c41c0 ++ c41c450) = m41 := (fastChain eq41c0 eq41c450)
private noncomputable def c42 : List Nat :=
  [69613, 93889, 157736, 10011, 127256, 161, 45174, 345, 142046, 69664, 34717, 157758, 27323,
    198429, 199408, 78956, 208474, 139332, 37591, 157820, 10205, 127352, 79137, 69782, 139839,
    222450, 38851, 222475, 220116, 27132, 79022, 161472, 10511, 210881, 126948, 68359, 1444,
    199737, 199540, 179238, 161237, 68523, 80121, 49395, 10986, 49423, 211461, 189537, 80458,
    199643, 210762, 80215, 217600, 103311, 220757, 49880, 37983, 29297, 158159, 28432, 217793,
    2239, 200599, 205798, 159540, 147238, 1348, 1536, 139351, 11990, 96119, 163833, 158083, 95221,
    101605, 95409, 28400, 72796, 208824, 208846, 70643, 42801, 221103, 80727, 200909, 12841,
    223225, 209074, 209160, 209181, 160955, 126339, 55463, 228426, 50345, 43690, 150772, 70532,
    70744, 205562, 66428, 193943, 217752, 195380, 200076, 187060, 42899, 206399, 117421, 169183,
    68595, 44157, 158523, 199864, 81352, 164105, 109549, 158616, 105354, 72145, 223331, 217834,
    177074, 95976, 235009, 143295, 226923, 105479, 152429, 65109, 127342, 223024, 40311, 209388,
    212127, 39830, 17649, 84184, 30558, 220565, 220868, 66632, 196836, 223787, 56754, 218707,
    213255, 148059, 202290, 235039, 202382, 202512, 202558, 229151, 207161, 214105, 235040,
    228582, 214359, 224708, 224973, 215009, 89673, 114455, 235069, 235072, 235092, 44995, 156443,
    204177, 77115, 160132, 99956, 77413, 185009, 216552, 235109, 225963, 93380, 217325, 205237]
private theorem eq42 : m41 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -1, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [44, 37529, 157736, 45166, 160722, 112, 10011, 108750, 195207, 34717, 169422, 180163, 157758,
    10055, 26804, 94202, 94285, 94833, 94053, 27323, 150274, 66952, 10215, 161315, 38894, 63142,
    161486, 27011, 49880, 42841, 211461, 193448, 150809, 139351, 80458, 39035, 150517, 80121,
    161237, 68523, 112372, 235120, 199586, 179238, 49423, 161401, 161514, 107890, 158167, 104170,
    28347, 1517, 95370, 168472, 12043, 79801, 52901, 28598, 158159, 109447, 42801, 70444, 235145,
    221103, 220814, 140138, 140620, 1348, 158203, 95335, 28215, 1113, 35100, 43690, 189541, 2303,
    28400, 158919, 101637, 29297, 199540, 80128, 80215, 217600, 161435, 205573, 193943, 200035,
    217752, 211673, 180478, 12820, 151441, 185853, 169727, 158616, 147625, 209181, 212242, 31185,
    128907, 159311, 68714, 31377, 151900, 30278, 39830, 109062, 55519, 159540, 220868, 164814,
    161410, 163833, 158083, 1446, 206234, 27529, 1796, 70643, 114912, 942, 235160, 29480, 220468,
    108897, 36214, 42899, 211760, 163996, 200142, 169183, 211099, 101783, 38026, 45488, 169708,
    211860, 170186, 82437, 101913, 221189, 217834, 152261, 16501, 177074, 143295, 140751, 5422,
    82624, 40292, 152488, 212051, 14481, 55151, 72623, 167179, 209635, 209251, 98089, 167246,
    101475, 152014, 117268, 29205, 17649, 85472, 30558, 220565, 182015, 218707, 213255, 213578,
    191181, 194550, 214105, 194754, 167800, 75243, 220225, 183357, 21576, 99258, 215009, 159963,
    235170, 89673, 194866, 221312, 235069, 215230, 167938, 235185, 192900, 199137, 168132, 215835,
    160132, 99956, 210473, 235214, 204373, 77413, 185009, 216416, 216505, 235222, 204457, 168240,
    235234]
private theorem eq43 : m41 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -3, 8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 24 30 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [49208, 69613, 44, 93889, 157736, 45174, 34717, 69664, 127256, 78832, 235250, 10011, 198429,
    195207, 208474, 222450, 49432, 69782, 179932, 222475, 69362, 161472, 10215, 235278, 222589,
    38851, 161315, 222566, 80121, 69956, 49637, 80215, 220757, 79675, 26916, 95221, 235290, 70329,
    127352, 79690, 53942, 53957, 70918, 80104, 112287, 139351, 96119, 70973, 49610, 189537, 79801,
    28432, 79866, 70249, 206308, 71568, 235297, 82288, 82437, 83068, 117521, 83118, 228426,
    194354, 98431, 69846, 147238, 100977, 150811, 38968, 95335, 10929, 35221, 43690, 11990, 95370,
    70532, 101605, 68523, 125791, 70997, 80458, 70744, 1321, 44790, 70641, 42801, 81821, 116176,
    109517, 71229, 211760, 206399, 164002, 185853, 101783, 169708, 222861, 81352, 166324, 194068,
    95826, 81407, 82284, 104929, 158616, 140138, 71449, 160955, 73147, 223331, 162146, 140686,
    95976, 235009, 178276, 153241, 222929, 83498, 82628, 195872, 223052, 54714, 39830, 55519,
    17649, 84188, 164814, 66632, 153702, 167800, 166876, 235322, 75243, 235337, 89429, 120337,
    221312, 235072, 235092, 235355, 225609, 77413, 235373, 225884, 235388]
private theorem eq44 : m41 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -1, 8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 24 30 m44 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [49208, 44, 160722, 78825, 235250, 94246, 78846, 157758, 195207, 94377, 169422, 127256, 208474,
    94202, 10215, 109190, 42928, 94053, 68286, 66952, 198429, 69362, 150274, 94833, 27011, 27210,
    222450, 179932, 222475, 11761, 94285, 26916, 27128, 235278, 235396, 161237, 38851, 38894,
    112372, 79735, 235416, 1368, 80104, 80505, 49637, 80458, 235433, 42841, 69956, 161315, 45847,
    195984, 38968, 166794, 235449, 150811, 112287, 1517, 95623, 205696, 198625, 158159, 107890,
    179238, 235460, 70444, 70253, 235297, 235474, 140138, 127352, 161401, 79690, 53942, 158203,
    49610, 79801, 28598, 80814, 103638, 169727, 116721, 147625, 235494, 95587, 159311, 68714,
    39830, 159540, 235511, 194354, 97327, 95335, 161508, 35100, 43690, 158083, 70532, 150868,
    1824, 70997, 52901, 101637, 185744, 70641, 211673, 235535, 12820, 109516, 211760, 163996,
    185853, 101783, 45488, 169708, 151358, 166324, 200266, 81407, 82274, 104929, 137000, 235545,
    175900, 82437, 80824, 143119, 163422, 221189, 73147, 117539, 96745, 83118, 128907, 82628,
    195872, 152488, 40311, 223052, 65181, 170418, 73760, 14481, 55151, 72623, 167179, 206665,
    209251, 82743, 235567, 3498, 30278, 117269, 17649, 220868, 164814, 191631, 167800, 166876,
    75243, 235575, 88708, 7721, 235594, 89395, 89429, 99258, 215009, 75944, 235170, 235608, 99295,
    194866, 215187, 120659, 174046, 192900, 199137, 168132, 160132, 99956, 235214, 185009, 168835,
    235373, 235234, 235626, 235642, 235651]
private theorem eq45 : m41 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -3, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46c0 : List Nat :=
  [44, 52534, 9965, 52556, 108719, 78773, 195207, 157758, 160722, 26804, 100828, 114832, 34437,
    94246, 100778, 52583, 180163, 64502, 94285, 94202, 78846, 34635, 100809, 94053, 53393, 94833,
    38824, 27776, 10215, 205445, 26909, 115360, 233543, 34680, 64673, 49219, 160752, 100746,
    42841, 157874, 150274, 26916, 107176, 150242, 27128, 38894, 157830, 27011, 94447, 161237,
    161315, 112082, 235667, 193344, 114854, 193369, 233563, 114957, 193379, 34998, 42859, 27610,
    27888, 112128, 235396, 211480, 42637, 66952, 193448, 64619, 80458, 199788, 150923, 39035,
    112153, 161401, 235120, 104379, 195984, 1368, 70777, 199586, 109447, 80160, 189508, 193410,
    160771, 79801, 39331, 109348, 235433, 104168, 35963, 2303, 11277, 79833, 35425, 158167,
    112043, 11761, 52705, 1113, 28345, 95368, 150820, 158121, 109992, 161336, 112372, 208725,
    107890, 150469, 94822, 104402, 166794, 42801, 70444, 158203, 158083, 1186, 158919, 205853,
    28598, 114912, 11713, 49146, 79721, 44681, 53992, 163833, 1517, 196137, 45387, 150997, 68529,
    193470, 70991, 103390, 39616, 167015, 46709, 193943, 81850, 62297, 39606, 235474, 158630,
    168937, 31185, 128991, 150811, 80555, 39386, 104435, 27529, 80418, 189609, 211586, 112940,
    12820, 211760, 166830, 193600, 71349, 151503, 110036, 221189, 52758, 162101, 194123, 167135,
    211947, 194142, 167165, 73352, 17911, 115087, 82624, 152488, 67030, 14481, 159409, 105076,
    160996, 235688, 152014, 63652, 109062, 194354, 164814, 150733, 161410, 150956, 95351, 163818,
    35100, 189541, 158414, 28400, 49717, 52901, 169233, 158159, 28431, 158959, 193909, 123544,
    211581, 189646, 189984, 169836, 40667, 194017, 193544, 49734, 152143, 193678, 167278, 71666,
    159022, 151101, 29617, 112439, 163120, 167087, 72967, 162061, 163149, 116723, 13180, 54528,
    82437, 123344, 163422, 101913, 158705, 168443, 40165, 193710, 218270, 159215, 96749, 195315,
    212492, 128907, 46929, 159311, 212051, 105534, 193618, 41060, 68714, 53118, 153321, 210995,
    31377, 209235, 5498, 113276, 151801, 45548, 198745, 167522, 29048, 98089, 38430, 195338,
    221423, 50208, 151900, 30252, 68754, 167592, 30278, 39823, 152957, 163278, 38528, 158856,
    39830, 117268, 161621, 29205, 153556, 30497, 159540, 179953, 153579, 5257, 168961, 96103,
    233639, 68501, 142187, 112294, 125791, 185744, 163768, 80128, 112389, 2377, 80989, 189964,
    195380, 80698, 189580, 2483, 195291, 220468, 112349, 193661, 114966, 163096, 158454, 163996,
    193554, 158465, 112664, 159069, 101358, 235698, 127547, 228177, 235720, 167292, 96480, 82274,
    158616, 201204, 235740, 169790, 200318, 175900, 143119, 158667, 105354, 95587, 167411, 46909,
    117539, 177074, 112721, 189746, 228255, 101980, 190344, 35714, 153197, 160984, 65109, 140751,
    74450, 84657, 111924, 162199, 152443, 196207, 195872, 73548, 153269, 40292, 163575, 159340,
    50932, 194199, 147769, 161584, 73760, 197663, 55151, 5475, 113285, 167179, 84911, 194213,
    194230, 159464, 193788, 161999, 142424, 189873, 189900, 159496, 159504, 152753, 97139, 105192,
    30482, 104734, 152975, 152978, 152058, 17649, 85472, 85527, 5643, 74158, 195463, 113588,
    85939, 222425, 110401, 113786, 213049, 194477, 194522, 196836, 235744, 198906, 234023, 213255,
    235774, 106091, 235780, 195522, 218817, 171734, 107605, 6503, 235805, 145625, 191181, 194550,
    194576, 195587, 194611, 213927, 194635, 182755, 102508, 191376, 191516, 194738, 198260, 20679,
    234294, 191631, 235822, 196348, 88122, 214328, 167800, 166876, 58052, 102654, 183091, 192019,
    154458, 192059, 7721]
private theorem eq46c0 : m40 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1, 0)
  c46c0 = m46c0 := by decide +kernel
private noncomputable def c46c450 : List Nat :=
  [154518, 194819, 183523, 154638, 154643, 235825, 8039, 99258, 51588, 235841, 235170, 177162,
    106471, 194866, 215230, 167927, 167938, 168031, 120659, 195022, 192900, 155995, 199332, 90634,
    195045, 156059, 168132, 215835, 177786, 160061, 195158, 77158, 160132, 196398, 204373, 185009,
    195978, 216374, 160167, 174739, 219600, 161138, 168168, 51907, 100169, 216505, 92131, 235862,
    219760, 235875, 216595, 235896, 235904, 219861, 235921, 160268, 169107, 52169, 92566, 78344,
    168240, 235234, 235942, 216991, 217002, 135270, 168854, 33971, 169355, 185497, 235966, 157247,
    160489, 235974, 122835, 169378, 205188, 235993, 236004, 236026, 235642, 235651, 236044]
private theorem eq46c450 : m46c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1,
  0) c46c450 = m46 := by decide +kernel
private theorem eq46 : m40 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1, 0)
  (c46c0 ++ c46c450) = m46 := (fastChain eq46c0 eq46c450)
private noncomputable def c47 : List Nat :=
  [54, 69623, 37529, 26597, 157736, 281, 100727, 10055, 199444, 112, 199403, 42928, 205408, 27251,
    78992, 161514, 115483, 147180, 1406, 115825, 195223, 11752, 27323, 63142, 189261, 49368,
    161486, 168472, 157806, 150295, 104095, 43672, 196003, 158231, 140314, 46070, 161435, 3926,
    222268, 36453, 168453, 150893, 206234, 101637, 49423, 45401, 222303, 28023, 200012, 199801,
    217661, 218202, 200142, 200153, 209105, 209496, 14901, 209565, 208265, 217688, 209181, 212242,
    189775, 218303, 102228, 153599, 49880, 158036, 150772, 1446, 112529, 1677, 12043, 1796, 989,
    45925, 208782, 208785, 222254, 43827, 195364, 170153, 200912, 97533, 72921, 151441, 28899,
    158542, 38026, 13079, 4040, 200303, 208929, 12523, 167368, 31112, 73466, 223406, 50787, 4204,
    16860, 222286, 29032, 41078, 209635, 167246, 55519, 159556, 190630, 32047, 195497, 236063,
    218680, 213578, 236066, 195555, 214105, 153717, 164840, 222323, 167875, 235594, 22432, 215063,
    219458, 179788, 215859, 228820, 78276, 216931, 52293, 234798]
private theorem eq47 : m46 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -5, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [37529, 26597, 53380, 157736, 63590, 281, 100729, 10055, 9988, 112, 34717, 27251, 69365, 79056,
    94923, 39310, 27930, 150517, 189261, 49337, 115825, 34571, 195223, 49368, 39354, 27323,
    150291, 111566, 161486, 161514, 150859, 104583, 78992, 63142, 129525, 11128, 69444, 44652,
    160875, 161435, 28023, 161853, 13915, 151971, 166412, 158036, 95220, 95623, 1677, 40551,
    150682, 236093, 195270, 80928, 163916, 3926, 68593, 101764, 14901, 151645, 212242, 189775,
    151922, 55519, 157802, 49880, 1406, 150772, 112529, 163901, 53888, 12043, 1796, 989, 43827,
    195364, 13524, 189655, 170153, 81893, 67100, 168493, 236098, 84354, 151441, 28899, 38026,
    13079, 151334, 151164, 208929, 83009, 13217, 12523, 140284, 14335, 212475, 162082, 31112,
    15048, 14371, 233729, 65057, 189846, 105508, 40960, 161575, 46209, 29032, 212355, 209635,
    167209, 168656, 55922, 167246, 153374, 3498, 31875, 159556, 153040, 153599, 43348, 190628,
    181882, 195497, 236063, 18535, 195506, 5689, 194537, 222441, 236066, 195555, 191424, 214105,
    191547, 159620, 153717, 164840, 194787, 167875, 45679, 109118, 23371, 156093, 215859, 9877,
    222232, 52155, 52293, 107733, 221928, 236121, 157681]
private theorem eq48 : m46 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, -7, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [49208, 69623, 78825, 94328, 127256, 100727, 94377, 129729, 281, 44620, 199403, 42928, 109190,
    222475, 191, 222450, 236129, 11752, 157806, 147180, 70911, 235416, 68286, 27210, 79056,
    115483, 49337, 80104, 26705, 235449, 195839, 196027, 236149, 236168, 222551, 28023, 150295,
    161508, 95623, 205696, 11587, 236093, 195651, 27323, 43672, 205501, 95220, 49610, 101637,
    208785, 107084, 70253, 50423, 201022, 13915, 209496, 82214, 236179, 73026, 71998, 209565,
    208265, 222268, 166412, 153599, 226472, 97327, 95335, 158036, 80359, 112529, 52890, 112574,
    163901, 198625, 40551, 208782, 210901, 200912, 67100, 71682, 97533, 13932, 84390, 198537,
    4040, 208929, 83009, 104929, 137000, 80824, 97620, 73147, 212475, 83118, 73466, 223406, 98041,
    223052, 29032, 41078, 235567, 224331, 191547, 236200, 222323, 119430, 236220, 108123, 89395,
    89429, 109118, 192866, 156011, 199137, 215859, 236224, 236242, 33795, 236259, 228820, 228881,
    210523, 204642, 234798, 234854, 236121, 226365]
private theorem eq49 : m46 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -5, 8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 24 30 m49 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [2, 26597, 37529, 69623, 93925, 63590, 100727, 94328, 109190, 42928, 79056, 70911, 39310,
    115483, 80104, 115825, 196027, 112104, 195223, 163354, 161508, 34991, 26705, 44652, 11283,
    160875, 104583, 150291, 78992, 34571, 49368, 129525, 195839, 95220, 193505, 13915, 95335,
    1526, 112574, 163901, 1677, 205681, 39053, 150682, 195820, 195270, 80928, 189976, 199801,
    71559, 50423, 163916, 3926, 14901, 198537, 53040, 98041, 166412, 55519, 39528, 95623, 70601,
    198625, 40551, 12043, 101637, 43827, 116631, 195364, 85608, 189655, 195651, 45458, 151435,
    200987, 185809, 81893, 67100, 168493, 71682, 151441, 28899, 13932, 116327, 82214, 83009,
    195402, 31112, 15048, 189775, 197645, 65057, 73466, 189834, 189846, 105508, 29032, 126247,
    41078, 84984, 85754, 109877, 236275, 153374, 84158, 233835, 153599, 190628, 194537, 222441,
    196261, 213570, 114124, 196294, 191424, 191547, 214247, 164840, 222323, 108123, 89395, 109118,
    89747, 120495, 114506, 192866, 156011, 9110]
private theorem eq50 : m46 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -7, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [9943]
private theorem eq51 : m40 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -1, 4) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9943]
private theorem eq52 : m40 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, -3, 4) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,3,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,1,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,3,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,1,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-1,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-3,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-1,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-3,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,3,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,1,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,3,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,1,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done39
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-1,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq41 done42 done43
    done44 done45
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq49
    sp49
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-3,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq46 done47 done48
    done49 done50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-1,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,-3,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done46
    done51 done52
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done40

theorem complete : Certified 23 29 dirs23 dirs29 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo8.R00.PosZ
