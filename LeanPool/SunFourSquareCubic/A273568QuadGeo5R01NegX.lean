/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R01Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R01.NegX
/-- Packed bitset 0 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask0 : Nat := sunMask% [
  "ffffff186ef116fcf0082ef0802ef2ffffff882cf4746fff006cf9002cff4c6cf4242cff1f2cfffffffff9",
  "6ef1afeff822feff4f6cf6f8aefcf22ef7g126/0964f0ffffff012430812610ffffff41258c61af0805241",
  "111240fffffffafafaa6f66f741aff6f5e44defeeee23fc4f6f66f6f9fe9g13/68644246f54cc02660c0b6",
  "40ffffff44ff44f02f405024d140346f7135f1ff24c95f755144eff6fdbfd9ffffff46fd4f5f6454ffaee8",
  "f22663ffffff4d6c45g25/56446757fd5fd665755f55f5564f46766ee4f64d445eff6ffffffcffcfc4ffc4",
  "f4f7454fdeeccf76667ffffff2b66a206f40080a4ffaa2f26ffffff11351d606f00446c5500244f4464ff2",
  "464f82f259250affaff24418feef8fefcffcfefdffaee88f3272fffffff88efa8ffffff002f20802f80fff",
  "fff88af8c606f80002f51ffffff102ff0f42fc8ffffff4faff2f02f0fefefef2fff4f4f6f54fcefecf33f2",
  "3ffffff4f6c6c47fc0f2f3e2ag24/012df9013c0f012cf8252d880f2f1841affaf12c09ffffff13fc4f6f6",
  "e7ef9ae8ff32efbg126/0cf62006ff204024208026f0ffffff646c45602f84002c1100248ffffffff42c9c",
  "g13/135118fec8802fc4f4f64d6f8aef8f22e23ffffffff777fa6f6ffa6262faf263fffffffb3f77fe66ff",
  "fffffffb3262fe666fffe26ffffaebfe2ag13/bfa2ff6fef667ffaaeaff3f73ffffffffcf40006f4049cfc",
  "a8856600ffffff066415646f004f64550c640f8464f06466884f6456fceffafcec898feca8affeef5f645f",
  "fcee89f76623ffffff38660026f600602631af2f00ffffffa9af8c602f20f2263328260fa026f0266688af",
  "ae98fceffef22663afee98affecf7f6654f8ae8cf326f3ffffff08640f06f42826a632a06f04ffffff0224",
  "0460ff0400a411ffffff0024f82fa4a91f351140aff2ffffff8fec8fffffff4fe454f8ae88f2266bffffff",
  "fc64f56ef6ff5d7ff7ff77f7ffffff6c64f46c6fffffffff6e66ff5d64f4ef64ffffffff4cfff6ffecfdcf",
  "ecfc4efcff5f7ff5fffffdfe66f7g126/ccf46406f6001135b1d4664cffffff082cff602f0022a6332226f",
  "f0024f224268fff2412efaffff43449cfee8803fccf5f74f4f8ee8ffafefbffffff0a6d020ff40222ff228",
  "62642ffffff0a6406623fa203241b17351f0225f6ff249abffd9b62bff2f33713ffec8e22fe6f4f6456fff",
  "ffff32623g25/2a6a6fffffff4e5c472aff010b49f10a48f10a5f034b4881fa49051aff2f0f4819fecf812",
  "fccf5fe4dffffffff6e6e7g126/08f40806f60888fca888fe8cffffff00f404ffffff00f41301f40ffffff",
  "f2ff48a0ff4f0f4fff2ffffffaffeaef2fc4f5ff554fefefef2f623ffffff08e44f27f6ff88a42f81e61ff",
  "fffff80e40f61af0f00a69fa2a62f00a4ff24a4ff9fe61f44effff1a4ff8fecafffffff4fe47ffcfe8ff2a",
  "66g13/37f73b3f2662b2a632g18/bf667333262f333ff37666eefffffff2aff2f2262bbfeeaa32fe6f7f66",
  "76faafaff22723ffffff18640116fc801234a890260fffffff102405ffffff302411ffffff1124f0fcfccc",
  "3f2eb254aff2f6667f9feff912fc6ffffffffeeeeef6666f"]

/-- Packed bitset 1 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask1 : Nat := sunMask% [
  "ffffff086cf106fcf0002cf0802ef0ffffff002cf4646fff002cf1002cff446cf4242cff1f2cfffffffff1",
  "2cf18feff822feff4f6cf4f8aef8f22ef3g126/0964f0ffffff012430812610ffffff012504612f0001241",
  "101240fffffffafafaa6f66f741aff2f56445efeeee03fc4f6f66f6f9fe9g13/48644046f540402460c036",
  "40ffffff40ff44f02f4040245140344f5135f1ff24c95f355144eff6f9bfd9ffffff42fd4f5f6454ffaec8",
  "f22663ffffff4d6445g25/56444757f55f5645555f55f4564f46766ee4f645445eff6ffffffcffcfc4ffc4",
  "f4f7454fdeeccf76667ffffff2b662206f4000024ffa22f22ffffff113515602f0044645500240f4464ff2",
  "424f80f251050aff2ff24018fecf8f6fcffcfefdff8ae88f3272fffffff88ef88ffffff002f20802f00fff",
  "fff88af8c602f00002f11ffffff102ff0f42f88ffffff4faff2f02f0fefefef0fff4f4f6f54fcefccf33f2",
  "3ffffff4f6c4c07fc0f2f3e2ag24/012df9013c0f012cf8252d880f2f1841affaf12c09ffffff13fc4f6f6",
  "e7ef9ae8ff32efbg126/08f40006ff000024208026f0ffffff446445602f0000241100240ffffffff42498",
  "g13/135118fec8802fc4f4f6454f8aef8f22623ffffffff777fa6f6ffa2262faf263fffffffb3f73fe66ff",
  "fffffffa3262fe666fff626ffffaebfe2afffffffffbfffbfa2ff6fef667ffaaeaff3f73ffffffffcf4000",
  "6f4008cfca8856600ffffff046415646f004f645504640f0464f02464884f6454fceffafcec898fec88aff",
  "eef5f645ffcee89f76623ffffff28660026f600202631af2f00ffffffa9af8c602f00f2263320260f2026f",
  "0242688afae98fceffef22623afee98affecf7f6654f8ae88f326f3ffffff08640f06f400222632802f00f",
  "fffff00240460ff00002411ffffff0024f02f24891f351140aff2ffffff8fec8fffffff4f6454f8ae88f22",
  "623fffffffc64f56ef6ff5d7ff5ff77f7ffffff4c64f46c6fffffffff6e66ff5d64f46f64ffffffff4cfff",
  "6ffecfdcfecfc4efcff5f7ff5fdfffdfe66f7g126/4cf44406f400113531c46644ffffff0024ff602f0022",
  "26332226ff0024f024248fff24106faffff034018fec8803fc4f5f74f4f8ae8ffafefbffffff0a65020ff4",
  "0202ff22822602ffffff022406623f0203241313351f0225f2ff249a9ffd9b42bff2f33513ffec8a22fe6f",
  "4f6456fffffff32623g25/2a6a2fffffff4e5c470aff010b49f10a48f10a5f034b4881fa49051aff2f0f48",
  "19fecf812fccf5fe4dffffffff6e6e7g126/08f40006f40088fca888fe88ffffff00f404ffffff00f41101",
  "f40fffffff2ff4880ff4f0f0fff2ffffffaffeaaf2fc4f5ff554fefefef2f623ffffff08e40f27f6ff00a4",
  "2f81a61fffffff00a40f61af0f00a41f22a62f00a4ff24a4ff1fa41f44effff1a4ff8fec8fffffff4fe45f",
  "f8fe8ff2a62g13/37f7333f2622b22632g18/3f263333262f333ff37666eefffffff2aff2f22623bfeeaa3",
  "2fe6f7f6676faafaff22723ffffff18640116f40010342090260fffffff102405ffffff102411ffffff112",
  "4f0fcfccc3f263250aff2f6667f9feff912fc4ffffffffeeeeef6666f"]

/-- Packed bitset 2 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask2 : Nat := sunMask% [
  "g366/6bfff3efffffeaffffeag10/eefffff6ff77g13/7fffffffffb7ffff377g26/77g18/4g36/7g28/4f",
  "ffff77g22/cg10/dffff7g140/bfffffbg21/7g30/7ffff3ffff7g18/7g10/37g53/dg31/bg11/bffdffff",
  "ffffbffdffbg131/effffefff7ffaffbffag23/bff3feg12/6ffbg14/bff3fffffbff7ff7feg10/bfaff7g",
  "13/efffffefffffeg36/6g35/7ff7feg15/7g17/7ffeffbfffff5g14/effffffff5ffffffff6g32/bg11/5",
  "fffff9fffff3g12/3eg23/effffdfffff7fffff36g40/9g11/5fffffdfffff3ffffffcg17/eg11/cffffdf",
  "efff7dffff5fffffffeffff6ffffddffff57ffff7g10/dfffffffcffff7fffffdfeg11/eg29/efffffeg10",
  "/6g23/7ffff7g23/7fffffffeg250/ceffff6fff77eeffffd6ff5fffffffcefffffeg10/7g15/dg14/7ff5",
  "fffffff77g20/77g52/bg19/dfffffdffffbffffffdffffbffffffdg143/dfffffffff7g19/dg40/7g19/7",
  "ff5fffff75g10/7g133/7g12/2g59/2ffffffffbf77fffffffff7fffffffag124/"]

/-- Packed bitset 3 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask3 : Nat := sunMask% [
  "g366/6g11/ebg16/eeg23/7g10/7g53/cg65/cg29/eg156/bfffffbg52/7g126/bg11/bg154/effffffaff",
  "fffag23/bg17/7g34/eg12/eg16/eg89/eg263/cg29/cffffffeffffdg17/7g35/eg12/eg47/eg71/eg262",
  "/eefffff6g10/deg16/7g30/7g106/dfffffdg167/dg29/dg60/7g167/ag59/ag29/eg124/"]

/-- Packed bitset 4 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask4 : Nat := sunMask% [
  "g371/7g34/77g29/7g28/77g125/dg173/7g40/7g29/77g53/dg202/7fffffbg29/3g17/bg17/3fffffbff",
  "fff7g17/7g137/7g11/7g23/7g53/7g24/7g35/7fffff7g65/7g41/dfffff7fffff5g17/dfffff5fffff7g",
  "23/7fffffdg382/77g10/7g59/7g29/77g52/bg203/7g60/7g28/77g226/bg145/"]

/-- Packed bitset 5 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask5 : Nat := sunMask% [
  "g366/7g11/eg27/7g25/7g33/7g19/4g65/cg29/eg215/7g39/3g253/eg39/7feg33/7g13/eg15/7g367/c",
  "g29/dg29/7g11/7g23/eg405/7g25/7g33/7g29/7g53/bg19/dg17/dg155/dg29/dg69/7g227/bg145/"]

/-- Packed bitset 6 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask6 : Nat := sunMask% [
  "g371/7g49/7g15/7g29/7g125/dg145/bfffffbg93/7g53/dg31/bg23/bg149/bfffffag41/7g29/7g17/e",
  "g407/efffffffff7fffffffeg15/7g29/7fffffffeg381/7fffffff7g11/eg47/7g33/7g337/7fffffffff",
  "5g157/2g59/ag29/eg124/"]

/-- Packed bitset 7 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask7 : Nat := sunMask% [
  "ffffffff6g11/bfffff7g17/6g11/7fffffeg23/6fffffeg11/7fffffafffff3g131/66f6ffffffffbfbff",
  "faebg21/663fff773g11/aag11/7ffefeffffeeg33/7ff7g15/64g12/dff6f66ff66f7fff66ffffff5ffff",
  "ddfff555g22/5fff7f5fffeefcg15/df5g27/dffffffd5fff757fff57ffffffdfffffffffdddg15/dg11/5",
  "dffffffdfff7f7ffffffff6ef2fffe00ffbfffffaf2g12/dffef00ffffffff7c7fff7ffffffffeffffd6ff",
  "ffffff7f71ffeeg16/eff8g14/eg17/efeg15/eff7ffff5fffffffffeff7ffffcg12/7ffef6fffefefffff",
  "dg28/efeffffag36/9fffffffffefcfffff8ffff9cg22/dg10/efffffffbg129/6f2ffff3fffbfbffff6g1",
  "1/dfdff6ff4ffee11ff6fbg11/9cg14/3f3fffec9fffff5ffffddfffbef8g135/cfcfffe4cffffffff7e4g",
  "10/dfdff7f4cff7e5dffffffff7efeffffccfffc5eg15/defffffffff7f5ffffffdff7g11/e7f2fff7a2ff",
  "bfbfffafag15/efa2ffe7b3ffe7eg11/aag14/afe3ffffbg10/7ffffbffefff7f3ffffffff6ffffff62fff",
  "bfbfff6f4g10/dfdfffff5ffee11fffffffff6fdffffa9fff5f5fffff3ffffffffed8g15/aef9ffbffbg24",
  "9/cf4fffe00ffffbfffe64g10/dffffef00fffffffff7ffffa7f7ffffeffff717g10/6bfffe8g15/eeg16/",
  "6ff2fff666ffffbffff77g21/667fffff3fff6ff6ffffbbg11/3ff3f33ffeeag22/7f3g26/efeg18/cffff",
  "9fffefag11/8g12/bffffa9ffeg13/dg142/efefffe7g10/eg25/3fffe7g12/afffef6fffffbg16/7g10/e",
  "feg15/7fffff6g11/6g11/dg17/efffff7g11/6g17/cg11/5fffffefffff7g18/3bffbfffffbf3g21/7f73",
  "ffffbfff3ff7g20/bfbbffffbfffffffff7f7fffbfffff3ffbffffffffecfdg14/666g10/dfdffffffff66",
  "f5ffffffff77f5ffffccfffefeg22/7fffffffffeffeffffff"]

/-- Packed bitset 8 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask8 : Nat := sunMask% [
  "g371/7g16/cg12/dffff6eg22/dffffff5g28/5ffffffdg53/dg29/dg35/dg17/2ffff66g28/66g23/efff",
  "ff6g10/7g24/bg53/7g35/7ffff7g42/eg41/dg17/cg28/dg155/3fffffbg29/1g17/9g17/3fffff9fffff",
  "5fffffdg149/4g11/4g17/efffff5g53/5g24/2fffffeg29/2fffff3g65/3g41/dfffff5fffff1g17/9fff",
  "ff5fffff3g29/9fffffbg256/66g10/4g17/66g22/effffff7g10/6fffffdg36/affffe6ffffbfffff7g42",
  "/bg16/3fffffbg24/3g28/eg23/bg17/ag12/bg172/7g60/7g22/7g155/bg71/bfffffbg145/"]

/-- Packed bitset 9 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask9 : Nat := sunMask% [
  "ffffffffeg11/bfffff7g17/7g11/7fffffeg23/7fffffeg17/bfffff3g131/eef7ffffffffbfbfffaebg2",
  "1/7f3fff7g13/bag11/7fffffffffeg34/7ff7g15/64g12/dff7f67ff66f7fff77ffffff5fffffffff555g",
  "26/7ffffffffdg15/df5g34/d5fffff7fff7g17/dddg27/7dffffffdfff7g11/ef2ffff00g10/2g12/dfff",
  "f00fffffffffe7g17/d6g10/71fffeg19/8g14/eg35/eg17/eg29/eg36/efeffffeg36/dfffffffffefcff",
  "fffcg28/dg10/eg137/eg10/bffffffeg11/dffffefffffefdg17/dg15/bfffffeeg11/ddfffbeg137/efc",
  "ffff4cffffffff7f4g12/dff7f6cff7e5dffffffff7efeffffccffff5eg35/dff7g12/7f2fff7a6ffffbff",
  "fefag17/a2ffe7b3ffe7eg11/aag16/e3ffffbg10/7g22/effffffeffffbfffffeg12/dg11/efbg17/bfff",
  "dg16/edg16/eeffffbffbg251/4ffff00ffffbfffef4g17/00g14/eff7g10/17g10/6bffff8g15/eg17/6f",
  "f2fff776ffffbffff77g21/667fffff3fff7ff7g20/3f33ffffbg22/7g28/efeg18/effffbfffefag11/ag",
  "12/bffffffffeg162/eg11/eg29/eg53/eg17/7fffff7g11/eg11/dg17/efffff7g11/7g17/dg11/5fffff",
  "eg24/3bffffffffbf3g23/7fffffffff7g23/bfbbffffbfffffffff7g11/7ffbffffffffecfdg14/ee7g10",
  "/dfdfffffffff7f5fffffffff7ffffffcdg28/7fffffffffefffffffff"]

/-- Packed bitset 10 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask10 : Nat := sunMask% [
  "g491/7g34/d7ffffd7g22/dg54/2ffff26g10/6g17/22g23/efffff6g35/ag71/7ffffdg12/7g47/eg53/e",
  "fffffeffffdg179/7g30/6ffff5g17/deg34/dg161/4g17/6effff5g17/ceg22/eg36/2ffffaeffffbg23/",
  "e2ffffb3g16/ag102/bg29/bg35/bg251/7ffff37ffffbfffff5g17/33g17/7g10/17g10/7fffff9g36/2f",
  "fffe6ffffbfffff7g59/3fffffbg24/3g28/eg23/9g17/8g12/bffffag17/dg149/7g83/7g155/3g11/7g2",
  "3/73g34/bfffffbg11/7g12/bg120/"]

/-- Packed bitset 11 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask11 : Nat := sunMask% [
  "g371/7g16/4g12/dffff6eg29/5g28/5ffffffdg17/7g35/5ffff57g23/dg28/dffffffdfffff7g11/3fff",
  "f55g10/7g12/dffff75g10/7g18/7g10/71g23/9g53/7g35/7g47/eg41/9g17/8fffffcg22/dg18/bg172/",
  "dg47/dfffffdg149/4eg10/4g12/dffffecffff5dg17/cg59/2ffffe6g35/3g16/eag41/eg22/6g30/7fff",
  "ff3g16/ebg47/bg251/6ffff44g10/4g17/64g22/eg17/6fffffcg173/eg29/eg11/eg18/bg208/7g12/bg",
  "28/7g155/7bg10/7g23/7bg35/bg150/"]

/-- Packed bitset 12 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask12 : Nat := sunMask% [
  "g366/7ffff7ffffffefff6ffffffeg16/66fffff7g11/7ffffff7fff77g28/7g19/4g35/7g22/c7fffffcf",
  "fffcfffffeffffffcffffe5fffffcfff7g19/6ffff66fff66efffffefff66g12/6fff66g18/6ffffe7ffff",
  "67ffffeffff6ffffffeffffffeg15/3g29/d7ffffffdfffff7ffff7g17/7ffffdfffffff7ffff7ffff7fff",
  "ffff7fffffdfffdg11/77ffffff4ffffe4fffff6fff6g25/cffffdg11/e6fffee5fff5f4fffffffff6ffff",
  "fff7fff7fefff7g145/cfff75cfffffdffff6g16/d5cfff5g17/dcg16/7fffffdfffffffefffdg11/7g139",
  "/dfffefcfff46g11/dffff64dfff55g11/76fffcc4fff5ffffffeg10/ecg10/5g12/7g11/67g16/7g11/d7",
  "ffff6fffff7g18/eg10/eg11/dg23/7ffffff4fffffdffffd6fffffeffff6ffffffdffffd6ffff6dffff5g",
  "12/7ffffddffff54ffff6ffffffeg11/cg263/dfffff7fff775fffffdfff5fffffffdfffff7fff77g17/77",
  "g10/7g10/7fdfffdd5fffdfdg28/67fffa67fff2fffff77g12/efffeg24/effffff6fffffffff3fffffbeg",
  "10/7g11/37g47/ddfff9g12/cffffbfdfff9cdffffeffffafdffffcdfffdfffffdg139/dfffffdfff5ddff",
  "fffdfffdfffffffdg11/dfffdg24/5g28/dg145/7fffbg12/7g23/7g12/7g21/bfffffbg24/7g22/efffff",
  "4g23/5g17/cg47/7f"]

/-- Packed bitset 13 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask13 : Nat := sunMask% [
  "g366/7g11/efffeg23/6g29/7g29/7g19/4g59/7fffffeg29/eg23/6g11/eg27/eg19/6g11/7g23/eg15/3",
  "g119/7g23/eg53/7g11/6g163/efff7feg33/7g49/eg15/7g143/efffff6g17/6fffff7g17/efffff7g17/",
  "eg11/7g139/cfffffdg53/7g11/6g11/eg11/eg389/7fffffffffefffff7g17/eg31/efffffffff7g29/7g",
  "53/bg17/bfdg15/afdg155/dfffffdfff7g317/bg145/"]

/-- Packed bitset 14 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask14 : Nat := sunMask% [
  "g586/7g41/7g17/6g71/3g29/dg41/dg17/7g17/dg11/7g77/dg179/7g29/dfffff5g17/dg23/dg11/dg11",
  "/7g149/5g17/6fffff5g17/cg23/eg11/5g509/7g11/5g17/7g41/7fffffdfffffdg41/3g65/3fffffbg23",
  "/3g53/9g17/bg17/ag167/5g35/dg53/dg149/bg77/bg145/"]

/-- Packed bitset 15 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask15 : Nat := sunMask% [
  "g486/5g35/7g23/7g29/5g29/6g11/eg47/6g11/7g23/eg105/7g119/6g11/7fffff7g145/cfffffcfffff",
  "dg27/7g49/eg15/7g145/dfff7g17/6fdfff7g17/efcfff7g17/eg11/7g25/7g29/7g29/eg53/dfffffdff",
  "fffeg23/eg35/eg23/eg389/7fffbf7g27/eg31/6fffffffff3fffffbg11/7g11/3g53/bg17/bg17/ag163",
  "/dg11/dg23/dg285/bg53/7g91/"]

/-- Packed bitset 16 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask16 : Nat := sunMask% [
  "g371/7g34/67g28/77g28/7g90/dg53/7ffff77g28/e7g29/7g10/7g29/3g48/7g35/7ffff7g29/7g54/dg",
  "22/dg179/7g35/7g35/7g29/7g149/4g17/6fffff5g23/5g29/5g24/7g35/7fffff7g65/7g17/dg23/dg11",
  "/dg17/dg424/b7ffffbfffff7g59/3fffffbg23/37g52/bg17/bg24/dg160/5g60/7g256/bg145/"]

/-- Packed bitset 17 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask17 : Nat := sunMask% [
  "g251/2g29/eg11/3g17/ag35/7g22/77fefffeg10/6ffffffff7fff4f7ff6cg22/effffff5g19/6fffffff",
  "f75ffffedfffff7g10/7g32/7fffdffff7g14/7fffffffffdg28/7ffffffdg13/bfff3f7ff77fbfffffbg1",
  "1/3fffff7ff77g10/7ffffffff7fffffffff7f3fffbffff7g20/bffbbfbg11/bfffbfffffffbfffffbg11/",
  "bfffffbffb3fbfffbg34/3g30/bg16/bg32/bfff9ffffag12/dfffffcfbfffbfbffa9fffffffbffeffffff",
  "ffbffaffffffbg127/eff6ff6ff6ffbffbff2g11/6fffffbffbffbff3g14/7ffbg14/bff3ffffffff2ff6f",
  "fffffffefffffag134/7ff7ff6fffffbfffff6g14/7ffffffff7g32/eg14/efffff7fffffbg14/aff62fff",
  "f26ffffbg14/bfffefffffffbff33ffff7ffffffff6ffaag13/2fff3g10/efffff7fffffaefffff3ffffff",
  "fbff6fffff3bg19/afffffaff37fafff3g16/abfffff7g29/7fffffbfefffbg247/eff66f6ff66fffffff6",
  "ff6ffffffffefffff6ff66g19/6ffeffffff6fffffff7ff6ffffffff7ffeffffff5ffffeffeg14/efffff6",
  "6fffffff7ff7ffffffffefff6g10/7fffff7g26/7ff77g29/7g25/2ffeffffffff6fff6f2fffffaffbffff",
  "feffffffff6ffeefffff6f7fff7f3fff3fffffff2g17/efff7g130/7bf7ff7ffbg38/7g12/bfffff7f7g17",
  "/7ff7fffff77fffffffbfffbg133/7g11/2g32/affffffff7g11/3fffffaffag11/effffffffaffeffafff",
  "7g120/"]

/-- Packed bitset 18 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask18 : Nat := sunMask% [
  "g371/7fffffeg23/ef7g33/7g19/efffffffff7g125/dg151/bg17/bfff7g125/dg17/dfffffcfffffffbg",
  "23/bg155/ag17/bg23/7g29/6g11/efffffeg255/6fffff6g23/eg11/7g17/eg17/7g23/efffff7g37/eff",
  "fffefff7fffff7g53/7fffffffeg261/efffffff6g11/eg29/6g29/7fffffffff5fffffffeg21/6fffffff",
  "7g11/efffeg47/7g29/7g41/eg35/6g11/7g257/7g157/2g41/7g17/eg29/eg124/"]

/-- Packed bitset 19 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask19 : Nat := sunMask% [
  "g401/5g35/5g29/5fffffdg53/dg65/dg17/3fffff7g29/7g29/7fffffbg29/bg53/3fffffbg65/bg53/9g",
  "17/dfffffcg533/3fffff6g35/3g17/ag41/efffff3g17/bg29/7fffff3g17/bg35/7fffffbfffffbg251/",
  "7fffff6g89/5g221/bg161/bg59/bfffff7g29/7g11/bg239/7g120/"]

/-- Packed bitset 20 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask20 : Nat := sunMask% [
  "g371/7g29/dffff7dg29/5g28/75fffffdg119/dg173/3g40/7g84/dg17/dg40/bg149/bg23/bfffffbg17",
  "/bg185/7g11/7g23/7g53/7g24/2fffff6g35/3g35/3g29/3g47/7fffff7g23/7g29/7g268/7eg10/7g17/",
  "77g29/7g10/7g18/5g28/76g10/7g59/77g29/7g52/bg36/bg166/7g60/7g22/7ffffff7g220/bg151/"]

/-- Packed bitset 21 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask21 : Nat := sunMask% [
  "g251/7g125/eg19/7fffff7fffdg29/5g19/6fffffffff5fffffdfffff7g113/dg133/bg35/bfffffbg123",
  "/dg17/dfffffcg175/eg11/bg11/efffffbg53/eg17/eg137/7g29/7g41/eg41/bfff7fffff6g31/bfff7g",
  "17/eg13/afff7g23/efffff7fffffffbg29/afffffafffffffff7g53/7fffffffeg269/6g11/eg29/6g29/",
  "7g17/eg201/6fffff7g35/7g197/7g175/7g11/3g41/7g11/3g160/"]

/-- Packed bitset 22 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask22 : Nat := sunMask% [
  "ffffff81406f100f219999b919133fffffff08182500003189ffa933733ff99bfd08002fff012922e627f8",
  "98a9110cf1446e67ddddfff1b13d3337f3ffffff8fcd8f26a32f86012f1e038fffffff9fc98f8e8bbf8eff",
  "8f17553f9f9bff464f4f0f812faeffaffe918f162d8ff66f6f57555f47a10fff33ffffffffe76667baaaab",
  "e23f32baaaaaffffff2a2226f2223a33ff3333737f3333f73222222f232aa2f726ffffff322ea2676e66ff",
  "ffff23f22a3333f3ffffff814101988889e222a23a2222ffffff08008673373322ffa2f1553f3193f51ff5",
  "114f210826e622f11881100ff0ffffff5555ff01af28f777f7ffffff89c101ffffff8101a0180780ffffff",
  "08010681211000fff031533f3333f70001000f1108eaffaag12/447f4455575f01a1083333f3fffffff9c0",
  "00f00f01f40021f8020ffffffff800f4f18010f0ff40f1513ff113g10/45fcffe666f05091f40cf0f46e44",
  "f5555ff1af08f333f3ffffffc5e454c5e447e7e6665de644ffffff4de54645e4544fff4cd5f57f55fff547",
  "e4454fe54d77ee66ffffff5fecc4ffffff77f77ff7f6fe77f7ffffffff914004593f31a8a8b819131fffff",
  "ff08800502001f00ffa4ffffff15b3f50f9004ffffff22e62aff1080500c8064ee4455555f09a028g12/81",
  "402f115135c45464g14/622626e2f200ff2211537f157ff5f04030ffffff66e6e6f054f0104ca0546e6c5f",
  "557f89e8a83f7ff3ffffff81c0f18000f58400f19812f1ffffff8c40ffc000f580fff1d575ffb513f582f1",
  "f19f11f9fffffff410f1f62ff3d57ff5d555ffc1a2f9bf33f7g126/a14008201109a4f82af80228fffffff",
  "8804c64445c64ff4cf9513f3157fd200008fff1082ae6faf21ff831fcc8646e5c7557ff21a0083333fbfff",
  "fff8f40842622a38f08a21c0280ffffff2c8fc404119026ffa21573bf9f13f50400804ff18f26e6a3ff1f8",
  "0140c80c46ecf5555df15af8a3773ffffffff89411f0a003fa802ff180a1fffffff28001f08003f08ff1f3",
  "d513f3b37ff481f1f2f011f3bf73ff9119f1a4c9ffffffffd557f6ff45f3b33g134/644e4fff46641802f4",
  "ffffff2a232611133500ff4431f73f1153f70f02050f230f23e6a6ffffff988e8c666e6ef5f75f01a20cf3",
  "33f7ffffff8f40f01f08018f002f9f0a00ffffff2f00140ff0100fff021f51ff1f13f5ffffff0f03192fe6",
  "22ff32af1ffc80ff6e665f555f2fa00f3f33f3ffffffc54444577555800068181210ffffff4e444c898898",
  "44ff4c15593f1f33f5f13f111f8118fffffff2148010fc84646e447f777f01f00f3333ffffffff9151f140",
  "00f1800830190220ffffff8c8c8d93f51500ff2c315d3ffffffff00920ff010826ee22ffffff900c84446e",
  "c4ffffff03a0083333f3ffffffe150f8e8d8fdf99af8f8baf8ffffff6810f4645cf4e8fff8f9d9ff7133f5",
  "62f2f2ef19f86ff6f6f018f4721cf0ecfffcff55ff61b4f87333f3ffffffb36e22322e23b23e623a2e23ff",
  "ffff7e6e663a2e72f2ffa233ff3f3b3ff7722e32g13/23eb27f6fef77ee66777ffff3ae2a777ff7ffffff9",
  "151f50000158081341802f6ffffff99999d01f01498ff9c9fd9bf5557f58000f48f899c22e676ff10941f1",
  "db5446e7455755f11a01fbbbbffffffff817008181401801060981a10ffffff18100cffffff00ff0f55557",
  "f1553f5001000ffffff22f722f01180101c80ceffcc55555fffffff3373f3ffffffcdcccc4f44c5c444647",
  "e6676ffffff4ef545cdccdc55ff5555557f5557f7454444ffffff76e666f454c4544fc44c7f6455555f45e",
  "44cffffff"]

/-- Packed bitset 23 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask23 : Nat := sunMask% [
  "ffffff81402f000f219999b919133fffffff08102500003189ffa933733ff99bfd00002fff012922e623f8",
  "98a9110cf1446e65ddddfff1b1393333f3ffffff8fc98f26232f86012f1e030fffffff9f898f8e899f8eff",
  "8f17513f9f9bff464f4f0f010faeffaff6118f160d8ff66f6f57555f07a10ff733ffffffffe76667aaaaab",
  "a23f32baaaaaffffff2a2226f2223233ff3333733f3333f73222222f232a22f722ffffff322ea2676e66ff",
  "ffff23f22a3333f3ffffff814101888889a222223a2222ffffff08000433333322ff22f1513f1113f51ff1",
  "110f010822e622f11081100ff0ffffff5555ff01af087777f7ffffff814101ffffff810120180300ffffff",
  "08010401011000fff011513f3333f70001000f1108aaffaag12/447f4455555f01a1083333f3fffffff140",
  "00f00f01f00021f8020ffffffff800f4f10010f0ff00f1513ff113g10/45fcffe666f01091f00cf0f46e44",
  "f5555ff1af08f333f3ffffffc5e45445e445e7e6665de644ffffff4de54445e4544fff4455f57f55f7f545",
  "e4454fe54d77e666ffffff5fecc4ffffff77f77ff7f6fe77f7f7ffffff814000111f118888b819131fffff",
  "ff08000500001f00ff00ffffff1113f50f1000ffffff22e622ff1080100c80446e4455555f01a008g12/81",
  "402f115131c45464g14/62262262f200ff2011513f115ff5f04030ffffff66e666f050f0104ca0546e645f",
  "557f89e8a83f7ff3ffffff8140f18000f18000f19812f1ffffff8800ff8000f180fff1d555ff9113f580f1",
  "f19f11f9fffffff010f1f22ff3d57ff5d555ff81a0f9bf33f3g126/a14008201109a0f028f80208fffffff",
  "8000c64445c64ff4cf1513f3113fd200008fff10822e6faf01ff831fc88646e5c7555ff21a0083333fbfff",
  "fff8f40802622a38f00a01c0280ffffff0c0f8404119026ffa21551bf1f13f50400800ff18f26e6a3ff1f8",
  "0140c80446ecf5555df15af883733ffffffff89411f08001f8800ff18021fffffff08001f08001f08ff1f1",
  "9513f3b33ff081f1f0f011f3bf73ff9119f180c9ffffffffd555f4ff45f3b33g134/44464fff46641802f4",
  "ffffff2a232611131500ff0411f33f1113f50f02050f030f23e626ffffff988e8c666e66f5f75f01a20cf3",
  "33f7ffffff8f40f00f00018f002f1f0200ffffff0f00140ff0100fff001f51ff1f13f5ffffff0f01192fe6",
  "22ff32af1ffc80ff6e665f555f0fa00f3f33f3ffffffc54444555555800020181210ffffff4c4444898898",
  "44ff4411513f1f13f5f11f111f0118fffffff0108010fc80446e4477777f01f00f3333ffffffff9151f100",
  "00f1800030190200ffffff88888d11f11100ff0011513ffffffff00100ff010822e622ffffff100c80446e",
  "44ffffff01a0083333f3ffffffe150f0e898f9f998f8f89af8ffffff6810f46454f4e8fff8f9d9ff7113f5",
  "62f2f26f11f86ff6f6f010f0701cf0ecfffc7f55ff61b0f87333f3ffffffb36e22322e23b23e223a2e23ff",
  "ffff7e6e66322e32f2ff22337f3f333ff7322e32g13/23eb27f6fef776e66777f7ff3ae2a777ff7ffffff9",
  "151f50000158001341802f4ffffff99999d01f01498ff9c9fd9bf5557f50000f48f899c22e636ff10941f1",
  "d95446e5455555f11a01fbbbbffffffff815000001001801020181210ffffff181004ffffff00ff0f55557",
  "f1113f5001000ffffff22f722f01180101c80ccffcc55555fffffff3333f3ffffffcdcccc4f4445c444647",
  "e6676ffffff4cf545cdccdc55ff5555557f5557f5454444ffffff76e666f454c4544fc4447f4455555f45e",
  "44cffffff"]

/-- Packed bitset 24 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask24 : Nat := sunMask% [
  "ffffffadecffbffff9bdbdffbg11/bdbdfdfcecf9adffffbffffffdbffdfcffffffedf9feeefffcbef9bfa",
  "cf9edeefffdfdfffdbdfdbfbfffffffffafedffefafeffffdffbfafcfffffffbffdffffafffefffcfbffdf",
  "fbfbfffefffefafedefafffffffbfcfbfeddfffefeffffddfffedcfffbfffffffffefeeffbfaeabffbfbfb",
  "faeag19/bfffbfffffffbfbfffbeffaaafeffaaefffeffffffbfaeabefeeg11/eaeffbffbffffffefeffff",
  "fecfffffffffeeeeg19/eeffeeg11/dffffffefedcceefffefffecdfffffefffffffffdffffefecg12/bff",
  "ffbg12/bfff9fffffffbfffffffff99bffffbbfffbfbfffffffff99bfff99g22/dfffffdfffff99bffffbf",
  "ffffffdfeffffffc9fdfdfffdfecffffffffdfdfdfdfcd8fffffffffdfffdg15/cfffefefdffd9fffcf8g1",
  "6/c8fffffbffffffedecffeffecg20/dfdfffdecdfefffcdfdfdfffdfffdg14/eeg10/eccdg30/bffefeff",
  "ffbfbdffbg18/dfffe9fbfffacffffffbdfffdbg11/affefafffffffffe88fdfecffdffdffdfeb8g12/afe",
  "cffbffdbdfdfdg21/eeefaacffaabfffffbffffdfdffb9g13/cfffcfffffffceeeffffdffffeca8bffffbf",
  "fffffbfeeffafefffffbffffcfefffffffffdfffffcacffaffffffdfdffbdbffffeffffbffdfffffffffcb",
  "effffaffffdfffffdfffffdbeffffbg129/efeefcefffcdffffffffefeg15/eedcefffccg11/defffccfff",
  "fccffeefefffffffffefcefeeg10/eedcg15/efeffeeabfffffffeeeag14/effbafeffaaffffbffffffffe",
  "ffaafffffffeeeffffffaaffeeabffeeefffffffffefag13/afefffafacffbffffffdeeg11/dfffcfefffc",
  "ffffbdfdffbfbfffefffffafedffbffffffdbfffbfedg11/dfffffcffbg137/efeecffffffffcaefffffff",
  "fbfbffffdbfbdacffccfdffbffdffffbfff9dafffafafeefeffffffffae8cfffffffdffdfffffffffbffff",
  "fffffbfeffabfaf8bbfbfbfbfefffffffffbfbfffffff9affffffbfffffffbfffffffffbfff9bg10/affff",
  "f8affefefffffdfffaf8g13/efeefeg13/efeg16/aeffeeffeeffffbg15/efbafffffffebeaafffeaeeeff",
  "eg11/efffbg17/eff9ffffbffdefefffffffbdfffdfffffdfdffacbdffbffffffffdg10/bfeffaffffffbf",
  "ef8dfcefcfffffffffef88bffffbfffffffdfcfafffcfffdbffffcbeg10/bffffefcfefefffafdfdfffdbf",
  "fffefffefffdfafffefefcbefeffbefafcfffffffdfffdbefbffbffbg12/bfaefbbfbfffbeaeg15/eeffaf",
  "effbabfffbfbfbg35/eeg10/aebag13/dffffafae9fbdbdbfbcaeffffffffbdbdfffdff9fbcffffbffdbff",
  "dffffafffffafed9fbeeeffffbe9fbfbdbfefeefffdfdfffdac9fbfbg10/dfff9ffff99fdfffffdffdg20/",
  "dffdffdfffffdfffdffff99g11/bfdff99ffff99fffffffdffdg12/bfffffffdecfcg13/eeeg11/dfdfdec",
  "dcfdfffdfdfdffffffffedffccfffffffeeefffcfecfffefececffeffffddffdecdcffffff"]

/-- Packed bitset 25 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask25 : Nat := sunMask% [
  "ffffffbfffffbfffffbfbg15/bfbffffdffffbdffffbffffffdbffffcg17/cffffffafffefeffffdffffff",
  "bfffbfbfffffffffbfffffffffeg11/cg25/bfffffbfffffffffefbg15/effffdg11/ddffffdg14/efeeg1",
  "6/eeeg19/bg11/bfffffbeffeabffffeeefffefffffffffeefefeeg19/bg166/dg29/dg23/dfffffdg22/e",
  "ffffffcbfdfdfffdffeffffffffdfdfffffefafffffffffdg19/efffffffdfffbfffeg19/afffffbffffff",
  "ffeeg29/dffffecg34/eeg11/cg37/eg34/dffffffeffffffbdffffbg11/effefag15/ecfffffdffffefag",
  "12/bfffffbffffffdfdg25/bfdg10/bffffffdfffbg33/dfffffdfbbffffbffffffbffeffafefffffbffff",
  "cfefffffffffdfffffcefffbg11/bdfffffeg17/dffffffag10/dffffffbeg140/efffcfffffffffefeg15",
  "/eedeffffceg12/efffceffffdeffeefeg12/efeeg29/efeffeeebg25/efffaffffeag13/effeafffffffe",
  "eeffffffebffffffffeeeg25/afefffaffeffbffffffdeg12/dfffcfefffdffffbdg10/efffffbg19/edg1",
  "7/cffbg141/dffffffffdg10/bfbffffdffffbffffffdg10/bfffdg21/bfdffffffffdffdfffffffffbfff",
  "ffffffbffffeffefcfbfbfffffefffffffffbfbfffffffdag14/bfffffffffbfffdg11/efffffcg11/dfff",
  "eg146/bg10/eg23/efbdg11/dg12/effaffffffffefcffeefcg18/bg11/ag13/dg21/efffffffdfffffdff",
  "fffffffefffffefffffffdffffffbg17/bfffffbffbg14/aeffffbfffffeeg70/eeg10/ag21/bffffffdfd",
  "fffdg11/dfdfffdffffbdffffbffdfffdffffafffffaffffffefeg11/dfffffffffdfdfffffcffbg22/bg6",
  "5/bfffffbg29/bffffffffeefeg13/eeeg21/dfffffdg10/edffcefffffffeeefffdffefffffffeeffefff",
  "ffdfffeffeffffff"]

/-- Packed bitset 26 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask26 : Nat := sunMask% [
  "fffffffffeg67/bfffefffffffbfffcg11/dg40/efdg28/dg16/edg10/bfdfffedffffeffffffddfffefff",
  "ffbg11/eeg16/eeg46/effbfffffeg14/eg14/efffffbg196/dbg22/dfffffdffffffbg33/eeg28/dg30/d",
  "ffffcg19/eg15/eg47/dg35/dg35/efeg69/efag10/dfffffcfffffdffffffeg14/eeg79/effffffffefef",
  "fffdffffeefeg68/bg29/eg17/bfffffbg193/eeffffcffffefeg106/eeg17/affffffffefeg76/dg35/dg",
  "11/dfffffeg154/eeg48/effffefeffffffffeeeg21/bg11/effeg50/bg14/bg16/eg15/ag155/efeg54/a",
  "g10/efffefcg12/bfffffbfffffffffefbg50/bg12/dfbfffeffffbefffffeg11/dffffbeffffbffbg26/e",
  "g35/bg47/bg35/eg49/dg11/dfffffffffeg11/afffffbg86/bffffdbffffdg24/bffffffffeeg16/eeg53",
  "/efffffedfffffefffffefffffdg13/"]

/-- Packed bitset 27 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask27 : Nat := sunMask% [
  "g12/bffffffffdg14/bg25/bg12/dg13/bffbdfbeffeg11/dffbfbg11/efffffag11/efdg46/dg16/edg11",
  "/ddfffedffffbg11/eeffbfaeafffffffffeeeg31/bfbfffbfffaeffffffeffffeffffffffaeabeffeg13/",
  "effbffbg196/dg23/dfffffdg34/dfffffeeg28/dg35/cfeg17/eg14/eeg83/ddg34/efeffffbg43/bffff",
  "fbg11/effefag15/ecfffffdffffefag18/bffdbffffdg38/bg44/dfffffdg20/eg49/bg47/bfffffbg139",
  "/dg53/ceffffdffffefefffffffffefefffeg34/eeafffffffffeeeg29/bg11/aefffffffffeffffffaaff",
  "fffffffeeg27/efffafacg10/eg33/bfbfffefffffaffdg16/edg17/dffbg161/bg21/bfffffffbfffbg60",
  "/ag50/bg13/bg11/afffffaag14/ag143/eg13/efffffffbg21/bg24/ag16/cg18/bg11/eg71/efffffeff",
  "bffag14/bg71/bg47/bg21/bfbffffffdffffeeffffffffbg20/dffffffffafffffaffffffffefffffefff",
  "fbdffeffefffffdffffacffffbg14/bffff9g53/9g12/bg10/9bg23/bffffffffeeg16/eeg38/efffcg10/",
  "efffffeefffefefefffefffffdfffefffffffff"]

/-- Packed bitset 28 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask28 : Nat := sunMask% [
  "ffffffffeefffffffffdg18/bffffdfdg16/bffffcffffffeffffeeffffcffffffacffffeffffffdffffbd",
  "ffffbg31/eg47/eg16/dffffffeg10/dcg15/eeg16/eeg39/efffaffeffefefffefffffffffeffffeg12/e",
  "fefffffbg148/dg18/9g23/9g28/dfffffdfffffd9g34/cg28/dg19/cg11/dfffcg18/ccg63/dg35/dg37/",
  "efffffffdg25/eg19/dg17/ag16/cfffffdg32/dg45/dfdfffdg57/eg17/eg15/cacfffffffffdfdffffff",
  "fffeg17/cbfffffbg10/dffffffbeg136/eefeg32/eefcg17/dffffecffffccffeffeg14/eg68/bg22/eaf",
  "fffffffeffffffffbffffffffefefffffffffefeg50/eg13/dg35/dg11/dg172/bffffdbffdfffffffdg36",
  "/bg23/bg11/effeg26/bg23/bg31/eg15/afeg153/efeg18/dfffffffdg11/dg12/effaffffffffefcffee",
  "fcg18/bfffffffffefbg15/eg17/cg40/bfffffbeg11/dffffbeffffbffbg26/eeg82/bffbg25/dg18/bff",
  "ffdg13/dg18/dffeefffffbfffffbg10/dfdffffbddg90/bfffffbg29/bffffffffeefeg14/eeg15/decfc",
  "fffffffdfdfffffffffdffecfffffffeeg13/effeffeffffddfffecdcffffff"]

/-- Packed bitset 29 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask29 : Nat := sunMask% [
  "fffffffffeeg58/eefffffebfffefffffffbfffdfbffffeffffdg34/efffffeg41/efffffeg11/bfdfffff",
  "ffffefffffffdfffbfdfffbg11/eeg16/eefeg44/effbfffffeg35/bg11/bg64/dbffffffffbfdbfffffbg",
  "14/bg79/dbffffdbg22/dfffffdfffbfdg17/eeg15/ecg12/eg46/dffffdg11/ddfffffdg16/efeg10/eeg",
  "16/eeg32/edg17/dg35/eeeg11/effffdg40/eceg14/bfdg17/dg21/eeg12/eg16/eeg27/eeg28/efeffff",
  "dg89/dfbffffffffbefbfffffbg14/bfffffbg131/efeag56/efcag11/afffffag22/dg34/eceg39/ecaff",
  "ffcg18/bffffcg93/eddfffffffffbfdffffdg11/dffffffdg147/effeffeeg13/eg26/eeg11/efeg32/bg",
  "11/effag10/efffffeeg47/bg17/bg14/bfffffbffbg28/dg46/ddbg10/dbfffdg18/dg18/bg14/efeeg10",
  "/eg27/efeafffdfbg41/bfffffffffeg29/eg29/efffffdfbfffefffffefffffdfbfffffffffdg13/bg22/",
  "eeffefeg11/eeg44/beg22/bg35/effeg38/effeffffdffffffeffffdeffffffffeg11/bfdfffbg73/dbg1",
  "1/bffffdbfffdfbg23/bffffffffeeeg15/eeg59/edg11/efffffdg13/"]

/-- Packed bitset 30 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask30 : Nat := sunMask% [
  "fffffffffeg71/eg11/dg52/eg47/eg11/bg11/eg17/bg456/dg101/dg17/dg35/eg119/eg88/effffffdg",
  "100/bg23/bfffffbg438/dg17/dg11/dg160/eg54/eg34/bg113/bg155/eg102/eg65/dfffffefffffeg17",
  "/dg100/bg23/bg35/eg71/eg11/bg249/"]

/-- Packed bitset 31 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask31 : Nat := sunMask% [
  "g93/dg136/bfffffbg209/bg23/bg119/bg204/dg17/dg112/bg239/bg23/bfffffbg438/dg17/dg11/dg4",
  "49/dg17/dg101/dg137/dg11/dg100/bg23/bg119/bg102/dg146/"]

/-- Packed bitset 32 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask32 : Nat := sunMask% [
  "g77/bg11/bfffdfbg140/bg80/bg41/bg197/bg147/dg89/dg17/dg251/dg91/bg11/bfffffbg14/bfffff",
  "bg134/bg71/bfffffbg225/dg17/dg11/dg250/bg80/bg32/bfffffbffbg75/dfbg11/bfffdg221/dfbg15",
  "/dfbfffffffffdg13/bg110/bg119/bfffffbg86/bfffffffffdfbg23/bg120/"]

/-- Packed bitset 33 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask33 : Nat := sunMask% [
  "g93/dg11/dg100/bfdg17/dfffbfdfffbg199/dfffffffffbfdg21/bg109/dfffffdfffbfdg95/dffffdg1",
  "1/ddg106/dg251/dg100/bg23/bfffffbg271/dg47/dg23/dg95/dg11/dffffdg11/dffffffdg243/bg119",
  "/bg348/dg100/bg23/bg85/dg11/dg21/bfdg95/dg119/dg17/dg13/"]

/-- Packed bitset 34 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask34 : Nat := sunMask% [
  "fffffffffeeg10/dg14/bg21/bfffffffbfffafffffabaffeaffffdabfffcfbefffeg10/dbfbffffbfffff",
  "fffefdfffbfffcffdffdfeg30/dffdfffffcfefffcffdffeffffffffddfffedffffefffffffffdffddfffb",
  "g11/eeffffbfffefffffffeeg49/bafffbeg12/efeg13/bfbffffbg130/bfffffffdffdg36/bg11/9f9ffd",
  "9bffffbbg12/dfffdfffffff9fbd9g16/ecg10/dfffffeeg28/dg29/cdffffcfeg16/dg15/eedg46/dffff",
  "ffffdfffffcffdcfffffeg10/ddg34/e8edfffffeffffedfffdfffffffbg23/dfffffaffffeffffffaffea",
  "ffffd8ffffd9fffefcfffffff9ffdbg15/eefffffdffcffceeg36/dg32/caedfefefffffff9ffdffbg25/e",
  "g56/bg17/bg14/bfffffbg137/bg53/ef8effff8bbffffafffffaffffceg16/dfffbffbg14/bg12/ecg29/",
  "bfffffffffef8eg10/abffff8affffffffefcg29/bfdfbdffffffffdfefffffffffbg20/dffffffffefffb",
  "faffdbg15/edbg16/dffbg145/eeeeffeeg30/bfffffffbfefafffffffaffeaeffffffffeeeeefffeg15/b",
  "g11/effadfffffdfffefdfffeg47/bbffffbbffffafffffaaffefefffffffffbfbfffbffbffffffffeecef",
  "ffdffcffceedfffdg28/dffdfffffffffdfdffd9bfffffffffe8afffc8eefffdg15/bg15/dfffffdfefffd",
  "fefeg29/bg11/bffffffbffffaeg10/afdfefcfffffffdfff9ffffffbfffffffffefafffdg11/eg29/dfff",
  "fffffefffffeffdfbfffefefffefffffcfaeg14/dfffffffbg58/bg11/bg17/bg21/bfbg19/dfbdfffffdf",
  "fdfeeffffffffbg20/dbfdg11/8ffdbfaffefffffcbffffdbfcfefffffffff9fbdbfffbg14/bdffdffdfff",
  "ffdg45/9g12/bfffffffffd9bg23/bffffffffeecfffffffefeeefffeeg32/dfffffcfefcg16/ecfffefef",
  "cfffefffffffdfffdfffffff"]

/-- Packed bitset 35 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask35 : Nat := sunMask% [
  "g21/dg14/bg21/bfffffffbfffaffffffbfffefffffffbfffdfbg15/dffbg13/efffffbfffdffdffdfeg30",
  "/dffdfffffcfffffcffdffeg13/edg34/eeffffbg11/eeg49/beffffeg12/eg22/bg130/bg47/bg11/bf9f",
  "fd9bg18/dfffdg10/dg17/eeg10/dfffffeeg28/dg29/efffffcfeg32/eeg83/ddg34/eeedg47/dg17/eff",
  "eg18/cg10/dg26/dg41/dg35/dg100/bg17/bg214/8eg11/ag11/eg23/bg14/bg12/eeg29/bg11/aeg17/a",
  "g10/eg31/dfbdffffffffdfeg30/dffffffffefffffag19/edg172/eg31/bfffffffbfffafffffffeffefe",
  "ffffffffeeeeg35/bg12/dg51/bbg50/eeeeg64/bbg11/bfffeaeeg35/dg173/efffffeffffbfffffeg11/",
  "aeg155/dffdfffffdffdfeeffffffffbg21/bg19/effffffffefffffdbfcg14/dg19/bg12/dg45/9g12/bg",
  "10/9bg23/bffffffffeeeg15/eeg32/dfffffcfffcg16/effffefefcfffeg19/"]

/-- Packed bitset 36 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask36 : Nat := sunMask% [
  "g77/bg11/bfffffbg23/bg57/dg17/dg40/bg80/bg41/bg195/dfbfffffbg93/dg29/dg89/dg17/dg17/dg",
  "119/dg223/bg17/bg20/bg206/bfffffbg207/dg35/dg277/bg65/bg41/bg57/dg17/dfbg11/bfffdg203/",
  "dg17/dfbg15/dfbg260/bg86/bfffffffffdfbg23/bg120/"]

/-- Packed bitset 37 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask37 : Nat := sunMask% [
  "g36/bg29/bfffbffffffbg11/bfffffbg18/bffffbg14/bfffdfffffdg32/dffdfffffdffffffffdg17/dg",
  "22/bg17/bg62/bffffbg31/bffffbg178/bg16/d9bffffbbg12/dfffdg76/dg29/dg107/ddg16/ddg49/df",
  "ffdg31/dg32/ddfffffdg79/dg33/bfdg100/bg17/bg20/bg193/9g12/bg10/dg24/bg58/bg11/bg11/bff",
  "ffffbg42/dfbdffffffffdg11/bg20/dg35/dg204/bg11/bg11/bg48/bg12/dg52/bffffbbg35/bg15/dff",
  "dfffffdg32/dffdfffffffffdffffd9bg15/d9g21/bg15/dfffffdg178/bg17/bg156/dg11/dg11/bg21/b",
  "g35/bfdg19/bg14/bdffdffdfffffdg45/dg12/bfffffffffdbbg23/bg66/dfffdg49/"]

/-- Packed bitset 38 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask38 : Nat := sunMask% [
  "fffffffffeeg47/bg17/ebfffefffffffbfffcfbffffeg45/eg30/dg17/dg11/dffffefffffeg17/bg11/e",
  "eg16/eeg49/bfffffeg14/eg20/bg130/bg47/bg11/9fffff9bg22/dg29/eg16/eeg28/dg29/dfffffcfeg",
  "33/eg47/dg17/dg17/dg35/eeeg16/dg99/eeg187/bg17/bg14/bfffffbg193/8eg11/ag63/ecg29/bg11/",
  "8eg17/ag10/cg76/dg12/bffffdbg15/edg172/eeg30/bg11/bg10/efeffffffffeefeg20/bg11/effag64",
  "/bbg17/bg14/bg37/dg47/9bg11/bg56/efeg29/bg18/bg20/efcg18/bfffffffffeg47/dg17/dfbfffefe",
  "fffefffffefag23/bg70/bg39/bg35/eg31/bg17/bg21/eg11/bfffffbg73/9g12/bg11/bg23/bffffffff",
  "eeeg15/eeg59/effffefffffffeg19/"]

/-- Packed bitset 39 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask39 : Nat := sunMask% [
  "fffffffbeefffffffffdg18/bffffbbdfffffffffbffffffbffdffffffffaffdfafefff8bffdf9bdfdfcef",
  "fffffdffffbffdg14/eg17/efcg15/bg17/bffffeffffffeffffefffffebfdfffbfffffefefffffdfffafc",
  "g15/eeg16/eefafffffffeeefeg13/bg11/afefaffeffafafffefffffffbfffbg15/efeg13/bfffbg14/ee",
  "eafffffffaafeeffbg10/bffffffbffffffffbffefc8fefffbfbbfd9g15/dffffafe8g13/bg20/dfffffff",
  "fbfffffbbg26/9g28/dfffffdfffbfd9g13/bfffeg15/ecffffffffbfffefbg33/cfffefeffffddfffdfdf",
  "fffddfffddfffffccg71/dfffffdfffffdg15/dfdg31/bfefeg25/bfefffbg21/dfffffdfffffffbfefaff",
  "ffdffbfff9ffffecffffdffffffcg14/eeg28/eeeeg23/dfdfefcfffffffefffeg13/cefecfffdffffeeee",
  "g13/bfefffffffffdfffffffffdg13/bbdg16/bffffefffdg13/cbffdffbg10/dffffffbefdg134/effag3",
  "3/dg19/dfffee8ffffc8fffefag16/dcg63/dg23/ee8ffffcg11/d8fffffbfdffcffffddfffffeag45/eg4",
  "8/dffffdg11/dffffffdg153/eefffffffffaafeeffbg10/bg23/bfefefffffff9bg10/dffffffafecg14/",
  "effeg14/effaffffffffbg23/bg11/affbg17/bg14/afeg134/bfffbfffffffdffffffefe8fffffffeffef",
  "fbg11/bg11/cffefffbff8fffefafffffff9bffdfceffcffffffffbff9g13/bfeg17/efbfffffffabfffff",
  "fdfffffffffbffffffbffffafeffffbffbfffefffabffffbbffbfefffffffdffffbeg34/eefbg32/bffffb",
  "g17/abffag11/effffffffbffbg25/dffffffeffeffffffffbg26/dfdfffcffbfdcfefffeffffdcffbffdf",
  "ceffcfdffdfffafdg36/dfffffffbbg26/dfffff9fffffffbfffbf9bfd9f9bdf9ffffddg26/eeg16/eefff",
  "ffffffefffffffdg33/efeffffffdffffffdfcffedfdffdg13/"]

/-- Packed bitset 40 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask40 : Nat := sunMask% [
  "fffffffbeefffffffffdg18/bffffbbg20/dffffffffeffffag12/bffffeg12/bffdg73/eg11/efffffeff",
  "dg11/eg11/cg15/eeg16/eefeg25/bg11/afffaffeffffafffeg27/efeg32/eeeeg46/dffeffffffffddg2",
  "0/efecg13/bg20/dg42/9g28/dfffffdfffffd9g13/bg20/dg59/ddg193/bg85/eg55/dfdfffcg25/eefef",
  "ffffffffeeeeg13/bfeg33/bbdg16/bffffeg17/cg24/beg136/effeg33/dg19/dffffecffffcffffffeg1",
  "06/e8g28/cfffffdfffffeg95/dg23/dg164/bg17/bg23/bg48/effeg14/effeffffffffbg23/bg11/eg35",
  "/afeg153/efeeg13/bg11/bg27/affffffffbffffeeg28/bfeg17/efffffffffbbffffffdfffffffffbfff",
  "fffbffffag17/abg10/eg12/beg34/eeg82/bffbg25/dg18/bg26/dfdfffcffffdg11/dfffbfffffeffffd",
  "ffffffbfdg36/dg35/dfffffdfffffffbfffbf9bfd9ffbg35/eeg16/eeg17/dg33/effffffffdffffffffe",
  "ffefffffdg13/"]

/-- Packed bitset 41 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask41 : Nat := sunMask% [
  "g105/dg76/bg23/bfdg21/bfdg189/bg13/dfffffffffbfdg21/bg109/dfffffdfffbfdg35/dg59/dg17/d",
  "g435/bg47/bg325/dg23/dg107/dg16/dffffffdg309/bg11/bg275/bg71/bg23/bg18/dg76/bg23/bg23/",
  "bg85/dg11/dg17/dfffffdg93/bfdg11/dg107/dg17/dg13/"]

/-- Packed bitset 42 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask42 : Nat := sunMask% [
  "fffffffffeg55/dg15/efffffffdfffdg11/dg40/eg35/bg11/eg11/bfdfffffffffefefffffdfffefcg15",
  "/eeg16/eefeg44/effffffffeg27/eg19/bg64/dg11/d9g101/9g28/dfffffdfffffdg34/ecg59/ddfffdg",
  "18/dg78/dg21/dg35/efeg53/dg15/efaffffdg17/dg21/eeg55/dfffffdg26/efeffffdffffeeeg69/bff",
  "ffffffdg14/bffdg20/beg136/effag53/dffffe8ffffcffffffag106/e8g28/cg107/dffffdg11/dfffff",
  "fdg153/eeg100/effeg17/eg32/bg11/bg35/afeg138/bg14/efeeg99/eg52/bg11/bffffffeffffbg18/d",
  "fffffeg34/eg35/bg23/bg23/bg35/effeg35/dg10/dffffffeffffdeffffffffeg11/afdg36/dg35/dfff",
  "ff9g11/bffffd9g38/eeg16/eeg53/effffffdg11/efffffdg13/"]

/-- Packed bitset 43 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask43 : Nat := sunMask% [
  "fffffffbg11/dg23/bg21/dg13/bg25/dfffffffdg94/dg23/dg74/bfffbg55/bg29/bffffffbg10/bffff",
  "ffbffffffffbg14/bfd9g15/dffffbff9g13/bg20/dffffffffbfffffbbg26/bg28/dfffffdfffbfddg13/",
  "bg20/dg59/dg11/ddffffdg170/bfffffbg141/dfffffdg29/dg25/bg11/dg23/bbdg16/bg47/bg194/dff",
  "fffdffffdg24/dg89/9g28/dfffffdffffffbg94/dg16/dffffffdg182/bg23/bg33/dg68/bg11/bg172/b",
  "fffbg43/bg27/bg26/bffbg13/bg29/bfffffffdfffffffffbffffffbffffbg18/bg18/dffffbg95/bffbg",
  "20/bffbg25/dg47/dfffdffffdg11/dg14/dffdfffffdg72/dg13/bfffbffbfd9g10/ddg63/dg42/dg12/d",
  "fdffdg13/"]

/-- Packed bitset 44 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask44 : Nat := sunMask% [
  "ff0fff3f7f333fff02af0f2abf3f2fbf9f9fbf9ffb2f4f02bfff9b2f0f226f2f023f0fa6afff536f8f82bf",
  "cfaaff0f4a6fff362f0f0fff0ff22f2f22g122/2ef26f6ef72f2e22ef2ff2bfaebffffeaffffffbbfeeff3",
  "f3f372f2ea26f2e2f2f2ea6fffef26fbea2bfeeaaff2f2a6ffe326f2e2ffffff22f2ea2g126/5f44675f44",
  "467f6666ff4fffffcccf5f55f75f45c67f5f575ff6767fe6e67f66f6dffc5e5fc4c65ff46ffff44e5ff446",
  "5f444fff64f6ffffffff86f60fc42aaf86020f8422ffa62f8f8c8f9f9df32fc4021f95134fc466ffffff0f",
  "f4f68ff4124fcfc61fcc22ff840a4ff4028f841fff84f22fa62fff1ffb8fccf3ffffff3f37f3fff64f8f8e",
  "cf1f15f30f44639ffddbffffff7f06431f04c7fff4534f84c31f4463ff144b4ff4432f266fffffff2f2e63",
  "fff4f65ff4664ff40a6ff4329ff60faffcaf1ff5f30ff5071ff513ffffff4ff6022ff4f69ff51f4ff4823f",
  "f626fff40a5ffc020ff40ffff4f2ffffffff64f28f4422afcd128f44229f4f0f8fcc8fffffffcf56129fdd",
  "db9f5533cf4602ffcc8e8ff41fffcfc69f4426ffffffdff55f8f440fffc4f2ef6622ff0ff32ff6620f0443",
  "6f26629f46cfcfcccf3f55f34fcfc61f155fffffff5f06420f04d6cff452ffffff1f5ff7ff044a5ff55f0f",
  "8ccfff0cff2f2766ffa6ff1f446f0f040f4f446f9f8e8f8f8cafff15ff4f444f1f151f0f04af4f060f1f04",
  "8fcff45f4f848f9fcfafff249f4ff40f2f041fff0cff6f263fff44f6ffffff0f44020f54229f470f8fcc8f",
  "1fd5f34f44021f5f571f55226f6623ff4486ffffff4fcc823f662fff640aeff6228f44ffff44f32f6622ff",
  "37f23f6f662f26222f2622ff262fafaeaf3f37f3af66627f37332f2626ffffff2f26a6affefa6fa6a27f66",
  "22ffffff6ff6222ff62fff36f2fffffffffdfb8fccfb8f8cffafaefb9f8eff8f8cff9f9dfbafccfb9f9dff",
  "8f8dfbcf8efb8f8dff8ffcfbcf8cfbdfddffff8dffffffff8f9fffff8cfbafaefbff9cfacfdcfbcf9cffcf",
  "9cfadf9fffcf9cffffffffcfddfbffffffdf9cfacfdefecf9cffeffefaef9ffadfdcfaff9dfbfffcfadfdc",
  "ffff9cfaefbefaff6cf3ffffffefefceffffff9f2eff8fbc9f3f3ff30f6c021f3d130ffd22cfaf8a0f2f87",
  "8ffc124fac825ffff6ffecce4ffc468ffc0fff2cf26f6ee6ff95fb1ff5331fb5131f9533dfd75fbfbfbf1f",
  "d7f31fd513ffffff1f9533ff97133fb7bffff713df9d9b1fd733ff951b5ff7d75f951fff97ff3ff7f3fff6",
  "f22f66222f26222ff622ff777fafbfaf3f37f3afefea3f37333f26236f2626af66e6bff7336ff6af3f6622",
  "ffaeaa6ff6322f262fff6ff22f2622ffcff25fcfbf1fcf821fcff2ffdfcfffffff5fdff71fff821fdf93ff",
  "cfa27fefa2ffdf97ffffff7fefa21fefa2ffcfca5fff8fffcf8fffcff23fffe2fffff62f5f322f1f022f1f",
  "22ff7f4faf9f8f3f3ff32f5f023f3f9f2f1ff26f5f462f3fa6afff9a6f9fa63f5f22ffffff6fff06ff1f8f",
  "ff1fff6f7f66g12/1f95dfdf55ff9f1fff9f9d9f1f1fff9f559f1f159f5f55ff5f9f9g19/5f55ffff15bff",
  "ff59f1f179fff37ff3f37ffff55ffff55af9f159f8f04af9f86ff8ffccf1f15ff0f448f9f15ff8f44af4f4",
  "68f8f8c8f8ff69f4f848f1f44afff0caf6ff48f0ff48fff04ff2f26effff5f35f55f35f15135f57fbdf171",
  "fdf9d9fff37fb5f5513ff15135f5f775f17135f9597dff5575fd5f37f5533ff159bfffddb5f151ffffffff",
  "f373bffffffff4c67ffcccf4f4467ff6e6fdfdddf7ff5f7ffffff5f55f74f44f74f464fcf44c7cff4d7ffc",
  "4cf5f4467ff444f4ff447cf444fff66ff6f66f7"]

/-- Packed bitset 45 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask45 : Nat := sunMask% [
  "ff0fff3f5f333fff022f0f22bf3f2fbf9f9fbf9ffb2f4f02bfff9b2f0f226f0f023f0fa6afff136f8f82bf",
  "cfaaff0f0a6fff322f0f0fff0ff22f2f22g122/2ef26f6ef72f2e222f2ff2bfaebffffeafbffffbbfeeff3",
  "f3f332f2e226f2e2f2f2ea6fffef26fbea2bfeeaaff2f2a6ffe322f2e2ffffff22f2e22g126/5f44675f44",
  "467f6666df4fffffcccf5f55f75f45465f5f575ff6767f66667f66f6dff4565fc4c65ff46ffff44e5ff446",
  "5f444fff64f6ffffffff86f20fc4220f86020f8422bfa62f8f8c8f1f95f30fc4021f95134fc466ffffff0f",
  "f4f68ff4124fcfc61fc422ff840a4ff4020f841fff84f22fa62fff1ff30f44f3ffffff3f3773fff64f8f8e",
  "cf1f15f30f44639ffddbffffff5f06431f04c7fff4534f84c31f4463ff144b4ff4432f266fffffff2f2663",
  "fff4f25ff4660ff4020ff4329ff60f8ffcaf1ff5f30ff5031ff513ffffff4ff6020ff4f69ff51f4ff4823f",
  "f622fff40a5ff4020ff40ffff4f2ffffffff44f28f44228f45128f44229f4f0f8fcc8fffffff8f56129fdd",
  "9b9f5533cf4602ffcc8e8ff41fffcfc69f4422ffffffdff5578f440fff44f2af6622ff0ff32ff6620f0443",
  "2f26629f064fcfcccf1f15f34f4f461f155fffffff5f06420f04d68ff452ffffff1f5f73ff044a5ff55f0f",
  "044fff04ff2f2762ff26ff1f442f0f040f4f446f9f8e8f8f8cafff15ff4f444f1f151f0f042f4f060f1f04",
  "8f8ff41f4f848f9fcfafff241f4ff40f0f041fff04ff2f263fff44f6ffffff0f44020f54229f470f8fcc8f",
  "1f55f30f44021f5f131f55226f6623ff4486ffffff4fc4823f662fff640a6ff6220f44ffff44f32f6622ff",
  "37f23f6f222f26222f2622bf262fafaeaf3f37f32f66223f37332f2622ffffff2f26a6affefa6fa6a23f66",
  "22ffffff6ff6222ff62fff36f2fffffffffdfb8fccfb8f8cfbafaefb9f8eff8f8cff9f9dfb8fccfb9f9dff",
  "8f8dfbcf8efb8f8dff8ffcfbcf8cfbdfddffff8dffffffff8f9fffff8cfbafaefbff9cfacfdcfbcf9cffcf",
  "9cfadf9fffcf9cffffffffcfddfbffffffdf9cfacfdefecf9cffeffefacf9ffadfdcfaff9dfbfffcfadf9c",
  "ffff9cfaefbefaff2cf3ffffffcfefceffffff9f2eff8fbc9f1f3ff30f6c021f3d130ffd22cfaf8a0f2f87",
  "8ffc124fac825ffff6ffecce4ffc460ffc0fff2cf26f6e66ff95f31ff5331f95131f9533dfd75fbfbfbf1f",
  "97f31fd513ffffff1f9533ff97133fb7bffff713df9d9b1fd733ff951b5ff7571f951fff97ff3ff7f3fff6",
  "f22f66222f26222ff622ff777fafbfaf3f37f3afefaa3f37333f26236f26222f26a6bff7336ff6af3f6622",
  "ffaeaa6ff6322f262fff2ff22f2622ffcff21fcfbf1fcf821fcff2ffdfcfffffff5fdff71fff821fdf93ff",
  "cfa27fefa2ffdf97ffffff7fefa21fefa2ffcf8a5fff8fffcf8fffcff23fffa2fffff62f5f322f1f022f1f",
  "22ff5f4faf9f8f3f3ff32f5f023f1f1f2f1ff26f5f462f3fa6afff9a6f9fa23f5f22ffffff6fff02ff1f0f",
  "ff1fff6f7f66g12/1f159f5f55ff9f17ff9f9d9f1f1fff1f559f1f159f5f55ff5f179g19/5f55ffff15bff",
  "ff59f1f179fff37ff3f37ffff15ffff55af1f159f0f04af9f06ff8ffc8f1f15ff0f448f1f15ff0f04af4f0",
  "68f8f8c8f8ff69f4f848f1f44afff04af4ff48f0ff48fff04ff2f26affff5f35f55f35f15135f1733df171",
  "fdf9d9fff37f35f5513ff15135f5f775f17135f1597dff5575f95f35f5533ff151bfffd9b5f151ffffffff",
  "f3733ffffffff4467ffcccf4f4467ff666fdfdddf5ff5f7ffffff5f55f74f44f74f46474f44c7cff457ffc",
  "4cf5f4467ff444f4ff4474f444fff66f76f66f7"]

/-- Packed bitset 46 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask46 : Nat := sunMask% [
  "g16/afbfcfafbfbfffbf9fbfffdfffefcfcg11/efeffffebfffeeafffdg11/afffdfffffffbfafff9g153/",
  "2fffbfbg17/efffff3fffff7fbffffeff2fffaeffffff6fbef6ffeeefffefee7fff3f6ffeg154/ef6fffff",
  "ffffdcffffddffffdfdfffff57fff67f7ffffe7fffffdffddfffc4f6fffffffffcfe5ff75f7ff67g19/6ff",
  "ffebfbff7efa7ffffbf7g15/efefffffffffe76fffffff2ffffebfff767feff6ffefffffefeeffffffag14",
  "/77g22/7fffff7dfffdeefffddffffcg18/effffffcfffffffffeef7ffcf6fffdfdffff7fffff67g19/5ff",
  "dff4ffcff6ffe7fdfff5feffceffffdffefffef5fff7fffffff7ffefe6ffffeffffff4ffcfffffe6ffffff",
  "f7fff7f4ffd7g139/eff7ff8f2ff7ef267f9ff7ffcffcffffddffefffde9f3f5g17/decff4g16/ccdfffff",
  "ff8ffcdg10/77g15/eeffffeeffbfffffbfbeag13/bfbfbfffaeefefffffffffefeffeffffbg13/bfffffb",
  "faffebg11/bg19/5ff4efdf575fdfdcefffddffffdfef5f7f57ff7f6f6ff7f7ffffcefffffffffcg11/cee",
  "ffffffcffcg11/777g11/76faeaf6fefbfffbfffafbeafffffffffefefffbfb7ffe6eg13/affeffffaefff",
  "ffeag11/bfeff6g20/dffdff8ffcffafaeffbfffff9ffcffffddffefffff9fbg12/effbg11/cffcg10/cdf",
  "fffffff8g37/bfffffbffffffeg22/befffffefeg21/eg158/5ff5f73fbfb71fd5bfdfd75fbfbfbfffdfff",
  "ffffdfffffffffb7fffff7f73fffbffff7f7ffffffffd73fffdf9f5ff7df5ff5g25/e3fbfb73ff62ffff77",
  "fafffafffffffeffffeffffffffa62g11/eeffffff6ff6ffffe62fffeeaeffffff2ff63g11/77g26/dfdg1",
  "7/df9fff9g12/effffbfffffffffeffeffefafffdfffffffdfffffdg19/effffeff7fa6afdfafff7f5fef9",
  "g11/dfce3f3f9fffffff6ffff62fffefafff9e6ffff7g16/3fffff9g11/77g12/dfffdfdfddffdg13/dfff",
  "ffdfdfdfffdffff5g28/d5g11/7ffdfffdg139/dffdff5ffd9fffffffff97dffffdbfffffffffdfffff775",
  "7ff7f7fffffff7fffdfdffddfffffffff55bfffdd9fffffdf5ff51g11/3g121/"]

/-- Packed bitset 47 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask47 : Nat := sunMask% [
  "g18/bfffffbg41/bg35/ag416/dg17/6ffffffff7fffffdffdfffff4g11/cff5g29/7g11/eff7g44/2ffff",
  "fbfffff7g23/ag14/7g131/dff4ffcff6ffeffdg23/dg17/eg11/4ffcfffffeffffffff7fffffeg146/7ff",
  "8fffffeffeff9ff7g11/dffefffff9g23/cffeg17/cffffffffaffeg29/efffffeg35/eg17/eg26/effeg3",
  "5/cffdff7g11/dffffffffdg32/cg11/cffffffffeffeg11/7g14/7g44/7g14/affefffffeg23/6g20/dff",
  "fffcffcffeg20/dffeg35/cffcg11/dffffffffeg389/3fffff3ff7fffff7g50/6g23/eff7g62/bg89/eg2",
  "9/bg17/ag11/eg53/dfffffdffdffdg23/dffffffff7g233/7g35/7g152/"]

/-- Packed bitset 48 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask48 : Nat := sunMask% [
  "g16/bfbfdfbfbfffffbfdfffffdfffefcfcg13/effffebfffefffffdg11/bfffdfffffffbfbg157/2fffbf",
  "bg23/3g12/effefffefffffffefbffffffeffffefefffff3g159/ef6g10/dffffdg13/5ffff7g14/dffddf",
  "fff5g11/dfedff75g40/7g24/eg10/7g13/efffffeg16/eeg21/7g23/7fffff7dffffeffffddffffcg35/e",
  "effffdf7fffdfdg37/cffcffefffffdfff5feffcfffffdffffffefdfff7g12/eeffffeffffffcffcfffffe",
  "7g11/7fdfff7g145/8fefffefaf7fdfffffefffffffdfffeffffe9fbf5g18/ecg19/efffffffff9fffdg28",
  "/effffeeffbfffffbffeg14/bfbg21/eg27/bfbfffbg34/4efffffffffdcffffddffffffefffff5fffffff",
  "eff7ffffffeefffffffffcg11/ceeg21/7g16/aebfffeg11/beg16/bffffff7g22/aeffffffbg11/bg31/8",
  "ffcffafefffffffffbffcfffffdffefffff9g14/effbg11/cffcg10/cdffffffff9g266/7g11/7ffffd7ff",
  "ffbfffffdg18/7fffff7g11/7g11/7ffffdg41/bfbffff62ffff77g13/effffeg22/eeffffffeg13/eeaeg",
  "10/3g39/dfdg17/df9fffdg12/effffbfffffffffeg11/dfffffffdg30/eff7fbfafdfafff7f5g15/dfcef",
  "f3fdg13/afffefafff9eg22/3fffff9g25/dfffffdfddffdg13/dg13/dg46/7ffdg153/bg11/dg23/5g35/",
  "bfffff9g145/"]

/-- Packed bitset 49 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask49 : Nat := sunMask% [
  "g18/bfdfffbfffffbf9fffffdfffefcg15/efffffbg25/dfffffffffag397/eg12/dffffddg17/7g14/dff",
  "dffffc5g11/dfffff7g38/eff7g35/7ffffffffafffffbg44/7g34/dfffffdfffffdg41/dg45/cffcffeff",
  "fffdffffffffcfffffdffffffffdg17/eg11/cffcfffffeg14/eg149/8fbfffefafffdfffffefffffffdff",
  "fefffff9fbg21/cg19/cfffffffffag32/effffeeffbfffffbg17/bfbfffffffffeg11/eg29/ag35/dff4g",
  "10/dfffffddffffffffdg11/eg20/cg11/cffffffffeg14/7g16/bg15/bfbeg16/bffffff7g22/aeg50/8f",
  "fcffafeg18/dffefffff9g17/bg11/cffcg10/efffffffffag391/bfffbff6fffff7ffbg26/7g20/eff7g1",
  "0/efffffffffbg65/bg31/eg11/dg41/7fffafdfffff7fffeg13/dfffbf3g15/ag65/dfffffdffdffdg62/",
  "5g11/7g166/9ffffffdg17/7g20/dffdg10/55ffffddg146/"]

/-- Packed bitset 50 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask50 : Nat := sunMask% [
  "g16/afbfffafbg21/cg18/ebfffefffffdg11/bg13/ag416/dg12/77fff7fffffffe7fffffdffdg17/dfe5",
  "ffffffff77g31/eff7g24/eg19/2ffffefffff67ffff6g10/eeg21/7g30/dg41/dg12/7ffff7g43/4ffcff",
  "eg20/dffefffefdg16/eeffffeffffff4ffcg14/7fff7fefff7g142/7ff8fffffeffeff9ff7g11/dffefff",
  "de9fff5g17/defff6g17/effffffffaffcdg154/ceffff75g10/dffffffef7fff57g11/7ffffceffffffff",
  "fcg11/ceeffffffeffcg11/7f7g11/77fffbg29/efffffb7fff7g23/efffffeg17/6g26/8ffcffaffeg17/",
  "dffefffff9g17/bg11/cffcg11/dffffffff8g266/7f7ffffff9ff5bfdff75g28/7fffffff7fffffffff7f",
  "7fffffffff77fffff9f5fffdfdff5g25/e7ffff73fff2ffff77g13/eg27/eeffffff6ffeg11/eaeffffffe",
  "ff67g12/7g46/dfbfff9g12/effffbg12/effffag11/dfffffdg24/effffaeffffefffffdg17/cebfff9g1",
  "2/eafffefafff9eg28/9g25/dfffdfdffdffdg23/dfffdffff5g44/dg149/7fffbg35/77g34/bfffffbg14",
  "5/"]

/-- Packed bitset 51 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask51 : Nat := sunMask% [
  "g12/bfffffffffbbffffefffffffbfffffeg21/bbbfffaffffffbg10/bbfffffbffffffbfffefffffffbff",
  "ffbg128/eeffbfafffefaffaffeeg28/bfbfffffbfbfffaeffffffefbfaefffebaffffffeffeffffafafff",
  "ffffbffffbg140/efeeffeg17/cddeffffffdg16/edffddfdffdceg10/cedfffcfffefeg18/effffeg11/e",
  "effffeg47/dfffffdg11/eeffffeg21/dfffffceg34/ccg16/dfffffffdffffddfffeccg11/dg34/eefcff",
  "cffeffffedfffdg13/cfffdg13/dfffffeffffeffffffcffccffffefefffddffffecfffffeg18/bffdfbbf",
  "fdfffffdg37/bfffdfbg41/bg15/cfffffffeaffffffffafeaffffeg15/cffeg14/dffbfffffefffffbg16",
  "/eaffffffffafeg16/effffffeffffcfffffeffdffecg13/dffcffffffffdfffffffffbfffffffdfffffcf",
  "fcafffffbffffc9fcffecfbfffbg16/eg14/bfffbbg21/edg11/bffffffbffff8efffffffffefbffffffff",
  "fe8afffeffbg16/bfffffeffffeeffaeffffeefafffeefffffffffbg17/bfbg21/aeaafffffafffffffffe",
  "efffffag21/dffb8f8cffaffffbdfceffffffffbfffffffccg10/bdfffffffbag10/bcfacfbffdfffff8dg",
  "10/bfffffffffbffffbffdffaffffffcf9ffffffffadfdg15/dfdfffffffffdf9fffffffffdg10/beffffe",
  "ffdfffffdg26/bfffdffffffffefeg11/eg11/bffffffddg11/bfffffbfbfff8fffffffefac8effffffffe",
  "cceeffecfbfffeg15/ddfbfffffbffffffffbfbbdfdg15/dg11/df9dffffdfbbg11/bdfbdbbffffbffffdg",
  "10/bfbg12/bfffefaffeeaaffafffeffeaag18/efeffeg10/bfffffbg11/bbg14/aeaaeffeffffafag15/c",
  "ffeffefbf9fdfff9fcfffffdfeg13/dfffdfffffffffdfbffffffbffff9fffffffffefaaffffbafffffbff",
  "ffeg13/bffffbfffffefffffeefffffeffffag18/effffeg18/efffffeffffbfffffeg12/eg35/9f9dffdf",
  "ddffffdfffffffffbfbfffdfdfdg15/dg23/ddg14/bfbg17/dfffffdfff9ffdfffffdefdfceffffffffbfb",
  "fffcffcffffffffdfdfbfffdg15/cfaeafffdcbfffddffeffeefbfffbg24/bdffdffffffffdg20/dffffff",
  "ffdfffffdfffbbdfff9g12/bffffbbfffd9bg23/bffffffffceefffdeffefeeefffeeeg33/dfffcfffcfcf",
  "ffdfffffffffdeffffcfffcffecfffeg15/"]

/-- Packed bitset 52 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask52 : Nat := sunMask% [
  "g12/bfffffffffbg19/eg23/bfffeffffffbg10/bbfffffbffffffbfffefffffffbffffbg132/bfafffffa",
  "ffbg34/bfffffbfffffeeffffffefbfaefffebaffffffeffeg19/bg140/efeeg20/dddg24/edffddffffdc",
  "eg10/cedfffcfffefeg35/eeg52/dfffffdg11/eeg68/cdg34/eeeg11/dg37/cffcffeffffedfffdg13/ef",
  "ffdg19/effffeffffffcffccg23/eg24/bffdfffffdg37/bfffffbg41/bg24/affffffffaffag20/cffeg2",
  "3/efffffbg17/bg39/cfffffeffdfffdg35/bfffffffdfffffcffcg11/ddfcfffcfbfffbg59/dg23/eefff",
  "ffffffeg11/eeefffeg34/aeffffeg17/bg19/bg21/aeag16/eeg31/8fccffeg25/cdg20/bg11/cffcg10/",
  "8dg20/bg137/efeg23/bffffffddg11/bfffffffbfffafffffffefac8eg12/effecg30/bg11/bffdg30/df",
  "ffffffbg11/bg15/dg37/afffffffffeaag20/effeg10/bfffffbg11/bbg14/aeaaffffffffefag39/dg19",
  "/dg11/bg11/bfffffffffeffeg11/bffffeg30/effffffeffffag23/eg18/eg10/bg54/dfdfffdfddffffd",
  "g59/ddg44/bffffffffdffdfdg11/bg39/cfeeffffdcffffddffffffffbg28/bg12/dg35/dfffbfffffbg1",
  "7/bfffff9bg23/bg120/"]

/-- Packed bitset 53 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask53 : Nat := sunMask% [
  "g12/bg23/bg28/bbg10/bg11/bfffffbg18/bffffbg132/bfbfffffbg45/bg47/bffffbg192/dffddfdffd",
  "dg13/dfffdg95/dfffffdg112/ddffffddg11/dg49/dfffdg31/dg17/dffddg10/ddfffffdg24/bfffffff",
  "fdfffffdg101/dg17/bg44/bg11/bg17/bg162/bg46/bffffdg48/bg14/bg117/df9dffffffffdfdffffff",
  "fffbg20/dg28/dfffff9dg20/bg191/bg55/dffbfffffbg12/dg32/dfffffffbg11/bdffdg11/dg25/bg13",
  "2/dfdfffdfdfffffdg170/bg56/bg117/9g11/dfdfffffffffbg41/dfffffffdfffffdg38/bdg11/dg35/d",
  "fffffffffdg24/bg23/bg14/dg51/dfffdg15/dfffffdfffffffdg19/"]

/-- Packed bitset 54 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask54 : Nat := sunMask% [
  "g12/bg53/bg10/bg11/bfffffbffffffbg16/bg132/bfbfffffbg45/bg13/bg23/bfffffffffbffffbg316",
  "/dfffffdg81/dg30/ddffffddg61/dfffdg13/dfffdg31/dffddg17/dg33/dfffffdg101/dg17/bg23/dg2",
  "0/bg11/bg17/bffffffffbg30/dffffffffdfffdg43/dg20/ddfdfffdfbg35/bg27/dg18/bg29/bffffffb",
  "g16/bg14/bg23/bg41/bg50/b9f9dg28/dg12/dfffffffbg11/bdffdffffdfffffbg21/bffffbg158/bg27",
  "/bg13/bg21/bg19/ddfffffffbg14/dg30/dfffffffbg11/bffbdg11/dg10/bg14/bg14/bg117/9fdfff9f",
  "dfffffdg38/bg131/bg54/bfbfffdfddg20/dfdg41/ddg14/bfbg27/bg25/bg63/bg28/bg12/dg35/dg33/",
  "dbg23/bg120/"]

/-- Packed bitset 55 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask55 : Nat := sunMask% [
  "g12/bfffffffffbbg12/bg27/bfbfffaffffffbg11/bfffffbg18/bffffbg129/effbfafffefaffffffeg3",
  "0/bfffffffbfffaeffffffefffaeg12/effeg19/bg140/efeeffeg27/dg16/edffddg19/dfffcg41/eefff",
  "feg47/dfffffdg12/eg33/eg65/ddffffccg11/dg34/effdffdffeffffeg36/dfffffeffffeffffffcffcc",
  "g16/ecg33/dfffffdg43/bg75/affbg38/dg14/bg17/bg214/cefffffffffeg11/ecefffeg34/aeg11/eef",
  "ffffffffbg19/bg22/eabfffffbfffffffffeeg31/8f8dffffffffdfcfffffffffbg29/eg19/dfffffcdg2",
  "0/bg137/efeg11/eg11/bg19/bfffffbfbfffafffffffeffeaeffffffffeeeeeffeeg30/bffffffffbfbfd",
  "fdg27/dfddffffdfbg12/bg15/dg35/efeffeffffffeaag34/bfffffbg11/bbg15/eaeeg35/dfdfffdfcg3",
  "5/dg26/ag35/bg11/eg54/efffffeffffbg18/eg35/bfbg117/bffffffffdffdfceg10/bg15/dfdfffffdg",
  "15/cffeffffdcffffddffeffeg31/bdg11/dg29/dfffffdfffbfdfff9g12/bg10/9bg23/bfffffffffefff",
  "fffffefeeefffefeg33/dfffcfffcg15/deffffcfffcfffcg19/"]

/-- Packed bitset 56 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask56 : Nat := sunMask% [
  "g18/bf7fffff7fffbg11/efeg14/aeffffebffffefffffbg11/afffffbffffffbg16/bg132/af2fffff2g2",
  "9/3ffffffffbfffeffff6fffffffffefbefffffefbffaffaeffefag17/bg134/77ffffeg12/dffff55g17/",
  "7g10/6ffedffdffffc5g13/efff7feg23/efffffffff7fffff7g35/7g13/efff7g13/efffffeg21/7ffffd",
  "g18/7fffff7ffffdeffffd5ffffcffffffdg23/5ffffcdffffd5ffffdg36/7ffcff4ffefffffdff7ffeffc",
  "fffff5ffffffffdg16/eeg11/cff4fffff6feg44/dfffffcg23/dg14/bg20/cfffff7g35/dg11/8fffffaf",
  "ffffdg11/dfffffcffeffbg17/bffefffffbg14/effbg27/7g11/4ffffe4ffdfffffbffcfffff5ffffffff",
  "9fb7fffffdffcfffffffafffdg20/dffcff4ffbg14/7ffffd7g14/dfd4g10/dcffffd5ffffffffdg10/eef",
  "f7fffffffeffffffefdcfffffefffffcfefff6feg15/7fffff7g10/a6ffffefffffffffbfbeffffbg11/bf",
  "fffff7g22/a6g49/b8ffcffefefffffffffbfdffffffdffefcfff9ffdfffffdfffffefbbfefffffffffcff",
  "cffffdfffffefffffffffbg16/bfffffeffffffefbfffeg13/bg26/afffffeg11/bg23/eg30/efeg15/bff",
  "fffffbfffefeffeg11/afffffabfafffffffffefag15/effefebg19/d5fffff7fbfffffffff7ffffd7ffff",
  "bfffffdg18/5fbfff7fbffbffffff7fbfffffffff7ffffddg29/6fefff7ffffb7fffff6fffff7ffffbffff",
  "fb7ffffeffeffb7fffff7ffffffffefeffefff7fbg14/aefag21/7ffffcffeffffff9fdg11/dg11/dfffdf",
  "ffff9g16/ag14/effffffffafffffbg29/efffffeffffffag28/ebg10/effffffafffffbffffbg23/eg30/",
  "dfdfffdf55ffdffffffffdffffffffdfdfffff75g34/d5g11/5g151/bg12/df57ffffbdffffffffdfdffff",
  "f35ffffffffdff7ffffbfffdffdg10/ddffffddfbg23/bg120/"]

/-- Packed bitset 57 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask57 : Nat := sunMask% [
  "g18/bf7fffff7fffbg11/efeg14/eeffffebffffeg180/bf2fffff2g29/3g17/6g11/befffffeffffeffeg",
  "177/dffffddg17/7g14/dffdffffc5g13/efff7g41/7g35/7g13/efff7g19/eg21/7ffffdg18/7fffff7ff",
  "ffdeffffddffffeg35/eg48/7ffcffcffefffffdff7fffffcfffffdffffffffdg17/eg11/cff4fffff6g76",
  "/dg35/cfffff7g35/dg11/afffffag17/dffffffffeffbg17/bffeg20/eg42/effffeeffffffffbffeg14/",
  "bfbfffffffffefffffffeg33/bg19/dg15/dff4g10/dcffffddffffffffdg10/eeg10/efffffffffcg11/c",
  "feg21/7g16/bg15/bfbg17/bffffff7g22/b7g50/8ffcffefeg18/dffefffff9g17/bfefffffffffcffcg1",
  "0/eg59/bg26/efffffeg299/effffffffbffffffeg10/bg11/effeg20/effeg20/effeg26/dffeg42/bg16",
  "/eg14/eg44/eg12/ag28/ebg10/effffffag71/df55ffdg19/dfffff7g35/d5g11/7g164/df5ffffffdg10",
  "/dffffff7g16/bfffdffdg10/ddffffddg146/"]

/-- Packed bitset 58 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask58 : Nat := sunMask% [
  "g30/bg35/bg10/bg11/bfffffbffffffbg16/bg132/bfbfffffbg59/bffffffffbg29/bg441/dffffddg44",
  "/dffdffffffffdg53/dffdg58/dg101/dg17/bg23/dg32/bg17/bg39/dffffffffdfffffbffdg38/dg20/d",
  "ffdfffffbg151/bg17/bfffffbg41/bg50/b9ffdg14/bfdg11/dg20/bbg11/dffdg37/bg14/bg17/bg44/b",
  "g72/bfffffffbg27/bfbg11/bg21/bg19/ddfffffffbg14/dg30/dfffffffbg11/bg15/dg158/9g13/dg15",
  "/dg22/bg23/bfffffbg42/bg53/bffffbg60/dfddg11/dffffffffdfdg41/ddg163/bg12/dffffffffdg26",
  "/dg32/dfbg23/bg120/"]

/-- Packed bitset 59 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask59 : Nat := sunMask% [
  "g30/bg11/eg16/eeffffebffffefffffbg17/bg23/bg132/bf3fffff2g29/3ffffffffbfffeffff6g11/be",
  "fffffeg31/bg261/7g49/efff7g19/eg21/7g23/7fffff7fffffeg10/eg35/effffff5g41/7ffcffcffeff",
  "fffdff7fffffeg14/dg17/eg11/cff4fffffeg52/dg23/dg14/bg20/dfffff7g35/dg17/ag23/cffeffbg2",
  "0/efffffbg17/bg39/cffffecffdfffffbffcg14/9ffffffffdffcfffffffefffdg20/dffffffffbg20/7g",
  "14/dff7g11/eg14/dg10/eeff7fffffffeffffffeffefffffefffffefefff7g17/7g16/bg17/bg17/bg29/",
  "b7g53/cffefefffffffffbfdfffffffffefcffffffdg11/efbbfefffffffffcffcg10/eg59/bg26/afffff",
  "eg11/bg54/efeg15/bg11/efeffeg11/affffffbfafffffffffefag21/bg140/eg17/eg46/eg23/eg29/ef",
  "feg42/bg16/ag14/eg14/bg29/eg12/ag28/eg11/eg17/bg60/df55g11/dffffffffdfdfffff75g34/d5g1",
  "1/7g151/bg12/dffffffffdg38/dffdg17/dfbg23/bg120/"]

/-- Packed bitset 60 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask60 : Nat := sunMask% [
  "g20/7fffff7fffbg11/efeg15/effffebffffefffffbg17/bffffffbg16/bg132/af2fffff2g42/eg14/ef",
  "bffffffeg31/bg135/7ffffeg12/dg23/7g13/edffdfffff5g13/efff7g35/7fffff7g35/7g13/eg23/eg2",
  "1/7ffffdg18/7fffff7fffffeg10/cg30/7ffffefffffd5g41/7ffcff4ffefffffdff7ffeffeg31/eeg11/",
  "cff4fffff6g76/dg41/7g35/dg11/efffffag23/dffeg23/efffffbg17/bg39/efffffeffffffffbffeg68",
  "/bg20/7g17/7g11/eg29/7fffffffefffffffffeg11/efeg21/7g16/b7g16/bg24/7g22/b7g50/8ffcffeg",
  "11/bg11/eg20/efbbg11/cffcg10/eg26/bfffffeffffffffbg17/bg32/eg11/bg164/d5fffff7fbffffff",
  "fff7ffffd7g29/5fffff7fbfffffffff7fbfffffffff7ffffddg29/efefff7ffffb7fffff6fffff7g16/ef",
  "fefffffffff7g13/eg20/aefag26/cffeg20/dg15/dg22/ag14/eg14/bg29/efffffeffffffag28/eg18/a",
  "fffffbffffbg60/dfddffdffffffffdffffffffdfdg41/d5g11/7g151/bg12/dffffffffdg26/dg32/dfbg",
  "23/bg120/"]

/-- Packed bitset 61 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask61 : Nat := sunMask% [
  "ffffff3f7fff3fffb3bfbfbbbf7fafffffffbfbfff6f6fa3bfffbb2f3fbfefaffbbfffag17/abffbffb6ff",
  "fbf2f7fffffaff3bf3ff7g126/6f6ef7ffffffff3ffbbfaebg19/3f7f37ff3fbf6f2eff2fffaefffff26fb",
  "fa6fffeaaffafeb6ffe3f6f7eg10/bffbg126/5feff75fe5477ff77fffefffffffff5ff7f77ff5d7ffff77",
  "5ff77f7fe7fe7ffffedffddeffffff5ff57ffffdfe5ff74f5ff7dfffe5f6g15/6fffff603fff7fffff62g1",
  "6/702fffffffff77g17/56ffffc6fffea3fffe8ag17/2fff7ffffffffdfeeffffffff7ff7g14/dffdff7fe",
  "56fdfffdfffffff7feef75fffcfffffff5fe4c7fffffffffccf5ff7ff7fee7g19/5ff6f64ff46f7ff77g13",
  "/5ff5f76fff4f5ff777ffffff5ffef66ffffeffffff4ff4eg13/7ffe4f6ff45ffffcf6g14/77fffffd37ff",
  "fdffffff2g15/77fbffffffff773fff66ffffffbg15/7f26fffffffff77fff643fffecfaff7ff3ffffff2f",
  "f6f20f6f5f7f377b9ff6dfffffffff7df76feff61f7f5g10/efaffffdecff552ffffff5f7fffffaefa5fff",
  "ff8ffcdfffbeffbfb7g134/6f65477ff57fff674fffffff7ff5f76f65467f7f57fff77f6f66f7ffffcefff",
  "fffffecc7ffffffffecceeff67fef6cfffff5f7ff77f7g11/6ffa6a3ffbffbffa6afffffffffb7f7ffe7e2",
  "fff7b3ffa7bg11/aeffffffffa6a2fff6a2fffffffff6affff6bfffbg15/9feeff8fecffbfbfffdfefffff",
  "ffffbfbdffefffff9fffffafffffefaeffafffff9ffdffcfbcffdfffffffedffffffffcfffffffecffbg25",
  "1/9ff7f31fbd139fb5bbdff75fffffff1ff7ff7ff513ffffff1fb5ffffb7f3fffffffff713ffffff7ff73b",
  "ffbd9b5ff7df5ff59ffff7g16/67f26f67773fff3bfff77fffffff7f77f7efefff7f777f3fff3feffff6g1",
  "5/eaf7f7622ffaeaeffffff2f663fffffffbf37f3g12/dfef8bdffffbffffcfffffffdfffffffff9a9fff9",
  "fffefbg11/9fffffffffeffag11/bdfffcfffffdg19/6f7ffefffffbfffffbff7fffffffff7ffff7effffa",
  "ffffffefffff6f7ff66ffffeeffffa7ffff7g20/7fffffbfffff7ff7g12/1fbfdfdffdffbfbfffffffff1f",
  "3fffff7fbf1f7f9f5ff5ff5fbg36/7bf1f77ffffb7ffffbg11/77ffbf37ffff35ff9feeg10/bdff7ffdff9",
  "f77ff8fedff4f67ff8fffff8ff7ff4fe6ff5f74ffffacffeff6ff0ff4ffffa4g14/5ffff35fff13fffffbd",
  "fff1g13/7fffffffff5f5fffff5fffff5fff9fffffff7ffff37fffbfffff9bffffff5fff1g12/bffffffff",
  "6ef7ffffff7f777fff6e6fffffff7ff5f7ffffff7f77f75f75ff5f77ffcfffcfcfffd7ffe4cfff7467ffef",
  "ef4ff66fffffffffe7ffffffff"]

/-- Packed bitset 62 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask62 : Nat := sunMask% [
  "g18/bfffffbg17/7g17/efffffbg29/7fffff2g148/7g12/bg23/3g17/afffaeffffff6ffff6ffffefffff",
  "ef7fff7f6ffeg13/bg131/7g24/dfffff7fffd7ffff77fff77f7ffffe7ffffedffddeg15/dfe5fff5f7ff7",
  "g29/e07g10/6g17/06g10/7g18/6fffff6g10/8eg94/cg12/7g48/cffcg20/dffdffefffefdg14/efeefff",
  "feffffffcffcg20/eg146/7ff8fff7ffff77f9ff7g11/dffeffff69fff5g17/defff55g16/efeffffffcff",
  "cdg161/4g17/6e7fff5fffff7fefffffffffcefffffffffeg11/eeeffffffeffeg25/7fff6ag29/e3ffffb",
  "3fff7g12/ag10/efbffffeg16/6g26/8ffcffbg20/dffefffff9g11/effeffbg11/cffcg11/dffffffffcg",
  "268/37fff779ff5bfdff75fffffffdfffff7fff13fffffffff7fffff7f7fffffffff7f7g10/7ffffd9f5ff",
  "fdf5g28/26ff7f73fff3ffff77g13/eg15/7g22/effffff3ffffeaeffffff6ff6g13/bg28/eg19/9fff9g1",
  "7/9g12/ag12/dfffffffffdg24/eg35/eg17/efffffefffffeg293/37fff3g11/7g23/7fffffff7fffff7g",
  "21/bfffffbfffffff7fffbg12/bg120/"]

/-- Packed bitset 63 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask63 : Nat := sunMask% [
  "g12/bfffffbfbffbg12/bfbfffefeg21/bg22/bffbfffeg17/bg133/eeg10/bffbffeeg30/bfffffffbfff",
  "aeffffffeffffeffffffffafefeffeg19/bg128/eg17/eg18/ddfffffffdg16/edffddg19/dfffcfdg26/e",
  "fffffeg11/eeg58/efffffffeg32/eeg34/edg34/ecg12/cg34/effcffcg26/efffdg13/dfffffeffffeff",
  "ffffeffcg17/ecfffffdg147/efffffbg23/eg237/efffdeg22/cefffffffffeg11/efefffeg31/effaeg1",
  "0/eeefffffffffbffffffffeg10/bg11/aeffffffffeefbffffaafffffffffeeg27/efff8fecffbfffffdf",
  "eg39/efffffbffdffcffcg10/edg20/bg256/bdffdffdfbdbfdg29/dffdg18/bg11/bffffdbfffffffdg25",
  "/effaffefffffffbbg18/efeg13/bg28/eaafffeaeg36/dfeffffffffbffffeg29/bg11/bfffffffffeffa",
  "g12/dfffcg30/eg11/bg23/eg84/bfbg117/bffffffffdffdfeeg10/bg15/dffdffdg11/8fffffcfeeffff",
  "feffffbdffeffeffdg28/bdg10/bdfffdg25/dfffffdfffffdfff9g12/bffffbfffff9fffffffdfffdg12/",
  "bffffffffeeg16/eeeg31/dfffffcfffcg16/eefffefffcfffeg19/"]

/-- Packed bitset 64 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask64 : Nat := sunMask% [
  "g16/bfffffbfff7g15/efeg11/7fbfefffffbfffeg17/afffffff7fffbfbg157/3ffbg32/7fbffffeff2ff",
  "faeffffffefbff6fffeefffafef7fff3f7f7g14/bg142/7g13/dffffffffddg10/77f7fffff7ffffedffdd",
  "g16/dfe5ff75f5g38/7g24/dg10/7g18/dffffff7g10/aeg21/7g23/7g17/dffffedg24/dfffffffffeef7",
  "g10/dfffffffffeg26/74ffc7g19/dfffffefffdg13/7ffff66ffffeffffff4ffcg14/7fff7f7fffdg29/3",
  "g11/7g27/7f3g27/7f2g11/7fff6fbg24/2ff6fffff3ffbg23/eg23/efffffbg17/eg165/7g24/dg10/77f",
  "eff7f7ffffcefffffffffeg11/eeeffffffff7g12/7f7g11/7ffa6bg39/e7g22/aefbffffabg10/bg31/8f",
  "ecffbg20/dffeg20/effbg11/cffcg10/edg275/7f3ffffffdff5fbdff7g28/b5fffff7f3fffffffff7fbf",
  "ffffffff7fbfffdffffffff5g28/27ff7ffffff3bfff77g13/efeg13/3feffff6g26/aeaeffffff7fefbg1",
  "2/3g46/dg23/9fffffffffeffag12/dfffdg30/eg11/bff7g20/eg18/6fffffeffffb7ffff7g20/7g14/7g",
  "12/dfffdfdffdg77/7ffdg148/37fff3fffffffdfff5g31/5fffff5fffdg17/bfffff9g24/bg120/"]

/-- Packed bitset 65 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask65 : Nat := sunMask% [
  "ffffffbfffff7fffffbfbfffff7fffffffffbfbfff7f6fffffffff2f7fffffafffbg29/7g13/bfffff3g12",
  "9/6f6ef7ffffffff3fffbfaebg27/7fbfff2effbfffaefffffefffff7g10/ef7g19/bffbg126/7ffff7g24",
  "/dfffff7ff5d7ffffff5ff77f7ff7ff7fffffdffddg25/5ff7dg22/efffffe03g10/2g17/12g10/7g17/de",
  "g11/3fffeg19/ag12/dfeg27/dfffff7feg15/7feff7g12/7ffff7g10/efffffff7g26/efeefffeg19/dff",
  "dffefffdg13/dffefeeffffeg33/ddffffeg134/3ff6ffaf6fffff37ff9ff6g14/6feg27/dff5g10/7ffff",
  "feeff5fffffdffdffffbeg154/7f6g13/6f7f5eg10/7fef7fffffffceg21/eg10/7g11/7g14/6ffe6a3fff",
  "fffffefag16/7f2ffffffffeg13/aeg11/bffffe3g15/7g20/9fefffaffeffbfffffdfeg11/bdffeg11/af",
  "ffffefaeffafffffbffdg16/edg16/eeg254/9ffff3ffff579fffbfdfff5fffffffbfffffffff13ffffffb",
  "fffffffbff7g10/1g11/7bffff9fffffdfdfffdg21/eff26fe777ffff3ffff77g13/eg11/7fff3feffff6g",
  "22/33fffeag21/b7g16/efcbg10/eg18/effffffffefbg11/bg12/bg12/dg31/7ffefffffbg29/eg14/7ff",
  "6fffffefffffefffff7g20/7fffffbfffff7g15/3g41/7g47/7g26/7ffbff7fffffdff9ffeg11/dff7g11/",
  "8ffdff4ff7ff8fffff9ff7ff7ff7g11/dffffffff5ff5fffffeg14/7ffff37fff3bg10/3g25/7fffff7g27",
  "/bfffffbfffffff7g16/bffffffff6ef7g14/6e7g10/dg20/5f77ffdfffcg10/7ffff7f7fffefff5fff7ff",
  "fffffffefffffffff"]

/-- Packed bitset 66 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask66 : Nat := sunMask% [
  "f8affaf968fff022f8f131ffff33fcff33fff820fcf931f9f931fff262f8f822fcf8a8f8f122fcf62ff8f8",
  "6ff9ff20fff228f8f464feffa0fcf02ff8fcf9f8fff7f2f4f340f5f55ff4f345ffff6ff4f144f4f140f5f5",
  "f9f6f362f4f14ff4f56cf5f344f6ff60fcffc9fff1fff6f96cf6f766fffffffff1f8fbbbfbffe6f6ffffff",
  "f73f7fffa276fffffff22276ffaafaf3337ff262f2f2227ffa227af32276f22f72fa2f7bff66ffff2afaf6",
  "667fff22f2fa22f2fcfdfcff77f7fcfecef5755ff46644ff6f4ff46f44f46444f57555f66464f56454fc66",
  "6ef56644f66f45fd7f55fff64ff66ffcf46444ffecccf464f4fbb9f9fb71f1f33351ff75dff3335fff3f5f",
  "f373dff33151ff3151f37151f3f377f33979f73355ffbfdbfb3f73fffffff33b5fff75d5ff31d9f331f1fd",
  "fdfdfb7bf3f13b51f17b5ff13f55ff39dff13955f13d51ffffffff7951f13955f57dfdf17b55f37f7bff7f",
  "51ff79fffbb9d9f57f5fff39d1f339f1f9b9f9f9f1fff933f9f1f1g15/b33fff139fbf131f9f3f9f9f333f",
  "ffffffff333ffff3ff9ffffffff75fffffffff575ffff31fdf171f9fffffffffbfaf1ff48f3fb7ff3fafdf",
  "ffa4ff1fa4ff1fa48f1fb59f7fe4cfffa4cfffb79f1fe4cf3fff8fffffffffa4ff7fe4cf5ff4efffacafff",
  "af8f8adf9f9e4fff0a640f5f55fffffffffa65ffffffffefeeaf1b551fafcc8f0bf44f0f478f3ff6ff2af6",
  "2f8af41ffa44ff2ac48f6e66effaeeaf8aff0f8a8fff9e8fffcaadff9b9dff8aadfffbfdffcecdff8a8fff",
  "9b9fffae8dff8b8dff8b8fffbbbfffffffff8afdfffa8dffaa8dffcecdfffb8fff8f9fffaa9fffbf9fffab",
  "bdffffffffaabdfffa9cffaa9cffaa9fffffffffaebeffba9cffaa9fffbabcfffafcffeefcfffa9cffef9c",
  "ffeedcfffb9dffbabfffcecfcff64f4fc6646f5755ff5f666ff754ff46444f46444f77555fffffff46464f",
  "4646cf76644f66f44fcefcfff654ff66c4cg13/46ff4f8aaf8f972f0f22240f13b5fffffffff226ff02344",
  "f02240f1f373f66654f13344ff2268f566f4fe6f44ffffffff225ff2aa48f46644ff26c0f822fffaaafaf9",
  "62faf2fa6af5335ff46f46fff05ff66446f02052f131f3f36042fffffff0206bf1f37ff33ff3fa2f43ffa0",
  "fffffffff47466ff20c2f0a8faf8a8fcf9e8f8f222f2ff31fff122f6ff6cfff222f6f020f0f131f1f260f0",
  "f020fcf120f8f9fafcf22ff0fa2ff3ffa0fff228f8f664f5ff24f9f420f1f8aaf8f9f2f0fa6341fffffff8",
  "2244ff264ff82244fcba41f9bbdbfa6240f93355ffaae8f92264fb3ff3f82ff1ff2a4ffffa6afe6644ffff",
  "fff822f0f8a8f8ff6cf4f42a40f9b95ff02ac4ff686ff02844fc6840f13951fffffff22a66f02f6ff1aa44",
  "f22f40f82f41ff284ff2fa6af46cf4ff28c0f828f1g121/caffcf96ff0f03f70f13f5ff32f66ff2f6ff62f",
  "45f22fc0f13f51f26f40fffffff42f6ff56f64f3af40f93ff1ff2f4ff22f48ffffffff2fc0f02ff0g121/8",
  "e8faff6ff2f02256f1315ff8aa5ffff1dff5755ffffffff9bfdbf76052fffffff1207af12256f22f52ff2f",
  "53fffffff2285af4e456ff21d2f464f6fdf9f9fdf5f4f4f240fdf9dff5f755fff0fffcf0c4f5ff40fdffd9",
  "f6f440f4f044f5f06cfdfaccf6ff65fcff53fff04ff6f848f4f444fff0c2f4f0f0ffaafafff2fff3326af3",
  "337ff32276fffffff76666f32262f7f373f76e6ef36f67f7666ff32ff6f32f62fbafe3ff266ff32a6affff",
  "ffff2fe2f322f2ffeffcfdecfdfdeeffffffdff6e67fffe44ffef44ff4e444f5f575f6e4f4f4e44cf4e46c",
  "fdeeccf6ef45ffef4fffff4ff6ed4cf4e44cfff4c4f6e4f4"]

/-- Packed bitset 67 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask67 : Nat := sunMask% [
  "f8affaf960fff022f8f131ffff33fcff31fff020fcf131f9f131fff260f8f020fcf8a8f8f122fcf22ff8f8",
  "2ff9ff20fff228f8f464feff20f8f02ff8fcf9f8fff3f2f4f340f5f55ff4f345ffff6ff4f144f4f140f5f1",
  "f1f6f362f4f14ff4f56cf5f344f6ff60fcffc9fff1fff6f968f6f766fffffffff1f0fbbbfbff66f6ffffff",
  "f33f7fff2276fffffff22276ffaafaf3337ff26272f2227ff2227af32276f22f72fa2f73ff667fff2afaf6",
  "667fff22f2f222f2fcfdfcff77f7fcfecef5755ff46644ff6f4ff46f44f46444f57555f66444f56454f464",
  "6ef56644f66f45fd7f55fff44ff66ffcf46444ffecccf464f4fbb9f9fb71f1f33351ff755ff3335fff3f5f",
  "f33157f33151ff3151f37151f3f377f33179f33355ffbfdbfb3f73fffffff3395fff7555ff31d1f331f1fd",
  "fdfdfb7bf3f13b51f1395ff13f55ff395ff13955f13951ffffffff7951f13955f57dfdf13b55f33f73ff3f",
  "51ff39fffbb9d9f57f5fff39d1f139f1f9b9f9f971fff133f9f1f1g15/333fff131fbf131f9f371f9f333f",
  "ffffffff333ffff3ff9ffffffff75fffffffff575ffff31f9f131f9fffffffffbfaf1ff48f3fb7ff1fafdf",
  "ffa4ff1fa4ff1fa48f1fb59f7fe4cfffa4cfffb79f1fa4cf3fff8fffffffffa4ff7fe4cf5ff4efffacafff",
  "af8f8adf9f9e4fff0a640f1b55fffffffffa45ffffffffafeeaf1b551fafcc8f0bf44f0f478f3ff6ff2af6",
  "2f8af41ffa44ff2ac48f6e666ffaeeaf0aff0f8a8fff9e8fff8aadff9b9dff8aadfffbfdffcecdff8a8dff",
  "9b9fffae8dff8b8dff8b8fffbbbfffffffff8afdfffa8dffaa8dffcecdfffb8fff8f9fffaa9fffbf9fffab",
  "bdffffffffaabdfffa9cffaa9cffaa9fffffffffaebeffba9cffaa9fffbabcfffafcffeefcfffa9cffaf9c",
  "ffeedcfffb9dffba9fffcecfcfd64f4f46646f5755ff5f646ff754ff46444f46444f57555fffffff46464f",
  "4646cf56644f66f44fcefcfff654ff66c4cg13/46ff4f8aaf8f972f0f02240f1335fffffffff226ff02344",
  "f02240f1f353f66654f13344ff2268f566f4f66f44ffffffff225ff22a48f46644ff22c0f022fffaaafaf9",
  "60f2f2f262f1315ff46f46fff05ff46446f02052f131f3f36042fffffff0206bf1f377f33ff3f82f43ff20",
  "fffffffff47466ff20c2f020f2f8a8f8f9e8f8f222f2ff31fff122f6ff64fff222f6f020f0f131f1f260f0",
  "f020f4f120f8f9fafcf22ff0f82ff3ff20fff228f8f464f5ff20f1f020f1f8aaf8f9f2f0f82341fffffff8",
  "2244ff224ff82244f83241f9bbdbfa6240f93355ffaae8f92264fb3f73f82ff1ff224ffffa6afc6644ffff",
  "fff822f0f8a8f8fd6cf4f02a40f1395ff02a44ff284ff02844f02840f13951fffffff22a66f02f6ff12a44",
  "f22f40f82f41ff284ff2fa6af46cf4ff28c0f028f1g121/8aff8f96ff0f03f50f13f5ff32f66ff2f4ff02f",
  "45f02f40f13f51f26f40fffffff02f6ff56f64f32f40f93ff1ff2f4ff22f48ffffffff2fc0f02ff0g121/8",
  "a8faff6ff2f02252f1315ff0225ffff15ff57557fffffff9bfdbf36052fffffff1207af12256f22f52ff2f",
  "53fffffff2285af46456ff21d2f464f6fdf9f9fdf5f4f4f240fdf9dff5f355fff0fff4f044f5ff40fdffd9",
  "f6f040f4f044f5f068fdfaccf6ff65fcff53fff04ff6f848f4f444fff0c2f4f0f0ffaafafbf2fff33262f3",
  "337ff32276fffffff76666f32262f3f373f76666f32f67f7666ff32ff6f32f62fb2f63ff226ff32a6affff",
  "ffff2fe2f322f2ffeffcfdecfdfdeefffdffdff6e67fffe44ff4f44ff4e444f5f555f6e4f4f4e444f4e46c",
  "fdeeccf6ef45ffef4fffff4ff6ed4cf4e444fff4c4f4e4f4"]

/-- Packed bitset 68 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask68 : Nat := sunMask% [
  "g121/ef9fffff7f3fffbeafffffffeffeffffffffcfbfcfff76cf5f5f9f6ff6ffffffff4fffeg11/5fcffe",
  "9fffffff6ff7fffff77g11/9g121/cfffcff7ff7feffeg11/effffffff56ff4f5fd7dg14/6cf4ffffeeff6",
  "ef4g19/66fffffff77ffeeecf46ff5ffbffdff79fbfffbfffffffffbbg16/3bff9ff7773fffffffff7f7f7",
  "fffbff33fdfffffbfbbffbg17/5ffbbf9f33ff1fdfdfdfb7bf3fffffbfffbfff33f7ffffffff13bfdf5fd7",
  "dffffffff7f7fff7dfff5fffdff7bf5f37ffbff7f7g22/bf9f33g10/bfffffffbfbfffbg15/bbbfffbfffb",
  "fbfffbffffffff3g11/3bffff7g34/bfffbfffffffffbfbfffffbg31/9fff9ffffeg12/dfffefcfffffbg1",
  "5/eeg10/bfffffffbg121/9affffdfffffeffffffbbfffbbg10/cecfff8affff9fdffffeg10/dg29/aag11",
  "/bafff8ffffffeffffffdg29/dg16/efefffedg10/eg46/cedfcfffdfffffefeg10/7ffffffff6fefdf6ec",
  "fcfffd7dffffffff6efeffffffffeffcfffffdfceg11/ecg15/e6ffffbabfefb73f3fffbfeffbbg15/32ff",
  "efffffff3f773f67f7ffff7f6ffffeag26/afffff7f77ffafeefaaffffaaffff97ffffeffebffbbfffe7g1",
  "0/e64f7f8f47ff9f5f3g16/ebg13/a2g17/7ff7ffaafbf8affbfdedfcfdg30/eeffffeefffdfdfdfefffff",
  "fecfefffffeg11/dfeeg12/dfffffffdfffffdfceffdg129/df7fffefefffffff6ffeffffffffe7cfffdfd",
  "7g15/7ef6f4ffeffffefffffffffdff67fffffff7fe6fff7ff7fffeeefcg125/eaffefbfff3fefffeffbff",
  "ff3bg10/6eff7f2affff3fff7f7efeffffffff6ffefffeff6f7fff7g13/2ag16/2bff7g122/ebfeff7ffbf",
  "ffaffffbbg16/7g17/eg14/afffaf6ff7g17/ee7g10/bfbff6ff7fdf9fdfdfdfffefafafffbg15/dfafcff",
  "fffcfffffffeffeffffffefdffeefffffcfffffdfcfffbg21/bfffcfff9ffabg11/bfbffbbg17/ef6g10/7",
  "3f7ffefff6ff7f7g11/37ff3fbbffbffffffff2a6fffffffffafeff76ff7fffffffdfdfffffeg23/4g11/5",
  "ffffeffffff7fdf4ffecffeefef7fff5g13/6ed6g10/eeef6efff"]

/-- Packed bitset 69 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask69 : Nat := sunMask% [
  "g157/eg11/dg17/cg29/eg150/7g28/57ffff5g53/6g17/e7g53/7g23/7g172/bg29/bbffffbfffffbg12/",
  "7g106/dg203/effffffbffffbg11/efffffaag52/aag11/bffffeg167/7g18/7g22/ceg11/eg17/6g10/b7",
  "g11/bg17/ag10/bg48/afffff7fffffaffffeeg10/97ffffeffffffbfffff7g10/eeffff8fffff9g35/aeg",
  "23/affffceg41/efffffeg17/eg23/eg28/eeg148/7g11/e7g28/4g17/dg11/7ffffff7g10/cg131/bg18/",
  "bg10/6effff2affffbg17/effffffeffff7g17/2ag16/eg251/dg29/dg29/dg47/cg24/bg41/6ffff7g11/",
  "3fffffbbg11/2g11/ag129/"]

/-- Packed bitset 70 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask70 : Nat := sunMask% [
  "g129/7f3fffbeag10/effffffffcfbfcfff7fdfff5fbg13/cfffeg11/5fcffe9g29/9g128/7ff7feffeg21",
  "/6ff4fffdfdg22/eeg25/eg12/eeecfffff5g11/bg35/dfffff3g23/dg35/9fffffffffdffff7bg11/bfff",
  "f7g11/7g17/7fffff7g11/7g11/7g24/bg15/bg13/bg15/bbbfffbfffffffffbg26/7g34/bg13/bfbfffff",
  "bg31/9fffbffffeg12/dg11/bg15/eg11/bg129/dag10/effffffbg16/cfefff8affff9ffffffeg10/dg29",
  "/aag11/bafff9g126/edg35/effffecfdfffdg10/7g14/dfffffdg14/ecg22/abg13/effbbg16/2ffeg11/",
  "3fe7g13/eeg26/afffff7fffffafeefffffffefffffbfffffeffeffffbg15/efcf7f8fefff9fdf3g16/eg1",
  "4/ag25/efff9fffbfdeffffdg30/eeffffeffffdfdg31/dfeg29/dfffdg137/eg20/7g23/7fffffffeg17/",
  "eg15/7fffffffeeg127/eaffffbfff3fffffeffbg16/efffffaaffffbfff7ffffeffffffffeffefffeff7f",
  "ffff7g13/aag16/bfff7g122/efffff7ffbfffaffffbbg16/7g36/bf7g20/eeg11/bfbfffffffdfbfffdff",
  "fffefafafffbg15/dfbfdfffffdfffffffeffeffffffffdfffefffffdfffffdfffffbg21/bfffdffffffbg",
  "18/bg17/ef6g11/3ffffffff7g16/b7ff3fbbffbffffffff3g11/bfeg14/dfdg29/4g11/5ffffeg10/efff",
  "effeffffffff5g13/efdg11/efeffffff"]

/-- Packed bitset 71 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask71 : Nat := sunMask% [
  "g131/bffffeag10/eg12/effffecfdfff9ffffeffffffffcfffeg13/cffe9g29/9g128/7ff7feg14/effff",
  "ffff5fff4f7ff7g23/eeg25/6efffffff7fffefecfe6ff7g43/7fffdffff77g23/dg35/dg13/b7ff3g14/7",
  "f7ffffffff93ffdg16/7fff7g11/7ff7f3fffbff7f7g24/9fb3g10/bg29/bbffffbfffbfbfffbffffffff3",
  "g52/bg21/bg31/dfff9ffffeg12/dfffffcfffffbg16/eg18/bg133/effffffbg16/ceffff8affff9g17/d",
  "g29/aag11/bffff8g141/eg10/7g14/7fffdffff7dffffffff7g11/eg23/eg17/6g11/7ff3fffffeffbg17",
  "/affefffffff7ff73ffff7g11/eag26/afffff7f7fffafeefeag10/97ffffeffebffbfffff7g10/eeffff8",
  "fffff9fff3g16/ebg14/6g23/effffcaffbg257/eg19/e7g28/4ffeg17/6ffffffff7ff6fff7fffffffeeg",
  "139/efffeffbg16/efffff2affffbffffffffeffffffffeffeffffffff7fff7g13/2ag16/efff7g131/bg5",
  "9/bfffff7g22/7g26/dfffffffffag19/dfffcfffffcg10/effffffffdfffefffffdg11/bg25/cg24/bg31",
  "/77ffffefff7ffff7g11/3fffffbbg23/bfefff7ff7g120/"]

/-- Packed bitset 72 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask72 : Nat := sunMask% [
  "g121/efffffff7fffffbg21/cfbfffff7fffdf5g15/cg173/dffffff7g28/d6ffffffdg16/7g34/e7g12/e",
  "fffdffffffbffffff9g40/7g23/33fffffffffbbg23/bbg135/bg29/bbffffbg30/3fffff7g88/dg49/eg1",
  "1/bg141/effffffbg16/cfefff8affff9g17/dg29/aag12/efffcg125/dedg41/dfffffdg10/7g35/ecg23",
  "/bg16/bbg15/b2g10/bfffffeg42/afffff7fffffaffffefffffefffffbfffffefffffffbg15/efcfff8fd",
  "fff9fdg33/ag25/afffcfffffdfffffdg30/eeffffeffffdfdfffeg29/eg29/cg161/e7g23/7ffffcg17/d",
  "g18/7g137/affffbg12/bg16/efffffaaffffbg17/effffffeg22/aag16/eg127/bg11/bfffffbg53/bg45",
  "/df9fffdfffffefafffffbg15/dfbg15/eg11/dg43/bfffcffffffbg17/bbg17/eg22/7g17/7ffffbbg11/",
  "3ag10/bg129/"]

/-- Packed bitset 73 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask73 : Nat := sunMask% [
  "fffffffbeafffaaffffdfdfffffbfffffbffffbffef9bg12/bfffbfbfdffffffffabfdfeeffeg13/aecfcf",
  "fffffffbbfffdfffdg13/effeg11/efffffeffeffcffeg23/eg11/efffffeffdg11/eg27/eefeg14/eafef",
  "ffffffeeefeffebg11/bfffffffffafffaffebfffaeffafafffbg21/afffffeg15/efeefffffffffeeccff",
  "efcffeefccfffcg13/dfffffdg13/eefffffffddg20/ecccfffcfcfffffffbffffffbg13/dg14/bbg10/bf",
  "fddfbfffffbfff9ffffddg22/dfffffdfffbfd9g13/bfbfffbg14/dfffbbdffffdddg15/bddfbb9g13/dg1",
  "0/dffffffffbbdddffffdfffbffffffdfdfffffffffbfffbfbfbfdfdg15/bbbfff9b9g11/bg16/bbg39/df",
  "dg11/bfefbfffbfffffffffefdfffaeff9fafff9fbg12/dffffbfdfffff9ffffcdfffffeg15/eccfdffdff",
  "fffdg16/effffbffbfffdg10/bg10/efeg13/dfffffdfdfff8fffffffeeffag13/eace8ffffffffaeeafdf",
  "ffefffffffbeaffffaafffdfffffffbdffffffffcffdff8a8g12/dfffbdfffcfffffffbg12/dffffffffaa",
  "cdffdffdfffb8fffffdfffffffffbfbfffbfbg17/bcfffffcffaf9g15/bf9fffbfffffffbg12/dffffffff",
  "effefffffdffffbg16/effefffffffffdffffffeeffffefffeecfffecg17/dfdg10/cfffeffeg14/ecccg1",
  "7/cg14/effbg14/effffdffddg16/dffffffdffffe8ffffffffeg17/efdfffffdfffefc8fdg15/efffaeg1",
  "1/cefffafffffcceg15/bdg11/eg17/dg23/cefffcfefffffffbeffafbag14/effefffffefffffag14/dfb",
  "g15/dfaeffafbg11/aaffcffffffffaff9fdfffdg27/bddffffdffffbfffffbg11/bfdfffffdg53/dg11/e",
  "g17/effffefffffeeg41/efffffbg11/bg10/eeg133/bfffbfafffbffffffffeffefffffffeffeffaag10/",
  "bg11/effefffefefffeffag13/aaffaffffffffbffbfffffeg134/aag10/eafffffbg23/bg13/bg14/bffb",
  "ffffffffaefag11/bg17/efefffffdg20/ddfdg14/ddfffffffdfffcffffddg10/dg14/dffdfffffdffdff",
  "fefffffffffeffffbaebg21/eeeg19/bffffffffeffffffffbfffafbbffbfffffffbbfeag10/eafffefeff",
  "ffffffeeg16/eefffffffffefccffdfcg13/dfffdfdfdffecffefcdfeeg16/efdecfdffdg10/cfc"]

/-- Packed bitset 74 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask74 : Nat := sunMask% [
  "fffffffbfbg11/dg16/bffffdg30/abg21/aeeg10/bbfffdg20/eg11/effffffffeffcg26/eg20/dg166/e",
  "eg11/cfffffffffefccg17/dfffffdg22/ddg20/ecccfffefcfffffffbg20/dg26/bfffdg11/dfffffdg28",
  "/dfffffd9g15/bg18/dg11/dg17/dfffbg25/dg21/bg18/bg27/bbbfffbfbg28/bbg53/bfffffffbg47/df",
  "ffffdg11/eg15/eeg11/dg21/bffbfffdg21/efeg19/dfdfffcfffffffeeffag13/eace8g32/bag21/efff",
  "ff8aag21/dg29/aaffffdffffffb8g149/dg17/effffecg19/dg14/effeg14/ecfcg35/bg52/eeffffffff",
  "eg17/eg11/efeeg21/aeg11/cg10/ccg29/eg17/dg23/dg14/bfffbg26/efffffag14/dg19/afffafbg11/",
  "aag11/bffbfdfffdg28/dg10/bfffffbg13/dfffffdg53/dg40/eeg47/bg11/bg10/eeg133/bfffbfefffb",
  "g19/effeffaag22/effeg26/aaffag17/eg134/bag82/eefeg11/bg19/eg27/dfdg23/dfffeffffddg10/d",
  "g14/dffdfffffdffdfffeg14/bbfbg21/eeeg28/effffffffbfffafbbffbffffffffbfeag10/eafffefeg3",
  "9/cdffdfcg13/dfffffdffffeeffefcdfeeg16/efdecffffdg13/"]

/-- Packed bitset 75 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask75 : Nat := sunMask% [
  "fffffffbfbfffffffffdg23/9g31/bg21/bg13/bg96/dg76/bg21/bfffbfffbfffffffbg27/bg135/bg20/",
  "dg14/bg11/bg15/bg34/dfffffdg14/bg20/dffffbdg23/dfffbg25/dffffffffbbfffffffdfffbg54/dg8",
  "3/bg27/bfbfffbfbg141/dg59/bfbfffffffffdg23/bb9g16/bg12/bg27/dffffffb9g173/dg111/dg20/d",
  "g12/bg34/dg46/bfffffdg18/dg29/dg23/dg161/dffffbfffffbg163/bg11/bg145/bfffbg43/bg27/bg1",
  "3/bbffbffffffffbffbg212/bffbffffffffbffbg11/bg25/dg23/dg14/dffffffffdffffffffdg11/dg14",
  "/dffdfffffdg86/bfffbfbbffbfffffffbbffbg57/dfffdfdg21/dg35/dffdg13/"]

/-- Packed bitset 76 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask76 : Nat := sunMask% [
  "fffffffbeag11/dg16/bffffdg13/bfffbfbg10/abfffeeg16/aeg11/bbg36/eg38/eg11/efffffeffdg40",
  "/efeg14/eg10/eeefeg15/bfffffffffafffaffebfffafffag27/ag34/efefffffffffefccfffeg13/dfff",
  "ffdg13/effffffffddg20/efecg13/bg20/dg14/bg11/bfffdfbfffffbfff9g28/dfffffdfffffd9g13/bf",
  "bg18/dg10/dfdg15/bfdfbbbg24/dg21/bg52/dfdg111/bfafffbfbg17/bg36/cfffffdg22/eg11/dg21/e",
  "feg13/dfffffdfdfffcfffffffeeffeg13/eefecffffffffeeeeg13/bfafffffffffdg23/8b8g21/efffff",
  "ffbg27/dffffffbag136/effefffffffffdg22/ecg19/dg10/dfffeffeg14/efdcg88/eaffffffffeg17/e",
  "g11/efeag45/cdg16/bg30/dg23/dg166/bfffffbg13/dg71/eg28/eeg47/bg11/bg10/eg153/eg10/effe",
  "ffbbg10/bg11/effefffffffffeffag13/aaffag164/eg59/bffbffffffffaffag11/bg25/dg20/ddfdg15",
  "/dfffffffdfffcffffdg11/dg14/dffdfffffdg16/eg29/eeeg19/bffffffffeffffffffbfffafbbffbg38",
  "/eg17/eg10/efcfffdfcg19/dfdffecfffffffeeg16/effecffffdg13/"]

/-- Packed bitset 77 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask77 : Nat := sunMask% [
  "g21/dg21/dg71/dg92/dg196/dg81/bg20/dg26/bg50/dfffffdbg15/bg18/dfffbbg24/dfffbg25/dffff",
  "fffffbdffffffdfffbffffffdg15/bfbg21/bbbfffdfdg28/bbg39/dfdg11/bg27/9fbfff9fbg12/dg82/d",
  "g45/dg31/dg15/dg19/bg12/dg14/9b9g12/dfffbg12/bg12/dffffffffbbffffdffdffffdg149/dg23/dg",
  "53/dg37/bg19/dg20/dg47/dfffffdffdg19/bg17/bfffffdg18/dg29/dg23/dffffdfffffffffbfffbg32",
  "/bg34/bfffbfbg24/bffbfdg43/bfffffbg163/bg11/bg145/bfffbfbfffbg65/bg13/bbffbg153/bg70/b",
  "ffbffffffffbffbg61/dg23/dffffffffdg11/dg17/dfffffdffdg163/dfffdfdg21/dg31/dfffdffdg10/",
  "dff"]

/-- Packed bitset 78 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask78 : Nat := sunMask% [
  "fffffff9eefff7bfffffbdffff77g10/35fffd75fff977fff276fff8befff8fffff327fffe6ffff87fffff",
  "2cfff26eg10/acfff02g12/7fffeffcff7ff7ff6f7eg11/dfffffdffffffff6f76ffefffff6ffeg14/effc",
  "ffffdfff7ff7ffff77g10/7g10/e6f6fffffff73f7fffe67ffffffff777f7fffffff7777ff377fff337fff",
  "afffaff2776f26ff6faff7bff7effff2efafffffffffefeg14/7ff7fefefff7777fff764ffffffff5ffd5f",
  "67677f777f7feff6ff5fff5fffffff76744g20/effcfd755fffececf466f5fffffffbfff1f7g11/3ff5g11",
  "/dff3ff51fffff3f3fffff3fffff3fff9f7fffdg19/7ff5fffffdfffffd9f3fff1fffffffb7ff3f73f51f1",
  "7ffff97f5ffffffff93dddf1bd51ffffffff7d5ff13dfffffffff77fd5f37ffbff7f51ff7g17/bdd9f33ff",
  "9fffffffdfdfffff7fdf1f5g15/bbffff1fdfbf1f7f9f3fdfff33g17/7ffdffffffff7dg11/dfffffffff1",
  "77g13/affffc9fbg17/bffdffbfed8f9fff9fffffffffefdfffff9fffffffbfffag15/ecg11/dffffffbg1",
  "27/bfefffefffffdbdfff9eefffffffffdfdfff8aefff9fffffeecfffcfffffcfffffbg11/9bfffffaefff",
  "aadfffdffffffbefffag132/6cfcff7e4eff7d7fffff6g10/ddfff6c5cff7f5dffffffff7cfdffffecff6f",
  "4cff6ffcfffffffffdffff6c4cg14/6ffdffffffff76f2f63662f73f7g14/73ff7f63672f7f773f6667fff",
  "7ff7ffffeafffffffe6ff7ffffffff3f7fffae7aff777fffaeeafea6fffffffff96ffbf6fe6fffb77ff46f",
  "4ffffffff775d7f0f6f3f1f7f3ffefcg11/ebf3f7fff3fffffa3f43ffedfffffffffd7dffffeccff8affbg",
  "131/4ff77dfffffffff77g10/bfffffbf75ffffffff66ffff77f5fffffdfff764ff7ff7ffffffffaecg10/",
  "75fffffffff26f5ffffffff6ff4ff7f40ffffffff6g11/7fffff6f50g14/7ff7ffffffffef5cg10/63ffff",
  "4fffff6aff7fffffefc8g139/6fff2f33f7ff36f6ffffffff77ff7f22ff6f37f77f3ef6ffffffff6ffefff",
  "fffff7eff2ffffffffaf6ff22ffeg13/62ff3g133/73ef6fbbffffbeefffffffff77g10/bfffbf7ee7ffff",
  "ffff3fffafffffff37g16/32e7affffffffaffaf7eef7fffffffdf7fcf6f65cfdfdfff5f7fffffffffdfdd",
  "df5ff5dfdffddfefcdff4f5fdfdfffcffffdcf6fffdfffffffffc5ffffffffdf57ffffddff4f7g11/efff7",
  "3f7bf37f7ff3fe7ffffffff77ff7f33e72ffff77f77eeff37ff7f7ffeff33ff7f37ff2fbbfebff3e6g15/b",
  "feff37ffbfffffffdecfdg13/6e67g10/5dffffffff5f775f6e4fffff5fdf4ffecffefccf6eff5ffff4fff",
  "fffff6fd6cfffddffffcdef6e7ff"]

/-- Packed bitset 79 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask79 : Nat := sunMask% [
  "g136/eg11/eg29/eg11/eg17/eg159/7ff7feg14/4ffffffff5fff5f67f7g18/7g11/5g20/efffffffdfff",
  "efecf66g14/7g16/5g14/7fff5fffff7f7g11/7fffffffffdg28/dffffffdf7fffdfffffffb7ff3f7ff51f",
  "bffffffff5ffffffff93ffdf7ff77ffffffff7f7fff7g14/7f3fffbff7f7g21/bff9f3g135/eg37/9fff9g",
  "17/9fffffffbg20/cg18/bg133/effffffbg16/dfffff8affff9fffffeeg10/dg29/aag11/bffffag140/5",
  "eg10/7g15/6ffcffff5dffffffff7ffffffffcfffffeg20/efdg15/6g14/2ffffe6g31/7fff3feffffffff",
  "f7ffffeag26/eg11/efeefeeg10/97ffffeff6fffbfffff7g11/7ff7f8fff7f9fff3g16/ebg14/3ff3g20/",
  "efeffaaffbg251/6ffff60g26/ef70g17/7g22/6g11/6g11/e8g139/efffefbbg22/aaffffbffffffefeff",
  "ffffffeffeg26/aag16/eg195/ag28/7g26/dfffff7g23/dg17/eg11/dg11/7g35/4g17/7ff7bfbfffffff",
  "f7g23/77f7ffefff7ff7f7ffeffffffff3fff3fbbfebg20/bfeff77g10/dg20/7g20/5g17/cffecfffffef",
  "7fff7g13/6ff6fffffdffffffef6efff"]

/-- Packed bitset 80 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask80 : Nat := sunMask% [
  "fffffffbeeg11/dg16/bffffdg11/bfffffbbg11/effffeeffff8g11/aeeg10/bdfffbg20/eg11/eg11/dg",
  "87/eefeg14/eeg27/bg11/afffaffeffefafffeg27/eg21/efeg11/ecg11/ddfffeg19/dffffffffefccg3",
  "2/efecg13/bfffbg16/dg11/dffbg11/bfffffbfffffbfff9fffffdg22/dfffffdffffff9fbfffbfffffff",
  "bg20/dffffffffbbdfdfbbg16/bbg14/dg11/dg20/bffdfbg47/dfdg85/eg28/dffbfeg19/dfffffdfffff",
  "ffbfffag15/ecg146/bfeg17/efffffffffdfffff8aeg21/eg17/dbg10/aaffffdffffffbeg136/eefefff",
  "feffffdffffffeg15/ecg19/dffffecffffccffeffeg14/eedg32/effebg52/eaffffffffeg17/eg11/efe",
  "g22/eg23/dfffffeg322/effeg14/eg17/eg29/eg37/eg140/efffbffffffffeg16/aag10/bg11/effefff",
  "ffffffeffag13/eag20/bg134/beg10/eeg70/aeg13/ag19/efefffdfdg15/dfddffdg23/dffffffffdffe",
  "g23/dfffffffdg17/effffbffbfffffffffeg33/bffffffffeffffffffbfffafbbffbg25/bg12/eeg16/ee",
  "g11/ddg24/dfdffecfffffffeeg16/effefffffdffffcfeffffff"]

/-- Packed bitset 81 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask81 : Nat := sunMask% [
  "fffffff9effff7ffffffbfffff7g11/bffffd7g10/27ffff8bffff8g17/97fffffeffff77g11/bffff33g1",
  "9/eg10/7eg17/dg10/76g11/eg17/effffdffffff7ffff7g11/7g10/e6f7ffffffffbfffffe67g26/377ff",
  "fffffffbfffafff7f7f3fff7fffffffffeffff7g12/eg16/7ff7feg13/e4g12/5f67e77fffffffeff6ff7f",
  "ff5g10/55g26/7dffffeffcg17/5g13/7ff5g14/7ffd5fffffff7fffff7g15/dg28/dffffffdf7g11/bfff",
  "3ffff51fdfffff9ff5ffffffff9fffdffff73fffffffffd7ffdg14/d7fffffbfffff1g23/9fbfffbg43/5g",
  "17/7g53/7g15/effffeg28/edag15/efdfffffdfffffffbg20/dg146/bfefffeffffffbdfff9feffffffff",
  "fdfffffceg10/eecfffcfffffcg17/dbfffffeeg16/beg137/efcff7f4g11/6g15/6e5cg15/effffffecff",
  "ff5eg22/dg15/7g12/7f6f6f7e3g37/ef7fffffff7ffffeag33/7ffffeffffff7fffffffff96ffff6fefff",
  "ffffff56g11/75fffcf6g29/7fff3fffffb3fffffedg16/eefffbbg254/4ffff41ffffffffeg17/ef50g17",
  "/7g10/5g11/ebffffcg15/eg142/efffbfbbfffffefeg14/efffefffffffbefeffffffffeffeg21/eg23/b",
  "ffbg133/7fefffbfffffbfeg27/7fe7g38/7ff7g12/ef7g13/7fff7f6fffdfdfffdg11/dfdfff7g13/cfff",
  "4f7fffdg11/7g13/dg11/5g27/73f7bfbfffff7ff7g26/77ffff37ff7f7g17/bbffbg25/37ffbfffffffde",
  "cfdg13/6e67g10/5g16/e4fffff7fdfdffecfffffff7ffffffffeg11/7ffffddffffffeffffff"]

/-- Packed bitset 82 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask82 : Nat := sunMask% [
  "g129/7ffffffeg11/eg11/dg26/6g17/effdffffffff7ff7fffff7g10/7g130/7ff7fefeg12/4g11/d5f77",
  "g10/eff6ffffff5g40/5fffececf7fefdfffffffbfff3g16/5g14/7fff5fffffff3g11/3fffbfffffdg28/",
  "dffffff9g13/b7g17/7f5ffffffffb3fdg15/7f5fff3dg10/7fdfffffffff7fdg21/bffff3g41/bbffffbf",
  "ffbg32/7g34/bg21/bg53/9fffffffbfffbg15/ecg152/effffffbg16/dfffff8aeg10/eg10/dg29/aag11",
  "/beg156/7g15/6cfdg14/7eg12/dcfffffdg14/ecdg36/bg20/7g16/e7f7fff7ff7ffffeag26/efffff7f7",
  "fffefeefff7g18/eg11/4g10/5dffff6g24/eg17/dg23/eg138/7g35/5g15/7f5fffffffff7f4fffff7g33",
  "/6fdg17/bg20/7g23/7g26/bg10/7fff7fffffffecg139/efffbfbffffffff7g14/2aff7fffffff7ff6fff",
  "fffff6ffeffffffff7fff7g13/2ag16/7fffbg134/beffffbg17/7g32/bg26/ee7g12/bfffeg11/7fffefe",
  "g25/dfffffdfffffffefffffff7fdfdfffefffffcf7fffdg31/dg18/bffbfbg21/7g13/7ffffff7ff7f7ff",
  "effffffff37ff3fbbffbg20/bfeff3g43/5dg15/effffff7fdf4ffecffeffef7fff5g13/efd6fffffdffff",
  "cfef7f7ff"]

/-- Packed bitset 83 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask83 : Nat := sunMask% [
  "g136/eg11/efffffeffcg11/dg14/effcg14/effdffdg154/dffff7ffffffeefff7dffff7fffff6fefff6f",
  "ffff7dffff7dg10/7ffffefeeg15/7fdg15/7fffffeccfffffffffbdfffb73fffbfbg12/dg21/35fffb7g1",
  "2/dffffbbfffffffffbbg19/dfffbbdg10/dffff7bg11/bffff7fdfff3bffff7g17/7fdfff3fdffffdffff",
  "7g11/7fdg21/bbg10/bffffbfffffbfbg21/b33fffbfbffff37g22/3bffff3g48/bfffbfffffffbg11/aef",
  "fffffff9fbfff9ffffffffcg17/cg22/eg12/dffffffffdg11/efeeffffdg21/efeg12/cfffffcffdfcfff",
  "ffffffeefeg14/efcg15/dfffffdfbfffffffffefaffffbfffffffdffffffffefefff8affff9bfffffefdf",
  "ffbffffdfefffffbg21/aafffffffdffffefffdfffffffdg30/effefffffefdg12/efffffcg17/efffffdg",
  "32/dedg17/dg10/7ffffffeffff6cfffffdg10/7g35/6cg22/abg16/3bg10/7bfffb2bfffffffffbfffffe",
  "7fffffffefffffefffefffff6feg14/eabffff7fffffafeg16/bfffffaeffffbg11/bfffffcfffff8fffff",
  "dg17/deg17/dg22/edffffffffdaffffbg12/3g11/7fffff2effff2ffff97dfffaffffffbffffffcffffff",
  "fffa2ffffbg18/7fffffbffffdg19/bg23/afffffbg18/dg10/7g23/ag54/efff7fffff7g17/7fffffffef",
  "ffffefffffffff7g17/7fffffffeg128/eaffffb7g11/3fffff7g10/efffffa2ffffbffffffffeffffffff",
  "effffff6feg20/a2g143/ebffff7ffffffaffff3bg11/bffff7g11/bg23/3bg10/3g11/bag11/bffffffff",
  "fdfffffff7fffefeg21/df7g15/effefffffcffdffefffffcg11/dg17/dfffffdffdffffffbg17/33g17/e",
  "ffff77g16/7ffffff6efffffffff7feffbbg11/3ag12/eg46/4fffcf4fffff5ffffefffffffdffff6ffffe",
  "fdffeefcg14/eedffffffdffffccfffffff"]

/-- Packed bitset 84 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask84 : Nat := sunMask% [
  "g136/eg17/effcg11/dg14/effcg175/dg11/eeg17/efffeffffffdg23/eeg40/eefffffffffbffffbf3ff",
  "fffbg34/7g18/dffffbbfffffffffbbg23/bbg135/bfffffffbg21/b33g11/7g22/3bffff7g72/beg14/df",
  "fffffffeg40/eg153/effffffbg16/efefff8affff9g17/dfeg27/aag12/eg11/dg54/efffffeg56/dfdg4",
  "1/dfffffdg10/7g35/7dg22/abg16/bbg11/bfffb2g10/bfffffeffffffffefffffeg27/afffff7fffffaf",
  "eg23/effffbg11/bfffffcfffffcfffffdg17/deg40/efffffffffdeg35/eeffffeffffdfdfffeg13/eg45",
  "/dg19/bg59/7g23/ag58/7g23/7fffffffeg15/7g17/7fffffffeg129/affffb7g11/bfffff7g10/efffff",
  "aaffffbg17/effffff6g22/a2g143/ebffff7ffffffeffffbbg11/bffff7g60/eg21/dfffffff7fffefeg2",
  "1/df7g15/effefffffeffdffeg51/bg17/bbg40/7g17/7ffffbbg11/3ag12/eg46/4fffdf4fffff5g17/6f",
  "fffeg23/edg11/eefffffff"]

/-- Packed bitset 85 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask85 : Nat := sunMask% [
  "g157/dg47/dffdg273/bffffbg20/dg26/bg50/dfffbfdg16/bg18/dfffbbg24/dfffbg25/dg21/bg11/bg",
  "10/bfbg21/bbbg34/bbg53/bfffbg29/9g14/dg17/dg35/dffffffffdg19/dg45/dfdg29/dg15/dfffffdf",
  "bg11/bg12/dg14/9bg13/dffffffffdg29/bbfffffffdg16/dg41/dg42/dg34/dg17/dg23/dg53/dg155/b",
  "g17/bfffffdg48/dg23/dffffffffdbffffbg36/bg34/bfffffbg24/bffffdg43/bg327/bg35/bbg52/bbg",
  "215/bbg22/bg22/dg65/dffffffffdg11/dg17/dfffffdffdg163/dfffdfdg30/dg22/dffffffdg13/"]

/-- Packed bitset 86 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask86 : Nat := sunMask% [
  "g136/eg11/efffffeffcg29/cg17/dffdg159/7ffffffeefffffffff7fffffefefff6fffff7dg16/7fffff",
  "ffeg39/eccfffffffffbffffbg20/dg26/bg50/dfffbfdg15/7bg16/7fdfff3bffff7g17/7fdfff3g11/7g",
  "11/7fdg21/bbg10/bffffbfffffbfbg21/bbbg34/3bffff7g48/bfffbg19/aeg23/cg40/eg12/dg128/dg1",
  "1/eg23/efffff8ag11/efdffffffffdg29/aafffffffdffffeg11/dg30/eg10/dg12/eg29/dg34/dg40/7d",
  "g16/7g35/7dg22/eg29/7fffff7g17/7g13/eg27/efffff7fffffefeg22/beg16/bfffffcfffffeg24/eg1",
  "7/dg23/dffffffffdeg35/efffffeg70/dg19/bg59/7g82/7fffff7g17/7fffffffeg33/7fffffffeg128/",
  "eeffffb7g17/7g10/efffffa2g13/effffffffeffffff6g22/a2g143/efffff7ffffffag17/bffff7g35/3",
  "bg10/7g12/eg21/dfffffff7fffefeg23/7g15/effeffffffffdffeg17/dg17/dfffffdffdffffffbg36/e",
  "ffff7g17/7fffffffefffffffff7ffffbbg11/3g13/eg46/4fffcf4g10/eg17/eg22/efdffffffdg13/"]

/-- Packed bitset 87 in the quad geo5r01neg x certificate. -/
noncomputable def certificateQuadGeo5R01NegXMask87 : Nat := sunMask% [
  "g136/eg17/effcg26/eg23/dg183/efffffeg30/eg41/eg10/bffffbg20/dg56/bbg19/dfffbfdg129/bg1",
  "0/bfbg21/b33g10/37g22/3bffff7g72/eeg14/dffffffffcg40/eg12/dffffffffdg11/efeeg26/efeg18",
  "/cffdfcg27/efcg15/dfffffdfbfffffffffefag21/efeffffafffffbfffffefdffffffffdfeg27/aag12/",
  "eg11/dg54/efffffcg23/dg34/dg41/dfffffdg46/7dg22/eg29/7ffffb7g10/bfffffe7fffffffefffffe",
  "fffefffff7g16/eefffff7fffffefeg22/aeg16/bfffffcg11/dg18/eg17/dg23/dffffffffdaffffbg30/",
  "aeffffaffff9fffffaffffffbffffffeg15/bg24/bffffdg19/bg23/bg24/dg10/7g23/bg58/7g31/eg15/",
  "7g17/7fffffffeg129/effffb7g17/7g10/efffffaaffffbg17/effffffeg22/a2g143/efffff7ffffffeg",
  "22/7g35/3g24/eg21/dg11/eg41/effefffffeffdffeg17/dg17/dfffffdg166/4fffdf5fffff5ffffefff",
  "ffffdffff6ffffeg23/edffffffdg13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R01NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R01NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R01NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R01NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R01NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R01NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R01NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R01NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R01NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R01NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R01NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R01NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R01NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R01NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R01NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R01NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R01NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R01NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R01NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R01NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R01NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R01NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R01NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R01NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R01NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R01NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R01NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R01NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R01NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R01NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R01NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R01NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R01NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R01NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R01NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R01NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R01NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R01NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R01NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R01NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R01NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R01NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R01NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R01NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R01NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R01NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R01NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R01NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R01NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R01NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R01NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R01NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R01NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R01NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R01NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R01NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R01NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R01NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R01NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R01NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R01NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R01NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R01NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R01NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R01NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R01NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R01NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R01NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R01NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R01NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R01NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R01NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R01NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R01NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R01NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R01NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R01NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R01NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R01NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R01NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R01NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R01NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R01NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R01NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R01NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R01NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R01NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo5R01NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [47245, 23862, 32780, 47266, 23904, 74670, 63826, 30240, 63992, 63951, 46797, 143, 149138,
    24167, 74837, 180208, 18948, 71517, 100575, 27242, 41279, 68884, 200053, 85591, 100512, 85781,
    181410, 18519, 43087, 189697, 200067, 85636, 64082, 320, 18754, 29648, 198864, 1322, 43947,
    8225, 940, 48261, 43906, 21221, 107658, 110836, 43734, 200084, 106314, 27544, 88893, 125831,
    71573, 176159, 200099, 24300, 200120, 113511, 139968, 74111, 140013, 200140, 200148, 88831,
    100885, 54510, 100228, 200170, 200191, 71740, 8353, 139954, 33520, 118420, 131799, 69651,
    24627, 200193, 24395, 71712, 7769, 200216, 200231, 69002, 19522, 84960, 532, 200254, 200271,
    54149, 47760, 9006, 132949, 69591, 54957, 24559, 200281, 54027, 200288, 88048, 8526, 200306,
    109014, 35496, 71661, 7671, 106289, 77071, 88573, 54485, 85148, 76790, 46516, 54638, 126857,
    200331, 94745, 26331, 69200, 26274, 79107, 43153, 200343, 35625, 135280, 64882, 200359, 92629,
    94152, 200376, 194409, 37074, 41419, 87520, 200389, 66274, 200407, 57680, 142792, 171459,
    149411, 9172, 87621, 164254, 26770, 200431, 88397, 85888, 69409, 50010, 1477, 200432, 88455,
    200450, 133944, 128882, 19864, 200479, 180521, 154607, 46870, 163869, 163751, 149349, 20385,
    49779, 27913, 177394, 69703, 189394, 200482, 20416, 159925, 48445, 200504, 70939, 172684,
    200513, 136369, 200532, 200554, 1801, 163886, 135801, 189433, 28133, 140162, 119735, 119082,
    128863, 200563, 142563, 27982, 200585, 44095, 200605, 154745, 200619, 152284, 12105, 89295,
    125883, 57848, 86251, 50297, 200634, 200651, 182541, 102906, 12579, 71266, 114552, 70156,
    3837, 29924, 20230, 125848, 9930, 156674, 200660, 131887, 101944, 71026, 11886, 145270,
    200679, 200692, 9560, 131914, 28118, 10144, 110938, 49072, 101225, 33669, 135844, 200719,
    83996, 36732, 48750, 44189, 19822, 151976, 69855, 80336, 92828, 106792, 96250, 10967, 21566,
    200726, 57833, 145311, 71196, 149473, 200750, 71212, 112099, 2503, 200760, 190901, 89947,
    200776, 12147, 200789, 200811, 31652, 50269, 110971, 2590, 33324, 200817, 200843, 99092,
    200852, 145828, 200870, 89641, 58298, 58348, 200886, 90231, 195781, 58373, 114529, 89734,
    22057, 42932, 11671, 87746, 65356, 102605, 136726, 65362, 200903, 58552, 200923, 86059, 44153,
    200937, 57764, 109974, 107847, 92872, 200953, 172752, 29903, 12945, 102778, 28651, 197578,
    90030, 96830, 50410, 80143, 72589, 122189, 74532, 129413, 173433, 110877, 20877, 38025, 90148,
    122359, 195750, 58751, 30991, 65326, 200972, 12611, 200989, 66072, 65328, 99881, 22210,
    201002, 20200, 201022, 106486, 48415, 176808, 89238, 160052, 201038, 65814, 167985, 201052,
    3402, 58006, 172127, 20830, 57029, 109761, 201069, 159988, 109564, 99159, 201073, 44779,
    109242, 37589, 201095, 201112, 32003, 201120, 201151, 201154, 201178, 201185, 201206, 59002,
    115141, 201228, 13243, 201235, 146025, 90669, 13384, 129659, 152545, 80914, 129701, 201259,
    201268, 201295, 201300, 201324, 170375, 201337, 201354, 201371, 191191, 149803, 201387,
    201402, 4655, 38390, 201409, 196090, 173661, 201437, 46701, 141006, 201452, 99445, 166809,
    47129, 132137, 99784, 181901, 201469, 137279, 201487, 191309, 201498, 201504, 201532, 201545,
    201553, 201572, 201592, 201606, 201618, 201637, 201663, 201669, 38576, 175123, 201684, 123401,
    201700, 59776, 201716, 71333, 162487, 95535, 201743, 201747, 81206, 201771, 4990, 4994, 5021,
    201780, 201802, 201815, 46720, 33419, 130006]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [201825, 5090, 115575, 5142, 142029, 201848, 201862, 5227, 201884, 201890, 60149, 189460,
    155892, 130137, 201919, 81408, 123675, 74584, 60261, 201931, 201950, 152890, 201966, 51131,
    121146, 51157, 88623, 201982, 146794, 201995, 115858, 202004, 167095, 5360, 5389, 153103,
    202028, 158081, 202042, 202057, 202079, 171701, 202087, 51455, 202108, 191534, 202118, 202142,
    202149, 51546, 202169, 202183, 202201, 51631, 202212, 190342, 202235, 15274, 61247, 116372,
    202250, 84413, 116454, 202269, 202283, 6023, 39542, 169333, 202296, 82110, 39600, 88643,
    202311, 153534, 202327, 202344, 202364, 202368, 202385, 52024, 164009, 52089, 202406, 15787,
    202424, 202435, 202448, 116717, 88437, 202470, 121290, 202491, 15937, 202503, 202522, 202542,
    202556, 202571, 202582, 202593, 202608, 202624, 73977, 141425, 117063, 39985, 108425, 202651,
    104624, 202658, 202672, 202700, 124798, 127980, 68132, 202715, 202721, 202741, 202767, 202777,
    202788, 202805, 138621, 40218, 104894, 202826, 202844, 121388, 138722, 202860, 141524, 159009,
    202879, 202889, 202897, 202915, 202932, 202952, 202965, 202984, 202995, 203021, 171124,
    198110, 76039, 83023, 153964, 125211, 203028, 198690, 203050, 150129, 203069, 163011, 203085,
    203097, 62807, 203110, 203126, 29476, 203139, 193148, 168845, 203157, 166010, 203176, 29514,
    203190, 53192, 83170, 203206, 203225, 203246, 167728, 63027, 40589, 91762, 53365, 203248,
    203266, 53377, 203294, 203305, 150883, 203325, 203331, 32681, 203351, 203362, 98377, 203380,
    203394, 203409, 63324, 139294, 17880, 17964, 203433, 203455, 68617, 76444, 203466, 203472,
    171368, 18030, 198422, 203497, 53589, 203519, 183166, 203531, 42333, 203547, 203559, 151435,
    105748, 203578, 23826, 203592, 203609]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [63801, 47227, 70617, 203623, 87175, 43029, 35453, 132559, 7324, 107646, 74, 27192, 176195,
    159825, 85513, 83666, 35466, 7608, 64028, 139726, 33862, 142312, 35430, 53976, 85527, 193253,
    193269, 64039, 78732, 29646, 35960, 127059, 7506, 85548, 18511, 18552, 24509, 83695, 70666,
    43576, 63900, 203646, 142107, 18617, 203654, 53876, 139778, 190416, 24644, 30534, 73760,
    164354, 27213, 134507, 203673, 592, 203691, 100853, 30434, 100678, 8276, 63875, 97, 1069,
    64399, 8723, 180417, 203697, 199528, 54685, 203727, 155450, 44015, 149220, 74956, 8302, 69158,
    47566, 457, 203728, 139915, 19682, 135236, 151728, 87414, 54802, 180336, 203754, 156936, 8592,
    27682, 26721, 43971, 956, 203768, 64539, 48399, 161500, 80302, 188740, 21291, 55576, 9571,
    20496, 169455, 55765, 161469, 110951, 159951, 88547, 159969, 203780, 56499, 48324, 870, 30813,
    64775, 69637, 29727, 1013, 48087, 109876, 144388, 134816, 1359, 47983, 89015, 118351, 203800,
    190534, 195572, 74187, 9980, 28105, 108537, 199854, 56690, 176879, 101544, 164819, 182484,
    149457, 155627, 152240, 56842, 89860, 203809, 145158, 65787, 74126, 203834, 152018, 98972,
    165530, 65875, 57873, 203846, 154656, 57933, 173176, 50348, 203860, 72742, 58411, 203883,
    144147, 11656, 101893, 203893, 137437, 203909, 137540, 14216, 81331, 91359, 203935, 133906,
    133450, 203937, 155912, 157945, 203961, 203980, 203995, 38975, 204012, 204025, 130798, 165710,
    204041, 204061, 162719, 126324, 204070, 121319, 204087, 204110, 204124, 204139, 204149,
    125237, 204175, 83079, 17266, 150184, 204176, 42258, 204201, 204217, 18151, 204224, 204249,
    18290]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 18328, 87, 27173, 30403, 43613, 204256, 43563, 47342, 24940, 88908, 20270, 181090, 1232,
    36436, 64931, 182435, 140209, 21197, 1215, 48193, 181059, 190246, 45501, 87560, 20495, 49211,
    106681, 70006, 77273, 38056, 204274, 162447, 204298, 67480, 155720, 204312, 91299, 137738,
    123597, 187299, 76452]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [46, 181184, 68830, 42364, 7334, 18356, 204256, 43563, 134947, 18849, 28463, 84767, 87687,
    204328, 109720, 204348, 204358, 204372]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [46, 26, 27173, 7334, 42364, 24940, 204398, 87, 68830, 35880, 204256, 53827, 69575, 88904,
    21197, 204406, 20266, 106124, 45501, 64931, 199401, 204429, 182435, 140209, 106681, 204328,
    204348, 34758, 204432, 204312, 115639, 5193, 123597]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [181184, 18328, 87, 18356, 68830, 47342, 54528, 27173, 42364, 7370, 43563, 30817, 54389, 88904,
    43966, 1215, 20266, 19364, 190246, 36436, 65147, 204454, 182435, 49211, 140209, 84767, 87687,
    83885, 204478, 162447, 204298, 204491, 141132]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [46, 181184, 68830, 42364, 203654, 53876, 78732, 29646, 134853, 42391, 259, 204500, 35880, 7370,
    85513, 83666, 176228, 109446, 100444, 41323, 18511, 18552, 168, 30266, 64174, 181436, 181450,
    18808, 53827, 30817, 134947, 24075, 45769, 18849, 30279, 204512, 42412, 53822, 26227, 204529,
    27460, 199267, 19476, 64698, 8123, 100105, 64351, 113549, 71838, 45804, 88916, 36403, 47597,
    125750, 134507, 100853, 65027, 151041, 26590, 204544, 70666, 43576, 31395, 44097, 18985, 7725,
    24663, 135043, 47897, 19501, 98707, 64967, 8201, 109131, 85686, 108109, 31514, 8612, 107783,
    885, 100608, 163703, 54610, 28076, 204571, 145801, 1069, 64399, 1072, 84978, 1586, 55129,
    65147, 199401, 79490, 56240, 204579, 50649, 149617, 50363, 3479, 89541, 33088, 136135, 43844,
    27350, 19682, 135236, 151728, 87414, 151863, 169100, 142398, 2085, 172541, 2281, 101463,
    204598, 204608, 10846, 74202, 197533, 49211, 106681, 155627, 85251, 73694, 33070, 98972,
    195624, 13020, 98988, 136478, 204637, 134003, 77617, 172132, 129430, 42617, 114643, 41587,
    1007, 7649, 106523, 88904, 46925, 183292, 27305, 20266, 48014, 135336, 135402, 36508, 19902,
    86040, 26742, 159914, 204640, 26620, 74427, 20449, 1786, 204660, 204682, 49892, 49063, 101025,
    108558, 2371, 1871, 113853, 204697, 135890, 96224, 204708, 37039, 55761, 110947, 154755,
    49344, 188818, 50660, 86233, 50199, 11301, 89452, 21791, 106903, 10351, 2754, 114461, 182597,
    2862, 169869, 170133, 204721, 204746, 204766, 171562, 44852, 90811, 38328, 75533, 97398,
    150792, 90840, 204774, 172972, 204794, 204804, 143050, 204831, 204832, 99460, 204858, 204878,
    204894, 103217, 167043, 118707, 81668, 204908, 204912, 204931, 204951, 204968, 204977, 14976,
    132403, 168305, 205003, 162673, 205015, 73279, 205024, 205053, 205065, 205087, 199438, 147946,
    205100, 204149, 205104, 179351, 17011, 83079, 167678, 205122, 53157, 148481, 172449, 205148,
    83364, 91892, 205154, 205183, 174731, 205199, 117941, 205215]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63801, 47227, 7324, 107646, 85609, 45451, 35466, 7608, 24509, 85527, 83695, 193253, 205229,
    33519, 63875, 97, 73760, 164354, 193269, 64039, 139734, 47348, 199528, 54685, 203727, 155450,
    205237, 152119, 205254, 205277, 128143, 9677, 79870, 203809, 88547, 94174, 57893, 203846,
    159969, 65932, 24644, 8723, 30534, 180417, 47566, 203728, 161469, 159951, 60254, 38975,
    204061, 205280, 205305, 62692, 125239, 151371, 17276, 205318]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [85609, 45451, 139767, 108069, 107763, 18785, 33189, 43639, 54528, 204398, 205330, 7408, 42441,
    71595, 132862, 135184, 189141, 19671, 36142, 8956, 94723, 64669, 64523, 169081, 32825, 144903,
    154576, 181074, 71816, 54698, 54317, 88815, 180542, 161429, 205356, 45934, 36644, 169604,
    10115, 205363, 96271, 145153, 100141, 57926, 8592, 27682, 24232, 1290, 48195, 181057, 43986,
    64633, 19458, 205388, 98780, 131854, 44059, 86009, 28357, 56101, 182876, 106446, 205392,
    49321, 49367, 181731, 168587, 205420, 205426, 131617, 75346, 176935, 72240, 93093, 199645,
    205441, 93359, 194490, 77922, 146228, 205462, 94219, 72969, 205481, 205492, 205519, 38975,
    205531, 205542, 205555, 204061, 205573, 147885, 205588, 205607, 45358, 205625, 205641]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [63801, 47227, 76163, 68772, 107646, 45451, 7324, 193253, 150228, 24509, 33189, 204398, 7408,
    64039, 107763, 142159, 205654, 205229, 8189, 74758, 203728, 203834, 189141, 21197, 26721,
    30534, 73804, 79870, 65787, 50682, 69575, 48150, 204413, 1013, 8723, 89013, 79590, 182524,
    55455, 66307, 34439, 36644, 205254, 205277, 10115, 205363, 49325, 88547, 99797, 57873, 50221,
    44438, 65932, 93278, 205667, 38975, 205686, 125239, 205696, 151371, 205318]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [63801, 47227, 78333, 105814, 7324, 85609, 107646, 85527, 29670, 83695, 43639, 54528, 205330,
    193269, 18785, 48216, 151620, 33519, 89151, 47566, 160596, 173176, 19671, 1215, 43971, 24644,
    109953, 57893, 92951, 154656, 133204, 54389, 19375, 48087, 180417, 134816, 72337, 132990,
    56541, 36644, 169604, 134436, 10115, 79269, 128143, 9677, 56842, 154609, 122246, 94174,
    205430, 159969, 13031, 114877, 59184, 205720, 204061, 205739, 205305, 62692, 17276]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [46, 63801, 47227, 43029, 18356, 107646, 74, 27192, 78304, 29646, 68830, 53876, 193253, 176195,
    127059, 105913, 45451, 7608, 64039, 193269, 30279, 150228, 203654, 205229, 42364, 113466,
    85513, 18511, 113485, 53827, 70666, 35880, 190416, 142159, 203800, 134853, 24509, 42412,
    47566, 204398, 164354, 47348, 33519, 18849, 118334, 73760, 64351, 30534, 45501, 203728, 54685,
    44015, 69158, 20266, 28076, 134507, 205757, 205772, 8302, 21197, 31395, 8723, 100105, 131662,
    65147, 205277, 65932, 120116, 203646, 1069, 88904, 26721, 48193, 194018, 47983, 36403, 89013,
    135402, 79590, 184159, 190534, 55455, 195572, 94879, 199401, 34439, 65188, 21291, 205254,
    203754, 55761, 161469, 152240, 79870, 205785, 122246, 88547, 65787, 203834, 204348, 57873,
    33207, 150523, 96644, 56499, 22243, 102641, 131771, 69575, 70903, 1080, 135236, 151728, 26712,
    48014, 30813, 1013, 48399, 182524, 77263, 159914, 26620, 109602, 55576, 74427, 127911, 1784,
    49892, 9677, 106681, 20109, 135921, 155627, 188818, 203809, 21586, 205805, 50649, 74126,
    205237, 204328, 96800, 98988, 57961, 50348, 144147, 131736, 135593, 84141, 85044, 58511,
    57588, 204432, 93278, 67283, 205667, 171562, 205812, 205838, 204312, 178148, 137639, 205851,
    91359, 5193, 123597, 133906, 152830, 157945, 203961, 205868, 38975, 51743, 204008, 116507,
    162719, 205280, 204149, 125237, 204372, 205874, 83079, 205888, 148481, 151371, 205318, 18151,
    204224, 205905]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26, 7334, 53976, 35453, 35430, 85548, 7324, 83666, 159825, 64024, 74040, 42504, 204256, 205924,
    27682, 87308, 113212, 44438, 152119, 27213, 64399, 43961, 204406, 106124, 87414, 54802, 77155,
    24644, 203768, 1359, 513, 100648, 80302, 74187, 108226, 28105, 204429, 164879, 83841, 156936,
    165530, 34758, 107082, 205948, 204025, 204070, 121319, 205953, 195333, 204249, 18290]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [181184, 26, 7324, 68772, 43576, 7370, 120, 885, 8189, 42504, 44438, 64399, 43961, 107783,
    84686, 74187, 10846, 205973, 13020, 3984, 50308, 204766, 204070]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 7334, 53976, 35455, 47477, 68774, 105939, 120, 107763, 74040, 205999, 78984, 204256,
    112804, 205924, 42504, 160630, 113212, 26541, 3890, 27213, 43844, 181637, 43961, 885, 106124,
    8956, 54802, 77155, 1359, 513, 71934, 108226, 204429, 133129, 55971, 206012, 74523, 50308,
    57623, 107082, 185286, 97885, 204025, 204070, 121319]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [181184, 70617, 35453, 35466, 7324, 64024, 78732, 43576, 7370, 107763, 85527, 199528, 203673,
    83666, 134947, 885, 513, 100678, 203846, 159969, 152119, 97, 64399, 107783, 106124, 24644,
    180417, 33941, 203768, 64931, 151863, 188740, 149457, 154755, 145158, 73694, 165530, 13020,
    204766, 203980, 204070, 121319, 195333]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [181184, 63801, 47227, 87175, 7334, 7324, 27192, 74, 68786, 78732, 42364, 203654, 85527, 159825,
    35960, 78750, 35466, 85609, 193269, 64039, 204512, 29670, 53876, 33519, 68830, 29736, 83666,
    18552, 64099, 30817, 43576, 7370, 139778, 48216, 118351, 42391, 83695, 53822, 203728, 54528,
    73760, 134947, 139734, 205229, 43769, 164354, 113549, 24644, 190246, 47566, 203697, 203727,
    149220, 88904, 54610, 19106, 206019, 100853, 74956, 1215, 44097, 8123, 180417, 20316, 199401,
    128143, 94174, 11491, 63900, 64399, 20266, 181059, 43971, 88916, 109876, 134816, 132809,
    135336, 72337, 184173, 206045, 190534, 65147, 195572, 56541, 79269, 20496, 57747, 9677,
    156936, 110947, 159951, 102021, 56842, 87687, 152018, 57893, 50221, 66622, 159969, 154656,
    173176, 140778, 72709, 203780, 145775, 90309, 155405, 54389, 34042, 19682, 183292, 34421,
    87414, 84986, 29727, 48087, 203768, 132990, 26742, 205254, 206056, 101025, 197488, 108558,
    161989, 113853, 204697, 169455, 49211, 106758, 66458, 84767, 65803, 74126, 73694, 192715,
    98972, 86233, 203846, 11209, 102154, 152119, 50348, 50363, 140758, 69987, 203860, 206066,
    12602, 136209, 25610, 204478, 114877, 204721, 59184, 44872, 206095, 206108, 162447, 206117,
    59766, 204298, 204491, 203909, 206137, 137540, 203937, 60254, 204061, 206144, 206171, 121319,
    204087, 206189, 204106, 206201, 204149, 206208, 204358, 206226, 205305, 17011, 62692, 83079,
    17276, 204176, 204201, 92198]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [18328, 18356, 33862, 132557, 142312, 7506, 107646, 85513, 176195, 139722, 134886, 1027, 43563,
    78762, 8592, 142379, 206247, 154609, 205237, 27215, 1069, 135236, 43966, 19364, 106123, 1217,
    180336, 30534, 144388, 48399, 113562, 100591, 161500, 49881, 108537, 204454, 56690, 206260,
    203754, 41427, 149457, 83885, 97028, 155912, 203961, 204139, 124923, 117507, 148380, 42258,
    204217]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [46, 18328, 107646, 105814, 70666, 35880, 69546, 89151, 107783, 1027, 154609, 1069, 885, 106123,
    161452, 2281, 108537, 50018, 33070, 206274, 206294, 170133, 155912]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [46, 203623, 132559, 7608, 107646, 139722, 29646, 70666, 35880, 18785, 193253, 155450, 203691,
    85513, 18849, 107783, 113562, 8276, 203809, 88547, 205237, 63875, 1069, 43966, 885, 8723,
    30534, 36436, 8882, 48399, 169100, 9571, 149457, 33070, 50660, 165530, 57933, 98988, 170133,
    155912, 203961, 165710, 148380]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [18328, 18356, 33862, 132557, 206311, 105812, 119873, 69546, 18785, 134886, 43821, 206330,
    43563, 43626, 78762, 1027, 197428, 206247, 25526, 97052, 27215, 983, 27350, 36142, 43966,
    107783, 106123, 1217, 180336, 144388, 113562, 190432, 49881, 56674, 204454, 135828, 21502,
    106768, 206294, 97028, 173465, 137478, 185140, 155912, 203961, 204139]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [47245, 23862, 68830, 42364, 134853, 42391, 134351, 134868, 46797, 63905, 143, 154, 168, 24073,
    45771, 30266, 284, 100478, 41279, 68884, 31378, 68860, 414, 92544, 96005, 43131, 71517, 27242,
    30287, 204520, 8592, 27682, 24394, 190261, 71713, 33634, 42441, 71595, 107658, 110836, 206336,
    54270, 64363, 206361, 24232, 1290, 74852, 142379, 36099, 87308, 47597, 27460, 119257, 199250,
    125750, 199267, 113158, 85725, 94637, 108134, 88769, 206374, 7769, 194005, 24242, 200231,
    27502, 54252, 36142, 25005, 54953, 24555, 206399, 8956, 100608, 532, 163703, 200257, 34042,
    71816, 26712, 54698, 8980, 206414, 206419, 70865, 43868, 73750, 149221, 69159, 65027, 151041,
    26590, 204544, 54011, 83945, 8201, 109131, 76208, 79083, 93797, 199550, 150407, 26401, 69125,
    206435, 46819, 206449, 204413, 19375, 206472, 27594, 131452, 1278, 106289, 88563, 121922,
    45788, 206484, 46566, 144248, 29786, 55879, 206501, 2281, 127919, 161997, 10846, 92578, 55761,
    110947, 206512, 43844, 27350, 182524, 156356, 161451, 206539, 136326, 161753, 84681, 206550,
    132990, 113972, 64992, 3071, 36644, 101328, 69722, 56581, 206571, 65203, 206591, 134808,
    10115, 57714, 36941, 101255, 46616, 31847, 1889, 206601, 37005, 206614, 182436, 140214,
    204708, 37039, 206630, 106255, 69383, 79490, 9824, 80632, 206644, 56240, 98780, 142455,
    131854, 55360, 205356, 45934, 36508, 19902, 145031, 206666, 26742, 66361, 28359, 206676,
    11886, 172541, 166344, 48551, 206688, 42872, 49892, 9598, 9108, 56101, 204598, 101225, 3237,
    206714, 206725, 142601, 151810, 109694, 135915, 20604, 112941, 206742, 183013, 183351, 206758,
    206774, 10289, 164308, 145153, 206791, 169823, 95047, 89919, 57926, 102805, 152109, 114405,
    28685, 99040, 173488, 102247, 140268, 206802, 72544, 57025, 176935, 86437, 121052, 206823,
    90119, 132697, 194459, 3691, 106967, 93093, 99155, 10501, 57384, 109821, 206841, 22198,
    110201, 132718, 4250, 86040, 206854, 204682, 48628, 69781, 49239, 30927, 151976, 89257,
    206866, 205785, 57833, 77543, 77372, 120028, 12147, 128152, 66622, 154642, 2544, 200811,
    87214, 206894, 86325, 90051, 126026, 114819, 122692, 151089, 206904, 206914, 83893, 70056,
    195781, 206943, 66981, 136208, 149713, 206949, 206966, 80699, 87746, 171544, 11775, 58510,
    136293, 36484, 206979, 205392, 109953, 162001, 56283, 169776, 145311, 122504, 120882, 28553,
    50682, 168587, 3960, 92967, 50269, 206992, 49562, 207023, 96822, 28692, 57011, 50435, 114447,
    38017, 160701, 30484, 106945, 77696, 37480, 57323, 145447, 12528, 25445, 31962, 96949, 207035,
    97009, 142210, 207053, 66137, 72277, 142750, 22139, 95327, 95335, 95348, 207068, 3870, 194790,
    95403, 11804, 55502, 56092, 102271, 207079, 42624, 58180, 140778, 96644, 207092, 132742,
    207105, 31990, 207135, 207142, 207156, 201154, 207172, 134630, 207191, 90599, 201228, 132102,
    205441, 207215, 207217, 207240, 207256, 162186, 155695, 207265, 172784, 93359, 80914, 134072,
    115336, 67354, 201324, 160412, 207285, 59300, 142976, 207309, 59362, 175084, 175099, 72905,
    207321, 75551, 207330, 207344, 207375, 94219, 207385, 90963, 140978, 91022, 207392, 207415,
    207430, 207453, 72939, 38473, 205481, 77944, 207457, 73883, 59515, 207477, 207496, 133422,
    73890, 207511, 207521, 207545, 207559, 207569, 207584, 81088, 149877, 59776, 181139, 91159,
    199108, 207613, 172549, 207621, 207633, 22542, 207654, 207667, 207685, 123488, 207701, 87867,
    75618, 207722, 76958, 157871]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [5215, 207728, 33124, 207758, 5227, 14402, 207770, 207786, 207804, 130155, 155943, 207823,
    127317, 201931, 207826, 207845, 103157, 207871, 207887, 81564, 121146, 207895, 88623, 207916,
    201968, 152988, 38921, 111736, 207932, 172267, 207938, 51283, 207958, 153056, 5362, 204912,
    173281, 204931, 205531, 204951, 118821, 207978, 205542, 207992, 208006, 60713, 208022, 208040,
    5736, 137823, 199131, 208054, 208075, 208084, 208097, 208120, 208138, 208158, 208167, 208187,
    208205, 167155, 208208, 208234, 208255, 208257, 61178, 130647, 153206, 126210, 137959, 15272,
    208277, 208289, 208306, 196653, 175998, 174033, 208335, 208339, 208352, 208371, 32228, 169333,
    208394, 143392, 78647, 208408, 208417, 103935, 124300, 153490, 208437, 143449, 208453, 202354,
    208475, 202393, 208494, 52024, 208503, 208523, 134174, 104106, 205003, 15781, 208529, 61600,
    61625, 162697, 208545, 208561, 208580, 208604, 116839, 208609, 208633, 208641, 208660, 162818,
    202624, 82418, 33433, 52414, 208676, 124618, 208701, 208714, 195145, 208733, 16227, 126403,
    104454, 208745, 208756, 198632, 208778, 208793, 208802, 112684, 208828, 205573, 205053, 61983,
    205065, 147885, 208833, 208850, 208871, 208888, 147974, 208909, 208915, 208929, 208951,
    208968, 168122, 208981, 138690, 209000, 104894, 209023, 104923, 62274, 209033, 209054, 16813,
    124947, 121496, 209057, 209085, 62461, 148145, 209088, 107413, 167552, 209109, 192138, 209129,
    209142, 148183, 202952, 206208, 209164, 153880, 209174, 209184, 76039, 17015, 153964, 97943,
    159204, 68453, 209212, 17057, 205874, 209220, 209245, 209255, 148485, 209266, 203157, 209287,
    209303, 117706, 197125, 209318, 203246, 174629, 63115, 17413, 17463, 209333, 63135, 209349,
    209361, 172453, 139160, 98214, 45364, 172576, 83355, 23448, 159424, 63219, 83364, 168892,
    209388, 209394, 209417, 163324, 107550, 163348, 209439, 205183, 209451, 17655, 205199, 73485,
    68544, 209462, 209480, 63366, 209500, 209515, 76991, 209532, 209542, 209563, 209581, 209589,
    40790, 209608, 209622, 68617, 209645, 209651, 40962, 209669, 183730, 53513, 209694, 209709,
    149044, 209722, 209740, 209754, 203531, 112788, 41141, 139556, 183312, 209767, 41194]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 45747, 45425, 63826, 30240, 35880, 7370, 53827, 30817, 134947, 18849, 42412, 53822, 78732,
    29646, 7507, 85549, 18948, 203654, 100575, 53876, 259, 204500, 200067, 85636, 83731, 63981,
    139767, 108069, 200049, 85609, 45451, 85587, 181450, 18808, 71626, 209780, 209800, 120810,
    106017, 29855, 131779, 48161, 132862, 135184, 30365, 64003, 107783, 885, 8123, 100105, 88916,
    36403, 121538, 71841, 209811, 77017, 209836, 156605, 54799, 64571, 78826, 35480, 19522, 84960,
    31514, 8612, 1164, 48862, 24220, 109870, 43986, 64633, 1322, 8225, 85144, 54634, 41587, 7649,
    184159, 184173, 122526, 209852, 135236, 87414, 100885, 100960, 64411, 54510, 135084, 8766,
    20328, 166362, 21291, 169604, 79391, 209856, 1786, 101463, 204660, 20496, 205363, 161570,
    204608, 1871, 113853, 209885, 49321, 201038, 209900, 122457, 50649, 71212, 205426, 201052,
    209916, 209934, 2590, 50363, 38002, 200854, 145828, 3744, 209944, 209961, 90231, 126063,
    50499, 65356, 77790, 209972, 1007, 106523, 46925, 27305, 151863, 169100, 200660, 77329, 49853,
    49856, 48582, 28118, 209995, 33695, 49344, 21580, 85251, 122479, 33070, 206274, 50199, 156446,
    195624, 13020, 3984, 89357, 42562, 210006, 4062, 4124, 31936, 11301, 121002, 127796, 200835,
    89541, 3601, 58722, 128553, 2754, 12453, 106939, 136135, 89633, 3734, 102424, 89719, 136158,
    71260, 65326, 31761, 99194, 210017, 133723, 210047, 70103, 145498, 21057, 110882, 46672, 3849,
    99881, 28278, 86140, 72298, 67149, 126111, 33369, 31809, 136308, 22283, 210048, 210075,
    210080, 100171, 84204, 170251, 115189, 97398, 146228, 204804, 205519, 210102, 201663, 210118,
    59752, 203909, 5021, 210132, 210145, 81274, 133906, 210170, 60261, 146672, 51157, 210187,
    155095, 210199, 210216, 210232, 204968, 210249, 210262, 210281, 14976, 210300, 210310, 210326,
    210338, 121460, 210364, 23062, 116412, 23075, 202327, 67897, 210373, 210389, 210404, 202571,
    210430, 6790, 30742, 205087, 210432, 138429, 117164, 199438, 104775, 210452, 167588, 210470,
    47184, 210493, 68321, 210510, 70478]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [76163, 78333, 105814, 68772, 77041, 210515, 149138, 180208, 176228, 109446, 24945, 26227,
    204529, 64227, 29616, 35931, 33189, 43639, 139982, 200140, 43624, 112806, 940, 21227, 70741,
    135173, 64174, 181436, 74077, 18595, 210539, 131513, 210557, 73603, 210560, 77086, 55441,
    56531, 100444, 41323, 71661, 133204, 48150, 77071, 64351, 113549, 210581, 48658, 7671, 54485,
    48195, 181057, 33520, 131799, 100228, 200170, 85686, 108109, 144304, 66235, 44059, 210607,
    86009, 20381, 132640, 77515, 79511, 156956, 210616, 57258, 24627, 19391, 913, 87347, 94349,
    200193, 210639, 19341, 128882, 180521, 20416, 135772, 28110, 108289, 70939, 119735, 2334,
    56697, 210643, 200585, 50045, 80336, 71196, 11097, 89947, 210662, 110971, 210683, 204637,
    101769, 72589, 74532, 106922, 129430, 156994, 37416, 195750, 30991, 210701, 57459, 66072,
    12682, 58763, 50900, 106486, 140909, 129521, 210719, 90811, 13517, 75523, 150792, 210721,
    13728, 204794, 143048, 146266, 204832, 74562, 77958, 91077, 14279, 86794, 202079, 210737,
    173946, 210761, 210771, 147565, 141425, 210794, 167522, 210813, 138968]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [46, 181184, 76163, 78333, 63815, 210828, 26136, 105814, 68772, 176228, 109446, 24517, 46487,
    18488, 88719, 70629, 29616, 35931, 105829, 210846, 64220, 160596, 71735, 74758, 139961, 30421,
    75083, 78777, 190411, 68940, 133204, 48150, 1982, 210861, 210867, 171861, 71783, 210892,
    55870, 55441, 56531, 76467, 225, 54363, 93817, 64921, 28318, 210560, 77086, 210900, 144304,
    144134, 66235, 33189, 43639, 69575, 73731, 54389, 1169, 26337, 112131, 94326, 19757, 94723,
    64669, 1526, 128897, 36895, 87560, 128789, 210912, 118436, 20495, 9141, 79778, 50045, 28020,
    210660, 69894, 36755, 12391, 4128, 210937, 169848, 90203, 102437, 102448, 4583, 75523, 143048,
    210956, 86794, 210966, 147565, 110504]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [46, 76163, 63815, 26136, 109446, 105814, 68772, 105829, 35931, 77041, 26201, 180208, 24945,
    54221, 193269, 210515, 100431, 181436, 78422, 70629, 88719, 200140, 112806, 210846, 77071,
    73603, 75083, 41321, 190411, 48150, 74084, 76467, 131799, 210861, 64351, 113549, 74758, 94723,
    135173, 171861, 71783, 71661, 89013, 210560, 135100, 210985, 135336, 55870, 86013, 18595,
    19061, 64921, 42511, 28318, 211004, 151064, 211021, 66235, 9910, 65153, 20381, 180466, 211036,
    27936, 9141, 48658, 211043, 80584, 33189, 73731, 54485, 8436, 200193, 106154, 19757, 200170,
    55824, 144304, 2175, 36895, 20416, 135772, 210912, 165495, 34182, 2334, 211071, 194213, 50045,
    211085, 210660, 204637, 101769, 72589, 210937, 181746, 90203, 11456, 69947, 195750, 102566,
    26541, 90811, 75533, 211097, 211104, 74562, 170778, 86794, 211124, 51455, 103469, 211147,
    174362, 211156, 211183]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [181184, 78333, 210828, 26138, 176228, 105814, 68772, 70631, 29616, 210515, 118279, 149138,
    64227, 94319, 77041, 64039, 125773, 64174, 100705, 105829, 18488, 139982, 43624, 64220, 71661,
    210557, 30421, 100444, 78777, 133204, 211194, 225, 33520, 210867, 64351, 160596, 113549,
    64669, 70741, 171861, 71783, 77071, 134830, 139851, 54894, 77086, 210892, 135402, 44063,
    74077, 48071, 1032, 64921, 28318, 36238, 211215, 211226, 144304, 149267, 36596, 210607,
    142782, 55481, 101426, 128791, 210581, 12276, 36790, 43639, 7671, 26337, 106326, 24627, 94326,
    113725, 100228, 55090, 66235, 133180, 66324, 211245, 135772, 198967, 211256, 118436, 119735,
    2334, 79778, 50035, 210662, 56399, 44569, 121017, 136818, 74532, 210937, 129430, 156994,
    90203, 30991, 66008, 25526, 13728, 211266, 143048, 204832, 211291, 103036, 29149, 211302,
    211320, 147565, 169037, 147866, 39985, 62035]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 46, 181184, 76163, 78333, 63826, 30240, 63815, 210828, 63883, 105, 26136, 78777, 190411,
    70629, 29616, 35931, 105829, 30304, 30338, 42412, 53822, 71530, 27229, 71735, 71624, 18940,
    139961, 209782, 54066, 92414, 18948, 63929, 100575, 18488, 88719, 68915, 160561, 30421, 75083,
    24525, 139767, 108069, 46495, 94723, 64669, 89151, 8189, 43990, 64637, 175450, 211336, 54363,
    93817, 210861, 210867, 171861, 71783, 85576, 76490, 1150, 135260, 94326, 64921, 28318, 19757,
    25109, 2071, 336, 7554, 73731, 1169, 48863, 26337, 24221, 112131, 109877, 100960, 64411,
    47982, 209811, 156605, 1526, 144304, 128897, 66235, 211354, 79656, 2175, 144977, 111130,
    211256, 75164, 152271, 65767, 3324, 37181, 87502, 78826, 35480, 131778, 106523, 1164, 48160,
    64897, 109870, 27305, 182419, 73586, 211365, 211384, 27722, 210560, 77086, 78387, 151863,
    169524, 169100, 211407, 211412, 46589, 36614, 156672, 36895, 190676, 133680, 65540, 169604,
    210912, 34259, 118436, 72023, 10146, 205361, 119955, 79778, 65751, 209900, 194447, 173475,
    163851, 211433, 56885, 28020, 66549, 194845, 209916, 89323, 37737, 69894, 149639, 71233,
    210006, 12351, 36755, 46083, 211454, 11301, 80511, 74220, 77638, 108329, 12391, 4130, 72561,
    210937, 3605, 136577, 2754, 65941, 169848, 211460, 90203, 114683, 120068, 57214, 57229,
    211475, 102437, 102448, 115097, 97282, 137008, 157611, 211500, 51157, 210195, 202327, 61547,
    210385]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [29, 18335, 259, 204500, 118300, 105870, 105814, 68772, 35880, 7370, 193269, 64039, 210846,
    64220, 211514, 211528, 41587, 7649, 71841, 19605, 109195, 54799, 172004, 145430, 211124,
    210232, 147866, 6790]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [33853, 29, 18335, 210846, 64220, 47914, 106200, 34125, 24287, 678, 139864, 176697, 194848,
    176770, 200007]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [33855, 18335, 68772, 24352, 210846, 48150, 19061, 34125, 180347, 74758, 73603, 54799, 194848,
    142515, 27983, 211124, 126156, 6790]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [33853, 29, 105814, 53842, 64220, 133204, 24287, 48071, 54809, 160596, 210557, 71841, 211537,
    172685, 200007, 210232, 147866, 179122]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 46, 63815, 63826, 76163, 30240, 26136, 68772, 35880, 63875, 35931, 105829, 87334, 26201,
    70629, 204256, 112806, 259, 42412, 41321, 105913, 53822, 29704, 193269, 63981, 74084, 31155,
    190411, 73603, 54066, 31442, 18948, 53876, 18488, 88719, 139961, 19183, 92414, 78732, 139767,
    74758, 100431, 181450, 211557, 76467, 210846, 75083, 108069, 48150, 46487, 89013, 210861,
    64669, 75029, 29855, 28318, 94723, 132862, 135280, 1982, 33622, 43990, 47982, 210560, 47820,
    135100, 211568, 19061, 64897, 109870, 182419, 87414, 93817, 175450, 144110, 171861, 71783,
    209836, 120804, 8813, 144134, 55870, 200049, 69575, 131778, 73731, 8436, 211365, 54638, 8766,
    64802, 156605, 66235, 184159, 2071, 34259, 37181, 156446, 33189, 76490, 106523, 1169, 48863,
    65418, 1215, 64921, 113725, 19757, 31514, 211384, 211004, 109195, 64571, 2053, 79656, 46589,
    210912, 152271, 188819, 80446, 71233, 144350, 80584, 28278, 31971, 35480, 44097, 100960,
    106154, 64633, 8225, 65147, 36622, 36895, 66324, 133680, 65540, 21291, 48507, 49856, 211036,
    135515, 211590, 20495, 34182, 205363, 109183, 211610, 65751, 10945, 211085, 211433, 122526,
    28020, 210660, 84834, 201048, 209918, 44492, 149639, 77597, 211625, 11301, 90066, 3601, 46111,
    58722, 10431, 211043, 57079, 90203, 134262, 114683, 89641, 57214, 11456, 34366, 69947, 211475,
    2940, 102551, 29924, 11706, 26541, 11743, 211636, 94988, 210048, 115097, 80861, 59353, 211097,
    211104, 210956, 157611, 166886, 5021, 32126, 14302, 123511, 210187, 210199, 170778, 86794,
    171707, 103433, 210281, 23103, 31035, 211650, 29198, 211671, 211691, 6790, 174362, 7046,
    211704]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [7370, 244, 53827, 109446, 100575, 85642, 24945, 54221, 69180, 36150, 150228, 210513, 200140,
    193378, 204500, 78924, 84960, 64545, 71626, 7408, 45451, 8189, 678, 134947, 24352, 225, 1164,
    33993, 77071, 135236, 1322, 71841, 133945, 184173, 20381, 83970, 142515, 56881, 205426, 24194,
    41587, 24220, 112131, 27305, 30813, 70968, 200193, 24577, 200170, 599, 211021, 83825, 74176,
    20416, 19942, 180466, 161570, 65767, 49585, 21684, 31672, 106996, 110882, 50499, 37589, 2954,
    107073, 211716, 74562, 86844, 147210, 126243, 202327, 211739, 211749]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [33855, 18335, 181184, 210828, 71735, 78777, 193378, 24525, 24352, 26227, 111130, 7554, 89151,
    34125, 24221, 112131, 8189, 194848, 135718, 180466, 165495, 142515, 79778, 56881, 37258,
    12351, 31672, 173433]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [33855, 78304, 244, 176251, 7718, 24352, 7408, 64545, 24525, 200140, 45451, 24945, 134947, 8189,
    26227, 24194, 180347, 678, 74176, 142515, 8163, 107785, 34125, 78924, 30813, 70968, 24577,
    24411, 87198, 599, 156672, 194856, 19942, 83970, 113810, 180466, 165495, 194213, 21536,
    156716, 65915, 50309, 31672, 94419, 173433, 106996, 38034, 144176, 145528, 37589, 49743,
    211766, 147169, 147210, 211790, 211800, 211739, 211809, 211749]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [181184, 63929, 244, 7370, 109446, 100575, 210828, 24525, 30304, 71735, 29616, 78777, 204500,
    8189, 660, 41587, 135236, 54363, 209811, 144304, 211825, 41654, 111130, 56881, 3324, 87502,
    12978, 78826, 7554, 1164, 26337, 24221, 112131, 135260, 27305, 70968, 94326, 211336, 71841,
    44014, 54799, 151863, 20328, 184173, 156672, 135718, 20496, 79778, 65767, 194845, 209852,
    37258, 36755, 4130, 210937, 136577, 102437, 102448, 211849, 210232, 202327, 211739, 52377]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 181184, 210828, 30240, 78333, 63826, 26138, 105814, 7370, 97, 29616, 70631, 7348, 118279,
    105829, 43563, 43624, 204500, 53822, 100444, 78750, 42412, 95962, 64039, 83731, 211194, 85133,
    78777, 210557, 18940, 109493, 203654, 100575, 18488, 88719, 71735, 140029, 63929, 29646,
    108069, 160596, 125773, 18808, 100759, 225, 64220, 30421, 139767, 133204, 24517, 134830,
    210867, 94723, 106017, 64487, 64921, 64669, 135184, 68940, 64882, 24612, 109877, 64637, 54894,
    77086, 211870, 69682, 1164, 135236, 64897, 182419, 48071, 54363, 211336, 195468, 121538,
    171861, 85711, 209800, 71783, 210892, 210900, 85587, 54389, 26337, 48160, 106326, 73586,
    85148, 135084, 209811, 211872, 144304, 25109, 184173, 190676, 152271, 21580, 43639, 85576,
    21197, 211896, 24221, 112131, 27305, 106154, 94326, 28318, 8612, 27722, 36238, 19605, 77017,
    96162, 211407, 211354, 79778, 173475, 211916, 86232, 37181, 211932, 36790, 31761, 211949,
    78826, 31395, 1322, 43986, 64411, 113725, 211420, 199401, 77241, 142782, 66324, 87560, 1697,
    169604, 211965, 113800, 118436, 72023, 34182, 20496, 119955, 211977, 209995, 50035, 119289,
    201034, 209900, 11006, 56885, 66549, 30467, 56399, 89323, 69894, 209852, 211984, 12276,
    212004, 210006, 77613, 31936, 121017, 136818, 101788, 74220, 200843, 108329, 72561, 44628,
    210937, 170027, 2754, 46154, 128165, 12514, 57340, 102906, 25526, 140365, 212020, 43298,
    44298, 212035, 170251, 97282, 4583, 196077, 137008, 211266, 211291, 212059, 14092, 201663,
    81020, 197813, 109253, 212076, 210232, 211320, 212084, 61291, 67897, 210389, 147565, 169037,
    202645, 210446, 104679, 212108, 212120, 212140, 212144]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35880, 19055, 30817, 18948, 176228, 200065, 64227, 94319, 88030, 77000, 77043, 29670, 139982,
    100505, 259, 19522, 1198, 212163, 209780, 205330, 85609, 89151, 139864, 18849, 76467, 53842,
    71661, 27531, 109870, 87414, 8225, 54799, 154606, 184159, 210607, 211537, 212176, 49321,
    149635, 150240, 7649, 106523, 1169, 48862, 29727, 24627, 128056, 8458, 100228, 30437, 211215,
    55481, 209856, 140147, 108530, 119735, 101044, 3324, 58054, 20886, 24822, 212207, 71260,
    209944, 97039, 161924, 44779, 13728, 13951, 212208, 51157, 143255, 198683, 155261, 62296]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [33853, 29, 46, 63815, 139961, 190411, 100505, 46495, 53842, 204529, 144977, 336, 1169, 48863,
    89151, 24287, 8189, 211537, 133180, 55481, 210912, 9533, 200007, 149635, 90030, 145213,
    212207, 211460]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [46, 92414, 19055, 35880, 18948, 176228, 63815, 46495, 30338, 139961, 35931, 190411, 259, 89151,
    19658, 7649, 87414, 93817, 156605, 1492, 28330, 66235, 144977, 75164, 65767, 88592, 149635,
    336, 35480, 73731, 106523, 1150, 1169, 48863, 109870, 128058, 19757, 175450, 203696, 71841,
    54799, 169100, 184159, 166362, 21291, 210912, 9533, 10146, 194447, 122526, 3324, 46083, 12391,
    4130, 145213, 169848, 90203, 102448, 152418, 212208, 115742, 51157, 6790]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [33853, 68786, 19055, 41237, 135048, 205330, 53842, 212161, 46495, 139982, 85609, 64227, 18849,
    89151, 150240, 204529, 54809, 139864, 211537, 108530, 1198, 24287, 891, 25025, 29727, 128056,
    183756, 8458, 181113, 30437, 133180, 55481, 198967, 200015, 10146, 79280, 212176, 101044,
    198329, 206295, 79995, 212226, 90030, 58054, 212207, 212244, 41532, 122411, 212271, 75249,
    44779, 212272, 212208, 67663, 212303, 143255, 124372, 179206, 155261]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [46, 76163, 30240, 68772, 74670, 27213, 35880, 78706, 47389, 107763, 42412, 193269, 150228,
    46797, 109446, 35993, 181410, 41321, 85642, 112806, 212313, 45771, 180208, 53827, 134947,
    24073, 18808, 30279, 78732, 53876, 24945, 181450, 26227, 200049, 64082, 324, 45451, 188555,
    33189, 109138, 200140, 19183, 93872, 88831, 113212, 200084, 180291, 87308, 73603, 108109,
    200229, 110836, 159840, 32825, 181057, 200193, 131799, 913, 33311, 89013, 200170, 64351,
    74758, 7981, 33634, 532, 7769, 206449, 113690, 206414, 47820, 204398, 35625, 98707, 100608,
    64545, 27460, 94723, 54614, 34105, 205772, 156605, 8526, 45788, 183718, 189141, 88573, 120810,
    212334, 163738, 169081, 92637, 144119, 31395, 109129, 940, 31514, 54638, 78984, 48161, 8189,
    8123, 131452, 48150, 30813, 69575, 1007, 106208, 26712, 100788, 64633, 64958, 8592, 885,
    27834, 88091, 19375, 106303, 100989, 44356, 65704, 55761, 140685, 142455, 211833, 128882,
    2105, 211568, 86009, 20381, 145031, 159914, 20416, 10047, 180466, 165495, 74735, 31847,
    182436, 55300, 135890, 109694, 92697, 212342, 183351, 165455, 56755, 50682, 152109, 11361,
    212360, 3744, 26541, 25646, 200479, 79590, 184159, 24729, 65147, 200660, 212368, 24746, 79372,
    26620, 28359, 194886, 55960, 206571, 172684, 200513, 209856, 166344, 83970, 1784, 211036,
    156642, 204682, 2334, 56103, 211071, 71897, 1871, 9172, 20552, 55706, 200585, 206601, 10241,
    212385, 85888, 212407, 89208, 151942, 212430, 180566, 57764, 50045, 73804, 72425, 21536,
    79870, 212436, 49436, 114322, 11166, 156446, 31652, 66666, 87200, 210683, 89362, 77613,
    212463, 210616, 21875, 99117, 38017, 160703, 212474, 109761, 212495, 43257, 106953, 109564,
    212504, 89641, 57277, 46662, 102474, 89678, 4226, 131736, 76620, 28271, 132714, 4250, 110214,
    149755, 136308, 212517, 36484, 212530, 125848, 9930, 9970, 106610, 66361, 49853, 49003,
    114044, 189198, 212545, 101477, 211590, 42872, 111342, 212574, 33677, 2371, 200563, 212579,
    108572, 204608, 151810, 48760, 79490, 151976, 50603, 212606, 203809, 79511, 65785, 56331,
    200953, 2467, 172752, 212619, 84834, 201052, 71230, 195624, 209934, 30942, 3984, 96388, 80446,
    98809, 182541, 42562, 204637, 11279, 20753, 212630, 135972, 212648, 90066, 161693, 75346,
    80511, 49695, 212658, 212674, 102854, 129047, 127820, 2870, 169869, 114643, 151089, 206904,
    108675, 30991, 70156, 111465, 11693, 29924, 80584, 86140, 46196, 212698, 57588, 211636, 66274,
    37621, 94893, 200923, 79391, 120619, 212712, 96242, 49344, 200726, 92872, 145169, 12081,
    204328, 212226, 177109, 21798, 126026, 112294, 173433, 114483, 195750, 42913, 85044, 122712,
    145583, 140932, 37589, 201095, 122800, 207138, 93278, 212727, 212749, 212755, 67281, 115141,
    201228, 205441, 212776, 212785, 122895, 212807, 169004, 80861, 87257, 59107, 97203, 129659,
    157213, 212826, 146057, 90729, 201268, 67354, 149788, 157286, 212837, 38318, 75533, 97398,
    136947, 212849, 170421, 212876, 90870, 192898, 212885, 210721, 197786, 212907, 146228, 42729,
    13700, 212916, 204794, 212933, 146266, 207415, 212957, 160178, 91047, 132169, 74562, 212966,
    212987, 13933, 213004, 59889, 5021, 213022, 210145, 123511, 25775, 130006, 123534, 84289,
    81252, 213033, 5227, 201884, 195398, 14402, 201968, 213048, 213069, 213083, 170764, 81644,
    39025, 213100, 213113, 213134, 213145, 51455, 204951, 205542, 14959, 213161, 213173, 213189,
    103433, 213200, 15015, 119701, 15095, 213229, 213244]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [213255, 60886, 208165, 158399, 213268, 39341, 213284, 118924, 213302, 213327, 213336, 31035,
    213346, 213375, 107991, 213378, 175739, 39600, 213400, 186010, 208437, 143449, 211650, 213408,
    208449, 213430, 213444, 15616, 210373, 82147, 133551, 52089, 104077, 213471, 104138, 104146,
    162673, 162699, 213472, 213502, 121290, 6229, 73310, 211147, 213511, 168215, 211739, 205280,
    213523, 178948, 213548, 205686, 213553, 202624, 210430, 213578, 213595, 61904, 213615, 213627,
    6873, 40034, 213644, 213662, 208871, 124820, 205588, 75962, 131167, 213675, 211183, 213687,
    156139, 143735, 7102, 210813, 213702, 213722, 213730, 202897, 213749, 159127, 202928, 138968,
    209142, 202954, 213773, 205100, 213791, 153882, 105206, 82991, 97943, 213794, 62718, 213823,
    174500, 179389, 174540, 213827, 179409, 213845, 62807, 203110, 213871, 199207, 205696, 203128,
    213881, 213901, 86953, 213907, 203176, 203190, 213932, 213938, 83187, 213955, 32609, 213971,
    100219, 213995, 214013, 214020, 17454, 148622, 125298, 63195, 45358, 125370, 125389, 172468,
    148735, 193155, 214044, 33155, 125510, 214060, 214064, 68544, 214095, 74004, 214106, 214125,
    214129, 164603, 149021, 143962, 214147, 171402, 214172, 23796, 203547, 214182, 144018, 165916,
    108437, 203578, 154473, 214194, 149094, 214219, 92397, 214232]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [18356, 74, 23904, 47266, 7326, 78304, 23862, 47337, 24167, 205229, 134853, 84623, 27292, 85513,
    27242, 18511, 204500, 27229, 214247, 68880, 105913, 142111, 74040, 100575, 259, 120, 203656,
    63951, 47348, 29646, 105868, 18849, 7408, 24509, 71517, 64377, 189697, 203646, 85781, 205924,
    142159, 70666, 71712, 21221, 139954, 200148, 209836, 18948, 200120, 150375, 200343, 64079,
    135043, 27564, 8723, 43906, 214265, 100625, 171431, 200216, 160630, 214281, 69158, 31257,
    7919, 151041, 135236, 151728, 84960, 171440, 26721, 100105, 47597, 18985, 64698, 77071, 24966,
    54957, 54485, 48014, 106124, 88893, 87198, 106066, 203728, 113602, 28076, 24271, 84686, 88904,
    21197, 24220, 8956, 1013, 110854, 43947, 200359, 160619, 8302, 149367, 30264, 48862, 69200,
    84986, 99728, 34130, 948, 214302, 214304, 7705, 74111, 45804, 64967, 151064, 211021, 77189,
    55129, 163751, 66307, 205277, 48750, 79807, 20109, 10289, 42479, 29903, 33207, 56962, 31709,
    99881, 133866, 41587, 106314, 43961, 64539, 48399, 204552, 200450, 55870, 30592, 165943,
    182524, 34439, 27913, 77263, 149378, 214328, 109528, 108558, 101491, 164254, 200718, 83996,
    9306, 214339, 133771, 203834, 167985, 57873, 12945, 44438, 129216, 50269, 11217, 33324,
    200819, 65932, 21791, 58025, 96496, 214358, 200852, 41754, 57111, 72073, 145828, 214370, 3710,
    149537, 136135, 99159, 183409, 57258, 120116, 87746, 65356, 80245, 66144, 131771, 30534,
    118420, 8225, 214399, 131662, 200407, 140512, 65188, 206852, 200504, 74427, 136369, 71992,
    195225, 214407, 189433, 119131, 214425, 214439, 214450, 44189, 106681, 206742, 50010, 155627,
    154755, 152240, 188818, 211085, 92734, 12105, 214477, 71212, 74523, 37151, 200776, 3960,
    93908, 98988, 200634, 74460, 168602, 197578, 46631, 122155, 11301, 101769, 10351, 136495,
    74532, 80531, 102370, 201059, 21904, 93115, 114663, 72681, 69933, 214490, 156891, 65362,
    22243, 3890, 4279, 2954, 21154, 12835, 125903, 77798, 129521, 190931, 151166, 214498, 59023,
    86702, 132122, 170358, 201300, 166711, 59285, 150821, 177724, 204858, 137279, 201780, 201802,
    205838, 204312, 155782, 214514, 137654, 205851, 214541, 214547, 142279, 5193, 201863, 46274,
    214574, 97885, 173036, 214583, 146794, 207924, 38975, 214601, 5389, 198938, 171065, 167130,
    214623, 214628, 153482, 104224, 214642, 214656, 211808, 108811, 214678, 107302, 202571,
    214702, 107387, 202672, 202741, 210794, 147946, 147955, 138475, 147974, 214707, 195369,
    202925, 214720, 52845, 214744, 179351, 76712, 125237, 32551, 62829, 192340, 83170, 203225,
    197117, 214755, 105272, 214769, 17463, 53365, 53437, 203305, 40637, 203380, 168193, 63704,
    23826, 205905]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [18335, 47227, 26, 47245, 35455, 107646, 204256, 149138, 127059, 18754, 139726, 172723, 180228,
    190416, 69549, 18617, 180255, 68830, 181637, 19522, 47983, 107658, 203800, 94879, 37074,
    112375, 110201, 34807, 54386, 8163, 54802, 48020, 48261, 198864, 19730, 42504, 109502, 205999,
    95990, 204429, 49020, 10188, 48773, 92684, 135925, 89983, 22210, 57623, 214796, 214808,
    201771, 185286, 142029, 214826, 214842, 17426, 214852, 45375]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [214872, 18372, 47429, 193253, 210838, 106006, 43585, 31196, 88336, 118316, 204520, 108069,
    68830, 35480, 43131, 210866, 63981, 64921, 71841, 26201, 8163, 105851, 189635, 54386, 144891,
    64261, 206427, 64571, 19522, 513, 71595, 74084, 206484, 47897, 8679, 24559, 26555, 70970,
    79230, 42441, 144280, 214893, 737, 88514, 149267, 161753, 36644, 27779, 19938, 48529, 31832,
    58180, 30520, 110201, 100429, 1278, 77148, 181637, 106523, 34042, 36142, 870, 69637, 88916,
    24577, 194371, 2071, 2996, 26742, 214899, 150760, 113853, 156937, 9838, 57833, 192704, 122526,
    50660, 89357, 95163, 20842, 37799, 161704, 156804, 144350, 21934, 114473, 109800, 134262,
    35713, 214916, 151844, 119769, 210080, 122823, 115014, 214796, 214934, 175084, 214946, 32126,
    146773, 118707, 214969, 214985, 214997, 215015, 104775, 210510, 172449]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [18335, 26, 214872, 35455, 107646, 47429, 210838, 43585, 108069, 18754, 204256, 26201, 144891,
    99746, 180228, 29648, 135276, 64921, 64039, 8163, 71753, 74084, 206484, 8679, 27421, 7649,
    87414, 70970, 19730, 144280, 214893, 133831, 215026, 30520, 112375, 110203, 92566, 870, 26555,
    24395, 79230, 194018, 47983, 42504, 71595, 205999, 194371, 2011, 149267, 2996, 161753, 94879,
    156623, 9625, 113853, 4081, 49629, 215041, 156804, 144350, 72247, 21934, 114473, 109800,
    134262, 93173, 151844, 214796, 214934, 32126, 115629, 214985, 214997, 199438, 134193, 210510,
    121418, 45375]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [47227, 47245, 107646, 42364, 149138, 180255, 193253, 26201, 18754, 204520, 127059, 180228,
    8163, 27305, 190416, 24577, 144891, 54685, 206427, 47897, 107783, 87414, 24232, 1322, 47983,
    74084, 8353, 107658, 94879, 68830, 64039, 54386, 7649, 19522, 54510, 42504, 206484, 88514,
    20385, 36644, 49020, 10188, 10846, 56233, 37074, 135921, 9838, 50221, 99092, 152383, 110201,
    92566, 33520, 194018, 205999, 205254, 49892, 113853, 20033, 92684, 57833, 50649, 204571,
    122526, 50660, 89983, 144350, 215068, 201771, 32126, 142029, 157871, 146773, 214826, 51743,
    215015, 15937, 83079, 205888, 17426, 172449, 214852, 18241]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [14, 47245, 26136, 78304, 134349, 134853, 204256, 134868, 29704, 203646, 204500, 210513, 70629,
    35931, 26201, 68880, 43679, 108069, 259, 30264, 100429, 46487, 414, 43131, 154, 31155, 27421,
    7408, 35480, 24194, 63981, 76490, 47429, 210866, 206374, 42815, 215084, 47597, 200257, 18948,
    71517, 42441, 88336, 74084, 78422, 214281, 204520, 210846, 182419, 215093, 74040, 210861,
    71595, 36150, 31442, 206484, 210560, 132862, 175488, 64571, 94118, 1982, 33622, 79083, 171861,
    119279, 206472, 19458, 206419, 209836, 78924, 69637, 1417, 144110, 71783, 73750, 135100,
    46925, 8163, 65418, 54698, 71713, 100551, 150407, 156362, 1278, 34042, 204413, 24555, 8956,
    171440, 70970, 43986, 24577, 87198, 65433, 64802, 27594, 131854, 151064, 144134, 55879,
    149267, 79656, 19942, 142515, 210643, 154642, 211043, 69947, 144371, 11819, 77148, 24966,
    64897, 8461, 88916, 64921, 142145, 32848, 46839, 113670, 55870, 66235, 140448, 136326, 161753,
    36622, 9415, 74176, 36895, 1676, 206852, 69342, 48507, 65582, 87601, 30609, 215115, 41472,
    46616, 156429, 96277, 89946, 89357, 206894, 144350, 106967, 136135, 114683, 3734, 106996,
    110201, 31971, 54386, 106523, 25005, 43961, 54953, 87414, 206395, 84986, 24232, 8436, 1290,
    55041, 77292, 211021, 30592, 1580, 2071, 182524, 135426, 85243, 140516, 106572, 26742, 65540,
    77484, 101328, 210912, 9108, 36941, 194213, 65657, 205392, 188819, 127105, 211085, 92884,
    122526, 215135, 155636, 65849, 50660, 66622, 114085, 215143, 50269, 65915, 28675, 96822,
    12319, 77597, 206802, 31672, 49629, 96837, 215159, 120994, 215182, 215186, 156804, 127920,
    206823, 142683, 58180, 131696, 93093, 114465, 134262, 150463, 109830, 2940, 95335, 95348,
    145528, 156891, 35713, 215200, 37956, 58510, 2954, 21154, 94988, 207092, 190931, 151166,
    59023, 207215, 166711, 214796, 175084, 211716, 207373, 205462, 173664, 150296, 205519, 32126,
    14302, 215216, 87867, 100018, 137676, 60047, 207758, 215234, 60457, 146822, 103272, 215258,
    170778, 207958, 215272, 215289, 215302, 86844, 215321, 141216, 5876, 208352, 147210, 215336,
    78647, 215359, 215362, 215383, 155169, 52024, 215395, 174160, 215421, 61661, 215015, 202496,
    211790, 211800, 45133, 107302, 52414, 215424, 134193, 147955, 174362, 215452]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [7326, 23862, 68830, 120, 18849, 29646, 105868, 43585, 181436, 105851, 47348, 27229, 31378,
    215467, 200216, 105913, 31196, 88794, 111932, 24220, 43947, 150375, 113602, 205924, 36142,
    43906, 183820, 28076, 71841, 36125, 7671, 88904, 77071, 107783, 182995, 215487, 163751, 77263,
    142486, 27779, 149378, 86059, 31832, 128863, 167985, 12168, 96748, 31709, 131351, 118316,
    41587, 48862, 106314, 69200, 8201, 88893, 948, 200450, 84686, 34439, 48529, 214328, 150760,
    10202, 10846, 194269, 181731, 215497, 50151, 215513, 58004, 101769, 96496, 80531, 4179,
    110882, 95327, 214494, 120116, 93173, 125903, 133866, 215529, 129521, 215536, 13289, 215554,
    215569, 204312, 137654, 5193, 146794, 214628, 215589, 214678, 215606, 147946, 215616]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [33855, 78332, 63815, 68830, 42364, 143, 170, 203656, 24352, 76467, 43585, 88719, 27229, 105868,
    31378, 190411, 105913, 78361, 183820, 19455, 18595, 1215, 83945, 71841, 113810, 69180, 27682,
    19061, 54011, 211365, 19757, 41618, 26401, 135515, 10846, 181731, 89919, 209918, 50832,
    121052, 90203, 211766, 146794, 120227, 147169, 87933, 215589, 147946, 167552, 127445]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [33855, 78332, 68830, 69057, 23925, 7326, 76467, 203656, 189635, 43585, 105851, 27229, 85781,
    205924, 78361, 118316, 105868, 188804, 105913, 36125, 77071, 870, 120557, 71841, 133831,
    149378, 113810, 69180, 19061, 948, 211365, 19757, 77132, 49839, 48529, 215647, 189432, 128863,
    215649, 181731, 197552, 50755, 194076, 144492, 121052, 31709, 101828, 215668, 215685, 146794,
    120227, 214628, 103915, 208475, 215606, 147946, 167552]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63815, 42364, 23862, 68830, 143, 42391, 88719, 168, 18849, 105868, 29646, 69180, 76467, 31378,
    181436, 27305, 163703, 244, 24220, 1215, 47982, 199267, 76208, 92544, 27682, 54011, 83945,
    113725, 113602, 8813, 77071, 36142, 107783, 1322, 211365, 36403, 211384, 71841, 132990, 86059,
    206714, 211433, 121052, 41587, 48862, 19061, 19757, 26401, 36508, 10846, 1889, 95047, 89919,
    12147, 209918, 4062, 101769, 93855, 110882, 50900, 133866, 129521, 207285, 215700, 5193,
    208084, 197853, 208475, 202393, 45143, 208604, 61983, 167552]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [18335, 18372, 214872, 74, 78304, 7326, 27282, 134853, 27229, 43585, 47429, 43131, 142111, 259,
    30264, 85781, 108069, 42815, 203656, 31155, 131351, 105868, 100429, 105913, 210838, 94118,
    203646, 189635, 76490, 26201, 64377, 76467, 205924, 120, 35931, 63951, 68880, 105851, 200257,
    118316, 18849, 120557, 47337, 47348, 74040, 206484, 19458, 7408, 27421, 71595, 88336, 31257,
    214281, 870, 142145, 214265, 215717, 142323, 214893, 64571, 64698, 8679, 74084, 100551,
    113602, 99746, 19217, 204256, 19730, 150375, 193410, 737, 160619, 194371, 24382, 88904,
    144280, 45804, 71783, 32864, 204552, 189697, 8163, 151728, 106124, 26721, 79230, 43947, 1417,
    144891, 34042, 215467, 77071, 54698, 24220, 8956, 171444, 948, 100885, 64921, 24577, 77132,
    84686, 79733, 144350, 122550, 11819, 41587, 106523, 46925, 24966, 54957, 182419, 64775, 26555,
    88893, 70970, 99728, 164805, 118420, 46839, 19309, 215732, 215487, 77292, 151064, 200450,
    211021, 140448, 176591, 161753, 9415, 134513, 151872, 34439, 156623, 133831, 149378, 19942,
    142515, 215115, 31832, 49210, 20109, 156429, 192704, 203834, 72512, 122155, 49629, 20842,
    37799, 58025, 58658, 215750, 96496, 80531, 31709, 102407, 101828, 150463, 57258, 22243,
    151844, 119769, 21154, 133866, 36125, 100781, 25005, 43961, 87414, 84986, 8436, 34130, 88916,
    32848, 140110, 87198, 113670, 2046, 214399, 2071, 182524, 135426, 149267, 2996, 85241, 168417,
    128978, 74176, 36895, 36644, 26742, 101427, 206852, 3132, 214328, 150760, 41472, 128863,
    79451, 10202, 194213, 101971, 214450, 26770, 79807, 109938, 164819, 95004, 167953, 154745,
    106256, 205392, 184299, 65732, 194269, 211085, 119984, 181731, 92884, 87486, 112095, 92734,
    12105, 122526, 154783, 74460, 95163, 102281, 12319, 77597, 21724, 136495, 57029, 74532,
    156804, 214358, 127920, 90081, 189311, 93093, 21934, 114465, 37439, 109800, 214490, 102566,
    120116, 110203, 200996, 156891, 164640, 80245, 194798, 66144, 93173, 119788, 2954, 12820,
    125903, 77798, 215529, 215765, 122823, 115014, 215782, 151166, 59023, 214796, 211104, 150821,
    177724, 215797, 173664, 215809, 214946, 77970, 32126, 14302, 204312, 87867, 33419, 155782,
    214514, 137654, 214541, 214547, 142279, 5193, 201863, 215833, 39185, 215842, 158327, 214985,
    195260, 167130, 215867, 214628, 215884, 155169, 215901, 162613, 52106, 61957, 215913, 215927,
    147946, 134193, 147955, 214707, 52845, 214755, 17463, 203266, 53437, 182800, 40637, 151593,
    215941]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [18356, 47266, 35455, 24167, 18511, 215957, 84623, 69055, 85513, 24509, 180228, 18985, 106066,
    7919, 100450, 200216, 64079, 135276, 41393, 43906, 139954, 135043, 132574, 64967, 131662,
    77263, 56962, 72247, 145828, 214370, 69549, 1958, 92566, 106314, 135236, 1013, 8723, 214302,
    54505, 64531, 47597, 205999, 76225, 65520, 142494, 74427, 188804, 56035, 109528, 83996, 4081,
    101769, 10351, 21904, 3710, 3721, 136135, 99155, 99881, 112375, 87746, 215981, 75587, 115629,
    215988, 216003, 216028, 45375]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [33855, 14, 26136, 70629, 71517, 35480, 23925, 24194, 106066, 132862, 216041, 78361, 1982,
    24555, 47597, 215093, 18948, 43679, 63981, 1958, 106314, 24232, 206419, 27594, 101328, 214899,
    49839, 87601, 188804, 41710, 101769, 215159, 206823, 142683, 3691, 136135, 69945, 215668,
    184591, 35713, 215200, 215289, 158218, 216003, 120225, 216052, 215452]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [35455, 23925, 18511, 215957, 70629, 35480, 84623, 24509, 69055, 78361, 216041, 24194, 1982,
    106066, 132862, 85513, 46487, 7919, 205999, 12855, 210513, 64079, 1013, 19391, 47597, 135043,
    105926, 132574, 216079, 77263, 189292, 69945, 184591, 209972, 69549, 105895, 63981, 1958,
    92566, 106314, 30534, 43906, 64531, 19290, 79656, 76225, 65520, 142486, 214899, 49839, 188804,
    109907, 56035, 189417, 101491, 48844, 4081, 101769, 211043, 3691, 101822, 3721, 215668,
    112375, 87746, 214916, 215200, 215981, 166901, 115629, 215289, 158218, 215988, 216003, 216095,
    120225, 215452, 40574, 216028, 45375]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [26136, 47266, 70629, 204500, 18511, 24167, 71517, 85513, 24509, 69055, 35480, 84623, 24194,
    1982, 106066, 132862, 109870, 24555, 48014, 41393, 43906, 135043, 144110, 47897, 77263, 50010,
    58180, 145828, 18948, 43679, 63981, 106314, 135236, 47597, 206427, 64967, 79656, 2120, 65520,
    142486, 214899, 188804, 190582, 83996, 122109, 57848, 11301, 101769, 95269, 211043, 142683,
    149537, 136135, 3734, 95335, 87746, 35713, 215200, 175084, 166824, 60047, 215289, 158218,
    216052, 104775, 215452, 105272]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [63826, 42364, 47266, 47245, 23862, 68830, 7370, 134853, 27242, 43131, 414, 259, 204500, 18849,
    63951, 71517, 7408, 30266, 181436, 63981, 18948, 42815, 29646, 70670, 35480, 108069, 204520,
    21227, 200148, 47717, 47897, 19458, 200120, 36286, 206484, 204413, 54485, 88769, 200216,
    200257, 54270, 71841, 73750, 69591, 27305, 42441, 71595, 206472, 151041, 64698, 31378, 88794,
    47597, 18985, 74084, 111932, 24663, 54149, 206427, 35615, 64967, 107783, 503, 8103, 88904,
    48862, 135236, 24220, 48014, 100105, 1322, 144891, 79083, 150407, 204544, 7649, 77071, 19522,
    24966, 36142, 8956, 84960, 43986, 36403, 19341, 41587, 135280, 109870, 24559, 206395, 28076,
    10846, 156759, 65356, 43844, 71661, 46925, 24232, 8201, 151064, 55879, 1586, 163751, 113986,
    204598, 204708, 141961, 106255, 69409, 106256, 206644, 49321, 80336, 92884, 57873, 93908,
    4124, 200854, 216110, 182597, 67149, 87414, 8225, 135336, 211021, 166362, 216115, 216138,
    36644, 27779, 48507, 86059, 200554, 49892, 36941, 113853, 46616, 214439, 206725, 156937,
    37039, 206742, 69781, 50010, 10289, 194269, 188818, 152284, 181731, 145153, 216152, 50649,
    204575, 89919, 122526, 120018, 50660, 167985, 205420, 12945, 12168, 50269, 206992, 33324,
    99040, 173488, 96822, 166038, 89452, 215194, 80531, 121026, 156994, 72073, 37416, 136135,
    150463, 214494, 46171, 99881, 110201, 50900, 126111, 2954, 31971, 106523, 1290, 88916, 216168,
    1544, 175507, 180521, 55129, 55432, 206552, 21272, 140516, 26742, 1676, 206854, 174880, 10115,
    56092, 205363, 119131, 77515, 194213, 197533, 106681, 216181, 182876, 154745, 80632, 200619,
    155627, 154755, 204579, 71196, 206790, 99797, 200750, 125883, 200768, 13020, 89357, 207023,
    216199, 77597, 11301, 101769, 10351, 129372, 120994, 72589, 99092, 3601, 4179, 94450, 106967,
    145828, 99159, 109830, 110882, 3870, 65362, 133866, 210080, 207092, 129521, 190931, 207215,
    151174, 194490, 90811, 175084, 90840, 205462, 94219, 201437, 204804, 201452, 215569, 216210,
    123139, 204858, 205519, 32126, 216234, 214514, 130072, 97885, 88623, 210187, 115831, 207932,
    185465, 118707, 204912, 173281, 205531, 215302, 207978, 210249, 205555, 103454, 216251,
    208352, 216267, 32228, 78647, 202296, 103935, 215362, 202327, 202385, 52024, 61625, 214642,
    215015, 216272, 214656, 202571, 141425, 61983, 215606, 202721, 199438, 210794, 147974, 215616,
    104775, 174362, 112724, 126827, 148183, 138994, 202995, 179351, 76039, 109340, 125211, 17057,
    216300, 167678, 62829, 216309, 53157, 203225, 205607, 214755, 216334, 214769, 99616, 216346,
    209349, 172453, 198119, 53377, 159424, 83364, 150883, 43470, 216363, 209451, 117941, 216382,
    83584, 18241, 53717, 203613]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [47227, 74, 7326, 23904, 43576, 78304, 26201, 85513, 105913, 100575, 85591, 18754, 24509, 74040,
    18511, 149138, 168, 203654, 100444, 47348, 85781, 68884, 64174, 142159, 71712, 64003, 128515,
    205654, 19476, 19501, 150375, 132862, 65027, 69158, 189697, 43906, 113549, 43758, 203728,
    107658, 113602, 8302, 180255, 151728, 106124, 26721, 88893, 125831, 8723, 54510, 134962,
    88815, 205277, 203834, 33207, 84986, 8353, 55455, 20385, 66307, 49020, 48658, 48750, 37074,
    133771, 29903, 44438, 11217, 2590, 98988, 136478, 152383, 22243, 77798, 21197, 54957, 30534,
    34130, 24395, 43947, 163703, 54317, 55870, 133944, 182524, 34439, 192796, 200504, 74427,
    70939, 149378, 214328, 189433, 119735, 83996, 200605, 9306, 85251, 86233, 200634, 65932,
    89983, 168602, 21791, 136495, 122189, 74532, 59023, 59285, 216398, 150821, 128270, 183220,
    204312, 142029, 146794, 216404, 38975, 214603, 5389, 214628, 194573, 205003, 216420, 15937,
    202503, 216445, 150129, 125239, 29476, 205318, 105272, 216455, 203305, 91892, 42333]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [14, 78304, 26136, 134351, 42391, 29704, 100575, 31155, 70629, 35931, 203646, 26201, 85609, 143,
    85587, 134868, 168, 100431, 47429, 128515, 171861, 54011, 206374, 36150, 31442, 78422, 45804,
    132862, 92544, 210846, 210861, 199267, 154, 210515, 68884, 64003, 74040, 65410, 83945, 71713,
    71626, 113549, 125750, 135100, 12147, 77767, 94118, 27682, 8461, 64921, 163703, 64571, 131854,
    69342, 206714, 205426, 44436, 209916, 122155, 121052, 211043, 1278, 54698, 8436, 142145,
    71783, 66235, 182524, 210643, 48658, 205392, 211085, 95047, 215497, 89946, 92967, 2544, 2590,
    140268, 38002, 215182, 89541, 206823, 114465, 3734, 106996, 95335, 95348, 102566, 127946,
    94988, 207105, 59023, 207285, 216398, 205481, 87867, 100018, 172242, 38921, 207958, 119226,
    208371, 126243, 215383, 155169, 208604, 147955, 167552]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [74, 7326, 26136, 78304, 47337, 85513, 31155, 47429, 31196, 105913, 26201, 100429, 27229, 120,
    100575, 35931, 18511, 203646, 64377, 105868, 210838, 74040, 8163, 142159, 92544, 71713, 94118,
    128515, 47348, 206374, 88336, 68880, 54386, 43906, 24577, 210861, 150375, 113602, 132862,
    64174, 26555, 64921, 113158, 88815, 206361, 45804, 737, 88514, 200343, 189697, 54957, 151728,
    106124, 513, 134962, 105998, 214281, 8302, 171440, 88893, 70970, 99728, 43947, 100228, 135043,
    64571, 160619, 55870, 84686, 48529, 189433, 108558, 206614, 83996, 48750, 184299, 44436,
    165154, 211043, 95348, 80245, 77798, 1278, 34042, 43961, 84986, 8436, 87198, 7705, 71783,
    135100, 24271, 66235, 2071, 182524, 34439, 77263, 74427, 149378, 214328, 200718, 214450,
    44189, 9306, 9838, 211085, 215497, 95163, 122155, 20842, 37799, 21791, 215182, 74532, 214358,
    206823, 31709, 3734, 95335, 156891, 22243, 115014, 151166, 145881, 59023, 214796, 214934,
    150821, 205481, 166824, 204312, 155782, 137654, 172242, 146794, 215234, 207958, 216473,
    214628, 193023, 208417, 215395, 211808, 214678, 107387, 147946, 147955, 215452, 197117,
    205318, 105272, 17463, 53437, 83393, 203305, 40637, 209722, 42333]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [26136, 23904, 18552, 85513, 43580, 42391, 139767, 18511, 204529, 100444, 85609, 63905, 149138,
    85591, 53822, 64174, 68884, 18754, 64003, 142159, 143, 168, 63992, 176228, 92544, 29648,
    203654, 71712, 135184, 19476, 19501, 206361, 132862, 19682, 71573, 206374, 71690, 139954,
    160619, 88068, 189697, 54011, 83945, 71740, 107658, 45804, 65027, 48658, 154, 100575, 64399,
    151728, 64411, 113549, 199267, 113158, 12147, 27350, 34042, 54510, 100228, 85686, 125750,
    54317, 88815, 64571, 26590, 206614, 48750, 106446, 205426, 44436, 209916, 2590, 122189,
    102605, 80245, 1278, 27682, 54957, 24627, 88893, 33520, 163703, 46516, 98780, 131854, 133944,
    206987, 34439, 200504, 74427, 70939, 101463, 49860, 119735, 108558, 3237, 206714, 83996,
    200605, 20093, 206772, 49273, 37074, 205392, 201038, 86233, 50199, 89947, 98988, 38002,
    127796, 74532, 89541, 129430, 121052, 3734, 57258, 95335, 95348, 207068, 127946, 57582,
    216481, 90669, 93359, 150821, 172972, 204832, 137279, 205481, 201815, 87867, 142029, 133914,
    216404, 38921, 153070, 208371, 208417, 126243, 205003, 15937, 202503, 61882, 147946, 216503,
    62505, 171124, 150129, 29476, 63027, 216513, 203305, 209722, 53622, 42333, 192560]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [181184, 63826, 78333, 32780, 105814, 27215, 7370, 53792, 84623, 18785, 64039, 29670, 53822,
    143, 176228, 188555, 100444, 100512, 43624, 200065, 78791, 149138, 24073, 45769, 18849, 30817,
    181450, 203654, 204512, 29646, 204529, 18808, 64227, 320, 85587, 64086, 85609, 35993, 43639,
    139982, 216528, 140029, 100823, 200148, 206247, 43734, 154513, 142379, 210557, 7771, 85686,
    107658, 144903, 64718, 24627, 48195, 33520, 87347, 100788, 134830, 100228, 160596, 113549,
    92447, 190261, 200271, 200229, 36456, 46819, 54528, 211870, 43868, 200343, 19501, 163703,
    212163, 199267, 28072, 64669, 19106, 121922, 200288, 209811, 108267, 27864, 19671, 106303,
    19244, 209800, 200367, 64523, 108216, 189829, 8203, 44097, 21227, 8612, 206330, 85148, 131779,
    89151, 100105, 1278, 133204, 29727, 71794, 54389, 46925, 34042, 8965, 43986, 33311, 27682,
    107783, 214304, 65437, 204413, 88573, 131434, 89167, 101594, 165455, 110947, 28322, 55360,
    180521, 44059, 69682, 210607, 45826, 133180, 55481, 216557, 101328, 206688, 119735, 101025,
    9213, 140214, 96224, 20604, 36742, 198242, 183013, 56740, 216561, 140685, 109953, 89919,
    216579, 38002, 102346, 25526, 216592, 72337, 19864, 184173, 199401, 212530, 142782, 86040,
    127077, 211245, 28357, 135772, 55960, 216618, 206571, 70939, 171469, 204660, 198318, 56061,
    28118, 48610, 56101, 108558, 161982, 212176, 206714, 161570, 142563, 113853, 55706, 140628,
    27982, 206601, 216634, 20579, 26770, 29866, 216181, 114049, 49273, 180580, 21580, 200726,
    95016, 199584, 11097, 120018, 29903, 57893, 92951, 210662, 212611, 216642, 212226, 71230,
    30636, 12224, 37240, 207021, 3402, 96822, 109736, 181630, 20830, 50443, 200843, 136508,
    161823, 114792, 114804, 50858, 10413, 10431, 37439, 149537, 57258, 69987, 44693, 80171, 11537,
    109821, 206845, 11597, 145498, 216661, 33239, 206979, 24729, 206666, 136364, 216678, 77349,
    1691, 1697, 142494, 48460, 87601, 136369, 200687, 20449, 101463, 71054, 9560, 131914, 145081,
    199840, 9598, 214425, 33695, 206725, 141944, 56240, 107847, 92840, 119289, 201038, 212444,
    49436, 85251, 122457, 102054, 89295, 216699, 211916, 177292, 206274, 12147, 203846, 37708,
    161612, 154670, 156956, 28651, 3353, 58631, 102288, 77617, 10351, 136804, 72589, 126026,
    114819, 46961, 129430, 136566, 128553, 46134, 142861, 216708, 108355, 128165, 72240, 126511,
    149520, 95284, 57229, 66848, 216733, 10490, 36790, 102906, 216743, 71266, 133723, 177231,
    44298, 25610, 75268, 216762, 135458, 57680, 127562, 216777, 44153, 209885, 84767, 21536,
    200752, 50199, 102778, 31652, 166118, 11190, 112269, 90030, 74532, 142657, 66798, 24836,
    206904, 133311, 12602, 85283, 12657, 44779, 216794, 216807, 216816, 28941, 67185, 216837,
    216861, 212035, 216874, 201120, 114996, 216887, 207172, 170222, 216897, 216914, 59002, 216935,
    146025, 216958, 207269, 216969, 59184, 44872, 216991, 97318, 93359, 80914, 201259, 217000,
    90794, 38318, 13517, 207285, 150792, 217023, 128240, 217038, 90906, 137088, 13700, 13728,
    192923, 184933, 204804, 212933, 143048, 215809, 217044, 217070, 217079, 38499, 123211, 162422,
    212966, 75569, 77958, 214946, 197801, 205519, 157657, 38547, 201663, 81020, 210118, 217093,
    217110, 123379, 217132, 201684, 217149, 59776, 172549, 59825, 162487, 217163, 217168, 103036,
    81403, 189460, 212208, 75660, 217184, 60254, 130170, 78061, 146672, 201931, 217200, 217217,
    205720, 217234, 149962, 207891, 51188, 158022, 60468, 167025, 155095, 217250, 217279]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [115858, 217288, 115885, 118707, 217298, 5324, 153056, 217321, 217336, 217344, 217374, 217383,
    25863, 103397, 205555, 170932, 217393, 60713, 39152, 214842, 61104, 103644, 29149, 156025,
    141269, 173946, 217413, 217428, 15272, 208289, 210771, 61243, 217455, 202250, 217461, 110429,
    217477, 15415, 67882, 202364, 217503, 15673, 217518, 217523, 217550, 217567, 16085, 217570,
    39879, 217589, 217604, 217620, 217647, 217654, 208818, 217671, 6818, 205065, 39985, 217689,
    111559, 147885, 217703, 104679, 216048, 217726, 104738, 217729, 23262, 217750, 217773, 217787,
    16701, 217802, 212108, 127728, 217810, 212144, 104923, 62274, 138722, 217833, 42080, 217845,
    40301, 186637, 62419, 202965, 217863, 117445, 153837, 95587, 217873, 203023, 171124, 205739,
    82987, 148223, 153915, 217889, 117553, 217904, 150129, 163011, 150155, 167678, 217933, 62829,
    209245, 86957, 30212, 217948, 217952, 190123, 179530, 200047, 197125, 139042, 96061, 217972,
    110770, 174648, 217988, 218010, 218026, 125370, 159438, 218039, 150212, 42757, 218051, 105405,
    125445, 42207, 218077, 148736, 218085, 218111, 113308, 218118, 218136, 159519, 218149, 214125,
    205641, 218161, 163448, 139231, 218185, 176029, 218198, 139374, 203433, 144829, 118070, 26108,
    218208, 218228, 218251, 171368, 163583, 98503, 99691, 218265]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7334, 27192, 47266, 23904, 107644, 68786, 47245, 24939, 74837, 33519, 42391, 47389, 41262,
    83666, 71517, 18552, 259, 71530, 53909, 41275, 78750, 18621, 134886, 18948, 204500, 69546,
    53876, 63992, 139734, 78732, 118302, 205330, 134947, 83695, 27242, 47438, 43087, 63900, 18519,
    78762, 48216, 43576, 24395, 942, 71740, 88831, 121538, 100575, 200099, 183701, 35625, 26257,
    7725, 139998, 180417, 48261, 7819, 120547, 111632, 69002, 197428, 26299, 149220, 150347,
    218280, 65027, 19682, 19522, 87414, 54818, 43971, 8123, 125750, 24663, 19476, 71661, 7671,
    43966, 183292, 24559, 19540, 176159, 181113, 47566, 473, 54610, 36300, 31617, 161452, 48862,
    36142, 1215, 20266, 48087, 198872, 19073, 92629, 107797, 74956, 144949, 170, 1080, 24220,
    26274, 34050, 24560, 48034, 64531, 88091, 70921, 140013, 71838, 47897, 211215, 211226, 218290,
    1586, 149349, 134436, 128143, 83996, 113229, 66458, 206758, 161597, 57764, 102021, 216198,
    31721, 65326, 218308, 7649, 106123, 27544, 956, 203768, 26590, 210892, 200432, 218320, 181563,
    132990, 46602, 10723, 183393, 26620, 163886, 206056, 79269, 142576, 87621, 48750, 44188,
    65277, 144449, 89238, 109974, 50608, 56842, 154609, 145311, 98922, 94174, 149473, 200750,
    177296, 173176, 194288, 122285, 3467, 210616, 12371, 57029, 142832, 200852, 89541, 21875,
    136524, 218338, 114461, 145828, 129060, 172914, 11491, 90231, 195781, 57394, 71291, 90309,
    24644, 1322, 69651, 96132, 20316, 200389, 199294, 119356, 189394, 10025, 49003, 218354, 57747,
    119082, 48630, 164618, 200563, 204697, 172064, 200719, 49211, 112208, 112941, 69409, 162015,
    69855, 96660, 106768, 73694, 30454, 57848, 152018, 50660, 98972, 86233, 56399, 2590, 165487,
    200651, 198924, 72523, 58004, 218373, 89521, 10379, 3573, 218393, 110877, 218413, 58124,
    101792, 58158, 2754, 156994, 20157, 169869, 2881, 195750, 37892, 136640, 58373, 86520, 218417,
    121741, 218444, 161924, 97052, 155405, 140857, 134061, 201178, 33801, 218456, 218468, 90653,
    210719, 59209, 195057, 218485, 90840, 173661, 218510, 177886, 218519, 201592, 201606, 206108,
    162447, 218528, 218548, 81117, 97712, 201717, 204491, 137478, 206137, 157748, 81157, 91201,
    218575, 81372, 218587, 218606, 25800, 212302, 218613, 155933, 60261, 218633, 218652, 202142,
    218669, 207992, 218672, 218696, 204977, 210737, 202203, 15290, 218719, 218731, 116374, 61339,
    218750, 202344, 15632, 134166, 194333, 202406, 116729, 204061, 104520, 162923, 218756, 218783,
    218797, 105206, 112751, 125211, 203097, 197059, 53157, 218810, 17276, 192368, 150883, 218831,
    218845, 218854, 209388, 203362, 17670, 203394, 23606, 163459, 190159, 203472, 92198]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [29, 63801, 18328, 23862, 132557, 7324, 43563, 180208, 35960, 29648, 64028, 29953, 43590,
    139778, 127, 142107, 18637, 42364, 983, 84960, 109876, 110836, 118351, 206045, 194409, 10503,
    44729, 44745, 69568, 25025, 180336, 1110, 1027, 79221, 43947, 43906, 31445, 43821, 195473,
    71886, 218878, 204454, 46935, 92654, 106758, 144493, 200972, 173465, 129790, 218883, 201545,
    95535, 185140, 144692, 124820, 218905, 91978, 76984]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [68762, 35862, 64382, 85527, 64212, 18644, 180227, 18830, 172738, 18722, 30287, 139767, 42364,
    78826, 96005, 210860, 83731, 28318, 54799, 118279, 25025, 78672, 100488, 69568, 24313, 7755,
    77017, 70873, 84960, 113562, 42441, 211194, 46566, 33609, 64967, 54957, 128056, 106345, 19733,
    71595, 151667, 19455, 218915, 118384, 206539, 65153, 122211, 10115, 19971, 101040, 195608,
    102271, 3594, 10503, 125775, 983, 68988, 131452, 48324, 26712, 27305, 8956, 64775, 8458,
    36403, 19149, 25109, 135695, 119370, 1786, 49892, 1921, 203755, 69381, 154755, 122479, 200811,
    209852, 57954, 49707, 150780, 44628, 2698, 37872, 112117, 190312, 211932, 90182, 90218,
    140822, 136671, 218938, 71303, 100171, 162192, 70200, 212885, 91022, 218948, 129790, 14092,
    67625, 210249, 116412, 158631, 15794, 162673, 218974, 218983, 205183]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [63801, 23862, 7324, 68830, 180208, 18637, 85527, 118279, 29648, 30287, 35960, 43590, 106523,
    25025, 139778, 8458, 24313, 203727, 70873, 64967, 135236, 885, 1290, 109876, 8225, 200191,
    211194, 110836, 206045, 42364, 193269, 41587, 69568, 84960, 1027, 100885, 46566, 118384,
    71886, 2281, 218878, 200554, 10115, 69803, 69381, 106758, 194409, 122246, 200870, 10503,
    44705, 140404, 131799, 132809, 43821, 26742, 1786, 9677, 92654, 165459, 154755, 200811,
    145801, 209852, 50363, 144493, 211932, 218994, 201545, 14092, 207613, 95535, 67625, 201919,
    158631, 144692, 206189, 204149, 206226, 218905, 91978, 205183, 154339]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [29, 18328, 68762, 132557, 7324, 64382, 64212, 180227, 139767, 29648, 43563, 118279, 24313,
    79088, 43590, 18754, 28318, 74967, 193269, 25025, 88786, 211194, 46566, 33609, 43679, 41587,
    135236, 128056, 79221, 151667, 218915, 79260, 3594, 57280, 10501, 44729, 140404, 48324,
    106345, 1027, 109876, 19733, 71712, 132809, 42441, 43821, 19149, 114137, 206045, 206539,
    65153, 135695, 175870, 1786, 56653, 75349, 49707, 150780, 44628, 2698, 172906, 21898, 211932,
    90182, 144499, 218938, 41835, 218948, 129790, 14092, 178063, 39126, 14976, 15304, 116412,
    218974, 218983, 76984]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 23862, 26138, 68786, 134874, 42391, 43563, 134351, 95962, 63900, 259, 77043, 105831, 29616,
    118279, 41275, 27421, 139767, 204500, 168, 125773, 24517, 68860, 96005, 63905, 85133, 43679,
    205330, 78826, 150240, 83731, 85576, 64382, 210860, 88769, 142337, 534, 64254, 125750, 100575,
    27242, 71595, 172738, 211194, 100705, 26299, 30287, 64220, 64897, 100535, 134886, 210867,
    42441, 77000, 109493, 46566, 77017, 135184, 77086, 69314, 24004, 68940, 24612, 93797, 121538,
    27594, 219021, 71783, 205388, 70865, 1198, 64775, 113710, 195468, 171861, 54894, 8980, 1007,
    71816, 211896, 25025, 24394, 121884, 69125, 206552, 131452, 36142, 54953, 26712, 19375, 54818,
    128056, 8458, 27838, 181113, 64633, 206472, 211872, 210900, 211226, 98780, 206501, 211354,
    65153, 211537, 108289, 101044, 89257, 12276, 121017, 66941, 86533, 68990, 182419, 19540,
    48216, 8029, 19164, 36363, 36403, 24586, 28318, 210892, 88935, 144304, 206539, 42524, 211420,
    113972, 55177, 101091, 135698, 69722, 118436, 34295, 108530, 111676, 48628, 212579, 79452,
    211977, 80337, 122479, 77372, 96767, 89335, 58054, 127796, 108329, 86437, 89541, 211932,
    10501, 211949, 69568, 1080, 25001, 135236, 27305, 24555, 106123, 206399, 24232, 106326, 1290,
    219027, 211215, 159895, 181563, 65079, 25109, 135657, 77456, 132990, 206676, 101451, 198967,
    206591, 120862, 218358, 49892, 119955, 9134, 31847, 79778, 154755, 219054, 205785, 198329,
    145311, 109408, 92926, 169809, 168587, 80358, 86232, 56399, 154790, 131990, 102829, 209852,
    110060, 173488, 102271, 215159, 49699, 176935, 173517, 44628, 37304, 38017, 21898, 212207,
    132697, 46154, 131696, 133278, 90182, 44658, 219056, 102416, 122380, 77696, 12514, 86472,
    31962, 140822, 136640, 212271, 43298, 218444, 161924, 136208, 219082, 67038, 207105, 134061,
    90653, 162186, 195057, 218485, 219091, 146228, 91022, 129790, 177890, 205492, 77944, 13951,
    14092, 207584, 141063, 197813, 149877, 219117, 38686, 137520, 67625, 219123, 212272, 67663,
    130142, 155933, 190218, 207845, 60373, 88623, 152963, 112449, 219151, 185511, 219163, 218696,
    39126, 211320, 61207, 120288, 215883, 219172, 52200, 67978, 208545, 169037, 219195, 82678,
    6774, 219208, 151303, 198683, 219218, 208951, 208981, 219235, 155261, 219261, 133653]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [107644, 47245, 42364, 69546, 134947, 78732, 118302, 180227, 64174, 78672, 139734, 71530, 92544,
    142137, 69002, 78750, 18830, 71745, 111895, 48862, 198864, 183701, 36300, 78762, 8956, 48261,
    68971, 54610, 54799, 71661, 48127, 20266, 54485, 885, 113192, 156632, 149349, 122211, 48445,
    206056, 101485, 200937, 195608, 142576, 89238, 152235, 58607, 216198, 24096, 18722, 7649,
    24220, 26274, 27544, 176159, 109131, 64531, 200432, 161452, 46602, 119370, 2281, 48952, 79269,
    19971, 219266, 30031, 131617, 219285, 99003, 219297, 201059, 156994, 2881, 172914, 37480,
    71260, 11491, 37892, 218308, 218417, 41835, 151525, 219314, 219330, 210719, 170347, 219354,
    162447, 204491, 157748, 25800, 219367, 219389, 22830, 204977, 202344, 218783]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [33853, 76162, 210828, 42364, 68830, 46797, 30264, 53882, 53842, 225, 180227, 18488, 71530,
    118302, 92544, 78777, 78750, 36043, 68971, 737, 74077, 21197, 54011, 54799, 79280, 88030,
    8592, 83945, 48071, 73586, 176281, 94326, 206435, 77241, 2281, 209900, 131617, 152109, 102247,
    210937, 219394, 219367, 204977, 126210, 219415, 202344, 124372, 134721, 179206, 110575]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [210828, 68830, 47245, 42364, 46797, 134853, 18488, 134947, 30266, 118302, 78732, 88030, 225,
    64174, 92544, 106523, 100608, 19055, 21197, 48862, 109877, 27460, 199550, 31378, 8592, 54011,
    83945, 106154, 36300, 85711, 71661, 885, 8956, 88916, 73586, 8225, 27722, 54799, 182524,
    166344, 200937, 89323, 102247, 7649, 24220, 48071, 94326, 206435, 19902, 2281, 65203, 151976,
    209900, 102805, 152109, 197677, 12453, 156994, 71260, 218308, 12682, 210719, 207415, 219439,
    204491, 130155, 81468, 81564, 121138, 173281, 126210, 104454, 193098]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [33853, 76162, 42364, 7427, 111623, 107644, 225, 53882, 100488, 180227, 78672, 71530, 18519,
    78762, 36043, 18722, 118302, 189030, 78750, 71661, 48127, 48324, 100639, 54799, 79260, 79280,
    142576, 88030, 48071, 73586, 94326, 64531, 131534, 189395, 36664, 48445, 65555, 19971, 1917,
    10903, 129169, 131617, 89982, 73822, 102247, 216198, 132678, 3542, 58315, 81564, 219389,
    204977, 126210, 202344, 134721, 218783, 124985]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30240, 68830, 23904, 23862, 47245, 42364, 35880, 42391, 71517, 96005, 68860, 204500, 259,
    134947, 63992, 27242, 168, 205330, 64174, 83731, 100575, 142337, 78732, 43580, 78826, 139767,
    30287, 940, 88831, 94647, 64967, 205388, 200099, 94620, 46566, 7671, 19375, 206374, 534,
    69002, 206336, 8980, 54799, 132949, 106523, 42441, 71595, 27594, 65027, 19476, 92544, 71745,
    111895, 18985, 200254, 125750, 24663, 211194, 70873, 219453, 47897, 885, 7945, 109461, 48862,
    183292, 24220, 20266, 87414, 8123, 8225, 24313, 93797, 69125, 26590, 41587, 71661, 19522,
    36142, 8956, 84960, 19540, 88916, 64633, 210639, 7649, 1164, 64882, 25001, 54957, 54610, 2281,
    219456, 90231, 1007, 27350, 77071, 1290, 109131, 211226, 206501, 55129, 98752, 149349, 172541,
    37039, 206630, 69815, 50010, 80632, 219483, 56842, 30454, 89947, 205426, 154790, 106903,
    169717, 106939, 145828, 99194, 135236, 1322, 211215, 135402, 20328, 9348, 21272, 20385, 26742,
    69716, 206591, 1786, 10115, 200937, 211977, 195608, 172064, 203755, 151810, 112941, 204708,
    49239, 69409, 206758, 89238, 154755, 109974, 58607, 49367, 145311, 200750, 120882, 86233,
    86251, 30031, 131617, 57926, 145805, 87200, 209852, 152109, 28666, 50363, 80105, 3467, 101769,
    106922, 173517, 89541, 38017, 206823, 90119, 112349, 2862, 2881, 219064, 65326, 10503, 37892,
    166412, 161924, 211949, 21057, 12682, 27305, 24232, 36403, 78442, 128882, 219499, 219512,
    1586, 216138, 156356, 128970, 55502, 36644, 169604, 10025, 132640, 198967, 34295, 218358,
    49892, 219522, 48628, 74202, 49211, 212407, 106255, 154745, 200619, 106446, 69847, 122479,
    33070, 50660, 98972, 149617, 110971, 50297, 33324, 13031, 114404, 219297, 210006, 140704,
    57029, 200854, 86437, 160701, 2754, 31708, 46154, 156994, 99774, 169869, 200870, 102416,
    30991, 71260, 86472, 96949, 58373, 218308, 207105, 199645, 58961, 100171, 90653, 210719,
    162186, 219354, 170375, 219541, 191137, 97398, 90840, 146228, 91022, 204832, 204858, 205481,
    205492, 201487, 219560, 14092, 218528, 137478, 14163, 67625, 81372, 218587, 219582, 60261,
    121146, 51157, 88623, 172267, 173281, 219389, 202079, 210249, 22830, 207992, 210737, 14976,
    51631, 153123, 211320, 208277, 121756, 219584, 67897, 124389, 52024, 186187, 134174, 205003,
    162673, 205573, 219208, 61983, 208833, 117136, 205588, 104775, 219609, 208951, 219625, 208981,
    209023, 202826, 16813, 133653, 205100, 219646, 125166, 105206, 179351, 125211, 29476, 53157,
    203157, 117706, 203225, 154238, 17357, 99616, 209349, 205154, 43470, 218831, 218845, 205625,
    219648, 205183, 209451, 107556, 205199, 68558, 203380, 203423, 17705, 144233, 139378, 154339,
    18030, 187314]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [63801, 27192, 107644, 47266, 70666, 68786, 118279, 83666, 78750, 18948, 200053, 29648, 83695,
    134886, 18552, 180208, 30266, 53876, 41323, 139734, 18519, 41279, 181436, 24395, 48216, 30365,
    183796, 151620, 98707, 64698, 183701, 135184, 151041, 149220, 43087, 48261, 181493, 47566,
    64351, 110836, 36300, 74956, 18637, 19682, 43966, 71573, 176159, 43971, 180417, 100885,
    135141, 54317, 128143, 102021, 173176, 1080, 200191, 56541, 71886, 210581, 134436, 200554,
    83996, 194409, 57764, 154609, 98922, 73694, 71212, 177296, 42617, 44705, 86520, 155405, 1215,
    24559, 24560, 24644, 198864, 71712, 100608, 88815, 210892, 154607, 132990, 46602, 189394,
    20416, 197611, 79269, 119082, 204697, 142576, 200585, 48750, 44095, 65277, 188818, 94174,
    57848, 195624, 218413, 144493, 114461, 20157, 195750, 58751, 195057, 218510, 99436, 218519,
    157631, 219673, 162447, 95535, 130137, 201919, 51347, 204912, 199690, 73946, 103974, 202344,
    202406, 116729, 204061, 218783, 202995, 62692, 17276, 203190, 218854, 219689, 205215, 203394,
    203455]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 68786, 26138, 134868, 134853, 95962, 18948, 85133, 29616, 105831, 63900, 118279, 45451,
    46797, 200049, 134351, 30266, 125773, 64382, 183796, 71783, 83945, 88769, 77000, 109493,
    100705, 71838, 135184, 31378, 64220, 210867, 27460, 63905, 77041, 41279, 134886, 30365,
    211888, 54011, 24394, 64351, 47597, 209780, 54894, 151976, 90256, 24004, 8592, 24586, 28318,
    100608, 77017, 98780, 166344, 111676, 49321, 154609, 209900, 12276, 102247, 58124, 131452,
    71816, 106326, 48216, 171861, 144304, 132990, 210581, 108289, 80337, 206866, 169776, 71212,
    168587, 56399, 99003, 102805, 173488, 58054, 127796, 49699, 194459, 136135, 122380, 3744,
    77696, 66008, 31962, 43298, 199620, 207215, 195057, 94219, 99436, 207415, 207584, 137520,
    130155, 60373, 152963, 218696, 126210, 219696, 208523, 208545, 219720, 208929, 62296]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [26138, 47266, 18511, 83666, 70670, 134853, 108069, 18552, 26227, 41323, 45451, 154, 180208,
    200053, 42412, 181436, 41279, 29648, 30365, 48216, 46797, 30266, 63951, 109446, 31378, 18754,
    53876, 24395, 132862, 98707, 64698, 64363, 135184, 151728, 125831, 88769, 71740, 139816,
    107797, 33542, 43087, 54011, 83945, 139954, 110836, 71838, 151041, 210581, 63905, 18948, 1069,
    19682, 100960, 64351, 27460, 85725, 151976, 43844, 26712, 100885, 200170, 47597, 108109,
    54317, 88815, 77017, 204544, 37005, 83996, 182876, 49321, 154623, 209902, 71212, 58737,
    200886, 57394, 131452, 8592, 24559, 176159, 200193, 131799, 100608, 76790, 98780, 131854,
    36492, 154607, 20416, 26620, 166344, 48551, 79269, 119082, 209999, 204608, 204697, 200585,
    48750, 44095, 194409, 212430, 181327, 164310, 80336, 49344, 188818, 73694, 168587, 201052,
    102247, 204637, 210616, 127796, 136135, 3734, 3744, 195750, 77696, 31962, 207035, 199620,
    142720, 32003, 205441, 219743, 90811, 94219, 173661, 218519, 204878, 201637, 207584, 203917,
    95535, 130137, 201919, 181956, 204912, 204977, 219755, 219765, 103974, 208523, 162697, 208929,
    62296, 124947, 202995, 203110, 203190, 203325, 125535, 203394, 209581, 219780, 203455, 17979]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [27192, 107644, 26138, 68786, 24939, 83666, 85133, 64382, 18830, 78750, 118279, 125773, 71530,
    69546, 18948, 29616, 18552, 63900, 47438, 118302, 64212, 134886, 25025, 48216, 31378, 24395,
    24004, 183796, 139734, 88769, 172738, 41275, 69568, 48261, 8458, 210867, 183701, 36300,
    135184, 181436, 106345, 28318, 54317, 85725, 64363, 71838, 19455, 118384, 35625, 43087, 19682,
    43966, 24559, 113562, 135141, 85625, 26299, 74956, 54818, 34050, 128056, 176159, 198864,
    200170, 7725, 77017, 107797, 210892, 161452, 189394, 26620, 19971, 37005, 83996, 48750,
    154609, 145312, 154636, 12276, 31962, 57394, 86520, 131452, 1080, 26712, 106123, 106326,
    48034, 181113, 171861, 54894, 31617, 144304, 25109, 132990, 46602, 206056, 79269, 204697,
    142576, 200719, 44188, 112208, 65277, 69381, 56399, 99003, 173488, 216198, 127796, 58124,
    37872, 114461, 112117, 190312, 129060, 122380, 195750, 77696, 136640, 155405, 70200, 195057,
    165598, 218485, 219802, 94219, 218948, 129790, 218519, 162447, 218548, 157748, 25800, 212302,
    112449, 218652, 218696, 204977, 61207, 219696, 120288, 202344, 208545, 219810, 218783, 16829,
    124947, 62692, 112751, 218854, 209388, 117930, 17670, 203394, 23606, 209581, 203455]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [29, 35862, 68762, 27192, 68786, 107644, 41248, 42391, 71530, 180227, 64382, 96005, 18621,
    204500, 170, 18519, 139767, 142337, 53882, 85133, 24096, 118302, 125773, 78750, 24004, 64212,
    63900, 100488, 85576, 118279, 47438, 225, 78762, 69546, 29616, 63992, 41275, 78672, 534,
    18722, 134947, 100639, 24939, 139734, 134886, 46566, 205388, 205330, 43679, 42441, 172738,
    150347, 26299, 48324, 48216, 7819, 166295, 218915, 77017, 180369, 33609, 19476, 121884,
    211194, 36300, 79088, 31555, 43563, 79221, 183701, 64428, 19455, 19149, 107797, 83708, 20266,
    151667, 71838, 171861, 26590, 183918, 43087, 19682, 43966, 25025, 43971, 198872, 113710,
    19733, 24313, 71661, 142137, 48862, 71816, 36142, 26712, 54822, 8458, 54510, 64531, 28318,
    131534, 161452, 164855, 211932, 219828, 86533, 1007, 7649, 64897, 27305, 24559, 19540, 69637,
    34050, 128056, 176159, 106345, 8743, 31171, 43210, 19164, 69651, 211215, 200432, 211226,
    88935, 65079, 156632, 206539, 134551, 25126, 42524, 79672, 55177, 211537, 122211, 79260,
    56653, 79269, 101044, 142576, 106680, 66458, 96767, 173176, 57954, 216198, 112988, 210616,
    3542, 173517, 58124, 21898, 21911, 218338, 112117, 190312, 47104, 2881, 172914, 57300, 218308,
    218444, 218938, 155405, 71303, 33295, 48127, 1080, 135236, 106123, 206399, 106326, 24560,
    8029, 181113, 1257, 36363, 36403, 96132, 31637, 25109, 55395, 135657, 219849, 65153, 77456,
    132990, 135695, 46602, 119370, 135698, 48445, 48952, 36545, 198967, 65577, 10115, 118436,
    108530, 27937, 49892, 48628, 66430, 113229, 85888, 112208, 20619, 182484, 106709, 122611,
    69817, 200619, 154636, 168587, 156783, 30031, 34594, 56399, 86084, 49525, 154790, 131617,
    95117, 209852, 200651, 198924, 189293, 49699, 150780, 176935, 2698, 99117, 37304, 58158,
    90110, 162094, 37872, 46154, 20157, 129060, 90182, 195651, 44658, 99159, 195750, 11491, 10501,
    66008, 37892, 200991, 57394, 90295, 136640, 71291, 97017, 86520, 218417, 219866, 161924,
    41835, 199346, 219330, 219883, 162192, 38184, 70200, 195057, 218485, 136947, 142997, 212885,
    211266, 129790, 177886, 218519, 177890, 219895, 14092, 207584, 162447, 197813, 218528, 123401,
    218548, 201717, 204491, 157748, 81157, 91201, 218575, 60462, 152963, 86760, 134663, 219919,
    219927, 219947, 218669, 218696, 39126, 204977, 219964, 218705, 104520, 199323, 218974, 219980,
    158825, 147895, 119658, 23273, 218783, 216023, 219995, 218845, 209388, 17670, 182827, 63324,
    23606]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [7334, 23904, 132557, 74837, 18552, 220011, 47389, 41293, 83666, 83681, 43590, 473, 24663,
    218280, 120480, 69002, 26257, 48261, 220022, 74967, 71740, 7725, 54732, 47897, 20316, 206056,
    75349, 142832, 200852, 31721, 127, 220036, 140404, 87414, 27544, 48087, 180417, 948, 100894,
    70921, 125750, 43821, 142167, 220054, 180545, 10723, 101485, 189030, 204697, 48750, 72523,
    57025, 89541, 58075, 136524, 172906, 156994, 169869, 65326, 44729, 195781, 220067, 220081,
    178063, 220111, 220113, 151586, 76984]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [33853, 12, 26138, 105831, 27242, 78826, 111623, 150240, 473, 30567, 135184, 36043, 68940,
    54953, 100535, 125750, 100575, 27421, 83731, 220036, 27544, 1290, 206472, 70865, 189030,
    212579, 31847, 1917, 1921, 110060, 173488, 72544, 121017, 132678, 89541, 220133, 131696,
    156994, 90248, 140822, 67038, 15011, 61207, 134721, 220113, 151303, 220157]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [26138, 23904, 105831, 259, 18552, 74837, 27242, 83666, 83695, 41293, 78826, 47389, 150240,
    68940, 473, 135184, 1164, 54953, 183292, 48261, 220022, 7725, 195468, 64967, 206056, 69409,
    102271, 200854, 100575, 27421, 83731, 87414, 27544, 125750, 70873, 47897, 94794, 211354,
    142167, 140580, 101485, 189030, 1921, 48750, 161423, 200634, 110060, 12276, 127796, 89541,
    21875, 2754, 156994, 93127, 77696, 195781, 140822, 67038, 219802, 91022, 219117, 210249,
    15011, 61207, 151303, 220157, 218854]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [111623, 132557, 18552, 220011, 105831, 78826, 47389, 83681, 41293, 36043, 30567, 150240, 68940,
    473, 135184, 83666, 24517, 218280, 43821, 96633, 77043, 26257, 94349, 48087, 7725, 125750,
    220168, 54732, 8769, 206056, 121019, 189310, 90248, 126063, 127, 85561, 83731, 220036, 140404,
    27544, 24644, 948, 48261, 47965, 211354, 142167, 220054, 180545, 140504, 189390, 183393,
    101485, 189030, 1917, 1921, 220190, 12276, 72544, 132678, 28748, 58075, 172906, 156994, 44729,
    195781, 136671, 67038, 220067, 196062, 178063, 61207, 220111, 134723, 220113, 220196, 151303,
    220157, 151586, 17625, 76984]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (0,4,4) (-2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (0,4,4) (-2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (0,4,4) (-2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (0,4,4) (-8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (0,4,4) (-4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (0,4,4) (-2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo5.R01.NegX
