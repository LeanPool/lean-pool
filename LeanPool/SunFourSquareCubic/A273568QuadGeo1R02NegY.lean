/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R02Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R02.NegY
/-- Packed bitset 0 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask0 : Nat := sunMask% [
  "2ffff201ff1b18ffdf1ffff1f1ff526aff3357ff15affffa04ff1c88ffbf34ff5f02ff9508ff114fff5fc2",
  "ff1054ffdff4fff464ffdc19ff931ff11911f11151f1f1f7f1531ff11133f33311f1f1bffb3b13f15731f1",
  "5fffffff9bfb99fffffff1ff11ffffff75f55575f5d50fff9f8ff01f4ff13f0ff8fffff05ffffaff0ff0ff",
  "0fff1f1fff9f0ff03ffff8dffff41f0ff81fffffff8fff1f4fffff7ff55f3ff19f11fffff1f0ff44f5fff2",
  "fffff3f2ff28f0ff0df0ff00ffff00f8ff10f2ff2ff0ff00f8ff1ff9ff0afffff2ffff44f4ff64f4ff20f1",
  "ffddffdf9ff99f99f99fddfdfffbfbff99ffbf99f99f99f9fff9f99f99f9bfb9f9df99f99fbffbbff9ff9f",
  "99ffdfddfddffdfddfb9f99f19fffb11f9fbf1f1f311f1fff1f1ff19f1f355f1ff33fffb31f9fb55fdf731",
  "f3ff35f1f351fdf331fff3f1fff355f5f777fff779f3f3fbfff3f9f119fff151f9f1f1f9f95ff9f111fbf9",
  "99fbf333fff959f9f117f9f15ff9f511fbf951fdff57f9ff1ffdf557fff555f9f19175ffd7ffffff75f555",
  "g12/7df55575f555fff55575fd5d75ff57fdfdff77f55f75fff575ffd7ffffff75f5f7f5f55775f5d7ffff",
  "fffbf119f3f111f3f1f1fffffffbf135fff319fff11ff3f91dfffffffbff5ffbfd99fbfb99ffff93f3ff11",
  "f7fd57fff777f3f3d100ffd241f05808f19000f0f8f9f8f848fc1101f01222f23200f818f8fa9ef6f67f00",
  "f0f100f81088ff9a82fff046f45fe4f45420f1f0g108/a3fff6f3f23ea3f336a3f2fff3f377fbf337f3f23",
  "6a3f236ffffffbbfbbeb3fa7feff2b7f3ff36efffbfa3ff36fff777fffffff3f3b601ff9201f81803f9102",
  "2faf2f1f8700ff811g12/00f938ffffff21f8ff11f9151ffa10ffffff80ff1044fc5774fcf420ff9000ff9",
  "211f91d2ff33a80f0f0f1f05448f013fff23210f010fffd19ffffff20f05f40f4f300fe34f0ff1288ff105",
  "4fef774f45628f19000ff9f01ff1f00ff3ff0ffffffff7f0fff1f81ff1f66ff7f11ff1f00ff1fa8ffdffff",
  "f1f00ff1f00ff1f80ff1f5cff5f64ff5fa8ff9ff3ff9ff1f818f3f110f1f0f0f1f050fbf233f1ff12fff01",
  "0f1f81ff9ff16fdf05ff1ff11f1f814f1ff16f1ff10f5fd57f5f4d4fff19f11ff9311f3f900f31048f2f0f",
  "1f25028f231ffffff00f21080fa1844f65620ffdf04f211ffffff31ff13c4ff5f4cfe5764f65c2ff3b084f",
  "f9205fff854f55c06f0f0f5f0504cf0518ff89815f9116ffe7e04f01627f27f24f01fffffff44fffa84ff9",
  "fffffff64f45524f1900fff920ff0fc2fff101ff1f1fff150fff0110ff2f00fff90fff8180ff0f6ffffff0",
  "ff0151ff9111fff13afff104ff4576ff4542ffff0f4ffd6fbf999f0f110f4f4f4f1f050f8f051f3f232f0f",
  "018f4f898f0f016g13/4fc54f4ff5ff0ff10f4ff7ff4f454f1f1b0"]

/-- Packed bitset 1 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask1 : Nat := sunMask% [
  "2ffff201ff1b10ff5f1ffff1f1ff522aff3317ff15affffa04ff1c88ffbf34ff5f02ff1500ff114fff5fc2",
  "ff1054ff5774fff464ffd411ff931ff11911f11111f1f1f7f1531ff11133f33311f1f13ffb3b13f15731f1",
  "5fffffff9bfb99fffffff1ff11ffffff75f55575f5d50fff9f0ff01f0ff13f0ff0fffff05ffffaff0ff0ff",
  "0fff1f1fff1f0ff03ffff8dffff41f0ff81fffffff8fff1f4fffff7ff55f3ff19f11fffff1f0ff44f5fff2",
  "fffff3f2ff28f0ff05f0ff00ffff00f8ff10f2ff2ff0ff00f0ff1ff9ff02fffff2ffff44f4ff64f4ff20f1",
  "ffddffdf9ff99f99f99fddfdfffbfbff99ffbf99f99f99f9fff9f99f99f9bfb9f9df99f99fbffbbff9ff9f",
  "99ffdfddfddffdfddfb9f99f11fff311f1fbf1f1f311f1fff1f1ff19f1f315f1ff33fff331f9fb55f5f731",
  "f3ff35f1f351fdf331fff3f1fff355f5f777fff771f3f3fbfff3f9f119fff151f9f1f1f9f15ff9f111fbf9",
  "99fbf333fff959f9f117f9f15ff9f511fbf951fdff57f9ff1ffdf557fff555f9f19175ffd7ffffff75f555",
  "g12/7df55575f555fff55575fd5d75ff57fdfdff77f55f75fff575ff57ffffff75f5f775f55775f5d7ffff",
  "fff3f119f3f111f3f1f1fffffffbf135fff311fff11ff3f91dfffffff3ff5ffbfd99fbfb99ffff13f3ff11",
  "f7f557f7f777f3f3d100ffd201f05800f11000f0f0f9f8f808f41101f01222f23200f818f8fa9ef6f67f00",
  "f0f100f81088ff9a82fff046f45764f45420f1f0g108/a3fff6f3f23ea3f336a3f2fff3f377bbf337b3f23",
  "6a3f236ffffffbbfbbeb3f27fa7f237f3ff36efffbfa3ff36fff777fffffff3f3b601ff9201f81803f9102",
  "2faf2f1f8700ff811g12/00f938ffffff21f8ff11f9151ffa10ffffff80ff1044fc5774fcf420ff9000ff9",
  "211f11d2ff33200f0f0f1f05408f013fff23210f010fffd19ffffff20f05f00f4f300fe34f0ff1280ff105",
  "4f6f774f45620f19000ff9f01ff1f00ff3ff0ffffffff7f0fff1f01ff1f66ff7f11ff1f00ff1fa8ffdffff",
  "f1f00ff1f00ff1f80ff1f54ff5f64ff5fa8ff9ff3ff9ff1f018f3f110f1f0f0f1f050fbf233f1ff12fff01",
  "0f1f81ff1ff16f5f05ff1ff11f1f814f1ff16f1ff10f5f557f5f454fff19f11ff9311f3f900f31000f2f0f",
  "1f25028f231ffffff00f21000fa1844f65620ff5f04f211ffffff31ff13c4ff5f44f65764f6542ff3b004f",
  "f9205fff854f55406f0f0f5f0500cf0518ff89815f1116ffe7e04f01627f27f24f01fffffff44fff284ff1",
  "fffffff64f45524f1900fff920ff0fc2fff101ff1f1fff150fff0110ff2f00fff10fff8180ff0f6ffffff0",
  "ff0151ff9111fff13afff104ff4576ff4542ffff0f4ffd6fbf999f0f110f4f4f4f1f050f8f051f3f232f0f",
  "010f4f818f0f016g13/4fc54f4ff5ff0ff10f4ff77f4f454f1f1b0"]

/-- Packed bitset 2 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask2 : Nat := sunMask% [
  "g34/7fffff7g11/7g11/7g160/77ffff7g11/77g29/7g10/77fffff7g11/7g10/77g238/7g11/7fffff7ff",
  "fff7g77/7fffff7g29/7g53/7g41/7g11/7g23/7g29/7g24/7g17/7fffff7g11/7g47/7g16/7fefffffeff",
  "f7feg15/7fefff7fefffffefffffefffffffff7fffffffefffffefffffefffffffff7g125/77ffffffefff",
  "7fffff77g11/7g18/effff7g11/7eg11/eg46/7fffff7g35/7fffff7g41/7ffffffeg10/7ffffe7ffffe7e",
  "fffffeg16/7g10/e7ffffffefffffefffeffffff7g17/7fffff7g11/7fffff7fffff7g17/7g17/7g23/7g2",
  "2/77ffff7fffff67ffff67g23/7eg28/7efffffffff7g42/7g12/efffffeg16/7g52/77ffff7g30/7ffff7",
  "g41/77g23/7g10/7fffff77g22/7g18/7g22/77g24/efffffeg17/eg11/eg54/"]

/-- Packed bitset 3 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask3 : Nat := sunMask% [
  "g40/7g11/7g11/7g490/7g11/7fffff7fffff7g209/7g11/7g53/7g48/7g76/7fffffffefff7feg15/7fff",
  "ff7feg21/7fffffffeg11/efffffffff7g125/77ffffffefff7fffff77g11/7g18/eg16/7eg11/eg46/7g4",
  "7/7g48/eg29/eg35/efffffeg141/7fffff7fffff67ffff6g25/eg28/7efffffffff7g131/7g36/7g46/77",
  "g40/7g42/7g22/77g115/"]

/-- Packed bitset 4 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask4 : Nat := sunMask% [
  "g40/7g11/7g11/7g490/7g11/7fffff7fffff7g77/7fffff7g137/7g102/7g76/7fefffffefffffeg15/7f",
  "ffff7feg11/efffffffff7fffffffeg11/efffffffff7g125/77ffffffefffffffff77g30/eg16/7eg11/e",
  "g88/7fffff7g48/eg29/eg27/efffffffefffffeg28/7g17/7g47/7g23/7g22/7g11/67ffff6g25/eg28/7",
  "efffffffff7g61/eg16/7g52/7g36/7g131/7g139/"]

/-- Packed bitset 5 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask5 : Nat := sunMask% [
  "g34/7fffff7g11/7g11/7g160/77ffff7g42/7g29/7g10/77g256/7fffff7g77/7fffff7g83/7g41/7g11/",
  "7g53/7g42/7fffff7g59/7g16/7fffffffeg21/7fffffffefffffefffffefffffffff7fffffffefffffeff",
  "fffefffffffff7g125/7fffffffeg41/eg17/eg11/eg52/7g41/7g41/7ffffffeg16/7g12/eg16/7g11/7f",
  "fffffefffffeg10/7g17/7g23/7fffff7g17/7g17/7g23/7g22/7g17/77g53/7efffffffff7g42/7g12/ef",
  "ffffeg16/7g178/77g22/7g18/7g22/7g116/"]

/-- Packed bitset 6 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask6 : Nat := sunMask% [
  "g40/7g11/7g11/7g161/7g17/7g29/7g29/7g11/7g581/7fffff7g59/7g24/eg29/eg29/efffffefffffeg",
  "143/eg10/7g11/7g35/7eg11/eg46/7fffff7g41/7g41/7ffffffeg10/7fffff7fffff7ffffffeg16/7g11",
  "/7ffffffefffffeg10/7g143/7fffff7g53/7eg71/eg196/7g41/7g23/7g115/"]

/-- Packed bitset 7 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask7 : Nat := sunMask% [
  "g10/dg23/7fffff7g11/7g11/5g41/dg22/dfffffddfffffddfffffffffdg11/dg19/dg36/eff67f6ff7ff",
  "effefffffefffffeffffffff7fffff7fffff6fff7g10/77g13/efff7g10/77ffff7g17/7g11/effeff6fff",
  "ff7g11/dfffff7ffffffffeg38/5g12/dg10/dg29/ddffffdfffffddffffddg28/ddg22/7g11/dfffff7ff",
  "fff7g17/dg11/dg35/7g11/75dfffffdfffffffffdffffff5g17/5dfffdfffff57ffff75fffff7dg10/7g1",
  "0/55fffffdg13/7ff7fdg27/5ff7ffd5dg12/7ff55ffffffdg21/55ffff5dg10/77g22/77ffff77ffff7g1",
  "8/7g23/7g10/77g13/6ff6dc6ffffc6ffefefffeff6fffdd6ff6g19/effffff6ff7fffffffcfffffeeffff",
  "efffffffff7dffff7g119/67eeffffeeffeg11/7g25/eg16/7effffffefff7eg27/efeg11/eg10/7g17/7g",
  "17/7fffff7eg10/7g25/7fff7g16/ddf7ff75g10/5g14/7ff77ffff5ffffff7g11/7g10/55ffff7dffffff",
  "f7fff5g19/6fff5fffff7f7fffffffff5f6fff7fefffdfffff5fffff5g11/dg11/7fffffdg11/5dfffffff",
  "ffdfffffcddfff67g10/dfffffdffffff7efff55fffff5ffffffdg11/efffffffff7dg19/6ffffc7ffffef",
  "fffff6fff7fffffff7g11/6fff7e6fffff6fff7g13/eg140/efcfffffefffffffffdffffff7ffffeg17/dg",
  "11/d7fffff7g12/efffffffffdg116/"]

/-- Packed bitset 8 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask8 : Nat := sunMask% [
  "g40/7g11/7g11/7g809/7g29/7g84/efffffeg15/7g19/eg17/efffffefffffefffffffff7g127/eg47/eg",
  "17/eg82/7g23/7g149/7g41/7fffff7g17/7g23/7g34/efffff6g25/eg29/efffffffff7g66/7eg372/"]

/-- Packed bitset 9 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask9 : Nat := sunMask% [
  "g40/7g11/7g11/7g157/effe7f7g20/effffffff7g41/efff7g16/7g17/7g17/6fffff7g404/7ff7g32/7g",
  "56/7g12/7g22/7fffff77g47/7g31/6fffff7g17/6ff7g44/eg140/e7eeg20/7g42/7g40/efeg40/7g23/7",
  "eg10/7g137/7g65/7g64/6g86/effffe7g41/7g23/eg347/"]

/-- Packed bitset 10 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask10 : Nat := sunMask% [
  "g40/7g11/7g172/e7g47/7g29/7g268/7fffff7g65/7g125/7g89/7g35/7fffff77g23/7g23/7g36/eg21/",
  "6g19/eg17/eg11/eg135/eg23/7g25/eg29/eg27/efeg65/eg63/7g71/7g12/7g29/7g77/7g22/7g30/7g2",
  "4/eg35/eg41/eg165/efefffffeg71/eg126/"]

/-- Packed bitset 11 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask11 : Nat := sunMask% [
  "g34/7fffff7g11/7g11/7g160/67ffff7fffffefffffeg30/7g10/77g17/7g10/77g256/7fffff7g77/7g1",
  "13/7g83/7g42/7fffff7g47/7g11/7g16/7fefffffeg21/7g19/efffffffff7fffffffefffffefffffefff",
  "ffffff7g125/6fffffffeg41/eg17/eg11/eg52/7g41/7g41/7g23/7g29/7g11/7g23/7g17/7g23/7fffff",
  "7g11/7fffff7g17/7g23/7g34/efffff77g54/efffffffff7g66/7eg10/7g179/7g35/7fffff7g139/"]

/-- Packed bitset 12 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask12 : Nat := sunMask% [
  "6fffff7fffdffcffdf7ffff7fdffde6fff7f77ff7ffffffef5ffddffffff74ff5f6ffff77cffdfefffffff",
  "ff55f6g10/e4ffdcfdg11/5f77ff7g10/7ff75f77f77f7dffffffff7f77f75g26/dg11/5f75ffdffdfefff",
  "ffffff5fefff7f6fffffffffdg19/7fffffffff7g11/5f7fffdg11/5f6fffffffff5fffffdg110/dffdfff",
  "ffdfffffdg26/dfffffdffdffdffffffffdfffffdg14/dg11/dffdfffffff7dffff7ffffff5fff7f7fffff",
  "dffff7df7ff77ffff7ffffff5ffff75fff775ffff7ffff775g11/5fff777fff7fffffffdf7f7fffffffff7",
  "5fffff57fffff7ffffdffdf75g12/7fffffdfdfffffdff5fffffdfffffdg11/7g10/755fdffd5fdffdg10/",
  "757g13/df75g12/5ffffddg12/7ff75g19/7ff7f7fdf77ffdf7d7g19/7fff7fffffffff77ffff77g23/7g2",
  "3/77fffffffff777ffffffeg11/effffe7g10/e6fffff6ff6fffffffe7ffffdfffefefffeff6ff7fffffef",
  "feffffefffffd6ff6fffff7f4g114/e7fffffff7ffe7f7f6e7feg11/7g13/6g11/efffffffff7fff7ffffe",
  "ffffff7fff7fff7f7fffffff7f7feffffff7fffffe7fff6eefffefffffc6fff5g13/77fffdffffff77ffff",
  "ffffd77ffedffffffff7ffd566fef7f6fff4e6ffd4f4ffdfffff5fffff7ef6fef6fdffdffdff7ffffe7ffc",
  "g17/6fe7ffffff7f4fefffefffefffffffffef7f4ff56fcffd6ffffdf7fff5ff6ff7ff6g10/6fff5fe7ff7",
  "f7effff77ff5f6fff7ffeffdfffff5f7fffdfeefffff7ff5ffefffff6ff5feeffdff7ffffffff7ff7ff77f",
  "ffff7fffffefff77fffff7ffffffff7g14/7ffffff7f7g11/7fff7ffff77f7f7fffff7ff75ffdf7fffffe4",
  "ffff6eg23/cfffff5ff5f64ff5fecffffefff5g14/5ff5ffeff7ffcffdfefffffeg12/cfffeeefefefdfff",
  "eeg12/dg10/effeffeffeg14/eefffefdg11/cg10/7fffdf7ff7ffffff567fffffffffdffff77f7ff6ffff",
  "fffcffff7f7ff7f7ffffff7ff75f7fffdg11/777ff6f7fff75cfffff4f5ffdffffffff6f7f7fffef7fdffd",
  "dfff77ff7f67ffefffff5ffddf4f657g19/efffff7ff55f7ff7ffff755f5f7f5"]

/-- Packed bitset 13 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask13 : Nat := sunMask% [
  "g10/dffdg20/7ff7ff7g20/dff5ffffffffdg29/5ffdefdg11/dg20/dffffffffdg41/dg14/dg17/7g47/7",
  "g11/dfffffdg11/5g11/5fffffdg119/dg32/dfffffdffdg11/dfffffdg14/dg14/dffffffffdg11/dg11/",
  "dfffffdg17/dg11/dg41/dg14/5g17/dffdff5g35/dfffffdg11/7g11/5ffdffdffdg29/dff7g12/dffffd",
  "dg16/5g29/7g41/7fffff7g23/7g23/7g11/7g24/eg41/eg23/eg17/dg115/7g15/eg55/7g11/7g56/7g14",
  "/7g47/7fffff7fffff7ffdfffff5g14/dffdffdff7g29/7g32/7ff5ffdffdg11/7g23/7ff7ff7ffffffff7",
  "ff7fffff7ffeffffffff7g14/7g11/6ff7g17/7g23/7g14/7g35/7g11/7g11/dffdg53/7ffdffffffff5g1",
  "4/dffdg161/7g12/dg53/dg58/ddg25/eg20/ddfdffff"]

/-- Packed bitset 14 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask14 : Nat := sunMask% [
  "g10/dffdg20/7ff7ff7g20/dffdffffffffdg29/5ffdg14/5g16/7ff75f77f77f7dg11/7f77g26/dg11/7f",
  "7g18/7feg35/7fffffffff7g11/5f7g15/5g11/dfffffdg119/dg38/dffdg11/dfffffdg14/dg14/dg20/d",
  "g17/df7g21/dfffffdg11/dg31/7g11/7g21/dffdg18/dfdg14/dg28/7fdfdffdg16/7g15/df77g34/77g2",
  "8/7fffdf7dg34/77ffff77g23/7g23/7g10/7g20/effffeg12/6fffff6ff6g19/efffefffff7g31/dg123/",
  "7ffe7f7g17/7g25/eg13/7g11/7g35/7g20/7g14/7g35/7g17/7g14/5g20/dg11/dg20/7g32/7ffdffdffd",
  "fffffff7fff5ff7g16/6fff5fefff7f7fffff77ff5g11/dfffff5f7g12/7ffdffffffff6ffdfffffdg11/7",
  "ff7g19/77g14/7g14/7ffffffff7g11/7g11/7g22/edffff7g24/dg10/65fffffdffffffff7g14/dg139/7",
  "fffffffeg15/77g34/77g28/7fcg58/ddfcg32/dg11/ddffffff"]

/-- Packed bitset 15 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask15 : Nat := sunMask% [
  "6fffffffffdffdffff7g11/6g18/7g11/dffdfffffff7dg14/5g13/e5ffdg14/dg16/7fff5ffffffffdg10",
  "/7fff7g26/dg11/5ff5ffdffdg11/7fefffff7g29/7fffffffff7g11/5f7g15/5g11/dfffffdg110/dffdf",
  "ffffdg38/dffdg11/dfffffdg14/dg11/dffdfffffff7dg11/dg16/7dg29/dg11/5g11/5fff7g28/7g12/7",
  "g10/7g72/7fdffdg26/dff5g62/dfffffffff7g23/7g77/7g18/efffff7g11/6fffffeg11/7ffffdg47/dg",
  "114/eg72/7g11/7fff7g13/7g10/7g23/6fff5g13/7ffffdfffffff7g10/7g12/7ffd7g11/4e7ffd4g114/",
  "7fff7g19/6fff7feg11/77ff7g17/7f7g12/7ff7ffffffff7ff7g17/7g12/7g10/7g14/7g14/7ffffffff7",
  "g23/7g10/7dffdfffffffedffff7g24/dg10/6ffffffdffffffff5g14/5ff5ffffffffdg124/7g11/7g15/",
  "7g35/7f7g15/77g11/cfffff4fdffdg29/7g14/5ffffffff7g26/7ffdg11/5fffffff"]

/-- Packed bitset 16 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask16 : Nat := sunMask% [
  "g10/dffdffdg32/7g11/5ff5g23/5ff7g14/dffdg11/dg20/dffffffffdg41/dg11/dffdfffffdg11/7fff",
  "ff7g31/7fffffffff7g11/df7g15/7g11/5fffffdg110/dg83/dg11/dg10/7dffff7ffffffdfff7g12/7dg",
  "28/75g10/77g15/777g26/7g23/7g29/7g44/dg14/5g14/dff7g12/5ffffdg13/7fff5g19/7ffff7fdffff",
  "fffff7g19/7fff7g84/eg29/6fffffeg11/7ffffdg12/eg22/d7g10/eg114/eg18/7g53/7g11/7fff7ffff",
  "f7g18/7g23/7fff5g13/77fffdg18/7g15/dd77fff7g10/d5fdffdfffffdg12/efffffffdg65/dffdfffff",
  "feffffff7fff7fffff7g13/6fff7feg11/77ff7g17/7f7g12/7g11/7ff7ffffffff7ffffffff7fffff77g1",
  "6/7g14/7g44/7ff7g11/dffdffffffffdg29/dfffff5ffdffffffffdffffffff5g14/dffdfffff7ffdffdf",
  "ffffffeg22/eg19/dg10/eg30/dg11/dg10/7fffff7fffffffff57g16/7g12/dffff7f7g17/7g15/777fff",
  "f7ffff5cfffff4fdffdg48/dg35/dg10/ddfffffd"]

/-- Packed bitset 17 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask17 : Nat := sunMask% [
  "g10/1fffffdg14/bfffff7ff5g11/5ffffffff7ff5ff3ffbffbff3g11/1fffffdff7ffffffffdfffffffdg",
  "12/bg10/dfffdffbffbg31/dg12/bffbg11/dfffffdg11/3fffff3g41/3fffffdfffff9fffff1g11/7g11/",
  "5fffff9g109/dfffffdg18/bg10/dg12/bg11/bg17/bffffdbffffdg17/dfffffdffffff3fffbfffffffbf",
  "fffdbffffdg12/3fffbg13/7ffffd7fffffbfffbffffffd7g26/1fffff5ffffffffbff5fffff5ffbff9g17",
  "/3ffbff5ffbff9ffbff5ffffffffbff9g11/5fffff9ff7g11/7ff5dg16/7g12/df7ffdg17/5g20/7fffff7",
  "ff5g20/3ff5ff3fffbg10/7fffff5ffffffff3g11/bff5ffbfffffffffbfffffff3ff5ff7ff7fffff7ffff",
  "fffeffffedffffdfffff8fffffbffffffcfffffcffffafffffefffffafffffeffffffcg10/acffffacffff",
  "cg11/ceg113/e7fffefffffff7fffef3fffff3fffffbfffff3fffffffffeg13/3ffffeffffff3fffeeffff",
  "fe3fffeg18/dfffffdffffdf7g14/7fdfff5g14/7fffdg12/d7ffffdfff5fffffffdfffddd7fffff7fffdf",
  "fffdff7ffdfffff1dffff3af2fffaf3ff5fffff1fffff3efffffcffff59fffffff2ff7ff2fffff2ff7ffbf",
  "ffafbffbcfefffff6ff5effff9ag10/7ff6ff7g13/efff7ff7ff7ff6fffff7ffffefff7ffeffffffff7ff6",
  "ff7fffffffe7fffffefffff6ff7feffffff7ffffffff7ff3ff7ag10/7ffbff7ff3ff7afffffff3g17/7g11",
  "/bfffff3ff7effff7g17/dffffff9f6fffcfbfffbf7ffffffff3ffffffff6fffcf2ffd8fffffffaffdff6f",
  "f1g12/bfeffdffeff5ffeffdcfffffag13/efffefefffeffffdfffffffcfff9affffffeffffeeg23/cefff",
  "acfff9ffffffffeffdfffffffdfffdfdffffdffff19g10/dfffff3ffffffbfffffdffff5bg18/dfff1bg10",
  "/3fdfffdfffff5dfffffbfffffefffffffaffd8fefffefbfffffbfffffbfffafefffcffffdcg25/eg20/dd",
  "ffffba"]

/-- Packed bitset 18 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask18 : Nat := sunMask% [
  "g10/bg26/7ff7g23/7ff3ffbffbffbg11/3g38/bg17/bffbg77/7fffff7g41/3g17/3g11/7g11/7fffffbg",
  "134/bg23/bg29/bfffffbg39/bg65/bg274/7fffff7g44/7g14/7g224/7g11/7fffeg29/eg25/7fffeffff",
  "fff7fffeg31/7g14/7fffff7g14/7g17/7ffffffff7g20/7g11/7ffffffff3fffffbafafffaf3ff7fffff3",
  "fffff3ffffffeg19/3fffff6ff7ffbfffbfbfffefffffff7ff7ffffffbg13/6g23/7fffff6fffff7g23/6g",
  "11/7g11/6g23/3ff7bg10/7ffbff7ffbg11/3g29/bfffff3ff7eg29/bg11/bg29/ag29/bg37/efffffeg20",
  "/bg56/eg26/7g17/7g41/7g23/7g20/afffafefffefbfffffbfffffbfffffefffffffffeg54/"]

/-- Packed bitset 19 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask19 : Nat := sunMask% [
  "g37/7ff7g23/7ff7g20/7g137/7fffff7g41/7g29/7g11/7g341/7fffff7g11/7fffff7g29/7g35/7g41/7",
  "g35/7g29/7g26/7g14/7fffff7g47/7g11/7g24/eg23/efffffefffffeg23/efffffefffffeg11/eg115/7",
  "g17/7g53/7fffefffffff7fffeg31/7g14/7fffff7g14/7g47/7g11/7ffffffff7ffffffefffffef7ff7ff",
  "fff7fffff7efffffeg16/7ff6fffff6fffffffffefffffefffffff7ff7ffffffeg10/7ff6ff7g17/7ff7ff",
  "7ffefffff7ffffffff7g14/7g11/7g11/6ff7g20/7ff7g11/7fffff7g14/7g35/7ff7eg88/7g50/efffffe",
  "g77/eg26/7g17/7g65/7g20/efffffeg23/eg64/"]

/-- Packed bitset 20 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask20 : Nat := sunMask% [
  "g10/5fffffdg20/7ff7g23/5g23/5fffffdg11/dg35/dg65/dfffffdg11/7fffff7g41/7fffffdfffffdg1",
  "7/7g11/5fffffdg266/7g23/7g143/7g14/5g17/7g14/7ffdg17/5g20/7fffff7g29/7g29/7g41/7g232/e",
  "g18/7fffff7g47/7fffefffffff7g56/dg18/dg34/ddg16/dfffffdfffffdg12/effffdg12/eg47/dg10/d",
  "fffffdeg30/effffff7g11/7ffffeg30/7g11/7ffffeffffff7ffffffff7fffff7g11/7fffff7ff7ff7fff",
  "fffff7g44/7g17/dg44/7ffdg11/dfffff5g17/dfffffdfffffdg30/eg12/effffeffffffeffffeeg28/eg",
  "40/5dg10/dfffff7g17/5g35/7fffffdfffff5dg23/dg82/ddffffff"]

/-- Packed bitset 21 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask21 : Nat := sunMask% [
  "g16/dg20/7ff5g23/5ff3ffbffbg14/1g17/dg20/bg17/bffbg59/dfffffdg11/3fffff3g41/3fffffdg23",
  "/7g11/7fffffdg134/bg23/bg29/bfffffbg39/bfffffffbfffffbg17/3fffbg13/7fffff7fffffbfffbg1",
  "33/7g14/ddg16/7g14/7g20/5g26/7ff5g26/7fffbg53/bg265/3g11/bg41/7fffefffffff3fffeg52/dg5",
  "3/dg17/dfffffdfffffbdffffbffffffffbffdfffff9fffffbg32/afffffbfffffbfffcfffffffeffdffff",
  "fdg38/7fffff6fffff7g23/eg11/7g11/6g11/7g14/7bg10/7fffff7ffbfffbfffffff3g17/7g51/9fffff",
  "ffbfffbg25/2g14/dfffff1g12/bfeffdg11/ddfffffbg23/eg16/9bg11/eg29/affffdffffffffeffdg18",
  "/dffff5dg10/dfffff7g53/7g11/7dg22/d9fefffefbfffffbfffffbfffbfefffffffffeg46/ddffffff"]

/-- Packed bitset 22 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask22 : Nat := sunMask% [
  "6cee54eeecce64fc447fff5dfffffff6eeef64ec7f75fdffffff7fffffffecfccdf5fdd574ef44ffffffe4",
  "eff6g13/4ec4cfdffddfffffff5f7557ff555fffffff7f7df75f57f75f55f75fffd75f555f5f5f5f5ff557",
  "5ff5dfffffff5ff77fffffff5f5d5f5f555fcd654eef45e6cfc547fd555fffffffcd6dg10/77f7dff5f7ef",
  "776ffffffffd5557cdfd4ffffffeedf56fffffffdd5d5fcd6d4g108/eccecfefeccffcdccfffdddfffffff",
  "ffcfcfeccceffddfdffdffdfefcdcfeccccffddddfeccfffffffffeccfcffffffffccdcffeeeeffddf75f7",
  "fd7ff5f575ffd575fffffff5d7fff5d57ff7d57ff7ff7ff5d575f5d775f5d575f5df75fffffff5df77g13/",
  "7f777fee666fee46ef4df54ffd5d5fffffff4c6cff4cc6fffd55ff5df5dfcc544fffffff5d755f4ff44fff",
  "ffff4cf46fffffff4f4f4f4c4447dd7556ef44e7fd5557fd555fffffffcf6cf6cd46f7dd55fffffff6cd74",
  "56cd445fdd5556cdf54ffffffeedf46ffffffffd4c4fcd444fff777f7f77fffff77fff777fffffff7f7fff",
  "ff77g14/7f77ff7f777fffffff7fff7g10/77fffffffff7f7f7f7ffffffff6ff64e65df447fd755fffffff",
  "5c6df65cf6f75d75f75df5d65c74c65c667f5d77f65cff4ffffffe5cff6fffffffdfeccffffff6cef44g12",
  "/7fff55fffffff4efcffcffef75ffff75fffd66ef54fcef45f5fff5f4ef44ffffffe4ef46fffffff4eff4f",
  "feff46cc64d66e44e64d4457fd5d5fffffffcc7cfffffff7fd55f75df5deccdccf6e667ffffff64cf4dfff",
  "fffe4cf56fffffffee6e6f6f444ecc644e6e44ef4df44ffd5d5fffffff5d7dfffffffffd55ff5ff5de4cff",
  "5e4c445f5dfd5e4cf4cfffffff5ff57fffffff4f4c4f4c4447fd75f77f55ffddddf7fd55ffffffff5f7dff",
  "fffff75d57f7fdf5f7df75f75d55fffd55f7fdf7fffffffffdf5ffffffffdd5dff5f75f6fc74577f55ff6d",
  "4447fd555fffffff6c6df6ecf6f77d55f77dfdd66c5f466e66ff7d55577cf5fffffffe6ff46fffffff6c4c",
  "6f6c4447ce64466ef4f64ff457ff755fffffff4ffef7ff77f75ff5f75ff5d6ee7f66ce645f7ff5564ef45f",
  "ffffff4eff6fffffff4efc4ffffff6cde64ffffff64fc647ffff7fffffff6feeffffffffdddff75df7d64d",
  "df474fc65f5dd7564df64ffffffe4df66fffffff4dcecf4ff64g108/6fc66467e46ef5d464g13/5c6ef65c",
  "46ffdddfff7g10/6fc4f5f5d57575df75ffffffefef66ffffffffc4e4f5cf646cc6556ff44f66d455ffd55",
  "5fffffff4c6cf64d46f75d75f75ffdd64c745fffffff5d555g13/7df57fffffff5d5d5f5d555"]

/-- Packed bitset 23 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask23 : Nat := sunMask% [
  "g17/cg19/7ff7g11/7g11/dff7ffd5g17/7g13/7ffdg18/77ffdf7fffffffff7df77f77f7ff55g10/ddg11",
  "/dg46/e5efffcf5fffdf5fffffffff6dg11/7fffff5ffff77g10/5f5fffffeg10/5g10/ddffff7dg118/ed",
  "ffffcfffffdg14/efffffffffdfffffdfeffddffffddffffddg28/dg133/5fffff7g21/dfffffffdfffdg1",
  "1/7g29/dfdg18/7ffdf5fffdfdg12/7ff77ffff55g22/55g17/57fffffffffddffff5d7g10/7ffffff7g15",
  "/7fffff77g14/7f77ffff77g23/77g13/7g16/6fffff7g17/67g14/dfffffdf77fffff7ffff77g10/e7g14",
  "/dg55/7fffff66ff7ffeff5ff7fff7fefffefffffff7ff56fffffffefffeg12/effe7feffeg17/7g11/77g",
  "26/7g11/7ff77g11/eg15/efefffffeg15/7g11/7ffffff7ffffffff7f6fffffff7fffffefffffff7ff77f",
  "ffffffeg28/7g14/7dg10/5g17/ddffff5ff7g15/5g10/ddffff7dg11/dffffcg17/edg10/7ffffffdff6f",
  "7fff7f6fffffddff7g11/7ffdg10/ddffff5dfffffff7fff5f6ffff77ffff5fffffffefffffff77f7fff5f",
  "7fffddfeffffeef65ff7ff5576g11/7fff7fffffffeffdcg18/6ffff47ffff7fffffffeg22/e6ffff76fff",
  "ff7ff77g12/e7fff6g11/dfffff7g117/efefffff6g51/d75g17/6fffffffffdfcfffff7fffffffffeffff",
  "fef7fffff7fffffffeg23/6ff7g44/7f7f7"]

/-- Packed bitset 24 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask24 : Nat := sunMask% [
  "g40/7g11/7g11/dg41/dg19/7ffdg11/7ff7ff7ff7ff5g71/e7efffdfdfffdg11/eg18/dg16/dg18/5g11/",
  "dffff7dg124/dfffffdg30/dg10/ddffffdg29/dg133/dg35/dg66/7ffdfdfffdg47/dg18/5g10/ddffff5",
  "dg11/7g22/7fffff77g47/7g31/6fffff7g17/6g47/eg15/dg124/e7feg20/7g54/7g28/efeg40/7g24/eg",
  "10/7g64/dg17/dfffffdg72/dg71/dg11/5g29/7g23/dg35/dg19/6ffffc7g41/7g23/eg140/efefffffeg",
  "51/dg29/dg116/"]

/-- Packed bitset 25 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask25 : Nat := sunMask% [
  "g40/7g23/dg61/7ffdg11/7fffff7ff7ff7g71/e5efffcfdfffdg11/6g35/5g18/5g16/7g119/efffffeff",
  "fffdg47/dg29/dg133/dg51/7g29/dg20/7ffdfdfffdg47/5g18/5g10/dfffff7g12/7g22/7fffff77g47/",
  "7g31/7fffff7g41/7g23/eg87/dg12/eg10/5eg24/effe7feffeg17/7g54/7g28/efefffffeg15/7g11/7f",
  "fffff7g10/6g13/eg10/7g52/7g11/7g17/dfffff5g35/7g17/dg29/7g17/7fffffdg29/dfffff7fffffff",
  "f7fff5f6fffff7g21/7f7g17/eg59/6fffff7g41/7g23/eg142/efffffeg51/dg29/dg116/"]

/-- Packed bitset 26 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask26 : Nat := sunMask% [
  "g37/7ff7g23/dffffff7g31/7g37/7ffffffff7g74/e5efffcfffffdfdfffffffff6g35/5f7g16/5g10/df",
  "ffff7g119/efffffefffffdg36/dg10/dg29/dg215/dfdg18/7ffdfffffdfdg64/57fffffffffdfffff7f7",
  "g10/7g22/7fffff77g14/7fffffff77g23/7g14/7g22/7g39/dg25/eg140/e7feffeg17/7g39/7g11/7ff7",
  "g12/eg15/efeg21/7g18/7g10/6fffffff7fffffefffffff7ff77g36/7g14/7g29/dfffff5g29/dfffff7g",
  "17/cg17/eg21/7fffffff6fffffdg15/7g13/dg18/5g20/effffffff7g23/5fffff57g25/eg22/6fffff7g",
  "12/eg23/7g28/e7fff6g11/dfffff7g119/eg57/dg29/dfcg15/efffffeg15/eg23/7ff7g46/7f7"]

/-- Packed bitset 27 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask27 : Nat := sunMask% [
  "g40/7g11/7g11/dg41/dg34/7df7ff77f7g15/dg58/e7efffcfffffdfdfffffffffeg12/7fffffdfffff7g",
  "10/5fdg16/5g11/dffff7dg119/dg10/dg24/dfffffdffffddffffddffffdg29/dg169/dfffdg11/7g29/d",
  "fdg18/7ffdfffffdfdg45/77g17/7g10/ddffff5dg11/7g22/7fffff77g23/7g23/7g31/6fffff7g17/7g2",
  "1/dg25/eg15/dg124/e7feffeg17/7g12/7g41/7g28/efefffffeg34/7g10/eg13/eg10/7g52/7g29/ddff",
  "ff5g18/5g11/dffff7dg11/dg23/dg17/dg17/dg29/dfffffdg11/5g29/7g23/5fffffddg28/dg19/6ffff",
  "e7g35/efffff7fffffffff7g13/eg16/dg125/efffffeg51/d7g18/efffffffffdfcg114/"]

/-- Packed bitset 28 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask28 : Nat := sunMask% [
  "g10/deg10/7g14/7ff7g23/dff7ffd7g13/7fff7g13/7fffeg31/7f7dfffffff7ff75g26/7ff7ffffffff7",
  "ff77fffffff7f7g17/c5efffcfffffd7dfffffffef6g11/77g22/5f7fffff7g10/5g10/5fdfff6g116/eff",
  "efffffefffffdg12/dg28/ddfffffffeg26/dg147/6g35/7f7fff6fffeg11/efffffff6f5fcf6f7fffffff",
  "f7ffd5ffffdfffffdddg15/77g23/dffff5577fff77g10/d7fffffffff5fdfff7f7fffffff7ff7g11/7fff",
  "fffff7f7fffff77g22/77g23/77g13/7g22/7g21/7g19/7fffffffff7f6g11/eg54/7g10/7g21/dff7g17/",
  "7ffdg25/e7fc5eeffefffffddg10/7dg17/7g19/e7ff7ffffffff7ff7g10/7feg13/6fefeg21/7g11/7g17",
  "/7fffffff7f6fffefffffff7g11/6f7feg12/77ff7fffffff7fff7ffffffff7f7ffffffff7ff7g17/dffff",
  "f55g32/7f7g17/cg15/efeg11/7g17/6fffff5fff7g23/7f5fff6g10/7fff5fefffff7fff5dfffffffefff",
  "fffff7f7fff5fffff7fffffff7fff5fffff77fefff7g42/efffff7g12/6g20/7fffffff7ffffff7ff77g12",
  "/e7fff6fffffff7fffdf6fff6g115/7fffefffcg15/7fffff7ff7g28/d77ffff7g24/cf7fff7fffffffffe",
  "fffffeg15/ef6g36/77g27/7fffff7f7"]

/-- Packed bitset 29 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask29 : Nat := sunMask% [
  "g22/7g14/7ff7g23/dff7ffdg32/7g37/7ffffffff7ff7g27/7g43/e5efffcfffffd7g10/6g35/5g18/5g1",
  "6/7g116/effefffffefffffdg12/dg64/dg185/7g29/dfffff7g17/dg23/77g28/55fffff7g11/dg10/dff",
  "fff7g12/7g22/7fffff77g47/7g14/7g22/7g41/7g23/eg65/7g21/dff7g17/7ffdg25/effe5eeffefffff",
  "ddg10/7dg38/7ff7ffffffff7ff7g28/efeg21/7g11/7g17/7g13/eg75/7g17/dfffff5g35/7g17/dg29/7",
  "g17/7fffff5fff7g25/dg14/7fff5fefffff7fff5ffffffffeffffffff7f7g27/7ffeg46/efffff7g12/eg",
  "28/7ffffff7ff7g13/e7g141/efffcg53/dg47/eg95/7ff"]

/-- Packed bitset 30 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask30 : Nat := sunMask% [
  "g71/7g67/7f7ffffffff7ff7g39/7fff7g27/efefffcg17/6g35/5f7fffff7g27/6g119/efffffeg231/7g",
  "35/7f7fff7fffeg23/ef7f7g141/7f7fffff7g49/7g13/7g22/7g41/7g23/eg65/7g24/7g17/7g34/effeg",
  "17/7g39/7g11/7g31/efeg21/7g11/7g17/7fffffff7fffffeg61/7g91/dg17/eg29/efffffffff7g29/6g",
  "124/efffff7g12/6g28/7ffffff7g17/7g17/6g123/efffcg53/dg31/eg15/efffffeg17/6g37/7g33/7f7"]

/-- Packed bitset 31 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask31 : Nat := sunMask% [
  "g11/eg59/7g69/7ffffffff7g54/7g19/efefffefffffffdfffffffff7g35/7f7g27/7fdfff6g119/effff",
  "feg289/efffffffff7feg21/dfffffffdg75/dfdg13/7g25/7fffff7g49/7g13/7g22/7g53/7g11/eg65/7",
  "g42/7g34/eg20/7g38/e7g11/7g13/7feg15/eg23/7g65/7g14/7g11/7g23/7g60/7g19/cg15/efeg29/eg",
  "33/7fdfff6g16/eg10/dfffffffeg94/7g12/eg53/7g17/6g119/7fffefffdg21/7g31/dg31/cf7fff7fff",
  "ffffffefffffeg15/ef6g37/7g33/7f7"]

/-- Packed bitset 32 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask32 : Nat := sunMask% [
  "g37/7g26/dfffffd7g31/7g37/7dfffffff7ff75g50/7f7g17/e7efffcffffff7dfffffffff7g35/5f7g16",
  "/5g10/5fffff6g119/efffffeg18/dg64/dg193/eg11/efffffffff5fcg21/dfffffffdg15/77g23/dg23/",
  "d7fffffffff5fffff7f7g10/7g22/7fffff77g22/77g23/7g14/7g22/7g65/eg143/effeg17/7g39/7g11/",
  "7g13/7feg15/efeg21/7g29/7fffffff7fffffeg21/7feg24/7fff7g10/7ffffffff7ff7g17/dfffff5g35",
  "/7g17/cg17/eg11/7g17/6fffffdg27/7f5fff6g16/eg18/eg88/efffff7g12/eg53/7fff7fffffff7fffd",
  "fefff7g119/eg25/7g31/d77g29/cf7fff7fffffffffefffffeg15/ef6g65/7fffff7f7"]

/-- Packed bitset 33 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask33 : Nat := sunMask% [
  "ffffffeffffeeg52/dfffff7g35/eg13/7g19/7g29/dg33/7f7fff7f7ffffffffeefffe6fffff7ffff5g24",
  "/7fffff7g16/77eg33/eg114/effefffffefffffdg41/dffffffffeg32/efffffffff7g35/7g29/7g29/7f",
  "7g23/dfdfffffffff7fffffdg31/7g17/6fffffffff7g14/7effff7ffdfffffdf5fffffffffefffefdg14/",
  "7g10/dffffff7g11/effff6fffffffff5fffef6f6fffffff7g15/7fffffffff7g21/7fffffffff7fffffff",
  "7g15/7g24/7fffff7fffff7ffff7fffffffff6ffffffff7g11/7ffffffffef7ffffff7g11/eg14/eg45/eg",
  "47/eg28/77ffff67ffff7g14/7ffffffff7fffff7g14/ef7ffffff67g10/e7g13/6g15/6fefff6g19/7g21",
  "/7fffffffcfffffffff6g11/7g11/6f4g14/77g10/7ffdg11/7ffffffff7g20/dfffff5g35/7ffffffff7f",
  "fffff6fcff7ffff7fffffffefefffeffff77ffff7g14/efffffdf77g16/6fffffff6fcfff6fff6ffffffee",
  "ffffeeg17/eg31/eg56/effeff7ffff7fffffffffeg14/7fffff7ffffffffef7fffdffeg16/7g139/7fdg2",
  "3/dg23/cf5fffdf7g17/6g13/7fff7ffffff6ffeff6efcfffffdf5fffffffef6ffffffff7fffff7fffff7g",
  "16/7g17/7fffffffff7fffff7f7"]

/-- Packed bitset 34 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask34 : Nat := sunMask% [
  "g11/eg59/7g35/eg33/7g63/7f7g14/effffeefffff7ffff5g24/7fffff7g16/77g152/efffffefffffdg4",
  "1/dg223/7g17/7fffffffff7g23/dfffffdfdfffffffffeg65/dfffefefefffffff7g15/7fffffffff7g21",
  "/7g17/7g40/7g11/7g14/eg38/7g150/7ffffeg20/7g39/7g11/7g13/7g17/efffeg19/7g29/efffffffff",
  "6g11/7g13/7g14/77g10/7g14/7ffffffff7g20/dfffff5g35/7g15/efcg15/efeffffffff7fffff7g14/e",
  "fffffdff7g24/7fdfff6g16/eeg17/eg94/7ffff7g24/7g40/7g195/df7g31/7fff7g12/eefefffffff7ff",
  "fffffef6g55/7fffffffff7fffff7f7"]

/-- Packed bitset 35 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask35 : Nat := sunMask% [
  "ffffffeffffeg59/7g69/7g65/7g14/eefffeeg10/5g30/7g16/7g153/efffffeg233/7g37/7g27/7g23/d",
  "fffffffdg13/eg46/effffeg13/eg11/7g25/7g21/7g17/7g15/7g51/eg111/eg133/effffffffeg11/eg3",
  "0/6fefffeg19/7g21/7g17/6g11/7g11/7f7g14/77g10/7g102/efcfffffff7fffffffefefffeg25/eg25/",
  "6fffffff7fffff6fff7g12/eeg17/eg91/eff7g29/7g182/dg87/7fff7fffffffffefffefefffffff7ffff",
  "fffef6g37/7g17/7g15/7f7"]

/-- Packed bitset 36 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask36 : Nat := sunMask% [
  "ffffffeffffeeg58/7g35/eg99/7g15/efffeeg10/5g24/7g22/77eg33/eg117/efffffeg89/efffffffff",
  "7g65/7g29/7g75/7g51/dfffffffdg13/eg51/eg25/7g65/7g15/7g51/eg65/eg45/eg47/eg94/eg11/eg1",
  "4/eg15/6fefffeg59/7g11/7g11/7f7g14/77g10/7g95/7ffffffefeff7ffff7fffffffefefffeg10/7g23",
  "/7g16/6fffffff7fefff6fff6ffffffefffffeeg17/eg91/eff7ffff7g24/7g23/eg16/7g141/dg55/7g31",
  "/7fff7g13/efcfffffff5fffffffefeg37/7g17/7g15/7f7"]

/-- Packed bitset 37 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask37 : Nat := sunMask% [
  "ffffffeffffeeg52/dfffff7g35/eg13/7g19/7g29/dg35/7fff7f7ffffffffeffffe6g10/5g24/7fffff7",
  "g16/77g34/eg117/efffffeg89/efffffffff7g65/7g55/dfdfffffffff7g37/7g51/dfffffdg17/dg25/d",
  "g37/efefefffffff7g25/7g21/7fffffffff7fffffff7g67/eg188/77g10/7g14/7g14/7g24/7g11/7g31/",
  "efff6g19/7g29/dfffffffff7g11/7g13/7g14/77g10/7ffdg11/7g29/dfffff7g35/7ffffffff7ffffff6",
  "feg15/efeg14/7g23/7g24/6fffff6fffefffffffeffffeeg17/eg91/eff7g29/7fffff7g174/7g51/dfff",
  "ff7g17/7g13/7fff7g13/efcfffffff5fffffffef6g55/7fffffffff7fffff7f7"]

/-- Packed bitset 38 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask38 : Nat := sunMask% [
  "6effffeeffde7cffdf7ffffdfffffffeffff77ff7f7g21/dffffff77dg15/7g13/4ff5cffffdffffffff5f",
  "75g16/7dfffffff7ffffff5ffff75f75g11/5g14/dg11/5f5fff5f55ffdff5feffe5e6cfc7f7ffdf5fffff",
  "ffcfeg12/7f7dffff7eg13/d577eg14/57fffffffdfdf5fffed4g108/edffcffffecffdfecffffdg12/efe",
  "ffeeffffffffdffdfeffdcffffddffffddffdg11/dg11/dfdfffffeeffdfffff7fffffdfdfffffdf5fffff",
  "ffdf7fff7g17/dg13/df7f5g11/5fff7g15/7f7ffff6ffef66efffffffffdf5fffffffcf7cffffe6fffff5",
  "fffff7ffcfdeg11/57fcg14/77fffffffcf5f4fcff44fdff5f7ef64f7ff55f7ffdf5fffffffff6cf7ff66f",
  "fdg19/ccg23/77fffffffff5fffcf447fffffff7f77g12/7fffffffff7fffff77g14/7f7ffffff7fffffff",
  "f7g14/7g10/7f7g12/6fff4fefffcf7ffffdfffffffff6ff6fff6fffffdfffffddffffcffffe6ffff77f7g",
  "28/dg114/6fffff77f6ef67f6ef7g14/7ffffffff7fffff7fffffefffeg14/7g11/7g15/6f7f7ffffffffe",
  "ff67ef6fffffffffdfffffffff7dg18/deffffffffc5fffffd7g13/7ffd7fffffffff5f4f6f4f47fff5f77",
  "f75fffffff7ffdfffffffffdf7ffffffff7dg19/ddffff55f7g15/5ffffffffdfdfffdf75fffffff77f7ff",
  "f6fcfffffdfffffffffef6ff6fffff7fffff77fffdfffffffffefffffdff7g12/7g11/6f5fef6fffcfefff",
  "ff6fffff6fffffffff7fffffffefffffff7fffffffff5fffdg17/7f5g11/5fff7fffffff4g10/7dff7ffff",
  "fff64ffff7g12/effeffffffffdffff75ff7f64ffffffffeg20/7ff7ffffffff4fffffcff6g113/eff7f7f",
  "ff5ff7g14/df6eff7fffffdfffff7g19/57ff5g14/77fffffffffdfcf5ff64fcff5ffffffff6f45ffffff5",
  "fffffffcf6cff7f66ffffffff5ffddf4f74g26/7ffd7fffffffff5f5fff575"]

/-- Packed bitset 39 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask39 : Nat := sunMask% [
  "g10/deg52/dg38/7ffddg13/7g19/7dfffffff7g15/dg38/7f7g14/efff7e6ffdff7ffff7g24/7g20/d577",
  "g15/5g10/df7ffffdg119/dg41/dffffddffffddffffddg28/dg139/7g10/dg22/dg12/dg28/5f5ffffdg1",
  "3/7fffff7ffff7fffffffff7dg64/7fffff7d7g33/7g30/7g23/7g10/7f7g12/6fffffefffff7g14/7g18/",
  "dfffffdg10/7ff7g28/dg123/effe7feg17/7g39/7g11/7g31/efef7g49/efffffff7g13/7fff7g11/7f7f",
  "ff7g114/7ffffff7g28/7fffff7g23/7g12/7g11/6fffff7g17/7g35/7g23/7g11/7g11/7g22/6fffff7g1",
  "2/eg22/66g29/7ff7ffffffffeg151/7g35/57g18/7fffffffffdfcfffff5g13/7fefffffff7fffffffef7",
  "g15/7fffff6f77g26/7fff7fffffffff7f7fff7f7"]

/-- Packed bitset 40 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask40 : Nat := sunMask% [
  "g64/dffffff7g31/7g17/7g19/7dfffffff7g15/dg11/dg26/7f7g14/efff7e6fffff7ffff5g24/7fffff7",
  "g15/577g15/5g12/dg123/eeffffefffffdg12/eg19/efffcffffddffffddg234/7fffffffff5fdg18/7ff",
  "dfffffdf5g10/dg29/dg23/77fffffffff5fffff7f7g10/7g12/7fffffffff7g21/7ffffffff7ffffffff7",
  "g14/7g25/7g11/7g14/effffffeg17/cfffffefffffff7g155/e7feg17/7g24/eg14/7g11/7g31/efef6g1",
  "9/7g29/efffffff7g13/7fff7fffffffff7g14/7fff7fffffff7g14/7g29/dfffff5ff7g15/5g16/7fffff",
  "fff7ffffff6fcfffffdfffffffffef6ffffffff7fffff7g14/efffffdff7g12/7g11/7f5fff7g17/efffff",
  "ffff7fffffffeg88/6fffff7g15/eg19/6g194/7g35/57g18/7fffffffffdfdfffff7g13/6fefffffff7ff",
  "fffffef6eg20/6ff6g30/7fffffffff7fffff7f7"]

/-- Packed bitset 41 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask41 : Nat := sunMask% [
  "6effffeefffe7effdf7g12/eg32/dg38/6ffdcg13/7ff5g17/dg23/dg11/5g28/5fff7f77fffff7fefff7e",
  "6fff7f7ffff5g24/7fffff7g15/577g15/57g16/d5g112/effffeeffffecffffdg12/eg23/cffffddfffff",
  "dg34/eeffffffff7fffffffdg53/dfff7g31/7g23/dfdfffffffff7g37/7g17/7g17/4ffff7g10/ddf7ffd",
  "f7fffffffff6cfffffeg47/77fffffffff5fffef667fffffff7g15/7fffffffff7g21/7g17/7g40/efffef",
  "efffff7g14/6ffffffeg17/effffeffffff7f7g143/6fffff77ffffefffff7g14/7g14/7fffffeg18/7g11",
  "/7g17/7g13/e7ff6g19/7g29/c5fffffdg14/7ffdg10/5g122/7ffffff6feg15/efeg14/7g14/effffffff",
  "7g12/7g11/6fffff6fffefefffffefffffeg17/eg88/efffff7g15/eg13/7fff7f6fffffffffeg23/7g17/",
  "6g122/7g19/7g35/5g19/7fffffffffdfff7ffe5feff7ffffffffefc5ffffff5fffffffef6eg20/eff4g29",
  "/d7fffffffff7fffff775"]

/-- Packed bitset 42 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask42 : Nat := sunMask% [
  "6g11/7cffff7g12/eg10/7g21/dfffffff7dg29/6fffeg13/5f7g18/dg20/7ff5g11/5g14/dg13/5g18/7f",
  "6fffff7ffff5g22/7f7g21/577g15/57g11/5ffffd5g109/dffdg16/dg36/dffffddfffffdg14/dg11/dg2",
  "5/dg17/7g35/df7f7g11/7fff7g15/7f7g21/df5fffffffcf7dg11/dffffffffcg15/7fcg15/7g13/cffdc",
  "fdff5fffffff7ff7ff7ffff7fffffffff7dffffffffdg19/eg35/7fffef7f7g23/7fffffffff7g67/7g18/",
  "efffff7ffffdfffffffff7ffeg26/efffff7ff7g28/dg114/eg11/effeg17/7g39/7g11/7g17/7f7g12/7f",
  "f7g49/e7ffffff7g13/7fff7g11/7f6fff6g114/7ffffff6g17/effffefffff7fffff77g22/7g12/7g11/6",
  "fffff6g27/7g84/7fff7fffffffefffff7g35/6g33/7g160/7g35/57g18/7fffffffffdfdfffff4fcff5ff",
  "ffffff6f4fffffff5fffffffef7g15/7fffff4ff5g26/7ffd7fffffffff5f5fff5f5"]

/-- Packed bitset 43 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask43 : Nat := sunMask% [
  "4cfd44eeffee46f54f44f54c4cf544fcf544eefdcdddffdf7ff7f7f4ff44fffd57d5f5d744f5ff54f755ff",
  "ffff66f766f4f54f44f54cffffff66f66e47f64fffffff4cf44cffff4ccffdccffffff7ff77f44ff4ffffd",
  "5fd5f75fc4f4fff4f44ed5f54c66f66ffff44f44f44effff556fff664fff4ffffff4cfffc4ffff64ffffff",
  "dfffdd7ffff74fff45ffff57dfff576g11/cfff44g10/df4fff444cfc4466f66666f4ffccfccc44f464fcf",
  "ff4cefddcddffdd7ff77744ff44fffd57d5f557cefcff7cf44fe7f76666f667f5f45f55f555ccf445e6f66",
  "6c7f4ffccf464c4f544fff464dffdccddfffdffff77c5ff44fffd57f5f5d7c4f4fff4f644c5f544f6f766f",
  "cffcfc6f6444ef555e7f77f66f55f47f75447f554fff556ceffdcdfffddffffffceffdcffff5fd7f57746f",
  "5ff56f55fc7f55476f776f6f55f46f5f4fdf55df7f77ffffffff5f55df7ff7ffdf55ffffdddfdffddfff77",
  "ffdffddfffddff5fd5ff5f5fff5f5ddf5f55ff7f7fffffffffdff5dddf555fffffffff4cf5cf4565cf44ef",
  "cf444defdccddffdd7ff7775cff54fffdd7ffffff5df5ff5df444fff7667ef666fcf4ff7ef666ffffff66f",
  "6f7eefeff66fff67ff6f6fef6f6fefffeffffff7ff7f7g11/7f7f7ff66f6ff76f6f6e7f7f6eefefef6g10/",
  "cdf444effeefc7f4ffc5f554e7f666fff66fdfffddddffddfff777f5ff44fffd5fd5f55fd7f5ffdffcdcd5",
  "f54ce7f666fdfccfd5f7f5cefffeeeffeeceffffcdffecfffffffdffedceffecg12/eeffeeg12/cfffffdc",
  "fffcfdffecg10/efffffff6ef6f666f666eefeef66f6fff6f666fff777g12/7fff7766ffe6fffff7f7ff77",
  "66f6ff76f667e7f76f66f66ef6fe6f77f77f4cf6567ff67646f45f44f5564cf456fcf4f6cefddeffffff7f",
  "f77745ff56fffd57d5f55764f4fffff476c5f5d666f677fcf45f44f4f6cefccf66fe6f66f74f46f44f77f7",
  "7ffcf46fffffffddffdfffffff44ff4ffffd5fdff55f4ff4ff54fd4fffffff66f66ff6f44f7df55f7ff7f7",
  "7ef6f6f6f6ff76f6f676f6f6fef6f6fefffeffffff7ff7f7g13/7f7f77ff7fffffffff7f7f67efef6f6f6f",
  "f76f6f6fefefefefeffeefeffeefefefffffffefffefffffeg12/eefffeg30/effefefffffffffeff4ff64",
  "f6ff66fcff6cf4ff44f4ff44ffff44fcffdefdfffdf7ff77f4fff6ffffd5fdffddf4ff4ff5ff64fcff54f7",
  "ffefffff46f6ff44feff6e67ff66647f44f44f45c44f444fcf444eeffefdfffdd7ff77744ff45ffff77ddf",
  "ddf44f4ff54f64cc5f544effefff4ff4g19/46f4cf44f4c4c4f4c4fcf4efcefdccddffdd7ff7f744ffc4ff",
  "fdf7f5f5d7c4f5fffcfccce5f5e466f6e6fff4df44f4c45cf445ffffff56f45f55f64554f4d5fef66fdffd",
  "cdffffff7ff77754ff45ffff7fd5f5f754f5ff56ff47d5ffc577f667f5f55f5ff445"]

/-- Packed bitset 44 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask44 : Nat := sunMask% [
  "6cfddceefffef6fddf64fdfcfffffffefffffffdddfdffdf7g14/ddfffffff74fdg21/efffff6fffeg13/7",
  "f75g17/5g17/7ff5ff5ffffd5ffff75ffffdfffffffffdfdfff7f7fffff5fff5f55fffff55efff66ffff6f",
  "fffff4g10/7g13/7ffff7g16/577g15/55g16/55g108/edfdcffffeeefffeffedfcfcfffffffffceffffdc",
  "cg12/edffccfffddffffddffdfcfffffffffdg11/dfffffffeef7ef575e7f7fff6f57ff7fff5fffffffff5",
  "7feffffdg12/eefffdfffffffffd7776f5fffffffff7ff7577f777fffffff6f7f7fff77ff7f77ffffffff5",
  "fdfdfffffffdf57ffffdddfdffdffffffffdfffdfffddffffffff5f5fffffffff7f7fff7f7fffffffffdff",
  "fdfdf755fffffffff5cf7ffcf6fffffffcf44ffffdccfdffdfffffff7cfffdfffdg23/7777fff66fcf4fff",
  "ef666g13/efeff66fff6fffffffff6fffffffeffffff7ffff7g15/7ff77f6g11/7ffeffefef7g10/efffee",
  "fffffffffcfffffdf5fffffffff66fffffddffffdfffff77ffff6cfffd5ffff57ffff5g11/dfdeff666fff",
  "dffffffffeefffeg12/effffeg16/ecg12/eeffeg26/dfffdg18/6ff7ff77f7fffffeff67feg11/7g14/7f",
  "fff767fffeg12/77f6g14/7ff6fefffefff7f7ff7ff7767ff676f6ff5fecfffefffffffdf5g14/7fff77ff",
  "fffffffd57ffffd774f4fffffffff7f7f767f67ffff5fff4f4f6g114/7ef7fef6fefff6fefefffffffef6f",
  "ffffffeffffff7g23/7ff7fffffffff7fffffffefff6f6fff6fffefefffefefffffeffffeefefefffffffe",
  "g58/effffeg12/6ff74f6fff6ffff6ff6ffeg11/66feffdefffffdf7fff7f6ffffffffd5ffffddf7ff4g11",
  "/55f7ffefffff7fffff44fefffeefffeeefffcefecfcfcfffffffefceg19/eg18/dfcfffffffffdfdfdfff",
  "ffffcg23/7ffdf74g11/cf4effffdccfdffdf7ffff7fffffffffdfffff5dffcf5g11/5f577f6e6fffefff4",
  "f6c4fcf555fffffff6f45ffffef5fffffffef66ffffdcdg10/77f4ff4dfffffffff5f7g13/7ffd5f7ff67f",
  "ff5ffffffff"]

/-- Packed bitset 45 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask45 : Nat := sunMask% [
  "6g15/df7dg28/7g23/7g30/7g19/77g17/5g20/7ff5g11/5g14/dg13/5fff5f75g11/7fffff7ffffff5g10",
  "/7g13/7g21/577g15/57g16/d5g109/dg17/dfdg17/dg57/dg10/7g14/dg20/eg17/eg14/df7fffdg13/77",
  "g21/7ffff77g10/dfdfffffffdff7ffffffffdffdg28/5g27/dfffdfdff5g10/7cf7ffff7fffffffdff4ff",
  "fffeffdg46/7fff66fff7fffff667g19/7fff7g107/dg10/6g17/7fffffeg10/77ffff7g17/666g120/6ff",
  "fff77f7ffffffff77g28/7fffffeg18/7g16/7ff7fffffffff7f7g72/dg19/effefffffdfffffffeg114/7",
  "ffffff7fffff7g28/7g23/7g12/7g11/7fffff7g99/eg12/7fff7f7g11/7g21/eg11/7f6g33/7f7g15/6g1",
  "22/7ffff75g11/dffeffffffffdg45/77fffe6fffffff5fff4g13/7f45g17/6ffffdeg11/7ff7ff4g26/7f",
  "fdfffff6ffff5ffffffff"]

/-- Packed bitset 46 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask46 : Nat := sunMask% [
  "6effffeefffefeffdf75g11/eg32/dg38/6fffeg13/7f75g17/dg20/5ff5ffffdffffff5g14/dg13/7fff5",
  "f75fffff7fefff7effff7ffffff5g24/7g21/577g15/57g16/d7g109/dffeffffeeffffefffdfdg11/eeff",
  "ffdeg17/cffffddfffffdffdg11/dg11/dfffffffeeffff7fff7fffffffdfffffff5g49/7g11/7fffffff7",
  "f7fffffffff7f7fff77g14/dfdg33/dg17/dg29/dfffffdf77g10/5cf7ffdf7fffffffffecffffdeg22/dg",
  "26/7fff66fff7fffef667g19/7fff7g49/7g49/eg17/eeg23/efffff7fffff7g37/eeg38/eg13/eeg52/6f",
  "ffff77f7ffffffff77g28/7fffffeg18/7g16/7ff7fffffffff7f7fffff7fffff67ff6ff5ffdg32/7g10/d",
  "5fffffdff5g11/7fffff7f67ffff7fff4f6g116/7ffffff6fefff7g11/efeg14/7g23/7g12/7fffffffeff",
  "f6fffff6fffefefffffefffffeg17/eg58/effffeg12/7ff77fefff6ffff6ff7g20/defffffff7fff7f6g3",
  "3/7f7ffefffff7ffffff6g122/7g29/dg29/dg15/7f7fff6fffffff4fffffef77ffffffffef45ffffff5ff",
  "fffffefeefffffeg14/cff4g29/d7ffff6ffff7ffffffff"]

/-- Packed bitset 47 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask47 : Nat := sunMask% [
  "efffffeg116/7g53/7g23/7fffff7fffff7fffffff5effffeg11/5g24/7g22/77g16/5g17/7g111/dfffff",
  "efefffffffffdfdg15/dfcg33/cg29/eg25/7g48/7g17/7g20/7g17/dg53/5g17/7g29/7ff7ffff7g17/dg",
  "12/7g34/7fffffffff6fffff6f6g15/eff7ffff7g24/7g23/7ff6g181/cg12/eg53/eg53/eg20/eg17/efe",
  "fffeg17/eg65/dg146/7ffffffffeg32/7g23/7g20/efffffeg13/eg84/effffeg12/eff7ff6ffffffff7f",
  "f7g17/eg11/7fffff6g17/7ff5g14/7ffffffff7fffff7g128/7g22/cffffff7g40/77ffffeg27/4g53/7g",
  "29/7ffffffff"]

/-- Packed bitset 48 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask48 : Nat := sunMask% [
  "g16/df7g21/dg83/7g17/dg17/7fffffdg10/7dg16/dfffff7fffff5fffff75g11/7fffff7g31/7g21/df7",
  "g15/ddg16/dg130/dfdg15/dfdg138/7ff5g14/7g38/dfdg22/dg28/5g11/7fffff7g30/dffffff7g10/df",
  "fffffdffffdg47/7ffff7fffff777g18/6ffff6g24/7g26/eg14/effefeg138/effffeg17/cg12/eg34/dg",
  "24/7ff7ffffffff6ffeg26/7fffff6g17/7ff6g17/6fefffffffff7g20/eg71/effefffffdg122/7g41/7g",
  "23/7g56/efeg71/eg18/7g11/6g17/eg17/6g15/df7ff5g11/5dg10/7fffff7dg24/cg51/cg11/dfdg36/7",
  "g21/dcffffff7g40/77ffffeg11/6g16/5ffffeg36/dg10/7g18/dfffff7ffff5ffffffff"]

/-- Packed bitset 49 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask49 : Nat := sunMask% [
  "6cfff6eefffe66g17/cfffeg19/eg15/7g18/77fffffcfffff6fffeg13/7f7g47/dfffff7fffdg11/dg13/",
  "7fff5f7fffffff5effffe6g10/5g11/dg12/7fffff7ffff7fffff7fffff77g16/6g17/6g117/efefffeg17",
  "/efffffffeg33/eg13/efffffefffffffffeff7ffffff7ffff77fffffffff5g35/dg13/7g16/7ffff7f7ff",
  "fff7fff7fff7g17/dg51/7f7fffffffffdg17/dg19/4ff7ffdf7g13/efdfcg12/7efff5fffdfffffffffdf",
  "5g13/67ffff6fff6fffef6f6ffffff66ffffeeffff7g12/efefffefffeffffff7g16/7ffffff66f6ffffff",
  "ffe7fff6effefef7g25/6g17/eg55/efffffffffefffff7f7eeg29/dffffeeg16/eeg52/effffeg48/eg17",
  "/effeffffffffefffffeffefefffeg11/7fffff6fff6f6g39/7fffffffdfffff7fff5f5fffffffff5fffff",
  "ff7fffcf7fff4f6fffffdff7fffff77f7ff7ffdfffffffffdfdfffffffffdg10/77fffffffdfffff7ff7ff",
  "5g14/7ff7fffffffffdf7fffffff77efefef6feff7ffff7fffffffefefefeg10/7g23/7g16/67ffefff6fe",
  "fff6fff6fefffefefeffeefeg15/efffeg54/effefeg12/6ff7ffefffffeff6ff7g17/effdffffffff7fff",
  "ff6g17/effcg14/7ffefffff6fffff6ffeff7f6fff7feg19/cfdfceg11/7fffff7ffff7fffff7ffffff64f",
  "5ffffffffe5fff7fffffffcg22/77fdg20/effdfffdg19/df7fffffffdfdffffffffeffff667g11/4feff7",
  "ef7f7ffffff7efcfffffff5fffffffefeg21/efffdfffffffff7f7g13/dfff77ffffffff7fffff6f7"]

/-- Packed bitset 50 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask50 : Nat := sunMask% [
  "6effffeefffe76g17/eg39/7g18/77g11/6fffeg13/7f7g47/dg35/7fff7f7fffffff7effffe6g10/5g24/",
  "7fffff7g16/77g16/7g17/6g117/efffffeg17/eg71/efffffffff7g65/7g37/7g17/dg51/7g49/cfffffd",
  "g15/efdg23/dg35/efffefefefffffff7g65/7g67/eg65/effffffffeeg35/eg70/effffeg66/eg26/eg11",
  "/7fffff6fff6g41/7fffffffdfffffffff7g11/7fffffff7fffff7g122/7efffef6feff7g12/efefffeg10",
  "/7g23/7g20/efff6fefff6fffefffffefeffffeeg17/eg58/effefeg24/eff6ff7g20/dffffffff7fffff7",
  "g17/eg17/7ffefffff7g129/7g25/dg23/df7g23/7f7g11/6fefffef7f7fffffffefcfffffff5fffffffef",
  "eg35/7g19/7fffffffff7ffffffff"]

/-- Packed bitset 51 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask51 : Nat := sunMask% [
  "efffffeffffeeg58/7g35/eg99/7fff7f7fffffff7fffffeeg10/5g24/7g22/77g34/eg117/efffffeg17/",
  "eg71/efffffffff7g65/7g29/7fffffff7g17/dg51/7g49/cg73/eg25/7g65/7g15/7g51/eg65/eg45/eg7",
  "0/effffeg66/eg11/eg14/eg11/7fffff6fffeg59/7g11/7g13/7g14/7g11/7g94/77efffefefeff7ffff7",
  "fffffffefefffeg10/7g23/7g16/6fffefff7fefff6fff6fffffffefeffeeg17/eg58/effeg29/eg77/eff",
  "fff7g13/6fffffeg19/eg41/eg11/7g37/dg73/6g13/7fefffef7f7fffffffefcfffffff5fffffffefeg35",
  "/7g19/7fffffffff7fffff6f7"]

/-- Packed bitset 52 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask52 : Nat := sunMask% [
  "efffffeffffeg23/eg54/7g16/eg69/7g29/7fff7f7fffffff5fffffeg11/5g11/dg12/7g22/77g16/6g17",
  "/6g117/efeg21/eg61/efffffffffefffffffff7g65/7g16/7ffffff7fffff7fffffff7g17/dg51/7g75/d",
  "g47/eg24/7g11/7g29/7g23/77g11/7fff7fffffff7g43/eg65/eg45/eg70/effffeg66/eg11/eg14/eg11",
  "/7fffff6fffeg55/7fff7g11/7fffffff7fffff7g121/77efffefeffff7ffff7fffffffefefefeg10/7g23",
  "/7g16/6fffefffefefff6fff6fffffffefeg21/eg58/effeg107/efffff6g13/6fffffeg19/efffcg37/6g",
  "11/7g11/eg99/6f7g11/7g17/efdfffffff5fffffffffeg35/7g19/7fffffffff7ffffffff"]

/-- Packed bitset 53 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask53 : Nat := sunMask% [
  "effff6effffeg59/7g18/7g16/eg15/7g53/7g29/7fffff7fffffff5fffffe7g10/5g24/7g22/77g16/7g1",
  "7/6g117/efefffeg17/efffffffeg33/eg29/eg14/7g10/7g66/7ffff7g11/7fff7g17/dg53/7g47/6ff7f",
  "fff7g17/dg47/7fffffffff6g14/6g11/7g14/efffffffeffffff7g23/6ff6g47/eg17/eg65/eg116/efff",
  "feg66/effeg14/effefefffeg11/7fffff6fffff6g59/5g17/7fffff7fffff6g116/7ffffefffeff7g14/e",
  "g14/7g23/7g20/efffffefffffffefffffefffeg80/effefeg12/eff7ffeffffffff7ff7g17/eg11/7g23/",
  "effcg14/7ffefffff7ffffffffeffff6fffffeg21/dg41/dg13/7g54/eg52/76g32/cfffffff5fffffffff",
  "eg35/7g19/7fffffffff7ffffffff"]

/-- Packed bitset 54 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask54 : Nat := sunMask% [
  "fffffeeffffe7g23/eg53/6ffffeffffff6ffffefffffffff7fffff7g53/7g17/dfffff7fffff7fffff7ff",
  "fffffdfffffe7g10/dg11/dg12/7g23/7g16/cg12/7ffffeg111/6fffffefefff7g25/eg27/7f7fff6g11/",
  "7f6fff7g11/6f6g12/7g10/7g48/7g17/7ffff7ffffff7ffff7fff7g17/dg53/7g17/7g29/7ff7ffff7g11",
  "/efffffdfffffffff7g23/7g11/7f6fffefffff6g14/6g11/6ffff7g11/eg12/7ff7g20/7ff6ffffffffef",
  "f7f6g33/7g35/7g37/eg36/eg92/efeg12/eg56/effffffffeffffffffefefffeg11/6fffff6fffff5g53/",
  "7fffff5g11/7fffff7fffff7fffff6g115/77ffffeffffff7ffff7g11/eg12/7g23/7g16/6fffefffffeff",
  "fffff6fffefefffeffffffffeffeg13/eg54/effefeg15/6ff6ff6fffff7ff6ffcg14/eg11/7g23/7ff4g1",
  "1/5ff7ffefffff6ff6ff6fffffef6fffefefffdg19/dg39/cg11/dg32/7fffff6ffff5g12/effffcg42/ef",
  "fff46g11/6g20/5fffffef5g45/7fffff5g13/5fffff7fff7ffffffff"]

/-- Packed bitset 55 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask55 : Nat := sunMask% [
  "ffffffeg83/7g11/eg14/7g59/7g17/dfffff7fffff7fffff7fffffffdfffffe7g10/dg11/dg12/7g23/7g",
  "16/dg17/eg111/6fffffefeg57/7fffff6g17/7g11/6g14/7g10/7g66/7g16/7fff7g17/dg53/7g17/7g32",
  "/7ffff7g17/dg45/7f7fffffffff6g14/6g11/6g29/7g23/7ff6g158/eg92/efeg12/eg56/eg17/efefffe",
  "g11/6fffff6g59/7fffff5g11/7fffff7fffff7fffff6g116/7g11/7g29/7g23/7g20/efffffeg17/effff",
  "ffffeffeg68/effefeg18/6g11/6ffcg14/eg11/7g26/cg11/5ff7ffefffff7ffeff6fffffef6fffefeg23",
  "/dg39/cg11/dg32/7g23/effffcg47/56g11/eg26/ef5g45/7fffff5g13/5fffff7fff7ffffffff"]

/-- Packed bitset 56 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask56 : Nat := sunMask% [
  "fffffeeffffeg78/7g86/7g23/7g11/7fffffffdfffffeg11/dg11/dg12/7g23/7g16/eg129/7fffffefeg",
  "59/7fff6g17/7g11/7f7g23/7g66/7ffff7g11/7fff7g17/dg53/7g17/7g32/7ffff7g17/dg47/6g24/6g1",
  "1/6g29/7g23/7ff6ffffffffeffff6g144/eg94/eg12/eg56/effffffffeffffffffefffffeg11/7fffff6",
  "fffffdg53/7fffff5g17/7g11/7g115/77ffffeffffff7ffff7g24/7g23/7g16/6fffefffffefffffff7ff",
  "fffefffeffffffffeffeg68/effefeg15/7g17/cg53/cg17/efffffefffff7fffffff6fffefeg23/dg39/c",
  "g68/eg47/effff66g40/5g65/7g18/"]

/-- Packed bitset 57 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask57 : Nat := sunMask% [
  "fffffeeffffeg24/eg53/7g11/effffeg69/7g23/7g11/7fffffffdfffffeg23/dg12/7g23/7g16/dg17/e",
  "g111/7g65/7fffff6g17/7g11/6g25/7g66/7g16/7g75/7g17/7g32/7ffff7g17/dg84/6g29/7g26/6g158",
  "/eg94/eg12/eg56/eg17/efffffeg11/7fffff6g59/7fffff5g11/7fffff7g11/6g116/7g11/7g29/7g23/",
  "7g20/efffffeg17/eg80/effefeg87/dg11/dg25/6fffefeg23/dg39/cg121/d6g11/eg94/dfffff7g12/"]

/-- Packed bitset 58 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask58 : Nat := sunMask% [
  "ffffffeg29/eg140/7g23/7g19/dfffffe7g22/dg12/7g23/7g146/6g65/7fffff6g11/7fffff7g26/7g10",
  "/7g48/7g17/7g20/7g71/7g17/7g37/7g17/dg47/7g36/6ffff7g24/7ff7g23/6g13/7g144/eg92/eg14/e",
  "g56/eg17/efefffeg11/6fffff6g59/7fffff5g11/7fffff7g128/7g11/7g29/7g23/7g53/eg71/effefeg",
  "87/dg35/ef7fffefeg23/dg39/cg44/7fffff6ffff7g17/cg47/76g125/"]

/-- Packed bitset 59 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask59 : Nat := sunMask% [
  "ffff7fefffffffff5f5g15/dfefffdg17/dg13/5fffff5g23/6fff7fffffffeff77fffff7g17/dfcffdg12",
  "/7fcg14/7dffff7fffffddfdffdfffff7fffff55fcff55ffffffd6fff7effff7g18/dg12/7fffff6g11/df",
  "ffdf7g16/dg12/4fffdefffdfdg12/dffdfdg11/dg10/dfffffff5fffdfffffffdff757dfffff7ff55ffff",
  "fff7ff777fff55f5ff757fff5fdeff6feffffffcffdfcg11/ddffdfcfffffdffffffdg14/7fffff4fffff7",
  "fddff5fdfff7ffffffffeff6fefff57g11/7ffffff7g10/dg19/dfffdfffffffdfffff5ff5ffffff5fdff5",
  "ff7fff7ffff55g10/57dfff77g10/dfdg22/ddg27/5ffffffddfffffffff7g140/6ffff7g24/7ff7g20/7f",
  "f6ff7ffff7g138/effffeffffffeffffeg11/dfffffcg12/eg17/dg16/dg21/7f77ff7ffffffff6ffeg26/",
  "7fffff6g16/77ff6ff7ffff7fffffffff6fefffffffff7g11/effffffdfeg17/cfffdg25/dffffffffdfff",
  "ffdffffffffeffffffffddfcg119/7g11/7g29/7g23/7g40/eg12/effefeg66/effffeg18/6g11/4ffdg12",
  "/dfeg11/7ff7ff4g11/dfffdf5ff5ffdfffffdff5ff7ffffffff7ff6ff5dffffff6fffe76ffff7ffffcfcg",
  "28/7g22/cg11/dg38/4ffff5g16/dcffffdd7g33/dffffff76ffffeg10/d6g16/dg41/dg16/5ffffff7g11",
  "/7ffff55fffffff"]

/-- Packed bitset 60 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask60 : Nat := sunMask% [
  "ffffffefffffffffdfdg21/dg17/dg13/5fffffdg23/6g15/7fffff7g17/dg17/7g17/dg29/5fffff5ffff",
  "fff6fff7effff7g31/7fffff7g11/dfffdf7g29/5fffdg120/effffffcffffcg12/dffffcg12/dg28/dg40",
  "/7g17/dg19/dfffdfffffffdfffff5fffffffff5fffffff7fff7g252/7g24/7g29/7g160/eg17/cg72/7g1",
  "1/6g29/7fffff6g17/7fffff7g16/eg30/eg71/efffffffffdfcg119/7g11/7g29/7g23/7g130/eg18/6g1",
  "1/4g17/eg17/4g11/dfffdf5g29/6fffdg11/76ffff7ffffffeg28/7g73/5ffff5g16/dcffffff7g41/7g1",
  "6/6g16/dg41/dg35/7fffff5fffffff"]

/-- Packed bitset 61 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask61 : Nat := sunMask% [
  "ffffffeg95/6g14/7g59/7g17/dfffff7fffff7fffff7g13/eg36/7g23/7g16/dg12/6ffffeg117/6feg11",
  "/dg15/dfcg27/7fffff4g17/7g11/6g25/7g48/7g17/7g38/dg53/7g17/7g140/6ffff7g24/7g23/7ff6g1",
  "58/eg22/cg84/effeg53/eg17/efeg21/eg65/dg146/7g11/7g29/7g23/7g53/effeg68/effffeg18/6g11",
  "/6ffdg14/eg11/7g23/7ff5g11/5ff7ffffffff7ff6ff7g11/efefffffffffeg53/cg11/dg38/6ffff5g17",
  "/cg47/76ffffeg87/5g23/7ffffffff"]

/-- Packed bitset 62 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask62 : Nat := sunMask% [
  "ffffffeg65/7fffff7g23/6g74/7fffff7g17/7g11/5fffffffd7ffffeg23/dg12/7g23/7g29/7ffffeg11",
  "1/5fffff7g29/dg29/7fffff5fffff7fffff7fffff7g11/7g74/7g17/7g20/7g17/dg53/7g17/7g140/6ff",
  "ff7g24/7ff7g23/6ff7g172/dfffffcg84/eg76/eg234/7g11/7g29/7g23/7g53/effeg68/effffeg33/dg",
  "53/dg29/dfffffff7g15/dg53/cg50/6ffff7g17/cg48/6g92/dg32/"]

/-- Packed bitset 63 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask63 : Nat := sunMask% [
  "g78/5g23/6g41/cg17/eg47/cg53/7fffff6g17/7g29/5g131/cg17/dg137/dfffff5g17/7g256/7g24/7g",
  "23/7fffff7g160/eg17/cg84/6g29/7fffff6g17/7g22/eg48/dg65/dg131/7g29/7g23/7g53/eg71/efff",
  "feg30/dg47/dfffffdfffffdg52/eg102/7ffff7g17/cg48/7g16/6g108/"]

/-- Packed bitset 64 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask64 : Nat := sunMask% [
  "ffffff4f4f0fff4f0f4f4f3fcfcf0f6f6f8fcfdf8fffff3f5fcfff4fef0fff5f4f6f6f2f5f4f8f5f5f1fcf",
  "cf0fcfcf8fff6fff4f4f4fcfefff4f1f1fff4f7fcf1f1f7f6fbf4f2f5fcfbf9fffffff5f0f3f4f0f1fffdf",
  "5f4f4f1f5f0f9fff1fffdf8f3f4f0f9fff1f5f4f4f5f7f7fff6f8f2fffff2fffffffefef8f6f6f4fef9fff",
  "ff4f1f7f0f8fef2f2fff5f5fef8f8f7fffafffff5fef4f4fffffffff1f4f7f1f1fffeff4efaffaffbff94f",
  "aff04fefff5fffffcfbff8ffeff17faff24faffffffff54faff05faff07ffff5efaff44faff0ffbff95fbf",
  "f1dfdffddf9ff9ff9ff9df9ff9dfdfffffbfffdf9ffdffbffbffbffbdf9fffffdffdff9ff9dffff9ff9ff9",
  "df9ffddfdfffff9ff9ffbffb5fcf6e4f9f8fff8f434f9f3fcfcf8f4faf0fcfbf8affffffff8f024f9f4fff",
  "df464fff065fcfe67f9f1fdfcf064fff0aff8f42ffffff6f6f6eff3f3bffffff6f2f3aef6f2f6f2f2fefff",
  "ebffff3bffffff6f2f2fff7f6f7f3f3b7fafaa7fffbbef2fae7f3f3fff3f7b6fef6e5f5f55ffffffff1f11",
  "ffffffdf5f1f5fff1fdf9f99ffff155f1f1fdfbf9fff5ff55fff13df9ff95f9f11ffffff5f1f15ff1ff15f",
  "1f11cfcff6ffffffff8ff34f8ff25fcfffcfafffcfdffeffaff35f8ff2ffffffffdfff4f8ffadf8fff5f9f",
  "f3cf8fff4f8ff2ff8ff36ffff2g108/6f6f664f0f00ff0f014f0f50cfcf8f4faf0fcf9f88ff4ff5df0f08e",
  "f0f0fffdfcc4f2f015f0f905f1f11cf4f444f0f04ff0f505f1f114f7fc74faf8fffffff6faf964f6f8f4f2",
  "f9fcfbf8eff2f9f5fff864f2f8fffffff6f2f875f6f8f5f3f9fcf2f865f2fceff2fc64f2f8fefefee5fcf4",
  "6ff0ff54f0f504f6f4f4f2f4fcfdfffff2f535fff40ffffffff5f556f0f405f0fc8ffffffef2f674f0ff0f",
  "f0f4f4f0f40cfcfcccf9fc8ff8fc9cfffdccfcfdfcfffcfefdfc8ff8fd9df8fc8ffffffffdfcccfafc8df8",
  "fc8ff9ff9efafeecf8ff8ffffc8cf9ff86f6f6f6fff6fff6f6f6f6f7f6f6f7f6f6f6fefffffff6f7f7fff7",
  "f6f6f6fff7f6f6f6f6f7fffff7f7f7fff7fefffef6fff6f6f6fefefff6f66ff3f73ff2f63ff2fffff6f6ff",
  "f2f6fffbfeaff6f73ff6f6fff2f6fff7fe6ff2fe2ff6ff6ff3f73ffffffff2f62ff2f6fffffffff4f46ff0",
  "f02ff0fc5ff0f10ff4f2fffffffffbfafff0f11ff0f0fff0f0fff5f44ff2f08ff4fc4ff1f19ff0f05ff0ff",
  "4ff0f40ffff006fff666fff46ffff0f4fff564fff1f4fff0fcfff8bffff137ffff64fffffffff466fffff5",
  "fff865ffff3cfff065fff1fffff42cfff025fffcc5fff80ffff915fff915fff8f5fff8fffff88ffff995ff",
  "f805g15/df5fffb85fff91ffffe65fffc4ffffc8dffff0ffffff7f1f91ffff014f0f105f5f1f7f2f6fff9f",
  "88ff4ffd5f0ff06f0f0fffffffff0f0fff1f915f1f91cf4f044fcf00ffff514f0f20"]

/-- Packed bitset 65 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask65 : Nat := sunMask% [
  "ffffff7fff9fffffdf7fffbfffffdf7fffffffffdfffffbf7g15/dfffffbf7fffffffffdfffff9fffffdff",
  "fffff7fffdfffffff5fffbg13/7fffff5fffffffffbfffffff7fffbf5fffffffffdfdfffffdg27/df7fffd",
  "g11/bfffffbg11/df7fffdg11/9f7fffffffffbfffffdfffffff7g15/dg11/df7fff9g120/bfffffbg59/b",
  "g23/bfffffbffffff5g10/37fffffdfffff5fffffdffffbg11/b5g17/5g16/75g141/91ffffffdfffdfdff",
  "f9g11/dfdfff9fdfffdffffff7dfff9fffffffdfffdfffffffdfffdffffffbfffff7g23/25fffffcfffffc",
  "g11/7ffffeg12/4fffffdfffff5fffffcfffff4g10/bg228/5g11/7ffff65fffff6g17/dffffedg11/6g11",
  "/5fffffcg17/6g11/dfffdg13/dfffffdfffdg17/dg19/dg17/dfffffffffdfffffdg11/dg17/dfffffcff",
  "fffeeffffdfffffecg10/eeg23/eg10/cffffffdffffff7g17/efffff6g17/7fffff6g17/7g29/eg16/bff",
  "fff3g10/efffffefffffeag10/eg11/eg29/efffffeg18/bfffff5ffffb2ffffeg11/afffff9g11/8fffff",
  "ceffff8ffffff6ffffdfffff9dg10/c8fffff1g10/dfffffdffffffeg10/cfffff8bffff9ffffffeg34/dg",
  "11/cbg12/5fffffffffdd7fffffdfffcf5fffcffffffcffffff5fffce5g17/7fffffffffdffffff65fffcf",
  "ffffecfffffcg16/9bfffff7ffffdfffffefffff8bg11/eg28/dffffffeffffafffffdbffffb2"]

/-- Packed bitset 66 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask66 : Nat := sunMask% [
  "g10/9g17/dg11/dg23/dfffffbg17/9fffffdg131/bg23/dg23/bfffffdg276/bg35/bg190/dg41/dg60/b",
  "g366/eg51/dg23/dg83/dg17/dfffffdg18/dg46/dg37/eg23/eg64/bfffffbg101/bg11/bg40/dg23/dg1",
  "1/ddg16/dg29/9g47/dg47/dg65/dffffffdg23/bg82/dfffffff"]

/-- Packed bitset 67 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask67 : Nat := sunMask% [
  "g10/9fffffdg11/dg11/dg29/bg17/9fffffdg11/dg41/bg23/dg35/dfffffdg11/bfffffbg41/bfffffdg",
  "35/dfffff9g234/3g35/bg35/7g142/d7g34/dg17/dg36/7g23/2g29/eg323/eg88/dg71/dg11/dg17/dff",
  "fffdg65/dg37/eg23/eg64/bfffff3g23/bg130/dfffff9g17/dg11/dg30/eg17/bg11/eg70/ddg10/dg12",
  "/cg11/eg35/7ffffdffffffcfffffcg16/9g11/dg65/bfffffdfffffff"]

/-- Packed bitset 68 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask68 : Nat := sunMask% [
  "ffffff7fffdfffffdg11/df7g41/7fffffffffdfffffdg13/7fffdfffffff5g17/7fffff5g23/dg11/dg33",
  "/df7g33/df7fffdg11/dg41/dg13/7g227/7g11/7fffffdfffff5fffffdg35/5g17/5g141/d7g10/dfdfff",
  "dg11/dfdfffdfdfffdg31/dg16/7g23/6ffffffefffffeg16/eg12/eg23/eg239/7g11/7ffff67fffff6g3",
  "5/6g35/6g11/dfffdg13/dfffffdfffdg17/dg19/dg17/dfffffffffdfffffdg115/7g23/7g41/7g52/7g1",
  "0/efffffefffffeg11/eg41/efffffeg77/dg11/dfffffdg11/dg30/eg29/eg46/eg13/5fffffffffdd7ff",
  "fffdfffdf5fffcg13/dffffedg27/dfffffff5fffcfffffecfffffeg16/dg11/dfffffefffffeg41/dg11/",
  "efffffdfffffff"]

/-- Packed bitset 69 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask69 : Nat := sunMask% [
  "g10/dg17/dg53/dfffffdg155/dfffffdg11/dg283/7g11/7fffffdfffff5fffffdg35/5g17/5g142/7g10",
  "/dfdfffdg11/dfffffdg12/7dfffdg19/dg40/7ffffffefffffeg53/6g239/7g16/77fffff7g35/7g47/df",
  "ffdg13/dfffffdfffdg17/dg19/dg17/dg149/efffffeg23/eg70/7g10/efffffefffffeg11/eg41/effff",
  "feg24/7fffff7g53/7g10/dg11/ddg16/dg29/cfffffdg41/dg11/eg13/7g21/df7fffeg55/7fffcfffffe",
  "dg34/dfffffefffffeg41/dg11/efffffdfffffff"]

/-- Packed bitset 70 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask70 : Nat := sunMask% [
  "ffffff7fff5fffff4f7g11/6fffefffffdfffff7f7g23/7g15/5fefffefffffff6fff4fefffff7fff5ffff",
  "f7feg11/7fff5feg11/7fff7f6fffdg11/5f7g15/7f6fffffffff5f6fff5f7fffffffff7fffff6g13/6fff",
  "6fefffffffff5f7fffffffffeg11/df7g15/5g11/4f7fffdg114/dfffffdg11/dg17/dg47/dg11/dffffff",
  "7fffff7g23/6fffffeg16/7eg17/7fffff7g10/76g17/efff6effff7fffffff6ffffeffffff6fff6fefffe",
  "fffff7fffffffefffeg19/7g23/6fff6effff55g10/5g13/7fff5fffffddffffd5ffffdfffffdg19/7fff7",
  "fffffff7fff77ffffff7fff77g18/effff6ffffffefffffeg10/7fffff6g36/effffefffff7g222/6fffff",
  "7g11/6g11/7fffffeffffeffffff7ffff66g23/7g11/7ffffeffffff7g10/eg12/effffeffffffefffdfeg",
  "16/eg36/effffeffffdfefffdeg114/7fff7fffff6feg11/6fff6fefffffffff7f7fff7g17/7f7g21/efff",
  "ff6fffffefffff6fffff7fffff6g17/6g17/6g29/7g11/6fffffeg11/5g41/5fffff5g17/5g17/5g11/5ff",
  "fff5fefffeeg10/efeffffeg10/eg18/eeg45/eeg12/7ffffdffffdf7g11/7fffcffffffcffffdd7ffff67",
  "g15/df7g16/77fffe6ffffccfffff4g16/5g17/6fffffeg17/cg11/7g23/6fffff5fffffff"]

/-- Packed bitset 71 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask71 : Nat := sunMask% [
  "ffffff7fff5fffffdf7g11/6g17/7g23/7g15/5feg11/6fffdg31/7fffdg65/df7fffdg11/7fffff7g19/e",
  "fffffffff7f7g21/df7g15/5g11/5f7fffdg223/7g23/7g41/7g16/77g141/5g17/5g11/d5ffffdfffffdg",
  "23/7g24/7g23/6g23/7fffffeg288/7g11/7g22/eg24/7g63/dg71/dg115/7fff7fffff7g13/6fff7g11/7",
  "f7fff7g17/7f7g27/7g17/7fffff7g17/7g47/7g71/5g23/5g17/dg11/5g30/eg29/eg60/7fffffffffdf7",
  "g15/dg12/dfffffe7g17/7g16/77g10/cfffff4g16/dg41/dg41/5fffffff"]

/-- Packed bitset 72 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask72 : Nat := sunMask% [
  "ffffff7fffffffffdf7g11/6g17/7g23/7g15/dg13/eg39/dg23/dg11/dg29/dfffffdf7fffffffff7ffff",
  "f7g29/7f7g21/df7g15/5g11/dfffffdg217/7g29/7g58/77g27/7g23/7g11/7g59/7fffff5g11/5g17/5g",
  "11/d5g42/7fff77g10/77g23/6g23/7g47/efffff7g222/6g17/6g11/7g17/7g41/7g35/effffeffffffeg",
  "59/eg11/efffdeg114/7g23/7g17/7g23/7g147/5g41/5fffff7g17/dg17/5g11/7fffff5feg17/effffeg",
  "30/eg69/df7g15/dg11/ddffffff7g15/df7g16/77ffff6fffffcfffff4g34/7g23/dg35/7fffff5ffffff",
  "f"]

/-- Packed bitset 73 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask73 : Nat := sunMask% [
  "ffffff7fffffffffdf7g11/6fffffffffdfffffff7g23/7g15/dg13/6g35/7fffdg13/7fffff7fffdg31/7",
  "fffffffffdf7fffdg47/df7g21/df7g15/dg11/df7fffdg132/dg65/dg48/7g41/7g17/7g141/dg17/dfff",
  "ffdfffffddg10/dg48/7g23/6ffffffeg22/7g36/effffeg234/7g11/7g11/7g17/7ffff76g40/effffff7",
  "g35/efffffeg53/efffffffffdfefffdg115/7g23/7g17/7g23/7g213/dg17/dg17/dg24/eg100/df7g11/",
  "7fffdg12/d7ffff77g34/77g16/4g16/dg41/dg41/dfffffff"]

/-- Packed bitset 74 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask74 : Nat := sunMask% [
  "ffffff7fffffffffdg13/6g17/7g23/7g15/dg13/6g11/7g23/7g17/7fffff7g35/7fffffffffdf7fffdg3",
  "1/6fffeg11/df7fffffffffeg13/7g15/dg11/cf7g136/dg77/dg12/7g23/7g22/7g18/7g17/7g141/dg17",
  "/dfffffdfffffddffffdfffffdg48/7g23/6ffffffefffffeg16/6g36/eg251/7g11/7g22/6eg47/7g35/e",
  "g59/efffffffffdfefffdg115/7g23/7g17/7g23/7g87/eg41/efffffeg77/dg17/dg11/dfffffdg24/eg2",
  "9/eg46/eg23/df7g11/7fffcg12/d7ffff67g35/7fffefffffecfffff4g16/dg17/efffffeg53/efffffdf",
  "ffffff"]

/-- Packed bitset 75 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask75 : Nat := sunMask% [
  "ffffff6fffefffffcg13/efffffffffcfffffff5fffffefffcg13/5fffffdfffffffffdg13/6g11/6g11/d",
  "g11/cfffffcfffdfffffff7fffff6fffdfffffffdg23/6fffffffffdf4g11/6fffefffffeg13/efffcg11/",
  "df7fffffefffeg13/7g15/dg11/cf7g16/efffffdfffff4g17/cg53/7g11/5g18/dffffdg12/dffffdg72/",
  "7g23/dfffdfdfffdg17/dfffffffdfffff5fffffffffdfffffdf7g256/6ffffffeg17/7g29/7g11/effffe",
  "ffffff6ffffeg118/eeffffedfffff4g16/edg10/efffffeg48/5ffffff7g11/7ffff6g24/7fffff6g17/7",
  "g22/effffff7g15/efffffffdg17/cg15/cg37/efffffffffcfcg119/7g11/7g29/7fffff7g17/7g51/eg2",
  "3/eeg10/efffffeg35/eeffffeg77/dg11/dfffffdg11/dg17/e6ffffeffffffeg76/effffff7g16/dd7ff",
  "ff5g10/efffffdcfffffd7fffff7g27/dfffffff7fffefffffeffffff4g16/dg17/efffffeg17/dg35/eff",
  "fffdfffffff"]

/-- Packed bitset 76 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask76 : Nat := sunMask% [
  "g16/dg13/eg17/5g23/5g15/dg13/6g23/dg11/dfffffcfffdfffffff7fffff6fffdfffffffdg23/6fffff",
  "ffffdf4g35/efffcg11/df7fffffffffeg13/7g15/dg11/cf7g131/dffffdg12/dg101/dfffffdfffdg17/",
  "dg13/5g15/df7g256/6ffffffeg17/7g29/7g11/eg16/eg131/6g16/eg11/efffffeg67/7ffff6g30/6g47",
  "/7g41/cg15/dg37/efffffffffdfcg131/7g29/7fffff7g17/7g75/eg11/eg41/efffffeg77/dg17/dg11/",
  "dg107/eg25/7g15/eg12/d7g41/7fffefffffeffffff4g16/dg17/efffffeg53/efffffdfffffff"]

/-- Packed bitset 77 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask77 : Nat := sunMask% [
  "ffffff7fffffffffdg23/dg31/5g15/dg13/6g11/7g29/cfffdfffffff7fffff6fffdg31/7fffffffffdf4",
  "g11/7g39/df7g23/7g15/dg11/df7g131/dffffdg12/dffffdg100/dfdfffdg17/dg13/5g15/df7g256/7g",
  "24/7g29/7g11/effffeg143/eg90/7g11/7g29/7fffff6g17/7g22/eg48/cg53/efffffffffdfcg119/7g1",
  "1/7g29/7g23/7g76/eg53/eg82/dg17/dg42/eg100/df7g21/dcfffffd7g41/7g16/4g16/dg41/dg41/dff",
  "fffff"]

/-- Packed bitset 78 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask78 : Nat := sunMask% [
  "g78/dg23/6g41/cg17/eg47/cg53/7fffffeg17/7g29/7g100/7g11/7g18/dg17/dg107/dg29/dfffff5g1",
  "7/7g256/7g24/7g29/7g23/6ffffeg131/6g17/dg84/7ffff6g24/7fffff6g17/7g22/eg48/cg65/cg131/",
  "7g29/7g23/7g130/eg227/7g18/7ffff7g17/effffff7g41/7g16/6g108/"]

/-- Packed bitset 79 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask79 : Nat := sunMask% [
  "g30/eg47/dg23/6g35/cfffffcfffdfffffff7fffffefffdfffffffdg23/7fffffffffdf4g35/efffcg11/",
  "df7fffffffffeg13/7g29/7g22/dfffff6g17/cg65/7g18/dg17/dffffdg96/dfffdfdfffdg17/dg13/5ff",
  "fffffffdfffffff7g256/7ffffffeg17/7g29/7g23/6ffffeg131/6g83/7g23/6g30/eg89/cg15/cg47/cf",
  "cg131/7g29/7g23/7g213/dg11/dg17/dg107/eg25/7g15/effffffeffffff7g41/7fffefffffeffffff6g",
  "40/eg53/efffffdfffffff"]

/-- Packed bitset 80 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask80 : Nat := sunMask% [
  "g24/dfffcf7g17/5g21/efffffff5fffdfffffdg13/5g23/dfffff7f6fff4fffffcfffdfffffff7fffffeg",
  "11/4fefffff6fffff7fffffffff4fffdfffffdf4g33/df7fffdg11/df7f7g11/7fffffffff7g15/dg13/7g",
  "22/dfffff5g29/7g14/efffffeg26/dfffff5g20/dffdg44/dg11/dg17/dffdg24/7fffffdfffdf5fffffd",
  "fffdfffffffffdfd7ffdfdg11/df5fdfffffdfdfffffdf5fffdg138/7g10/dfdfffdfdfffdfffffdfdfffd",
  "fffffdffffff7g41/7g20/eff77fefffeg17/7ffff7g36/6g139/7ff7ff7ff7g50/7g32/7g23/7ffffff6g",
  "21/efefffefffffff6fffffff6fffff7g13/efffffff6g23/dfffffcfffcfcfffcfcg15/cg13/efffffdg1",
  "7/efffffffffcfcg127/eg15/7g17/7g19/efff7g52/7ffefffff7feg11/efffffffff7fefffffffff7fe7",
  "ffffffff7g19/efffffeg21/7ff7ff5ff7ffdg23/7fffffdfffff7fffffffdfffffffffdfdfffffdg11/df",
  "fffff7g40/eg59/eg25/7ffff5ffffdf7fffcg13/7g29/7g11/7fffcfffffedfffff7g26/dfdfffffeffff",
  "fefffdg29/dfffffdfdg11/cfffffdfffffff"]

/-- Packed bitset 81 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask81 : Nat := sunMask% [
  "g24/dfffdf7g47/dfffdfffffdg155/dfffffdg11/dg41/dg253/7fffffdfffff5fffffdg16/7g18/5g17/",
  "5g142/7g10/dg17/dfffffdfffffdffffff7g65/77fffffeg22/7g36/6g256/7ffffff6g35/6g65/cfffcf",
  "cfffcg17/cg13/efffffdg17/efffffffffcg240/7g10/eg11/eg11/eg41/efffffeg24/7fffff7g64/dg1",
  "1/dg47/eg59/eg25/7g11/7fffeg55/7fffefffffeg35/dfffffefffffeg41/dg11/efffffdfffffff"]

/-- Packed bitset 82 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask82 : Nat := sunMask% [
  "g24/dfffdf7g47/dfffffffffdg13/7g23/dg11/5g35/dg23/5fffffffffdf7g33/dfffffdg11/dg41/dg1",
  "50/dg77/dg24/7fffffdfffff5fffffdg35/5g17/5g256/77fffffeg22/7g36/6g148/7g83/7g23/7fffff",
  "f7g23/eg11/eg35/6g23/dfffffcfffcfcfffcg17/cg13/efffffdg17/efffffffffcfeg238/7g10/eg11/",
  "eg11/eg41/efffffeg77/dg11/dfffffdg11/dg107/eg25/7fffffffffdf7fffcg55/7fffcfffffedg34/d",
  "fffffefffffeg53/efffffdfffffff"]

/-- Packed bitset 83 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask83 : Nat := sunMask% [
  "g78/5g47/dg11/cfffffcfffdg13/eg11/dg23/5fffffffffdfcg39/dg11/dg84/5g83/dg23/dg102/7g11",
  "/dfffffdfffdg17/dg11/dfdfffffffffdfffffff7fffdg252/7ffffffeg59/6g148/7g107/7g30/eg89/c",
  "g15/cg19/dg17/efffffffffcfcg261/eg11/eg41/efffffeg77/dg11/dg17/dg107/eg25/7ffff7g10/eg",
  "55/7fffefffffeg41/efffffeg53/cfffffdfffffff"]

/-- Packed bitset 84 in the quad geo1r02neg y certificate. -/
noncomputable def certificateQuadGeo1R02NegYMask84 : Nat := sunMask% [
  "g24/dfffdg49/7fffdg161/dfffffdg11/dg129/efffffeg26/dg26/dffdg44/dg11/dg17/dffdg24/7fff",
  "ffdfffdfdfffffdfffdfffffffffdfffffdg13/dfdfdfffffdfdfffffff7fffdg249/eff77fffffeg59/6g",
  "256/7ffffffeg21/efefffefffffff6g13/7g13/eg31/dfffffcfffcfcfffcfdg15/cg19/dg17/efffffff",
  "ffcg129/eg53/eg56/7ffefffff7feg11/efffffffff7feg41/efffffeg33/dg29/dg23/dfdg17/dg107/e",
  "g25/7ffff7g10/eg55/7fffefffffeg33/dfdfffffefffffefffdg37/dg11/cfffffdfffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R02NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R02NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R02NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R02NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R02NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R02NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R02NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R02NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R02NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R02NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R02NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R02NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R02NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R02NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R02NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R02NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R02NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R02NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R02NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R02NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R02NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R02NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R02NegYMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R02NegYMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R02NegYMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R02NegYMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R02NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R02NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R02NegYMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R02NegYMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R02NegYMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R02NegYMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R02NegYMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R02NegYMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R02NegYMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R02NegYMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R02NegYMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R02NegYMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R02NegYMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R02NegYMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R02NegYMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R02NegYMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R02NegYMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R02NegYMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R02NegYMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R02NegYMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R02NegYMask46
private noncomputable def m47 : Nat := certificateQuadGeo1R02NegYMask47
private noncomputable def m48 : Nat := certificateQuadGeo1R02NegYMask48
private noncomputable def m49 : Nat := certificateQuadGeo1R02NegYMask49
private noncomputable def m50 : Nat := certificateQuadGeo1R02NegYMask50
private noncomputable def m51 : Nat := certificateQuadGeo1R02NegYMask51
private noncomputable def m52 : Nat := certificateQuadGeo1R02NegYMask52
private noncomputable def m53 : Nat := certificateQuadGeo1R02NegYMask53
private noncomputable def m54 : Nat := certificateQuadGeo1R02NegYMask54
private noncomputable def m55 : Nat := certificateQuadGeo1R02NegYMask55
private noncomputable def m56 : Nat := certificateQuadGeo1R02NegYMask56
private noncomputable def m57 : Nat := certificateQuadGeo1R02NegYMask57
private noncomputable def m58 : Nat := certificateQuadGeo1R02NegYMask58
private noncomputable def m59 : Nat := certificateQuadGeo1R02NegYMask59
private noncomputable def m60 : Nat := certificateQuadGeo1R02NegYMask60
private noncomputable def m61 : Nat := certificateQuadGeo1R02NegYMask61
private noncomputable def m62 : Nat := certificateQuadGeo1R02NegYMask62
private noncomputable def m63 : Nat := certificateQuadGeo1R02NegYMask63
private noncomputable def m64 : Nat := certificateQuadGeo1R02NegYMask64
private noncomputable def m65 : Nat := certificateQuadGeo1R02NegYMask65
private noncomputable def m66 : Nat := certificateQuadGeo1R02NegYMask66
private noncomputable def m67 : Nat := certificateQuadGeo1R02NegYMask67
private noncomputable def m68 : Nat := certificateQuadGeo1R02NegYMask68
private noncomputable def m69 : Nat := certificateQuadGeo1R02NegYMask69
private noncomputable def m70 : Nat := certificateQuadGeo1R02NegYMask70
private noncomputable def m71 : Nat := certificateQuadGeo1R02NegYMask71
private noncomputable def m72 : Nat := certificateQuadGeo1R02NegYMask72
private noncomputable def m73 : Nat := certificateQuadGeo1R02NegYMask73
private noncomputable def m74 : Nat := certificateQuadGeo1R02NegYMask74
private noncomputable def m75 : Nat := certificateQuadGeo1R02NegYMask75
private noncomputable def m76 : Nat := certificateQuadGeo1R02NegYMask76
private noncomputable def m77 : Nat := certificateQuadGeo1R02NegYMask77
private noncomputable def m78 : Nat := certificateQuadGeo1R02NegYMask78
private noncomputable def m79 : Nat := certificateQuadGeo1R02NegYMask79
private noncomputable def m80 : Nat := certificateQuadGeo1R02NegYMask80
private noncomputable def m81 : Nat := certificateQuadGeo1R02NegYMask81
private noncomputable def m82 : Nat := certificateQuadGeo1R02NegYMask82
private noncomputable def m83 : Nat := certificateQuadGeo1R02NegYMask83
private noncomputable def m84 : Nat := certificateQuadGeo1R02NegYMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [33652, 38721, 153140, 97289, 5601, 76486, 38797, 153171, 33806, 219, 13745, 19458, 365, 31598,
    5759, 19408, 5634, 25477, 31553, 149, 49632, 17952, 153189, 71936, 141148, 81181, 71908,
    71935, 380, 76545, 76644, 68658, 154937, 55717, 72302, 39118, 71566, 34538, 101548, 91320,
    196808, 31832, 91591, 97469, 46557, 108975, 150245, 76676, 130964, 161577, 19757, 60504,
    130909, 134274, 25604, 34493, 39708, 153769, 122215, 53125, 6965, 61310, 161553, 13992, 49346,
    34051, 90476, 52816, 34240, 134857, 90521, 38911, 165626, 547, 61931, 153213, 95472, 148343,
    46349, 33980, 194034, 150037, 19951, 39066, 71534, 62795, 49389, 171926, 6094, 78159, 130801,
    14162, 127404, 72095, 136012, 72521, 186404, 95693, 90921, 87415, 17781, 124220, 70875, 66057,
    137154, 39931, 165671, 149116, 162968, 135271, 114838, 102067, 7323, 131330, 86192, 46693,
    14709, 128376, 91510, 124609, 72422, 77275, 17669, 115637, 20211, 119178, 32771, 98176, 40676,
    201366, 166672, 135139, 67973, 2713, 30963, 158221, 96300, 64067, 158206, 165432, 125055,
    56522, 24045, 15897, 68591, 64243, 98438, 67900, 82107, 98478, 49976, 8913, 169094, 2272,
    171535, 15977, 77157, 47197, 164831, 167859, 181347, 67742, 178446, 179464, 77945, 154554,
    191307, 7679, 22920, 154334, 97720, 94753, 76944, 159431, 145662, 134374, 105308, 26422,
    178168, 105338, 35203, 118867, 47373, 68534, 171971, 122234, 73208, 141977, 115759, 47039,
    8379, 77344, 20290, 26690, 57072, 35993, 135708, 51753, 67089, 63519, 2643, 85133, 150772,
    188123, 9208, 63962, 30192, 73387, 36141, 2095, 57395, 115721, 64184, 54995, 137389, 146034,
    85242, 24747, 19154, 150701, 154639, 40942, 22199, 169081, 22386, 63327, 55523, 1646, 59692,
    111654, 105417, 47269, 161795, 122651, 201390, 135285, 53274, 68829, 47416, 105657, 41702,
    22945, 24595, 8476, 95775, 9088, 109249, 69167, 35965, 1894, 27109, 27404, 23020, 105692,
    183474, 57328, 159531, 149912, 166104, 71397, 69323, 111596, 98403, 8157, 47608, 24728, 69357,
    73868, 91700, 26943, 67337, 136840, 98938, 162290, 97841, 103900, 145087, 61566, 20435, 61568,
    98973, 171964, 92707, 77371, 41776, 24672, 112277, 153299, 92958, 14874, 26917, 73605, 169110,
    150957, 172022, 201395, 69753, 143868, 193511, 201410, 42883, 138087, 172246, 16105, 122757,
    201431, 153420, 125146, 48311, 114936, 168357, 71672, 95960, 175023, 3812, 16190, 172300,
    157697, 201455, 127096, 123270, 201469, 132484, 3886, 172313, 112538, 172341, 171285, 201481,
    112582, 157728, 114427, 201494, 96006, 142459, 193694, 201515, 151510, 181467, 201521, 53883,
    201545, 128237, 151575, 43525, 151605, 127527, 127542, 154778, 128316, 36942, 58038, 60963,
    149179, 201564, 128816, 188382, 201570, 10783, 157802, 179617, 162810, 142571, 172421, 58110,
    116793, 158838, 191565, 37051, 112760, 58161, 186896, 125672, 201597, 169727, 58200, 151786,
    172550, 185325, 123505, 103473, 167218, 58255, 172623, 169834, 107163, 74561, 172645, 99921,
    58300, 4690, 104970, 201600, 161349, 123605, 174625, 172656, 158946, 60324, 95116, 172700,
    190985, 130665, 94174, 129003, 142909, 201620, 107378, 120414, 152037, 44336, 96193, 86380,
    148248, 201640, 168730, 143989, 201655, 144883, 160632, 201668, 168746, 107574, 161414, 78603,
    178290, 182424, 147070, 21400, 172762, 172783, 133261, 172822, 78620, 172959, 124906, 29039,
    173017, 173036, 164269, 16656, 201684, 12245, 139995, 107896, 177026, 86672, 173129, 100628,
    117550]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [173141, 176594, 94569, 104425, 140949, 201700, 115462, 45118, 187965, 201719, 173199, 144311,
    152432, 5441, 167488, 201742, 64992, 120549, 144640, 111047, 156928, 173248, 201745, 173299,
    201764, 68308, 201787, 66802, 114556, 45241, 84466, 152539, 124582, 175336, 144673, 152553,
    192392, 201350, 114632, 201805, 133876, 139812, 162387, 143376, 12846, 201815, 66913, 78713,
    183204, 38473, 119142, 133921, 12905, 84687, 126790, 201838, 201854, 171832, 201857, 103622,
    167640, 134052, 16914, 45700, 105124, 201876, 173953, 101008, 201901, 201908, 113682, 124122,
    108640, 173487, 45806, 201921, 201944, 25117, 101150, 125285, 153552, 45972]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [23499, 54004, 134827, 35, 13593, 32594, 17163, 80625, 46118, 13838, 94634, 67610, 105190,
    46137, 21930, 19970, 61869, 31822, 31938, 51120, 5800, 29751, 144084, 111540, 80660, 32493,
    126841, 59595, 60866, 150274, 136481, 76846, 17462, 76874, 1599, 25702, 34433, 105212, 96851,
    1103, 1574, 67638, 110188, 111680, 47283, 68857, 35246, 87582, 33963, 875, 63103, 81633, 930,
    5990, 19713, 134401, 968, 31796, 60486, 153260, 17995, 72197, 62827, 51044, 118153, 166547,
    40074, 47756, 7749, 66270, 72744, 32088, 56684, 171692, 98147, 35880, 7494, 35006, 70795,
    35915, 20655, 159461, 53386, 120124, 174853, 20744, 143769, 93064, 192097, 153817, 36035,
    154965, 141893, 178482, 190594, 63619, 150639, 71414, 54931, 145475, 69490, 193544, 193921,
    167584, 121482, 191853, 45263, 148644, 130414, 21471, 155006, 143327, 45318, 194269, 201957,
    59291, 59303, 65377, 201976]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [158141, 205, 297, 13716, 139284, 71978, 150210, 110765, 46225, 141529, 19532, 72004, 34331,
    53217, 52594, 7834, 15654, 137297, 131826, 2584, 3147, 158423, 8047, 193367]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [158141, 205, 13716, 139284, 46225, 20490, 150210, 14436, 141529, 35175, 17170, 34331, 46479,
    53217, 67597, 5894, 5917, 62986, 52594, 72575, 15654, 56323, 168389, 69197, 126053, 3147,
    68981, 193367]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [50351, 13687, 139284, 19479, 71978, 150210, 20490, 141529, 66073, 30944, 19532, 13742, 5894,
    129875, 59740, 15654, 40287, 168389, 2584, 154901, 201988, 29311, 202014]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [45987, 297, 139284, 150210, 13687, 72004, 66073, 14289, 19532, 1019, 53217, 52594, 59740,
    30944, 41101, 137297, 2584, 8510, 114015, 202030, 202033]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [54004, 35, 13591, 32681, 22423, 17170, 136481, 33392, 32594, 25451, 13895, 5668, 46167, 139284,
    159356, 50351, 61115, 18790, 130769, 81760, 80625, 13838, 46137, 150014, 59595, 19874, 155410,
    126841, 52483, 17217, 17418, 6838, 13632, 134150, 140083, 25735, 55826, 20490, 60866, 76573,
    155365, 137049, 81805, 23522, 33927, 110188, 25702, 115478, 150210, 49501, 79107, 14436,
    62986, 62827, 62846, 167900, 141529, 17434, 134401, 31796, 31822, 34691, 6816, 5917, 970,
    150100, 150185, 96859, 150054, 31046, 5894, 35029, 19632, 111680, 145002, 131197, 154316,
    161510, 150456, 155558, 98595, 171692, 40287, 35006, 109276, 174853, 3085, 93064, 81318, 2053,
    35580, 32990, 54652, 46720, 46479, 76874, 153260, 17995, 1344, 202055, 66117, 26273, 149860,
    125810, 39991, 189707, 87361, 154678, 34844, 92393, 86054, 127823, 7749, 72744, 56684, 98147,
    15654, 7494, 154380, 35246, 35915, 63383, 159584, 113978, 82074, 186691, 168389, 2575, 9563,
    192097, 154965, 98715, 79394, 161196, 178482, 51217, 163014, 136045, 85783, 35549, 63619,
    30042, 8631, 150639, 140823, 71414, 131460, 67283, 18347, 42056, 54442, 24799, 137569, 27522,
    194146, 191343, 69419, 69490, 172107, 159913, 145515, 173935, 202071, 172384, 106916, 74030,
    202085, 202107, 168633, 126505, 36875, 106970, 151616, 86872, 19244, 192027, 193935, 167584,
    154901, 21471, 201957, 201976, 143439, 29311]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [23499, 134827, 158141, 13716, 205, 17163, 21545, 38857, 46118, 80660, 94634, 55711, 105190,
    19479, 119496, 136445, 19713, 19970, 111540, 46245, 183770, 34641, 67638, 1599, 50930, 154661,
    40074, 47756, 72575, 70795, 20746, 105528, 69197, 126053, 190594, 163229, 193544, 193367,
    121482, 45263]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [23499, 5519, 13716, 60435, 90, 21545, 205, 134188, 134748, 46118, 50888, 38857, 136445, 18716,
    33664, 119496, 49465, 50930, 19713, 154661, 46245, 97690, 34641, 1599, 105186, 111540, 131140,
    15129, 63081, 20746, 69197, 53539, 148728, 94881, 146122, 163229, 185089, 191853, 154997,
    70344, 38522, 79969]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23499, 134827, 60435, 124164, 21545, 17163, 90, 54205, 119496, 136445, 67608, 18716, 183770,
    150274, 19479, 66073, 50930, 129875, 6724, 19397, 97690, 134342, 34747, 39036, 72197, 32088,
    35226, 101800, 120124, 140788, 8019, 146122, 163229, 121482, 154997, 143327, 202014]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [23499, 134827, 67610, 17163, 51120, 46118, 80660, 94634, 19970, 105186, 19479, 111540, 19713,
    66073, 129875, 183770, 34641, 79031, 67638, 1599, 72197, 40074, 47756, 59740, 32088, 120124,
    20746, 126053, 141893, 190594, 121482, 148644, 130414, 202116, 143327, 201988, 202014]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [54004, 25152, 32681, 17163, 13687, 25525, 50351, 33741, 17418, 46188, 13934, 21904, 141529,
    78264, 150014, 17217, 19532, 103674, 46137, 31670, 17710, 19507, 17205, 144084, 13838, 145732,
    25451, 183770, 46110, 13632, 81760, 68610, 20488, 167900, 101491, 111552, 18834, 168472,
    129875, 23634, 13742, 19479, 110188, 55999, 54616, 17620, 150210, 79206, 51120, 6724, 59845,
    150054, 62827, 23816, 22028, 97690, 930, 31046, 79031, 34047, 39647, 150100, 19646, 111462,
    49336, 150274, 49273, 63103, 66073, 34656, 5917, 970, 21647, 59740, 162511, 171692, 24576,
    126118, 68778, 17398, 46479, 134401, 17462, 5885, 31792, 50928, 72197, 141717, 111680, 51272,
    131197, 90552, 26273, 161510, 150456, 98619, 46846, 167719, 7749, 80786, 32088, 17827, 7822,
    15654, 124466, 169036, 40287, 125982, 169055, 202132, 141237, 82078, 129614, 166584, 60612,
    137490, 154965, 127437, 49925, 120136, 41515, 98909, 96096, 136123, 105212, 145340, 39076,
    166547, 125820, 92383, 87361, 34844, 177265, 59770, 40330, 73191, 35915, 47847, 150564, 59961,
    129598, 111796, 8438, 131412, 112228, 109276, 9563, 93064, 9173, 153817, 69208, 60524, 81318,
    141893, 66446, 166123, 8631, 140823, 131462, 67283, 82451, 114755, 134505, 93136, 153242,
    155684, 18309, 30392, 114707, 80591, 139958, 20977, 2268, 161587, 95865, 32990, 87869, 69490,
    88016, 69811, 106391, 126442, 43182, 28050, 126485, 202107, 83269, 168633, 85279, 88539,
    185175, 168042, 4124, 202157, 202161, 50111, 173658, 202188, 168671, 12427, 170319, 202199,
    202213, 121482, 148644, 202116, 84524, 143327, 202238, 161483, 201957, 65377, 201976, 202014,
    113575, 152871, 129490, 16991, 76343, 134102, 168975, 139227, 108797, 175433, 45902, 124501,
    17056, 202253, 173824]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [134827, 45987, 13591, 80625, 22423, 13895, 139284, 33745, 5668, 32594, 17170, 124657, 94634,
    18790, 31059, 101284, 17567, 137049, 173973, 55882, 76573, 46118, 34641, 60486, 115478,
    155365, 61133, 14195, 98595, 165163, 86123, 54652, 150185, 80536, 46751, 60866, 50530, 85859,
    189707, 72744, 98147, 174853, 171192, 81633, 87160, 39053, 76846, 34433, 19713, 5894, 67638,
    155558, 155578, 56617, 127001, 166573, 30944, 7494, 178319, 41101, 168389, 188308, 73547,
    173898, 174063, 184469, 60947, 36873, 43557, 162725, 11194, 83599, 193935, 167584, 21471,
    170543]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [13591, 136481, 17170, 22423, 80625, 18716, 13895, 139284, 126841, 90, 159356, 5668, 24289,
    173973, 19874, 18790, 130769, 19397, 61115, 54205, 31059, 17567, 49501, 134748, 55882, 76573,
    67608, 134342, 115478, 61133, 50530, 98593, 33927, 52483, 150185, 34641, 34747, 62846, 155365,
    14195, 137049, 193267, 72744, 98147, 174853, 8019, 79507, 171192, 34691, 87160, 96859, 52833,
    5894, 35029, 31822, 168496, 154316, 105630, 189707, 155558, 51594, 127001, 34924, 101800,
    52649, 7494, 154380, 186691, 140788, 95783, 40744, 26720, 63619, 109109, 47566, 60081, 73547,
    102417, 173898, 52579, 190710, 184469, 163229, 106418, 185089, 79617, 43557, 167049, 193935,
    167584, 21471, 202263, 202278, 90013]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [45987, 25148, 17191, 17170, 18716, 23725, 50322, 22423, 70713, 139284, 33745, 33927, 59605,
    124657, 101284, 13870, 19397, 90, 31059, 17495, 155348, 54205, 49305, 33915, 103633, 65,
    23526, 33938, 134342, 155365, 137049, 896, 62040, 6746, 19924, 34747, 115478, 85859, 189707,
    98593, 101800, 98147, 47566, 102417, 34641, 52833, 5946, 35029, 49683, 49711, 20088, 7273,
    51594, 159445, 34924, 121811, 7138, 77078, 2584, 140788, 41152, 59805, 95783, 79507, 98852,
    26951, 166699, 24782, 120155, 153391, 184469, 60947, 85286, 170351, 111117, 84441, 149926,
    170432, 100952, 67554]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [45987, 17191, 80625, 18716, 13727, 50322, 32594, 159356, 23715, 33745, 76522, 94634, 126909,
    13870, 55664, 31737, 124657, 101284, 86123, 6896, 155348, 54205, 33915, 23526, 111237, 34433,
    134342, 62809, 154621, 155365, 14084, 108882, 33938, 70920, 6746, 98593, 72744, 166573,
    171183, 102417, 896, 62040, 76846, 153260, 54055, 17995, 15522, 5946, 7273, 85859, 155508,
    51594, 161729, 127001, 79271, 30944, 121811, 18154, 81991, 49844, 95550, 63852, 94855, 186691,
    90161, 77078, 181367, 2584, 140788, 41152, 114015, 79507, 73547, 174063, 24782, 69078, 104721,
    159568, 155864, 93162, 169455, 198601, 16278, 74077, 43557, 162725, 79823, 170351, 139761,
    167584, 149928, 111140, 190432, 182881, 170543, 122029, 54475, 90013]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [45987, 61761, 13593, 161525, 31246, 17163, 25525, 46137, 29751, 62542, 32493, 94634, 153155,
    33745, 144084, 33741, 80625, 46118, 76522, 134780, 13687, 78268, 17514, 32594, 31729, 17205,
    103369, 19479, 145732, 31670, 86123, 126909, 124657, 46110, 23522, 111237, 13870, 741, 61869,
    159356, 51152, 76573, 22002, 19532, 33938, 81633, 105237, 46370, 155365, 165806, 105169,
    22028, 81714, 195417, 21647, 6305, 76846, 34433, 105212, 968, 1574, 60486, 39076, 13646, 930,
    72197, 111462, 154621, 166723, 49273, 63103, 39053, 22435, 150054, 1103, 66073, 49676, 54055,
    17995, 40349, 40074, 51272, 47300, 90552, 155558, 176061, 72478, 124520, 7749, 72744, 166573,
    77304, 94855, 112228, 9563, 2584, 8510, 114015, 153817, 60612, 137490, 154965, 171183, 114755,
    174063, 139940, 18309, 139958, 54652, 68778, 17398, 5986, 19713, 34656, 17462, 153260, 134957,
    59740, 85859, 51214, 125810, 161510, 46846, 87361, 165163, 56617, 7337, 161729, 127001, 80766,
    56454, 144101, 96697, 141224, 121833, 194017, 98107, 111947, 121802, 103843, 97216, 76997,
    121844, 66266, 80786, 67870, 134767, 32088, 30944, 7822, 27027, 18154, 7120, 137140, 140500,
    169055, 202132, 20655, 111796, 41101, 87642, 186691, 131412, 105883, 56771, 141867, 143769,
    93064, 9173, 20969, 90193, 82568, 114248, 101896, 56902, 137550, 73547, 173898, 8847, 15411,
    127445, 153316, 60109, 128188, 92994, 102490, 114707, 80591, 104707, 188175, 161243, 2268,
    90617, 137569, 154718, 42071, 202290, 106075, 106391, 202309, 202326, 202340, 202353, 126442,
    169455, 54288, 79607, 16286, 91004, 151532, 202107, 74077, 168633, 116704, 36873, 43557,
    168042, 202373, 148168, 166210, 162725, 4124, 88957, 167301, 202388, 91986, 11703, 11803,
    44422, 202404, 107516, 197527, 107874, 16688, 167584, 149928, 148644, 84524, 190432, 155006,
    143327, 138961, 45318, 182881, 202429, 170543]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [23499, 5566, 61, 130760, 134827, 55770, 13847, 13662, 297, 21930, 55636, 13796, 72004, 39733,
    111540, 168472, 126841, 60855, 14289, 6445, 17710, 5800, 134993, 31709, 86143, 71576, 90484,
    174415, 7494, 130565, 134401, 53217, 67638, 1599, 92779, 130539, 35134, 24003, 86001, 56684,
    35217, 35006, 178319, 41675, 53386, 20744, 195426, 47988, 121419, 50514, 15453, 69490, 160464,
    202438, 86928, 202453, 160592, 165111, 193921, 45263, 201956, 152952]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23499, 54004, 134827, 130760, 68610, 150210, 13796, 13662, 21930, 13934, 55770, 168472, 5800,
    17710, 5946, 31709, 71576, 7494, 27295, 155348, 59845, 134401, 76874, 79031, 1599, 17626,
    14574, 118153, 171692, 15654, 35006, 70795, 178319, 20746, 47988, 121419, 15453, 69490,
    193935, 130414, 21471, 202238, 161483, 201957, 152871, 176018, 129490]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [54004, 32681, 17191, 5566, 61, 13727, 33919, 13934, 97337, 297, 101284, 150210, 21904, 54197,
    19507, 6896, 14534, 111552, 54616, 13662, 6746, 134401, 62809, 196786, 17620, 77078, 148705,
    81760, 17710, 59845, 79031, 92779, 118153, 79271, 202466, 56303, 95550, 41152, 166584, 134470,
    155684, 20977, 93162, 163531, 142483, 185175, 152871, 181338, 122029]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [134827, 61, 5566, 13727, 130526, 54197, 33919, 13662, 33920, 13847, 60855, 13796, 297, 6896,
    97337, 137001, 14053, 6746, 14289, 39733, 126841, 1287, 130825, 162161, 131833, 92213, 39121,
    53217, 5916, 79031, 31709, 118981, 90484, 174415, 7494, 15910, 15453, 59845, 97545, 134401,
    67638, 1599, 78168, 92779, 60907, 137250, 131221, 79271, 35134, 70795, 73492, 166663, 50514,
    155684, 162324, 93162, 118290, 163531, 156299, 194580, 62583, 86928, 58523, 202453, 160592,
    191122, 152871, 181338, 152952, 122029]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [54004, 17170, 19397, 18716, 32681, 18677, 22423, 17163, 65, 150014, 18790, 90, 25451, 38797,
    13895, 19408, 31557, 49632, 141529, 78264, 219, 52483, 134233, 33927, 31059, 33963, 187367,
    13632, 134188, 141058, 55717, 154937, 105222, 51094, 97377, 24289, 124164, 103633, 134748,
    153213, 145340, 52833, 34656, 25735, 39153, 39708, 153769, 52816, 115478, 54616, 34691, 97690,
    34641, 49711, 145768, 49501, 72360, 14389, 135962, 59845, 930, 137049, 727, 18834, 168472,
    91320, 196808, 5917, 31792, 33432, 34775, 35029, 62846, 103712, 68658, 46401, 81880, 53246,
    77889, 168460, 19874, 96859, 19631, 620, 49726, 39655, 79107, 81511, 39456, 51070, 68778,
    5894, 153260, 150210, 34747, 19632, 66117, 174793, 118153, 56576, 56383, 22502, 78836, 130431,
    119178, 174816, 40349, 95306, 164831, 62072, 168496, 131197, 150438, 1469, 109190, 115637,
    101800, 169036, 35006, 40330, 134288, 63327, 167942, 150456, 125930, 98595, 1728, 34924,
    15129, 26469, 7138, 41691, 168855, 109276, 26698, 174853, 2575, 41769, 118892, 9212, 136182,
    124754, 67283, 155635, 90552, 154678, 102067, 15654, 59961, 145031, 119826, 36465, 9167,
    105673, 26713, 140788, 105528, 174867, 95783, 119867, 41776, 109285, 26720, 164781, 64023,
    174837, 32166, 87060, 140823, 71414, 186642, 102303, 95330, 82313, 180283, 64105, 109322,
    122292, 87028, 82451, 171192, 48025, 60081, 54995, 98879, 105963, 157554, 134505, 153242,
    90230, 110784, 191981, 22068, 21010, 32990, 9461, 35268, 144969, 113909, 2713, 136045, 71399,
    131460, 99067, 87127, 9280, 2852, 102312, 140429, 41941, 143800, 106023, 172005, 92926,
    155897, 164800, 126108, 3247, 87627, 90989, 25353, 173898, 91700, 30392, 66548, 136838,
    174908, 42229, 8913, 153391, 8950, 137244, 69419, 146122, 131917, 193466, 69490, 163229,
    191356, 69543, 123084, 27608, 145581, 153976, 202481, 137768, 174943, 159791, 202497, 66674,
    132111, 130305, 64651, 42650, 151142, 88198, 129664, 128295, 3793, 121290, 50685, 185089,
    202523, 171764, 106700, 202533, 169496, 10589, 168633, 201521, 97157, 28173, 112685, 43540,
    167049, 86872, 85807, 192027, 172423, 37015, 88642, 4258, 136449, 202546, 167145, 78039,
    175040, 11099, 202568, 202157, 132968, 128923, 176685, 11207, 202580, 169782, 103462, 202600,
    168671, 202614, 83599, 167488, 201742, 123956, 202635, 154890, 12498, 70248, 202640, 49006,
    111092, 196304, 21454, 154901, 202116, 175328, 152555, 21471, 154997, 84591, 23333, 200898,
    143439, 59333, 38522, 84687, 104485, 198987, 201854, 152879, 175381, 45700, 149261, 201876,
    45739, 152938, 202263, 193150, 129490, 202663, 139227, 175433, 199025, 153552]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [33654, 61770, 136481, 153140, 33664, 60435, 155349, 126841, 139284, 5668, 376, 5634, 33392,
    54205, 130517, 76486, 33806, 25477, 38857, 50888, 17952, 122215, 145732, 71935, 49465, 20490,
    136445, 171668, 13838, 141148, 159346, 19757, 105236, 39427, 61115, 50306, 166491, 76573,
    17626, 6838, 81805, 49336, 6582, 61371, 76676, 81760, 150185, 46479, 34754, 110188, 34227,
    46557, 31598, 39104, 25604, 71566, 31046, 50930, 127404, 91591, 135044, 14436, 35226, 150340,
    5759, 130769, 95225, 54652, 150054, 134401, 38962, 39036, 6094, 14195, 7195, 30913, 17827,
    49819, 20211, 70875, 46728, 19951, 34538, 62986, 130818, 94743, 154661, 154316, 39991, 7679,
    143698, 17669, 98147, 191288, 40287, 21770, 15234, 41702, 129598, 35993, 22789, 81318, 79394,
    35522, 57395, 24045, 30878, 6044, 76859, 39066, 6008, 14987, 67709, 145002, 7616, 34812,
    189707, 2419, 129567, 1765, 17781, 77029, 171692, 52649, 47378, 34971, 24576, 72827, 49585,
    35281, 95545, 73191, 141977, 159584, 8476, 120096, 63485, 150748, 105692, 140402, 24493,
    63519, 85133, 154965, 98715, 105983, 135730, 158221, 8019, 150787, 63619, 30042, 56522,
    114755, 26917, 68591, 73887, 24799, 73605, 94881, 191343, 137698, 196877, 159913, 106418,
    172246, 116392, 182024, 88388, 157701, 159956, 128701, 154741, 106916, 153449, 156309, 106992,
    127542, 172441, 202684, 202701, 193935, 143310, 153652, 12813, 29291, 59312, 191704, 126788,
    121556, 134052, 176018, 105124, 192373, 118758, 25117, 171855, 175961, 13472]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35, 13591, 5519, 21545, 71908, 46139, 38721, 81181, 13716, 59595, 72180, 23522, 547, 71998,
    970, 140083, 119496, 194034, 149, 21571, 6156, 67973, 148728, 80625, 134150, 18861, 76874,
    67597, 67772, 25702, 31822, 18075, 76784, 126957, 155558, 90139, 127001, 68829, 73208, 47039,
    186691, 73280, 93064, 36141, 61566, 98973, 202085, 154782, 174683, 151669, 192392]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [35, 13591, 5519, 21545, 46139, 59595, 110457, 17249, 19451, 134197, 34047, 144192, 49258,
    134150, 13929, 296, 71998, 6156, 67218, 13617, 21571, 14277, 970, 59643, 31822, 50408, 80625,
    18861, 76874, 1280, 18075, 82140, 54723, 90139, 139393, 148705, 36141, 148728, 191998, 185174,
    154782, 174683, 151669, 116884, 192394]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [38721, 70713, 183770, 46139, 81177, 110457, 17249, 25420, 19451, 157465, 13653, 46576, 134197,
    46245, 19507, 296, 21571, 19924, 34047, 71998, 25525, 49305, 6746, 14277, 970, 23931, 54073,
    62392, 50408, 7077, 202132, 18861, 13937, 19041, 39898, 18075, 82130, 125820, 54751, 90139,
    125982, 143734, 139393, 87660, 110824, 148705, 40744, 15270, 47566, 79507, 49925, 191998,
    189064, 202717, 154778, 116884, 170351, 192394, 65417]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35, 13591, 38721, 71908, 183770, 81181, 55999, 149, 970, 80625, 134150, 38911, 17462, 54073,
    31822, 194034, 105630, 125820, 202132, 2633, 67089, 66446, 78159, 34493, 185974, 15054,
    155558, 54751, 127001, 68829, 73208, 47847, 47039, 67973, 73280, 93064, 40744, 36141, 178482,
    158206, 61566, 98973, 183149, 191998, 202717, 154782, 174683, 151669, 33049, 116884, 148644,
    192394, 125285]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [33652, 61770, 136481, 5519, 153140, 17269, 33664, 110457, 5634, 5668, 118843, 33392, 70713,
    296, 33806, 13653, 17249, 134197, 38857, 61002, 71935, 46576, 20488, 108885, 136445, 171668,
    130517, 13617, 139284, 13838, 166491, 34047, 19757, 50888, 17626, 19451, 17952, 159346, 39104,
    144192, 61113, 95225, 54652, 110188, 61222, 101455, 19041, 81760, 25525, 50306, 77176, 54073,
    50930, 39258, 14436, 33419, 141148, 34493, 34754, 77879, 91591, 167825, 14195, 108850, 76676,
    71998, 150185, 1222, 18861, 46479, 23931, 38962, 191967, 35226, 20211, 40287, 130769, 19808,
    6746, 14277, 46728, 76859, 19951, 150054, 62986, 67772, 94743, 154661, 18075, 145002, 154316,
    143698, 1765, 127822, 90139, 30913, 98121, 191288, 34971, 49585, 35281, 22789, 2608, 2633,
    60054, 15270, 79394, 80358, 27249, 102451, 118216, 67597, 134268, 14987, 175440, 7195, 135245,
    71720, 82130, 35070, 191950, 51594, 2419, 129567, 98014, 17781, 154349, 35728, 180248, 52649,
    21770, 125314, 143734, 63383, 129590, 8476, 63485, 150748, 139393, 135716, 148705, 140402,
    52569, 98715, 35476, 122165, 53401, 105969, 53522, 184891, 122972, 148728, 8019, 150787,
    30042, 50497, 26520, 68591, 87737, 85242, 8185, 73605, 32256, 53658, 191343, 128003, 163306,
    191998, 156117, 175633, 202717, 106992, 185174, 154782, 179320, 130468, 192004, 116884,
    114527, 48975, 164300, 121123, 133812, 192394, 121300, 153652, 45357, 84648, 182874, 202728,
    100939, 176018, 191715, 49146]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [13591, 60435, 59595, 46245, 126841, 29766, 122215, 25477, 46139, 6094, 49258, 145732, 21571,
    49336, 25263, 67218, 46557, 1280, 39036, 130818, 6838, 6156, 62392, 81805, 50408, 35993,
    35522, 13929, 5759, 13937, 25604, 6008, 70759, 54723, 39991, 17827, 167969, 36141, 68983,
    110674, 56522, 98894, 24799, 151669, 192039, 59312, 191704, 126788, 192373]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [13525, 60435, 38747, 33779, 46245, 46083, 71979, 29766, 55694, 13929, 25542, 171870, 140,
    31261, 145732, 49336, 131034, 102014, 81623, 49258, 5759, 31568, 34413, 13937, 92360, 34521,
    17544, 29933, 1280, 39036, 130818, 187389, 62392, 114022, 17669, 95545, 47401, 36141, 98894,
    146034, 24799, 120227, 126788]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [13525, 33779, 29766, 122215, 46083, 71979, 79127, 61333, 183770, 19507, 14053, 171870, 31261,
    25542, 150274, 72346, 46557, 46188, 49305, 31568, 92360, 187389, 114022, 135261, 76791, 17827,
    81623, 55805, 13937, 19924, 34521, 131034, 39898, 194306, 70842, 35725, 104682, 17669, 57122,
    19124, 73492, 49925, 110719, 60978, 133743, 65417, 136831]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [46193, 81623, 29766, 122215, 38721, 19924, 54205, 31261, 145732, 171870, 46557, 175536, 49336,
    39427, 62893, 102014, 17827, 7077, 76486, 49305, 13937, 25604, 17544, 39036, 6094, 187389,
    62392, 81805, 56088, 114022, 135261, 50408, 35993, 57395, 19507, 31568, 101548, 6008, 130818,
    39898, 54751, 104682, 17669, 98147, 73191, 150535, 63519, 167969, 49925, 116392, 154741,
    170351, 12813, 65417, 202745, 126788]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [13525, 33652, 61770, 136481, 70713, 59596, 46188, 155349, 46083, 183770, 25420, 110457, 23725,
    13653, 97345, 157465, 33262, 130767, 49305, 25542, 34047, 81623, 20488, 17251, 71935, 150274,
    136445, 122215, 60698, 14053, 19507, 171870, 134197, 140034, 46110, 6582, 91591, 167825,
    101455, 25525, 18747, 54652, 5973, 129911, 46557, 17294, 61002, 95225, 191967, 131034, 186107,
    76482, 13937, 19924, 14436, 175440, 102014, 92669, 61113, 130769, 49273, 19808, 6746, 134342,
    34754, 114022, 39898, 63247, 102040, 104682, 59788, 143734, 35476, 53401, 184891, 26520, 1222,
    46728, 23931, 54073, 77879, 149943, 134268, 53369, 94743, 149514, 61392, 194306, 7195, 135245,
    71720, 135261, 70842, 82130, 35050, 35725, 76791, 154316, 54751, 1765, 17781, 18998, 17827,
    72793, 98121, 17669, 7077, 20211, 66143, 121811, 150340, 180248, 52649, 76821, 49585, 15232,
    8476, 82241, 15270, 122173, 57126, 105969, 53522, 150787, 161167, 8631, 50497, 18285, 49925,
    27249, 174056, 97821, 122306, 98450, 8185, 73605, 32256, 53658, 110719, 202765, 128640,
    184019, 197879, 163573, 142619, 116884, 202770, 202199, 130698, 65417, 201976, 84658, 126790,
    202728, 202788, 25135]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [17269, 21904, 33779, 33806, 33664, 17952, 76676, 13838, 110188, 25955, 81760, 33392, 127404,
    49336, 5668, 159346, 19951, 39076, 145002, 143698, 167719, 79507, 79557, 50888, 71998, 18861,
    25604, 46479, 150054, 67772, 17626, 14987, 105456, 70875, 40287, 98207, 35281, 79394, 30042,
    57395, 171535, 128003, 202815, 64920, 175633, 60978, 128701, 170351, 84648, 118758]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [50803, 33779, 17269, 33806, 76430, 71979, 76543, 33664, 31261, 187389, 110188, 33419, 81760,
    22153, 127920, 25955, 33392, 31568, 18861, 127219, 63007, 95252, 72346, 145002, 167719, 5668,
    134222, 50888, 71998, 55805, 39104, 92360, 150054, 79030, 5946, 166491, 54697, 18075, 91605,
    143698, 98207, 79394, 79043, 128003, 64669, 163306, 64920, 60978, 172313, 43663, 114527,
    133743, 180857, 157278, 202817, 118758, 53987]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [17110, 50803, 33779, 29721, 17269, 5519, 76430, 31261, 76543, 127920, 81760, 14493, 39076,
    22153, 71979, 31582, 18861, 127219, 167719, 141982, 33745, 50888, 5774, 55805, 62040, 92360,
    47681, 79030, 62986, 5946, 6080, 95252, 130996, 68794, 143696, 102344, 2334, 132132, 114913,
    60978, 180857, 53995]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [33779, 21904, 49289, 76430, 76543, 110188, 127920, 76707, 25955, 13934, 5946, 127404, 49336,
    22153, 134222, 5759, 39076, 79507, 79557, 33745, 31582, 62040, 25604, 46479, 79030, 62986,
    6080, 95252, 197016, 68794, 105456, 98207, 141982, 63416, 56753, 8019, 57395, 102344, 171535,
    60978, 196973, 202846, 43663, 156369, 4317, 170351, 45207, 180857, 59265, 201838, 49120,
    53987]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [33652, 38721, 70713, 21904, 17710, 76486, 296, 46188, 13653, 46193, 155349, 19507, 54205,
    183770, 19458, 376, 33806, 81760, 25525, 19451, 49305, 81181, 20488, 141148, 34047, 122215,
    76545, 71935, 150274, 6838, 13934, 46110, 13838, 79206, 31046, 91591, 62893, 61115, 110188,
    17620, 46557, 134342, 127404, 49336, 6724, 25604, 19924, 71566, 39076, 150333, 127904, 167825,
    76707, 39104, 23931, 17398, 134401, 20088, 63343, 179464, 143663, 17781, 70875, 202132, 73191,
    15270, 81318, 57395, 49273, 19943, 46479, 66073, 101548, 54073, 130996, 7195, 26273, 98619,
    51594, 159445, 17827, 17669, 171692, 121811, 52649, 40287, 125982, 124254, 9173, 2633, 67089,
    63519, 60612, 137490, 155790, 112277, 8019, 69007, 47566, 50497, 126118, 79507, 114755, 24045,
    122306, 67337, 79557, 17462, 136012, 39898, 59710, 111654, 105417, 70842, 51272, 7273, 15054,
    33455, 125820, 162968, 147984, 54751, 177265, 67034, 7077, 7822, 35226, 20211, 105456, 24576,
    130564, 15184, 47847, 8476, 145402, 82241, 87660, 110824, 148705, 146066, 140402, 40744,
    85133, 24672, 137515, 166123, 8631, 49925, 98852, 102417, 134810, 26951, 40942, 73605, 171535,
    109368, 184469, 196877, 202855, 69842, 194491, 175633, 128669, 172313, 189064, 128701, 28050,
    172341, 163573, 201515, 83269, 88539, 151575, 127542, 154778, 149179, 167036, 160134, 33049,
    4317, 116884, 179418, 151786, 202867, 44030, 107163, 99921, 202895, 12427, 89605, 202199,
    170351, 173299, 84441, 121482, 143327, 201805, 147564, 59265, 12813, 65417, 201976, 189483,
    202014, 202745, 126788, 201838, 134052, 193154, 178097, 201908, 49120, 25107, 17056, 202253]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [61770, 153140, 25148, 136481, 23725, 126841, 17205, 33664, 33392, 5668, 139284, 25477, 71908,
    145732, 55882, 19757, 136445, 149, 159346, 129875, 67608, 76676, 31598, 150185, 6094, 6582,
    90572, 150340, 46137, 17952, 5759, 6542, 81805, 194034, 98147, 5634, 130769, 78159, 72095,
    34493, 38911, 185974, 39647, 31832, 125768, 193267, 49585, 35281, 34754, 6008, 72197, 14195,
    154316, 127001, 7749, 141977, 15234, 129598, 47039, 159493, 105692, 77371, 154965, 79394,
    63619, 114248, 103349, 8157, 136123, 190710, 116392, 157701, 154741, 187113, 193935, 202278]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [61770, 136481, 126841, 23725, 110457, 139284, 33664, 38859, 145732, 33392, 5668, 130767, 5634,
    136445, 33262, 19757, 81623, 108885, 17251, 157465, 60698, 159346, 22131, 76676, 5759, 6582,
    171870, 19041, 134197, 31598, 95225, 81805, 150340, 50888, 130769, 54652, 150185, 34754, 6094,
    77879, 14195, 135245, 102014, 92669, 143698, 98147, 35993, 1222, 19808, 6746, 13937, 17544,
    191967, 14987, 82130, 67749, 154316, 1765, 49819, 98207, 76821, 49585, 35281, 15234, 150535,
    129590, 63485, 150748, 139393, 105684, 154961, 122173, 57126, 105969, 79394, 184891, 150787,
    63619, 30042, 32256, 93287, 157697, 106992, 130698, 193935, 192962, 89996]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [61770, 25148, 23725, 59596, 38859, 130767, 46083, 17251, 33262, 95225, 6080, 136445, 171870,
    134174, 76430, 33745, 157465, 140034, 81623, 60698, 14053, 5759, 129911, 6582, 65969, 134197,
    19479, 33915, 34070, 101455, 150340, 130769, 31582, 62040, 77879, 155032, 125768, 131034,
    135245, 35241, 40307, 135716, 77371, 171699, 184891, 1222, 77176, 34754, 5973, 49683, 56088,
    49504, 102014, 85859, 162595, 46844, 1765, 18998, 56753, 114207, 122173, 57126, 105969, 53522,
    36174, 102344, 68175, 53658, 93287, 110719, 202846, 36917, 106992, 4149, 161302, 130698,
    202900, 202926, 84658, 202728, 202788, 25135]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [153140, 25148, 19532, 23725, 130767, 17251, 139284, 5668, 71908, 31598, 5759, 33262, 62040,
    19757, 149, 144084, 136445, 171044, 67608, 19041, 76676, 157465, 90572, 81623, 145732, 22131,
    129875, 31832, 33741, 33915, 129911, 194034, 162595, 102016, 17952, 18747, 72095, 6080,
    165626, 125768, 85859, 46844, 167719, 98147, 35241, 95775, 60524, 102344, 78159, 6746, 34538,
    38911, 50928, 49504, 1753, 1765, 118867, 150535, 68025, 77371, 122173, 57126, 36174, 8157,
    114707, 67900, 136123, 122757, 157697, 4124, 93715, 161302, 50095, 123505, 89566, 193935,
    25135]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [54004, 33654, 65, 49289, 150014, 18790, 103674, 17251, 81623, 76430, 23725, 46083, 97345,
    33741, 33745, 76482, 25451, 25476, 59596, 46188, 70713, 54205, 157463, 13646, 134178, 130767,
    5759, 33262, 13934, 141058, 49305, 13653, 296, 33915, 134233, 154937, 196786, 31606, 129911,
    166490, 150274, 52816, 17495, 60698, 122223, 103633, 22028, 54073, 65969, 183770, 148445,
    34047, 130947, 90888, 125463, 161766, 46193, 49683, 150333, 119155, 49718, 143621, 13937,
    171044, 168472, 150220, 70751, 6504, 95252, 134268, 130996, 19797, 61893, 150263, 56122,
    14277, 5973, 49273, 130815, 39076, 6080, 6040, 39052, 19924, 137021, 136012, 62040, 70920,
    38911, 5894, 31792, 134342, 34685, 20088, 104666, 85859, 15054, 86619, 34844, 78347, 47356,
    98702, 7138, 80687, 13968, 56348, 54121, 101564, 105417, 47260, 166547, 56383, 98619, 40148,
    134362, 46844, 147984, 111748, 40175, 162511, 52630, 77275, 46985, 121811, 35241, 40307,
    101548, 40393, 39898, 143674, 51272, 7273, 34812, 87399, 34924, 81942, 77041, 180250, 130564,
    7881, 131655, 114145, 120070, 77078, 47459, 54405, 171699, 141249, 69221, 18191, 115815,
    92894, 36174, 47566, 122292, 102344, 79533, 171192, 2967, 23125, 1222, 6746, 14574, 194306,
    63247, 154554, 7077, 171692, 143734, 36392, 166748, 8468, 105883, 124254, 109253, 202932,
    56793, 135164, 114207, 73740, 24672, 81318, 122173, 57126, 119909, 57381, 80358, 27263,
    153242, 26943, 105768, 103868, 79557, 8185, 15939, 51518, 40942, 8929, 68175, 9463, 63327,
    47373, 166680, 49844, 80012, 63416, 7966, 147957, 113978, 150576, 145402, 47084, 105677,
    145045, 9173, 148705, 56845, 36079, 35518, 32166, 166123, 87060, 53410, 115721, 137332, 90193,
    49925, 55008, 134505, 98425, 114264, 96096, 68132, 104707, 48062, 161243, 32976, 202951,
    60921, 202972, 197032, 150957, 187479, 131894, 202985, 137677, 82736, 203006, 192297, 22211,
    188961, 131998, 145142, 203019, 32276, 163256, 203030, 132032, 145187, 142180, 42473, 120186,
    121001, 202511, 142222, 88014, 203055, 203063, 71145, 161927, 132212, 142259, 137903, 166809,
    166831, 106391, 88248, 194491, 71304, 146482, 106459, 27947, 166870, 130450, 169384, 166886,
    125134, 168443, 10259, 116442, 203076, 116494, 43182, 122399, 203102, 203118, 91896, 203127,
    10433, 198712, 116600, 196973, 166918, 106692, 203137, 203163, 165711, 149458, 203179, 36762,
    202846, 83234, 60947, 182119, 36839, 115014, 43503, 163630, 43525, 166986, 203196, 185175,
    127542, 154778, 167002, 130464, 83355, 83370, 4201, 163659, 138399, 176244, 4247, 172421,
    4317, 161302, 142619, 191906, 167145, 203212, 116907, 167158, 28545, 167181, 203221, 188709,
    117087, 11207, 167212, 167235, 83599, 146951, 151831, 151851, 4690, 198331, 117158, 174549,
    199997, 4781, 188443, 151914, 58347, 154983, 167488, 197111, 202199, 111049, 167535, 167546,
    198428, 156974, 108038, 202640, 111117, 38336, 84441, 121482, 170422, 155284, 175336, 203232,
    126712, 203260, 203276, 139806, 138983, 202900, 133849, 59265, 133877, 175729, 133892, 203291,
    65417, 12895, 128058, 12903, 124430, 179246, 126790, 103157, 117868, 201857, 167644, 175381,
    202429, 149413, 13345, 122598, 202788, 89928, 49146, 203300, 113723, 25135, 67554, 45972,
    202253]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -2, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [18716, 19397, 17163, 32681, 25148, 38797, 13687, 21904, 49632, 78264, 19451, 376, 19507,
    111237, 187367, 25525, 33963, 19479, 49336, 20488, 52833, 34656, 39247, 127404, 33927, 101520,
    34538, 30827, 72360, 76707, 72197, 127904, 91587, 168460, 141148, 167825, 111552, 56088, 930,
    162887, 23611, 125768, 18747, 68778, 17398, 196808, 19631, 102016, 109190, 97690, 145340,
    66073, 23931, 50928, 19646, 23634, 70842, 102014, 80247, 26273, 102067, 80766, 17827, 124466,
    24576, 59770, 8438, 110824, 124754, 5885, 49504, 122893, 87305, 62072, 59732, 168496, 131197,
    144444, 125820, 154678, 98000, 177265, 134767, 14775, 17669, 80029, 26698, 68025, 140788,
    121337, 60612, 15270, 63962, 120909, 94870, 164781, 36218, 57395, 150806, 126118, 79507,
    25353, 120136, 98909, 82469, 136123, 95865, 46110, 34691, 105212, 46479, 49676, 17544, 34775,
    187400, 118153, 111654, 71720, 135261, 35725, 130431, 51594, 1728, 159445, 34938, 80786,
    24451, 20211, 125982, 90100, 36363, 35332, 122279, 85218, 47847, 150564, 120124, 178135,
    47882, 27145, 77371, 145444, 143769, 102226, 8631, 140823, 186642, 129957, 92958, 73887,
    128188, 134810, 87880, 193466, 123084, 116104, 132111, 99189, 132132, 197226, 69753, 178580,
    52026, 109497, 48237, 169408, 171760, 128701, 28050, 203326, 132577, 83269, 168633, 97157,
    36917, 88539, 146748, 149179, 203341, 4170, 192027, 116884, 88696, 202157, 151786, 123521,
    170351, 45207, 49006, 149926, 202116, 168772, 179448, 103119, 12813, 201976, 189483, 198987,
    152871, 202728, 168805, 153552, 17056]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [17191, 97337, 90, 233, 22423, 17110, 149, 13838, 141529, 17710, 80195, 19532, 19458, 155348,
    59605, 55761, 105222, 38721, 76545, 71908, 79107, 19408, 14084, 159041, 39708, 49501, 46557,
    219, 71935, 115478, 137049, 90572, 31737, 68658, 80531, 79206, 13870, 896, 150037, 72095,
    25604, 79031, 49711, 110188, 528, 34070, 55523, 179464, 162968, 118867, 119178, 95775, 60524,
    17952, 55717, 81181, 63103, 39118, 31046, 5946, 153769, 620, 95693, 115637, 70875, 9102,
    95783, 63505, 137490, 188123, 112277, 183474, 153833, 159531, 53358, 64023, 119964, 71414,
    73521, 87028, 95836, 49907, 102490, 145087, 120155, 8913, 109368, 169455, 115279, 188363,
    168042, 203348, 93715, 141637, 202895, 79823, 173299, 196304, 65377, 67376, 202014, 84687,
    134052, 170524, 84856, 201908, 201944]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [90, 22423, 52483, 29721, 141529, 17710, 80205, 155349, 79100, 31557, 223, 14053, 46530, 19408,
    22306, 130769, 115478, 105222, 34101, 76545, 71935, 22153, 127920, 25735, 49501, 46557, 77176,
    101455, 61113, 68658, 31046, 110188, 76570, 34070, 39153, 79107, 19874, 55717, 31582, 150037,
    72095, 25604, 34641, 67597, 79031, 153260, 77879, 49711, 620, 131034, 55523, 66117, 179464,
    162968, 119178, 51350, 56753, 26713, 109285, 87028, 122306, 86124, 59845, 47681, 1265, 153769,
    130235, 164831, 68794, 135245, 203364, 102040, 135270, 87366, 76815, 79248, 72596, 72793,
    115637, 98133, 7822, 70875, 52649, 95783, 2633, 105969, 64023, 105997, 73521, 134470, 60081,
    98450, 48092, 109368, 202481, 110719, 115279, 28173, 106992, 156369, 11290, 202895, 64992,
    21425, 196308, 147564, 202014, 190470, 201838, 124445, 201908, 49120, 203390]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [13525, 40, 90, 233, 5566, 22423, 50803, 80205, 59605, 14053, 5774, 17110, 219, 155348, 13870,
    130769, 194034, 71931, 22153, 6480, 108975, 31557, 22306, 17952, 86124, 81199, 14506, 34070,
    127920, 24196, 90572, 131034, 51350, 31582, 80531, 18016, 86800, 896, 77176, 5946, 77879,
    76570, 153769, 68794, 68724, 90552, 203364, 135270, 115637, 98133, 30030, 15230, 155537,
    63471, 183474, 73392, 119964, 120964, 9600, 48092, 181899, 142575, 38128, 79823]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [40, 136490, 5566, 153146, 233, 97337, 13906, 17110, 19532, 80195, 59605, 149, 29721, 5634,
    71908, 6194, 155348, 13870, 76545, 127920, 6480, 56161, 22306, 17952, 31737, 71935, 72095,
    76570, 34070, 108975, 90572, 32608, 87353, 31557, 14053, 17724, 81181, 896, 15522, 77879,
    34128, 135270, 118867, 153833, 8047, 23526, 77176, 34433, 46452, 47681, 53217, 110190, 148959,
    90552, 131312, 202466, 30944, 86800, 15230, 155537, 95775, 9102, 2588, 122935, 137490, 183474,
    96362, 105997, 9424, 73083, 193633, 203399, 181474, 156353, 168042, 203348, 142575, 38128,
    79823, 196304, 198433, 65377, 139226]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13525, 18716, 32681, 19397, 17163, 90, 50803, 38797, 134222, 49632, 31557, 29721, 31059, 13893,
    219, 19507, 71931, 187367, 14053, 5774, 130769, 25525, 33963, 20488, 22306, 61002, 159041,
    30826, 39247, 22153, 127920, 33927, 52833, 76570, 115478, 131034, 31582, 930, 62986, 149007,
    49707, 39542, 34070, 91587, 14436, 18747, 46540, 77176, 14506, 167825, 130235, 101455, 86124,
    1265, 153260, 153769, 31938, 79107, 53369, 70842, 102014, 79248, 76543, 19808, 66073, 196808,
    23931, 79030, 5946, 34775, 19631, 77879, 19646, 87305, 164831, 68794, 47216, 111654, 135245,
    145991, 135270, 87366, 76815, 2436, 109192, 72596, 67450, 18998, 72793, 17669, 122737, 32771,
    51350, 59926, 36363, 137602, 63471, 63963, 120909, 150806, 92906, 87028, 25353, 134810, 34691,
    61306, 34433, 92360, 34641, 47681, 34747, 67597, 66997, 50928, 34231, 187400, 114022, 91681,
    118153, 135261, 203364, 102040, 130431, 1728, 35171, 34938, 17827, 115637, 98133, 20211,
    101800, 150340, 145628, 30030, 90100, 168533, 128133, 56753, 15270, 35476, 35503, 53358,
    105969, 8631, 131460, 126118, 127437, 120001, 134470, 26520, 120136, 30379, 163095, 110784,
    120147, 48092, 95865, 35664, 146110, 145668, 127997, 132132, 181899, 91882, 121290, 132577,
    156369, 194605, 203411, 11290, 134646, 64992, 70248, 180857, 203435, 65495, 182874, 202728,
    136831, 203451, 199682, 199025, 203390, 153566, 17056]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [22423, 25148, 61770, 19408, 33779, 52483, 21904, 25420, 140034, 78264, 61113, 68658, 95225,
    76707, 155349, 141529, 141150, 101520, 155034, 19874, 55523, 134197, 55717, 97690, 8007,
    109285, 124754, 134174, 68778, 59845, 875, 145340, 35029, 94743, 82130, 80786, 24451, 125982,
    164781, 64023, 57395, 140823, 186642, 79507, 98450, 52026, 169403, 172313, 170351, 181155,
    201838, 201854, 152879]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [61770, 5519, 17269, 19408, 52483, 17110, 76523, 33779, 25542, 78264, 71979, 17725, 81760,
    140034, 55717, 61113, 68658, 95225, 33891, 14493, 25891, 127219, 141150, 97690, 18016, 183058,
    19874, 186107, 68724, 15232, 8007, 109285, 134174, 134197, 68778, 31335, 25594, 875, 155034,
    149943, 53246, 94743, 61392, 82130, 80786, 105353, 98121, 135137, 164781, 118900, 140823,
    124754, 140835, 2334, 52027, 169403, 202770, 181155, 12849, 201854, 152879]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [61770, 5519, 17269, 19408, 52483, 25148, 76523, 17110, 33779, 25542, 552, 17725, 140034, 61113,
    95225, 80531, 80205, 33891, 101520, 14493, 60665, 183058, 90572, 55523, 18016, 24196, 125769,
    68724, 162898, 109285, 134197, 141150, 46728, 155034, 53246, 56542, 61392, 87281, 31994,
    128457, 135137, 147945, 8007, 73392, 131791, 98885, 41555, 9413, 2334, 146497, 169403, 181155]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [40, 25148, 5519, 21904, 17110, 78264, 60665, 80205, 14483, 24196, 90572, 76707, 101520, 81199,
    140056, 141150, 97690, 80531, 141711, 86800, 109285, 17294, 17398, 5885, 18016, 68724, 180230,
    80786, 125982, 122279, 164781, 73392, 140823, 131791, 9600, 111880, 21010, 3305, 2334, 99189,
    171760, 170351, 181155]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13525, 40, 32681, 18716, 17162, 19397, 5519, 233, 25148, 80205, 50803, 49632, 14053, 5774,
    71931, 130769, 134222, 31557, 85627, 17110, 18731, 17724, 6894, 552, 22306, 60665, 131034,
    29721, 61002, 49336, 20490, 17294, 141150, 90572, 6194, 140056, 33927, 18747, 101520, 14483,
    46540, 80531, 127920, 130235, 86124, 31582, 49707, 22153, 153769, 81199, 14506, 34070, 34231,
    125769, 102014, 51350, 135137, 76543, 97690, 34406, 135270, 2436, 59926, 36363, 86800, 122279,
    63963, 53358, 92906, 53643, 2334, 61306, 77176, 34433, 92360, 46448, 47681, 49676, 96557,
    196808, 1106, 39019, 19631, 50928, 77879, 72316, 76570, 56542, 68794, 68724, 122863, 135261,
    92808, 80247, 145991, 131312, 131337, 109192, 17827, 98133, 150381, 66154, 15230, 155522,
    178135, 68962, 26736, 105969, 2749, 119964, 19140, 161165, 41286, 118900, 51795, 131791,
    24778, 9413, 9600, 17690, 8912, 73094, 48092, 95865, 127997, 9903, 181899, 136526, 125147,
    169409, 55614, 171760, 74013, 181155, 149403, 164436, 103119, 203435, 89687, 203451]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [21904, 13906, 17952, 167892, 13870, 153260, 33963, 148343, 87211, 136563, 72793, 150806, 2798,
    17398, 87305, 111654, 31868, 90100, 147945, 120909, 96362, 3305, 99189, 79823, 170351, 180857,
    77832]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [17269, 126834, 76523, 219, 29779, 30826, 61153, 153260, 148345, 167900, 115478, 65917, 33962,
    46728, 87305, 137602, 150806, 149007, 31994, 111654, 72793, 81285, 56702, 147945, 53522,
    120155, 180857, 70415]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [33771, 13667, 21904, 17275, 17952, 55714, 29779, 61153, 30826, 153260, 81663, 167892, 31263,
    148345, 33962, 13906, 140084, 65917, 87305, 14592, 136563, 63289, 91250, 31868, 145894, 56702,
    137602, 121359, 96362, 131274, 196952, 132533, 79823, 140228, 180857, 45848, 77832, 188104]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [17097, 33771, 21904, 13667, 13906, 38766, 61153, 17952, 29779, 59605, 55714, 54570, 31263,
    33266, 148345, 140084, 65917, 67218, 5566, 13870, 136563, 32622, 145003, 63289, 96362, 131274,
    90621, 3305, 132533, 79823, 45848, 188104]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [40, 18716, 153146, 46011, 5566, 25148, 97337, 17110, 111237, 29721, 13906, 155348, 18731,
    80205, 21904, 5660, 19568, 17724, 13870, 376, 71931, 141150, 55664, 17952, 31737, 233, 59605,
    31557, 49336, 87211, 131034, 34101, 127920, 33946, 46110, 19479, 30827, 34128, 20488, 111552,
    6194, 14053, 896, 6480, 56161, 140056, 22306, 101520, 72197, 148343, 76570, 67218, 110298,
    108975, 78132, 52833, 1130, 150071, 81199, 33266, 34538, 72102, 80531, 102014, 87353, 98133,
    155703, 76667, 34406, 1166, 980, 34433, 1079, 47681, 49676, 17544, 66997, 15522, 110190,
    102016, 80247, 130431, 135270, 131312, 131337, 98000, 85036, 32903, 7903, 135137, 35965,
    113989, 68025, 183474, 63962, 162609, 131440, 9424, 131644, 90621, 95865, 34691, 130794,
    61306, 46452, 68693, 70779, 14944, 1106, 1574, 18016, 42091, 68794, 131183, 145003, 131193,
    35725, 90552, 131298, 76815, 26580, 35171, 14775, 17827, 63184, 30944, 145433, 122279, 15230,
    165656, 109082, 87447, 120124, 63471, 47882, 57086, 63501, 2588, 51365, 41787, 66388, 122935,
    60612, 60524, 96362, 162280, 8622, 105997, 2798, 24782, 98929, 9413, 17690, 49954, 130294,
    18323, 30870, 170604, 60206, 123084, 69753, 181899, 156065, 195986, 171760, 193633, 203465,
    156299, 200158, 149179, 168042, 165736, 203478, 142575, 83721, 189166, 38128, 79823, 170351,
    196308, 198433, 168772, 65377, 152670, 89695, 149224, 139226]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [45987, 17163, 136490, 18747, 61, 154599, 90773, 78264, 187351, 196808, 33927, 81181, 68779,
    130717, 23634, 56088, 49504, 2999, 23526, 134857, 79031, 19631, 21647, 91681, 111654, 40093,
    202466, 137105, 118867, 30030, 90100, 59926, 94863, 95775, 9102, 114015, 137490, 73083,
    192219, 128701, 203399, 104970, 162217, 147544]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13525, 32681, 17163, 136490, 50803, 19397, 5519, 5774, 130769, 6894, 49632, 33927, 78264,
    31582, 22153, 33963, 19631, 34070, 203499, 2436, 51350, 86124, 77176, 23931, 77879, 153769,
    111654, 203364, 145991, 17669, 30030, 90100, 51795, 8912, 174497, 189442, 153566]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13525, 32681, 17162, 50803, 33771, 55714, 5774, 38766, 13667, 38865, 49632, 86124, 130769,
    135010, 315, 90773, 31582, 70827, 6894, 97607, 54570, 140084, 51350, 46234, 154599, 33927,
    134857, 54803, 19631, 77879, 130717, 131110, 91681, 145991, 109192, 30030, 59926, 95775,
    19140, 51803, 131274, 8912, 139979, 136526, 125147, 174497, 45848]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [45987, 13525, 13554, 17162, 55714, 136490, 33771, 13667, 187351, 195422, 56072, 61, 154599,
    90773, 65886, 78264, 140084, 23634, 49504, 141766, 2999, 53643, 23526, 31691, 5845, 130880,
    59926, 94863, 95775, 14927, 8912, 139979, 192219, 162217]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [45987, 40, 31246, 5566, 55664, 23715, 155348, 78264, 17514, 33919, 31737, 76644, 144175, 19567,
    33741, 33745, 50322, 5634, 13727, 71936, 46110, 13870, 13632, 49309, 33938, 111237, 134780,
    49222, 153155, 149, 38797, 76522, 17952, 81181, 144937, 91215, 39619, 65969, 62893, 39534,
    6377, 174766, 46753, 741, 19888, 72277, 124989, 25868, 49336, 85969, 165806, 52830, 21647,
    49425, 6305, 108975, 72170, 108940, 150146, 51152, 143621, 896, 62809, 6896, 68610, 80531,
    85636, 31630, 53125, 14170, 6080, 23634, 70920, 134274, 34538, 72095, 49676, 15522, 72197,
    60550, 34691, 153213, 14944, 6746, 71566, 5859, 79031, 5946, 34685, 38911, 19951, 46479,
    92478, 92576, 40429, 122651, 168880, 22908, 80247, 177265, 166440, 169055, 95550, 161851,
    47847, 131833, 56793, 69171, 143769, 41152, 143717, 148705, 155810, 2099, 99126, 143804,
    158317, 3247, 104666, 49504, 56552, 122893, 47215, 178181, 145003, 7273, 131193, 90552,
    125820, 155508, 131312, 7337, 113944, 195819, 176061, 32890, 1523, 134767, 77029, 30944,
    25318, 27027, 73176, 140500, 40330, 202132, 35921, 115759, 47039, 125993, 56750, 94855, 95775,
    105883, 9102, 35965, 112236, 57072, 57318, 51753, 2643, 137490, 161219, 30301, 99112, 80332,
    23099, 124772, 119213, 87460, 54988, 137532, 131843, 181019, 24140, 40349, 144984, 141717,
    162783, 62094, 130431, 157489, 51594, 46846, 8315, 78347, 124220, 80306, 62150, 96625, 145416,
    30160, 40583, 121833, 121800, 124520, 154363, 137140, 67878, 49844, 8345, 131655, 9013, 20286,
    73241, 120124, 90161, 77078, 1894, 23020, 77371, 146066, 119867, 1925, 60524, 71764, 105734,
    9299, 164801, 51860, 9413, 51514, 183780, 48062, 161585, 33327, 141806, 70842, 20122, 144444,
    33455, 40496, 86200, 7351, 7710, 35143, 14743, 119766, 131403, 118867, 169036, 62713, 122279,
    153803, 82169, 41336, 92754, 103900, 9616, 161243, 90617, 154718, 169148, 203511, 194146,
    48119, 49985, 198770, 137677, 96463, 170596, 123084, 27536, 166757, 87920, 145581, 145502,
    203521, 94916, 64541, 57678, 145200, 96494, 60233, 169238, 203548, 64709, 169251, 69958,
    169296, 95936, 120264, 142325, 128637, 159950, 134899, 196487, 169408, 145515, 93467, 203118,
    169465, 198712, 166910, 166918, 203326, 135427, 177579, 10668, 187762, 119333, 201515, 168633,
    138314, 52109, 169532, 203563, 181474, 60800, 112732, 115362, 149179, 168042, 85286, 28224,
    4124, 169623, 169644, 145225, 88760, 132884, 116955, 88819, 11021, 189122, 116996, 88840,
    128872, 77636, 203574, 201600, 117158, 161349, 162217, 100001, 28690, 112915, 94067, 151898,
    167285, 192129, 100197, 167301, 107300, 162547, 74955, 37322, 113005, 21335, 75054, 203585,
    119401, 169964, 109769, 11703, 152114, 90431, 203608, 144012, 144883, 201668, 28787, 142985,
    58597, 147053, 167434, 100307, 170031, 96236, 170053, 123799, 170067, 160744, 79759, 136794,
    86407, 170089, 170319, 107993, 197111, 79823, 170351, 167519, 144367, 123956, 133759, 167546,
    147438, 156928, 120565, 201764, 199021, 203627, 201787, 167564, 160880, 167584, 149926,
    147544, 170422, 148644, 111140, 192392, 170432, 203646, 185748, 138983, 153652, 168774,
    164496, 81454, 196781, 170453, 89804, 194130, 65559, 171469, 16866, 65676, 173946, 152803,
    203661, 76257, 173405, 203676, 117831, 183438, 162696, 203694, 203700, 128064, 153111, 161081,
    45917, 29676, 124501, 68490, 91557]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -2, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [33652, 25400, 38721, 17163, 136490, 61, 19479, 76545, 14053, 17724, 38816, 29751, 17205, 65886,
    141148, 13847, 23526, 19532, 54205, 33920, 31670, 94634, 61869, 31553, 59619, 97337, 297,
    13687, 139274, 49632, 161577, 84995, 6361, 137001, 108882, 32608, 22028, 49273, 968, 6397,
    120833, 49346, 39708, 150037, 39076, 105237, 24360, 25604, 5986, 31087, 34656, 5916, 154621,
    130951, 153769, 56771, 135872, 61310, 930, 76846, 17398, 39121, 54614, 85859, 90921, 87415,
    17781, 191876, 134374, 143734, 78370, 131412, 181367, 97018, 67274, 9173, 63505, 114015,
    188123, 9424, 104707, 145087, 98478, 69078, 78159, 68778, 130801, 72302, 34433, 66073, 101548,
    196808, 54055, 1287, 131062, 56348, 164831, 92601, 47269, 96308, 140750, 137250, 161510,
    51571, 186404, 131221, 90932, 35134, 135841, 194017, 105308, 72424, 53274, 72744, 137102,
    137105, 7822, 20598, 119178, 105481, 7120, 145433, 135139, 20655, 63404, 155537, 8438, 51720,
    2584, 105692, 60612, 85133, 97841, 115326, 170841, 20449, 137569, 2999, 203720, 169110, 93162,
    96424, 42379, 157697, 171285, 201473, 79607, 156299, 203733, 203399, 194580, 36942, 202373,
    184789, 158933, 202388, 142909, 193785, 203751, 160592, 107476, 160632, 178351, 107574,
    113352, 79827, 140009, 49140, 122613, 195729, 153552]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [161525, 32681, 153140, 50279, 17097, 13593, 46137, 139295, 97289, 140016, 141527, 68658,
    113728, 153171, 60855, 55717, 55992, 110150, 380, 96841, 365, 1103, 91320, 1574, 105417,
    81483, 60907, 135271, 165163, 56617, 46693, 73208, 27109, 20045, 62272, 74077, 203195, 43557,
    140176, 107516]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [161525, 32681, 153140, 13934, 46137, 59605, 153171, 141058, 111552, 55717, 68658, 113728,
    21904, 97289, 380, 1103, 8476, 33806, 365, 101520, 103770, 91320, 155365, 118153, 105417,
    135271, 7323, 56617, 46693, 26361, 121844, 22945, 27109, 59805, 154965, 24782, 98938, 20977,
    142483, 62272, 74077, 151575, 203195, 43557, 154778, 107516, 144351]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [54004, 25148, 13934, 25451, 17110, 111552, 76482, 136088, 59605, 137068, 46234, 134268, 153229,
    21904, 141527, 154599, 19924, 14680, 59805, 33266, 53217, 5885, 33588, 1574, 7561, 60907,
    203774, 9064, 73688, 27108, 140788, 14913, 49954, 18333, 57278, 105801, 53643, 198552, 142483,
    199980, 88553, 4864, 202822]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [54004, 50279, 17097, 140016, 25148, 25451, 13622, 110150, 137068, 139295, 76482, 21937, 159356,
    130880, 33420, 154599, 55992, 134317, 46234, 999, 1574, 23970, 59805, 162306, 21904, 80625,
    141527, 33266, 96841, 53217, 33588, 153260, 81483, 60907, 27108, 66316, 14913, 194301, 49954,
    105801, 2977, 198552, 62272, 74077, 58019, 88553, 203195, 4864, 195019, 101161]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [33652, 54004, 32681, 38721, 25148, 17163, 18716, 17110, 76545, 13687, 59605, 13934, 97337,
    19479, 21904, 65, 19532, 46188, 54205, 376, 141148, 103674, 17217, 70713, 34128, 17495,
    111552, 137068, 23526, 49683, 23611, 150333, 153229, 65886, 34656, 22028, 49273, 134342,
    136012, 56122, 101520, 78159, 63103, 19924, 17462, 5885, 153769, 118153, 111654, 51272, 85859,
    137105, 124466, 73191, 63852, 8438, 8468, 20290, 181367, 59805, 9173, 63505, 188123, 24782,
    95865, 62040, 68778, 130801, 66073, 101548, 39076, 20088, 105417, 161795, 87415, 102067,
    80786, 162503, 52630, 85036, 171692, 121811, 143734, 155537, 2584, 68025, 140788, 60612,
    85133, 145087, 136123, 155864, 202511, 203791, 28050, 79607, 171807, 151575, 88553, 154778,
    167036, 49006, 196304, 66802, 12645, 175328, 144700, 38374, 38599, 153038, 168805, 153552,
    17070, 202253, 203799]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [153140, 136490, 61, 94634, 6708, 81760, 49632, 38816, 31553, 55717, 68658, 39708, 32608,
    154621, 19757, 118981, 141529, 19646, 68829, 135886, 17724, 150037, 25604, 34433, 5916, 54616,
    108882, 72744, 137102, 17669, 119178, 98176, 137187, 145433, 72827, 56771, 69167, 97018,
    67274, 93064, 98938, 9424, 52579, 8913, 137569, 169094, 2272, 98973, 169110, 157697, 156299,
    203399, 191546, 195729, 25117]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [153140, 18747, 154937, 6708, 46193, 296, 17710, 150014, 81760, 56088, 19397, 81623, 31553,
    68658, 39708, 167900, 55717, 134268, 17251, 25477, 141529, 68829, 166584, 25604, 31046,
    196808, 5917, 31792, 5973, 55523, 102016, 1469, 7077, 119178, 35332, 168389, 69167, 112268,
    120155, 8913, 169094, 155755, 2272, 98973, 169110, 175023, 157697, 60947, 138361, 111117,
    67554]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [25400, 153140, 136490, 61, 154621, 150014, 59596, 141529, 81623, 31557, 49632, 32608, 14053,
    17251, 76430, 134268, 59926, 17724, 33266, 34433, 13968, 53217, 5917, 31792, 5973, 19646,
    135261, 102016, 35725, 137102, 17669, 68829, 86800, 15230, 97018, 114207, 9424, 14913, 49954,
    203127, 156299, 203399, 67554]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [25400, 136490, 61, 38816, 154621, 141529, 120833, 81623, 31553, 49632, 158175, 32608, 154599,
    14053, 127912, 76430, 31087, 134268, 17724, 33266, 34433, 53217, 196808, 5916, 31796, 33588,
    1574, 76739, 5973, 108882, 102016, 137250, 137102, 119178, 73688, 97018, 67274, 135872, 9424,
    14913, 49954, 18323, 53643, 98973, 169106, 156299, 203399, 138361, 194580, 195743]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [33654, 54004, 25400, 25148, 136490, 18716, 46011, 17110, 21904, 65, 59605, 103666, 13934,
    90773, 17724, 76482, 61, 14053, 141653, 31557, 81623, 141150, 46188, 22306, 33828, 59596,
    54205, 65886, 161766, 154599, 29721, 25451, 23526, 97337, 111552, 130880, 13667, 19479,
    154621, 17495, 158175, 76430, 376, 134268, 187351, 1265, 5973, 195422, 46083, 80687, 33266,
    5916, 1106, 162503, 59926, 59805, 9175, 114015, 18323, 139979, 95865, 53643, 68779, 130801,
    34433, 13968, 53217, 5885, 31796, 1574, 76739, 46787, 20088, 115597, 105417, 71724, 102014,
    102016, 131298, 137250, 186404, 118861, 87399, 87366, 26580, 137102, 137105, 122879, 130564,
    72838, 9064, 113989, 135164, 2588, 97018, 140788, 135886, 60612, 24782, 9424, 104707, 14913,
    49954, 130294, 57278, 20463, 2999, 202972, 142112, 186200, 202511, 203465, 83205, 156299,
    170629, 115014, 203399, 88553, 194580, 174549, 50776, 108038, 140009, 38597, 118055]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [13554, 17163, 141527, 120833, 17217, 25426, 38816, 34656, 33588, 150333, 125472, 8438, 51234,
    13687, 6040, 31087, 66073, 131337, 8458, 63505, 145087, 69078, 136123, 203791, 203810, 203838,
    195743]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [153146, 17163, 134178, 19532, 17217, 25426, 49273, 17251, 13687, 97345, 34656, 8438, 8468,
    70713, 134342, 54073, 42091, 35725, 131337, 122676, 98929, 69078, 136123, 60206, 154778,
    83721, 139226, 67554]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [153146, 5580, 13554, 134178, 13773, 78132, 175508, 140084, 5660, 70713, 6040, 141766, 48092,
    55714, 54073, 7513, 57033, 131337, 122676, 98702, 87449, 8458, 98929, 109053, 2967, 60206,
    146554, 83721]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [13554, 13773, 139295, 46193, 46234, 25426, 38816, 19568, 34656, 175508, 96532, 33588, 140084,
    61909, 141766, 48092, 13687, 31087, 54073, 131337, 87449, 8438, 8458, 41181, 98929, 145087,
    69078, 136123, 2977, 60206, 146554, 195743]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [54004, 25400, 50279, 13554, 136490, 25148, 25426, 61, 29838, 134250, 21904, 17724, 141653,
    31557, 76482, 25451, 13667, 59605, 61869, 29812, 141150, 53197, 97337, 46234, 76430, 136079,
    90773, 33828, 139295, 134836, 38816, 65886, 46188, 121744, 25504, 154599, 23526, 54205, 17645,
    130880, 96538, 137029, 111552, 135962, 108882, 65953, 39778, 134268, 6361, 18790, 297, 119531,
    32608, 380, 14317, 110308, 140075, 111249, 13687, 141527, 14053, 154621, 195422, 33920, 71891,
    187351, 49273, 33266, 46452, 31087, 33588, 403, 47269, 19924, 34656, 53217, 5916, 54055,
    24521, 95448, 92601, 85859, 81694, 60907, 14629, 14680, 137250, 51307, 26334, 24305, 135164,
    2584, 59805, 63505, 114015, 131491, 71034, 85891, 18333, 141766, 69078, 53643, 97545, 976,
    130801, 34433, 103770, 66073, 1106, 1574, 76739, 39898, 70928, 7561, 35105, 186404, 118861,
    125472, 85036, 137102, 20598, 105481, 7105, 7120, 7858, 73191, 139370, 203774, 9064, 9118,
    181367, 66312, 97018, 67274, 135872, 69237, 30274, 41316, 42188, 26822, 2833, 54966, 26855,
    127832, 97234, 68088, 77444, 154405, 24782, 9424, 115326, 14913, 194301, 49954, 145087,
    143820, 98478, 170841, 20449, 105801, 2977, 2999, 142149, 137723, 198552, 142319, 172223,
    198755, 79607, 142483, 83205, 156299, 163630, 203399, 88553, 203810, 194580, 144611, 170876,
    11059, 196899, 4681, 144662, 197814, 140009, 13081, 195743]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [33654, 140016, 17097, 76545, 13622, 17163, 13773, 19479, 17205, 29751, 61003, 19713, 196808,
    968, 33420, 23970, 122835, 96841, 84995, 96308, 137105, 8438, 104707, 157697, 58019]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [33654, 46011, 76545, 17163, 13622, 49632, 33771, 19479, 49346, 23970, 17110, 29751, 196808,
    17495, 33420, 87415, 8438, 13968, 5885, 49365, 105417, 96308, 131298, 137105, 122879, 47882,
    113989, 104707, 113352]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [33654, 18716, 46011, 22294, 29721, 13622, 49165, 65, 13773, 1265, 22306, 19479, 62399, 17110,
    33771, 59596, 17495, 46083, 13968, 5885, 34576, 55992, 20088, 42091, 102016, 131298, 131337,
    122879, 47882, 113989, 104707, 187837]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [140016, 17097, 46011, 33771, 13622, 183323, 13773, 49165, 17110, 22306, 67423, 62399, 29751,
    61003, 23567, 930, 14148, 96841, 55992, 46367, 167860, 122878, 31107, 106028, 69299, 14820,
    141916, 104707, 170751, 33366, 148156, 118309, 187837]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (1, 0, 3) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,0,3) (7,-8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,0,3) (5,-8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,0,3) (3,-8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,0,3) (1,-2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (1,0,3) (-5,-8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (1,0,3) (-7,-8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (1,0,3) (-3,-4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (1,0,3) (-1,-2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,0,3) (0,-1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (1,0,3) (0,-1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo1.R02.NegY
