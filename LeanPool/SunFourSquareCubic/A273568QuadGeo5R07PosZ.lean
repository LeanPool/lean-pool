/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R07Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R07.PosZ
/-- Packed bitset 0 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask0 : Nat := sunMask% [
  "887f45ffffff892ff5ff2fa1882fe1882f01g12/9aaf89ffffffbfaf89bb3f33afff23ff2f0bccff41f82f",
  "818f2f01aa2fffd8af89993f179d3ff19d3ff1993ff1ff3ff1d93fff993ff1993ff5ffffff9b3ff39bfff5",
  "bf3ff3993ff1bb3ff3f9fff199fff1ffffff9b3ff1bb3fffbbfffb993ff5g120/af3f23af2fffbf2f23bf2",
  "fb3af2fa3aa2f23aa6f23ffffffaa2f33aaff27ffffffbb3f7bfffffffa3f63aaff73ffffffaa2f33aa2ff",
  "faaffebaa6f2fea3f3fffffffff7fffff6fbbea2ffbaaaf3faa2f3bffffffee6f7fffffffbf2f3bffffffa",
  "b2f3bfaaffbaaff7bfa2f3bba2f3bfa2fffaaffbbaa2f7g121/aa3f23ae3f63fe6f67afafafaa2fa3ee6f6",
  "7ba6f23ffffffaaaf23faff27ffffffbbbff3ab3f23fa2f23aafffbfa2f23ee6f67aa2fffffffffef6f679",
  "9ff919dffff99ff139fff91ddffff99ff1199ff11ffffffbbff19bbff37g12/bbffbbffff91d9ff51fdff5",
  "59bff15bbffff99ff99dfff5de83f41cf2f03ea2f2bcf2f81ccafa9c82f41c82f05ffffffcf6f01ffffffd",
  "f6f45df3f15ebafabfa2f23fffffffc7f45ca2f0feag11/b2f27cc7f45cc6f45cc6fcdcf6fcg13/dd7f55f",
  "fffffce6f45cffff5ff6f45ffffffef6f6ffcffcdcdff45feeffffe6f65ee6fffccffcdfc6f45dc7f4fdc7",
  "f77dc6f47df6fc7dd6feffe6f67dc6f47fffffffe6f67ffffffff6f47dd7f57ff7f77fe6f47dcff5ffe6f4",
  "7de6f47fe6fffdcefcfdcffcfff7ff5fd7f7dfdfffdff7ff5fd7ff5ff7ff7fd7fd5g10/55ffff5dff7f55f",
  "d7f55ff7f77fd7f57fdff55ff7ff7ffffddff7ffffdffddff7f77g120/ccffcfdd7f55cc6f45cf6fc5dc6f",
  "e5dc7f45dcef55ffffffff7f55ceff45df6f45dd7f55ef6f77fc6f45ccff45ffffffce6f55ff7ffffeefcd",
  "fc6f45ff3f01fd2f01f93f03ff2f83f9afa9fd3fd1f96f21fffffffb2f01fbff25ff2ff1fb3f73fb6f23f9",
  "2f01fbff4fff2f81fb2ff1fb2ffff9af8df92f05edff65cc6f65cc6f65cf6ff5ffffffee6f67g12/ceffe5",
  "deff75df7f65dd7f77ef6f67fd7f75ccff65fd6f65ce6f75ee6fffcdeffdcc7f658cff818cff818cff89g1",
  "2/8fff818cff83ffffff8eff8fceffa59fff819dfff1afffaffcff81cdffc1fcff8faefff3feffffbeffab",
  "ccff85ff3ff5afaff5fa2ff58faffd8bfff58a2ff58a2ff5ffffff8a2ff58afff79f2ff59b3ff5bbfffffa",
  "2ff58ffff5fa6ff58efff5aa2fff8aaffd9a2ff5fa3f05fe2ff5fa2ff5ff2fa5ffffadfb2f85fa2ff7ffff",
  "fffa6ff7feff85ffaf15ff3f95fb2f27fa2f1ffaff65fa2f05fa2f05fa6ffffaaf8ffaaf9dcf7f4f8f2f01",
  "8f2f03af2f818f3fa18f2f01g12/9f3f11cfff25ffff33dffff5ef6f67ff2f0fafff73ffff219f2ff1af2f",
  "ffbfffabffffff8f3f458fbfc18f3f45ffffff8f3fe5af3f638f3f41ffffff8f3f498fff459f3ff5bf7f73",
  "af3fe3ff7f638fff41ff7f518fff41ff3fff8fbfc99f3fc588ff89ffffff8c6f498fff93ba6fa3f86ff5g1",
  "8/abff079f6f0199ff11bb7f33ff6ff1abffe3f86f019b7f11aa6fff88ef8bffffffeb7f23ee2f27ea2f23",
  "ef2ff3ea2ff3ea2f23ef2f2fffffffeb2ff3ebff27ff3f23fb3f33eb2f33fb3f33eaff63fa2f23ee2fa3ea",
  "2ffffbbfbbffffff9cbf2fdc3f0f982f0f9f2f8f982faf982f0f98af8fffffff9a2f0f9aff4f9fef0fbb3f",
  "3fbb2f2ffc6fff98ff4ff82f0f9aaf8fba2fffb9bfff982f0f"]

/-- Packed bitset 1 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask1 : Nat := sunMask% [
  "883f45ffffff892ff5ff2fa1882fe1882f01g12/9aaf89ffffffbfaf89bb3f33abff23ff2f0388ff41f82f",
  "018f2f01aa2fff98af89993f17993ff19d3ff1993ff1ff3ff1993fff993ff1993ff5ffffff9b3ff39bfff5",
  "bf3ff3993ff1bb3ff3f9fff199fff1ffffff9b3ff1bb3fffbbfffb993ff5g120/af3f23af2fffbf2f23bf2",
  "fb3af2fa3aa2f23aa6f23ffffffaa2f33aaff27ffffffbb3f73fffffffa3f63aaff73ffffffaa2f33aa2ff",
  "faaffebaa6f2faa3f3fffffffff7fffff6fbbaa2ffbaa2f3faa2f3bffffffee6f7fffffffbf2f3bffffffa",
  "b2f3bfa2ffbaaff7bfa2f3bba2f3bfa2fffaaffbbaa2f7g121/aa3f23ae3f63fe6f67af2fafaa2fa3ee6f6",
  "7ba6f23ffffffaa2f23faff27ffffffbb3ff3ab3f23fa2f23aafffbfa2f23ee6f67aa2fffffffffef6f679",
  "9ff119dffff99ff139fff91ddffff99ff1199ff11ffffffbbff11bbff37g12/bbffbbffff1199ff51fdff5",
  "59bff15bbffff99ff99dfff55e83f41cf2f03ea2f23cf2f81c8afa9c82f41c82f05ffffffcf6f01ffffffd",
  "f6f45df3f15ebafabfa2f23fffffffc7f45ca2f0feag11/b2f27cc7f45cc6f45cc6f45cf6fcg13/dd7f55f",
  "fffffce6f45cffff5ff6f45ffffffef6f6ffcffcdcdff45feeffffe6f65ee6fffccffcdfc6f45dc7f47dc7",
  "f77dc6f47df6fc7dd6feffe6f67dc6f47fffffffe6f67ffffffff6f47dd7f57ff7f77fe6f47dcff57fe6f4",
  "7de6f47fe6fffdcefcfdcffcfff7ff5fd7f75fdfffdff7ff5fd7ff5ff7ff7fd7f55ffffffff7f55ffff55f",
  "f7f55fd7f55ff7f77fd7f57fdff55ff7f77ffffddff7ffffdffddff7f77g120/ccffcfdd7f55cc6f45cf6f",
  "c5dc6fe5dc7f45dc6f55ffffffff7f55ceff45df6f45dd7f55ef6f77fc6f45ccff45ffffffce6f55ff7fff",
  "feefcdfc6f45ff3f01fd2f01f93f03ff2f83f9afa9f93f51f96f21fffffffb2f01fbff25ff2ff1fb3f73fb",
  "6f23f92f01fbff4fff2f01fb2ff1fb2ffff9af8df92f05ed7f65cc6f65cc6f65cf6ff5ffffffee6f67g12/",
  "ceff65deff75df7f65dd7f77ef6f67fd7f75ccff65fd6f65ce6f75ee6fffcdeffdcc7f658cff818cff818c",
  "ff89g12/8fff818cff83ffffff8eff8f8effa59fff819dfff1afffaffcff818dffc1fcff8faefff3feffff",
  "beffab8cff85ff3ff5af2ff5fa2ff58faffd8bfff58a2ff58a2ff5ffffff8a2ff58afff79f2ff59b3ff5bb",
  "fffffa2ff58bfff5fa6ff58afff5aa2fff8aaffd9a2ff5fa3f05fe2ff5fa2ff5ff2fa5ffffa5fb2f05fa2f",
  "f7fffffffa6ff7faff05ff2f15fb3f15fb2f27fa2f1ffaff65fa2f05fa2f05fa6ffffaaf8ffaaf9dcf7f4f",
  "8f2f018f2f03af2f818f3fa18f2f01g12/9f3f118fff25bfff33dffff5ef6f67ff2f0fafff73ffff219f2f",
  "f1af2fffbfffabffffff8f3f458f3f418f3f45ffffff8f3fe5af3f638f3f41ffffff8f3f418fff459f3ff5",
  "bf7f73af3f63ff7f638fff41ff7f518fff41ff3fff8fbfc99f3f4588ff89ffffff886f418fff93ba6fa3f8",
  "6ff5g18/abff079f6f01997f11bb7f33ff6ff1abff63f86f019b7f11aa6fff88ef8bffffffeb7f23ee2f27",
  "ea2f23ef2ff3ea2ff3ea2f23eb2f2fffffffeb2ff3ebff27ff3f23fb3f33eb2f33fb3f33eaff63fa2f23ea",
  "2f23ea2ffffbbfbbffffff983f2f9c3f0f982f0f9f2f8f982faf982f0f98af8fffffff9a2f0f9aff4f9f6f",
  "0fbb3f3fbb2f2ff86fff98ff4ff82f0f9aaf8fba2fffb9bfff982f0f"]

/-- Packed bitset 2 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask2 : Nat := sunMask% [
  "g20/bg11/bfbg15/bg13/bfffbg47/bffffdg48/bg16/dbg15/bg29/9g127/3fffbfag11/3fffbf3g21/ee",
  "eg28/e3fffaeg28/bf7fffff7f7g15/6fffffffffefeg16/e6f7fffffffff6f7g19/eeg30/6f7g363/3fdf",
  "ffaf8fffffffff2fffffbfbg23/8fffffffff6fefffbf9fffefeg17/cg21/2fafffff7fddg10/dg29/dfff",
  "6g23/6fffffdffffffffeg26/dffd7fffdeg18/7fffffeg16/e7g11/6fffddg12/7ffffefffffeg300/7g1",
  "9/7fffffffffefefffffffffef7ffe7f6g35/7fffffffffbfafffffffffeg29/bf6fffffffffeg11/effff",
  "fbfag33/ef6g121/bdffdf8fff8g19/9fff8g13/efffafffffff9fffafddffffffffefffffcg31/cfffdff",
  "fffffeg53/dg23/effffffeg22/dfffffffff5g15/ag11/af8g27/ef5fffbf9fffef6fffff1g33/afffdf7",
  "fdf9fff9fffffffbf2fffbf3fbf9fff9g13/df3f1g11/3g11/7fff3f3fbfffffffff7g25/9fffff8g17/bf",
  "ffffag17/cg11/9fffffbg17/eg29/9g37/6g34/dffbg51/7g15/ef3fffff3fffef2feg15/2g11/7f2ffff",
  "fbg20/eg148/"]

/-- Packed bitset 3 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask3 : Nat := sunMask% [
  "g64/bfffbg47/bffffdg65/dg16/bg29/dg131/bfag17/3g53/3fffeeg28/bfffffff7f7g27/eg31/7g19/",
  "eeg30/eg365/bfffffef9g17/bg33/efffffbf9fffeg19/dg21/bfbg83/dg35/dffdffffdeg18/7fffffeg",
  "29/6fffddg12/7ffffefffffeg398/eg51/eg11/eg165/bfffff9fff9g19/9fff8g25/bfffafdg15/dg31/",
  "cfffdg85/effffffeg22/dfffffffff5g27/ag31/7fffffffffefffffff1g33/afffdf7fdf9fff9g17/bf9",
  "fff9g29/3g19/bfffffffff7g25/9fffff9g23/bg29/bfffffbg17/eg102/dffbg51/7g23/3fffff3g29/7",
  "f3fffffbg20/eg148/"]

/-- Packed bitset 4 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask4 : Nat := sunMask% [
  "g20/bg47/bg47/bg245/bfffffeg17/bg21/eeeg28/ebg33/bg25/efffffffffefeg16/eeg65/eg365/bff",
  "fffafefffffffffafffffbfbg23/afffffffffefefffbfbfffefeg17/eg21/bfafffffffddg10/dg57/eff",
  "fffdffffffffeg26/dffdffffdg42/eg16/dg355/efefffffffffefffffffeg47/efffffffffeg31/eg21/",
  "eg41/efeg121/bg29/bg35/dg47/dg119/dfffffffffdg15/ag11/ag29/efffffbf9g11/dg37/dfffdfdff",
  "fdfffffffffefffffffbfffff9g13/dfbf9g73/dg23/ag17/dg17/bg47/9g143/efbfffffbg64/eg148/"]

/-- Packed bitset 5 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask5 : Nat := sunMask% [
  "g64/bfffbg47/bffffdg82/bg29/bg131/bfeg15/bf3g52/e3fffeeg28/bf7fffff7f7g25/efeg29/6f7g1",
  "9/eeg30/6f7g363/3fffffef8g17/bg33/6fefffbf9fffeg19/cg21/2fbfffffffdg75/dg35/dffdffffdg",
  "59/ddg17/eg404/eg51/eg11/efffffffeg157/bdffdf9fff8g19/9fff9g29/bfddg14/cg31/cg89/eg29/",
  "dfffffffff5g27/af8g29/7fffbf9g11/5g33/afffdf7fdf9fff9g13/bf3fbf9fff9g29/3g19/bg35/9fff",
  "ff9g17/bfffffag35/bg17/eg102/dffbg51/7g23/3fffff7g29/7g28/eg148/"]

/-- Packed bitset 6 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask6 : Nat := sunMask% [
  "g25/bbffbg34/b9fbbfbbg17/bffffbbg13/bbffbffbfff9dbfffbfbg16/bbg40/9bg10/bffff9ffff9g18",
  "/bbfffb9fbffdg126/bfbg15/bf3ffbfa7ff3fb7ffbg29/bfffffffa3ffbaag22/aafffbaf7ffffb3f7g19",
  "/ea3ffbbaaf3fff3fbbg18/bfef3g14/bbffbaafffbg18/aafffbaf2f7g123/7f77feffeg13/ef7fe7feef",
  "67ff7ff7g29/7effff7g13/effeg19/effff7g121/b3fffdfef9g13/efffbbfffffffb7g21/dfefd7df3fb",
  "fefeg19/dg21/2fb7ff7ff7ffefeg27/7ff7g22/e7ffffffffeg37/efff7ff7fd7f7fdeg18/7ffffe6f67g",
  "26/6f77ddff7ffffff7ff7fc7fcfffffeff4g392/daf8g14/bbfbbfdffdff9ff3g21/eff1fbbf73ffeff7f",
  "9bf41fbffffffff8g14/bffag12/5fcffeg20/eefe7g26/7fedfd7ff7efeff7fd7ff5fffffdfffffdg13/d",
  "ffffef7ffdbffff99fff8g19/9fff8fffff9bg18/bffff39ffff3efffffffffc5cffffdfeffag13/beffab",
  "cfffd7fffff5bg24/ag28/9ffffffbfff7g12/8ffffdfefffdg12/aaffff9ffff5fbff5dg22/afff2f87ff",
  "3g25/55ffffb7ffeffffa3f1ffag23/aaf8fffaffddf7fdf9fff9g13/bf3fbf9fff1g29/3g19/bffffffff",
  "f3g13/bfffbfffffff9f3f559fbfcg13/bf3fe7bfbfefff3f53g18/9f7ffdbfff73effff7ff7f638ffff9f",
  "fff59g12/bfffdbg31/effag33/efa3fdff3bfffff7fffff1fffffbffffbdg12/ecefebg126/ddfffffcff",
  "cg14/effefdcff5ffdffdg19/dfffffffff7ffffffffeffffdffffffcff4g23/5f"]

/-- Packed bitset 7 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask7 : Nat := sunMask% [
  "g64/bfffbg41/bg76/dbg15/bg23/bfffff9g131/bfbg15/bfbffffe7g47/bfffaeg22/eeffffbfffffff7",
  "f7g21/7ffffeeg31/7g19/eeg23/effffefeg365/bfffffef9g17/bg39/bfbfffeg19/dg23/bg65/eg47/e",
  "g11/7fdeg18/7ffffeeg31/7fddg12/7fdffffffffeff5g393/afag23/dg33/bfffffefffffbfdg29/ag17",
  "/eg53/efffffffffefffff7g33/efffffbfffff9fff9g19/9fff8g25/bfffffdg15/dg25/bfffafcfffdg3",
  "2/eg28/dg23/effffffeg16/eeg14/7g27/bf8g29/7g17/1g26/ebf8fffbfffff7fff9fff9g13/bfffbf9f",
  "ff9g29/3g19/bfffffffff7g17/bfffffffbf7fff9g19/7fffbg29/9fffffbg13/7fffag23/bg78/dffbg3",
  "7/ecefeg158/eg59/eff6g25/"]

/-- Packed bitset 8 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask8 : Nat := sunMask% [
  "g64/bfffffbg23/bg14/bg256/bg17/bg59/aeg22/aeg14/7g20/affffbag32/3g14/bffffeag22/aag371",
  "/bffffdfff9g13/efffbg37/dfffbg23/dg89/eg47/eg11/7fdg27/7g29/7fddff7g11/dffdffffffff5g3",
  "92/dff8g20/dffdg32/bff7ffffffffdff5ffbg26/ag17/eg20/eg32/effdg11/dg29/dffffefffffbffff",
  "f9fff8g19/9fff8g31/dg15/dfeffffffeffag13/bfffafcfffdg85/effffffeg16/eeg11/bff7g23/efff",
  "ff8g29/7g14/bff1ffag23/aff8g13/9fff9g13/bfffbf9fff1g29/3g29/3g25/bfffff9g59/bg17/ag23/",
  "bg75/eg43/ecffeg137/cg14/effeffeff7g56/dff5g23/df"]

/-- Packed bitset 9 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask9 : Nat := sunMask% [
  "g64/bg56/dg65/dg16/bg29/9g131/bg17/bf7fffff7g46/e7fffaeg22/aeffffbf7fffff7f7g21/7fffff",
  "ef7g27/ef7g19/eeg30/6f7g363/7fffffef9g17/bg45/eg19/dg21/6fbg113/effffffffdffffdeg18/7f",
  "ffffef7g27/6f7fddg12/7fdffcfffffeff5g395/eg23/dg27/eg11/efffffffcg11/eg145/bfffff9fff8",
  "g19/9fff8g31/dg15/cfeg23/beffafcfffdg85/effffffeg16/eeffffdfffffffff5g27/ef8g29/7fffff",
  "ffffefffffff5g27/ef8fffefffdf7fdf9fff9g13/bf7fbf9fff1g29/3g19/bfffffffff7g13/bfffbffff",
  "fff9fffff9g17/bfffffbg53/ag23/bg78/dg40/ecefeg247/"]

/-- Packed bitset 10 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask10 : Nat := sunMask% [
  "g29/bg34/bbg29/bg13/bfffbg252/bg17/bffffbfafffffbfffbg42/aag22/aafffbg10/7g29/7g29/7g1",
  "9/eeg28/eg129/77g23/7feff6ffffff7g49/eg149/bg27/bg35/7dg63/eg53/eg47/eg11/7fdeg23/eff6",
  "g29/77ddff7g11/d7fdfffffeff4g392/dffcg20/dffdffdg27/dffff7ffffffffdffdg11/cg145/bffffb",
  "9fff8g19/9fff8fffffbbg23/3dffff7g10/d5cffffdg18/bfffabefffdffffff7g25/ag39/7g12/8ffffd",
  "fefffdg12/aefffffffffdfbff7g23/bfffff8g29/7g14/bff1ffag23/bff8g13/9fff9g13/bfffbf9fff1",
  "g29/3g29/3g13/bg11/bfff779g33/5bg28/77fffff7ffff73fffff9ffff59g12/bfffdg71/a3fdff7g12/",
  "1fffffbffffbdg12/ecffeg134/eg23/eff7ffdffdg43/dffffffdff5g25/"]

/-- Packed bitset 11 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask11 : Nat := sunMask% [
  "g20/7g31/bfffffffffefefffffbfffff6fff6f3ffffffffe6fefff7f3ffe6g15/df7fff9dg12/7fffff7f",
  "ffffffffbdg12/7fffbg12/dffffbg23/bf7fffbf7fffffffffbf7g125/7f7fbfefffffffffbf7fffbf7ff",
  "faf6f6fbeg10/ee6f7fbg11/bg12/e7g15/bfffffae6fffffffffbe7f7fff7f7g15/7fffffffffefef7g14",
  "/e6f7fffffffff6f7g15/eg10/e7fffff7f7ffe6g10/e6g123/bfffffbg11/afffffbfffbfffffffbeg34/",
  "efffag14/eefffffffffefeg55/bg35/bfffffbg17/3g17/7fff7fffffef6fffffffff7fffffffbg33/6f6",
  "fffffbfffefafffef2fffffffff7f6fff7f7g15/6f2fff7f7fddefffffffffcg18/dg10/cf6g21/efef7g1",
  "4/eeg22/dfffffdffffdg27/eg17/eg11/efddg23/effefdg273/7g15/7fffff7f7g15/7f7g19/efef7fff",
  "6f6g21/7g10/eff6g11/eg41/eg21/efffffefefffffffffefefffffffffeg11/ef6g121/dfffffdeffeg2",
  "3/bfecg10/ceffag13/ddffffefffaffcffeg20/eg10/ccg12/eg21/af6fffaeg11/e6fffbfffffffeg17/",
  "7g11/6g21/9fefffffff7g23/bfffefag15/eg11/ef7fffffbfffff3fffef7g11/7fffffffffeg11/efffd",
  "f7fffffffefffffffff7fffbf7fbfff7f3g13/df7f3g11/7g17/2g11/efff7fffff6g21/9g17/bfffffaff",
  "f6g13/cfffffbg11/bfffffafffefffff6g11/7f9g17/bfffeg19/dg47/ddg23/cefffdf7fffee7g17/7ff",
  "ffeg10/efffffff7fffff7fffeg13/7g11/7fffffffffefeg16/e6fffffffffefeg135/"]

/-- Packed bitset 12 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask12 : Nat := sunMask% [
  "g368/eg70/eg22/eg49/eg29/eg543/ddefffffffffdg55/eg40/dg10/dg57/efddg364/efefffffefeg35",
  "/eg11/eg63/eg43/eg169/dg17/ddg46/ddg118/dg37/efag27/efffffffbg33/eg15/dg27/bfffffbg13/",
  "dfffbg73/dg41/dg23/eg185/eg53/eg29/efeg135/"]

/-- Packed bitset 13 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask13 : Nat := sunMask% [
  "g126/9dg106/bg131/bg13/7fffbf7g21/eeg29/e7g21/ag13/7fffff7f7g15/7fffffffffefef7g14/eeg",
  "11/6f7g26/e7g22/e6g365/7fffffefeg17/bg33/6fefffffbfffefeg15/7feg21/6fbfff7f7fdfeffffff",
  "fffdg29/dfeg70/dffffdg27/eg17/eg11/efddg422/eg41/eg21/efffffffeg11/eg151/dfffeg23/bg13",
  "/cfffag13/ddffffefffeg37/ccg118/dfffffffff7g23/bfffefag29/7fffffbg11/7g11/7g21/eg31/bg",
  "23/bg73/9g17/bfffffag17/cg17/bfffffeg114/dg34/ef7g255/"]

/-- Packed bitset 14 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask14 : Nat := sunMask% [
  "g64/eg11/efffeg11/efefffffffffeg21/ddg29/dg210/eg70/eg102/eg17/eg527/eg83/eg33/dg57/eg",
  "367/efefffffefeg111/eg29/eg13/eg127/dg30/cg10/dg65/ddg36/efffeeg24/eg29/eg21/dg67/eg41",
  "/eg67/bg29/ag11/efffffffffeg21/dg41/dg23/eg45/eg139/eg17/eg35/efeg17/efffffffffefeg135",
  "/"]

/-- Packed bitset 15 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask15 : Nat := sunMask% [
  "g20/7g59/7g23/7g15/dfffffddg12/7g16/dg12/7g209/7fffffffffeg19/7g28/eg22/eg12/eg24/7g29",
  "/7g11/6g17/eg34/eg142/efffffffffbg63/efffffffffeg57/bg35/bg41/7fff7fffffeg19/bg33/6fef",
  "ffffffffefafffef6g11/eg23/3fff7fffffeg83/eg28/dffffdg57/eg489/efffffefefffffffffefeg14",
  "5/dfffffdg27/bffcg10/dfffbg19/efffag37/ccg12/eg23/effffeg12/7g11/eg17/7g11/eg21/dg33/b",
  "fffffbg41/bfffff7g11/7g77/bg41/eg31/dg23/efff7g13/dg23/eg21/7g385/"]

/-- Packed bitset 16 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask16 : Nat := sunMask% [
  "g20/7fb99f7g21/9fff99g10/bbff7f77bfffb3ff7f1bdfff53ff7ff7g12/dffff99f7fffdffff79dfff3f",
  "fffffff7ff1dd7g10/dg10/9ffffbffffffff7ff3fd7ff7bf7ff3fffffb9ffffbg24/9f7g128/7bg11/bf7",
  "ff7bf7ff7aefffffefff7ffffffaeg18/7g10/e7fffaeg22/aeffffee7fffff7f7g15/7fffff7fffefef7f",
  "ffff7ffffffffeeg11/6f7fffffffef6fffffefffeeff7fff7f7g19/ee6f7g126/bbffffbg10/efbfffbbg",
  "11/bg16/ag13/effffbffffabaffffbffeg32/3bg16/5fdffffbfff1ffdff1fffffffbffff9bfff77g16/b",
  "bffff91fdff57fdff55g12/bdff99ffff5dfd7fffffefa3g12/ddffbffffffffcffcg21/6fc5df7ff5efef",
  "abg13/cffcdg20/6fb7df7fdddfef4fffffffcf7fcg18/dffffffcffffdg20/6fefffffcfcfff4fffeg15/",
  "cfffcfff6f5dddffffdffff7g12/ddfffffeff6g17/eg11/67ddff7ffffff7ffff47fcff5ffeff47g12/dc",
  "ffdfdcg366/7f5fffff6g11/dffdffffffffdffdffefffffffffefcg15/7f7fff6feffdefcfffffcfff6fc",
  "g145/9fffd19fff8g19/9fff9ffcffa3ffffff8eff8feeffa5fffff1dffff5bfffaffcffc5cdffc7fcg16/",
  "beffabccff95ff7ff7bfeff7g11/dfffffffeeffffefff5ffffff8eeffdaeg12/7ff5fffffffe7ff78ffff",
  "ffe6ff5g12/aeefff9eeff5ffff55g16/e5ffffbdffef8ffffff7ffffffffefffffff85ffff55fffff5ffe",
  "fafffef5fffff67ffef55g14/ef8fffefffff7fdfffef8g11/89ff7fbfffef8g17/99ffffe5ffffb3fffff",
  "dff7fe7g11/3ffffe7g16/abffffffdf7f559ffff3g12/9f7ff5afff6fffff6bffffff8fffe9afff67ffff",
  "ffff7f77af7fe3ff7f63ffff43ff7f55g12/8fffcdg24/cfffd7g30/efff47ff7fc5ddff75ff7ff7ff6ff5",
  "ffffefff6fc5g12/cceg129/9dffffdeg16/bfffffbefffffcg10/9efffffeg23/cffff9ffffffcg28/"]

/-- Packed bitset 17 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask17 : Nat := sunMask% [
  "g52/bg11/bg55/dfffffbg30/dg29/dffffbg11/bg29/bg131/bg17/bf7g21/eeg29/e7ffffeg28/ef7fff",
  "ff7f7g21/7fffefef7g14/eeg11/6f7g20/eg30/6f7g193/eg169/7fffffefag17/bg33/6fefffffffffeg",
  "19/cg21/6fbfff7fffdfeg39/cg33/dg33/7fdffdffffdg27/6g17/eg11/6fddg14/cffcfffffeff6g389/",
  "dfffffeg41/cg21/efffffffcg11/eg149/dfdfff8g19/dfffbffdffbfffffffceff8g13/dg15/cffdg28/",
  "cfff9fffffffbg42/eg34/bg29/9fffffffff5g23/bfffefag29/5fffffffffefffffff5g11/5g21/effff",
  "f7fdfffff9g15/7fbg23/9g11/bg55/dfffdf9g17/bf7fffafff6g13/cg23/afffffff7f6g11/5g92/dg29",
  "2/"]

/-- Packed bitset 18 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask18 : Nat := sunMask% [
  "g26/7g25/9g11/bbg11/7g35/bff7fffdfffffbg41/bg23/bg11/9ffffbg24/bg131/bg17/bf7g21/beg34",
  "/aeg22/aeg12/7f7g21/7fffffff7g14/eeg11/6f7g20/eg28/ef6g365/7g59/eff7ffffffefeffbg13/eg",
  "24/6ff7ff7g71/efffffffefeg23/efffefff6fffddffffdg27/6g17/eg11/7g17/c7fcfffffeff4g14/cf",
  "fdg401/dffdg14/cg21/efffffffeg11/cg145/bffff1g28/9fffffb3ffffffdeff8g12/1ffffffbffffff",
  "fffc7cffffffeg16/bfffbbefff95fffff7g42/9g30/efff78g10/dg12/aefffffffff5ffff55g22/bffff",
  "f8g29/55g16/5g11/5dg16/8fffffffff7g23/7g93/df7f559g17/bg15/7bffffff9g23/affff3ff7f63ff",
  "fffbffff5dg12/afffcg72/7g11/7fffff7g11/dg12/eceg129/ddg35/dg10/deg29/cffffdffffffdg28/"]

/-- Packed bitset 19 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask19 : Nat := sunMask% [
  "g20/7ff9bg23/9ffffbg11/bg11/7ff7ffbffffffff7g21/9fffffdffff79dfff3g11/1g13/dg15/bg18/b",
  "ffff3g36/bf7g128/7bg11/bf7ff7bffff7affffffeg10/bg30/eg34/ee7fffff7f7g15/7g41/6ffffffff",
  "fefefffffeg11/7f7g20/e6g128/bbffffbg12/bfffbbg11/bg16/bg13/effffbg47/3bg27/7ffdffbffff",
  "fffbffff9bffff7g16/bbffffb3g34/7dff7fffffeff3g16/bg33/6fe5ffffffffefabg16/eg21/6fb7ff7",
  "fffffeg107/efffddffffdffff7g22/6g29/e7g16/77g10/6g459/efffffefeg11/eg150/1g28/bffcfffb",
  "g10/bffffff5fffff1g10/ag38/cfff5ffffffbfeff7g25/eg16/bg24/e7g11/7g21/9eeff7ffff75g17/5",
  "ffffbfffffbg23/b7g16/afffff7g11/7g84/5fffff3g11/7g48/9ffff3g12/bffff7bfff7ffffffbfffff",
  "f9ffff9bfff77g12/affff3g16/7g385/"]

/-- Packed bitset 20 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask20 : Nat := sunMask% [
  "g52/bg11/bbg11/bg35/bffffffdfffff9dg16/dg12/dg10/9g65/bg131/bg17/bg12/eg10/bg36/eg22/e",
  "g73/efffffffffefefffffeffffeg28/eeeg128/bbg17/bfffbbg11/bg40/bbg157/dg22/ddg36/effdfff",
  "fffffeffbg13/cfffdg20/eg111/efffffffefffddffffdg17/ddfffffeffeg29/eg20/cfffffeffeg14/d",
  "fffffcg644/eg14/effeffffffdg13/effeffdffeffcg23/cfffdg41/dffffff9fffffag29/dg10/dg12/e",
  "fefffffeffdfffffdg22/bdffffbg30/dg29/dg16/bg127/dffffd9g17/9g15/ebffffff9fffffafffeg13",
  "/affffbg10/effffffdg12/efffeg61/eg25/eg14/dg12/edeg249/"]

/-- Packed bitset 21 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask21 : Nat := sunMask% [
  "ffffff13f11g13/06f011fffffff3f4f0fffffffbf99fffffffaaf2331ff43023f6f2ffffff46ffd6ffff7",
  "2caf99fffffff2af01222ff5f8fff4299ff1g13/88ff0fffffff98ff00ffffff88ff8fffffffa8ff0099ff",
  "31abffff8fff0f89ff46ffff008cffefffffffaaff62a8ff40g126/91f17g13/20f029f8feba10f420ffff",
  "ff88f8aff2f222fffffff0f428ffffff8ff8a8a8ffaaf0ff6188f8afffffff08f0a2f0ff6040f841g18/00",
  "f08520f33010f40fffffff88f89f33f33320f0001ff53923f6f33ff1f1c0ff03ffffffccfccfffffff08f0",
  "0a20fff0g24/80f08100f3b054ffc4g12/22f2a220ff8033f7f323f6ff0ff28004ffc2ffffff88f88g13/6",
  "4ffec44fc6411f13g13/08f02100f23010f4f0ffffff88f8ffffffff60f02010f420fffffffff8a800ff22",
  "f8ffa8dafcag139/00f8ff3g17/8cf9f9ffffff10f4g14/affafa20f0f010f4f863f6f2g13/0fff0c8f8g1",
  "5/4fffc2ffee23ff73g25/3ff733ffffffeffeef2ff62a2ff623fffffffff6f22ff62aafff22ffff22affe",
  "afffffff2ffea2ffff6200f9f011f91g13/20f80100fa125fff4fffffff88f88f22fa222afa2f11fd3123f",
  "ef60ffc0180ff12f0ff0088f8afffffff08f80264ff4515f95f3ff11g13/55f11f3ffb3f37f73fffffffdd",
  "fddf3ff3ff3ff11f15f53fbfffff5ff55f37ff3fffffffddfd9fffffff1df31f35ff7fffffffd9f99g13/4",
  "0f00341f21150f421ffffffc9f89f62f22360f20350f42963f7f3fff10544ff03ffffffc8f88fffffff59f",
  "1ff66ff63g126/11f11g13/00f01945f65c1ff508ffffff8ff88f32f22a22f04a10ff28aff6fefff80840f",
  "f0afaff8988ff9fffffffaafa2a7cff4c08f9d0g21/32300f31010f500ffffff88f98f22f32fa8f988f0f5",
  "6023f7f24ff1002fff22f2fff0a8f98ffffffff8f10220ff4402f84893f11g13/13f11902f21812ff0afff",
  "fff8ef88f22f32a26f0081ff42823f6ff0ff00846ff4ef2ff28g12/1bf11b22ff48f0f8c0f1f15g13/00f2",
  "439ff25810f440ffffff9bf9df2ff362f1f15118f4f0ffffff0ff0d000ff42f0fff0ccfcdfffffff2eff62",
  "f0ff40f2ff40f3g19/001f2f210f2f481fffffffaf88ff6f6f6f6f444f6f420f3f6f2fff000f2ff02f2ff0",
  "1fafc8ffffffffaf88af6fff252f8f01ff13g13/01f09180f61855f45cffffff88f8ff22f23620f010ffff",
  "fff7f6f6ffffff76ff32f0ff3188f8dfffffff08f15264ff510ffe441ff1g14/0ff00f3ff3bf9ff402ffff",
  "ff9ff9ff2fff222ff0089ff4202ffff20fff011fff02ffff10affaafffffff0ff002ffffff88f8c811f11g",
  "25/32f62ag12/2ff26220f00010f42f23f6f20ff00011ff93ffff0088f98fffffff88ff022fff66g120/00",
  "f84813f15g13/22f2eb22f27a10fc58ffffff88f8cf66f66effffff10f66b23f6fb0ff0480cff6ff1ff598",
  "8f8cfffffff08f04b20ff4f"]

/-- Packed bitset 22 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask22 : Nat := sunMask% [
  "ffffff13f11g13/06f011fffffff3f4f0fffffffbf99fffffff22f2331ff43023f6f2ffffff46ffd6ffff7",
  "2caf99fffffff2af01222ff5f8fff4299ff1g13/88ff0fffffff98ff00ffffff88ff8fffffffa8ff0099ff",
  "31abffff8fff0f89ff46ffff008cffefffffffaaff62a8ff40g126/11f17g13/20f029f8feba10f420ffff",
  "ff88f8aff2f222fffffff0f428ffffff8ff8a8a8ffaaf0ff6188f8afffffff08f0a2f0ff6040f841g18/00",
  "f00520f33010f40fffffff88f89f33f33320f0001ff53923f6f33ff1f140ff03ffffffccfccfffffff08f0",
  "0a20fff0g24/00f08100f3b054ffc4g12/22f2a220ff8033f7f323f6ff0ff28004ffc2ffffff88f88g13/6",
  "4ffec44fc6411f13g13/00f02100f23010f4f0ffffff88f8ffffffff60f02010f420fffffffff8a800ff22",
  "f8ffa8dafcag139/00f8ff3g17/8cf9f9ffffff10f4g14/affafa20f0f010f4f863f6f2g13/0fff0c8f8g1",
  "5/4fffc2ffe623ff73g25/3ff733ffffffeffeef2ff62a2ff623fffffffff6f22ff62a2fff22ffff22affe",
  "afffffff2ff6a2ffff6200f9f011f91g13/20f80100fa125fff4fffffff88f88f22fa2222fa2f11fd3123f",
  "ef60ffc0100ff12f0ff0088f8afffffff08f80264ff4515f95f3ff11g13/55f11f3ff33f37f73fffffffdd",
  "fddf3ff3ff3ff11f15f53fbfffff5ff55f37ff3fffffffddfd9fffffff1df31f35ff7fffffffd9f99g13/4",
  "0f00341f21150f421ffffffc9f89f62f22360f20350f42963f7f3fff10544ff03ffffffc8f88fffffff59f",
  "1ff66ff63g126/11f11g13/00f01945f65c1ff508ffffff8ff88f32f22a22f04a10ff282ff6fefff00840f",
  "f0afaff8988ff9fffffff2af22a74ff4c00f950g21/32300f31010f500ffffff88f98f22f32fa8f988f0f5",
  "6023f7f24ff1002fff22f2fff0a8f98ffffffff8f10220ff4402f84813f11g13/13f11902f21812ff0afff",
  "fff8ef88f22f32a26f0081ff42823f6ff0ff00846ff4ef2ff28g12/1bf11b22ff48f0f840f1f15g13/00f2",
  "431ff25810f440ffffff9bf9df2ff362f1f15110f4f0ffffff0ff05000ff42f0fff0ccfcdfffffff2eff62",
  "f0ff40f2ff40f3g19/001f2f210f2f401fffffffaf88ff6f6f6f6f444f6f420f3f6f2fff000f2ff02f2ff0",
  "1fafc8ffffffffaf88af6fff252f8f01ff13g13/01f01100f61855f45cffffff88f8ff22f23620f010ffff",
  "fff7f6f6ffffff76ff32f0ff3188f8dfffffff08f15264ff510ffe441ff1g14/0ff00f3ff33f1ff402ffff",
  "ff9ff9ff2fff222ff0081ff4202ffff20fff011fff02ffff10affaafffffff0ff002ffffff88f8c811f11g",
  "25/32f62ag12/2ff26220f00010f42f23f6f20ff00011ff93ffff0088f98fffffff08ff022fff66g120/00",
  "f84813f15g13/22f26b22f27a10f458ffffff88f8cf66f66effffff10f66b23f6fb0ff04804ff6ff1ff598",
  "8f8cfffffff08f04b20ff4f"]

/-- Packed bitset 23 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask23 : Nat := sunMask% [
  "g10/9g14/7ffb3g34/bbffff33fbfff3g16/73g13/bff9bg252/9dg16/3ffffbfffffbfffffdg17/7fffff",
  "ffdfff9g11/9acg22/acfffbfffffdfbff7bg18/72ffbf3afffbg25/6ff3bffffff33fffbfffffbeafffbg",
  "18/aafffbg126/7fff77bg17/afffe376fff7fffff7g25/3fff3g11/bbbfffbfeffeg145/73g22/effffbg",
  "30/75fff555ffff63fff3g13/5fff3g23/d7ffff7g35/7g12/6fffff7ffff7g11/7ffffffeg27/efffffff",
  "3bfff3dg17/3ffffb3bfff3ffffdg13/bfffbfffff3f19ff393bffffffff91b9fffbfdff53g391/dff9g14",
  "/3ffbbf5fffdffff5g17/2fffff4bf1ff39g10/59g10/8g14/bffabffffff3ffff3g24/30fff1ffffe5g12",
  "/2fffaffeffeff1fff1abfffbffffb1g11/9g13/9ffbfafffffb7ffff9fff9g17/bb9ffffdg18/efffafbf",
  "ffbb9ffff9a7ffffffff9fcffffff6ffag13/bfffbbefffddfffff7g48/effff7f5fffffdfff5g12/cffff",
  "ff4fff5g12/eefffffffffdf3ff7g23/aff7g29/6ff5ff7fffff3ffffffff1ffaffffffff9g14/affaffff",
  "fff7fffff9fffbg13/2fffbf9g23/2fffff3fff1g29/3g13/afffffefffdf3fff779g21/ag11/47g12/aff",
  "faf3fff2fbfff332ffff3ffff139ffffbffff11g12/bfffdbg12/ddg32/6g20/4ffedd5ff7g12/5g10/75g",
  "12/ecffeg137/dg13/76ffeff6ffffffffddg12/7fff6fffffff7fffff77fffffffffddcfffffdff5dg22/",
  "df"]

/-- Packed bitset 24 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask24 : Nat := sunMask% [
  "g64/bfffffbffbg35/bffbg253/bdg16/bg16/dg25/dg15/dacg22/acg14/7g19/7affff3ag32/3g19/eag",
  "22/aag134/77g18/efffe7f6fff7fffff7g25/3fff7g168/73g22/eg41/7fffffeg18/7g28/7ffff7g35/7",
  "g23/7g46/efffffff7ffff7g18/7fffff7ffff7g28/3f7dffbf7fffffffffbdfdfffffdg395/dffbg14/3f",
  "fbg11/7g26/1ff7g11/7dg10/ag14/bffag12/7g25/6fff7g31/5fff7eg10/5g11/dg13/dffffefffffb7f",
  "fffbfffbg19/bg41/a7g10/effffff7ffag13/bfffbfeg10/7g65/7g12/effffff7fffdg12/eefffffffff",
  "df3ff7g26/7g32/7ff7fffff3ffffffff3ffag23/affafffffff7fffffffffbg13/6g39/3g29/3g25/3fff",
  "77bg33/77g28/773ffff7ffff77bfffffffff7dg12/bg75/eg30/dg12/ecffeg152/6ffeff6g41/7g11/cf",
  "ffffdff7g25/"]

/-- Packed bitset 25 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask25 : Nat := sunMask% [
  "g70/7g295/bdg16/bg42/dfffdg11/dacg22/acfffffffffdffff7bg18/7fffbffafffbg36/3bfffffffff",
  "beafffbg18/aafffbg130/77g18/efffe7f6fff7fffff7g25/3fff3g13/bfffbg151/bg22/effffbg42/eg",
  "22/bg24/7g111/efffffff7ffff3g23/bfffff3g30/7fffbb7fffffffffb9fffffffdfff3g391/dg17/3ff",
  "bff7ffffffff7g26/1ff3g11/7g11/ag14/bffafffffffbffff3g25/0fff3fffff5g25/1fff1bbffffffff",
  "b1g11/9g13/9ffbfbg77/e7g10/efffffffffeg19/eg10/7g55/5fffffdfff5g19/5fff5g13/eg11/3ff7g",
  "56/6fffff7fffff3ffffffff3g37/7fffffffffbg13/6g35/7g33/7g19/efffff3fff77bg21/ag11/67g18",
  "/7g11/2fffffffff37bfffffffff3dg12/bg18/dg32/7g54/dg12/eeg154/76ffeff6fffffffffdg24/7ff",
  "fff77g11/cfffffdff7g25/"]

/-- Packed bitset 26 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask26 : Nat := sunMask% [
  "g25/7fff7g40/77fffff7g16/7g271/bg17/bffffbg41/bg12/aeg22/aefffbg10/7g59/7g19/eeg22/eeg",
  "134/77bg17/efffe7f7fff7fffff7g25/3fff3g22/eg146/3g22/effffbg42/eg18/dg140/eg12/7g29/7g",
  "28/7ffdff7g11/d7fdfffffdff5g392/dffdg20/5ffffffff7g26/7ff7g11/5g11/cg17/eg12/7g25/7fff",
  "7g31/5fff5g11/5g25/dg81/de7ffffffffdfefffffffffeg19/efffdffffff7g65/5g12/effffff7fffdg",
  "12/eefffffffffdf3ff7g23/aff7g32/7ff7fffff3ffffffff1ffag44/bg13/efffbg35/3g29/7g13/eg11",
  "/bfff77bg21/eg11/57g30/affff3ffff73fffffbffff59g12/bfffdbg73/5ff7g12/5g10/7dg12/ecg155",
  "/6ffeffeffffffffdg32/7g11/cfffffdff5g23/df"]

/-- Packed bitset 27 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask27 : Nat := sunMask% [
  "g70/77g22/77g270/bdg16/3g42/dg16/acg22/acg14/7bg18/7g10/bg25/7ffbbffffff33fffffffffbea",
  "fffbg18/aafffbg130/77g18/efffe7f7fff7fffff7g25/3fff3g13/bfffbg150/73g22/effffbg36/75ff",
  "ffeg18/5fffbg24/7g53/6g29/eg27/efffffff3bfff3g23/bfbfff3g18/bfffbfffffbf3fff3bg10/b9ff",
  "fffffdfff3g391/dffbg14/3ffbff7ffffffff7g17/2ffffffff1ff3g11/7g11/ag14/bffefffffff3ffff",
  "3g25/3fff3g18/3fffbffffffff1fff1bbfffffffff1g25/9ffbg61/efffeg13/e7g10/efffffffffeg19/",
  "eg10/7g48/effff7f7fffffffff5g12/effffff7fff5g12/eeg11/3ff7g26/7g29/7g11/7g20/bg25/7fff",
  "ffffffbg13/6fffbg25/6fffffffffbg29/7g13/eg11/3fff77bg21/ag11/67g12/afffag13/afffffffff",
  "37g10/3dg12/bg94/7g24/eeg155/6ffeffeg22/7fff6fffffff7fffff7g18/dff7g25/"]

/-- Packed bitset 28 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask28 : Nat := sunMask% [
  "g41/6g23/7ffff74g17/efffff6g17/eg253/5f7g14/36f7g11/7f7ffffffbg18/cfffeffffffbffbffacf",
  "ffffdg16/acfbfeg11/3g18/3ff7f7fbfff3fff7ffffffffbbffbffff7f7g12/33f7ff3ff3f3eafffbg18/",
  "aaffbbg37/1fffbg24/35ffb3f3fff333ffff3ffbb3bdfffbg31/dfff7fdfbg14/eefff7f1fff0fff7f4ff",
  "fffffbg17/0fff0g13/9fffbg151/9ffffbg17/affffbg24/bffffbbdfffdbdffffeg18/dfffag23/c7fff",
  "ff3ff7g29/77g13/2ff73f2ffffbg12/bfffbbag10/eg12/affffafffffe71fff375ff3g14/3fff3f3fff3",
  "g12/b9ffbf3fff33bfffbf3fff33ffffff3fffb9fffffff5ffb1g153/bbg17/ag23/bfefffag11/bg10/bb",
  "feg29/eg131/35f73g13/23ff3ff7ffffffff7g11/bf3ff72f6fffef31ff2ffff7ffffff7fefffffffffeg",
  "13/abffbfffffff7ffbf3g25/5fff4fff7f4fffffffdffbf3ff3bffffffff6fff0bffffffff3f1g11/8g13",
  "/dfbbfbffffefffffff7f7g15/7f7fff7g22/efffefefffefffffefe7fffffff7ffeeffffffffeg19/efff",
  "fff7fff7fff77g13/67ff6g25/efff67f5fffd7cfff4g12/ecfffef5fff5g12/eefffefffffffbfffff7g1",
  "9/7g11/7fffffffffbfffffff7fff6fffff6fffff7f7fffff3g12/bg26/3fbffffff3g14/3f7fffbffffff",
  "f77g16/3ffffffbg20/eg34/7fff773g21/2g11/67ffffffbfffff6fffafbfffacffffffafffff3fff35ff",
  "fffeffff3dg12/bg18/7ff7g28/77eg17/7g21/7f7g11/6g18/eg126/dfffff7g16/66fffff7fffefffffc",
  "fffffffdffff6ff7ffffffff77ffff6ff7fffff7fdfffffff5g16/ecffffefffff"]

/-- Packed bitset 29 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask29 : Nat := sunMask% [
  "g70/7g296/dg16/bg42/cfffeffffffbfffffacg22/acg15/3g18/3ffff7fbfff3g36/3bffff3ffff3eaff",
  "fbg18/aag41/1fffbg24/75fff3f7fff3fbffff7fffb3fdfffbg35/7fdg16/effff7f1fff0fffff6g25/0f",
  "ff0g13/9fffbg151/bg22/effffbg42/eg22/ag23/e7fffff7g88/eg23/e7ffff37g22/3g28/bfffffff3f",
  "ffb3ffffff3fffb9fffffffdffb1g390/7fff7g13/afff3g11/7g13/7fff3f7fffff3fff2g11/7feg23/af",
  "ffbg12/3g25/5fff4fffff4g25/6fff0g11/1g11/8g13/dffbffffffeg54/efffeg13/eg12/effffffffeg",
  "19/eg126/bg59/6fffff6g26/bg26/3ffffffff3g14/3fffffbffffffff7g44/eg34/7fff773g21/2g11/7",
  "7g12/efffaffffffeffffffafffff3fff37fffffeffff3dg12/bg18/7ff7g29/7g54/7g151/7g16/76ffff",
  "f7fffefffffcg12/7g11/7fffff7g10/dfffffff5g28/"]

/-- Packed bitset 30 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask30 : Nat := sunMask% [
  "g70/7g373/ecfffffdg16/acfbg39/bfff3g23/7g12/3bg10/eafffbg18/aag41/1fffbg24/3ffff3fffff",
  "bfbg11/dfffbg35/7fdfbg21/1fff1fff7f6g25/5fff0g13/9fffbg151/bffffbg59/bdffffeg18/dfffbg",
  "23/c7fffff3g32/7g17/7bf6g23/eg23/bg11/7bfff37g51/bfbfffff3fffb3g19/5ffb1g153/bbg47/ag1",
  "1/bg43/eg131/7ff77g29/7g13/7ff72f6fffff3fff2g13/eg23/afffbg10/bfbg25/5fff5fffff5g25/7f",
  "ff1g23/9g15/bbg16/7g21/7g26/eg26/effffffffeg146/bfffff7g31/7g17/7fff6fffffefffffff7g18",
  "/bg26/7ffffffff7g29/7g44/eg34/7fff773g33/77g12/7fffaffffffcffffffag21/3dg12/bg18/7ff7g",
  "29/7g73/eg132/7g27/efffffcg12/7ff7fffffffff7ffff6ff7g15/5g16/ecffffefffff"]

/-- Packed bitset 31 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask31 : Nat := sunMask% [
  "g71/5g23/7g271/5g16/37g15/7g42/ecg22/acg34/3ffff7fffff3g36/3bg10/eafffbg18/aag41/1g29/",
  "5fff7f7fff33bg11/dfffbg35/7fdg23/1fff1fffff4g25/5fff0g13/9fffbg151/bffffbg22/bg24/bfff",
  "fffdfffdbdffffeg18/dfffag23/c7fffff3g47/bfffbffffffbg18/eg10/eg12/ag11/73fff37g22/3f3f",
  "ff3g18/3fff37ffffff3fff3bg19/5ffb1g154/bg17/bg41/bg13/eg29/eg131/3fff3g13/bg15/7g13/3f",
  "ff3fffffff3fff3g37/bg11/7ffff3g25/7fff7fffff5g12/3fffbffffffff7fff1bg22/9g13/dffbfbg63",
  "/eg26/effffffffeg146/bg59/6fffffeg26/bg35/7g29/7g79/7fff773g21/3g11/77g12/7fffag13/ag2",
  "1/3dg12/bg18/7ff7g236/7g17/7fffffffffefffffcg12/7g12/7ffff6g18/dg28/"]

/-- Packed bitset 32 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask32 : Nat := sunMask% [
  "g41/6g23/7fffff6g23/6g271/7g33/7ffffffbg59/eeg41/bfff3g12/bbfffffffff7g12/3bg34/eag41/",
  "7g28/3ffff3f3fff3fbg51/7g25/7fff1fffff4g25/7fff0g169/bffffbg53/bfffffbfffffeg22/bg23/c",
  "7fffff3g33/7g17/3faffffbg42/eg11/7bfff3fdff7g43/3fff37bfffff3fff3bg19/5ffb1g196/bfffff",
  "ag11/bg43/eg131/3g33/7g11/bf3fff3f7fffff3fff3g41/bg12/bg25/7fff7fffff5fffffffdffbg14/7",
  "fff1bg22/9g16/bfbg12/7g23/7g26/eg11/eg23/eg146/bg47/bg11/6fffffeg26/bg35/7g29/7g79/7ff",
  "f77bg33/77ffffffbfffff7fffag13/ag21/3dg31/7ff7g29/7g206/7g33/cg25/7ffff6g18/5g16/ecfff",
  "fefffff"]

/-- Packed bitset 33 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask33 : Nat := sunMask% [
  "fffffff7ff1g17/b9g22/9g11/3bffff77f7fff3g16/73g17/3ffffdfdfff47bdff1g13/8cffaffffffffd",
  "ff4dffffff9fff8g11/27ffff77afffffafffag25/afff67ag131/b5g16/2g12/4fff7ffffffbeffffffff",
  "f7fffffff6g16/ecg22/8g11/eeff7g19/6fffffffff7ff6ff7ffffffffeffff77ff7ff7ff7fffffff67ff",
  "ff7ffffffeg22/efffffeeg28/c4ffedf5fff5g18/26ffb7ffffff77fff727ffff1fff93ccffcbg24/ecff",
  "fde7ffe737ffbg13/afffabf7fff7f7fff3ffffffbg17/77fff7g10/abefffebffffbbg144/85ffff3g17/",
  "ccfff9g24/affffff5fffd77ffffeffffbg13/cfffdg19/cfffdafffe37fff7g30/bg12/2fff2fffff23g1",
  "2/2fff2befffebfffff3g12/efffefffffff84fff337g16/24fff3f4ff17g12/dfffef36ff27ffff2f7fff",
  "7fffffff0fff03efffdff4ff43g12/0fff03fcffdg367/35ff1g20/5ffdfffff6fffffffbfff8f3eff2fff",
  "ffff76ff6fafffffffff6fefffdffeff8g13/afff6fffffffbfffd1g22/b7f7ff37g16/9f37ffffffffd9f",
  "7ff773ffff3ffff51fffffbf7g20/13ffffddg29/dffffddffffeffffffffeffcff6ffeff7fffdfffffff7",
  "ffffffffcdfeffcffeg20/dffeffddg24/e6g22/9fffffaffff7f7fffffefff7ffffffeffff3cefffbffff",
  "f5g12/affff3fefffdf7ff71g22/b1f7ffb5f7fff3g10/bff7fff7f7ff75fffffff7fff7g11/bf7ff31g24",
  "/dfffffbg17/8g23/9fffffag53/efffffefffffdfff553g17/0fffefffffbfffff43ffffff9fffff2fff2",
  "7g12/2ffff34fff45ffffcbffff19g12/0fff03ffffffccffdf75ff5g26/6g16/6fff77ffffd576ff7f67f",
  "ff74fff55dfffdfffff55g12/cfffdg127/8dffff37g16/e7ffefffff7ffdffdfffffff9fffcf67ff6ffff",
  "fff77ff6f27ffff4fff5fcfffeffdff5g20/dffdf"]

/-- Packed bitset 34 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask34 : Nat := sunMask% [
  "g52/dg24/7g17/7g270/bdg16/bg12/4fff7ffffffbefffffffff7g24/ecg22/ag15/7g29/7ff6g11/eg14",
  "/7ffffffff7g11/eg28/eg130/7bg30/7fff3ffffffbg34/bfffffbg151/7g27/bg35/dffffffeffffbg13",
  "/cfffdg78/efffffffffeg19/eg23/efffeg12/7g25/eff7g13/dfffeg11/7g17/d7effffffcff47g22/dg",
  "392/5ffdfffff7g11/cg29/7g11/cg179/dfffffeffffffffeffcfffffeg14/7ffffffffddfffffffeg26/",
  "ddg48/9fffffag29/cg10/5g12/eg10/df7ff7g23/bff7ffbg24/7ffff75fffffff7fff7g16/35g30/bg17",
  "/bg23/9fffffeg53/eg15/77bg17/bg15/4bffffff9fffffafffe7g12/affff3ffff77fffffbffff59g12/",
  "afffcg71/d5ffffffe7fffffffff5g10/55g12/efffdg152/7ffffffff7ffdffdfffffffdfffcfffff6g14",
  "/7g10/dffffffdff5g25/"]

/-- Packed bitset 35 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask35 : Nat := sunMask% [
  "g71/7fffff7g17/7g271/dg16/3g12/cfff7ffffffbeg34/ecg22/eg35/7g12/eg11/eg11/7g10/77g11/e",
  "g22/eg131/efffe7bfffbg20/7fff7fffff3ffffffbg18/7fff7g17/bg150/a5ffffbg22/bg24/bffffff5",
  "fffd77ffffeffffbg13/cfffdg23/defffeg49/6g29/eg23/eg11/acfff3g23/bfefff7g18/bfffbfffffb",
  "f7fff7g13/effffffcff53g22/dg368/dff9g20/5ffffffff7g11/9fffff3ffffffff7ff7g23/9g25/bfff",
  "d3g25/7fff7g16/df3g10/bf7fff7bffffbg13/7g20/9bg41/dg13/effcfffffeffffffdfffffff7g11/ef",
  "ffffeg20/dfffffddg148/bff7g20/bffffffff7g11/7g20/bg31/bg17/bg23/bfffffag53/efffffeffff",
  "fffff57bg17/bg15/47ffffffbfffffafffag13/affff7g16/1dg12/efffdfffffffeeg35/eg16/effff7g",
  "12/e7g166/edg23/7g11/dffdg11/cf6fff6fffffff7fff7f6g18/dff5g23/df"]

/-- Packed bitset 36 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask36 : Nat := sunMask% [
  "g29/dg90/dffffffdg16/9g12/dfffdffffff9g65/bg132/dg16/bg12/cg10/beg34/ecg22/cg11/eeg35/",
  "eg11/eg22/eg12/eg22/efffffeeg28/ddfffdg42/afffffbfffffcdg28/effffdffffefbg17/bfffbbg11",
  "/bffffffbg33/abefffffffffbbg144/8dffffbg17/ddfff9g35/dffffffeffffbg13/cfffdg24/efffeg5",
  "9/eg13/efffeg25/eg11/8cfffbbg17/bdg22/dfffeg11/eg13/efffdfefffdffeffebg12/cffffbfcffdg",
  "395/dg17/dg35/dfffffdg174/dffffdg14/effcffeffeffffffdg16/efffffdffeg20/dffeffddg48/9ff",
  "fffag23/efffffcg10/dg12/eg10/dg28/bdffffbg30/dg28/bdg144/dfffddbg17/9g16/bffffff9fffff",
  "afffeg13/affffbg10/dfffffd9g12/cfffcfffffffeeg52/efffffffffddffffffefffffeg15/ddg144/8",
  "dffffbg30/dg10/9fffffeg17/afffffefffffcffffffdg28/"]

/-- Packed bitset 37 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask37 : Nat := sunMask% [
  "g124/eg19/bg27/ag11/bg47/efbg149/bg12/eg10/beg58/eg48/eg11/eg58/efffffeg77/bg47/efffef",
  "bg17/bfffbbg11/bffffffbg45/bbg144/afffffbg22/bg24/bg17/effffbg13/eg28/afffebg35/bg12/a",
  "fffafffffabg42/eg11/aefffbbg22/bg24/bg40/bg12/effffbg486/bffffbg46/bfbg10/bffffffbffff",
  "bg91/effefffffeg32/eg176/bbffffbffffffbg204/bg17/bfffffffffbffffffbffffffbfffffafffag1",
  "3/affffbg16/bbg16/bbffffffeeg35/eg16/eg17/eg167/eg51/efefffeg13/eg47/"]

/-- Packed bitset 38 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask38 : Nat := sunMask% [
  "ffffff77g33/7g29/667g21/6g12/6ffff6ffffffefff6fffff7g13/bfff7g23/bg11/bfffff3g23/3ffff",
  "fefffffffefff6feg132/7f77g13/37f73fffffff7ef7f7ffffffbeffag41/efffffefffffff6ef3a6g30/",
  "3ffff7fffff37eg10/bafffffffff7ffffff3fffff33g34/6affeg38/7f7g20/3ff7b3ffffaff3f7f333g4",
  "4/ef67ffe6bffbg14/bbfbbbf7f3f37ff7f6ffffffbg17/37f7f2g28/eg139/63ffff3g22/bffffff7g24/",
  "3fffa33fffa67g17/2fffbg23/e6fffe27ff7g26/7ff7g14/3ff72fffffabg28/66g12/6ffff7ffffeb7af",
  "ff27fff7g14/3fff3f7fff3g18/3fff33fbffbf3fff3bg19/3ff33g12/7fff36g135/bg23/bfbg13/bffbf",
  "ffffabfbfffbffffabg28/eg13/efffebg126/77f7g14/3ffffff7f7fffff7ffffffffbfffbf3ff73ff3ff",
  "ff33ff3fbg21/bg14/bff3g10/bfbg25/7f7f7fff7f7g10/bfbff33fffffbbf7f773bg18/7g19/3b7bg12/",
  "7f7g15/7f7fff6g17/effefffffeg10/7eff7f7g15/eg19/7ffffffeg122/bfffbg21/333f7f3fbfff7f7f",
  "ffffffbfffffff7fff7fff7ffffbbf7f7g15/bffbg145/6fff663ffbg14/3fff7g12/7ffffffbfffff3fff",
  "ag13/ag21/3effffefffffff7ffb36ffffffeefffe77f77g25/7ef7feg70/7g127/efffee77ff7g14/7fff",
  "ffff7ff7ffffeg10/ef7ff7fffffffff7ff6f6ff7g18/7fffffefffffff6fffffffffef"]

/-- Packed bitset 39 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask39 : Nat := sunMask% [
  "g71/7g23/7g17/7g253/7g16/37g11/efff7ffffffbeg58/6ffff6g30/3ffff7fffff7feg10/baffffffff",
  "f7g12/33g34/6bg41/7g32/bff3fff333g46/e7fff6bg24/7fff7fffff6ffffffbg17/b7fff2g168/ebfff",
  "fbg22/bg35/ebfffffeg18/afffbg23/e6fffee7g47/bg10/bg29/eg12/6g11/7afff27g18/3fff3f7fff7",
  "g18/3fff37ffffbf3fff3bg19/3ff33g196/bfffffeg11/bg43/eg131/7g41/bfffbf3fff3fffffff3fff3",
  "g23/bg17/7g38/7fff7g16/bfbg10/bf7fff3bg39/b7bg12/7g41/effefffffeg14/7g17/eg149/bg29/7g",
  "17/bg11/7g11/7g17/bffbg145/7fff77bg17/3fff7g12/7ffffffbfffff7fffag13/ag21/3g13/7fff76f",
  "fffffeefffef7ff7g26/efffeg198/effffef7g17/7g15/eg12/7g12/7ffff6g47/"]

/-- Packed bitset 40 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask40 : Nat := sunMask% [
  "g41/7g29/6g23/6g17/6ffffffefffeg65/bg23/bg19/eg132/7g29/efff7ffffffbeg58/6efff6g41/3fe",
  "g10/bafffffffff7g12/3bg34/eag64/3fffb3ffffbff3fff33g47/7fffffbg28/bfffffeffffffbg17/3f",
  "fffag168/ebffffbg59/bg28/bg23/e6fffee7g51/2ffffffbg29/eg12/eg11/7afff2ffff7g43/3fff33f",
  "fffbf3fff3bg19/7ffb3g196/bfffffeg11/bg43/eg131/7g45/bf3fff3fffffff3fff3g41/3g48/7g10/b",
  "g12/bfffff3bg39/b7g13/7g41/eg20/eg170/bg47/bg11/7g32/bg145/7fff66bg34/7ffffffbfffff7ff",
  "fag13/ag21/3g13/7fff76ffffffeefffe77ff7g26/efffeg198/effffef7g33/eg12/7g12/7ffff7g47/"]

/-- Packed bitset 41 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask41 : Nat := sunMask% [
  "g95/7g17/7ffffffefff6g19/bfff7g41/7g23/3g17/efeg149/7fffbffffffffeg11/effag41/eg13/eff",
  "faeg30/3ffff7fffff7feg10/befffffffff7g12/bg35/eg65/3fffb7g11/7bg47/efffffbg34/effffffb",
  "g17/7ffffeg168/efffff3g22/bg35/e7ffffeg19/eg27/eefffe37g47/bfff2fffffabg29/6g12/6ffff7",
  "fffffffefff3g23/3fffff7g18/3fff37g34/33g12/7ffff6g178/bfffffeg55/eg177/bfffffbg11/7g23",
  "/bg17/7g59/bfbg10/bffffffbg39/bg56/eg20/eg20/eg176/33g11/7g202/efbg17/3fff7g12/7ffffff",
  "bfffff3fffag13/ag21/3g13/7fff36ffffffeeffff7g30/efffeg70/7g127/efffff7g34/eg10/ef7g15/",
  "7g23/7g25/"]

/-- Packed bitset 42 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask42 : Nat := sunMask% [
  "ffffff7g65/eg22/6g12/6ffff6ffffffefffeg89/bg19/eg174/effag41/eg13/effbb6g41/3g12/befff",
  "ffffff7g12/bg35/eg44/7g20/7fffb3ffffaffff7ffbg45/efffffffbffbg23/3fffff7feffffffbg20/7",
  "g170/efffffbg58/bg25/efffbg23/eefffea7ff7g29/7g18/affffffbg28/eeg12/eg10/bfefff2g29/3g",
  "18/7fffb3ffffbg29/b3g12/7ffff6g161/bg16/bfffffebg10/eg43/efffebg172/bfffffbg35/bg77/bg",
  "11/bbfff7ffbg38/bbg16/7g39/eg19/7effff7g15/eg26/eg154/3fffff7f7g33/7g18/bg149/e6g35/7g",
  "12/7fffeg13/eg35/7ffff6ffffffeefffe7ff7g29/7feg198/effffeg27/7fffffffeg12/7g20/7g32/6g",
  "11/"]

/-- Packed bitset 43 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask43 : Nat := sunMask% [
  "g12/8fc8a98fd8a99fddbfffffff8ec8a9cfccfddffbbbaffcad9ec8a98ec8b99ef9a9fecdfbffffffcece",
  "edaeeaab8ec8f98fc8ab8fc8bd9fddb99cdffb9cc8a99fd8a9dfddfdfef8bf9cc8adfdc8f9dddbb9fffcad",
  "9cc8eb9dc8fbfeeaabdccdafffffffdcfcedbefaab9cc8f9dfc8e9beeaaf9df9b98cf9fbfff8a98ff8a99d",
  "fdf9cef8bf8cf8a9cff8a9ddfbb9ecffed9cf8a98cf8a9acf8e9g18/aefaeb8cfaff8df8a9fcf9adbdfdb9",
  "acecfbafeca9affca9bffdb9aeeebfacfce9edfcf9fdffb9fffffffceca9aceda9adfca9acfdfbffffffec",
  "ecedaeefabffffffadfce9ececedddddfdccccffffffffcfdceddddffdffffffccccedcdcfefddfffdecfc",
  "efdcccefffffffccccedcccfefffffffcddcedeeeeefccccfdfdccedecccfdg120/bfffb9bdf9fbfde8a9a",
  "ff8efbdfdb9ffffffade8a9fdf9f9fdfbb9effcadbde8abbfe8adede8a9g12/efecedefeeabade8f9adf8a",
  "9edecedbffbbbaefbfb8cecabfff8a9ffffff8ee8bfccf8afcdefffddfbb9affeff9cf8a98ce8fb8ceaa99",
  "fedabg12/eeeaab8cfff98de8a98ee8adbdd9b9beeafb9ec8a9ffddef9dddb99edfbfffffffddccadfffff",
  "fbcfcaf9cc8e99ccaf99cc8a99fedebffffffdcccedfeeeef9ecaf9fdcfaf9dc8adbffbbfaeefffeeefefb",
  "ffaafbfffbfafeabfbefaffefebag19/aeeaafffffffbfffbfffffffeeeeeffeeaafaefaffafeeafaeeaaf",
  "9df9f98ff9fb8cfde9fff9ef9ffdf9aefbffbffbebdff9f9ddfbfdacfded9cfde98dffe98cf9e9ccfdefff",
  "ffffeeffefaefffb8ff9f98df9f9fcf9edffd9bdfdd9g11/9bdfdddbfffd9bffdd9bdfdf9bdffdbbffdfdf",
  "dfdd9bdfdd9bdfdddfdfdfdbffffffffdddfdfffbbffdd9fdfdd9bdfffbbfbffffffeeeffaeeaebg11/bae",
  "eaffafeaebefeafbfffbfbeefffffeeeefaeeaebbeeaebaeefebg18/bffbffafeaebaeeaff9dd9bb8cc8fb",
  "8cc9ab9ff9bb9fddbb8eccbffec8abffffffdddbfbacffaf9ccfafccccef8ccaabg12/ccccefaeeaabaeea",
  "fbffc8ab9dd9bfddf9bfefeaffcdc8afefffafffffbfcff8bfffefafcdc8afdddbbg13/cdccefcdfaafcfc",
  "dafffffffcdccefeffbafcdc8ffdfc8afcdc8ag124/bb9fecffffcc8e9ffd9b9fdddbbffd9bffcccf9ffff",
  "fffddbbdfcfcadfcf8a9fff8b9fcc8abg13/cccfdfeeaabfcecfdfffffffcc8fdffffff8ccafb8cc8a9ffd",
  "8a99dddb9aeefbfccccefcdccedddfbb9aefcaf9cccaf8cc8a9ffffff8ccdabffffffcfccedg12/8dc8a9d",
  "cceedffffbf8ffcff8fc8addfdced9fddbdffdbbfbfc8fdcff8adffdffdeffcedbfc8bdffc8ad8fc8ad8fc",
  "dbfffffffffddfdbffaff8fcffd8fc9af8fc9affdd9b9fcc8fffcc8a9ffd8affdddb9fec8fffeebabfdc8a",
  "9fddfb9fcfeadfcc8a9fcf8a9feccadfdfdabfffffffefeeffeeaaffccaf9ffeaabffffffddddfd8cc8fb8",
  "dcfa9ffffff9dddf9afebbfafeaabcdc8a9dfdbf9ecfced9fc8f9ccc8a98ce8f9g12/cdccfdaeeaabfcc9f",
  "f8de8ad8cc8adbffbfbccccffcccced8ff8a9bfffbbffffff8fc8a9ffffffdfdbf9acfcefffffff8cdfad8",
  "cc8a98ccdebffffffccccedfefabb8ccaf98dc8f98fc8af9fdfb98effff8ecfa98fdff9bfdfbbffcfff8ec",
  "fa9dfcfaddfdfbfaeffafdecfed9fdfb9fecff98ecfabffffffcecfedafefab8fcff98fcfb98ecfadg120/"]

/-- Packed bitset 44 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask44 : Nat := sunMask% [
  "g12/8fc8a98fd8a99fddbfffffff8ec8a9cfccfddffbbbaffcad9ec8a98ec8b99ef9a9fecdfbffffffcece",
  "edaeeaab8ec8f98fc8ab8fc8bd9fd9b99cdffb9cc8a99fd8a9dfddfdfef8bf9cc8a9ddc8f9dddbb9fffcad",
  "9cc8ab9dc8fbfeeaab9ccdabffffffdcfcedbefaab9cc8f99fc8a9beeaaf9df9b98cf9fbfff8a98ff8a99d",
  "fdf98ef8bf8cf8a9cff8a9ddfbb9ecffed9cf8a98cf8a98cf8a9g18/aefaab8cfafb8df8a9fcf9adbdfdb9",
  "acecfbafeca9affca9bffdb9aeeebfacfca9edfcf9fdffb9fffffffceca9aceda9adfca9acfdfbffffffec",
  "ecedaeefabffffffadfca9ececedddddfdccccffffffffcfdceddddffdffffffccccedcdcfefddfffdecfc",
  "efdcccefffffffccccedcccfefffffffcddcedeeeeefccccfdfdccedccccfdg120/bfffb9bdf9fbfde8a9a",
  "ff8afbdfdb9ffffffade8a9fdf9f9fdfbb9affcadbde8abbfe8a9ade8a9g12/efecedafeaabade8f9adf8a",
  "9edecedbffbbbaefbfb8ce8abfff8a9ffffff8ee8bf8cf8afcdefffddfbb9affeff9cf8a98ce8fb8ceaa99",
  "fedabg12/aeeaab8cfff98de8a98ee8ad9dd9b9beeafb9cc8a9ffddef9dddb99edfbfffffffddc8a9fffff",
  "fbcfcaf9cc8a99ccaf99cc8a99fedabffffffdcccedfeeeef9ecaf9fdcfaf9dc8adbffbbfaeefffeeefefb",
  "ffaafbfffbfafeabfbefaffefebag19/aeeaafffffffbfffbfffffffeeeeeffeeaafaefaffafeaafaeeaaf",
  "9df9f98ff9fb8cf9e9fff9ef9ffdf9aefbffbffbebdff9f9ddfbf9acfded9cf9e98dffe98cf9e9ccfdefff",
  "ffffeeffefaefffb8ff9f98df9f9fcf9edfdd9bdfdd9g11/9bdfdddbfffd9bffdd9bdfdf9bdffdbbffdfdf",
  "dfdd9bdfdd9bdfdd9bdfdfdbffffffffdddfdfffbbffdd9fdfdd9bdfffbbfbffffbfeeeffaeeaebg11/bae",
  "eaffafeaebefeafbfffbfbaefffffeeeefaeeaebbeeaebaeefebg18/bffbfbafeaebaeeaff9dd9bb8cc8fb",
  "8cc9ab9ff9bb9dddbb8ec8bffcc8abffffffdddbfbacffaf9ccfafccccef8ccaabg12/ccccefaeeaabaeea",
  "fbffc8ab9dd9bfddf9bfefeaffcdc8afefffafffffbfcff8bfffefafcdc8afdddbbg13/cdccefcdfaafcfc",
  "dafffffffcdccefeffbafcdc8ffdfc8afcdc8ag124/bb9fccffffcc8a9ffd9b9fdddbbffd9bffcc8f9ffff",
  "fffddbb9fcfcadfcf8a9fff8b9fcc8abg13/cccfdfeeaabfcecfdfffffffcc8fdffffff8ccafb8cc8a9ffd",
  "8a99dddb9aeefbfccccefcdccedddfbb9aefcaf9cc8af8cc8a9ffffff8ccdabffffffcfccedg12/8dc8a9d",
  "cceedffffbf8ff8ff8fc8addfdced9fddbdffdbbf9fc8fdcff8addfdbfdeffced9fc8bdffc8ad8fc8ad8fc",
  "dbfffffffffddfdbffaff8fcffd8fc9af8fc9affdd9b9fcc8fffcc8a9ffd8affdddb9fec8bffeebabfdc8a",
  "9fddbb9fcfeadfcc8a9fcf8a9fec8a9fdfdabfffffffefeeffeeaabfccaf9ffeaabffffffddddfd8cc8fb8",
  "dcfa9ffffff9dddb9afebbfafeaabcdc8a9dfdbf9ecfced9fc8f98cc8a98ce8f9g12/cdccfdaeeaabfcc9f",
  "f8de8a98cc8adbffbbbccccffcccced8ff8a9bfffbbffffff8fc8a9ffffffdfdbf9acfcafffffff8cdfa98",
  "cc8a98ccdabffffffccccedfefabb8ccaf98dc8f98fc8af9fdfb98effff8ecfa98fdff99fdfbbffcfbf8ec",
  "fa9dfcfa9dfdfbfaeffafdecfed9fdfb9fecff98ecfabffffffcecfedafefab8fcff98fcfb98ecfadg120/"]

/-- Packed bitset 45 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask45 : Nat := sunMask% [
  "g14/eg29/eg17/efeg11/effeeg11/efeffffffffeeg15/dfffffddffffddg23/dfffffdfffffdg52/ddg1",
  "6/ddfffffcg10/cfffefddg28/ecg17/dg41/eg12/efffffefefeg45/eg14/eg35/effefddg16/efffffdd",
  "g22/dfffffedffffffefffffffffcfefffffeg21/cdefffffffffedg137/defefefffeffdg11/dffeffdg2",
  "9/dffag15/efffffffffedeg22/effffcdffeg17/bfffffbffdfffffdg22/dfffag23/bfccg10/eeffafff",
  "ffffffefffffefefffffeg11/bfffffffffefag15/efefffffffffefafffefeg11/eg23/ag121/dfffffdf",
  "ffffdeffefffffeg41/efffffffddffeg17/efffffffdg258/dfffffdffffeeefeg32/dg22/edefeg17/ef",
  "ffffffeeeg10/dfffffdg12/efffeg24/defffddg23/dg18/efffffffffcdefffffffffcg132/effffffff",
  "eg20/dg11/dfffffcg20/eg26/cg11/cg10/dfeffffcffffffffbfddffffffffbfecfffffdeffffdffbfee",
  "ffffffeg16/effbfffffffffeg21/dcg26/eg31/efffffffeg41/eg141/dfefffcfefefffffffdg15/efff",
  "efefdfffffeg17/cg19/eg154/effffeeefffeg17/eeffffffefffffffffeeg18/eg17/efffffffffefeg1",
  "35/"]

/-- Packed bitset 46 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask46 : Nat := sunMask% [
  "g14/eg47/efeg11/efffeg11/efeffffffffeeg15/dfffffddffffddg88/dg145/efffffefeg47/eg14/eg",
  "102/eg17/eg173/efefefffeg53/ag15/efffffffffefeg22/effffcdffeg55/dfffeg25/ccg10/efffeg2",
  "47/dfffffdeffefffffeg41/efffffffddg28/dg258/dfffffdffffeeffeg55/edeg40/dg77/dg29/deg26",
  "8/eg22/eg18/effffffeg16/eg12/eg49/eg39/eg183/dfffffffffefffffffdg23/dg23/dg174/efffffe",
  "efffeg17/eg37/eg17/efffffffffefeg135/"]

/-- Packed bitset 47 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask47 : Nat := sunMask% [
  "g14/eg47/efeg11/efffeg11/efeffffffffeg16/dfffffddg29/dg64/ddg144/efffffefeg47/eg14/eg3",
  "5/effeg63/efffffffffefefffffeg21/eg151/efefefffeg69/efffffffffeg29/efffeg17/bg37/dfffa",
  "g23/bfccg10/eeffafffffffffefffffefeg45/efefffffffffefafffeg13/eg23/ag121/dfffffdffffff",
  "effefffffeg41/efffffffddg20/efffffffdg258/dfffffdffffefefeg55/edeg40/dg77/dg18/eg10/dg",
  "143/effffffffeg20/dg38/eg26/cg11/cg10/dfeffffeg22/eeg24/eg16/eg12/eg21/deg26/eg223/dff",
  "fffffffefffffffdg23/dg23/cg407/"]

/-- Packed bitset 48 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask48 : Nat := sunMask% [
  "g44/eg17/efeg11/efffeg11/eg10/eeg64/dg52/dg39/efddg28/eg81/efeg45/eg14/eg38/eg49/dffff",
  "fefffffffefffffffffcfefffffeg21/cdefffffffffeg141/efeffffffdg76/edg28/efffeg32/dg22/df",
  "ffeg25/ccg10/efffeg254/effefffffeg41/efffffffddffeg25/dg269/efffeg55/edefeg61/eg25/eg2",
  "8/dg28/cfefffffffffcg258/eg30/eg17/eg16/eg12/eg21/dg67/eg41/eg159/dg23/dg23/dg180/efff",
  "feg35/eeg18/eg17/efffffffffefeg135/"]

/-- Packed bitset 49 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask49 : Nat := sunMask% [
  "g14/eg29/eg17/efeg15/eg11/eg10/eg59/dg58/dg41/dg29/eg79/efeg47/eg14/eg38/eg19/efffffdd",
  "g22/dfffffedffffffefffffffffcfefffffeg21/cdg10/eg143/effffffdg17/dg29/dg28/edg28/efffe",
  "g17/bg37/dg27/bfccg10/efffag35/bg11/bg71/bg134/effefffffeg41/efffffffddg28/dg269/efffe",
  "g86/eg59/dg29/dg29/dg152/eg38/dg47/cg29/effffffffbg13/eg15/bfffffffffeg16/effbffffffff",
  "feg21/dg269/dg23/dg23/dg407/"]

/-- Packed bitset 50 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask50 : Nat := sunMask% [
  "g12/efeeffffdfb9bffdg16/effdfffbbbaffcafffeaabffffff9ef9affeedfbfffffffeefedbffbbbffff",
  "ff9fc8fbbfd9bddfdfff9ddffbfeeffbffd9f9dffdfffef9fffcf9fdfdcffddfdbf9ffffffffeffbffffff",
  "feebfbfeeg33/bfefff9ff9fbbff9fbfffabbcff9b99ffdf9ffffbfaff9b9fffff9fffbbbeffffdfffab9f",
  "ffffffffdfdg18/bffbfbg15/9fdfffdffbcedffbfeeefbfffbffffdffaefebfacfcg12/bfffffffffefaf",
  "ffffffaffcffecfdg11/cefffffbfffffffadfeefecedffddddffffefffffffffcfddfdddfffdg18/dffff",
  "decfcffffceffffffffceccfdddeg10/dfcfdg13/dddfdeccffdg120/bffff9bdf9fbffeeabaff9efbdfdb",
  "9ffffffadf8e9fdfffbfffffffffcadg12/edfff9g15/cfdg12/aff8adg11/bffffffafffabg12/8effbfe",
  "cffeg12/9bfffffffffafffffff9effa99fffabg16/bbffffff9dffa9eeffbdfddff9ffeffbfeefabfffff",
  "ffdffbffeg11/dcfadg14/cfe9fffffffccfa9ffeffbfffffffcffedg14/efafffefbfffffffffefffefeg",
  "15/effeg10/eg47/eeg14/effeffefefff9df9ff9ff9fbbffffbfffbff9ffdfffefbg14/dffbffeeffefff",
  "ffebg25/effefbffffbffffff8df9fbfcg244/dddbfffddfffefefaffffbbfffffbfdefebffefaafffffff",
  "dfdbffecffag13/cccfag14/cfffffffbbfffffffffcaaffddbbffdfdg29/dfffffffffddfffffdg22/dff",
  "fffffdg11/dg16/ddg131/bfbfedg11/dbb9ffffbbfffbbffdfffbffffffffdfbffdfeadfffaf9fffffffc",
  "daag14/cfefdfffffbg13/cfbfdffffff9fcbfbefeeffffd9ffbg11/effcffffffffdffbf9affcffffdeg1",
  "4/affffbffffffffecfdg12/afeafbffcffdffffff9ffdffaffaafdfddfdbfffbdfffbbffffaffffffafff",
  "ffffeffefffffefdffffffcfdcadcffdg11/dfdbg11/9ff9bfafd9bfffdffdffcdffffeafbffd9g11/8g13",
  "/9ffdff9fffffdfffaf9ffffffffccfdfffffbfffffffffefffffbg10/ebfbffffffddddfd9fcffbafefeb",
  "ffffff9dfdfdbffbffaffaebfdcfe9dfdbf9ecfcedg12/8ceff9g13/dfffdfffbffffffff8deaedg18/eee",
  "effcffdg32/ecfcg14/ddddffcdedfffffffffdecfdg12/edccfdefddg242/"]

/-- Packed bitset 51 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask51 : Nat := sunMask% [
  "g23/9g29/bg11/bg17/bg11/dg24/dfffffddg16/dg12/dfffdg228/eeg47/eg34/eeg22/eg43/efffffff",
  "ffefefffffeg33/eg130/bfffffbffffffefffeffffffbg11/bg16/ag18/bg47/bg24/ceffbg18/9g22/ab",
  "ffffeg35/bffffff9ffeffbg50/efefffffffffefabg16/edg22/bg121/dfffffdg24/eg32/eg29/eg266/",
  "dfffffdg23/efffffeg16/eeffeg13/efefeg38/dg251/eg29/dg20/edg16/eg18/dg19/cfffdffffffdfe",
  "g45/eg37/eg61/bg41/ag51/eg50/dfffffbg60/dfeffbg12/dffffdg10/ebffffffdffff9effffdg12/ef",
  "fffbg17/dg384/"]

/-- Packed bitset 52 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask52 : Nat := sunMask% [
  "g24/bg27/bbbfffbfffffbbffffffbg40/bbfffffdffffffdg16/dffffffefffffdfffdffffffdg13/eg10",
  "/efffffeg34/bfeg160/eg144/efffffffffeeefffffeg33/eeg129/bbffffbg12/bfffbbg11/bg83/bg25",
  "/efffffcg15/9bfffffffffaffffffffefffbffffabg28/ebffffbdfdfffffffffbg13/dffbg33/efedfff",
  "ffffeeffbg13/cffedg20/efbg93/eg15/eg11/9dffff9ffffbg12/9g23/dg15/eg26/effeg18/bfcg659/",
  "dffeffffffdfffffffeg17/cg23/cfffdg48/dffffdbg37/effdg12/efefffffeffdg28/bdffffbg60/dg1",
  "6/bg60/bg11/bg47/bffffffddfffd9ffffbg12/9g16/bffffffdffff9ecffeg13/affffbg13/dfffdg384",
  "/"]

/-- Packed bitset 53 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask53 : Nat := sunMask% [
  "g12/eg10/9g20/effffffffbefffefffefebg25/eeffdg31/dg16/dg16/dfdfffdfffffdg84/cfffbfdfff",
  "fbffffbg12/bffffbbeg10/bg61/eefffffffeg14/eg30/efeg47/efeeg22/cffffdddfffdg18/dfffffed",
  "g16/cfeffdffeg33/edfffdg138/effffffdfff9g17/bg10/ag14/dfff9g17/dg16/ag19/efffeg13/deff",
  "bg18/9g58/efeeffbfffffffffefffffffeg27/efag15/efefffffffffeff9ffeffbg11/dg14/efffffffb",
  "g127/dg17/dg30/effefffffeg26/eg280/efffeg13/dg41/dg37/efeg50/dg29/dg173/eg15/dg31/dffe",
  "g36/dg19/cfffdffffffdfeg27/eg16/bg38/eg17/eg255/dg17/dffffdg11/bfffff9dffff9g18/dffff9",
  "g17/dg384/"]

/-- Packed bitset 54 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask54 : Nat := sunMask% [
  "g12/efffffffdfb9g28/bfefffafffefabg25/eeffdg14/cfffffffbffffffffddg15/dg12/dfffdfddffd",
  "dffffdg83/bdfffb9dffff9ffffbffffffdfffff9ffffbbefffffffffbbg61/dffffffffeg14/efffffdg7",
  "4/effceg21/dfdffdddfffdg18/dfffffedg16/cfcffffdeg10/dfffdg18/ecfffdg131/bffffabg11/bg1",
  "1/bfffffbg10/ag18/bg30/efffag19/efffeg14/effbg18/9g23/9ffffeg29/efeeffbdg11/bfeffabfff",
  "ffffdg20/ag15/cfebfffffffdcff9g13/cfffdg20/efbg127/dg17/dg23/dfffffeeffefffffeg26/eg16",
  "/effffffcg256/efffffffffbg11/bg13/dg23/dg39/ag50/ddg28/dg36/dg149/dffdg26/dffffdffeg14",
  "/ddg20/dg19/cfffdffffffdfdffbffffffffdg27/dffff9ffffffffdg29/effdg14/efffffeffdg246/df",
  "fffbeg11/dffffdg11/bfddfe9dfdff9edg16/cfeff9g13/dfffdg384/"]

/-- Packed bitset 55 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask55 : Nat := sunMask% [
  "g20/dfffffdg17/effffffffbfffffdffdfeffecg23/effdfffffbffcg33/dg10/dg11/dfdfffdfdfffdff",
  "fffffdfffffdg34/dg39/afdffff9g10/b9fffffbffffb9effffdffffebffffag30/bg34/eg14/eg29/eff",
  "effeefeffffffffeg17/eeg15/efffeg19/cfffffdddffdg13/dffffdffffdedfffffddfffffffffcdcffd",
  "dfcg11/dfffffefffcfcfffffffffeg143/effffffdfff9g13/dfffbg11/dfdffebffffag29/ebeg47/deg",
  "16/ddffb9g13/cefffcfefffdfeg16/eefbfcg11/efffag21/dfffffdfffffffbg11/bg30/9fffffbg11/d",
  "g22/bdg133/effefffffeg25/ddfffffcfffffeffeffdffffddg23/eg173/eg29/effeffeefeffffffbfee",
  "g33/eg17/eeffeg13/dg17/dfdg16/cdfefdfdg22/effffefefffffffffdg35/dg12/dg28/ddffffdg13/d",
  "g21/dg138/effffffdg20/dfffffffddffdfdfffdfcg12/eg17/effdfeeg37/efffdfafdfdffffeffffeg1",
  "5/bbfffffffedfefffefaffffffffedfafffffffffcg21/dfffeg105/eg159/dffffdg11/bffffffdffff9",
  "fffffdg12/dffffdg17/dfffffbg12/dffffdg360/"]

/-- Packed bitset 56 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask56 : Nat := sunMask% [
  "g20/dfffffdg17/eg17/dfeg27/eg11/cg64/dg52/dg39/eg31/efffffffffeg71/eg47/eg14/eg38/eg19",
  "/cfffffddg22/dfffffedffffffdfffffffffcfcfffffeg11/dfffffffffcfdfffffffffeg143/effffffd",
  "g76/eg66/dg68/eg254/effefffffeg32/cffffffffefffffffddg298/eeffeg85/efeg87/ddffffdg13/d",
  "g21/dg265/dfbg29/bfffffffffdg16/effbfffffffffcg21/dg109/eg183/dg23/dg407/"]

/-- Packed bitset 57 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask57 : Nat := sunMask% [
  "g20/dg32/bfffffdffdfeg36/bffdg56/dfdfffdfffffdg48/dg39/affffff9g10/bffffffbffffb9effff",
  "dffffebg35/bg34/eg14/eg32/eg49/efffeg19/cffffffdfffdg18/dfffffedffffffdfffffffffcfdffd",
  "dg23/cfdfffffffffeg143/effffffdfff9g13/dfffbg11/dg41/beg47/dg22/dg18/dfffffdg23/dg51/b",
  "g11/bg30/9fffffbg34/bdg133/effefffffeg32/effffffffefffffffdg299/efffeg33/dg23/dg27/eg4",
  "7/dg12/dg70/dg138/effffffdg20/dffffffffdffdfdfffdg80/dfbffffffffeg20/bbffffffffdg16/ef",
  "fbg31/dg274/dg18/dffff9fffffdg12/dffffdg402/"]

/-- Packed bitset 58 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask58 : Nat := sunMask% [
  "g20/dfffffdg37/eg39/dg58/dfffffdg52/dg39/ag17/bg11/bg11/efffffag65/eg14/eg29/effeg53/e",
  "g19/cffffffdg17/dffffdfffffedfffffdg10/cfdg27/cfdg153/effffffdg17/dg20/eg37/eg66/dg323",
  "/effefffffeg32/dffffffffefffffffdg198/eg29/effeffeffeffffffffeg52/eeffeg50/effeg31/eg6",
  "0/dg28/dfffffdg35/dg138/effffffdg29/dffffdfffffcg80/bfffdffffeg29/effffffffbffffffffed",
  "g33/dg293/dg23/dg407/"]

/-- Packed bitset 59 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask59 : Nat := sunMask% [
  "g20/dg38/dffffeg36/bffdg33/dg24/dfffffdg52/dg39/bg17/bdfffffbffffb9fffffdffffebg35/bg3",
  "4/eg14/eg29/eg76/dffffffdg17/dffffdfffffedfffffdg10/cfdg27/cfdg160/dg17/dfffbg13/dffeb",
  "g36/eg66/dfffdg48/dg270/eg41/dfffffeffefffffffdg198/eg29/effeg14/eg52/efffeg13/dg17/df",
  "dg21/dfdg27/eg47/dg12/dg28/dg180/effffffdg20/dfffffffddffdfdfffdfdg74/efffffbffffffffe",
  "g29/effeg14/eg328/dffff9fffffdg12/dffffdg23/bg378/"]

/-- Packed bitset 60 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask60 : Nat := sunMask% [
  "g17/bffdg20/dffdfffffffbfffffaffedfabg25/efffdg14/dfefffffbdfffffffdg21/dg11/dfdfffddd",
  "fffdg25/dg10/ddfffdg30/cg10/bdfffbffffff9ffffffcffffdffffe9dfffb9efffedffffabg61/cffff",
  "ffffeg14/eg11/dfffffdg11/cg29/dg20/effcg10/eddfffffffffdffffffdfffdffffffcffffdffffffd",
  "fffffedg16/cfdfffffffefffffffcdg18/dfefedfffdg137/bg11/bg17/bfffffbefffafffffabg11/bg1",
  "2/eg21/afefffeg17/bg13/dfffbg17/b9g64/bg247/dg41/ddffffeeffeffcffeg25/eeg23/dg11/ddg41",
  "/dffffdg18/dffffdg11/dg18/dg40/eg23/eg21/bfeg32/efeeg10/dfdfffefffafdfffbfffffffdfffbg",
  "13/dfdg21/dfdg15/cg19/dfafffffbg44/dg47/dg23/dg131/efffffeffffffdg20/dfffffffddffdfdff",
  "fdfdg12/dg16/cfffdg19/cfffdffffffcfdfffffffefffffbg13/dg11/dfffffffffafffdfag17/ag283/",
  "dg18/dfff9g17/bdffff9fdfffdg12/dffff9g12/dffffdg384/"]

/-- Packed bitset 61 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask61 : Nat := sunMask% [
  "g20/dg37/effeffeg45/dg16/dg33/dfdfffdfdfffdg25/dg58/dfffbg18/dfffff9ffffb9efffedffffeb",
  "g61/effffffffeg14/eg29/eg50/effeg11/ddfffffffffdffffffdg22/dfffffedg16/cfdg39/edfffdg1",
  "67/bg10/ag18/bg34/ag37/dfffbg18/9g64/bg247/dg48/effeffeffeg206/eg80/efeg13/dfffefffeg1",
  "3/dg17/dfdg21/dfdg35/dfeg50/dg203/efffffeffffffdg20/dfffffffddffdfdfffdfdg12/dg40/cfff",
  "dffffffcfdg13/bg25/dg13/dg19/bg283/dg41/dffff9fffffdg12/dffffdg402/"]

/-- Packed bitset 62 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask62 : Nat := sunMask% [
  "g20/dg20/dffdfffffffbfffffag32/efffdg14/dfffffffbffffffffdg33/dfdfffdfdfffdg37/dfffdg4",
  "1/bffffbffffff9g11/dffffe9ffffb9g10/eg62/dffffffffeg26/dfffffdg11/dg50/effcg12/dg16/df",
  "ffdg25/dg18/dg16/dg18/dffffdfffdg137/bg11/bg17/bg10/afffffabg11/bg34/ag41/bg17/b9g64/b",
  "g290/dffffffffeffdffeg26/eg203/eg56/effeg20/afffffbg11/bg77/afffffbg44/dg47/dg161/efff",
  "fffdg20/dfffffffddffdfffffffdg12/dg20/dg19/cfffdg16/efffffbg41/ag17/ag306/bg17/bfffffb",
  "g23/bg402/"]

/-- Packed bitset 63 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask63 : Nat := sunMask% [
  "g17/bffdg23/dg13/eg51/dg16/dg33/dfdfffdfdfffdg88/bg18/dffffebffffb9ffffedfffffbg61/eff",
  "ffffffeg44/eg53/eg11/dg17/dg29/dg18/dg35/dffffdg141/bg29/bg10/affffffbg46/afffffeg54/d",
  "g601/eg23/eg32/eg57/dg23/dg35/dg52/dg203/efffffeffffffdg20/dfffffffddffdfdfffdfdg12/dg",
  "40/cfffdg16/efffffbg390/9fffffdg17/dg402/"]

/-- Packed bitset 64 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask64 : Nat := sunMask% [
  "g17/bffdg20/dffdg13/eg51/dffffffffdfffffffdg33/dfdfffffdfffdg83/bffffbg18/dffffeffffff",
  "9g73/dffffffffeg26/dfffffdg11/dg50/effcg12/dg16/dg15/dg13/dg18/dfffffffeg27/dfeg144/bg",
  "35/bg10/abg107/dg433/ddg46/dg18/dg35/dg64/eg23/eg32/eg15/dfffffffbg17/bg15/dg23/dg35/d",
  "fbg50/dg71/dg144/dg20/dfffffffddffdfffffffdg12/dg40/cfffdg16/efffffbg41/ag17/ag330/bg2",
  "3/bg402/"]

/-- Packed bitset 65 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask65 : Nat := sunMask% [
  "f64c44777ff766fe665f5f75dffddff7ff55f77dfdff5cf5f75d5d464e4fff4fc4ffffff47fcg14/56cf54",
  "g12/4f4cf4664c54801f447511f5f632263f37371f1115fffffff060f4f454f511191dffffffff0fa6ffff",
  "fff100f4g12/119515g12/0f0045272236g120/80f844755dff2e3a6e1f1f1511199df2fa140028f4f19df",
  "539191g19/0148f4g12/088816g12/8ff88c2408f48888c8f111ffbf32a21f1199111f95ffffff88a8ffff",
  "ffff111f9b210292f10f8fffffff0100f8g12/008694g12/afafaa240f90c000403333f3663a2affffff15",
  "1911g13/cdcfdffffff113313ffff8cffffff0f08f0g12/108210g12/8f0020260410aa2aea3bbbfb2e32a",
  "aff33bb3b33bbffffff3a22fafa3efbbb3bfb2b2aaeff2faag24/2aaabag12/2f32aa6f22fef220f0fffff",
  "ff632f2ff11f1f11ff1f2faf0fffffff015f91f99f9018ff2f10ff9fffffff110f8g12/64f4f4g12/1f51f",
  "12400f48588503399f166ba22ffdd55919911fffa101fb9f1f09cf111df19818a03f18f80ffffff8988f8g",
  "12/009890g18/2488108f62c07d77f7febafa1f331f113311fafa981537f3f837f3113bf9446646f9af88g",
  "24/00aa14g12/4f66f4373391805f403159f1f7f733ffffff11f131f3f3134464f6f1f5f1115919226223f",
  "54fcfffffff454ef4g12/a2e232g12/0f42f2f44210808f5f3f9fff677f7f1f1f1f591f1ff2ff1f006ffff",
  "21fff33bf3ff44f5ff10f9fffffff038g33/4f0f3f2c4f9ff3226633b3f337f37f3f33773f3f73f2f27222",
  "66faffffff33fb7bf22662g12/2322f2g12/32a27ag12/2f26622623728fa8cfbfbfffafbaaf9fb99f9ff9",
  "9fffff9fffacfffffcff9fb99ffffecfffbf8fffffff8fa8g14/cfecg14/8fe88fafa89ff33f7ff111fff7",
  "733fff33bffffffff3f39fff33fff115fff3191ff9db9ff99fdffffffff531g15/1911g15/117ff5511f91",
  "11513f11f13733331f1111g13/5f3f1f11ff1f1199d1133f3f99f99ffffff1131f1g12/33911g13/3f3b33",
  "b51111e6e6ee7577fd6f76fe5f57dd5557ddf7ffdddf66fcffffff55dfdd4446eff55fdfffffff55c6fcg1",
  "2/4ce6dcg12/5f57dd6476dcffffffff19f12f722b1f19111f1911fff2184ff4f4ff14ff1f391f0f22f2ff",
  "0f80ffffff0ff0g14/0f8010g14/0200ff465cfffffff111f1ff3337ff1171ff1139f7f333f339f1f135ff",
  "f159f9f777f7f11fb1fffffff555f5g13/19131g19/511718898f8b999f9aebeea9f999999999ffafad888",
  "a8f8f89cf99b9999889a8af98f88ffffffcdccfcg12/88a898g14/aaaaac989fc402403f11f1aebafadf11",
  "1117f111f7f2100620f0f41ff11759f9040f22f50f80ffffff0f04f0g12/15d119g12/1f1311ffffff8aaa",
  "ca7313f12632fa1f1f11131f1ff2f2f20222f2f296f1131bf98f8a8af39f91ffffff4306f0g12/56f654g1",
  "2/0f0208ffffffa62f66g12/3f3f37377f37ffff36666ff6f63ff777ff7f262fa7f76fe6ffffff276ff6g1",
  "2/aeafbeg12/2f2f262e2f368108693111f927322a9f11f9919119fbf27b0120f9f336fb111d1f01020bg1",
  "2/1911f9g12/119119g12/2f0808ffffff"]

/-- Packed bitset 66 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask66 : Nat := sunMask% [
  "f64c44777ff7667e665f5f75dffddff7ff55f77df5ff5cf5f75d5d464e4ff74fc4ffffff47fcg14/56cf54",
  "g12/4f4cf4664c54801f443111f5f632263f33371f1115fffffff020f4f454f511191dffffffff0fa6ffff",
  "fff100f4g12/119115g12/0f0005272236g120/80f844755dff263a261f1f15111915f2fa140028f4f11df",
  "531191g19/0108f4g12/008816g12/8ff88c2408f48888c8f111ff3f32a21f1191111f91ffffff88a8ffff",
  "ffff111f9b210292f10f8fffffff0100f0g12/008294g12/afafaa240f908000403333f3263222ffffff11",
  "1111g13/cdcfdffffff113313ffff8cffffff0f00f0g12/108210g12/0f0020260010aa22ea3b33fb2e32a",
  "aff33bb3b33bbffffff3a22fafa36fb3b3bfb2b22aaff2faag24/2aa2bag12/2f32aa2f22fef220f0fffff",
  "ff632f2ff11f1f11ff1f2f2f0fffffff015f11f19f9010ff2f10ff1fffffff110f0g12/64f4f4g12/1f11f",
  "12400f48188503399f126ba22ffdd55119911fffa101fb9f1f09cf1119f19018a03f18f80ffffff8988f8g",
  "12/009810g18/2488108f22407577f7febafa1f331f113311fafa981133f3f037f3113bf9446646f9af88g",
  "24/00a214g12/4f66f4373311805f403151f1f77333ffffff11f131f3f3134464f6f1f5f1115919226223f",
  "54fcfffffff4546f4g12/22e232g12/0f42f2f44210800f5f3f1fff677f7f1f1f1f111f1ff2ff1f002ffff",
  "21fff333f3ff44f5ff10f9fffffff030g33/0f0f3f240f1ff322623333f337f37f3f33733f3f73f2f27222",
  "22f2ffffff33fb7bf22262g12/2322f2g12/32a272g12/2f22622623728fa8cfbfbfffafbaaf9fb99f9fb9",
  "9ffffb9fffa8fffffcff9fb99ffffecfffbf8fffffff8fa8g14/cfecg14/8fa88fafa89ff33f7ff111fff7",
  "333fff333ffffffff3f31fff33fff115fff3191ff99b9ff99f9ffffffff131g15/1911g15/113ff5111f91",
  "11513f11f13733331f1111g13/1f3f1f11ff1f119191133f3f99f99ffffff1131f1g12/33911g13/3f3333",
  "351111e666ee7577fd6f76fe5f57dd5557ddf7f7dd5f66fcffffff555fdd4446eff55fdfffffff5546fcg1",
  "2/44e6dcg12/5f57dd6476dcffffffff11f12f32231f11111f1111fff2104ff4f4ff14ff1f391f0f22f2ff",
  "0f80ffffff0ff0g14/0f8010g14/0200ff4654fffffff111f1f73333ff1131ff1131f3f333f331f1f135ff",
  "f119f9f777f7f11fb1fffffff555f5g13/19131g19/511318898f8b999f9aebaaa9f999999999ffafa9888",
  "a8f8f89cf99b9999889a8af98f88ffffffcdccfcg12/88a898g14/aaaaac989f8402403f11f1aebafa1f11",
  "1117f111f7f2100620f0f41ff11719f9040f22f50f80ffffff0f00f0g12/159111g12/1f1311ffffff8aaa",
  "ca3313f12632f21f1f11131f1ff2f2f20222f2f216f1131bf98f8a8af31f91ffffff0302f0g12/56f654g1",
  "2/0f0200ffffffa62f66g12/3f3f37373f37ffff36666ff6f63ff777ff7f262f27f76fe6ffffff272ff6g1",
  "2/aeafbeg12/2f2f26262f368100693111f927322a1f11f9111119f3f23b0120f9f336fb11191f01020bg1",
  "2/1111f9g12/119119g12/2f0008ffffff"]

/-- Packed bitset 67 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask67 : Nat := sunMask% [
  "g12/eefeg11/dg11/dfdffdffdffddfdffdfffffefefffffffcg17/deeffdg12/cfdcfdefcfffdfdfeffdd",
  "ffffeffafffffff9ffdfffffffffdedfdfcdffd9dfdbdffffffffefaffffffffdfffdg12/9ffdbdg12/dfd",
  "dfdbfeg126/aeffdddfffffaeg10/9bffffffffceaffffdffffffbbg22/ag16/e8bg16/8afffffffcdcceg",
  "19/dffffdffffffdcecffffffffdddfffeddefffdcfefffffffcfcefdg15/efdg12/efffefecfffdcdccf9",
  "bffffbeffeabffffffddfdfdg13/ddffdg24/cfcef9g12/9fefb9g18/afcffdefeaebbffbfbaffaabfffff",
  "fbffbbbffffffbffafbffffffbffbfbg36/afeabbg12/efffafffffffffeff9fffffffefffbg13/eg12/df",
  "f9bfdff9bfdffffdcff9fffffffddff9g12/ecfffdg12/dffff9eecffd9dcefdbffffbfefeabfffffffdfd",
  "b9ffffff9ffdfffcfffdffffffbfdeaffdcfe9ffffff9dcff9g12/9cfeb9g19/ccffdafebeffffffffefef",
  "fffffffbffbbfffffffbffffffeg18/efag25/afeabg13/effeffffffff8dffffbff9fbfffffbffffff9df",
  "9fbfffbg14/ddfdffaefbeffdffeg25/aefbfbg12/cffbfbfcg133/bfbbg20/affafeefbfffffffffbfbfe",
  "g16/bffbfbg12/bffbg20/aeefffeff8efffffffeg14/bbfffffbffffeffffffffdff9fffffeeg13/cg17/",
  "cffcg14/cff8ag50/ddfffffddffffdg36/dg16/dfffffffff9dd9fdg45/bbfbffbfffddfb9ffffffbffff",
  "bg12/bfffbg21/dffdffeeeg24/dffffffffeefffffffffddffdfddeeffdg11/dceg15/ceefdg14/dffdfc",
  "fffdffffffffd9fbfffafbfffffffffbg11/cfdfffffffff9fffffaffffdffbfffffffffag17/cfdg15/af",
  "bffdffdg15/bbg10/bbdfffbbffffbfffdfffffdd9fdfffffffdfffdfffffffddffdg13/dfbfdg20/dffff",
  "ddefffdd9fffffefbfffffffdf9fffffaffffebfbfdfffbffd9fbfffafffdfffbfffffffdceg16/eafbg15",
  "/bfbfdffffcdceedbffdfbaefafbffffff9ff9fffffbbfaeeafbfcdff99fd9f9acdfag13/8fcff9g12/9df",
  "bb9g12/dfdbb9ffffffefeeffffdfffeeg10/dg11/eeeeg14/efdeffffdffdffffffcfcefdg12/dffefdg1",
  "4/dffdg126/8de8e9bff9fbaffafbffffff9ffdbbfffaff8defffffffff9dfdbfadfaag13/9dfbf9g12/9f",
  "f9b9g15/9b9ffffff"]

/-- Packed bitset 68 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask68 : Nat := sunMask% [
  "g53/dg54/dg11/dffffffdfffffeg10/9g12/dfffdfcffff9ffffdg60/bg129/effdffffffffeg11/bffff",
  "ffffcg14/bg59/efffffffeg36/eg34/eg41/eeg124/efffebbffffbffffbbffffffbfffbbg11/bg198/bd",
  "ffffbffffbfeffabfffffffdffb9g13/cfffdg13/dffedg11/bg12/dcfffdg19/cfffdefffeg103/eg11/8",
  "dffffbffffbfffffbffffff9g23/dffffffeffeffdffeg26/eg16/cffffbfcg407/dg200/eg24/dg28/eg3",
  "2/eg23/efffdg11/bfffffbg23/dg53/dg17/bfffffdg28/bdffffbg30/dg29/dg71/bfffffbg11/bg47/b",
  "ffffffcdffedbffffbaffffbffffff9g16/bfcfff99ffff9eeffeg13/affffbg12/ddfffdg12/dg11/eg11",
  "/eeg40/eg10/dg24/dffffdg144/9dffffbfffffag11/bg12/dg10/9g41/dg29/"]

/-- Packed bitset 69 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask69 : Nat := sunMask% [
  "g124/effffffffeffafffffffbg18/eg50/bg160/beg10/bbg22/bbg58/bag79/eg35/efffffeeg20/ag77",
  "/bbg24/efffefbffbg14/bffbbbg11/bffffffbffbfbg40/bbg144/bfffffbffffffeg15/bg13/eg10/bg1",
  "0/bg25/eg28/afffeg59/ag43/eg11/afffffbg17/bffffbg24/beffefffffeg30/bg12/effffbfeg157/b",
  "g17/bfbfeg21/bg36/eeg244/bffbg47/bbfbfffffffffbbffffffbffffbg133/eg23/eg13/bfffffbg11/",
  "bg23/bg13/bg70/bg10/bbffffbbg16/bg188/efffefbffffffefbffffffffbffbfffffbbg13/bffffbaff",
  "fag13/effffbg16/bbg15/bbbffffffeg12/eg40/eg17/eg167/efffffbffbg14/bffffffffbg20/eg17/b",
  "g47/"]

/-- Packed bitset 70 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask70 : Nat := sunMask% [
  "g27/dg11/dfdffdg17/efeg26/eeffdg15/effffefffffdffffddffffeffbg10/dfffffffffdedfdfcdffd",
  "fdfffdg19/dfffdg15/dfdg14/ddfdbfeg126/afffdfffffffbeg10/dfffffffffdfeg11/bbg22/ag17/cg",
  "17/8efffffffedccg25/dfffffffdecg14/edg16/efceg17/efdg18/ecfffdg120/effffbbffbfbfffbbbf",
  "fffffbfffbbffffffbffefbfffffffffbfbg39/eg14/efffag12/bg11/bg32/dff9bffffffddg10/ddff9g",
  "13/cfffdg18/eefffdbdcffdbffffbfeffabg11/9g13/eg10/bfffafffffebg25/cfffdg19/deffdg120/a",
  "dffffbff9g17/dfffffbg20/eeffeffdffeg26/eg16/effbfffcg244/eff8ffffffffeg26/eg11/bg59/8e",
  "g50/ddfffffdg42/dg16/dg131/eeg34/eg10/ddg10/dg11/dceg15/ceefdg19/cg13/9fbg27/cg53/cfdg",
  "15/afffffffdg33/bg206/efeeffbffffbeg11/bffffffffbffefeefffefffbfffbfbefffeg13/efeffbg3",
  "3/bffffffffefeeffffdfffeeg40/efffffffdfffffffffefcefdg15/efdg14/dffdg246/"]

/-- Packed bitset 71 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask71 : Nat := sunMask% [
  "g39/dfdfffffdfffdfdg57/eg15/dfffffeffbfffffffbg12/dfffdfcfffdg42/bfffbdg147/afffdfffff",
  "ffaeg10/dbg22/bbg40/dbg16/8affffffffdfcg33/dfcg35/eg36/eg10/dg23/dfdg47/bg12/bffffdg18",
  "/bfffffefffffbffbfbg12/bfffbbffffffbffbfbfffffffffbfbg36/bfffbg17/ag127/bdffffbffffbff",
  "ffbg10/df9ffffffbffffffcfffdffffffbfffaffdffe9g24/bdffbdg24/affbg11/effffffffbfffbffff",
  "fffbg27/ag25/bg17/effeffffffffadffffbg17/bdfdfffffbg20/beffeffdffeg25/bg17/effbg161/bg",
  "17/bfbfeg21/bg36/eeg167/dg49/dg26/bdf9fdg45/bbfbffffffdffb9ffffffbffffbg12/bfffbg28/eg",
  "35/eg13/dg21/eg19/dg19/eg13/dfbfffag23/cfdfffffffffdg13/bfffffffffag17/dfdg15/ag24/bg1",
  "1/bffffbbffffbfffdfffffdfbfdfffffffdfffdg174/effeffbffffbeg11/bffffffffbffeffeg13/baff",
  "feg13/effffbg12/bg20/bffffffffeffeffffffffeeg22/effeg14/eg10/dffffffeffeg164/effeffbff",
  "bg14/bfffbffffbffag17/bfffbg13/bg17/bfffbg16/bbfffffff"]

/-- Packed bitset 72 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask72 : Nat := sunMask% [
  "fefffe7g58/7ffffffeg17/7ffff7g12/6ffff67fffffefffe67ffffffeffafffffff7ffff7g13/efff7g2",
  "9/7g12/3fffb7g12/efffefeffff6g126/7ffffffefbefffffff7bfbbfffffff6bfbffffffff7bfbbg38/b",
  "g16/effbaeg21/3g13/7fffffffffbfffffffffbfffbfffff7g13/bfbg17/7f7g16/eg23/afffffff7ffff",
  "7g24/7bffb3ffffafffffffbg17/3fffbbg16/af7fffffefffefbffbfbg12/bbfbbbffffff3ff3faffffff",
  "bffbfbg36/3bffbbg12/7fffaf6ffffefffbfag23/bg17/bg11/bfffffbg11/eg36/effffeeffffa3ffffb",
  "feffbffffffffbffbbffffff3ffffffefffb3fffbbfffffffbffbag24/bbffbbg23/eeffbe27ff7g14/bff",
  "3b3ffffff7ff7fffffff37fffff7fffefffffaag24/bffff7g12/6ffff7fffff3eafffa3ffffbfff7bffff",
  "fff3bf3bbfff3bbg18/7affabffffeg25/bbf7bbg12/6ff3fefefffeg153/3f37bf7ffffffff7bfbfbfaff",
  "ebg13/bf7f2g36/eefffag153/7g18/bffbffbffbg13/7g15/bffbg28/bg35/bfbfffffbfffbbffffffbff",
  "ffbbffffffbffffbg12/bg20/bbg46/7g35/7g17/7g17/7fffeg13/bfbfff3bg10/bbg10/7f7fff7fffffb",
  "bffffff3ffffb3fffffffff3g17/7f7g15/7f7g22/bg10/3bffff3bffbfbf7fff7fffbfbfbg21/7f7g15/7",
  "g25/bg120/efffe6bffbfbfffbffffffff3fffffffffb3effff6ffffff3ffbfb7fffa3g12/effff2g12/3f",
  "ffbbg12/7ffbb7ffffffeefffe7ff7fffef7g17/7f76ff7fefff7f7g17/7ffffffeff7f6g33/7g63/eg59/",
  "effffebfbff3ff3g14/bbf3bffff3fb2bfffbfff7ff7fffff7bffbbg12/bff7g14/3fffbg13/6ffbbeffff",
  "ff"]

/-- Packed bitset 73 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask73 : Nat := sunMask% [
  "g95/7g17/7ffffffefffeffffffffeffag26/eg50/bg13/efffefeg138/efbefffffff7ffbbfffffff7g15",
  "/bg55/effbaeg35/7g29/7g35/7g16/eg23/ag12/7g24/7fffb3g12/bg21/bbg18/7fffffefffefbffbg14",
  "/bffbbbffffff3ff7faffffffbg45/bbg144/efffff3ffffffeg15/bffffff3ffffffeffffbg16/ag29/bg",
  "23/eefffe37ff7g26/7ff7g14/7fffefffffaag42/6ffff7fffff7fefffb3fffffffffbfffffff3fffbbff",
  "ffbbg18/7effbbg34/bbg12/7ffffefeg159/bg19/effeg55/eeg157/7g18/bfffffbg35/bg28/bg37/bff",
  "fffbffffbffffffbffffbbffffffbg158/7fffeg140/bg10/3bffff3bffffff7fff7g194/efffefbffffff",
  "ffbffffffff3fffffffffbffffff6ffffffbfffff7fffa3g12/eg21/bbg12/7ffbb7ffffffeeffff7ff7ff",
  "fef7g20/7ff7fefffff7g24/eg38/7g128/efffff7ff7g23/7ff7ffffffff7ffffffff7g53/7g11/"]

/-- Packed bitset 74 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask74 : Nat := sunMask% [
  "fffffe7g65/eg22/7g12/7ffff77fffffefffef7fffffffffag77/bg17/efeg131/7ffffffefbefffffff7",
  "fffbfffffff7g11/7fffbg55/effbaeg21/bg13/7g29/7g52/eg61/7fffbbg12/bg41/7fffffefffffbffb",
  "g14/bffbfbffffff7ff7feffffffbg191/efffffbffffffeg15/bg13/effffbg46/bg23/efffff27ff7g26",
  "/7ff7ffffffff7fffff7fffefffffabg29/7g12/effff7fffff3fefffe3fffffffffbg11/bbffffbbg18/7",
  "effbbg34/bbg12/7ffffefeg159/bg19/effebg54/eefffag172/bfffffbg35/bg72/bffffbffffffbffff",
  "bbffffffbg38/bbg82/7g35/7fffeg140/bg10/3bffff3bg10/7g29/7g43/bg120/efffeeg18/7g16/6fff",
  "fff7fffff7fffeg13/eg35/7ffff7ffffffeefffe7ff7fffef7g20/7ff7feg30/eff7g35/7g248/"]

/-- Packed bitset 75 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask75 : Nat := sunMask% [
  "g95/7g17/6g11/77ffffffeffag12/7g13/eg46/3fffb7g23/6g135/beg11/bg22/bbg58/baeg35/7g29/7",
  "g33/7f7g16/eg23/bfffffff7g65/bfffbbg18/7g11/bffbfbg12/bfffbbffffff3ff3fbffffffbffbg38/",
  "3fffbbg18/eg130/bbfffffffffbg12/bffffffbffffffeffffbg15/bbg24/bfffbbg23/effffff7ff7g14",
  "/bff7bfffffff7ff7g24/ag43/eg17/3ffffffff7ffffffff3ff7bffff3bg20/effafffffeg25/bff7bg13",
  "/eff3g161/3f37ff7g11/bfffefffbg17/bg36/eefffbg153/7g89/bg35/bg11/bbg11/bfffffffbg17/bg",
  "68/7g53/7g21/eg15/bfff3bg11/bg10/7g19/3ffffb3fffffffffbg17/7f7g15/7f7g22/bg11/bfffffbf",
  "fffff7g204/bffffbg12/3fffffffffb3effff6ffffffbfffffffffa3g12/effffag33/bb7g12/7ff7fffe",
  "g22/6ff7feg30/effffeg33/7g137/3g14/bff7bffff3fb2g21/bbg12/bg17/3fffbg16/bbfffffff"]

/-- Packed bitset 76 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask76 : Nat := sunMask% [
  "fefffe7g65/eg17/7ffff7g17/77fffffffffef7fffffffffag73/3fffbg17/efeg138/effeg11/bg20/bf",
  "fbg38/bg19/baeg21/7g13/7g19/bfffffffff7g13/bg21/7g16/eg31/7g29/7bffbbg30/3fffbbg16/bf7",
  "g130/eg23/bg95/ebffffffeg11/bfffbffffffbffffffefffbbg41/bbfffbg23/effffff7ff7g26/7ff7f",
  "fffffff7fffff7fffefffffag43/eg12/affff3ffffffff7ffffffff3bf7bffff3bg19/7effafffffeg25/",
  "bbffbg16/3fffeg159/37bg10/7bfffffaffeg14/bg40/eefffbg172/bfffffbg35/bg64/bg12/bg11/bff",
  "fffffbg17/bg68/7g75/eg140/bg17/bg209/eeg18/7g10/7fffff6g12/7fffe7g12/eg40/7fffffffefff",
  "e7ffffffeg22/7ffffeg30/eg176/3g14/bbffbffff3fb3ffffffff7ff7fffffffffbbg12/bg17/3fffbg1",
  "6/bbfffffff"]

/-- Packed bitset 77 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask77 : Nat := sunMask% [
  "g13/effffffdffdg15/dfdffdcfdfffdffffffeg16/dg15/eeffdg14/eeffffeffdfddffffd9ffffebfag1",
  "0/dbdfffffffdf9fdfcdcfdfdfdfdg19/d8ag15/dbdbdg14/88fdffeag125/dfffdffffffffeg10/dg15/d",
  "fdfffdfdg21/dfcg15/cecg17/ceffdfdfffdccfdfddg11/ddfdfdfffdfffffffdecg10/dffffdg18/ceg1",
  "5/dfefdg14/efeffffffffd99f9ffbbffffbffbfffffffdfdfdg13/dddfdg26/99f9g13/dfbfdg15/dfdff",
  "bdfdffffffffbbfffebffbg10/bbfffffffffbffffbffbfffbfbffffafffefbbg25/ebabg21/eeffffeag2",
  "9/bg16/dbfdfffffbfdcff9fffffffd9af9g13/cfefdg15/bffffbafdg123/bg24/bfffffbfffbfffffbg1",
  "9/bg51/bffffddfffffd9g15/dfdbffffbbffdecg10/d9fffeffaffdcfeg26/eeabg15/eafffdeaffffbff",
  "fff9g16/dg11/deffffedg10/cfffffddg11/cg35/8ffffeeffffffbffffbg24/bffffeg12/bfbfefffbg1",
  "4/bbfbg15/bg21/eabffffa8ffffbfffffffeffffdg16/acfffffcfffff9g22/bg17/ecg16/eaffffb9g45",
  "/dddffffdg22/dg17/dfdg21/dfdfffd99fdff9dg41/bbffffffbfddfb9fffffffdbff9g14/b9bg22/dfdf",
  "feeg16/dffffdg12/eefdfffffffddffdfffffffddg11/cefdg13/ceefdg19/cfefdfffffffffdffffffef",
  "fffdfdffffbg10/cfdfffffffffdfffffffbffffa9fffffffffag17/cfdg15/aaffffefdfffffffdbfffff",
  "ffbfffdffdffffbfffffbfffbffdfdfffffddffdfffffffddffdfffffffdfffdg14/bg23/bg125/eeffffb",
  "fffffbffbg11/bfffbffffeeffffbffbfffffbffffeg15/aefbg33/bg10/eafbfffffffebffbg10/bfffff",
  "ffffaag19/bffffbbffffffffeeg15/efeg16/bbg130/eefffffbffffbg13/bbfffbffffaffffffeg12/bg",
  "15/bbg16/bfbg15/afbfffffff"]

/-- Packed bitset 78 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask78 : Nat := sunMask% [
  "g20/dffdg15/dfdffdg13/eg16/dg15/eeffdg14/eeffffeffdffdffffddffffeg15/dfffffffdf9fdfcdf",
  "fdfdfffdg20/cbg15/dfdfdg14/cbfdffebg125/dfffdffffffffeg26/dfffffdg25/cg16/ecg17/eeffff",
  "ffffdccffffdg12/dfffdg11/decg15/dg18/ceg15/dfeg16/efeg136/bfffffffbg11/bfffffffffbg11/",
  "bfbffffafffffbbg27/abg21/eg53/dbfdg19/ddbf9g39/bfdg241/dfffffff9g23/bg21/effeffdffeg26",
  "/efbg17/bfffdfbg155/bffffeg12/bfbfeg19/bfbg15/bg21/eebfffff8g17/dg17/cg11/bg59/ag51/dd",
  "fffffdg40/dfdg148/eeg16/dg17/eefdfffffffddffdfffffffdg12/ceg15/ceefdg19/cg13/dffffffef",
  "fffdfdg15/cg24/bbg27/cfdg15/aaffffffdg269/bfffbg13/bfffffbg23/bg33/bg368/"]

/-- Packed bitset 79 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask79 : Nat := sunMask% [
  "g39/dfdffdcfffffdg59/eg15/dfffffeffag10/dfdfffffffdfdfdfcfdfdg25/dg17/dfdbdg15/dfdg129",
  "/dfffdffffffffeg10/dg15/dfdfffdfdg23/eg15/dfdg17/ceffffffffdccg33/decg10/dffffdg18/ceg",
  "15/dg20/efffffffffddf9g11/bfffffffffdfdg44/dff9g17/dg33/bfffffffbg10/bbfffffffffbg11/b",
  "g10/eg31/bg21/efffffeag29/bg16/dbfffffffbffcff9ffffffffdaf9g13/dfffdg147/bg24/bg35/bg5",
  "6/dg23/dfdbffffbbg20/effafffffeg29/bg16/bg161/bffffeg12/bfffefffbg17/bg37/eeg167/dffff",
  "fdg40/dfdg27/dd9fdg45/bbffffffbfddfb9g11/bg15/dbg27/eeg21/dg12/eefdfffffffddg10/dg12/c",
  "efdg13/dfffdg19/eg13/dg29/cfdfffffffffdfffffffbfffffbfffffffffag17/dfdg15/ag24/bg11/bf",
  "ffffbffffffffdfffffddg10/dfffdfffffffdfffdg164/eeg13/bg11/bfffbffffeeg18/eg15/effbg33/",
  "bg10/eefffffffffeg25/eg34/eeg166/eefffffbg18/bffffbffffeffffffeg12/bg16/bg18/bg17/bfff",
  "ffff"]

/-- Packed bitset 80 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask80 : Nat := sunMask% [
  "g20/dg20/dffdg74/dfffffffdfffffeg23/dfffdfcfffffdfffdg59/dg133/dffffffffeg26/dfffffdg6",
  "2/effdg12/dg16/dg11/dg17/dg18/dg37/eg24/bfffffffdg17/ddg32/bg35/dfffffdg17/bg35/bg10/b",
  "bg28/bg75/dffdfffffbg14/dg44/dg274/bg23/efffffeg63/dg34/eg11/cg18/dg35/dg62/bfefffbg55",
  "/eg167/dg71/dg144/dffffdg15/dfffffffddffdfffffffdg12/dg40/cfffdg16/eg47/abg53/dg293/bg",
  "23/bg402/"]

/-- Packed bitset 81 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask81 : Nat := sunMask% [
  "g13/effffffdg18/dfdfffcg49/dg15/eg15/dfffffeffag20/df9fdfcfdfffdfdg23/bg15/dfffdg15/bf",
  "dg129/dfffdffffffffeg10/dg15/dfffffdfdg21/dfeg15/dg19/eeffffffffdccfffddg12/dg15/deeg1",
  "5/dg18/ceg15/dg20/efffffffffddfdg11/bfffffffffdfdg47/bg17/dg17/dg15/bfffefffbg10/bbfff",
  "ffffffbg11/bg13/bg28/bg21/eg53/dbg10/dg11/dbf9g33/bg156/bg35/bg82/dfffffbbffffeg18/eff",
  "fffeg29/bg16/ag16/dg35/dg10/dg18/cg41/eg36/bffffeg12/bfffeg59/eeg167/dfffffdg22/dg17/d",
  "g29/dddfdffddg42/bffffffffddfbffffffffdfffdg16/bg27/eeg16/dffffdg12/eefdfffffffddg10/d",
  "dg11/cefdg13/dfffdg19/eg13/dg11/dg17/dg11/dg12/bbfffffffffbg19/dg15/bg24/bfffdg13/bfff",
  "fffdffffffffdg26/dg179/bg11/bfffbg43/bg33/bg10/eeg13/bg10/bg10/ag19/bffffbbffffffffeeg",
  "35/bg248/"]

/-- Packed bitset 82 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask82 : Nat := sunMask% [
  "fefff4ff7ffffffff7g20/7dfdff5fffff7g44/7g17/7fe7ffefffff6fdfff5feffag11/d5fffffffdfffd",
  "fcg29/dg17/dff95g16/c5fffff6g121/bfdf5ff5fffff3feg10/d9dfffff5fffffffb9dfffb599g20/bca",
  "fcg13/bff9g16/88efffffffa8cfffb57ffff3g13/97fffffffbacg10/5f9ffbdf93g13/b8eg18/d7g16/a",
  "ffffffffb15fffbbffbff3ffbfffffffffdf1g25/b7fdbg14/dff9g16/d9g15/5f5ff3ff3fffffffbfbfbg",
  "13/bffbbfffffffffbg11/bffffefaffffffbg25/bbfbbg20/effffa6efeg19/9fff9fffbfbffffffff7ff",
  "fffdbffffdfffffdff9ffffffff9af8g13/dfffdg15/bg13/affbbffffffbbfffffffbfffbfffbbbffbfff",
  "fefeg10/effffbffbg26/bbfbbg20/effefff6ffff77fffebg10/bf79g10/7fffa3ffffb7bfffe6fcffbff",
  "8g29/dg16/6fffffffff8g23/df5fffff39ffffffffbg11/effaffdffcffffffffdfeg15/bffbg16/2ffff",
  "fffffdbfffff9fffff7g10/dffbfffffbfff6fffff5g10/ccfdffdffdfffffffffcg37/bffe6ffffb27f7f",
  "bb7g23/3f3fb67fffffffffbfbfffa6ff3g13/baefbg13/bg23/e2ffbg121/b3g11/7g18/7ffffbfffff1f",
  "ffffddfffffffffbg11/dg17/9bg28/dddfdff9dg27/dfbfdfffffffdf99ffffffffddf9dfffffffdbffdg",
  "14/bf9g26/ee6fefdfffdff7ffeg20/e6fcfffffffddfdfff5ffffddg11/ceg15/dfffdg16/ddfe7ffefff",
  "ffffffdf9ffffbbg10/b3fffb9ffff5f5fffffffffdfffffff3ffff9bfffffffffbg18/b1g15/395g13/db",
  "fffffffb7g16/bfffbffdfd7ffffdffffff7g16/dfffdg14/bff7g20/3g125/eefefffff3ffbffag11/3ff",
  "fbb3ff6ef6g16/a2g14/aefag33/bf7fffffffaeefaff77f7fe7ffafffffffbffbffffffffb76f6g16/aaf",
  "bffbbffffffffeefeg33/7bg129/6efffb51f9g13/9f59ffff3fbf9afffff7efffd5ddffb4f8bg13/99bfd",
  "g14/bf9dg15/88cffffff"]

/-- Packed bitset 83 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask83 : Nat := sunMask% [
  "g133/effag26/eg50/bg24/eg121/bg14/eg11/bg20/bfbbg38/bffbg16/baefffffffbeg35/eg16/bffbb",
  "g13/beg37/affffffffbg75/bg41/bfffffffffbg15/bffbbfffffffffbg11/bg39/bffbg21/effffbeg30",
  "/bg31/bfffffffffbfag47/bg10/bbg25/eg12/effffbffbg26/bffbg21/effeg28/bg35/ag88/bbg23/af",
  "ffffeg29/bg16/bg135/bg25/bg15/bfbfffaeffbg13/bfffbg37/eeffbg279/bg11/bbg11/bg29/bg27/e",
  "g35/eg35/eg40/eg20/bbg10/bg30/bffffbbfffffffffbg60/bg17/bg207/eg14/eg20/effeg16/eeg14/",
  "effeg44/eg10/efffeg23/eg17/eg14/effeg169/bfbg15/bffbffffbfffbg17/bffbbg15/bg18/bg16/bb",
  "fffffff"]

/-- Packed bitset 84 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask84 : Nat := sunMask% [
  "fffffeg11/7g77/7g17/7g11/6fffffffeffag12/7g13/eg51/7g16/effffff6g136/eg11/bg14/bfffffb",
  "fbbg38/bffbg16/baeg35/7g29/7g13/bg21/7g16/effffffffbg53/bfffbg35/bg23/bg125/eg23/bg35/",
  "bg59/eg11/bfffffffbfffbg13/eg47/bfffbg23/efffffffff7g17/7bg10/7g18/efffffag46/7g35/7ff",
  "fff3bg23/afffffeg29/bg16/3g36/bfffffbg77/bg14/bg27/3fbg11/bfffffag17/bg41/efffbg153/7g",
  "125/bg12/bg11/bg29/bg64/7g75/eg20/bbg10/b3fffffffff7f7g17/3g15/bg19/7g15/7f7g22/b7g16/",
  "bg210/eg11/eg17/7fffff6g16/e7g53/7fffffffbfffafffffffefffafffffffbffbffffffffbfff6g16/",
  "bbg52/bg136/3g17/7bffff3fbg22/bbg15/bg18/bg16/bbfffffff"]

/-- Packed bitset 85 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask85 : Nat := sunMask% [
  "fffffeg113/efffffefffffffeffag26/eg75/eg136/eg58/efeg33/eeefffffffbeefffbg20/bffffffff",
  "beeg15/bffbbg13/bfeg36/affffffffbfffffbfffffffffbg59/bg41/bfffffffbfbg15/bffbbffffffff",
  "fbg11/bg13/bg25/bffbg21/eg36/bg17/bg23/bfbg33/bg156/bg14/bg17/bffbg88/bbg23/afffffeg29",
  "/bg16/ag82/eg41/effffbeg30/bffffeg10/bfbfffag17/bg41/eeg295/bg11/bg29/bg27/eeg34/eeg34",
  "/eeg180/bg17/bg207/eefeg11/eg20/eefeg16/eeg61/beefafffffffefffafffffffbffbffffffffbfef",
  "eg17/affffbbffffffffeefeg275/effffff"]

/-- Packed bitset 86 in the quad geo5r07pos z certificate. -/
noncomputable def certificateQuadGeo5R07PosZMask86 : Nat := sunMask% [
  "fffff6ff7ffffffff7g20/7g11/7g44/7g17/7ff7ffffffff6fffff7feffag12/7g13/eg51/7g16/efffff",
  "f6g121/bfff7ff7fffffbg13/bg14/bbffffb7bbg38/bffbg16/bbg21/3g13/bffffffffbag11/7fbffbff",
  "b3g13/bbg20/7g16/affffffffb3g26/3g25/b7ffbg56/3ff3g185/bg59/efffbfffffffbg15/bg22/eg34",
  "/bbg23/effeffffffff77g18/bg21/7ffffe6fefffffag46/7g35/7fffff3bg23/afffffeg29/bg16/3g10",
  "/bg11/7g13/bfffffbfff7fffff7g11/eg17/eg37/bfff6ffffb2ff7g31/b7g10/bfffffa6g16/bag40/e2",
  "g125/7g30/7g10/7g127/bg11/bfffffffffbg17/bfbg27/eg35/e7g34/eg181/bg17/bfffffffff7g11/7",
  "g35/bg23/3g125/effefffff7fffffeg11/7ffffffffeff6g16/e6g14/eg38/7fffffffbeffafffff7feff",
  "fafffffffbffbffffffffbfff6g17/afbffbfffffffffeg37/bg247/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R07PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R07PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R07PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R07PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo5R07PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo5R07PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo5R07PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo5R07PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo5R07PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo5R07PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo5R07PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo5R07PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo5R07PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo5R07PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo5R07PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo5R07PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo5R07PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo5R07PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo5R07PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo5R07PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo5R07PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo5R07PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo5R07PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo5R07PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo5R07PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo5R07PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo5R07PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo5R07PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo5R07PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo5R07PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo5R07PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo5R07PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo5R07PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo5R07PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo5R07PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo5R07PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo5R07PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo5R07PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo5R07PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo5R07PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo5R07PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo5R07PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo5R07PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo5R07PosZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo5R07PosZMask44
private noncomputable def m44 : Nat := certificateQuadGeo5R07PosZMask45
private noncomputable def m45 : Nat := certificateQuadGeo5R07PosZMask46
private noncomputable def m46 : Nat := certificateQuadGeo5R07PosZMask47
private noncomputable def m47 : Nat := certificateQuadGeo5R07PosZMask48
private noncomputable def m48 : Nat := certificateQuadGeo5R07PosZMask49
private noncomputable def m49 : Nat := certificateQuadGeo5R07PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo5R07PosZMask51
private noncomputable def m51 : Nat := certificateQuadGeo5R07PosZMask52
private noncomputable def m52 : Nat := certificateQuadGeo5R07PosZMask53
private noncomputable def m53 : Nat := certificateQuadGeo5R07PosZMask54
private noncomputable def m54 : Nat := certificateQuadGeo5R07PosZMask55
private noncomputable def m55 : Nat := certificateQuadGeo5R07PosZMask56
private noncomputable def m56 : Nat := certificateQuadGeo5R07PosZMask57
private noncomputable def m57 : Nat := certificateQuadGeo5R07PosZMask58
private noncomputable def m58 : Nat := certificateQuadGeo5R07PosZMask59
private noncomputable def m59 : Nat := certificateQuadGeo5R07PosZMask60
private noncomputable def m60 : Nat := certificateQuadGeo5R07PosZMask61
private noncomputable def m61 : Nat := certificateQuadGeo5R07PosZMask62
private noncomputable def m62 : Nat := certificateQuadGeo5R07PosZMask63
private noncomputable def m63 : Nat := certificateQuadGeo5R07PosZMask64
private noncomputable def m64 : Nat := certificateQuadGeo5R07PosZMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo5R07PosZMask66
private noncomputable def m65 : Nat := certificateQuadGeo5R07PosZMask67
private noncomputable def m66 : Nat := certificateQuadGeo5R07PosZMask68
private noncomputable def m67 : Nat := certificateQuadGeo5R07PosZMask69
private noncomputable def m68 : Nat := certificateQuadGeo5R07PosZMask70
private noncomputable def m69 : Nat := certificateQuadGeo5R07PosZMask71
private noncomputable def m70 : Nat := certificateQuadGeo5R07PosZMask72
private noncomputable def m71 : Nat := certificateQuadGeo5R07PosZMask73
private noncomputable def m72 : Nat := certificateQuadGeo5R07PosZMask74
private noncomputable def m73 : Nat := certificateQuadGeo5R07PosZMask75
private noncomputable def m74 : Nat := certificateQuadGeo5R07PosZMask76
private noncomputable def m75 : Nat := certificateQuadGeo5R07PosZMask77
private noncomputable def m76 : Nat := certificateQuadGeo5R07PosZMask78
private noncomputable def m77 : Nat := certificateQuadGeo5R07PosZMask79
private noncomputable def m78 : Nat := certificateQuadGeo5R07PosZMask80
private noncomputable def m79 : Nat := certificateQuadGeo5R07PosZMask81
private noncomputable def m80 : Nat := certificateQuadGeo5R07PosZMask82
private noncomputable def m81 : Nat := certificateQuadGeo5R07PosZMask83
private noncomputable def m82 : Nat := certificateQuadGeo5R07PosZMask84
private noncomputable def m83 : Nat := certificateQuadGeo5R07PosZMask85
private noncomputable def m84 : Nat := certificateQuadGeo5R07PosZMask86

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [63801, 63810, 70621, 63829, 68753, 214877, 83, 132545, 107644, 142112, 139722, 18851, 18617,
    68898, 43527, 204263, 7390, 134781, 387, 41291, 192582, 149136, 139734, 74400, 176195, 63993,
    23985, 43590, 113466, 134888, 134907, 233203, 64072, 209, 107675, 120561, 78747, 78766,
    112801, 43701, 30286, 18815, 92451, 54170, 54961, 70992, 100861, 608, 131818, 72106, 36235,
    180384, 167945, 120811, 183882, 73760, 113489, 35571, 154515, 45641, 35430, 47905, 24560,
    71912, 27379, 139972, 140026, 135160, 139925, 46517, 24433, 189372, 47582, 135116, 64597,
    192639, 64249, 33897, 142137, 189823, 126856, 991, 64902, 25031, 77107, 8017, 176475, 64883,
    77153, 94345, 220020, 47951, 1359, 78833, 1006, 1365, 128050, 1118, 1261, 47957, 46558, 87197,
    77095, 7690, 180344, 92620, 48091, 142822, 161556, 198239, 195615, 181717, 219026, 145593,
    88932, 260955, 161500, 36609, 112873, 220378, 106593, 10739, 10079, 36922, 177005, 230861,
    120499, 48653, 120608, 184616, 114367, 258113, 37686, 120944, 111417, 102785, 30628, 114402,
    12266, 86324, 190497, 79347, 238617, 28331, 183621, 222012, 168430, 46602, 76244, 197597,
    86035, 190702, 36651, 66323, 77355, 122215, 49794, 10723, 188796, 109606, 101324, 238624,
    10054, 79720, 142196, 36557, 111696, 177274, 168533, 206256, 184506, 83998, 88981, 76550,
    42890, 204705, 183356, 122077, 48819, 176644, 96679, 122130, 156418, 12001, 205800, 49488,
    50166, 114093, 66677, 96787, 44522, 72493, 66813, 58730, 24829, 159984, 3667, 160712, 3713,
    194953, 96586, 25483, 101917, 58529, 94983, 49770, 1575, 134547, 55527, 10025, 126717, 140640,
    145131, 198457, 155390, 9803, 183372, 33699, 65772, 154621, 12074, 99818, 77544, 50141, 95065,
    206294, 227026, 125960, 89935, 129213, 56378, 3979, 209917, 250152, 69901, 161664, 11258,
    11357, 96853, 172904, 149653, 238579, 47070, 114684, 127281, 102888, 66946, 122414, 180485,
    197680, 44745, 90309, 41837, 142712, 67046, 66100, 58436, 69520, 67075, 181123, 144147, 87738,
    12692, 12717, 3877, 12840, 56515, 155491, 200472, 28105, 74429, 166207, 259883, 238544,
    133773, 192691, 173156, 232533, 12133, 50748, 99012, 210682, 28670, 110874, 229817, 46118,
    30483, 203866, 57413, 204466, 38033, 35720, 226771, 31002, 87768, 164901, 220570, 261136,
    160120, 72840, 94196, 242493, 59159, 129641, 270182, 195240, 97231, 276981, 195957, 195983,
    272704, 242131, 278952, 31279, 172179, 250411, 228642, 137212, 196148, 13841, 170532, 275540,
    238853, 146344, 157631, 100013, 41996, 157673, 168044, 291121, 201616, 170634, 206098, 137418,
    175128, 256264, 222621, 271037, 196245, 260369, 180762, 45038, 14223, 173775, 276630, 185186,
    223212, 222630, 81184, 262894, 238883, 238911, 178130, 238950, 238963, 241301, 214536, 81319,
    115637, 141168, 33125, 152810, 217175, 194105, 238992, 173800, 103111, 115673, 157932, 169251,
    287551, 199959, 152890, 60334, 14681, 239032, 239043, 248311, 231706, 103239, 38958, 244953,
    185447, 111181, 239109, 158078, 263595, 146918, 266333, 51390, 248369, 39391, 221167, 180890,
    141266, 180911, 196674, 5954, 32231, 138121, 239161, 78212, 6107, 147277, 6183, 178828,
    246199, 279632, 132436, 239196, 258530, 239228, 225577, 15813, 281173, 202428, 217513, 251564,
    186244, 15935, 186266, 147603, 239247, 199720, 286647, 178927, 39748, 232852, 197947, 263951,
    104311, 272254, 224785, 130975, 143577, 190229, 240468, 239285, 239305, 239312, 131098, 6858,
    128474, 70425, 239350, 62055, 75943, 104698, 285026, 239433]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [120769, 204124, 118945, 237873, 189058, 138617, 82704, 217796, 218783, 251738, 16746, 198052,
    264775, 246329, 255279, 159004, 127004, 174381, 105062, 195162, 126659, 239487, 243836,
    279210, 289762, 230641, 263986, 251771, 243880, 239509, 243898, 197030, 257988, 226923,
    290008, 267711, 93540, 277800, 35127, 221704, 53097, 239536, 97957, 53111, 150175, 225474,
    234847, 234857, 253493, 98001, 243042, 277539, 234913, 17289, 248792, 160345, 155314, 125500,
    244304, 261900, 159485, 277566, 239606, 248866, 286729, 274017, 198165, 125633, 288481,
    270607, 179787]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 7324, 45430, 210823, 23939, 60, 78312, 31151, 47270, 31124, 7307, 24025, 127, 41211, 27181,
    255, 31342, 7559, 188539, 64293, 88332, 105939, 71500, 43193, 45678, 69552, 29648, 180216,
    41226, 78788, 36033, 7625, 18691, 42813, 214244, 180269, 142111, 159827, 176352, 96019, 71601,
    35405, 18630, 176240, 150402, 167922, 8547, 7796, 33862, 109857, 131637, 41626, 24177, 31445,
    30392, 70977, 35623, 26438, 151728, 106550, 54044, 223091, 54463, 70766, 183266, 1634, 8406,
    88889, 8723, 150741, 211362, 31494, 9503, 30527, 28769, 27693, 19060, 106314, 54484, 48076,
    77038, 88374, 8238, 64805, 176499, 85730, 114142, 1560, 142787, 45961, 9625, 173400, 258235,
    111372, 50719, 198736, 3362, 3604, 161860, 29919, 206919, 12578, 160080, 132044, 156920,
    177238, 31970, 71641, 131568, 24982, 27532, 69253, 176400, 94327, 118424, 54749, 64991, 87428,
    195561, 190516, 219847, 161954, 176981, 109399, 222041, 176771, 101483, 120857, 49058, 181304,
    1820, 214430, 223145, 26655, 42539, 10270, 107757, 37679, 37151, 12977, 152079, 80443, 95141,
    247530, 182589, 133188, 122701, 99769, 184349, 172858, 216744, 223533, 231554, 126056, 58462,
    87749, 20195, 65369, 106496, 58581, 129328, 80828, 44806, 273440, 13882, 100190, 166870,
    170566, 141132, 22557, 67573, 168703, 252996, 86736, 171679, 61196, 81948, 187851, 174158,
    178837, 104296, 6304, 61809, 196878, 263182, 190383, 62083, 230460, 293143, 245410, 257144,
    148433, 156314, 179728]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [7266]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [26139, 23901, 23982, 83695, 111879, 35895, 74837, 135317, 64645, 18553, 439, 76837, 176441,
    95112, 70704, 68988, 100778, 31175, 176281, 8351, 118402, 64717, 113919, 34592, 119420,
    106186, 79241, 46871, 135503, 21368, 102003, 155536, 232642, 260969, 37358, 150456, 177647,
    271815, 244389, 193025, 182953, 214059]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 31196, 27159, 64192, 74837, 127059, 7633, 7783, 27564, 76837, 176441, 95112, 72, 43678,
    135317, 176285, 100983, 144275, 120431, 43769, 8758, 106186, 79581, 113919, 10178, 112302,
    35895, 8420, 168490, 142380, 214399, 9895, 175004, 133121, 135503, 79269, 66410, 11192,
    119420, 94962, 71308, 271815, 244389, 276599, 226134, 14317, 221354, 202672, 229192, 104762,
    231130, 195369]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [26139, 23901, 23982, 83695, 43678, 127059, 7633, 74837, 135317, 100778, 76837, 70704, 68988,
    25053, 31175, 176285, 113919, 102493, 8420, 259751, 79241, 79581, 142165, 175004, 21368,
    79269, 172754, 232642, 37358, 150456, 22092, 80898, 276599, 196434, 229192, 182953, 231130,
    231160]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [210823, 23939, 26139, 23901, 111627, 7307, 23982, 31124, 24025, 27173, 88332, 41203, 45774,
    35875, 30257, 45678, 64028, 64293, 255, 41226, 83695, 7559, 180269, 43193, 214244, 73547,
    18630, 36033, 131637, 205921, 63958, 183670, 7625, 109857, 176352, 100778, 76837, 7980, 41302,
    68988, 41626, 189159, 439, 8406, 135317, 31175, 150741, 176281, 259751, 183701, 118402, 27775,
    47084, 27697, 69302, 31445, 150402, 175499, 167922, 27693, 54300, 8351, 71601, 111203, 70977,
    211867, 183266, 8547, 70704, 54701, 106145, 69082, 149240, 160602, 64645, 54655, 85740, 79241,
    54484, 55004, 8238, 176323, 54044, 29965, 54463, 70762, 64805, 176499, 35489, 216552, 29880,
    149294, 45566, 30527, 71641, 204404, 48066, 176400, 215729, 141831, 54749, 210887, 1503,
    44040, 119370, 169423, 183397, 198305, 120857, 214430, 56787, 121564, 145329, 95078, 11138,
    111372, 49525, 193555, 218402, 2724, 260969, 122701, 157002, 29919, 172858, 206919, 36791,
    44729, 87749, 132044, 156920, 68935, 69253, 64991, 1560, 195561, 233694, 9450, 9964, 189377,
    1713, 176771, 197615, 1820, 42539, 31869, 49258, 29984, 28164, 176601, 84795, 114269, 65288,
    161804, 49423, 92934, 79961, 114274, 74522, 37151, 28570, 122645, 188313, 155536, 232642,
    58124, 133188, 36774, 20932, 37358, 150456, 216728, 58355, 12578, 216744, 66054, 161927,
    197477, 160080, 152128, 73717, 20195, 177238, 136307, 273440, 256458, 177601, 254847, 22557,
    287594, 155006, 287652, 269468, 231657, 67696, 67738, 81948, 195292, 187851, 174158, 178837,
    239936, 239957, 241649, 61634, 291174, 68005, 199704, 239392, 179162, 182953, 138677, 16722,
    221621, 239989, 179340, 91442, 241884, 198086, 267503, 274409, 172420, 284427, 179380, 263224,
    240518, 217953, 156314, 23585, 214059, 248893, 289144]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 45430, 60, 31151, 76762, 180216, 69552, 127, 27228, 105886, 111879, 18553, 71500, 142345,
    35405, 159827, 176240, 7796, 223091, 198988, 134480, 18691, 42813, 54763, 26438, 131568,
    96019, 106550, 54833, 35623, 9625, 173400, 109757, 119420, 903, 24982, 85920, 77038, 24177,
    64717, 114142, 181564, 55608, 2315, 49058, 223145, 10270, 55315, 161462, 34592, 12977, 11232,
    66765, 3362, 247530, 106978, 184349, 273634, 12561, 66123, 57494, 166158, 57583, 177647,
    38689, 196434, 61809, 196878, 179728, 214132]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26, 47228, 74669, 69552, 31151, 60, 159827, 105886, 64144, 127059, 18553, 182403, 176240, 7796,
    187489, 69568, 131568, 142805, 33629, 77038, 114562, 9625, 177050, 142236, 240777, 111879,
    54362, 85920, 214299, 188236, 49058, 34592, 11232, 3362, 273634, 90260, 102524, 169909, 66117,
    57494, 57583, 177391, 38689, 196434, 196657, 104248, 61809, 124884, 228776, 186622, 124999,
    105044, 237940]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 32795, 45430, 7324, 47270, 31151, 60, 69552, 180216, 127, 78672, 127059, 35405, 78788,
    71500, 159827, 29648, 18691, 7796, 74837, 176240, 33862, 96019, 54833, 42813, 65407, 26438,
    54763, 35623, 102003, 71800, 88889, 77038, 106550, 114142, 200432, 247991, 106374, 109399,
    55608, 79269, 173400, 10270, 3362, 58462, 170566, 196434, 224683, 61809, 179728]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [47228, 47270, 180216, 74669, 78672, 74837, 105886, 127, 18555, 111879, 127063, 36027, 188545,
    176240, 181472, 240710, 26438, 100678, 142805, 50866, 65407, 20258, 214299, 76515, 114562,
    199018, 66765, 168010, 240777, 43847, 64725, 84961, 54362, 24631, 77038, 100730, 200432,
    181564, 3145, 69361, 65604, 36945, 10270, 199572, 102735, 216693, 273634, 140383, 66123,
    57583, 131760, 242469, 59598, 275577, 196434, 150606, 196657, 103972, 104248, 213518, 110530,
    186622, 105044, 198079, 257980, 117563]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 32795, 45430, 7334, 210823, 7324, 47270, 27159, 78312, 18511, 127, 41211, 193253, 27181,
    7633, 85513, 43678, 47400, 105939, 7625, 71500, 31342, 53982, 78788, 42813, 134865, 180216,
    181436, 161281, 8547, 180269, 29648, 35623, 74837, 190404, 127059, 83762, 76837, 183266,
    135101, 33862, 258962, 176352, 92417, 8996, 30534, 457, 47524, 28076, 35405, 64399, 8739,
    176285, 30392, 142111, 71641, 24539, 27697, 48195, 131637, 144275, 120431, 54034, 54749,
    54463, 64725, 26438, 48066, 88889, 131428, 88374, 100983, 43769, 176499, 85730, 88908, 106292,
    77071, 27532, 96019, 48289, 31175, 150741, 211362, 41626, 64991, 151067, 87428, 77189, 79581,
    9895, 113919, 134759, 142165, 199018, 175004, 9503, 48680, 176883, 203754, 274626, 172754,
    37151, 86233, 171985, 198736, 56405, 110973, 133023, 3604, 57110, 223533, 22092, 214490,
    87749, 132044, 57548, 120131, 155482, 151728, 48006, 69253, 168490, 176400, 100798, 77038,
    118424, 221993, 131856, 200389, 219847, 222868, 133953, 101471, 140600, 30896, 212555, 79269,
    120857, 109661, 10178, 1888, 173400, 106409, 182445, 10270, 94813, 135925, 214339, 180581,
    37679, 111372, 109714, 204348, 11192, 50297, 122645, 168010, 232642, 133188, 184349, 66848,
    29919, 114707, 156833, 21976, 85019, 37888, 126056, 70104, 94962, 71308, 58462, 114124, 21161,
    58581, 157199, 242469, 195039, 192889, 80898, 271476, 129725, 288128, 123113, 13882, 262483,
    170566, 152606, 185015, 276599, 142241, 152674, 81089, 141132, 271396, 240137, 262932, 157841,
    217477, 245146, 116477, 178837, 23423, 7114, 195369, 286683, 231160, 179434, 225149, 154157,
    248804, 156314, 63250, 239744, 260662, 179670, 63300]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 43029, 23904, 27215, 60, 72, 31151, 43193, 31196, 7559, 23939, 200067, 183189, 69552,
    172747, 64377, 128006, 183604, 70977, 187527, 24025, 24220, 106550, 142380, 8758, 70766,
    214399, 88332, 36033, 64739, 181637, 131568, 8420, 135317, 25053, 25063, 88454, 195561,
    190863, 182589, 28769, 199349, 129328, 4496, 119468, 221354, 174158, 61809]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [23939, 23982, 60, 111627, 31151, 7559, 43193, 85502, 69552, 88332, 214244, 18630, 134468,
    167922, 74433, 7307, 36033, 71601, 183604, 70704, 64003, 100778, 135317, 24220, 128006, 29965,
    70766, 24025, 159827, 8420, 109857, 85625, 70977, 113653, 206919, 177238, 68978, 181637,
    54484, 25053, 8723, 41397, 259751, 114142, 190516, 134803, 168961, 12977, 152065, 37358,
    28771, 102493, 231554, 160080, 77735, 20195, 156920, 31970, 106496, 129328, 4818, 187851,
    174158, 214693]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [7, 43029, 23904, 27215, 31151, 70594, 74, 64028, 31196, 200067, 24025, 64377, 183189, 160866,
    172747, 183604, 8758, 64685, 187527, 78338, 29642, 64003, 8871, 24220, 27538, 142380, 212517,
    214399, 181637, 8420, 26706, 19164, 64931, 79342, 114187, 131613, 71897, 200797, 28771,
    199357, 129328, 119468, 4875, 203935, 174158, 214693]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43029, 23982, 27215, 23939, 111627, 70594, 43193, 64377, 74, 64028, 134468, 74433, 29642,
    36033, 200067, 149165, 54333, 135317, 24220, 27538, 19164, 259751, 160866, 183604, 78865,
    95970, 205921, 64003, 26706, 85625, 8159, 29965, 187527, 113653, 87490, 100778, 8420, 25063,
    41397, 144254, 114187, 131613, 108537, 71897, 168961, 43228, 169981, 44463, 200797, 57058,
    12449, 37358, 102493, 160080, 28271, 156920, 119468, 203935, 61727, 214693, 151361, 113444,
    148845]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [210823, 23939, 32795, 45430, 23982, 47270, 111627, 27181, 31124, 154497, 18869, 127, 41211,
    85502, 188545, 182403, 47400, 43193, 180216, 205921, 36033, 64003, 190404, 78672, 183670,
    43678, 70704, 74837, 127063, 41397, 8159, 35405, 33862, 113653, 167922, 8739, 215729, 161281,
    100591, 144254, 237228, 231468, 68988, 109857, 88889, 131637, 76837, 47560, 85625, 92417,
    100778, 30534, 54300, 176285, 457, 100678, 35623, 135317, 259751, 225921, 85740, 43847, 31494,
    160602, 54034, 29965, 254433, 24631, 106349, 131428, 9509, 204697, 102054, 69496, 77373,
    95078, 37151, 49525, 50866, 156920, 122578, 64725, 68935, 65407, 71800, 168490, 1232, 181059,
    31175, 77038, 8238, 200432, 142165, 10684, 119370, 9964, 169423, 169951, 48911, 87569, 206560,
    171506, 55608, 3145, 120857, 173400, 43228, 10270, 94813, 10301, 239833, 92934, 49483, 66519,
    56882, 205237, 111362, 87717, 44426, 262765, 87490, 11190, 110973, 193568, 122647, 168010,
    206919, 36791, 160080, 22092, 171536, 89786, 50573, 102646, 48006, 180533, 199018, 183385,
    135747, 142805, 101471, 20474, 134803, 197615, 128843, 79269, 1810, 195516, 119133, 36945,
    256386, 1927, 76326, 36732, 141949, 135906, 101579, 199572, 102003, 239846, 69441, 114259,
    121564, 240085, 95035, 4024, 177061, 232642, 20919, 37358, 102493, 44693, 142914, 44729,
    216744, 26958, 162120, 161927, 140383, 94962, 71308, 36827, 152383, 194315, 132044, 12878,
    58581, 223752, 219741, 242469, 67328, 123113, 166809, 180690, 157511, 97525, 170566, 142241,
    152674, 22557, 242534, 240137, 102972, 60116, 218613, 218633, 220912, 167074, 288026, 150606,
    67696, 196657, 195292, 226496, 103972, 70390, 247033, 23423, 286683, 62536, 16979, 179314,
    239989, 91452, 240648, 117563, 62713, 30205, 240518, 285504, 63250, 228826, 148845]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26, 78312, 7307, 24025, 23901, 7324, 255, 71500, 64293, 83695, 180269, 35875, 41226, 7625,
    176352, 7559, 180299, 30257, 30392, 214244, 71601, 100639, 7796, 135101, 18630, 78788, 96019,
    70977, 176499, 3362, 85513, 42813, 26438, 54484, 48066, 54763, 198305, 9503, 244081, 37679,
    12578, 57548, 177238, 45678, 71641, 27693, 27532, 27697, 100798, 54749, 64805, 150402, 79241,
    64991, 87428, 1560, 190516, 134759, 175004, 106374, 55505, 109399, 222041, 56405, 29919,
    58462, 38067, 273440, 4818, 13882, 276599, 187851, 174158, 178837, 214693, 263224]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [24025, 70594, 23901, 7307, 255, 406, 64028, 30257, 64293, 36027, 180269, 73547, 35875, 69546,
    18630, 83695, 183198, 7625, 63958, 41226, 181397, 7559, 7980, 176352, 198988, 54484, 131513,
    41302, 45774, 78788, 76515, 118402, 189159, 71615, 176323, 176499, 45678, 120480, 1062, 20258,
    48066, 55004, 111203, 200187, 93803, 54655, 64805, 35489, 161389, 55949, 198305, 28674,
    189566, 27693, 204404, 27697, 199829, 84961, 176400, 106145, 8351, 79241, 114562, 128928,
    65115, 216766, 183397, 222041, 65604, 109661, 84795, 197628, 79892, 216693, 109715, 155536,
    72681, 57368, 12578, 66123, 136307, 131760, 256458, 13882, 141148, 174158, 284539, 267503,
    274409, 172420, 263224, 217953, 190124, 23585]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [7334, 27159, 78312, 70594, 74, 7324, 27215, 180269, 176227, 406, 118311, 134865, 64028, 29642,
    85513, 200067, 95970, 176352, 26706, 24220, 100983, 128006, 187527, 120480, 258962, 47762,
    105939, 78788, 71641, 27697, 176400, 149165, 198988, 142111, 27538, 100798, 19164, 194398,
    221993, 8547, 216766, 109661, 101376, 48680, 109044, 79517, 21614, 57548, 114124, 42813,
    77071, 199829, 200191, 28076, 176499, 74433, 77189, 131613, 175004, 55198, 119974, 135925,
    37679, 172754, 109714, 44463, 200797, 78494, 50297, 231478, 12449, 163946, 29919, 58462,
    152499, 203935, 155024, 15632, 240116, 239744]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [7, 7334, 24025, 7324, 23901, 33519, 27215, 70594, 406, 7521, 181044, 121793, 64028, 36027,
    118311, 7625, 181397, 18705, 69546, 83695, 183198, 180299, 63958, 64293, 74861, 93803, 119118,
    120480, 76515, 176323, 70691, 28076, 70843, 73547, 1062, 26706, 54484, 84961, 200196, 100798,
    111203, 200191, 94957, 34120, 20258, 96019, 1307, 128731, 708, 161389, 216766, 48415, 55949,
    151775, 197488, 216693, 218444, 74236, 66123, 80601, 131760, 191089, 286445, 4818]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [47228, 31124, 63810, 23901, 210823, 111627, 23982, 24025, 107644, 69546, 7386, 119118, 47312,
    85502, 41248, 100505, 100440, 85561, 112801, 41291, 64028, 63958, 83695, 18952, 181397, 36027,
    134888, 233203, 85574, 70704, 35470, 1006, 77430, 69249, 45684, 1110, 31175, 176281, 77038,
    189159, 76578, 100901, 8351, 215729, 188236, 19012, 111936, 197449, 71666, 100591, 76515,
    166086, 154519, 180505, 160602, 142137, 135317, 54484, 131637, 150747, 35542, 200196, 77107,
    160866, 111203, 121884, 54187, 200317, 64725, 54044, 222378, 168950, 189823, 118402, 27728,
    118388, 48145, 189865, 27693, 109857, 106349, 24560, 100097, 33643, 20298, 87197, 160881,
    205748, 70778, 240710, 34400, 64902, 8017, 47963, 70991, 203673, 47870, 85740, 64588, 68978,
    48006, 84961, 25031, 7690, 113613, 176550, 72121, 144297, 8739, 88521, 227048, 26345, 161389,
    180533, 163863, 48913, 206560, 65555, 214430, 92696, 161416, 10619, 71859, 195561, 150425,
    66271, 131655, 65115, 89060, 10684, 119370, 204651, 1713, 240745, 142805, 34292, 197615,
    65604, 1810, 195516, 197488, 242445, 79454, 101040, 49147, 200429, 76201, 55323, 198240,
    183368, 101625, 48819, 239846, 84795, 88603, 92934, 72443, 79961, 95078, 28570, 57993, 20799,
    93949, 65991, 206919, 58355, 218444, 102524, 145511, 204278, 49770, 114562, 20344, 128928,
    98898, 161500, 71952, 197587, 140513, 66323, 212379, 169951, 79724, 3145, 45961, 48564,
    112180, 176787, 136407, 155615, 230851, 101230, 19990, 31869, 112208, 89240, 87703, 197628,
    79892, 197539, 122486, 216693, 49502, 111362, 109715, 66574, 120904, 129213, 122647, 37730,
    168010, 86324, 2634, 42561, 99062, 140287, 175031, 100306, 89461, 176954, 145420, 12559,
    41548, 26954, 140358, 90260, 207038, 85268, 96982, 226062, 44745, 129471, 156747, 71308,
    66123, 67075, 240777, 136708, 34389, 152383, 144177, 20195, 171536, 93186, 177238, 89795,
    131760, 216766, 180559, 9964, 192686, 238624, 204454, 88961, 49326, 201026, 154623, 194844,
    114398, 3338, 56405, 131976, 11207, 76568, 168610, 233358, 21870, 169879, 96966, 90289, 22079,
    142712, 38033, 112372, 240816, 57557, 187719, 136199, 266510, 151117, 240838, 184647, 210049,
    240886, 240906, 197713, 277666, 114961, 240915, 80769, 177506, 240960, 282990, 207180, 241011,
    80850, 99910, 263660, 94196, 86601, 241100, 269991, 170345, 254847, 146141, 146154, 241129,
    254872, 241152, 191173, 241199, 287323, 93416, 4681, 184902, 59411, 59426, 244582, 206117,
    241222, 241247, 286162, 241253, 185128, 59878, 59937, 185236, 22565, 84298, 165695, 137764,
    102972, 254393, 155929, 51012, 231657, 287537, 185335, 107942, 240672, 51058, 218633, 152928,
    272424, 85328, 51187, 231706, 155957, 256177, 196474, 153044, 238251, 199888, 14744, 123866,
    253064, 277440, 244200, 241408, 234247, 67738, 263051, 185864, 173980, 196657, 227675, 130745,
    241504, 232039, 130785, 262622, 185989, 254745, 143471, 158625, 232785, 112590, 61557, 292645,
    258912, 215898, 241673, 15935, 104248, 245187, 70381, 193870, 196719, 213518, 202514, 75897,
    291725, 168713, 39739, 251577, 6420, 179037, 241750, 138213, 32361, 238375, 132510, 117021,
    272258, 219614, 104835, 110530, 156126, 73375, 245277, 73378, 228763, 217796, 232428, 148064,
    198048, 186622, 111598, 153715, 287060, 238121, 249732, 105044, 109318, 237940, 16904, 233447,
    255959, 264455, 16970, 263986, 105151, 219643, 153833, 162961, 244662, 280136, 68416, 243898,
    241884, 93519, 243945, 71460, 17029, 241898, 172420, 286765, 285613, 225474, 17194]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [221761, 264219, 190124, 83155, 256929, 209296, 95709, 98105, 285512, 241951, 213972, 198835,
    83341, 117751, 263307, 68603, 230926, 198197, 203431, 228965, 262016, 260072, 43492, 266263,
    105619, 53571, 109376, 159685, 118190, 175359, 242044, 187437, 192546, 203614, 223354]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [63801, 70621, 83, 74669, 23939, 132545, 26139, 27173, 41302, 36006, 111879, 105886, 205921,
    180269, 43701, 182403, 45678, 41203, 63993, 255, 41226, 181472, 45774, 106007, 159827, 35967,
    68898, 64144, 64072, 134907, 73547, 36033, 7625, 43527, 139734, 74400, 134781, 128050, 18553,
    45639, 141839, 92451, 47084, 64249, 200270, 176475, 46517, 73760, 189372, 88069, 64883,
    259751, 176323, 113575, 139916, 183882, 75089, 180344, 54410, 69082, 439, 139925, 64805,
    36235, 205767, 167945, 187489, 79241, 43193, 68935, 1257, 131818, 27775, 69568, 25000, 54749,
    8591, 9127, 198239, 20008, 95003, 176601, 57583, 100778, 71641, 54701, 192639, 55004, 119935,
    113489, 214299, 78833, 42830, 210887, 1503, 151067, 2033, 106593, 122211, 49794, 128612,
    216552, 109599, 142196, 189948, 88950, 151815, 20599, 204705, 83818, 122130, 56787, 21567,
    65292, 121564, 258113, 34592, 66669, 102785, 177061, 175668, 200971, 11555, 197680, 169909,
    197477, 90309, 102600, 35720, 163961, 47905, 100730, 175499, 165938, 79618, 1651, 76244,
    86030, 220378, 176771, 9567, 168533, 88981, 165431, 155390, 140659, 156418, 11999, 102735,
    149294, 101685, 242092, 12133, 37686, 166100, 3979, 209917, 66677, 188313, 155353, 220341,
    89741, 204466, 67046, 152128, 13130, 87749, 156920, 3904, 136307, 120690, 273440, 97223,
    80899, 86668, 291121, 206098, 196245, 14243, 84306, 152754, 142033, 242199, 251382, 173780,
    81542, 81948, 195292, 227732, 258530, 241653, 6266, 291170, 291523, 199704, 196949, 16722,
    243838, 279210, 284198, 91442, 105226, 243911, 274409, 174457, 263224, 240518, 62869, 217953,
    179849, 40802, 293095, 181386, 23754, 143913, 231269, 240078, 264172]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [18355, 7307, 7341, 45745, 78745, 142112, 214244, 127059, 69302, 8529, 7980, 100861, 31425,
    48066, 73751, 113466, 33629, 220020, 43726, 149240, 8623, 69035, 54941, 42890, 27532, 85920,
    126856, 176499, 92531, 151718, 120944, 219285, 12211, 87386, 7471, 64597, 8406, 92573, 204404,
    19384, 47951, 27379, 35571, 70762, 54655, 141842, 31634, 183397, 10054, 169619, 120859, 88141,
    49058, 42539, 133773, 49525, 120963, 210682, 122400, 140862, 57494, 193445, 161021, 286647,
    263951, 182181, 199202, 35187, 225500, 154354]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [7307, 7341, 33519, 45745, 27233, 7437, 83708, 183198, 18869, 19055, 64192, 30802, 231468,
    31425, 8529, 71659, 96024, 203684, 73751, 87386, 64169, 33629, 85816, 43726, 69035, 100680,
    85307, 24034, 27532, 93803, 54464, 42539, 12211, 12570, 7471, 69194, 8406, 92573, 27699,
    19384, 19082, 149240, 64428, 70762, 141842, 92531, 151718, 26599, 106230, 169619, 142404,
    145081, 88141, 101366, 135837, 9696, 184106, 56268, 3963, 120963, 72724, 102920, 140862,
    142972, 155008, 292862, 185790, 225067, 182181, 199202, 35187, 266094, 100412, 53651]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [214877, 7307, 18617, 180216, 33519, 45745, 142112, 74837, 7437, 78745, 176195, 7980, 77043,
    30802, 73751, 71659, 24631, 100678, 113466, 204404, 43726, 149240, 93803, 100861, 120944,
    64597, 8406, 85920, 220020, 72106, 126856, 10723, 88141, 135837, 42890, 122400, 85307, 35875,
    27699, 20258, 48066, 54300, 1307, 128731, 27379, 35571, 19082, 144254, 70762, 54655, 55527,
    183397, 188796, 10054, 142404, 177005, 43228, 11977, 44426, 219285, 66765, 28674, 140383,
    50866, 155006, 275577, 196434, 111181, 266094, 169189]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [7341, 33519, 45745, 7437, 77043, 19055, 183198, 18869, 69064, 127063, 149165, 30802, 231468,
    71659, 85920, 8625, 203684, 73751, 87386, 113466, 199829, 96024, 43726, 126856, 69035, 100680,
    145081, 85307, 48143, 33629, 24631, 220020, 32930, 93803, 10054, 42890, 151962, 11977, 12160,
    12211, 36790, 12570, 102920, 140383, 142972, 64597, 69194, 92573, 27699, 168490, 43971, 19082,
    144254, 54655, 87398, 151718, 169619, 165500, 142404, 199840, 88141, 135837, 92648, 219285,
    210682, 72724, 165539, 140862, 50866, 292862, 225511, 126585, 225067, 182181, 199202, 266094,
    169189, 267765, 258842]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [23939, 7341, 18385, 45745, 35388, 74669, 27181, 33519, 41302, 36006, 111879, 41203, 63985,
    182403, 45774, 159827, 181472, 33972, 64144, 18553, 7437, 73547, 35967, 41226, 27204, 183198,
    18869, 255, 68813, 29672, 180237, 19055, 106007, 142304, 7477, 36033, 180269, 64008, 83708,
    43641, 85816, 205921, 154502, 135013, 121847, 7541, 69064, 74400, 7625, 19384, 128058, 150341,
    149165, 43726, 231468, 30802, 199977, 27367, 18970, 141839, 189362, 87386, 96024, 107702,
    92500, 259751, 149190, 187489, 88069, 47084, 55004, 1257, 175880, 203684, 43095, 47519, 33629,
    180344, 139916, 36165, 88846, 139925, 34015, 8625, 8930, 69035, 69568, 71659, 92573, 25000,
    54701, 78925, 199829, 176479, 226724, 31553, 100680, 27775, 109014, 151718, 189948, 88743,
    71129, 106219, 27699, 43971, 93803, 64428, 54749, 54464, 257355, 8591, 211215, 2033, 145081,
    76550, 20008, 151962, 65292, 12133, 102920, 85307, 57583, 94119, 69194, 24287, 111327, 1307,
    199802, 131818, 19500, 210887, 1503, 247991, 135837, 36987, 88950, 151815, 101556, 200609,
    106447, 176601, 101636, 204584, 12160, 34606, 89959, 193654, 66669, 12211, 188313, 3365,
    58710, 36790, 12570, 200971, 11555, 204466, 140862, 24899, 21138, 142972, 71641, 73732, 27538,
    119935, 54296, 192651, 19082, 78833, 114137, 181085, 165938, 114760, 10631, 19884, 254373,
    79618, 1661, 122211, 172538, 169619, 142196, 47101, 140147, 199840, 88141, 2401, 45984,
    165431, 20078, 25235, 184106, 189234, 56268, 11999, 71181, 200756, 128105, 3963, 80044,
    120963, 210682, 163924, 126009, 44261, 87245, 93953, 157069, 72724, 165539, 177201, 46168,
    50866, 142949, 21132, 28295, 131749, 89822, 136307, 120690, 132072, 267463, 262545, 287289,
    286461, 260369, 5082, 84306, 152754, 142033, 251382, 292862, 81498, 118910, 270828, 15445,
    227732, 258283, 6266, 265851, 126585, 199704, 167272, 260900, 158829, 196949, 16722, 35790,
    175824, 284820, 195179, 284198, 225067, 182181, 29411, 243911, 167633, 268119, 199202, 175476,
    263224, 62869, 83264, 197174, 45357, 223182, 172479, 197193, 266094, 40802, 179973, 197356,
    181386, 23754, 41048, 267765, 83611, 85479]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [63801, 105814, 26139, 68898, 83, 64169, 43052, 27233, 64192, 18540, 46517, 183882, 75089, 7471,
    166019, 70762, 780, 105886, 29757, 95003, 68935, 131399, 45639, 64249, 78429, 30558, 31425,
    79241, 9696, 177061, 47905, 64883, 27532, 54410, 74888, 8238, 193623, 268081, 69680, 128612,
    216619, 101366, 83818, 28164, 50724, 3979, 220341, 197477, 90309, 160080, 90372, 111299,
    35720, 78528, 173780, 81948, 291170, 138658, 35187, 293095, 53651, 231269, 93764]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [18340, 35362, 105814, 26139, 64169, 27233, 43052, 77043, 47369, 118311, 18540, 105886, 7471,
    29757, 246101, 78429, 166019, 78826, 28050, 85920, 74888, 8105, 95003, 48143, 64957, 131399,
    193623, 64249, 79241, 26501, 1835, 9696, 87647, 177061, 190326, 111299, 19518, 54410, 30558,
    144254, 74166, 69680, 184212, 216619, 204669, 101366, 92648, 246543, 75163, 50724, 3979,
    231530, 99084, 102316, 177152, 20969, 99236, 78528, 122747, 129499, 14243, 81948, 43367,
    138658, 35187, 169189, 197418, 143895, 139505, 214173]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63801, 105814, 35362, 26139, 127063, 127, 43052, 27233, 77043, 134907, 121793, 43193, 246101,
    105886, 166019, 118311, 68935, 28050, 8105, 48143, 24631, 64618, 64957, 131399, 193623, 64249,
    79241, 10054, 125988, 177061, 89741, 47369, 85587, 47905, 64883, 54410, 113489, 8238, 30558,
    144254, 74166, 69680, 184212, 92648, 83818, 230943, 75163, 120001, 3979, 219285, 140383,
    220341, 122747, 267298, 81948, 15730, 225511, 43367, 138658, 82955, 91442, 93497, 179849,
    169189, 92191, 197418, 143895, 214173, 68694, 258842, 93764]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [63801, 18340, 35362, 27159, 105814, 27233, 43052, 77043, 121793, 246101, 70691, 105878, 29757,
    43769, 166019, 77017, 118311, 24631, 74888, 131399, 176504, 85761, 55029, 49116, 47369, 48143,
    28050, 64957, 193623, 64249, 54884, 74166, 10054, 246543, 111299, 78528, 85587, 47905, 19518,
    68955, 8238, 48309, 144254, 69680, 184212, 126710, 92648, 156763, 37035, 92883, 199557,
    120001, 20969, 190326, 35750, 122747, 129499, 283732, 279960, 273490, 273278, 91442, 199514,
    169189, 143895, 139505, 214173, 173322, 225353]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [63801, 45430, 70621, 83, 23939, 27181, 41302, 111879, 118311, 78672, 205921, 127063, 105848,
    183198, 77043, 74400, 134907, 182403, 180216, 134781, 36033, 73547, 7521, 139734, 33519, 406,
    7625, 43626, 18869, 113466, 189372, 128731, 32930, 8105, 199520, 131513, 246004, 93803, 54732,
    231468, 926, 220020, 189480, 144254, 126856, 68935, 77095, 192651, 259751, 33897, 92451,
    73774, 24631, 128058, 47582, 64249, 30786, 131818, 34120, 199829, 55004, 221993, 19082,
    135116, 113577, 72106, 8625, 70843, 42816, 168490, 113489, 88359, 73628, 43193, 100778, 20258,
    30802, 54296, 78833, 175499, 87398, 175004, 10025, 10054, 79260, 32893, 72041, 92648, 11977,
    65762, 121564, 44426, 12133, 177061, 177456, 142216, 90309, 1062, 71659, 180344, 1307, 19122,
    66228, 55888, 135747, 169423, 49116, 142576, 145001, 34194, 163830, 216634, 42890, 155390,
    230943, 151962, 176601, 133773, 95035, 12160, 49525, 154790, 188313, 66765, 57368, 200971,
    72724, 229865, 162120, 94957, 140383, 85307, 47905, 111327, 8238, 142165, 135670, 76244,
    55949, 172538, 74429, 171506, 165500, 242410, 177005, 145081, 229779, 199840, 198239, 1927,
    173400, 43228, 135906, 122130, 220480, 262765, 131964, 3979, 11190, 219285, 225405, 28674,
    277129, 44693, 36790, 102920, 220341, 204466, 160080, 152128, 136692, 50866, 142949, 10589,
    242469, 59132, 90672, 170305, 44850, 146127, 197819, 152674, 223991, 207602, 146452, 267298,
    141148, 5101, 293410, 60216, 199490, 275086, 150606, 111181, 248369, 147038, 265020, 81948,
    195292, 258283, 284753, 225511, 291523, 126585, 199704, 126956, 274897, 143705, 265922, 7032,
    127881, 286683, 82955, 225067, 91442, 93497, 70508, 156574, 278071, 240518, 163123, 234913,
    17289, 179849, 266094, 179900, 273578, 169189, 92191, 143913, 258842]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [74669, 132545, 47270, 214877, 70594, 18617, 127, 105886, 18555, 41211, 68898, 45678, 255,
    180269, 74837, 7437, 41226, 35967, 63993, 78747, 188545, 54961, 45774, 43701, 47084, 100861,
    205767, 75089, 64072, 54410, 92620, 176323, 46517, 70992, 183882, 100678, 79241, 1232, 71912,
    27379, 55527, 142196, 55608, 135837, 258113, 37686, 43847, 64597, 65407, 54701, 94345, 48091,
    131428, 69082, 35571, 139925, 200432, 2033, 165938, 79618, 112873, 220378, 106593, 216552,
    48577, 9567, 204705, 240085, 190633, 192691, 37151, 66677, 111417, 175668, 66054, 256458,
    206098, 103972, 239487, 198079, 117563, 290008, 284427, 150175, 263224, 62869, 217953, 275492,
    40802, 23754]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [35362, 74669, 132545, 105814, 45745, 45678, 181472, 127, 121793, 106007, 63985, 255, 85587,
    68898, 35967, 41226, 64072, 47084, 180269, 7437, 64355, 64805, 203684, 45774, 149165, 54835,
    75089, 43527, 48143, 64957, 100680, 8591, 135837, 95003, 92573, 96024, 1257, 94705, 175880,
    70691, 127534, 257355, 1661, 109599, 88950, 20008, 212402, 66677, 142972, 69568, 25000, 28050,
    43971, 119935, 211201, 2033, 165938, 142196, 111273, 36987, 83818, 200756, 152312, 80044,
    165539, 11555, 46168, 102600, 146010, 86668, 84306, 6266, 284198, 198079, 243911, 174457,
    62869, 40802, 293095, 23754, 267765, 231269, 139617]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 47270, 127, 387, 121793, 68898, 64003, 74837, 7427, 154497, 181044, 47477, 26706, 70691,
    198298, 209, 29642, 210871, 26246, 54961, 100861, 70594, 188545, 53882, 92620, 225921, 135084,
    254433, 85587, 18705, 181059, 94345, 200191, 70992, 112873, 55513, 106593, 44078, 66590,
    37559, 78747, 43847, 71912, 27379, 32849, 94705, 71784, 211201, 220054, 48415, 142196, 36987,
    192691, 87717, 200752, 37687, 111417, 74236, 67131, 80601, 191089, 157673, 206108, 271067,
    146626, 103644, 147132, 103972, 73412]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 32759, 35362, 27159, 127, 121793, 74837, 7437, 32780, 41226, 24032, 54835, 70594, 45774,
    107702, 70691, 198298, 53882, 135179, 29642, 35967, 131779, 64957, 19102, 43204, 1261, 94705,
    211201, 200457, 165938, 32977, 220054, 48577, 36987, 240753, 152244, 200756, 200772, 111417,
    80601, 114119, 142972, 146010, 137583, 84306, 61854, 73412]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [32759, 27159, 35362, 18385, 32780, 105814, 27181, 33519, 148, 68813, 111879, 77043, 33972,
    127063, 127, 45774, 7437, 121793, 182403, 7521, 19055, 35967, 183198, 53882, 180237, 68859,
    106007, 41226, 78826, 30366, 118311, 222139, 149165, 64355, 176256, 28050, 64957, 199977,
    32930, 30802, 92500, 246101, 131513, 193623, 150343, 135065, 93803, 128058, 85816, 43971,
    70691, 149190, 54835, 43095, 189372, 88743, 92573, 1257, 43769, 176479, 36165, 54732, 109014,
    18869, 85587, 199829, 144254, 74166, 26580, 69568, 78925, 24631, 54021, 192651, 134816,
    231468, 31553, 187489, 88359, 92530, 212402, 92648, 37035, 71659, 48143, 96024, 19082, 64466,
    24438, 108271, 257355, 79131, 211201, 88950, 101556, 230943, 151962, 200609, 176601, 101636,
    47905, 1062, 73732, 1307, 199802, 19102, 203684, 79026, 87398, 200457, 220054, 189948, 2401,
    36987, 20008, 9313, 11977, 120001, 125967, 200756, 209916, 89959, 71217, 125988, 188313,
    225995, 25526, 102920, 140383, 86099, 85307, 80601, 21138, 142972, 48856, 27538, 119935,
    54296, 8238, 135084, 226724, 219027, 45538, 165938, 122200, 32977, 254218, 211354, 199999,
    235452, 184212, 135503, 199840, 88141, 142576, 156763, 246543, 161789, 240753, 79875, 84818,
    71181, 12933, 262765, 11190, 3365, 231530, 11310, 90040, 87245, 132678, 157069, 102888,
    177456, 165539, 11555, 190326, 97017, 21132, 132044, 131749, 10589, 114119, 101890, 67153,
    122747, 287276, 129499, 267463, 262545, 283732, 194710, 146010, 242853, 242869, 81020, 197819,
    146452, 267298, 137583, 224732, 15730, 256754, 242933, 167272, 274897, 61854, 260900, 237770,
    134308, 232608, 43367, 273278, 283965, 284198, 73412, 110703, 225067, 91442, 93497, 243911,
    70508, 264084, 245439, 62869, 199514, 236645, 163290, 45357, 172479, 179849, 266094, 169189,
    143895, 139505, 267765, 214173, 41080, 258842]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [63801, 74669, 83708, 36033, 154502, 181472, 43052, 205921, 43193, 7541, 47084, 107702, 259751,
    135837, 23939, 7625, 30786, 139916, 100680, 55888, 66677, 68935, 180344, 128731, 74861,
    151718, 65292, 12133, 193654, 154790, 12211, 29672, 43641, 142304, 220020, 27367, 18970,
    78833, 64249, 8591, 155491, 10631, 108556, 66420, 45984, 145001, 151815, 106447, 34606, 3979,
    152312, 177061, 220341, 24899, 136307, 258283, 6266, 225511, 126956, 196949, 175824, 234781,
    40802, 92191, 68694, 225353]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63801, 18342, 83708, 78799, 154502, 36033, 205921, 43052, 18638, 181472, 7541, 7625, 47084,
    166019, 23943, 259751, 64521, 74888, 141839, 139916, 100680, 94892, 74075, 68935, 180336,
    29757, 27367, 43718, 65292, 12133, 193654, 78528, 29672, 142304, 206385, 176407, 43204, 78833,
    45917, 10631, 247991, 200695, 9614, 66420, 45984, 145001, 163830, 151815, 106447, 34606,
    152312, 266412, 109817, 66137, 77408, 24899, 136307, 35750, 132072, 87830, 162219, 175144,
    258283, 265851, 126956, 104274, 196949, 175824, 195179, 199202, 269782, 225353]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [63801, 68762, 45430, 78672, 64072, 205921, 23943, 24369, 225536, 43193, 29642, 259751, 30786,
    113204, 246004, 64521, 64249, 135837, 43626, 7625, 68935, 69637, 926, 78833, 200323, 216634,
    244080, 66590, 12133, 78799, 43641, 206385, 180336, 8201, 31393, 176407, 73556, 94705, 131818,
    155491, 45917, 114760, 10631, 177005, 49072, 108556, 66420, 163830, 101520, 216181, 106709,
    220497, 200772, 50265, 154790, 66137, 77408, 35750, 162219, 146127, 175144, 258283, 225511,
    126956, 234781, 192368, 68694, 225353]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [68762, 18342, 35862, 45430, 78672, 47355, 107684, 71530, 205921, 23943, 64072, 113204, 246004,
    88753, 154502, 78429, 27367, 226946, 189111, 100680, 64521, 183919, 107797, 94892, 43626,
    79023, 66420, 193654, 83708, 78799, 206385, 8201, 31393, 176407, 73556, 43204, 94705, 200323,
    64980, 155491, 45917, 247991, 163830, 69819, 220497, 31886, 133260, 66590, 50265, 154790,
    66137, 77408, 136307, 35750, 162219, 175144, 225511, 104274, 234781, 98135, 91703, 269782,
    105580, 68694, 225353]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7, 70621, 7334, 32795, 45430, 27159, 7324, 47270, 132559, 27215, 127, 41203, 78338, 134947,
    64028, 35405, 41291, 180216, 108196, 64003, 118311, 107675, 29642, 188545, 43590, 78762,
    35430, 18869, 43678, 319, 33862, 160866, 94319, 74861, 94679, 78847, 64251, 199261, 193610,
    135013, 161281, 45641, 200191, 47560, 18985, 225921, 592, 108153, 212330, 189854, 26408,
    24469, 30392, 54157, 220218, 85740, 113634, 198298, 85609, 36462, 708, 135179, 54528, 54961,
    274473, 8504, 48006, 457, 96019, 100798, 139931, 144254, 64399, 182993, 26706, 1213, 100930,
    1359, 64605, 20248, 180336, 1027, 31175, 176285, 71720, 35581, 8871, 88908, 77071, 34421,
    168490, 43971, 221993, 193988, 1981, 24220, 27697, 27538, 215729, 88889, 8739, 131428, 19164,
    1322, 1232, 181059, 47981, 142157, 79342, 135402, 175004, 79693, 87569, 36557, 254433, 55065,
    151067, 1560, 20308, 135440, 46602, 76244, 101271, 183385, 55513, 79391, 55964, 133953,
    145270, 55608, 3145, 188343, 9509, 212553, 26754, 36935, 46614, 111281, 1927, 131613, 142165,
    80292, 199018, 101324, 238624, 190186, 65577, 101471, 260086, 36916, 101356, 219524, 2354,
    200937, 223145, 256386, 169455, 33695, 127588, 140248, 44557, 112263, 112988, 101744, 215194,
    95258, 80535, 42605, 58088, 136692, 110886, 181123, 144147, 50499, 21116, 132705, 127946,
    4275, 122578, 21161, 140388, 222922, 94794, 200378, 142196, 134803, 25170, 44078, 181304,
    211071, 197488, 3205, 204454, 66486, 106782, 121564, 145158, 206790, 102054, 77373, 21614,
    11077, 95065, 172754, 87717, 86233, 171985, 44463, 161612, 200797, 161627, 156439, 56399,
    114085, 78494, 37208, 190811, 34622, 102785, 50297, 193568, 161664, 56977, 101769, 86411,
    12371, 107912, 267291, 129421, 177152, 99119, 110079, 57110, 46134, 3677, 30483, 94435, 2805,
    151094, 31751, 33341, 66848, 114707, 65991, 21976, 57368, 140034, 66946, 26958, 165556, 66023,
    70087, 41837, 243231, 22092, 93142, 166158, 80681, 12717, 4301, 89786, 31002, 189534, 109506,
    189234, 69832, 92705, 240085, 219274, 50126, 84038, 11097, 56882, 205237, 109714, 66590,
    262765, 154805, 209935, 56401, 111417, 154656, 266145, 98988, 151504, 122258, 58006, 58626,
    194048, 200862, 145422, 95268, 172906, 4179, 89570, 149669, 24829, 12449, 2797, 21922, 189890,
    99139, 200870, 114684, 3741, 211480, 144499, 42908, 26898, 11491, 152343, 136640, 145775,
    173465, 161951, 21052, 226651, 89734, 90309, 74236, 94962, 99203, 71308, 38050, 80601, 107040,
    93867, 101893, 89822, 49742, 203893, 75401, 175047, 263737, 59027, 115175, 4342, 263660,
    59159, 38162, 59174, 97223, 157322, 72868, 168937, 201354, 269139, 222063, 149818, 160153,
    196075, 137053, 288716, 219802, 13728, 160947, 129742, 229931, 151239, 243317, 123113, 184978,
    13861, 218893, 129825, 243333, 157677, 273204, 152606, 38565, 252914, 239721, 230000, 141057,
    170667, 178004, 265666, 219114, 72998, 45038, 223212, 4970, 134111, 268274, 241292, 46720,
    210148, 257522, 97856, 243386, 245857, 230876, 203935, 102972, 278347, 181913, 155902, 178248,
    218615, 146661, 14590, 81450, 181947, 115673, 243487, 274311, 155024, 203961, 243515, 119490,
    217221, 239024, 246766, 171681, 263377, 280439, 178341, 5505, 243542, 178365, 123877, 253048,
    191539, 39074, 292748, 243558, 126164, 243568, 110315, 246522, 5714, 283359, 130517, 5815,
    230150, 185741, 158363, 158444, 39391, 221167, 22983, 143285, 153230, 265546, 175252, 196609,
    67793, 217426, 138005, 23033]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [61247, 260477, 285445, 217477, 196674, 185938, 121762, 119608, 25958, 282651, 74283, 153482,
    246197, 103972, 224707, 132430, 213430, 15632, 82167, 15673, 70322, 150641, 165318, 151293,
    241641, 225577, 215420, 239247, 245187, 178882, 208578, 61727, 269685, 52286, 82367, 169042,
    251577, 222783, 6304, 214693, 274897, 247033, 6361, 232226, 16111, 138213, 243721, 6604,
    109309, 287935, 16251, 16270, 138308, 249677, 116948, 179074, 143539, 265895, 292583, 209064,
    179277, 238121, 7041, 23423, 107422, 268788, 52761, 210491, 133116]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [63801, 26, 43029, 63829, 70594, 78312, 74, 32780, 18511, 26174, 83, 209, 78747, 27181, 193253,
    85540, 328, 112801, 43701, 7633, 200067, 7623, 134888, 183189, 64377, 41329, 73522, 76837,
    190404, 127059, 139722, 387, 149136, 176195, 33519, 30823, 182290, 154515, 798, 190461, 64685,
    187527, 205342, 131816, 120480, 78788, 79107, 120561, 42813, 47524, 100861, 18815, 24433,
    68978, 71641, 64725, 870, 128050, 176151, 43908, 87197, 203728, 54034, 79581, 223412, 114187,
    89048, 991, 64883, 151728, 25031, 48199, 34048, 92620, 30534, 79221, 48289, 113489, 131856,
    36609, 49779, 126717, 106624, 4024, 97047, 204466, 24899, 94983, 1013, 24631, 33941, 47951,
    21221, 48399, 100983, 120431, 181662, 36868, 200389, 111688, 135747, 176725, 83977, 108537,
    195795, 111372, 201052, 49525, 110973, 12266, 66813, 136602, 201059, 31720, 238646, 131716,
    66882, 37888, 183437, 177231, 41817, 199357, 58755, 131741, 129293, 28271, 80577, 3877, 57548,
    114124, 120131, 56515, 107105, 162160, 242469, 13321, 193285, 278952, 276435, 240284, 250411,
    119468, 166809, 184998, 170566, 137385, 175410, 274759, 14223, 271396, 129997, 241301, 60051,
    33133, 263031, 223251, 258255, 121756, 255586, 175999, 141313, 6107, 185989, 263804, 51869,
    126774, 280510]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [23904, 107644, 63810, 35455, 74400, 53827, 64072, 139734, 7422, 105912, 134781, 135116, 36007,
    29648, 172747, 79347, 181637, 48076, 258962, 29784, 1365, 8420, 71136, 64931, 212517, 1575,
    131680, 57256, 21998, 25483, 66100, 58462, 12840, 106496, 107082, 142435, 157199, 270182,
    146344, 178837]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63810, 107644, 111627, 74400, 63900, 134865, 64072, 134468, 135116, 139734, 134781, 29648,
    126856, 258962, 79347, 87490, 1365, 41397, 132809, 140026, 1575, 161954, 171506, 133007,
    92763, 152094, 37358, 25483, 66100, 58462, 12840, 270182, 146344, 59867, 78617]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [23904, 188514, 35455, 193269, 23862, 63900, 41217, 71753, 78657, 7422, 36007, 134781, 84960,
    131410, 79347, 200281, 69082, 118424, 140026, 54878, 87520, 125903, 69179, 84986, 99728,
    258962, 126857, 212517, 50348, 21998, 25483, 145583, 12840, 107082, 251296, 81064, 59867,
    91299, 156027, 221208]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [188514, 111627, 210515, 193269, 83695, 41217, 23862, 63900, 121793, 135116, 36007, 134468,
    64099, 64072, 131410, 190246, 54878, 180523, 171506, 125903, 69179, 48261, 198864, 258962,
    64668, 198988, 55384, 161954, 28222, 50348, 12255, 57256, 21998, 25483, 162458, 245991, 59867,
    281060, 123526, 196600]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [70594, 31124, 111627, 83, 27181, 18511, 63900, 121793, 182403, 85780, 43654, 68898, 78747, 406,
    74837, 94118, 127059, 387, 190404, 112801, 85540, 134781, 18705, 64099, 134907, 42815, 68978,
    231468, 120480, 27471, 113489, 36092, 76837, 8625, 95970, 31389, 28035, 199829, 649, 64437,
    259751, 43690, 135116, 131816, 26389, 71800, 150368, 54034, 72106, 182973, 64072, 48303,
    215090, 93803, 64668, 46818, 870, 24631, 128050, 24586, 27379, 76515, 198988, 134793, 100861,
    64725, 71912, 28076, 31606, 77095, 48195, 94345, 30534, 54296, 194398, 47524, 26295, 183621,
    10684, 49867, 109926, 100778, 24560, 190246, 79221, 132809, 77460, 112873, 169423, 171506,
    112196, 28141, 10834, 168608, 41707, 129405, 58529, 106349, 192639, 111327, 41397, 219026,
    210904, 9038, 155491, 161954, 36609, 142774, 135747, 169951, 55198, 48460, 28105, 106624,
    74429, 142822, 79269, 1810, 141918, 120608, 173400, 152284, 12074, 69496, 66519, 11047, 44426,
    87490, 237096, 49525, 102227, 31667, 37294, 102347, 160712, 195738, 177456, 25602, 212698,
    56515, 956, 65102, 181662, 161500, 216766, 1610, 280917, 56570, 10025, 242064, 149390, 151775,
    111138, 164618, 133007, 154621, 108592, 205800, 95035, 192691, 249841, 232533, 56899, 89935,
    92763, 114398, 169834, 235105, 45863, 108646, 95162, 207085, 120986, 50414, 106896, 13053,
    165309, 100306, 122304, 142832, 89541, 3594, 173432, 111433, 229817, 136602, 128558, 37358,
    44693, 80549, 102888, 235488, 102536, 94465, 142712, 84122, 58807, 80577, 3877, 57557, 106486,
    140908, 12878, 129601, 242469, 276435, 290941, 146154, 285297, 196090, 276465, 250409, 146260,
    166809, 196150, 137242, 59693, 289053, 142241, 245991, 175410, 262213, 262894, 129955, 129997,
    214536, 142284, 33133, 166998, 178272, 146672, 287551, 115745, 199959, 130243, 218633, 167117,
    220983, 51425, 185649, 283626, 244223, 39176, 287016, 258255, 246874, 208277, 15309, 288797,
    147132, 6107, 275256, 264544, 153491, 244520, 126774, 67882, 147343, 202428, 276274, 6292,
    175771, 197945, 263951, 68061, 42074, 251600, 179089, 193501, 52627, 16879, 288606, 287512,
    82916, 209137, 70470, 258796]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [63801, 78312, 210823, 63829, 43029, 107644, 63810, 7390, 74400, 74, 33519, 43193, 209, 139734,
    139722, 200067, 205342, 36033, 187527, 154515, 26174, 205921, 70843, 23943, 176195, 64377,
    43701, 134888, 41329, 233203, 92620, 181493, 203728, 47762, 190461, 70992, 18617, 71641,
    109857, 34048, 48091, 100983, 140026, 29965, 78433, 223412, 108537, 79517, 25031, 46558,
    87197, 114187, 111688, 126717, 200554, 168533, 239846, 12001, 227026, 122647, 31720, 133188,
    66100, 199357, 28271, 57548, 114124, 289811, 195969, 267546, 14223, 169251, 244409, 121756,
    185989]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [63801, 63829, 210823, 107644, 23982, 63810, 23901, 7390, 18407, 74400, 74, 43193, 233203,
    24112, 33519, 69546, 23943, 139734, 83695, 205921, 36033, 70691, 183198, 176195, 43701,
    106023, 70992, 70843, 53882, 142137, 1006, 92620, 210892, 1062, 109857, 84961, 200196, 48091,
    74936, 64980, 78433, 95078, 131762, 25661, 135317, 20266, 1118, 131637, 1307, 189159, 135160,
    24433, 220054, 9964, 135535, 168533, 101376, 239846, 122130, 109044, 79892, 216693, 111362,
    37151, 11357, 238579, 277822, 94957, 194315, 244435, 180690, 183459, 207602, 123526, 169251,
    147101, 278472, 286683, 62536]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [63801, 43029, 63829, 74, 23862, 193269, 32780, 18407, 73522, 83695, 209, 33519, 85121, 26174,
    205342, 23943, 41329, 206020, 7521, 139722, 63953, 36007, 71753, 69179, 134888, 187527, 30823,
    92407, 53882, 64377, 85646, 43701, 131410, 154515, 70843, 176195, 54485, 74936, 47760, 71641,
    34048, 176151, 444, 181493, 225909, 203728, 79107, 180523, 108537, 203819, 76605, 64088,
    20266, 25031, 85816, 198864, 48399, 87197, 120431, 24433, 47816, 114187, 89048, 220054,
    111688, 176725, 126717, 101328, 2296, 168533, 56811, 79858, 12105, 211438, 50344, 12255,
    181747, 122384, 194315, 28271, 57548, 114124, 94983, 25661, 59085, 13321, 123526, 241301,
    152808, 60261, 223251, 228707, 78212, 116639, 211680, 278472]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63801, 43029, 23862, 74, 32780, 205342, 83695, 209, 139734, 33519, 85121, 26174, 23943, 69179,
    64220, 69546, 92407, 53882, 205921, 71753, 154515, 70843, 7521, 43626, 24112, 7370, 30823,
    131410, 176321, 43700, 183198, 64088, 142137, 54485, 176159, 113520, 181493, 74936, 121821,
    203728, 210892, 101328, 109857, 20266, 34048, 85816, 1110, 198864, 2296, 108537, 96416,
    122384, 70723, 65407, 84986, 131637, 226946, 47816, 180523, 220054, 28383, 211977, 9647,
    239846, 79858, 162036, 122457, 71204, 114338, 13029, 188653, 45900, 195750, 277822, 94957,
    121064, 194315, 28271, 94983, 25661, 289811, 244435, 201694, 288385, 123526, 103000, 60261,
    255055, 185767, 147101, 278472, 6369]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [63801, 43029, 78312, 111627, 74, 32780, 188514, 23862, 27173, 63900, 26174, 193269, 205342,
    121793, 210515, 209, 73522, 83695, 7623, 107684, 41217, 176195, 64377, 30823, 193253, 88753,
    64099, 85540, 64088, 139722, 190404, 33519, 36007, 112801, 203654, 43087, 200075, 69179,
    258962, 127059, 328, 71753, 120480, 64227, 24312, 187527, 387, 29648, 131410, 154515, 222140,
    444, 29773, 41329, 42815, 34048, 27393, 126857, 70843, 100861, 134888, 84960, 181493, 47524,
    131816, 47760, 143, 870, 54485, 48199, 30534, 54878, 79107, 24433, 31198, 64725, 132949,
    84986, 176159, 200281, 190246, 24408, 120431, 203728, 77292, 132984, 100871, 64618, 33520,
    48218, 48261, 85202, 198864, 48289, 113489, 214304, 47951, 79581, 180523, 87520, 161954,
    111688, 176725, 101328, 149390, 108537, 195795, 203819, 152284, 66519, 136602, 58251, 129293,
    125903, 41587, 71641, 24631, 100952, 134816, 211362, 43908, 21221, 41456, 244559, 154607,
    184159, 55384, 2093, 181662, 36868, 114187, 89048, 219849, 220054, 254237, 133176, 131887,
    2216, 109399, 135772, 27934, 28118, 168533, 128863, 101383, 204697, 58607, 56811, 28189,
    79858, 12105, 76605, 95035, 89308, 189982, 102778, 28222, 50348, 12255, 12266, 11388, 201059,
    108355, 37888, 12611, 200991, 177231, 65328, 58755, 131741, 67131, 3877, 57548, 66152, 114124,
    93227, 94983, 80869, 160120, 87257, 13321, 276435, 140994, 119468, 166809, 72940, 238867,
    241297, 33133, 178221, 152808, 146686, 250030, 132378, 111751, 224381, 290764, 178606, 287016,
    130610, 223251, 196600, 258255, 137991, 221208, 213282, 202277, 185989, 257014, 202428,
    280510, 6292]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 70594, 35455, 18511, 53982, 78747, 83, 23904, 798, 78657, 190461, 7422, 182290, 78788,
    18815, 69082, 215090, 100744, 126717, 183189, 68978, 128050, 48866, 49835, 229829, 183437,
    56515, 201452, 271396, 91299, 147261]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [70594, 63844, 78747, 47282, 18511, 83, 192577, 798, 7422, 95970, 135116, 7883, 190461, 41279,
    68978, 128050, 215090, 200271, 20266, 79221, 41397, 48460, 126717, 204276, 24899, 56515,
    59867, 91307, 60261, 152858, 115759, 6107, 147343]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 63844, 53982, 18511, 105848, 798, 23904, 7883, 190461, 47282, 192577, 7422, 27223, 41279,
    132826, 29727, 100744, 48866, 126717, 100575, 183189, 20258, 8723, 211247, 10025, 229829,
    89641, 195781, 90260, 11576, 109830, 56515, 171562, 123401, 115581, 91307, 246144]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [70594, 63844, 23904, 78732, 18511, 47282, 7370, 192577, 7422, 76513, 7883, 27223, 95970, 41279,
    43700, 132826, 112835, 100575, 215090, 200271, 126717, 204596, 85121, 68978, 34042, 20266,
    87414, 176407, 119844, 55217, 162036, 122457, 125944, 200819, 89641, 194315, 157192, 216973,
    275554, 123401, 115581, 91307, 60261, 6107]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [63801, 63844, 43029, 70594, 111627, 72, 23904, 32780, 31124, 23943, 23862, 63900, 205342,
    26174, 192577, 83695, 53882, 92407, 41279, 193269, 7623, 203654, 36007, 64072, 209, 139734,
    30823, 18705, 7521, 64088, 7370, 85646, 85121, 64099, 33519, 85548, 43700, 74837, 64227,
    47752, 69179, 131410, 649, 35544, 8625, 63953, 95970, 387, 24112, 121821, 7883, 35466, 74383,
    7733, 200271, 121793, 444, 181493, 79107, 47760, 70843, 100853, 31389, 29648, 24408, 215090,
    76513, 203728, 120480, 31198, 132949, 870, 84986, 34048, 85816, 176159, 79221, 77456, 68978,
    28035, 20266, 54485, 199829, 31393, 94860, 200281, 190246, 1477, 27779, 108537, 204596, 10834,
    203819, 152284, 226756, 12255, 188653, 12270, 42930, 48103, 176407, 48261, 85202, 198864,
    111327, 134816, 194398, 41456, 180523, 128112, 2093, 220054, 36609, 57680, 111688, 10684,
    206856, 48460, 242064, 169748, 2296, 28118, 11911, 10815, 9647, 56811, 79858, 162036, 251017,
    108592, 122457, 12105, 95035, 71204, 125944, 189982, 11209, 114606, 89641, 195750, 12528,
    12602, 177231, 25602, 194315, 28271, 173332, 140908, 212698, 94983, 25661, 157192, 216973,
    212817, 275554, 252968, 123526, 91307, 241297, 285018, 60261, 178606, 130610, 121470, 218719,
    6107, 116552, 221438, 278472, 68005, 288283, 6292]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [47282, 27181, 78732, 73522, 176195, 139722, 112801, 120431, 798, 200075, 48303, 187527, 134888,
    64725, 65407, 128050, 47524, 126717, 71641, 87414, 64618, 30534, 33520, 113489, 211362,
    131816, 24433, 36868, 89048, 169951, 128863, 109181, 44426, 66882, 140758, 66009, 3877, 66152,
    114124, 11835, 97892, 152808, 287016, 137991, 244520, 126774, 257014, 276274]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [181184, 27181, 170, 108253, 64220, 69546, 78799, 7564, 87347, 32930, 131816, 111676, 65892,
    122384, 71641, 64725, 87414, 30534, 48303, 74936, 216528, 109926, 44426, 66882, 177456, 66009,
    84122, 115239, 123401, 152808, 115745, 6369]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [181184, 47282, 27242, 27173, 42364, 78732, 176195, 139722, 70673, 100575, 108253, 182859,
    187527, 200075, 78799, 134888, 199540, 27223, 87414, 84960, 30534, 33520, 48303, 113489,
    21221, 216528, 9038, 87520, 27934, 109181, 77553, 44426, 66882, 140758, 178221, 152808,
    257014, 104098]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [181184, 47282, 42364, 78732, 170, 95956, 108253, 204512, 70673, 69546, 200075, 78799, 7564,
    69568, 87347, 216528, 199540, 187527, 111676, 28553, 58611, 87414, 211362, 74936, 87520,
    21320, 168279, 109181, 44418, 140758, 97052, 84122, 193282, 115239, 217132, 104098, 165805]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [31124, 23943, 27159, 35362, 70594, 107644, 27215, 127, 7370, 69546, 63900, 83695, 125775,
    53882, 180227, 120480, 43626, 127063, 85548, 183198, 33519, 7427, 180255, 107768, 149140,
    134957, 139734, 29642, 78762, 7521, 77043, 121793, 35470, 78814, 18705, 18869, 31389, 70673,
    108196, 85121, 233213, 64072, 43847, 47905, 68988, 43971, 106349, 54333, 142137, 27538,
    198864, 192643, 221993, 113534, 71751, 149165, 131410, 160866, 121884, 54044, 473, 69002,
    85172, 111912, 1261, 113562, 32930, 74369, 225921, 189480, 246004, 154519, 109489, 100105,
    259751, 125789, 31494, 48365, 74936, 76515, 203727, 26345, 84961, 45684, 1110, 132809, 94705,
    70843, 118388, 79221, 110850, 19164, 231468, 216068, 64519, 109014, 71659, 150747, 128731,
    19733, 100751, 70782, 79131, 107797, 64714, 74956, 182973, 118378, 85730, 118363, 30437,
    31393, 43204, 19447, 218919, 127534, 189372, 88359, 48210, 113634, 257355, 1027, 131434,
    199520, 54732, 69651, 254216, 55505, 30618, 48638, 37035, 101984, 11950, 36300, 64980, 210892,
    161389, 155491, 45538, 161490, 199999, 235452, 94878, 77456, 175004, 76240, 72160, 55908,
    2296, 151775, 260086, 79260, 177275, 230861, 197488, 46614, 142576, 66458, 151956, 48819,
    211226, 114562, 45917, 48460, 21320, 55246, 171459, 56002, 246610, 199840, 109635, 1848,
    109514, 36935, 79454, 36987, 163830, 216634, 24594, 106709, 108471, 176638, 169981, 238544,
    79892, 49422, 66590, 65892, 235105, 41502, 3594, 159984, 231501, 102493, 180660, 121064,
    194315, 80601, 140908, 85981, 122200, 142161, 220054, 24727, 65577, 79745, 49096, 128143,
    49958, 42890, 92696, 156761, 75127, 11977, 152284, 94164, 50649, 72443, 145329, 50141, 28027,
    254779, 200752, 44418, 154790, 209935, 56401, 11190, 30636, 4010, 200643, 175031, 49662,
    121002, 136837, 212656, 172904, 3677, 72681, 266412, 190326, 136189, 97005, 94957, 218444,
    142216, 199608, 44745, 74236, 142236, 22079, 136692, 173332, 3866, 10589, 37964, 127946,
    246136, 140388, 3923, 242428, 12878, 94794, 161452, 55198, 142811, 101356, 49072, 164618,
    212190, 20615, 108592, 98922, 248034, 69496, 195723, 206294, 111417, 13029, 119866, 76568,
    163924, 50414, 149504, 75349, 28715, 49677, 122179, 145725, 122304, 89541, 2698, 28759,
    149694, 126511, 31731, 109787, 112361, 69922, 72690, 277822, 207038, 41806, 161951, 114554,
    97052, 67035, 25602, 66123, 57501, 84865, 57557, 93184, 49742, 102646, 11812, 78555, 131762,
    11835, 57654, 135623, 219849, 55964, 176741, 113347, 9313, 86196, 28491, 77373, 74522, 114398,
    11207, 198924, 37294, 72077, 72244, 145832, 203866, 21012, 290425, 215974, 93294, 244383,
    292289, 115046, 201158, 283732, 254663, 195939, 212817, 13497, 59237, 160153, 210734, 244805,
    259097, 129728, 250409, 278832, 137254, 244837, 288935, 38535, 244867, 72979, 81047, 178004,
    239875, 288385, 14129, 206137, 91215, 146452, 291693, 231328, 205810, 78028, 242534, 244489,
    241297, 230953, 123635, 111152, 123667, 81450, 60261, 248296, 254411, 282547, 205860, 185335,
    192935, 199490, 38837, 263668, 103210, 263365, 219919, 75751, 244953, 78085, 263595, 248369,
    246766, 217338, 167117, 103331, 170826, 202079, 265156, 121221, 213172, 241408, 170973,
    158262, 250030, 5737, 292217, 39279, 175223, 124005, 5815, 146986, 130600, 25924, 277970,
    245130, 153127, 103644, 67738, 217409, 67807, 210342, 255105, 218719, 70297, 210771, 147101,
    23074, 245146, 5954, 255141, 246903, 208406, 245177, 130831, 165698, 224732, 241587, 15730]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [238419, 284260, 241673, 276692, 116729, 215420, 6235, 225511, 245187, 39739, 191967, 214693,
    193873, 270161, 68061, 104347, 16085, 124650, 292633, 39863, 220107, 260900, 280324, 247124,
    246391, 39966, 116948, 43005, 287043, 179074, 247649, 271890, 285906, 167361, 240464, 118943,
    202645, 107371, 240485, 70427, 239350, 113100, 283197, 208884, 228743, 202741, 131148, 224862,
    259421, 30162, 238399, 209033, 16726, 68270, 245280, 245312, 6955, 245328, 40354, 264455,
    245382, 156236, 118961, 73405, 73412, 159146, 250929, 234657, 110703, 225067, 243869, 251806,
    105214, 182194, 192244, 112751, 234781, 241898, 290008, 172420, 148358, 267711, 71478, 198956,
    203080, 204376, 245417, 161059, 53157, 243042, 17289, 192368, 148555, 285512, 236645, 91703,
    53279, 188498, 292109, 164699, 174650, 218010, 125351, 163290, 261842, 45388, 91871, 167808,
    83392, 203305, 167831, 148734, 281287, 175306, 218097, 198851, 245663, 274247, 203353, 239606,
    245683, 32693, 258055, 277569, 111075, 17705, 197331, 23606, 214119, 286356, 245727, 275485,
    163459, 266094, 245728, 163514, 203433, 163559, 204201, 169189, 92196, 262673, 141714, 244701,
    239679, 288643, 40999, 144003, 231295, 163649, 258842, 18239, 242063, 154471, 273601]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 32795, 45430, 7334, 70621, 23901, 27181, 111627, 41248, 180216, 182403, 64028, 64003, 85780,
    24112, 188545, 24032, 43654, 74837, 43678, 210549, 95970, 118311, 77430, 73637, 18916, 649,
    406, 47560, 134781, 54205, 64249, 70691, 108271, 85609, 457, 24631, 8739, 188236, 70749,
    106023, 8625, 54961, 79026, 180332, 64437, 200196, 54296, 215729, 708, 72110, 36421, 198298,
    64220, 33643, 78847, 1062, 73732, 199829, 128058, 181059, 107741, 220020, 8017, 1307, 45703,
    8238, 76578, 46818, 144254, 135084, 259673, 132640, 131779, 926, 107704, 24568, 182993, 1322,
    32849, 93803, 36462, 92515, 135179, 190497, 135402, 244559, 169588, 172538, 87569, 49867,
    49116, 72041, 171533, 100778, 64725, 168490, 48195, 956, 31175, 111327, 131637, 71720, 211201,
    10684, 183385, 169951, 128789, 79377, 74429, 171506, 149390, 3145, 140581, 242410, 204454,
    1927, 120608, 199584, 92934, 216693, 3353, 96416, 89416, 119384, 31667, 142832, 109549, 2797,
    160712, 142914, 177456, 13090, 67153, 70723, 190246, 24586, 181662, 216766, 10025, 199037,
    48913, 192811, 254433, 165500, 112180, 1810, 239813, 189028, 169455, 173400, 239846, 243156,
    154621, 95035, 56882, 232533, 75342, 200772, 154805, 154656, 12270, 2634, 118451, 80472, 3430,
    168608, 194048, 150780, 58088, 122342, 118471, 45900, 195738, 149520, 129250, 89694, 277129,
    57340, 206919, 37498, 12559, 235488, 140823, 90289, 173465, 37508, 220341, 85307, 90309,
    41837, 22082, 71308, 67075, 136726, 203893, 146154, 181243, 222063, 196075, 123064, 286010,
    123113, 183459, 273204, 292825, 245991, 94019, 207602, 241253, 132210, 102972, 248283, 287551,
    196340, 115745, 218633, 25838, 285406, 231795, 260443, 283626, 39176, 219964, 172359, 265181,
    275120, 185767, 39391, 263051, 183532, 246874, 230218, 208277, 15309, 196657, 217477, 147132,
    6107, 264544, 138163, 162560, 241641, 155216, 174194, 237662, 147596, 82367, 274897, 61854,
    158771, 116964, 244234, 52627, 29348, 213757, 62536]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [63801, 47228, 132559, 24025, 35405, 7390, 23982, 47270, 74400, 83, 205921, 113466, 43193,
    154497, 387, 134907, 111203, 135116, 68898, 118402, 33862, 1006, 71573, 94345, 36098, 131816,
    100861, 70704, 77095, 173134, 9964, 2341, 119118, 88889, 48273, 71912, 192639, 113489, 77038,
    9038, 183621, 163863, 76532, 197587, 28105, 206560, 211071, 111138, 10208, 122130, 121564,
    205800, 192691, 95078, 114402, 145775, 89734, 36827, 31002, 72998, 5101, 259912, 246197,
    103972, 258283, 239247, 233447]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [32759, 18385, 47228, 32780, 23982, 24025, 112801, 205921, 70644, 63958, 100505, 100424, 154497,
    36027, 43193, 113466, 88743, 226946, 19012, 111936, 71530, 1006, 47963, 131796, 131818, 19102,
    70704, 206399, 176407, 73556, 33520, 8351, 168950, 48577, 37636, 49147, 68935, 36403, 20298,
    19082, 100901, 64957, 227048, 200457, 163863, 176787, 177005, 195516, 149394, 206714, 87703,
    112964, 28570, 12133, 50265, 10351, 184407, 157677, 201694, 5101, 196719, 128462, 112708,
    42143]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [7324, 132559, 32780, 45747, 35405, 83, 47270, 170, 205342, 42381, 71524, 135013, 35993, 43590,
    68898, 206399, 54603, 18985, 64088, 94118, 7623, 85816, 71912, 36098, 121821, 111936, 30392,
    69179, 176407, 48261, 226946, 181493, 193623, 134793, 100861, 54926, 101091, 9647, 7564,
    20248, 48006, 87347, 24469, 9038, 173134, 101328, 206714, 10834, 120986, 99119, 133268, 78799,
    176159, 54021, 100798, 75072, 180523, 9509, 211071, 111138, 204596, 141918, 223145, 69855,
    162036, 121564, 12074, 205800, 122457, 50126, 156956, 100306, 128558, 200870, 215665, 177231,
    89734, 94465, 181123, 31002, 146260, 157677, 201694, 72998, 45038, 155001, 255055, 119490,
    51611, 230150, 185741, 261491, 276833, 239247, 258295, 16270, 165990, 42143, 275409]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [47228, 45747, 32780, 24025, 23982, 105, 76762, 170, 46795, 7386, 71524, 29670, 35993, 24250,
    100424, 135019, 131796, 128515, 85574, 68875, 126872, 168950, 134886, 7623, 73556, 64450,
    36403, 111203, 118402, 100853, 64088, 30392, 54884, 206558, 206714, 70704, 206399, 25031,
    85816, 176407, 54021, 20298, 98669, 226946, 193623, 64786, 209838, 216115, 211354, 21273,
    36888, 37636, 49147, 127249, 80535, 127927, 119118, 85587, 69568, 48143, 33520, 8458, 211553,
    75072, 19605, 101091, 149394, 204596, 112966, 134561, 56345, 50265, 10351, 21794, 95231,
    80147, 184407, 177231, 207344, 192925, 90984, 38547, 157677, 230043, 5101, 259229, 119490,
    280259, 51611, 276833, 242933, 258295, 158755, 29236, 52564, 128462, 112708, 42143]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32759, 47228, 68762, 18385, 35862, 23901, 32780, 27181, 182403, 105, 23982, 100424, 70644,
    41248, 68875, 24369, 68847, 43580, 71530, 53923, 85574, 24032, 24250, 78799, 118311, 27632,
    7633, 18772, 193623, 70691, 35585, 30304, 226946, 246101, 139823, 176475, 87398, 8351, 188236,
    78429, 113204, 26580, 70704, 199977, 32803, 36165, 74166, 31553, 108271, 168950, 1062, 73732,
    25031, 54021, 76578, 64957, 79026, 43095, 206399, 24631, 131796, 64466, 43868, 85587, 134886,
    69568, 48145, 8201, 128058, 176407, 200196, 54296, 111327, 36403, 20298, 19082, 135084, 19102,
    200323, 48143, 69285, 73556, 8017, 1307, 134816, 8238, 33643, 149190, 71929, 93803, 64653,
    149394, 204454, 206714, 72041, 49147, 38033, 199829, 85816, 77107, 33520, 956, 131637, 45703,
    24408, 87197, 222376, 199802, 144254, 211201, 211354, 165500, 176787, 48577, 242410, 132965,
    189948, 142563, 101376, 223144, 1927, 9210, 223389, 21449, 101520, 101556, 230943, 101625,
    239846, 240753, 87703, 220497, 31886, 216693, 95035, 89416, 171533, 184407, 67075, 24568,
    48273, 176285, 47940, 24586, 32849, 189159, 242821, 55395, 216142, 65496, 21273, 48564,
    112180, 111696, 128092, 239813, 189028, 214430, 25213, 169455, 36974, 88961, 43220, 199572,
    200609, 274626, 243156, 56268, 162036, 84818, 220411, 112964, 92934, 89295, 134561, 56345,
    127249, 200772, 28570, 50265, 28670, 2634, 118451, 80472, 86346, 3430, 164217, 132678, 96520,
    42598, 127927, 57340, 37498, 165539, 93996, 90289, 96990, 180485, 97017, 85307, 12815, 67153,
    287276, 282990, 99316, 157677, 273204, 173774, 226967, 285065, 230043, 241292, 162600, 256754,
    147437, 147551, 124507, 174194, 242933, 196719, 208604, 274897, 158755, 158771, 29236, 237770,
    128462, 148040, 228097, 62315, 112708, 42143, 189076, 219643, 99584, 162979, 93519, 243945,
    70508, 156574, 213972, 272580, 148623, 179582, 245968, 260072, 242010, 175359, 139634, 225353]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [45430, 105814, 45774, 112801, 19055, 24025, 88743, 68859, 134923, 85502, 181397, 47963, 225540,
    150343, 36027, 7625, 111936, 33972, 63958, 71666, 100505, 64725, 1006, 78847, 111627, 43193,
    131779, 77430, 926, 79146, 31175, 71720, 54835, 24438, 64588, 190497, 79961, 96024, 19012,
    113613, 79023, 227048, 108556, 244080, 152244, 98933, 95078, 100306, 151117, 244234, 93497,
    198112, 45357, 192546, 223354]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [7323, 45430, 105814, 47355, 112801, 19055, 24025, 68813, 88743, 68859, 33972, 47963, 181397,
    36027, 43641, 150343, 83708, 63958, 100505, 64725, 71666, 47387, 30366, 77430, 189865, 85931,
    926, 79146, 31175, 42511, 54835, 24438, 98776, 95078, 142972, 1006, 92573, 27693, 96024,
    119935, 7937, 19012, 226724, 79023, 227048, 46859, 98722, 66420, 69381, 181327, 49447, 98933,
    79961, 169823, 66777, 77408, 93228, 151117, 14443, 237648, 134308, 243911, 264079, 31092,
    222827, 198112, 269782, 192546]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [45430, 85609, 134923, 24025, 64088, 212313, 181450, 85502, 181396, 7623, 135019, 24112, 225540,
    71563, 87316, 27594, 35993, 46919, 29670, 74837, 85780, 107704, 18916, 839, 111627, 83708,
    131779, 31171, 113613, 31514, 135173, 190497, 204598, 28553, 136307, 77430, 96024, 926,
    108253, 181059, 182993, 64450, 7937, 54961, 227048, 206558, 140147, 37636, 181327, 244080,
    199584, 169823, 89905, 75342, 154805, 248050, 200827, 10351, 80535, 41837, 93228, 38547,
    241641, 258295, 244234, 52564, 29348, 117537, 159201, 98135, 192443, 244681, 29580]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [31140, 105814, 47355, 85609, 134923, 64086, 181450, 212317, 68859, 19055, 24517, 24112, 36027,
    71563, 181396, 100461, 150240, 47963, 27594, 64052, 29670, 83708, 100505, 43042, 85931,
    135019, 839, 33857, 30366, 131452, 131779, 64450, 71666, 150343, 98776, 136307, 47387, 46919,
    96024, 926, 31171, 194023, 42511, 113613, 24438, 54961, 46859, 140147, 161972, 3259, 37636,
    114237, 101594, 69381, 244080, 12075, 49447, 109408, 199584, 169823, 89905, 200827, 66777,
    28748, 184461, 90309, 77408, 111300, 93228, 147597, 213476, 250003, 219233, 82728, 264079,
    31092, 98135, 45357]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 181184, 32780, 23904, 45430, 7334, 70621, 105825, 76762, 170, 180216, 43590, 45624, 111627,
    74837, 95970, 29670, 30823, 71524, 64088, 85609, 7564, 42381, 181450, 69064, 188545, 35993,
    18916, 121821, 31445, 226946, 193623, 128674, 135019, 24657, 64028, 649, 8625, 209811, 204512,
    98669, 128515, 200271, 48261, 100853, 54926, 209838, 78799, 107741, 70921, 215729, 47560,
    24465, 47752, 69568, 73732, 199829, 85816, 176407, 108253, 182993, 64450, 78847, 132640,
    134886, 131779, 24627, 87347, 220020, 1322, 33311, 45703, 8894, 32849, 54961, 114137, 211201,
    135402, 101091, 140147, 37636, 1927, 31667, 20248, 48103, 168490, 107704, 24568, 190246, 956,
    111327, 194398, 79342, 244559, 135440, 65496, 36888, 171506, 165500, 36916, 55652, 242410,
    9092, 204596, 239813, 206714, 10834, 33695, 28553, 80043, 3353, 12247, 216589, 145400, 89416,
    171533, 58088, 129250, 57280, 69987, 46919, 48195, 926, 176159, 31175, 134816, 71720, 180521,
    195483, 216115, 134516, 46596, 10684, 83838, 55179, 109029, 149390, 9509, 211071, 149394,
    204454, 79284, 161989, 72041, 169455, 173400, 69855, 162036, 197623, 122457, 134561, 95035,
    177292, 87717, 75342, 200772, 120938, 154805, 166118, 156956, 200827, 12270, 96822, 10351,
    21794, 136508, 80147, 58124, 118471, 42624, 101792, 228594, 211463, 2797, 45900, 219056,
    89694, 277129, 140823, 177231, 90309, 41837, 22082, 100174, 219332, 172947, 222063, 128240,
    207344, 212912, 184941, 115381, 146260, 123113, 38547, 273204, 252914, 265674, 102972, 119490,
    115767, 218633, 264571, 178365, 170884, 110299, 22838, 51611, 185741, 158363, 5882, 278891,
    276190, 246874, 103655, 230218, 199152, 217477, 196674, 288797, 162600, 271869, 104098,
    174194, 213476, 158712, 158771, 217606, 244234, 52564, 237781, 128462, 272481, 6824, 198663,
    215616, 288440, 75962, 138509]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [32795, 132559, 47270, 72, 27181, 7324, 205342, 43678, 85780, 193269, 192577, 18985, 203728,
    43690, 64220, 34048, 54296, 7769, 64251, 198298, 69179, 100778, 70723, 1062, 77071, 48006,
    71740, 36462, 46818, 144254, 29855, 120986, 177456, 88889, 54021, 8017, 181493, 75072, 242064,
    189030, 9647, 227131, 56811, 12105, 50126, 232533, 96416, 86346, 80523, 95268, 21875, 2807,
    235488, 89734, 84122, 71308, 133315, 133051, 45038, 155001, 155902, 267966, 157970, 230150,
    130610, 183532, 156549]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [32787, 23982, 105, 27181, 46795, 23901, 41248, 182403, 43678, 64227, 181396, 134781, 24250,
    8458, 193383, 54296, 210549, 46819, 64786, 54884, 79026, 180332, 77430, 200196, 54021, 73556,
    33643, 169594, 49867, 145089, 127927, 85587, 33520, 8017, 8238, 76578, 36462, 144254, 21273,
    74429, 66369, 189028, 223144, 12105, 89295, 86346, 168608, 164217, 229748, 235488, 11576,
    86533, 85307, 253845, 266813, 259229, 248283, 265181, 275120, 183532, 141284, 29236]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [63801, 32795, 63844, 47270, 47282, 205342, 23862, 203728, 105, 78732, 72, 95956, 41279, 64227,
    34048, 19244, 7324, 203654, 43678, 26174, 69179, 29855, 26620, 203819, 226756, 58611, 193269,
    85587, 87414, 200281, 109874, 181493, 199540, 144254, 169748, 109181, 111138, 9647, 50126,
    56420, 198484, 2807, 21922, 84122, 201545, 123401, 45038, 155902, 201919, 230150, 178606,
    130610, 291523]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [32787, 23982, 105, 46795, 7324, 41248, 100505, 43679, 64227, 193269, 181396, 30304, 47630,
    95956, 26269, 189816, 192577, 203654, 193383, 181493, 54884, 1384, 71740, 210549, 46819,
    79088, 64786, 27594, 77071, 87414, 54021, 8458, 120547, 79026, 26620, 58611, 127927, 85587,
    8017, 119844, 194023, 24313, 8772, 77131, 19634, 129355, 3117, 169748, 66369, 184286, 109181,
    111138, 161972, 1874, 50126, 226756, 210662, 100265, 198484, 229748, 86533, 85307, 41566,
    253845, 266813, 201919, 181978, 60696, 39126, 205555, 265181, 287023, 130610, 156549, 141284,
    116374, 202608]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [181184, 68762, 23901, 32780, 35862, 23982, 111627, 46795, 193383, 100505, 45624, 64199, 95970,
    105, 170, 134923, 41248, 64088, 71524, 85609, 64227, 35993, 85574, 95956, 29670, 7564, 69064,
    24369, 43679, 78799, 181450, 30304, 181396, 64450, 47630, 47400, 320, 31445, 83708, 193623,
    199277, 24657, 85587, 210549, 135019, 209798, 204512, 8201, 32849, 98669, 24313, 226946, 649,
    200271, 74898, 200367, 69568, 206399, 7889, 113613, 31514, 77017, 27594, 43095, 200317, 1062,
    24631, 85816, 54021, 36403, 209838, 180384, 26582, 131452, 108253, 31171, 8894, 131796,
    199802, 54884, 54961, 31553, 120443, 43868, 134886, 73732, 176407, 77107, 54296, 47940, 32803,
    64786, 209811, 180377, 140569, 171533, 73556, 107741, 8017, 220162, 64653, 79026, 839, 211201,
    2093, 94892, 135695, 171510, 140147, 128092, 71060, 37636, 49147, 9853, 127249, 41781, 131779,
    46919, 926, 24560, 33520, 8458, 176285, 194023, 134816, 45703, 98776, 181662, 216142, 135440,
    206558, 21273, 134516, 101091, 36888, 48431, 71037, 119832, 10047, 66369, 112180, 9092,
    161972, 149394, 204598, 239813, 3259, 189030, 206714, 1874, 33695, 1927, 69381, 199572, 44247,
    244080, 154623, 197623, 101685, 89295, 30454, 114304, 56345, 28553, 100265, 169688, 28670,
    80472, 89416, 58054, 127927, 50859, 129430, 112117, 47104, 90182, 129250, 219056, 257396,
    57296, 246583, 57340, 229748, 11591, 86533, 22082, 190254, 7945, 163863, 135657, 65496, 79724,
    101441, 9509, 165500, 36916, 79284, 223144, 140194, 42528, 101556, 94813, 250164, 101594,
    106734, 29984, 159951, 69855, 162036, 84822, 199584, 31886, 89905, 120028, 232533, 200772,
    262765, 49525, 127608, 248050, 152114, 200827, 10351, 164217, 95231, 80147, 42598, 41511,
    228594, 128553, 211463, 46134, 149520, 195750, 102437, 93996, 140823, 122424, 136640, 96990,
    180485, 97017, 177231, 86526, 57454, 85307, 90309, 41837, 142712, 33801, 59184, 222063,
    128240, 207344, 212912, 192925, 253845, 123194, 266813, 38547, 157677, 226967, 289415, 259229,
    248283, 229036, 14703, 203993, 153056, 181978, 115961, 22838, 51611, 260689, 5850, 185741,
    5882, 278891, 276190, 237541, 103655, 138005, 116375, 196657, 285042, 162560, 162600, 258282,
    213476, 6257, 186272, 213523, 274897, 258295, 158771, 29236, 132510, 244234, 52564, 237783,
    128462, 6824, 198663, 111565, 236438, 259797, 288440, 196925, 131167, 138509, 208915, 219233,
    104925, 228097, 189076, 105106, 271725, 99584, 105226, 264079, 156574, 98135, 278778, 256132,
    68541, 280199]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [32759, 7, 32787, 18385, 182403, 47355, 27181, 70704, 225540, 64052, 18916, 188545, 26269,
    25031, 128515, 128674, 74837, 200196, 149190, 181059, 107704, 111327, 131637, 190261, 76578,
    48577, 48645, 42511, 87197, 139823, 93803, 108271, 244559, 211354, 242410, 145089, 204454,
    161556, 72041, 28157, 239846, 95035, 75342, 210682, 86346, 58659, 165539, 173465, 273204,
    29296, 62315, 133659]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [32759, 47228, 18385, 31140, 47355, 19055, 70712, 150240, 18916, 128079, 36027, 26269, 149190,
    74166, 64052, 100461, 24517, 43042, 96024, 27632, 25031, 26728, 111327, 131637, 87197, 76578,
    8351, 199977, 79088, 219027, 48577, 242410, 189948, 101376, 28157, 21449, 109408, 169823,
    48145, 85931, 1307, 42511, 64957, 93803, 108271, 132965, 1899, 101520, 274626, 240753, 210662,
    86346, 58659, 84093, 58418, 147551, 147597, 233306, 273917, 62315, 219643, 258006]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [32759, 7, 32787, 23904, 45769, 105814, 30823, 47355, 42381, 192577, 26269, 43590, 18916,
    149190, 77131, 74837, 18851, 74708, 31637, 107704, 128515, 128674, 128043, 79088, 19634,
    244559, 204455, 48653, 80043, 58611, 188545, 41587, 199829, 216115, 129355, 184286, 161556,
    72041, 127588, 227131, 87717, 75342, 210662, 2797, 229865, 173465, 100174, 207455, 273204,
    29296, 138717]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [32759, 18385, 105814, 31140, 47355, 183665, 74837, 19055, 188545, 74708, 150240, 18916, 200229,
    128079, 30350, 36027, 26269, 65433, 149190, 205747, 64052, 100461, 24517, 42511, 87197, 64957,
    35489, 83731, 41587, 77425, 25031, 190261, 128515, 128674, 77131, 19634, 28088, 31549, 219027,
    132965, 204455, 48645, 80043, 96633, 43580, 48145, 85931, 87347, 24586, 64531, 24264, 55428,
    211354, 129355, 76308, 195515, 56701, 36945, 127588, 28157, 101520, 199858, 110947, 198329,
    109408, 211916, 210662, 86346, 211932, 73825, 207455, 147597, 134723, 208981, 289427, 214064,
    163439]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (3, 3, 5) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (3,3,5) (7,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (3,3,5) (7,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (3,3,5) (5,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (3,3,5) (5,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (3,3,5) (7,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (3,3,5) (7,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (3,3,5) (5,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (3,3,5) (5,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (3,3,5) (7,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (3,3,5) (7,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (3,3,5) (5,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (3,3,5) (5,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (3,3,5) (7,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (3,3,5) (7,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (3,3,5) (5,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (3,3,5) (5,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (3,3,5) (3,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (3,3,5) (1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (3,3,5) (-5,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (3,3,5) (-7,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (3,3,5) (-3,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (3,3,5) (-1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo5.R07.PosZ
