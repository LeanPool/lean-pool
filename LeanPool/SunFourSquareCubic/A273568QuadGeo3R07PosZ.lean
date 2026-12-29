/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R07Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R07.PosZ
/-- Packed bitset 0 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask0 : Nat := sunMask% [
  "d9bff5b9bf5fb9bfffffffff9bfff5g10/7799ff55bfbf7799ffd5ffff55fbbff7f9ff57bfbff5ffffff99",
  "bf55ddbf55ffffff8a2f01fe6f4fba2ff38aaf81df6ffdffffffeb2fa38a2f11ae2f119bff11ffffd98a2f",
  "f5fa2f43fa2f21ceff579f3f019e2f03ffffff882f09b86f0fba2fff88af81c9fff1ffffffaa2f2f993f11",
  "fc6f11ffffffff7f55fffffff82f63a82f01cc7f47983f019dbf1fffffffbaaf33b82f5fb9aff1b8ff91bb",
  "2ff3g12/b86f11fc6ff5b9ff11ff3ff1ba6ff5fdff57b82f11fc7f57ffffffbe2f15ffffff882f01bc2f0f",
  "b86ff188ff89892ff1ffffffbb3f33a86f31ac2ff1bbff33ffff518aaff5fa2f6ff82ff1ffffffba3f239d",
  "3f15ffffffdd7ff5fd3f9fbb3ff399bf91993ff1ffffffbb3fb3993f919d3fffbbffb3ff7fd5df7ffffb7f",
  "dfbb3fb3ffffff997f91bf3fb3ffffff882f81bc2f4fdc6ff788afc19d2ff1ffffffaaaffba82f118c2f11",
  "99ff11ff7ff59bbffff82ff3a83f01cc7fc7dc7f45ae2f27ffffff8a2f05ba2f1ffa2ff78aaf959b2ff5ff",
  "ffffbb3f3f8aff1f8e2f1ffbff15ffff758b2ff5fa2fcfffffffce7f479a3f0dae2f05ffffffae2ff7baaf",
  "ffbe2ff3g18/aa2ff3aa2ff3ae2ff3bbfff7ff3ff7aa2ff7fa2ff3aa2ffbee7ffffe7ff7ae2ff3g12/ba2f",
  "0fba2ff1baaf81effff5ffffffaa2ff7af2f15ff6f55ffffffffbf51bb3ff5fa2fcfaa2f09ee7f47ba3ff1",
  "g12/9f3f51bf2fffff2ff18fafcf8f2ff1ffffffbf3f738f2f51ff2f71ffff51ffff599f3ff5ffafebaf2f",
  "41cf7ff79f3f418f2f51ffffffd93f11b93f1ff97ffffdffdf99fff1ffffffbbbf3fdd3f91ffffffddff5d",
  "ff3f519f3ff5f9ff53f93f11fd7f57997f359d3f51ffffffff6fcdbfaf0f982ff988af99a92ffbg12/886f",
  "199d3f1999ff19ffbf79fa2ffdfc6f4bffffffcc7fff983f0d8f2f0fffffff8faffbf8af8f98affbf8af8b",
  "a9affbffffffaabfafa8af9b8caf9f9bffbbffffff8aaffff8afebaaef8bccffcfbaffab8caf8bg114/efa",
  "fabbf2f0ffaaff988af918d2ff1ffffffaa2f23882f118e2f1199ff11ff3f518aaffdf92fc3a82f01cd7f5",
  "f9abf89afafabffffff9fff69ff6fef9f3ff9ffffff9f2ff9ffffffbf2f6fffffffbf2f7dffffffff7f7b9",
  "faffdff2f6fbfaf69ff7f7f9fff6d9f2f6bg114/af6f63ffffffbfeffbafefe3af6ffbffffffef6f63af6f",
  "73g14/7f73af6ff7ffefebaf6f6fff7ff7bf7ff3af6f63ffffff8c2f01b82f0f98fff188ff81ab2ff3ffff",
  "ffab2f23cc6f558c2f1399ff11ff3f518a2ffdf86f43bb3f3bcc7f47983f01ae2f27ffffff88fff1b8ffff",
  "98fffff8fff18dg10/aaffffacfff18cfff5g11/18afff5f8fff3a9fff3ccffff9ffff1fdfff1g114/993f",
  "11ffffff9f3ff1ffffff99bff9ffffffbb3f3bf97f1f9d3f9599g10/df3ff5f93f53bb3f73ff7f77d93f11",
  "g12/d8aff9b82f0f986ff19faf91g18/982f919c2f1199fff5ff3f599a2ffff82f43f82f41dc7f67g24/ba",
  "3f8f983ff1c8bf81893ff1ffffffafbfe39b7f918dbfd19bfff1ff3fd18f3ffffcffc7f83f81cc7fc7g18/",
  "8a3f01ba3f0f9a3ff1aabf81g13/a7f23ffffff8ebfb99fff11ff3f51cf7ffdfabf43aa7f01ceff479a7ff",
  "18f3f01g12/b82f1fba2fff88af99fb2ff7ffffffaa2f338a2f11cc6f55ffffffff3f51ff2ff5fc6f53a82",
  "f11cc7f579f3f11g14/2f0ffa6f2ffa2ffffaaf8ffb2g10/a2f2fff6f1fff2f7ffbff1fff3f5fff2ffffa2",
  "f6ffa2f0ffe7f4ffa3f0ffe2fffffffff882f43b86f4ffa2ff7d9bfd1c92ff1ffffffaa2f63ffffff8caf5",
  "19dffd1ff3f51fffffff82f43acff41ffffff983f41g12/993f11b97f3f993ff9f9ff91993ff1ffffffbbb",
  "f33dd7f5fffffff99ff11ff7f519bbff5f93f53b9ff53dd7f57993ff19d3f19ffffff"]

/-- Packed bitset 1 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask1 : Nat := sunMask% [
  "99bff5b9bf5fb9bfffffffff9bfff5g10/7799bf55bfbf7799ff55ffff55bbbff7f9bf57bfbff5ffffff99",
  "bf559dbf55ffffff8a2f01fe6f4fba2ff38aaf81df6ff5ffffffab2f238a2f11ae2f119bff11ffffd98a2f",
  "f5fa2f43fa2f21ceff579f3f019e2f03ffffff882f01b82f0fba2fff88af8189fff1ffffffaa2f2f993f11",
  "fc2f11ffffffff7f55fffffff82f63a82f01cc7f47983f019d3f1fffffffba2f33b82f1fb92ff1b8ff91bb",
  "2ff3g12/b82f11fc6ff5b9ff11ff3ff1ba2ff5fdff57b82f11fc7f57ffffffbe2f15ffffff882f01b82f0f",
  "b82ff188ff81892ff1ffffffbb3f33a82f31ac2ff1bbff33ffff518a2ff5fa2f6ff82ff1ffffffba3f239d",
  "3f15ffffffdd7ff5b93f9fbb3ff399bf91993ff1ffffffbb3fb3993f919d3fffbbffb3ff7fd5df7ffffb3f",
  "dfbb3fb3ffffff993f91bf3fb3ffffff882f01b82f0fdc6ff788af81992ff1ffffffaa2ff3a82f118c2f11",
  "99ff11ff7ff59b3ffff82ff3a83f01cc7f47dc7f45ae2f27ffffff8a2f05ba2f1ffa2ff78aaf959b2ff5ff",
  "ffffbb3f3f8aff1f8e2f1ffbff15ffff758b2ff5fa2f4fffffffce7f479a3f05ae2f05ffffffaa2ff7baaf",
  "ffba2ff3g18/aa2ff3aa2ff3ae2ff3bbfff7ff3ff7aa2ff7fa2ff3aa2ff3ee7ffffe7ff7ae2ff3g12/ba2f",
  "0fba2ff1baaf81effff5ffffffaa2ff7af2f15ff6f55ffffffff3f51bb3ff5fa2f4faa2f01ee7f47ba3ff1",
  "g12/9f3f51bf2fffff2ff18fafcf8f2ff1ffffffbf3f738f2f51ff2f71ffff51ffff519f3ff5ffafebaf2f",
  "41cf7ff79f3f418f2f51ffffff993f11b93f1ff93ffffdffdf99fff1ffffffbb3f3f993f11ffffffddff55",
  "ff3f519f3ff5f9ff53f93f11fd7f57993f359d3f51ffffffff6f4dbf2f0f982ff988af99a92ffbg12/882f",
  "199d3f1999ff19ff3f79fa2ffdf82f4bffffffcc7fff983f0d8f2f0fffffff8faffbb8af8f98affbf8af8b",
  "a9affbffffffaabfafa8af9b8caf9f9bffbbffffff8aaffff8afebaaaf8bccffcfbaffab8caf8bg114/afa",
  "fabbf2f0ffaaff988af91892ff1ffffffaa2f23882f118e2f1199ff11ff3f518aaffdf92f43a82f01cd7f5",
  "f9abf89afafabffffff9fff69ff6f6f9f3ff9ffffff9f2ff9ffffffbf2f6fffffffbf2f7dffffffff3f7b9",
  "faffdff2f6fbf2f69ff7f7f9fff6d9f2f6bg114/af6f63ffffffbfeffbafefe3af6ff3ffffffaf6f63af6f",
  "73g14/7f73af6ff7ffefebaf6f6fff7ff7bf7ff3af6f63ffffff882f01b82f0f98fff188ff81ab2ff3ffff",
  "ffab2f23cc6f558c2f1399ff11ff3f518a2ff5f82f43bb3f33cc7f47983f01ae2f27ffffff88fff1b8ffff",
  "98fffff8fff189g10/aaffffa8fff18cfff5g11/18afff5f8fff3a9fff3ccffff9ffff1fdfff1g114/993f",
  "11ffffff9f3ff1ffffff99bff9ffffffbb3f33f93f1f9d3f1599g10/9b3ff5f93f53bb3f73ff7f77993f11",
  "g12/98aff9b82f0f982ff19faf91g18/982f119c2f1199fff5ff3f519a2ffff82f43b82f41dc7f67g24/ba",
  "3f8f983ff188bf81893ff1ffffffaf3fa39b3f918d3f919bfff1ff3fd18f3ffffcffc7f83f81cc7fc7g18/",
  "8a3f01ba3f0f9a3ff1aabf81g13/a3f23ffffff8ebfb99bff11ff3f51cf7ff5fa3f43aa3f01ceff479a3ff",
  "18f3f01g12/b82f1fba2fff88af91fb2ff7ffffffaa2f338a2f11cc6f55ffffffff3f51ff2ff5f82f53a82",
  "f11cc7f579f3f11g14/2f0ffa2f2ffa2ffffaaf8ffb2g10/a2f2fff2f1fff2f3ffbff1fff3f5fff2ffffa2",
  "f6ffa2f0ffe7f4ffa3f0ffe2fffffffff882f43b82f4fba2ff799bfd1892ff1ffffffaa2f63ffffff8c2f5",
  "199ff51ff3f51fffffff82f43a8ff41ffffff983f41g12/993f11b93f3f993ff1f9ff91993ff1ffffffbb3",
  "f33dd7f5fffffff99ff11ff3f519b3ff5f93f53b9ff53dd7f57993ff19d3f11ffffff"]

/-- Packed bitset 2 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask2 : Nat := sunMask% [
  "g40/7g32/dff5g17/5ffdff5g122/eg17/dg12/bg34/d7g10/e7g10/dg10/bfafffbeag10/cffffffag39/",
  "befffffdg24/efffffffffafefafbeag15/8d2g31/bffffffffefffffe6g16/effafbdffdg15/bg15/bd3g",
  "11/bfbg17/bg15/7g16/d7f9fbg126/eafffffffffdeffff9f2g11/bfffffffffdg17/bfffffff6fffffff",
  "ffde7ffffe7fffbe6g11/3fffffag28/eag28/efffffeeg11/7g11/6g16/eg11/eg53/effeg14/eg18/bff",
  "fbfeg13/cfag41/bfffffffffeg15/bfcfbfffdfffffffff3fbg19/bdg12/bfbg17/5g17/5g14/dffbfdd7",
  "f5g13/bg12/cfffffdg22/dfffdfffff9g14/cff4g14/cg16/afag21/bfbg10/effefffffffdfff9fffffb",
  "g14/eefeg139/efffafbg41/efffffffffbfffffffbg21/7fffffffbfffefffffffbg23/9fbg39/bffffff",
  "f7g11/7fffffffff9f7g225/bfbfbg33/bfbg17/dfffffffbg17/ddffffffbfbfbg17/beg11/cffffddg11",
  "/eg28/bffffffdg11/cg11/dg142/9dbg21/dg27/5g11/7ffdff9g35/dg25/dg18/efffffdff4ffffffffd",
  "ff6g38/effcg15/bfeg11/dg13/afffffffffcffffffffcffeg21/3faffebg10/effdg17/7g11/bfffff7g",
  "14/effcg11/6ffe7fffffffcg26/effffffbg11/bf3fffffffdg36/eff7fffbf3g15/6g23/6g47/6g11/7g",
  "11/6g11/bg34/eafeg32/eefcg14/cffdg35/dg35/9g27/7fffff3fffff7fdfffffff"]

/-- Packed bitset 3 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask3 : Nat := sunMask% [
  "g73/dff5g17/5g128/eg65/d7g10/e7g21/bfbfffbeg18/bg39/befffffdg34/afefefbfag15/8f2g67/bg",
  "38/d3g13/bg17/bg15/7g17/7fbg128/eag15/bf3g47/eg10/e7g23/7fffffag28/eg29/eg18/7g28/eg65",
  "/effeg37/bfeg15/bg41/bfffffffffeg17/dg15/7g22/dg32/7g17/dg14/dg22/bg18/dg47/cff6g14/dg",
  "16/afbg21/bfbg10/effefffffffdfffffffffbg14/effeg139/efffefbg41/efffffffffbg29/7g19/bg2",
  "3/bfbg39/bg605/9fbg21/dg27/5g11/7fffffbg61/dg18/efffffdff5ffffffffdff6g41/eg17/eg25/bf",
  "ffffffffcffffffffcffeg23/effeg65/effcg11/eg59/7g47/7fffbf3g15/eg23/eg154/effcg14/dffdg",
  "99/7fffff7g15/"]

/-- Packed bitset 4 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask4 : Nat := sunMask% [
  "g73/dffdg20/dg125/eg17/dg47/dg11/eg11/dg10/bfaffffeg11/cffffffag39/befffffdg24/eg11/ef",
  "efffbg49/bg15/eg19/efbfffdg15/bg15/bfbg13/bg17/bg37/bg127/bg15/9fag39/bfffffffeg21/bg1",
  "9/bg29/bg28/eg47/eg11/eg53/effeg14/eg22/bg15/efbg41/bfffffffffeg17/cfbg13/bg21/bg13/bf",
  "bg73/bg12/eg38/bg14/effeg14/eg16/bfbg21/bfbg13/eg11/bfffffbg14/eeg145/efbg41/eg47/bfff",
  "eg31/9fbg39/bg257/bfbg35/bfbg44/dg41/dffffddg40/bffffffdg23/dg142/9dbg49/dg53/dg44/eff",
  "fffdffcffffffffdffeg38/effeg17/eg25/efffffffffeffffffffcg26/effeg11/eg53/effcg11/effef",
  "fffffffcg117/eg23/eg47/eg23/eg11/bg35/efeg33/efeg131/dfffffff"]

/-- Packed bitset 5 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask5 : Nat := sunMask% [
  "g73/dff5g17/5ffdg125/eg17/dg12/bg34/d7g10/eg11/dg10/bfafffbeag10/cffffffag39/befffffdg",
  "24/efffffffffafefafbfag15/8f2g31/bg15/6g19/bfbfffdg31/bf3g11/bfbg17/bg15/7g17/7fbfbg12",
  "6/eag10/effffbf3g39/bfffffffeg10/effffff7fffbf6g11/3fffffag29/bg28/eg30/6g16/eg65/effe",
  "g33/bfffbg15/efbg41/bfffffffffeg17/dfbfffdfffffffff3g21/bdg12/bfbg50/dffffddff5g13/bg1",
  "2/efffffdg47/cff4g14/dg16/bfbg21/bfbg13/eg11/dfffffbg15/efeg139/efffafbg41/eg17/bg21/7",
  "fffffffbfffefffffffbg23/9fbg39/bg29/bg354/dfffffdg40/bffffffdg166/9dbg21/dg27/5g11/7ff",
  "dff9g35/dg25/dg18/efffffdff5ffffffffdff6g38/effeg15/bfeg11/dg13/bfffffffffcffffffffcff",
  "eg23/effeg11/eg53/effcg11/6g11/eg47/7g47/7fffbf3g15/eg23/eg47/eg23/eg85/eg123/3fffffff",
  "dfffffff"]

/-- Packed bitset 6 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask6 : Nat := sunMask% [
  "g29/dg13/bffddg19/bbfffffff5g15/bf5fffff7g117/3ffbfcg21/1g13/dbffffeg23/c6ff7fdfff5fef",
  "fffffbffffdg10/bfbf3fb9bfffffffffb9ff9fff3ff3g12/b9ff9bg10/7fffffffbb7ff5fdff57ff7f77f",
  "f7f77g10/d5ffffffaf2fabbfafag13/8f2g14/7g26/aff7ff6fefff3g11/7fbfff7fdg14/dg16/bf3ff1f",
  "fffffffbfb3fdffddg10/bfffffffdfffffff7fffbf3fb7fffffffdff9fff7ff7g114/efffffbaag15/bf3",
  "ff7ffffffbbbfffffffffeeg16/ab2ff7faeg10/e7ff7fbfffffe6ff7ffffffef2fffffag27/eaafffffaf",
  "fbeefffbg12/ea2ff7feeffffbbfffee7g11/6ff7g13/eg16/effff7g11/7eg28/7feffefffff7fffff77g",
  "20/bffbbg11/bfbfffbffff9ffffffbfbfffffffddfffffdg12/bfbffdffffffbfbg13/dfffffddfffffff",
  "f3fbfbfffbg13/9ffff1ffffffbbbfbfdfbfb9g10/7fffffffbffff5fbff57ff3f15fd7ff7f97fbfddff5d",
  "g10/efbfff2ffffffff9ffbbfffffbg12/8fff9bddffddg13/bfffdfcff4ffffffffcfffff9ff3g13/afbf",
  "fbg13/dffffafbffbfffffffabfefa8ff9bfcffdfffffbfffffffcffffffaffeg139/efffafbfff2ffffff",
  "f8ffffbg18/cfffffcfffffffff7g23/17ffff7fffff9fffffefffffffbffffbffeg15/9f2ff9ffffffffe",
  "g14/dg12/9faffdffffffbfbg15/df6g573/9fbfffffffffbfbf7fffffffddffdfdg11/df7ff7ff7f57fff",
  "fffff7f77fd3f5g20/cff6fffffffdfffdg19/dcffdfddfffddg12/eg14/55fcff6g25/bfffafffffffcff",
  "f8bcffff5ffffffafffe79fffbbcdffd9g22/cffdff9fecffe7g18/efffeffeffefffffffefffdg17/efff",
  "ffffcefffddg11/cffffffeffcfffffdfefffefffffffdfffedg12/baafbfffffffafbfbbg12/ebafbfffa",
  "f99dcffddg19/cefdffdffddfcffffffbf9g15/6ffffbg12/efffff6g10/befffffeg23/6g10/b7fffff7f",
  "fffb7fffff6g16/aff6ffffffff9bfdbg13/bfffbg31/9ffcg14/9ff5g35/dg18/7ffffdg24/7fffff7fff",
  "fd7fffff7ff7fffff7fddffffff"]

/-- Packed bitset 7 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask7 : Nat := sunMask% [
  "g46/dg21/bfffffff5g15/bf5g128/cg35/dbg28/d7ffffdfffffeg22/bfbffffdbg33/bdg22/bffffffdg",
  "34/afefefffag15/9f2g47/6fffffbg13/bg20/dg32/bfffffdg11/bg23/bg11/bg121/effffffeag15/bf",
  "3g11/bfffffffffeg17/ef7fffffeg10/e7g23/2fffffag28/eafffffag22/eg12/bfffff7g28/eg16/eg1",
  "7/eg30/effefffff7g49/bg21/dg19/bg27/dg55/dg15/7g17/dfff7f5ffd7ffffdg58/8fff9fffffdg20/",
  "cff6g14/dg16/afbg21/bfbg10/effeg11/dfffffbg14/effeg181/dfffffdfffffffff7g29/7fffffdg13",
  "/bg23/bfbg39/bfbfffffffffbfbg591/9fbg21/dfffffdg11/df7fffffff5g11/7g61/dcffdg20/eg14/5",
  "ffdff6g41/eg17/efbfffbfffffdg23/cffdff9ffcffeg26/eg65/effcg11/eg57/bfbg44/effffffbfbg1",
  "5/6g23/6g41/7g46/eg65/dffcg14/dff5g59/dg35/dfffffffff7g15/"]

/-- Packed bitset 8 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask8 : Nat := sunMask% [
  "g46/dg20/bg26/5g164/dg35/dg28/bfff7g13/bg47/bbg14/7fffff7g19/ag23/9g123/bffdffdg11/bg2",
  "3/bg11/bg121/eg47/eeg16/eg18/eg154/eg101/bfffffbg21/dg19/bg11/bg15/dg37/dg17/dg15/7g23",
  "/5ffdfffffdg20/eg14/bffbg19/9fff9ffdffdg38/dff3g13/ag23/eg15/efffffdfffffdfffffbg239/7",
  "fffff7fffffdg13/bg23/bg41/bg11/bg593/9g15/7g13/dg11/dg21/7g68/dffffdg12/eg14/5ffcff6g3",
  "7/efffafcg21/bffdg29/dffbfecffeg59/effffffffeg38/eg37/eg17/ebffbffffffffeg35/effffffff",
  "bg50/bg164/5g59/dg35/dg25/"]

/-- Packed bitset 9 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask9 : Nat := sunMask% [
  "g94/5g206/eg22/bg65/bg41/afffag19/8f6g65/7fbg37/bf7g13/bg17/bfffffffdg27/9g206/eg24/7g",
  "34/eg29/eg172/bg41/bg27/dg15/7g21/bg15/bg17/7g32/dg101/cfffffdg16/ag23/bg15/eg11/dffff",
  "fbg157/eg47/cfffffffff7g29/7g19/bg23/bg13/eg27/bg605/9g29/dg11/df7g19/7g67/dfffffdg30/",
  "dff6g41/eg17/eg11/dg32/cffeg23/eg83/eg59/bfffffffdfffdg32/dffffffff9g215/5g105/7g15/"]

/-- Packed bitset 10 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask10 : Nat := sunMask% [
  "g29/dg13/bffdg20/bg26/5g126/bg23/1g13/dg35/dfff5g67/dffdg61/affffbg18/8g107/bffff1g10/",
  "bfffffddg10/bfffffffdg11/bfffb7g10/9g121/eg28/7g18/eeg16/eg18/efff7g150/effff7g59/7g42",
  "/bg11/bfffffffffdg19/bg11/bg15/dg37/9g11/bbffffdffff9g18/bg16/5fdfff7fdg20/eg37/bfffbg",
  "38/cfffff9ff3g37/effffbg10/eg11/dfffffbg205/dfffffffff7g23/57ffff7fffffdg13/bffffbg18/",
  "bffffbg48/bg593/bg29/dg11/dg21/77g67/dffffdg27/55fdff7g41/eg19/9ffffbcdffdg26/dff9ffcf",
  "fe7g67/eg32/dfffffeg56/bffbfffffffdcffdg32/cffffffff9g92/bg11/bg110/5g59/dg35/d7fffff7",
  "g18/"]

/-- Packed bitset 11 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask11 : Nat := sunMask% [
  "ffffffbg17/9g15/7f9dff7fbfffffdfffffffff7ffffffffdff7g19/ddg14/affeg11/eefefff6g11/7ff",
  "ffeffffffeg16/efffffeeg10/effffff7f6ffe6feffffffffeffaffeg11/eefeffdg12/7fbffdff3fffeg",
  "22/d7g10/eff6fffffeffdg10/bfffffbeg11/cffffffeg16/dg10/bg11/befffffdg11/eg12/effffffff",
  "fafffag17/ef8f6g15/efffffafffffffffbfffffffbfffffff6g17/7fef9g13/7g21/bf7g11/7fbffffff",
  "fbfffffbfffbfff7g11/7g17/7fffbf7g13/bg14/dffff9dg16/bdffbfffffff9fff3fffffffbffffffdg1",
  "7/dff7g15/7fag15/efff9feg11/7fbfbfff3fbfffbfffff3fffff7fbfffffffefeg11/6fff7f6fbf6feff",
  "fffffae7fffbg31/7fffeeg10/bfffffff7fffeeffffff7g16/e7fffbe6g16/eg11/effeg23/7g26/effeg",
  "14/eg18/7fffbg13/efefbf7g11/7f7fafff7fffeg13/7fbfffffffffeg15/7f6fbg13/7g21/bg15/bg23/",
  "7g11/7g21/7g15/bg12/cffffadg16/8fff7fffffff9fffbfffff7ffffffffcg11/dfffffcg16/bg23/bg2",
  "3/bfefbf9fffbg15/efeg11/eg127/efffefbg31/7f3fefff7fefffbfffffffff7g25/7fffffffbfffefff",
  "ffffbg23/bf7g11/7f7g25/bfffffff7f7g11/7fffffffbg121/7g35/7g23/7g11/eg23/7g13/bg21/eg11",
  "/7fbg17/bfff7g35/6fffffffffbg18/dffffddg16/bdffffbg17/bffffffdg23/dg118/bf7fbg19/9dg14",
  "/bffdff7fbfffff9g33/7g25/bg35/9cffbfbfffff9fffffffff7fbffffffdff7ffffffffdff6g26/eg11/",
  "effeg19/bg23/affffffcffeffffffffcffeg20/e7feffeg30/7g15/dfff7fff7fffeffffffeffeg11/6ff",
  "e7fffdf7feg27/efffffeg13/bfffff7g47/7g17/bffeg11/eefefffeg19/bg26/eef6ffffffffeff6ffff",
  "fefffefffffffffbg53/9g19/efeg37/bg35/ddg10/bg30/dg11/dg10/"]

/-- Packed bitset 12 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask12 : Nat := sunMask% [
  "g97/dg17/eg89/eg17/eg17/dg59/eg11/dg17/eg18/eg40/eg30/eg13/ag53/bg35/eg53/bg17/bg107/b",
  "g53/ag19/dfeg25/bfffffbg15/efeg11/efffffeg80/eg29/eeg16/eg68/eg14/eg66/eg25/eg17/eg53/",
  "bg125/bg32/eg66/efbfffffbg15/eg145/eg43/eg51/eg371/bg91/ddg71/dg122/bg19/ddg167/dffeg2",
  "6/eg58/eg18/cg26/effeg68/eg11/effeffffffffeg141/eg47/eg10/eg12/eg83/eg118/dg11/dg10/"]

/-- Packed bitset 13 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask13 : Nat := sunMask% [
  "g40/7g32/dff7g98/efffffeg23/eg17/eg17/dg47/d7g10/eg11/dg10/bfffffbeg11/cffffffeg39/bef",
  "ffffdg24/efffffffffafffag19/8f6g31/bg15/6g17/7fffbg35/bf7g13/bg17/bg15/7g17/7fffbg229/",
  "7g64/eg30/6g16/eg65/effeg33/7fffbg17/bf7g23/eg15/bfffffffffeg15/7g17/7g21/bg15/bg35/7g",
  "21/7g15/bg12/cffffbdg28/dg18/cg11/dfffffdg16/bg23/bg25/efbfdfffbg15/eg13/eg127/efffefb",
  "g33/3fffffffeg39/7fffffffbfffefffffffbg23/bg15/7g25/bg21/7fffffffbg231/bg35/bg57/7g28/",
  "dfffffdg40/bffffffdg166/ddg28/dg33/7g92/dff7ffffffffdff6g26/eg11/effeg53/effffffffcffe",
  "g21/7feffeg50/7g14/effeg11/6fff7fffffffeg47/bg53/7g32/effffffeg46/eeg10/eg12/eg85/eg37",
  "/bg78/dg11/dg10/"]

/-- Packed bitset 14 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask14 : Nat := sunMask% [
  "g24/dg71/ddg77/eg41/effag17/eg17/bg53/effdg36/eg71/eg13/ag161/bg53/bg19/ddg32/bg53/ag4",
  "7/bfffffbg15/efeg17/efffefeg73/eeg23/efffffeeg85/eg107/eg163/eg33/bg32/eg66/efbfffffbg",
  "15/eg145/eg35/bg11/bg47/eg297/eg73/bg57/eg34/dg194/bg277/eg42/effeg61/efffffffffeg14/e",
  "ffffffffeg33/eg103/eg51/efeg21/eg83/eg130/dg10/"]

/-- Packed bitset 15 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask15 : Nat := sunMask% [
  "g24/dg17/dg69/bg62/eg41/eg36/7g46/eg48/eg16/dg41/eg12/efffffffffefffag19/cf6g31/bg107/",
  "bg92/dg14/3g35/7g15/7fag33/7fbg11/bfffff3g29/efffff7fff6feg69/7g35/6g167/eg59/7g37/bg2",
  "3/7g33/7g33/eg39/7g93/efbfffffbg29/eg127/efffeg33/7f3g11/bg47/eg33/7g11/7f7g287/bg21/e",
  "g11/7fbg17/bfff7g35/6g34/dg17/dg322/ddg20/7g20/dff7g128/e7feg33/7g23/7fffeg21/efffffff",
  "dfffeg47/bg53/7g17/bg80/eff6fffffffffeg159/ddg41/dg11/dg10/"]

/-- Packed bitset 16 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask16 : Nat := sunMask% [
  "fffff7bg17/9ffff5g10/7f9fff55bfff7f9fffdfffff5ffffff7g28/77g10/a3ffeg10/eefd7ffeg16/e7",
  "f93fe6fd3ffff9fffffdffeg20/d7ff7f93fe7fc7fffffffefffbg23/9fffffffeeffffdfffdfc6ff9g31/",
  "efffffdfff9fdg10/bfffbbbg12/dffddbffffbg12/bdff99ffffffbfff9fffffffbg21/dg11/ddffffffa",
  "fff23ffeg13/cf8f6fffffffffbfff33ffffffff7ff7bfff3fffff5fffeff7g18/bfff33dfff5fffffffff",
  "7ff7g18/9f7ff1ffffffbfffb7bf7f91dfffffbfffbfffffdfdf7g23/7f91ff7g225/ee7fffffeg27/eeff",
  "f3ef6ff3ee6ff3ffffffff7g22/e7fffff7ff7ef6ff7g29/7fffff7g11/7g11/7g17/7g16/77g18/bf7ffb",
  "bfeg11/efef9f6ff3ffffffbffff7cf6fdfffeff7g10/df9f7ff7g14/7ff7ff7fd7cfffdfffffffff7ff3b",
  "g12/dffff9ffff1ffffffbfffffddfffdg14/7fff9f7ff7g13/dg10/dd7ff5g12/bfeg10/cefddaf6ffbg1",
  "2/af6f7bg16/7fff7g15/dc7fffbd7ffdg20/eg13/dfbffffbffffffefffefffffffbfef9f9fffbg29/efb",
  "fffbbg120/efffafbg29/afef2fff6fdfcf6f7fdfff5fffffff9feg15/df7f5fbfff9fefefefffffffbfff",
  "6bffeg15/bf7ffbffffffbfef6g21/7f7fffeg19/7fbfff7dff6f7g336/bg13/dfff79g11/bffffffdfff7",
  "9ffff7g12/9ffff7g18/bffff3fffff7g168/dg11/df7ff7g14/7f77ffff9dg13/efffbbg15/d5g24/9dff",
  "f19fffffffff5f9g17/ddff7g25/bg11/dcffcdg16/ebbf7ff99dffd99fffffff7fdg19/dc7fcg19/ee7f6",
  "g14/effeg14/eff7fffffffceffffdfff5fff7fdfcf7g15/dfffcfff7fffcfffeg13/bfeg10/eefffffeff",
  "fffffffafefbb8eef99ccefddg31/cffdfffff99g31/eeg23/eg23/eg16/eg12/eg15/bg11/dfffd5ff7ff",
  "1ffffffafffe3g10/519fffdfff7f7g29/55g18/bg17/9f7fffffffffbfff33dd7f5fffffff9fff5ffffff",
  "fdffff7g12/ddff57bd7ff9fdff5dffffff"]

/-- Packed bitset 17 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask17 : Nat := sunMask% [
  "g40/7fffffdg65/afffeg17/eg16/eg23/eg26/bffeffeg50/dg41/eg11/dg10/bfffffbg12/dg22/bdg10",
  "/bg11/bg41/afffafffeg13/ef8f6g31/bg35/bfffffdg31/bf7fffffffffbfffbfbfff9fffffffbfffbff",
  "fffffdf7g23/7f9fff7g227/7fffffeg89/6g123/bg13/efefbfeg15/efffdg19/bg27/dfffffdffffffff",
  "f7fffbg17/bg11/bfffffddg52/ddg16/bg12/cg22/afff7g38/cfffffdg38/dfbg23/bfff9fffffbg29/e",
  "g127/efffefbg29/bfff3fffffffcfffffffff7g29/7g11/efffffffbfffefffeg15/bf7g13/7g47/7ffff",
  "fffffeg603/dg11/df7g19/7fffffdg35/dg25/dfffffdg30/dff7g38/effcg19/bfffffffffdg32/cffeg",
  "19/efffeg14/eg20/7fffffffcfffffdfff7fffffffcg21/efffffffdfffeg47/bfffffdfdfffdg32/dfff",
  "fffff9g32/eeg77/eg31/dg29/dfffffdg35/dg19/bg35/dfffdfffffffdfffdg41/dfffffff"]

/-- Packed bitset 18 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask18 : Nat := sunMask% [
  "g24/bffff5g10/7f9fff7fffffff9g45/77g10/bg38/e7ffffeg17/eg29/e7feg12/bg23/9g13/dfffffdg",
  "45/bg31/dffdg20/dffdg41/dg11/ddffffffbffffbg18/8f6fffffffffbg31/eg26/bg36/9f7ff1g10/bf",
  "bfff99ffffffbfffbfffffffdf7g25/99ff7g362/7g58/77g23/bg18/bffffbffffffbfffffffffdg19/bg",
  "27/dfffffdfffffffff7g21/9g11/bfffffddfffdg18/9g18/dg11/dfff5g25/cg22/afff7g38/cfffffdg",
  "38/dfbffffbg10/efffffffbfffdfffffbg29/efffffbbg168/cg39/5fffffbfffffefffffffbfff7bg18/",
  "bf7ffbffffffffef6g27/eg19/7ffffffdff6f7g615/7g17/7f77g40/ddg24/ddffffdg30/dff7g37/deff",
  "cdg18/bf7ff99fffdg32/c7fcg38/effeg26/eg38/cg11/eg45/efbf9fef99cdffdg32/dffdfffff99g56/",
  "eg23/eg29/eg31/ddff7ffdg65/dg36/9g11/bfffffdfffdfffffffdg11/dg21/d7ff7ffbffffdfffffff"]

/-- Packed bitset 19 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask19 : Nat := sunMask% [
  "ffffffbg17/bffff5g12/9ffff5bg22/7g29/7g25/eefffffeg16/effffffefffffffbffffffffeg30/7g1",
  "0/eg27/9g13/dffffffeffbg31/efffffffff9g12/bfffbbbg12/dfffdfffffbg13/dg10/bfffbfffffffb",
  "g41/afffag19/8f6g27/bfffbg51/7g21/9f7ff9ffffffbfffbfbffffdffffffbfffbfffffffdg28/9ff7g",
  "227/7g38/3g20/7g32/7ff6ff7g29/7fffff7g11/7g29/7g38/7ffbbg17/bf6ff3g11/7efffffffeg15/bf",
  "fff7g23/7g14/7ffbbg17/9ffff1ffffffbfffffddg52/dd7ff5g12/bg12/cffffaffffbg12/affffbg16/",
  "7g20/efffffdg40/bffffbg18/bfefbf9fffbg29/effffffbg120/efffefbg29/bfff3fffffffefeg49/ef",
  "ffffffbfffeg19/bf7fffffffffbfff7g57/eg338/bg13/dg16/bffffffdffffbg17/bg28/bfffff7g168/",
  "dg16/7g16/77g24/bg16/7g24/bffffb9fffffffff7f9g21/7g61/bffff9bffffbg34/eg20/e7feg35/7ff",
  "fffffefffffdfff7fff7fffcg21/efffffffdfffeg27/eg19/bffffffdg79/eeg64/eg12/eg27/dffffdg1",
  "2/bffffbg12/9g40/dg54/ddg51/bfdfffdffffff"]

/-- Packed bitset 20 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask20 : Nat := sunMask% [
  "ffffffbg17/bffffdg12/9ffffdbg67/eg10/eefffffeg19/bg11/bffffffffeg32/eg36/9g13/dfffdg37",
  "/efffffdfffbg31/dg23/dfffdg53/dffffffbg23/8fefffffffffbfffbg13/bg35/bg349/eg39/effffbg",
  "31/eg10/efeg117/bfffffbg17/9g11/bfffffdg23/9g47/bg17/9g11/bfffffddfffdg18/dg30/dfffdg1",
  "2/bfeg10/ceg21/effffbg37/effffbdg238/bg47/dg41/efefefffffffbfffffffeg15/bg11/bg53/bfff",
  "ffffeg603/dg11/dg28/dg35/dg24/bffffb9g11/bg47/bg11/dg23/bffff99ffffb9g33/eg38/eg28/cff",
  "fffdg11/cg21/efffffffefffeg13/bg12/eeg15/bfffbfcefffdcg46/9g31/eeg64/eg12/eg32/dfffff9",
  "g65/dg18/bg29/bfffbfdg11/bg35/bffff9fffffdffffff"]

/-- Packed bitset 21 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask21 : Nat := sunMask% [
  "1bf111bbffb7ffffff9bf9d91ff511ffffff93f51f13ff1117f11313f11f77f77713ff11g18/17f91977f7",
  "775ff55799ff993fff3751ffff99ff993fff11g12/11ff1f35ff13f1ffff33ffb311ff19fffffff1ff1131",
  "ff11ffffff75ff555fff57f2f108fafaaef2fffaf9f99ffff818g13/1f119f4f44efffffff6f66ef0ff08f",
  "ffffff1ff39faf88cf0f48af4f64cffff4e64f44566ff6664fffcedfdcf6ff475ffffffe4f44f74f444fff",
  "fff64f45fffffff6eff44ffffff75ff7574f44664f44f64f4c4efffce00f40022f76e00fef89cfd880ff41",
  "affffff91f51ffffffff4fc0722ff5fa2f622f4ff44ffffff11ff9124fc0022fe2275f5554fff4640f2102",
  "af22600f8f899f9990ff030ffffff88fc8f10f00104f00200f09f6efe6600ff0fffffff19ff11fffffff8f",
  "888f4f444g114/c4f5ff66f6f646fefcffffff4ff5f4fffffff5f5ffffffff64f4f666ffff6ef6f644fff4",
  "ffffff55fffd64f6f444f4f564f5f54ff4f6g108/26f223aafaff22fafbffffff2ff237ffffffa3f6fffff",
  "fff66f2f3a2f2ffbbfbbb6fff23ffffff33ff3323f22322f62366f667eff66ff9f99ffbfbbffdf9fffbfbf",
  "ffffb9ffffffff9fd9ffdffdffffdfff9f9fffbfbfff9ff9ffffffff9ff9ff9f99ff9f99ffdfddffffddf0",
  "0f0f022f2fec4fcfddffdff0ff0ffffffff80f4ff10f0f0f4f0ff00f0ffaafafe11fff1ffffff15fff175f",
  "ff5f4f4f464f4f44ff5ff44f4c433f33720fafc88f988g12/80f40f12f00204f002ffffff22f22204ff80f",
  "fffff13ff1120f88400f00f64f44cfffcce6fff44fff2262ffffa8ffb8f6ff010fffffffff44f1fff113ff",
  "113fff01feffeee0fff20ffffff1fff112ffa621ff111ffffffcffccef0f008f2f266fff8f8faf9f8fff49",
  "0g10/4ff0ff00f4f012f0ff1ff2f222f0ff01fffffff1ff11g13/4f454fff64689fc9ff3f6a6ffffffabff",
  "aacffc98ffffffa3f62fffffff45f44645f45f73f62201ff00fffffff1ff1121f40081f40065f544ffffff",
  "02f80822f22e00f8faffffff0ff019ffffff82f40ff0f0080cf00af0f01f22f26e00ff8fffffff51fff9a0",
  "f00c04f10864f45c5ff57f89f0002bf2260bf8f9a9fb880ff830ffffff89f40f19f2820df0430bf09f6ff6",
  "766bff23ffffff9dff11b9f9992bfa226dfc444ff446e6f66662f22622fafabbfbbb2fff32ffffffe2ffaf",
  "bafaaa26f22222f23faafaba32ff22ffffff3fff3b33f333a7f22266f6fe6ff66699f99dbbfbbf99fff9ff",
  "ffff9ff999g12/99f99fddf99b99f99fbbfbbf99ff99ffffff9bff99fffb9999f999fdfddddffddg110/3f",
  "551fbf777f1fffdf9fdd9fff551fffffff1fd5ffff751f5f553f1f57ff3ff73ffff51fffffff5ff5ff1f55",
  "1fffffff5f755fff557ffffff22f22e00f8fcffffff2ff2f6ffffff90f40ff2f22fffffff12f03f2af2264",
  "4ff44ffffff99ff9d60f00f00f0f4ffffff4ff4c6dcfcec76f66f54fcfcdcfdccdffcdcffffffd5f5dffff",
  "fff54f44654f45f76f6667fff44ffffff55ff5575f55f54f5f475f5555fff46ffffff22f2a608f8ff88f98",
  "80ff430ffffff8ff44f10ff208eff8e01f01f22f22ag13/1ff1568f80000f1f0f6f6444ff446c8f0ff62f2",
  "f6f2f8f9eafbaa4ff010fffffff3f42f51f0004cf00a44ff1f62f22244ff00ffffff5fff5560f00040f021",
  "6ff4cc4ffc4f80f0ffaaf236c6fffc88f9d8fff210ffffffb3f63f92f01084ff9280f01fa2f23280ffb8ff",
  "ffff99ff11e0f41fc0f010e4f454dff45612fff222f2f6fefcfefffdff3ff3f3ffffffa2f4ffdefffffff5",
  "fe02f0ffaff2f222fff2ffffff13fff3a6f0f202f0f266f4f64ffff6fff888fffa2ffff8f8fff999fff810",
  "fffffffff6fffff000fff0f3fff21fffff22ffff44g10/1ffff000fff100fff4c4ffff46f2f00132f22712",
  "f8ff9aff891ff011ffffffb2fc0f12f44116f00312ff9f32f22312ff01ffffff13ff1133fc0156fc4576ff",
  "4ffff567"]

/-- Packed bitset 22 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask22 : Nat := sunMask% [
  "13f11133ff37ffffff9bf9991ff111ffffff93f51f13ff1117f11313f11f77f77713ff11g18/13f11177f7",
  "775ff55799ff993fff3711ffff99ff991fff11g12/11ff1f15ff13f1ffff33ff3311ff11fffffff1ff1131",
  "ff11ffffff75ff555fff57f0f108fafaaef2fffaf9f99ffff018g13/1f119f4f44efffffff6f66ef0ff08f",
  "ffffff1ff39faf888f0f00af4f64cffff4e64f44566ff6664fffcedfdcf6ff475ffffffe4f44f74f444fff",
  "fff64f45fffffff66ff44ffffff75ff7574f44664f44f64f444efffce00f40022f72600fef898fd880ff41",
  "2ffffff91f51ffffffff4f40302ff1f22f622f4ff44ffffff11ff1120f40022f62275f5554fff4600f2102",
  "2f22600f8f899f9990ff030ffffff88fc8f10f00104f00200f01f66f66600ff0fffffff11ff11fffffff8f",
  "888f4f444g114/44f5ff66f6f646fefcffffff4ff5f4fffffff5f5ffffffff44f4f666ffff66f6f644fff4",
  "ffffff55fff564f6f444f4f564f5f54ff4f6g108/22f223aafaff22fafbffffff2ff233ffffffa3f6fffff",
  "fff26f2f322f2ffbbfbbb2fff23ffffff33ff3323f22322f22366f6676ff66ff9f99ffbfbbff9f9fffbfbf",
  "ffffb9ffffffff9fd9ff9ff9ffffdfff9f9fffbfbbff9ff9ffffffff9ff9ff9f99ff9f99ffdfddffffddf0",
  "0f0f022f2f644fcfddffdff0ff0ffffffff80f4ff10f0f0f4f0ff00f0ffaafafa11fff1ffffff11fff175f",
  "ff5f4f4f464f4f44ff5ff44f44433f33700faf888f988g12/80f40f12f00204f002ffffff22f22200ff00f",
  "fffff13ff1120f00000f00f64f444fffcce4fff44fff2262ffffa8ffb8f0ff010fffffffff40f1fff111ff",
  "113fff01feffeee0fff20ffffff1fff112ff2221ff111ffffffcffccef0f000f2f226fff8f8faf9f8fff01",
  "0g10/0ff0ff00f4f012f0ff1ff2f222f0ff01fffffff1ff11g13/4f454fff64689fc9ff3f626ffffffabff",
  "aa8ffc98ffffffa3f62fffffff45f44645f45f33f62201ff00fffffff1ff1121f40001f40065f544ffffff",
  "00f00822f22e00f8faffffff0ff019ffffff82f40ff0f00804f00af0f01f22f22a00ff0fffffff11fff920",
  "f00800f10864f45c5ff57f09f0002bf2260bf8f989fb880ff030ffffff89f40f19f2020df0030bf01f6ff6",
  "762bff23ffffff19ff11b9f9992bf2226df4444ff44666f66622f22622fafabbfbbb2fff32ffffffa2ff2f",
  "bafaaa26f22222f23faafaba32ff22ffffff3fff3333f33323f22266f6f66ff66699f999bbfbbf99fff9ff",
  "ffff9ff999g12/99f99f9df99b99f99fbbfbbf99ff99ffffff9bff99bffb9999f999fdfddddffddg110/1f",
  "551f3f777f1fff9f9fdd9fff551fffffff1f55ffff751f5f553f1f57ff3ff73ffff51fffffff1ff5ff1f55",
  "1fffffff5f755fff557ffffff22f22600f8fcffffff2ff2f6ffffff90f40ff2f22fffffff12f03f22f2264",
  "4ff44ffffff99ff9d20f00f00f0f4ffffff4ff446dcfcec76f66f54fcfcdcfdccdffcdcffffffd5f55ffff",
  "fff54f44654f45f76f6665fff44ffffff55ff5575f55f54f5f475f5555fff46ffffff22f22600f8ff88f98",
  "80ff030ffffff8ff40f10ff208eff8a01f01f22f222g13/1ff1120f00000f1f0f6f6444ff44640f0ff62f2",
  "f6f2f8f9eafbaa4ff010fffffff3f42f51f00044f00240ff1f62f22240ff00ffffff5fff5560f00040f021",
  "6ff4444ff44f80f0ffa2f236c6fffc88f998fff210ffffffb3f63f92f01084ff1280f01fa2f23280ff30ff",
  "ffff91ff11a0f01f80f010e4f454dff45612fff222f2f6f6fcfefffdff3ff3f3ffffff82f4ffdefffffff5",
  "f602f0ff2ff2f222fff2ffffff13fff322f0f202f0f266f4f64ffff6fff888fff22ffff8f8fff999fff010",
  "fffffffff6fffff000fff0f3fff21fffff22ffff44g10/1ffff000fff100fff444ffff46f2f00132f22712",
  "f8ff9aff891ff011ffffff92f40f12f00116f00312ff1f32f22312ff01ffffff13ff1133f00156f44576ff",
  "47fff567"]

/-- Packed bitset 23 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask23 : Nat := sunMask% [
  "g19/bffdbfffffdg13/bff99ffffbg14/bg23/7ff39g11/7g43/7g39/7f7fff7g17/7fffff9g23/dg53/df",
  "ffffdfffffbg16/ddg13/dffdf7ffff7g48/7fff77f5ff57g18/0ffffbg17/b0g11/9g41/3g16/7g36/5ff",
  "ff5ffffffd9ffbfffff99ffffff5g11/dbg10/b9ffbffffffff9ff99g120/eg23/7ffff7fffffff7g10/ee",
  "ffff7g11/6g17/e6fff777fff7g144/6ffff7fffffff7g10/eg17/6g17/efff67ffff77g58/dg47/dg13/6",
  "g23/4g11/ccfffffeg10/7g11/5g11/7dfffffdfff7fdfff7g16/cg13/99ff9g19/12ff1f9dff9g32/0fff",
  "f91ff1g17/ddg16/dffffffdg12/9fff99bfffdbg12/dg15/dfbffffbbfffbbg143/bg30/7fff7g23/5fbf",
  "ff53bfffdg13/0fff2dg18/0ffffdg18/afffabffff3g19/7ffffdefffbf1fff3g37/6g15/7fffffffefff",
  "ef7g11/6g15/7fffffff7fff77g481/5ff3g13/5g11/5g18/7ff7f77fff7g12/dffffdg12/dfffffdffffd",
  "ffffffd7g16/dg11/7g11/7fff55f7ff5g13/7g23/8dff8b4ffffdg12/14ffb98eff8g26/dff1fecff41g3",
  "7/bffeffffffdfffffffbffeffbfffdfeffdg29/ddfaffedfbfffdg120/3ffffbg18/3ffff7ffffffa3g16",
  "/7g11/2g11/7bfff7ffffff3ffff3ffffff7ffff7g22/dbfffffdg16/59g40/cdffff7g17/8bg16/8g14/6",
  "ffffffffdg35/d5f7ffc7fffffdg11/7"]

/-- Packed bitset 24 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask24 : Nat := sunMask% [
  "g43/bg23/bg26/7g126/dg190/77g18/3g23/3g11/bg100/7fffffff9ffbffffffdg31/bffbffffffff9ff",
  "bg145/7ffff7fffffff7g10/eeffff7g11/6g18/6fff7g150/6ffff7fffffff7g28/6g17/effff7ffff7g1",
  "21/7g23/6g11/ecg28/7g12/dfffffdfff7fdg35/bffbg19/bfffbffdg35/cg64/bfffbg223/7g53/3g23/",
  "ag660/5ff7g25/7g18/7ff7g24/dg79/7ff7g37/afffaf6g21/bdeeffeg29/bfecff67g40/eg17/effffff",
  "ffeg35/effeg127/7g23/7g11/e3g16/7g11/6g135/7g50/7g47/7fff7g18/"]

/-- Packed bitset 25 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask25 : Nat := sunMask% [
  "g23/bg28/bg41/bg126/9g107/dg79/5g22/bg23/2g11/bg108/9ffbffffffdg19/bg11/9ffbg11/bg158/",
  "7g16/7g11/6g18/7g154/6g12/7g28/6g17/efffffffff7g121/7g23/6g11/ecg28/7g12/dfffffdg40/bg",
  "66/1g261/bg30/7g53/3g23/2g65/7g594/5g28/7g23/7g22/dg79/7g40/afffefeg18/cfffdffffag29/b",
  "ffdfff9g37/bg17/bfffffffffdg37/afffdg126/3ffffbg18/3g11/a3g16/7g11/2g23/3g40/bg23/dg41",
  "/dffff7g50/7g47/7g22/"]

/-- Packed bitset 26 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask26 : Nat := sunMask% [
  "g19/bfffbg19/bg23/bg26/79g97/7fff7g23/9g77/dg11/bg31/dffdg59/77f5ff57g18/bffffbg17/bag",
  "11/bg100/7fffffff9ffbfffff99g30/bbffbffffffff9ff99g360/effff7fffffff7g28/eg17/efff67g6",
  "4/dg47/dg50/dg41/dfffffdfff7fdg20/dg14/9ff9g19/bfffbffdffdg32/4ffffb9ff1g252/bg34/7g23",
  "/5fffff5g19/bffffdg18/bg23/bg34/dffffffbg594/5ff7g44/7ff7g24/dg76/55f7ff7g37/bfffabeg2",
  "2/9aeffeg29/bfecffe7g40/eg26/eg32/dffeffeg164/3g41/bg50/dbg22/d9g46/7g17/dg17/9g14/7ff",
  "ffffffdg36/5f7ffd7fffffdg12/"]

/-- Packed bitset 27 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask27 : Nat := sunMask% [
  "g23/bg28/bg41/b9g125/9g77/dg11/bg17/dg13/dg65/dg22/bg23/2g11/bg58/7g36/7ffff7fffffff9f",
  "fbg13/7g12/bg10/b9ffbffffffff9ffbbg360/6ffff7fffffff7g28/6g17/eg131/7g23/6g11/ecg28/7g",
  "12/dfffffdfffffdfff7g30/bg24/effffbg36/0g261/bg66/bg17/3fff7g19/2g23/bfffbfffff7g31/7f",
  "ff3g590/5g28/7g23/77fff7g78/7g18/7g40/bfffffeg18/efffdbfffag29/bffdfffbg37/bg17/bg47/a",
  "fffffbg129/bg23/7fffffff3g41/bg15/3g35/bg23/dg65/bg16/bg14/7g47/7fffffffffdg12/"]

/-- Packed bitset 28 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask28 : Nat := sunMask% [
  "g23/bg13/7f7bfffffff7ff33b7ffbff7fff7777g26/b9ffffff7ff7f7g12/7g30/dfffffffff7ffffff7f",
  "fff77dg11/dfffdfffffdg12/7ffff7fff379g46/eg10/77g18/dg11/bg12/7ff7fdg13/dg19/7g45/5g22",
  "/bffffdg18/2ff7ffffffffbg23/effffeg23/dfffff7g11/eg36/eaffag19/6eff6622g10/bbffbg11/bb",
  "g137/effffff7ff7fffffffff7g13/7f67fffffeffffeg19/6fffe7ffff7g11/eg111/77g19/eff7ffffff",
  "fff7f7ffffffff7ff7g14/6g17/e7ffff7fff7g28/bg105/dg10/6g11/ecg22/eefffe7dg11/dfffffdfff",
  "ffffff7g24/77fbffbg27/efbffbffffffff2ff36g20/3g238/bg22/bg24/7ffff77g35/bffff9g12/3ffb",
  "7fffffff3ffbffffffff2g21/efbfffbffffbff2ff36g25/7fff3g10/77g553/21fbfcffffffeg12/0f7g1",
  "7/bff7bf33764g16/efffff3ffff5g29/efffffeg39/777g19/7g20/e6g12/79ffffa9ffffeg18/dffecbf",
  "ffaeg10/2ag16/bff9fff93ffff1g15/3fffffffff3fbfffbfffeg13/3fffffffffcfffbfefffffffff7fe",
  "f6g17/2fffcg126/3ffffbg18/3g11/b3f7g11/7fe7fffffbffffb3g12/bg10/3ffff3ffffff7g22/cffff",
  "bbg15/7ffffffecg16/ag17/bffffffdfffff7g10/7ffff7fffffffff7ffffbfffff3ff7ffffffffb6g10/",
  "bfffff7fffff3ef7g14/bffffff7ffff7g17/"]

/-- Packed bitset 29 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask29 : Nat := sunMask% [
  "g23/bg28/bg41/b9g11/7g107/7fffff9g89/bg31/dg65/5g22/bg23/2g11/bg58/7g11/eg36/ebffag25/",
  "eag26/bbg157/7g16/7g30/7fffefffff7g11/eg132/eg12/7g28/6g17/efffffffff7g145/6g11/ecg28/",
  "7g12/dfffffdg40/bg66/3g238/bg22/bg30/7g53/3fff7g19/2g27/bg37/7fff3g590/1g28/7g23/3ffff",
  "7g35/eg61/7g40/a9ffffeg18/dfffcffffaeg28/bff9fff9g37/bfffeg13/bfffffffffcg37/afffcg126",
  "/3ffffbg18/3g11/b3g15/e7g11/7g23/3ffff3ffffff7g28/bg23/dg41/dg55/6g47/7g22/"]

/-- Packed bitset 30 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask30 : Nat := sunMask% [
  "g51/37ffffbg36/bbfffffffff7f7g53/7g48/7ffff7fff3g104/7ff7g15/dg19/7g45/5g22/bffffdg18/",
  "2g11/bg52/dfffff7g11/eg37/bffag25/eg27/bbg157/7g13/7ff7g30/7fffefffff7g11/eg111/77g22/",
  "7fffffffff7f7g11/7g14/6g17/efffff7fff7g145/6g11/eeg28/7g59/bg66/3g238/bg52/77g53/3ffb7",
  "fffffffbffbffffffff2g21/efffffbffffbg36/3g10/77g553/affffdffffffeg12/2f7g44/efffff3fff",
  "f7g29/efffffeg61/7g21/6g13/9ffffa9ffffeg21/ecffffbg29/bff9fff93g30/bfffffbfffeg13/bg29",
  "/eg17/afffcg126/bffffbg18/3g11/b3f7g11/7ff7g11/7g23/3ffff3ffffff7g22/cffffbbg22/ecg41/",
  "dg16/7ffff7g33/6g47/7g22/"]

/-- Packed bitset 31 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask31 : Nat := sunMask% [
  "g52/3g14/7g26/bbg11/7g53/7g53/7fffff9g89/bg12/7g18/dg65/dg22/bg23/2g11/bg58/7g49/bffbg",
  "37/bbffbg11/bbg360/eg12/7g10/7g17/6g17/eg144/dg10/6g11/ecg28/7dg11/dfffffdfffffffff7g2",
  "4/77ffffbg29/bg36/3g238/bg22/bg24/7ffff7g36/bg17/3g11/3g11/2g23/bfffbg41/3g11/7g553/2f",
  "fffcffffffeg12/0g28/64g16/efffff3ffff7g29/efffffeg61/7g34/79ffffb9ffffeg18/dffecbfffae",
  "g28/bff9fff93g30/bfffffbg17/bg47/afffdg126/3ffffbg18/3g11/bbg16/7g11/3g12/bg10/3ffff3f",
  "fffff7g22/cffffbbg23/dg41/dg16/7g109/"]

/-- Packed bitset 32 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask32 : Nat := sunMask% [
  "g37/7g27/7f7g39/7g43/dg22/7dg11/dfffffffffdg12/7ffff7g108/7g18/dg65/dg22/bg23/2g40/eg2",
  "9/7g11/eg37/effeg20/effe6e7g27/bg157/7g16/7g10/eg19/7fffe7ffff7g144/eg12/7g28/6g17/eg1",
  "55/6g11/eeg23/efffe7g59/bg66/3g238/bg53/7g35/bffffbg12/3g11/bg11/2g21/eg17/eg29/3g11/7",
  "g553/a9fffdffffffeg12/6g26/b764g16/efffff3g34/efffffeg41/7g19/7g21/6g13/9ffffbdffffeg2",
  "1/ecg16/bag16/bff9fff93ffff3g25/bfffffbg17/7g47/3fffdg126/bffffbg18/3g40/b3g12/bg10/3f",
  "fff3ffffff7g22/cffffbbg22/ecg16/ag30/7g10/7g19/bfffff3g29/7g23/bg29/"]

/-- Packed bitset 33 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask33 : Nat := sunMask% [
  "ffffffbfffbfffffff9fffd93ffff1ffffffdfff7f17ff3f9fff9f1fff9fffffff17g22/9fff9977ff77ff",
  "fff7dfffbfffffbfffffffdfffdd7ffff5g12/55ff5ff5ff97f7g10/55g11/5ff1ff7ffd7g23/9g23/9g13",
  "/5fff9f4g17/5g11/5fffdfefffffdfffbg12/7fffd577ff77fffffffdffdf7ffff5g12/75ff5dffffff77",
  "ff5fffffff7g11/77ff77f7ff57fdffff7fffd5ffffff9fffdf2fff7fffffff9fff9f2g11/9fff3g11/773",
  "fff7g19/1ffff7ffffff7fff777fff5fffffff5fff957ffff7ffffff9dff991ffff1ffffffddffbfbfff99",
  "95ff9757ffdfffffff55g10/9dff97fffffffdff99f5ffd5g336/bg17/6ffff7ffffffa7g11/6fff3e6g10",
  "/6g11/37ff77efff67bffffb66ff6fefff6g11/bg26/dffbffdffdg20/dg11/dffbffffffffdffdffdffdg",
  "12/527g16/0g11/84fffffefffffdfffff7g10/15g11/5fff5f7fff7f5fff5e6fff76fffff5fffdf3fff7f",
  "ffffff9cffdg19/36ff6g19/15g10/57ffffe6ffcf15ff5g11/eg116/7ff77g11/dfffff9g13/5ff5df7ff",
  "13g25/7ff77g13/5ff55ffff7f9fffbfffffeg11/ag13/afff2fffffffcfff4fdfffdfffffff9g15/5feff",
  "f5f9fff3fefffefffffff1fff9f67ff6g13/2g11/87ff2fffffffadff0ff7ff5g19/55ffffe7ff4f15ff1f",
  "f7ff7f7fff7f9fff9fafff2ffffffffdff8f0g11/9dffafbfffafcdff4f0fff9fffffff6g11/9dff1fffff",
  "df3fff3f6dff4f6fff6g330/9g23/9g19/dfffbf7g23/5g17/7fffdg12/27ff6g13/2g29/36ff7fffffff6",
  "4g10/bfffffe6ff4f35fff5ffffff6fffe7dffffd77ff7fffffffdcffddg12/ddg14/ef56g10/7g11/5fff",
  "55f7ff5fffffff75ff557fff67ffffff27ffa7ffffff9cff994ffff5ffffffafff6f37ffb9aeffaf07ff5g",
  "20/5ff15eeffcf37fff3ffffff6ffff7dfffff6g12/effff4g12/7ffff57ffffceffff46g10/4g11/dffff",
  "ff6ffff57ffffefffff6fffff9fffffag11/beg16/bfffbf9eff998cff9bg24/bfffbfffffdfddff99ecff",
  "fdg13/7g21/3fffffffeg17/6g23/7fff7f6fff7f7fff3fefff7fffff7g10/2g11/99fffff1g23/3ffff9g",
  "36/5fffff5g10/993ffff7ffffffbfffbb1ffff9ffffffb7ff3f5fff5f97ff1317ffdfffffff57g10/1fff",
  "f5f7ff5757fffd77ff5fffff77"]

/-- Packed bitset 34 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask34 : Nat := sunMask% [
  "g18/bffffdbffff5g12/b7ff3fffffbfffffbg31/bfff9dg55/7fffff7fff7g31/7fff7g23/bg23/9g53/d",
  "g11/bg16/ddg13/dfffffffff7g13/5ff5g35/77f7ff57g18/9g23/ag11/9g16/7g24/bffff7g11/7g36/9",
  "ffff1ffffffddffbfffff99g18/dg11/bfffbffffffffdff99g360/effff7fffffff7g11/7fff7g12/eg15",
  "/77efff67g64/dg47/dg37/9g11/95g28/9g12/dfff5f7fff7fdfff5g16/dg13/9dg22/b6ff7g38/6ffff9",
  "dff5g311/5fffff5fbg17/9fffbg19/bg23/bfffbg35/7f9fffbg641/7ffdg16/dffffdg12/dffffdg30/d",
  "g30/7ff7g37/dffffdcffffdg12/b7fff9bg30/dff9feeffcg68/eg35/eg40/bg17/bfffbf9fff99ccffdg",
  "25/bfffbfffffdfffff99g41/3g53/7g11/3g35/dfffffdg65/7g16/9bg18/9g11/b7ffffdfffdfffffffd",
  "g11/dg11/bffff5f7ffd7dffffdg12/"]

/-- Packed bitset 35 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask35 : Nat := sunMask% [
  "g18/bfffff3ffff3g12/37ff3fffffbf7fffbfffffff3g23/bfffbbg11/7g43/5ffdff7ffd7g13/dg11/df",
  "fdg30/dg23/bg53/dg11/bg12/7fffddg13/dffff7ffff7g48/7fff77g24/bg23/2g11/bg16/7g41/7g36/",
  "7ffff3fffffffdffbg13/7g11/7dg10/bdffbffffffffdff9bg360/6ffff7fffffff7g11/6fff7eg11/6g1",
  "7/eg69/dg47/dg37/6g11/e4g28/7g12/dfffff7fffff5fff7ffffffeg23/bg23/36g22/bg18/6fffff5g3",
  "22/bg17/3fffbg19/2g23/bfff3g25/7fffffefffff7fff3fffffff7fff7fffffdg14/dg17/dg11/dff4g2",
  "6/dff5g11/7g11/eg354/bg19/dg29/dg52/eg29/7g11/6cg16/efffff35fff7ffffffeg59/7g11/7g18/7",
  "g16/7fffeg19/bdfffbeg17/37ffb9afffag26/dff1feg60/7g11/eg35/6fffff7g153/3g53/7g11/3g11/",
  "7g23/bg71/7g16/9bg12/bfffff3g11/bfffff7fff5fffffff7g11/7g11/3ffff5g23/7"]

/-- Packed bitset 36 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask36 : Nat := sunMask% [
  "ffffffbfffbfffffffdffffdbffffdg12/9fffbfbfff9g37/9fff9g65/dg35/dg48/9g13/dfffdfcg35/ef",
  "ffffdfffbg16/ddg13/dg23/dfffdg10/dg32/dfffffffffdffffff9fffdg13/dfffffag11/9fffbg13/bg",
  "45/dg463/eg11/eg29/eg17/efffeg29/bg29/bg53/dfffffdg12/dbg17/9g11/9dg28/dg47/bg12/cg23/",
  "eg22/9g17/efffff9dg153/bg22/9g44/dg14/bg43/cfffffdg29/efffff9fffbfefffefffffff9fffbfff",
  "ffeg13/bg11/9fffeg49/bg498/dg51/dg30/bg29/bg53/dg17/dffffdg30/dg42/dffddg12/bg11/dffff",
  "fcffffdffffffefffefbffff9bfffbf9g29/efffcg38/effffcg23/ceffffdg30/eg10/eg17/bg12/eg16/",
  "bfffbf9effb9ccffdg35/dfdfff9bg41/bg55/efffffffffbg22/ag12/dfffffdg28/9g157/"]

/-- Packed bitset 37 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask37 : Nat := sunMask% [
  "g24/bffffbg12/bfffbfbfffbg13/bg23/bfffbbg149/bg65/bg120/bg23/ag29/bg509/eg11/eg12/efff",
  "beg11/eg11/bfffffefffffbffffbeeffeg139/bg41/bg84/eg22/bg17/efffffbg154/bg22/bbg54/bfff",
  "bg47/eg31/efffffbfffbfefffefffffffbfffbg19/ag23/bfffag31/eg27/bg35/efffffag11/bg23/bg1",
  "1/bfffffefffffeg378/bg120/eeg16/eeffffbg11/eg57/effeg50/eg25/eg17/bfffbfbfffafag27/bfe",
  "fffffbffffbg36/eg24/effffeeg29/eg10/efffffefffffbg42/effbffeg28/bfffbg11/bbeg40/bg65/b",
  "g70/bg157/"]

/-- Packed bitset 38 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask38 : Nat := sunMask% [
  "g18/bbfbff3ff733fffffff7ff7f33ff3f37f3ffbffbfff7fff733ff7g19/bfffbb77f7777ff7f7g12/7g3",
  "0/7ff7f77fff7f7g10/77ff7g11/7g42/ag11/ag15/7fffff7g11/7feg29/afff7fffffffe7ff7f7ffffff",
  "f7g10/7ff777fffffff7f77g37/7fff77g12/77f7f7ffffffbg11/2bffffbffffe2ffffeg19/efff72afff",
  "ffafffefeg10/7ffff7ffffff7ffff6g11/67ff3f7fffffff7fffffbfbbb7ff733g18/77f7f7g11/7f7ff7",
  "fffffff3bff3g11/bbf7ff7g334/3f3g18/6fff77fffffff7f7ffffffff76f3f7a3fbfffffbbb6fff7ffff",
  "fff3bff332bffffbfffbb66ff67g21/bfffbfbffffffbg26/bfffffbg17/bfffffbg35/7g10/6g11/e6g11",
  "/6g11/efffe77g16/77fffffffff6e6ffff6fffff7ff7ffffffff63fbffbffbg15/6f7ff32ffffaefbg14/",
  "2g11/3fffff2fffff7fffff76f7g119/3fbg17/afff7bag19/7f3f6f3fffff7f7eeffff7g11/7g17/77fff",
  "77fbg18/bffbbffffbbg24/77fffffbffbg19/7fffffbfffbbg12/3g11/3g11/2fff3g17/2f3g15/eg13/7",
  "fffffafffffffff3fffffff7fff7ffffff7fffffffbfffffbfffeffff76g10/6fffffaefffff7fbg11/bff",
  "7g11/3ffbffffffffb6ffffe7ffff66fffff7ffffff33fbfbbbfbbb3fff33fffffff7g16/37fbfffbfbbb7",
  "fff7fffffff3fff7bffffffbfffbf77f7ffffff77g336/23fffeffffff6ff7f6fffffff6f7fff3f76g14/b",
  "f3f666ff7ffffffffbffffefffff3ffff6ffffffeff7f6g17/efffffefffffeg21/7f6f6fffff6ffe6ffff",
  "7g14/7fffffffff6f7f777fffff6g12/7bffffbbffbaeg17/33ff2eaffffe23fffff7ffbag13/bff37ebff",
  "fa3ffff2f7fff7fffffffff7fffffffff3fffffbfffb6ff7fbfffffff7ffff73f7ffeeffff66fffffbf7fb",
  "6eg10/7ffffff2fffbfffffb6ff7ff7g118/7g23/3fffffffff7g23/bfaf3g11/bfff3fffffafffff3f7f7",
  "f7fffff6g17/afffbbbffffbafffffffff7g11/3f7g10/ag17/3ffffffefffff2fffff7ffff66g108/"]

/-- Packed bitset 39 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask39 : Nat := sunMask% [
  "g18/bbffffbffffbg12/bbffbg19/33g22/bfffbbg11/7g12/7g53/77g57/bg11/bg65/bg12/7g23/7ffff",
  "7g48/7fff77g24/bg22/e2ffffeg24/7g40/7g12/7g66/7g10/bbff3g11/bbg341/bg18/6ffff7fffffff7",
  "g16/eg11/6g17/eg10/bg31/bg59/bfffffbg35/7g10/6g11/e6g28/77g17/7fffffffff7ffffffeg18/bf",
  "fffbg23/bag22/bg257/bg89/bg17/3g11/3g11/2g53/7g15/3fffffff7fff7g553/2ffffeffffffeffffe",
  "fffffffeg28/6eg16/efffff3g34/efffffefffffeg55/7g21/6g12/7fffffbfffffeg17/bfffaeg34/3fe",
  "ffffa3ffff3g25/3fffffbg17/7g47/2g159/3g49/bfff7g11/3g11/6g17/effffbbfffffbg52/3g12/7g1",
  "0/7g109/"]

/-- Packed bitset 40 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask40 : Nat := sunMask% [
  "g37/7g23/7fff7f7g34/7ffff7g66/77g135/bg12/7g130/e6g29/6ffffffafffefeg22/7ffff7g11/6g45",
  "6/efff7ffffffff7g16/eg10/b6g17/afffffffffbbg144/6g11/e6g23/efffe7g18/7fffffffff7ffffff",
  "6g23/bg47/7g11/bg299/7g35/bg17/7g23/6fff7g17/eg17/eg29/7fffffff7g557/abg10/eg12/efffff",
  "fffeg18/76eg16/efffff3g16/7g17/efffffeg37/7fff7g19/7fffffffff7g11/6g18/bfffffeg21/eeg1",
  "7/ag16/bfeffffa3ffff3g25/bfffffbg65/3g195/ag13/bfffbg11/3g29/effffbbffffbg35/ag24/efff",
  "ff3g10/7g109/"]

/-- Packed bitset 41 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask41 : Nat := sunMask% [
  "g24/7fff77g10/7f7fff7g18/77g29/7fff777ffff7g12/7g33/7g19/7g15/7g42/ag11/ag65/bg12/7fff",
  "f7g18/7fff77g48/7fff77g17/7ffffffbg11/7fffffbffffe3g29/bg10/eg29/7g449/3g18/6fff7g25/e",
  "g10/b6g11/bfffff6fffffbffffb6eff6g35/bg103/6g11/eeg23/efffe7g17/7g10/7eeffff6g17/effff",
  "fbg18/effffbeg22/ag177/bag34/eeg16/7g17/77ffff7fbg83/7fffffbg17/3g11/3g11/2fff3g35/eg1",
  "3/7fffffafffffffff3fffffff7g33/7g11/efffffag35/3g11/bfffffefffff6g457/6g40/66eg16/efff",
  "ff3ffff7ffffffeffff6g17/efffffefffffeg25/efffffeffe6g29/7ffff77fffff6g12/7fffffbfffbfe",
  "g17/3fffafffffffag27/3fefffff3g41/6g17/7g12/eg29/eg16/7g142/3g53/7g11/3fffff7fffff6g17",
  "/effffbbg40/ag17/3g12/7fffff7ffff6eg108/"]

/-- Packed bitset 42 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask42 : Nat := sunMask% [
  "g174/7g136/ag12/7g23/7g14/7g38/7ffff7g48/7g29/effffffeg28/7g452/7g20/6g14/7g14/ag11/6g",
  "17/ag38/bfffffbffffffbg103/6g11/eg28/e7g28/6ffffff6g17/effffffffbg15/efffffeg22/ag11/b",
  "g160/bffffbg35/eeg132/bg17/7g45/eg31/7g23/7g569/6ff7g18/eg16/7f76eg16/efffff7g14/7f7g1",
  "7/efffffeg37/effe6g29/6g11/6g24/eg21/efffffffag27/bfefffff3g40/bg41/bg12/7g10/bg12/7g1",
  "52/7g25/eg17/7fffffafffff7g11/6g17/afffbbg41/ag24/efffff2g10/eeg108/"]

/-- Packed bitset 43 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask43 : Nat := sunMask% [
  "ddfcfdbffefbffffff9ffffddffcfdfff8f9fdfdff9ff8f9bffafbffffff9df8ffbffafbg12/dff8f99df8",
  "ffddfcfdfffaf9fedca9afeafbffffff8ecffdeeccedfef8ffffd9b98ed8a9afeabf9fd9b98ec8afaefaab",
  "g12/cef8fdcfc8efcfdcefffffff8cfca9afeefbffffffacecfdccfcedffeaabfdf9b98ce8a9bfeabb9dfb",
  "b98effafaefaabg12/eef9e98ce8efccecedcfeefd8cdca9afeafbffffffccfcfdcccfeffee8f9fdd9b9cc",
  "cfedafeefb9ddbb9aeeaafaffbabg12/eefaeb8cc8efcccced8fcab9fcdcafffeaffffffff8cccffffffff",
  "fec8affdf9bfccccefffefbfbffbbf8cc8afaffaag14/ef8ff8ccaefccfdff9fcabg109/aefeabefeeffff",
  "ffffaeeeffccccedfecfa9fdd9b99ecfa9afeabb9dd9b9acf8afaefaabg12/cefbedcccceffccced8fcab9",
  "fddfa9ffeffbfffffffdcffdfdffedffefabfddfbbfdcfa9ffffbbfddfb9fdcfafffffabg16/e9fdcfefff",
  "cfefffcfb99ddcffbfeafbffffff8cccffcfcffffec8fbfdf9fb8cc8fbafeaff9dd9fb8ccfffaefafbg13/",
  "ef8fb8cc8ffcdccff8fcafb8cdca9afeafbffffff9fecffccccedfec8a9fdd9b98cc8eg13/9dd9bfbffbbb",
  "g12/cef8e98cc8ffdfcfed8fcef98edcf9afeafbffffffaefeffdcccedfec8e9fdd9f98de8efafefff9dd9",
  "f9acf8efbefaebg12/dff9f9ccccefcccfeffffffffcfdfdafebfbg12/cceffdfee9a9fdfdbfccededffff",
  "ff9df9b98ee9ag19/cff9e9ffffffccededcfeffdffffffafeaffffffff8cccfdeeeffffec8b9ffffff8cc",
  "8f9ffffffddddfdaeeabfaefabg13/cff8fb8cc8g10/ceb9ffffffafeafbffffffafccfdcfccedffeaabff",
  "dfbdbfd9b9afeabf9ff9bdcffceg19/cffced9fc8efcfffef8fcab9g108/8cdce9afeefbg19/eeeabfddfb",
  "9fccca9affebb9dddb98cccfffefefbg12/cefcf98fccffcfcced9fceb9dcfca9ffeefbfffffffcfcfdfcf",
  "cedfeeca9fdfdfddcecabffffbbddfdb9dcefaffefeebg12/dffeedfcecfffeeeefdfeef9g218/ddb9ffea",
  "fbffffffffccfdffeeffffc8b9fffbbbffc8b9ffeabbfffbbfffcafffffabbg15/8ffffc8ffffeeffffcab",
  "9g108/8cdcadffeafbg12/cedcedfee8b9fdddfd8cc8a9ffffff9dd9b98cc8afeefaabg12/cef8e98fcfef",
  "cccced8fcaf9dfddb9fffbfbg21/bbfffffffddd9b9ffffffddd9bffddfbffffbbbg12/dff9f9dfd9ffdff",
  "dfddfdbb99cfcb9bffafbffffff9cfcfdfffeeffef8f9ffffff9cf8a9bffafb9df9b9befaafbffabbg12/d",
  "ff9f99ff8efdcfced9ffbb9fffcfdafeafbffffff8fecffcfecefffeaf9fff9f9afe8e9afeabb9ffff9fff",
  "9ag19/cffae9cfedefffffff9ffaf9fdddg20/ddddffffdfffffddffddddffffffffdddfffddddg20/dfff",
  "ffddddffdfddffdfdfffffffffafebfbfffffffeeffdfffffffef9a9fffbbbccefedafefbbfdfdfd8ef9af",
  "aefbabg12/cef9edcce9efffffff8febb9eefeabefeafbfffffffeeg10/eeafbfffffffeeeeffffbbbfffb",
  "bbeeebafeefaag13/eeffeffefaffffffffefeabbaefeabbffafbffffff8cccffccccedfec8a9fffbbb8cf",
  "fa9ffffff9df9b9aeefafeffaabg12/cef8f98ccaffffffff8fcafb8cdfa9ffeffbffffff8ccffdcccfedf",
  "ecfa9fddfb9cccfa9afefbbfddffdfccfaffefffbg12/ceffe98ccfefccffedcfdffd"]

/-- Packed bitset 44 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask44 : Nat := sunMask% [
  "g24/dg71/ddg14/bg15/efffefeg21/efeg11/efbfeeg22/eg18/effag15/eg19/bg11/bg11/ag26/effef",
  "fcefefffefffefffag19/efeg21/efeffffdffbfffefffeg37/efffffffag47/bg13/eg29/dfffffffeg11",
  "5/bg19/ddg29/dffbg31/eeffeffcffeg11/ag35/bg11/bfffffbfffefag29/efffefefffeg23/efffdfeg",
  "35/efffeg23/efffffdfefffffeg28/dg65/eg42/eg23/eg13/eg31/dg69/bfffffbg67/eg30/dffffffff",
  "bg25/eeg36/efffdg25/efbg11/eg29/efffffffffeg111/efffeg35/bg11/bfffffffffeg33/dfffeg335",
  "/bg35/bfffffffffefbfffffbfffeg35/eg117/eeffbg19/eg30/dffbfffefafeg29/dfefffffefffffffb",
  "g50/dg107/dffffffffag29/eg33/efffefeg37/bg98/dg72/eg19/bg53/eg17/bg15/eg41/efag47/bg21",
  "/eg13/bg17/bfffefag67/cdeg13/bg14/dg11/eg22/eeffffdcffefffffff"]

/-- Packed bitset 45 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask45 : Nat := sunMask% [
  "g24/dg71/ddg14/bg21/eg23/eg16/eg41/effag35/bg53/effcefeg11/bg21/eg28/dg56/ag215/bg19/d",
  "dg29/dg35/effeg17/ag35/bg11/bg41/efffefeg31/dfeg39/eg29/dfeg357/eg30/dg102/efbg167/eg3",
  "5/bg11/bg47/eg371/bg11/bg45/eg121/bg107/bg50/dg323/dg92/bg71/bg107/bg200/dg10/"]

/-- Packed bitset 46 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask46 : Nat := sunMask% [
  "g24/dg103/efffffeg23/eg13/bg44/effeg15/eg87/efffbg21/eg28/dffbfffffffeg45/ag61/eg29/dg",
  "143/dg33/bg53/ag35/bg11/bfffffbfffffbg33/efeg31/dg71/dfeg143/eg23/eg115/bg73/eg30/dfff",
  "fffffbg93/efbg163/efffeg35/bg11/bg43/dfffeg371/bg11/bfffffbg39/eg280/dg224/bg98/dg72/e",
  "g19/bg71/bg59/bg101/bfffffbg98/dg41/dg10/"]

/-- Packed bitset 47 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask47 : Nat := sunMask% [
  "g24/dg107/eg23/efeg15/eg23/eg18/effag35/bg11/bg11/bg26/effeffcefeg11/eg21/eg28/dffffff",
  "eg49/ag47/bg13/eg207/bg101/bfffffbg35/efffffeg31/dfeg35/efffeg23/efffffffeg100/eg182/b",
  "g73/eg30/dg76/dg25/efbg41/eg125/eg35/bg11/bfffffffffeg37/eg371/bg11/bfffffbfffeg35/eg1",
  "79/eg35/eg13/bg50/dg224/bg98/dg92/bg53/eg17/bg59/bg47/bg53/bfffeg69/ddg41/eg22/eeffffd",
  "cffefffffff"]

/-- Packed bitset 48 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask48 : Nat := sunMask% [
  "g128/eg27/efeg58/effeg15/eg91/eg21/eg28/dffffffeg49/ag47/bg13/eg207/bg41/eg59/bfffffbg",
  "39/efeg27/efffdg37/eg35/eg213/dg69/bg104/dffffffffbg63/efffdg25/efbg167/eg35/bg11/bfff",
  "ffffffeg33/dfffeg393/eg35/eg117/eeg22/eg30/dffffffefffeg31/eg64/dg180/efffefeg37/bg98/",
  "dg72/eg19/bg71/bg59/bg83/bg17/bg73/ddg29/dg40/ddg10/"]

/-- Packed bitset 49 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask49 : Nat := sunMask% [
  "dffcfdbffeffffffffdffffdfffdfdfffffffffdffbff8f9bffag11/bg23/cfdfffffffffefffffafffffe",
  "ffefefffffffffdfcfffefceg10/dfbfaffaffffeafffffbbfffcabfbg20/effdfdbffffdg10/efeeffffe",
  "fffffffffcfefffdfffdfffffffdfffbfdfbf9ffeag12/eg20/effeffdg16/9ddfb9bffbffffffffddfdfd",
  "g15/bbbfddffdffffff9dfbf9ffffffbg23/9dd9fffffdfdbfffbbffdcafffeeffffffffdffcg17/dbfeg1",
  "1/bfffbffffeafag23/bffffffffdg122/effeg14/cffcfdfffffffffdbbbffff9ffffbb9fffb9fffdbfbg",
  "21/eddffffffffcefbffebbg108/9dfcffffefffffffffdcceffdg12/dfbfbacd8fbbffbff9df9ffffcfff",
  "bg18/efcffddddffedcfffaffafbfffffffffag15/eg11/dd9g22/d9g23/eeffddfffffdfedfffefb9edcf",
  "fefeefffffffffefefffefeg11/9ffeffcffffefff9ff9fffff8efbg20/dffdfddffeecg12/dfdbffbg14/",
  "dg14/dfffffffdffffff9ff9f9g54/afebfffffffffccdfdeeeg15/aefbfbffffffddfdfdffebbfbg23/9d",
  "d9g20/afeag10/ccffdfdg11/dfffffffffafeabf9ff9bffffceg22/eefbffbffffffefaffabg109/cfffe",
  "fbg31/dfbffedcfffffebfdffdffffcefffeg19/cff9fddffefcceffffebfdffdbg16/dg17/dg12/bg273/",
  "ddf9ffeag10/ddffffeeg11/bfbffd9f9fffafbfffbffffcag23/efffffbffffeefffffafbg108/acfcfff",
  "feag14/ceg11/dfdfffcd8ffffffff9dffffffccffeeg17/efcffdfdffffeccfffffeg56/ddf9ffffdg24/",
  "dfddfd9g11/bfb9cfff9g12/dcfffdg18/bcfff9bffffb9dfffdffffafbg35/bfffbbfffcfdafeafffffff",
  "fdfecffcfecg11/9fbbff9f9bffbfb9ffff9fff9ag25/dffdffffffffbffafbfddg21/dfdg16/ddfffffff",
  "ffddg34/dddfffffdg15/afeg10/eeg19/bbecfffdefeg13/afbg20/defddfdffffffffafffbbfefeaffff",
  "bfffffffffeg25/eg13/bfffbaffeg17/effeffffbg11/abbffffffbffeffffffffdfdfffffdcfdg10/bbg",
  "12/9ffdbdffffag25/dfdfffffffffbffffb9ddff9g18/dddg13/bbfddfffbffffffdfffdg30/9ddffffdf",
  "ffdffffff"]

/-- Packed bitset 50 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask50 : Nat := sunMask% [
  "g29/dg17/dg80/efffffeg13/bfffffffffeg13/bg44/eg27/dg17/9g37/eg26/bg18/dg19/dg11/dg56/a",
  "g13/dg39/bfffffefeg173/dffffdg11/bfffff9fffffbffffbg181/dg16/bg13/dffffffeg35/eg159/ef",
  "ffffffeg13/eg175/eg17/effffbfffffffdffffffffbg91/efefbfffffbg29/eg11/eg115/efffeg35/bg",
  "11/bfffffffffeg35/efeg393/eg35/eg172/dg107/dg95/cfffbfffffbg74/eg20/bfffff9g16/bg98/dg",
  "72/eg19/bffffffdg64/bg59/ag23/eg37/dg10/dg10/bbg16/bfffffag67/ddg14/bbfdg11/dg41/dfffd",
  "ffffff"]

/-- Packed bitset 51 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask51 : Nat := sunMask% [
  "dffffdbg16/dfffffdg12/bffffdbg67/efffffffffdfefffffeg13/bg17/bfffffbg68/dfffdfffffffdf",
  "ffffdfff9g37/eg22/9dffb9bg11/ddfffdg19/dfffdffffff9dg10/bg34/dg24/dg21/bg13/bfffbfffff",
  "ag25/bg341/bfffffffeg39/bfffffbg11/bg18/eg138/eg55/eg48/dg18/dg22/dffffff9g59/bfeg10/c",
  "effdg19/efffbg18/bg23/bg233/dfffffbg33/bg11/bfdfffffffeg33/efffefffffffdfffbg535/bg36/",
  "dg16/bdg11/eg17/eg76/ddg52/bdg17/cfffdg24/bffffb9dg10/bg47/bfefffffffffdg23/bffff9bfff",
  "fb9fffffffffag44/dg52/ddg58/bg12/eeg19/bfffffffeg78/eg65/eg28/bg11/dg10/dg10/bg13/9fff",
  "bfffffag43/9dfff9g18/ddg14/bffdg11/dg34/bffffffdfffdffffff"]

/-- Packed bitset 52 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask52 : Nat := sunMask% [
  "g128/efffeg15/bfffffffffeg58/effeg24/dg11/bfffffbg83/dg19/dg11/dfffdg52/eg13/dg47/eg18",
  "9/bbfffffbfffffbffffbbg46/bg129/eg20/bg20/eg44/bg158/eg185/eg26/bfffffffdffffffefbg63/",
  "efffdg23/efefbg49/eg117/eg35/bg11/bfffffffffeg43/bg351/eg35/eg153/eeg22/eg18/cg11/dfff",
  "fffefffeg96/dg95/cfffdg11/dg68/efffefeg14/bg22/bg42/bg24/dg30/dg72/eg19/bg65/bffeg57/b",
  "ffffbffeg38/bbg18/dg10/dg10/bbg16/bg48/bg24/ddg14/bbfdg11/dfffdg37/dg10/"]

/-- Packed bitset 53 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask53 : Nat := sunMask% [
  "g114/eg11/dfcfffffcg11/dg23/cg46/eg27/dfffffffdfffffffffbg172/eg13/dg39/bfffffbfeg155/",
  "eg46/bffffbfffffbg24/dg16/bg117/eg53/eg39/eg30/eg12/dg23/dg35/dffdfffffffeffffffeg16/e",
  "g106/dg22/dg66/eg12/dcffdg23/bg320/dfffffffbfffffffffcg35/dfffffffbfffffbg47/bg511/deg",
  "11/dfffffcg23/eg17/eg84/dg46/eg16/dg24/efffdg192/dfdg71/dg15/eg13/eg27/eg53/efffbbfeg6",
  "2/bg23/eg17/bbg18/dfdfffffdffdg28/bg48/bg108/"]

/-- Packed bitset 54 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask54 : Nat := sunMask% [
  "g126/efeg27/efeg15/eg23/eg40/dfffffdffffbbffffbbg22/bg26/effefdcffefcg28/dffeffffffffd",
  "g19/dffffffeg41/dg21/eg15/bg15/eg15/efffag33/dg140/dg10/bbg16/bfffffbg25/efffefffffedg",
  "35/dffffbbfffffbg11/bffffbdg10/ag23/efffffefffffbg19/efefffffeffffffffbfffffbg20/efffe",
  "g23/efffffffeg35/dffdg10/bbg49/effffffffedffdg28/eg22/eg117/bg69/cg34/ddffdffeg27/eg37",
  "/cffdffdffdg20/eg43/efffffffdfffbg149/bg21/cg33/dfffefdfffbg59/bg285/cg14/9g14/effbfff",
  "fffffcg35/efffffdg173/efbfefffag27/cfffcfdg61/bg42/dg108/dg23/efeg14/bfffffbg22/bg25/e",
  "g49/dg23/dg47/dg23/eg13/bfffffbfffffffeg17/efffeg19/efffefffffffdfffbg36/bg17/bfffffbf",
  "fffbfeeffbg31/efffbg19/efcfffffcffdffdfffffffbbg16/bfffefffffffbg33/dg28/ccfffffdfbbff",
  "fffbffffffffeffffdfffdg31/efffffcffefffdfff"]

/-- Packed bitset 55 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask55 : Nat := sunMask% [
  "g128/eg27/efeg15/eg23/eg81/bg26/effeffcffeg62/dg118/eg213/bg35/eg65/bg35/efffffefffffb",
  "g21/efffffeg35/efffeg23/efffffffeg113/dg169/bg104/dg72/dg29/eg43/eg183/cg37/efffffbg34",
  "5/eg41/cg215/efffeg31/cg245/eg43/bg25/eg121/dg23/eg73/eg11/bg65/bg101/bfffeg70/ddg64/e",
  "fffffcffefffffff"]

/-- Packed bitset 56 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask56 : Nat := sunMask% [
  "g156/eg17/eg23/eg46/dfffffbg55/effeg36/dg31/dg86/bg31/efffeg174/dg34/bg25/efffeg72/dg1",
  "0/eg103/eg23/eg108/eg182/bg69/dg34/ddg33/eg37/dffdffdffdg76/bg171/dg33/dfffffffffbg387",
  "/dg219/efffeg27/dg110/dg149/bg28/bg25/eg73/dg85/bg35/eg23/eg11/bg36/bg23/bffffbg41/bg2",
  "1/dfffffdffdffdg25/bg74/ddfffffdfbg20/dfffdg31/efffffcg10/"]

/-- Packed bitset 57 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask57 : Nat := sunMask% [
  "g156/eg17/eg23/eg51/bg29/bg26/effefdcg65/dg86/bg31/efffag209/bg113/eg103/eg23/eg43/dg7",
  "7/dg169/bg69/dg34/dg72/dg301/bg59/bg545/bfffffbg27/dg289/bg25/eg121/dg37/bg35/eg23/eg1",
  "1/bg65/bfeg67/dfffffdg25/bg11/bg33/dg28/ddfffffffbg56/eg12/dfff"]

/-- Packed bitset 58 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask58 : Nat := sunMask% [
  "g156/eg17/eg23/eg108/effeg187/efffag33/dg175/bg113/eg103/eg23/eg118/dffdg28/eg140/bg69",
  "/dg34/dfffdg68/dffdffdffdg248/dg39/dfffbg59/bg285/dg41/dg41/dg177/efffeg27/dg67/bg42/d",
  "g149/bg28/bg147/dg37/bg13/eg17/efffeg19/efffefffffffdfffbg36/bg17/bfffffbffffbfeeg60/d",
  "fffffdffdffdg25/bg11/bg62/cdfffffdfbg20/dfffdg31/efffffdffffffdfff"]

/-- Packed bitset 59 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask59 : Nat := sunMask% [
  "g156/eg41/eg36/efffffdfffdfffffbfdfff9fffffbfffffffdfff9ceffffeeg23/eg143/cdg16/dg20/b",
  "fccdfbfefffeg26/dffffffffbg137/efffffbfffffb9fffffbfffffbffffb9ffffbfeg23/efffeg11/bg2",
  "9/effffffffddg31/eg27/dg28/eg15/bfffffbfffffbg13/effffeffffbg18/eeg10/eg30/eg11/ddffbf",
  "eg47/effffffdffdfffffbffffffeg18/effffffdfffffdfffffffffefffffffdfffeffffffeg30/dg67/b",
  "g55/eg11/dcdg13/bbg11/bfffffffddffdeeffffeeffbg19/eg23/eg13/dffdffdffdffffffffdffdffff",
  "fbeg10/deg41/efffbbg145/dffbg14/ddfffcddg35/dfffffffbg56/dffbg285/dg11/dg29/dg190/dg23",
  "/ddfffeg23/efffffffdg67/bffddfbg36/dffffbbg18/deg23/eg50/eg19/eg11/dg16/bfffffbfffffbg",
  "16/bg42/bg26/dg11/dg17/dg41/dg15/eg27/bbffffbbffffffeg11/cfffffefffeg19/efffefffffffef",
  "ffbbg19/eg15/bg22/bbeeffbfeeg38/bbg18/dcdffffddfedffdffbffffbbfffffbfffffffdffbdfeffff",
  "ffffbbg19/eg10/effffbg25/cdfefffffbfffffbbfefffbfffffbfdfffdfddfbg26/effeffdg10/"]

/-- Packed bitset 60 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask60 : Nat := sunMask% [
  "g156/eg41/eg108/eg190/efffeg185/bbfffffbfffffbffffbfffffbg25/eg15/bg71/eg78/bg24/eg23/",
  "eg58/bg49/efffffffffdfffffbffffffeg18/effffffdg15/eg117/bg55/eg13/dg34/dfffdg30/eg37/d",
  "fffffdg79/bg149/bg21/dg35/dfffffffbg345/dg11/dg29/dg215/dfffeg23/efffffffdg116/bg242/d",
  "g87/eg33/bfffffffeg41/eg11/efffbg60/bffffbfeeg38/bbg18/dfdfffffdffdffdfffffffbbg16/bg4",
  "8/bg25/ddg14/bg13/dfffdg37/dg10/"]

/-- Packed bitset 61 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask61 : Nat := sunMask% [
  "g253/dg53/eg182/bfffdfbfffffeg179/bfffffbg12/bffffbbffffbg198/bg13/efffffffffbg19/eg41",
  "/eg11/ddg52/effffffdffdg31/effffffdfffffdg59/dg151/bg12/bg22/bg57/dfffffdg11/dg239/dg3",
  "5/dg365/dg29/dg190/dg23/ddg35/dg70/ddg44/bg43/eg198/dg115/bfffffbg66/bg64/bg42/bg20/df",
  "ffffdfedffdfffffffbg17/bg48/bg108/"]

/-- Packed bitset 62 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask62 : Nat := sunMask% [
  "g452/dg49/eg35/bg162/bg10/bg350/efffffffffdfffffbg25/effffffdg23/dg109/bg105/dffdg74/d",
  "g32/dg46/bbg164/dfffffdg35/dfffffffbg345/dg41/dg214/ddg35/dg67/bffddfbg41/bbg242/dg115",
  "/bg35/eg23/eg11/bbg59/bffffbg41/bbg20/dffffddfedffdg25/bg11/bg36/bg25/cdfefffffbg18/bf",
  "dfffdg31/effeffdg10/"]

/-- Packed bitset 63 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask63 : Nat := sunMask% [
  "g235/eg17/dg197/edg37/bfffdfbg192/9g11/bg203/bg157/effffffdg34/eg209/eg50/bg57/dfffffd",
  "g250/ddg35/dg353/dg11/dg29/dg190/dg23/ddg35/dg67/bffddfbg42/bg19/eg222/dg115/bg59/eg32",
  "/eg38/bfffffbg42/bg19/cdffffdffedffdffffffffbg16/bg48/bg108/"]

/-- Packed bitset 64 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask64 : Nat := sunMask% [
  "1111f119191fdddddf331911311111ff919f19133f931131999b9fffffff1511913733bbf99f99111151ff",
  "ffff99bf9b1131357f7777dfa8cdcf082fdf888e5f80044f1004ffffff4f0f0fff2266ff4a0f4f0506ff04",
  "847f6f66ff9f8c4f44464f00444f0ff6ffffff6f26f6928aff049eff8a8afa1082f011fbf1f3f3ff008fff",
  "9182f00082fff0fff20c82f0faaafaf8bff88082f48a8af0f88ff24cf6f526a6f2111991333b3f999f9b11",
  "11911f1111f333bf33333f1111315557551315573f37b3fffffff99f99133111131151999fbb1911f5bfbf",
  "bbdccfcc80ff4f988f8e100f04223f26ffffff100f0f100f24575f55201f06040fa46f6f67f88f8f444f44",
  "f20fc40a0f06111f1f373f37g114/cffc4faffaaaffffff8ff00ffff09f8fff0f9ff021fff333cfff029ff",
  "080aff2a2ffffcc8ff2428ff240cfffc6affa6fbff622g108/7373ff726afffaeafa72f2f36372f2f262ff",
  "6662fff373f3f262f262e6f2666af26362f2faeffa62e2f3eaeaff6a6ff6667ff766f6ff10028008080ff8",
  "888f362222445f4cf2088f00024ff40f200002000014429c8988222222fccfcc001100022044080f020018",
  "25262f22f000fff1080ff8a88ff0220ff0ff0ff0f08ff99b9ff4446ff1022ff2262ff600cffa6a2ff88faf",
  "f002fffa004ff84f0ff0144ff6262fffffff11080f898c8fffffff011c20f108af018a1f191820010f4f09",
  "0c02ffffff632a22fbafaaf76ee6078844ffffff811e1f272e27988d8d888c9feeeeff988cf9aabeabf88f",
  "8f88aebfbafeabb88e898f8f8fffffffaaaeabfccffd888c8f8f8ccd8aff8b889d8deeeeef5f45f6ffffff",
  "888aff1012f2001ff2f000fff202ffffffff0002f60014f20404f22262fff88ffa0000ff664cf6080ff200",
  "11f7a62ef61f1191454c4f8a888a100f01001000f8c88f200e0f988aa8000f0044444f044080ff2222f88f",
  "8840000062004fffffff001805f62632100aa60008af8f8cfe10102404112cffffff00122f100064020224",
  "d88cae1402a4222226f88facffffff02006c0c8f2e041025feaeae1004af000c2f999dbf1004ff22362ff0",
  "a4af44466fffffff00062f4444fffe04afa2262fffffff408f2f02046f28ff3ff0342f37373f10f68f30fa",
  "0ff8fa8ff0f20f14f22ff1ffaf98fe8f98ffaff4f65f10ff0f14f28f72f22ff8ff8f10f20f1bf25f38ff2f",
  "14f20f36f62fff008fff080fff88aaff1111ff3733ff15dfff260fff0028ffceccff1513ff8080ff222fff",
  "8f89ff1040ff0040ff0f02ff3f27ff3f22g109/232f2765cffb898fa3010f030f1f0f014ffb89aff7cd4ff",
  "3093f03216f23410f07232f2f89ff83110f132b0f0fcdffe3010f5bfbefaffffff222affaaaafaf222fa00",
  "10fff800ff0042ff1002f00002f00004f2cc4ff662bff2fafffa8024f24644fdfffffff898fdf626f2190f",
  "c0280f4f888fca180f42081f40fa0fcfffffff18ff608f8ff8090f4a0c0fe06e6f66ffffffa88fc80a1f4f",
  "0e0ff2ffffffae3f6298888f666e6f88888a100042001088f0008f889a8f9888a8222622000402048fa026",
  "3222f88f8a04000f1200c90a1f020010056666661f00b12f2aaf8f888f1f88910f1001ff44cf0f020f3f00",
  "218f8a890f0403ff8181ffffffff8f8f0f00058f88c90f0f034f10f52f2623f111f35ff9fff9d9fb7733f3",
  "5511f3f113ff737fff5115f3d99bfb55dff75551f3f333f3f9bffb5155f3f311f3591fffdff9ff7737f398",
  "89898af8ffcccccfbaaaaf88ff8df8f88f888fafffffff88ca8dcf8c8bcfecedfffffffccf8fbaaaab8b8c",
  "c9889f8b88988dafbeebf1108ff1090ff9888bf11210f11100f9f88fff020fff0028f50300f9cc8ff5008f",
  "f32622fffffff11111f34040f90f02f5f445f72632141482059c1f9c9f8a341400655444f4148f0c1f0fff",
  "ffff0416202636260414a626ff22fddf990414000614400c5f520414f566362ag108/"]

/-- Packed bitset 65 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask65 : Nat := sunMask% [
  "1111f111191fdddddf111111111111ff119f11131f111131999b9fffffff151191333333f99f99111111ff",
  "ffff999f9b1111157f7777df888d4f080fcf888e5f00044f1004ffffff4f0f0f7f2226ff020f4f0506ff00",
  "846f6f66ff8f8c4f44444f00444f0ff6ffffff6f26f61082ff008aff888afa1082f011f3f1f3b3ff008fff",
  "1082f00082fff0fff20482f0faaafaf88ff80082f00282f0f88ff244f6f526a6f2111191333b3f999f9b11",
  "11111f1111f333bf33333f1111315557551115133f33b3fffffff99f99111111131151999f9b1111f5bfbf",
  "bbdccfcc00ff0f888f8e100f04223f26ffffff000f0f100f24555f55000f06040f846f6f67f88f8f444f44",
  "f20f44080f06111f1f373f37g114/cffc4faffaaaffffff8ff00ffff09f8fff0f9ff021fff3338fff028ff",
  "080aff222ffffcc8ff0008ff040cfff46aff22faff622g108/7373ff626afffaeafa72f2f36272f2f262ff",
  "6262ff7373f3f262f26266f26662f26262f2faeffa6262f3eaeaff6a6ff2627ff766f6ff10008000080ff8",
  "888f322222445f44f0008f00020ff00f200002000004028c8988222222fccfcc000100020040080f020010",
  "05262f22f000fff0080ff8888ff0000ff0ff0ff0f08ff99b9ff4446ff0020ff2262ff4008ff2222ff88f8f",
  "f000fff2004ff80f0ff0100ff6262fffffff01080f89888fffffff011800f1088f010a1f110820010f0f01",
  "0c02ffffff232a22fbafaaf76e66030840ffffff01181f272e23988d89888c9feeeeff988cf9aabeabf88f",
  "8f888e9fbafeab888e898f8f8bffffffaaaeabfccffd888c8f8f8cc988ff8b889d8deeeeef5f45f6ffffff",
  "8888ff1000f2001ff2f000fff002ffffffff0002f20004f20400f22222fff88ffa0000ff4644f6080ff200",
  "11f72626f21f1191444c4f88888a100f01001000f8888f00020f9888a8000f0044444f040080ff2222f88f",
  "8800000002004fffffff001005f626321000a400082f8f88fe100024001124ffffff00022f100024000224",
  "888cae0400a4222226f88facffffff020064080f26001025feaeae1004af000c2f999dbf1004ff22362ff0",
  "04af44466fffffff00062f4444fff404af22262fffffff000f2f02046f08ff3ff0142f37373f10f28f10fa",
  "0ff8fa8ff0f20f10f20ff0ff8f98fa8f98ffaff4f65f10ff0f14f28f32f22ff8ff8f10f20f12f25f18ff0f",
  "10f20f36f62fff008fff080fff888aff1111ff3333ff119fff020fff0020ffceccff1513ff0080ff222fff",
  "8f89ff0000ff0040ff0f02ff3f27ff2f22g109/232f2745cffb898fa3010f030f1f0f010ffb89aff7454ff",
  "3013f03014f23410f03232f2f89ff83010f13210f0fcdffe3010f5bebefaffffff222affaaaafaf222f200",
  "10fff000ff0002ff1000f00002f00004f2444ff4222ff2faaffa0000f04644f5fffffff898fdf626f2180f",
  "c0080f4f888fca180f40081f40f80fcfffffff18ff608f8ff8080f420c0fc06e6f66ffffff888fc80a0f4f",
  "080ff2ffffff2e2f6298888f666e6f88888a100000001000f0008f888a8f9888a8222222000402040f8022",
  "2222f88f8800000f020041080f020010056666661f00912f2a2f8f888f1f00110f1001ff44cf0f020f1f00",
  "218f8a890f0403ff0181ffffffff8f8f0f00018f88c90f0f030f10f52f2623f111f35ff9fff999fb7333f3",
  "5111f3f111ff733fff5111f3d99bfb555ff75511f3f333f3f99ffb5111f3f311f3591fffdff9ff7737f398",
  "898988f8ffcccccfbaaaaf889f89f8f88f888f8fffffff888a898f8c8bcccccdfffffff88f8faaaaab8a88",
  "c9888f8b88988dafbeabf1008ff1090ff9888bf10010f11100f9f88fff020fff0020f10300f98c8ff5008f",
  "f32222fffffff11111f30040f90f02f5f445f72632141480041c1f8c9f8a141400445444f4148f041f0fff",
  "ffff04160026362204148026ff22fd9f990414000614400c1f120414f5263622g108/"]

/-- Packed bitset 66 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask66 : Nat := sunMask% [
  "dfddfdbfffbfdffdfffffdfdbfddf9ffffffffdfff9fd9bf9fdbbfffffff9fd9b9bffffbffffff9fdffdff",
  "ffff9fffbbg12/dff9fdefeaafdffaffdfecfdcfddedffffffcfcfeffffaefffdaaffffdafffccadffefff",
  "ffffffcfcfffcfccedffdg21/effeffeeg11/dfff9fffffffccffffddbf9fcdafffcffffeccg15/eccffde",
  "edefffddffbg12/9dffb9bffbbf9dfffbddfdfd9fdffbffffbfffffffddddfdffffff9ffdg20/9fffbffff",
  "fff9ddfbbfdddfdffffffdddfffafffef9cffafdcefffaeffefffffffdfdg11/dfffbfffbf8ccfafefefff",
  "ffffffeccfefffffff9fffbffddg336/bffffeefffefafbfefefffffefbfeeefffefefffffffffefafbfff",
  "efffeeffbfffffbfffffffeeffffeeeg17/effbffbfbaffafffefaefffeeffeeffeffeeeefeeeeefffffff",
  "fefaebffffffbeebebaeeffbffffffaeffffefeeefbffffbeefeefefffeffdd9fffffaaffcf8affceefffc",
  "ffeffefeaffdfffffccceffddfaffefeaffef8effeeg10/ccfffffccfffddffffcfcg14/bffaffcffcffff",
  "ffff8fdcfffffeffcfceffdfdcfdg38/ddfdffffffefdeffeffeffbddffdbfffffeeffffdceffdfffffffe",
  "efffccfffffefffbg18/aeg11/ccfffcfcffd9ffffbg123/9b9fffeeffff8ebfefffdffdfe9fefeaffcdg1",
  "0/edfbffffffffefeeffffffbfffffffcdfadfffceffffffffcdcfdfffeff9dffbfafeeafaffffffefeff8",
  "cdfefffffffeefeeffffffffedeafdcfcefdcceafaeeg15/ceccef9ddfbfefdceffffeeg109/9dffbfffff",
  "fffefaaffcfeff9cffefffffefdcfeefbeffaffcfeff9effafdcfffffeg10/9cffffdfffffbdffbg10/eeg",
  "334/efffefefbfffefffcfcfffefefffcfefffcfef9fcfefbfcfffffcfffffefffbfffffffcfffffefcfdf",
  "ffffffefcfdfffeffffffffafffeg13/beffeffeffeg19/8dffef8cdfedeeg10/acdfffcedfef9fdffffff",
  "fffefffef9dfbbfeffeff9cffabdcg11/efeafccfeef9cf8f9bfffab8cfcff8cffa9aefffbffffff8cffaf",
  "dffdffffffffecfcedeffeefffffffaffbffbffbafdffdff8fdde9ffefffefcfefbfcba9bfffab8fffffff",
  "c9abg12/cfcfadcfeded9fdffbeg12/dddfffffffffdfdffffffffddddg14/ddddffdddfffddffffddddg1",
  "4/dfdg10/ddffffffdffffffff9dffffafffffccffeffeg11/effbfeeffefffffffdcffefffffafefffeg1",
  "3/beffafcfffedddffbbecffedefffeffff9bffffbaffffcfffffffdfffdf9fffefffffeeffffcedg10/ef",
  "fffaag17/bdfffcedfffffbfffdfdfffeffffffffaffebfdfffeffffffdefdcedfffeafefffefffffffffd",
  "eafaffeafbfffafeffffbffffff9fffbdffffffdfdffffffefdeffeeg109/"]

/-- Packed bitset 67 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask67 : Nat := sunMask% [
  "dffffdbg16/dfffffdg12/9fffff9g11/dg29/9g17/dfffffefffafffffffdfffffeg39/ag68/dfffdffff",
  "fffdfffffdfffdfeg35/efffffdg16/ddfffdg12/ddffffdg17/ddfffdffffffdg35/ddfffffffffdfffff",
  "fdg17/dg35/bfffbf9fffbg25/bg390/efffbg31/eg47/eg23/eg38/eg17/effdffffffffaffffffffefff",
  "ffcg11/dg26/eg26/dfffffeg16/bg17/dg17/dffffdg41/dg19/dfffdbg11/dcfffdg19/eg22/bg22/d9g",
  "233/dfffbg47/bfdfffffdg29/9fffffefffeg572/cg11/dfffffdfffdfefffffdg29/efffdg11/dg61/dg",
  "52/9dffffeg11/dcg28/bffffb9dffff9fffefag30/dfffdefffefffffffag17/cffffdg12/bffffdbfffb",
  "f9fffffffffag44/dg22/dg17/ddffffdfffffddg58/ag12/eg28/deg40/ddg134/bg12/dfffffdg28/bff",
  "fffag151/"]

/-- Packed bitset 68 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask68 : Nat := sunMask% [
  "g245/bg65/bg144/ag29/bfffbfafffbg475/bffbfbbffbg14/eg11/eg12/efbfbffffffbffbffag11/bff",
  "fffefffefbffffbeeffefeg14/bbg52/bg50/bffbg14/ag11/eg59/efffffefffffbfffffbg29/eefffffe",
  "g22/ag23/bg128/bbbg13/efffffffffbfffffffeg11/effbffffffffeffeg23/eg19/bfffbg14/effffbg",
  "11/eeffeffffffffeffeffefffffeffaffeg16/eeffefbfffbfefffefffffeg113/bg35/efffffag11/bg3",
  "5/bg11/eg362/eg11/efffbfffffffeg23/eg11/eg16/afffeg13/bg35/aeffefeeg10/bfffffeeffefbg1",
  "1/efffffbffbg15/eg28/bfffebaeffffaeffefag35/efffefffffffag17/ag17/bfffbfbfffafag27/bfe",
  "fffefbg125/bg18/eg29/eg28/bfffbg11/bbfeg13/bg25/bg33/bg54/bg47/bfffffag41/eg109/"]

/-- Packed bitset 69 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask69 : Nat := sunMask% [
  "g114/efeeg10/effdffdffdffffffffdffffffefffffeg10/ceg20/effefdffdg44/dfffffffdfffffffbf",
  "dfefag32/eefffffdg144/eg37/bfafcfbfeg23/bfffffffdg336/bffffeefffffffffefeg29/bffffffff",
  "feeg24/eg17/efffffbfbfffag10/eefffeg37/bg22/eeeg38/efffffeg11/dg23/eg24/dffffddg24/bg3",
  "5/dfdg39/dfdg24/bg12/eeg22/eg22/ag17/efcffdbg239/bg45/bfffffffffcg23/cdg10/ddg557/eg15",
  "/efcfffffffffdfffffefeg15/cfffffeg17/efcfdfffffffffdfdfffeg63/ddg23/dg27/effefffffffff",
  "eg23/efcfdg18/eg20/dg14/effeg136/dg16/ddg46/ddg21/bg12/eg29/eg39/dfdg19/bbg40/eg17/abg",
  "23/eg16/effffffffaffeg17/cedg24/bfffbg33/dg123/"]

/-- Packed bitset 70 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask70 : Nat := sunMask% [
  "g113/defffeg12/dffffedg48/efffffeffffdg47/dg15/bfdfffag31/dfffeg129/dffffffffeffcffaff",
  "cg38/bfeeffbg13/eeffeg358/efffefafbfffefffffefffeg17/efafbfffffffefffbfffffbfffffffeff",
  "fffffeg29/afffefeeffffefffeg23/efafbfffffffffbfbfefffbg15/eeffffffffefeefffffeffffdfff",
  "ffbaffcf9fffcfffffcffeffeffaffffffffcfdeg14/ef9fffeg11/eg11/dfffffcfdg14/bffag23/eg55/",
  "dffffffefffffeffefffdfffdbfffffeefffffeg11/eg11/eg22/ag22/dbg128/dfdfffffffff8effefffd",
  "fffffffefeag14/effbffffffffefeg15/effadfffeeffffffffefffdfffeffffffffbfffag14/dg23/eg1",
  "1/cffbffeg17/effffbdfffffffdefffffeg110/dg11/efaeffcfefffcffefffffeffffffffeffaffefeg1",
  "5/eg11/eg10/bg350/efffefefbfffffffdfcfffefefffffffffefefffefffbfffffffdfffffffffbfffff",
  "ffefffffefefdfffffffefcfdfffeffffffffbfffeg17/effeffeg25/aeffffeeg10/aeffffeeffeg13/eg",
  "11/effeffbffffbfeg11/eg11/efaffbffffbbg11/affffbg24/eefeefeffeefffffffbfffffbfffbg29/b",
  "fbfffbfbg27/bfffffffbg18/dg23/dg88/bfffffffffeffeg29/effffffffbg19/beffaffffffdfdfffff",
  "cffedffffeffffdffffffbffffcg17/eg12/eg16/abg17/bfffffeg25/effebfffffeffffffdfffcedfffe",
  "g18/bfffffbfffffbfeffffbg10/bg19/effeeg109/"]

/-- Packed bitset 71 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask71 : Nat := sunMask% [
  "g126/7ffff7g23/7g18/7g11/7g11/7ffff7g18/7g10/effffff7ffffbffffff7ffffffff7ff3ff3ffffff",
  "ffeffffffffbfafffffebffffffffbfffffffa6ff7ffffffff7ffff77g11/7ff7f77ffff7ffffff7ff7ff7",
  "ff7f7g30/7ffff7g15/7f7g12/ebffeffafffffeffae7fffb7ffffff7fffffffffb7fffff7faffaf6effae",
  "ffffe7ffffbf6effe6ffffff6efff6g444/7ff7f7ebg10/3ff3a36fffefffffff6ff7effffffffaf3f3aaf",
  "fefbffbbb2afbe3ffffefaaffef2af3efaaffbb6effef6eg11/bffaffafbfffaf3ffffffag14/ef7ffffff",
  "fffaffaffef7effefffffafffffafffffaf3fffefffffef7eg13/7bg16/6g11/6g11/3bg16/7bfbf3fbfff",
  "efffffe2ffff7ffffffefffff6g17/eeffffbag16/eefffffefffffeg16/affffffeffffbg11/ag11/eeg1",
  "15/7f7g13/affa3ffffaag19/efff2feffeffef7e6fffbe3fbffbffeffe6fafbeg12/7fef7ff7fffff6fff",
  "efffffff7af7af6ff7afffffff6ef7effffffffafffffeffef3ef7af2affeffaffaffffffffaf7efaeffbf",
  "eef7effeffeg116/bffaffafffffaffafffffag14/effaffefffffaffaffffffffaffeffaffaffeffaffbf",
  "ffffaffbffeffeffeffeg11/ag11/bfffffbg11/efffffeg11/bfffffbg11/afffffefffffefffffbg236/",
  "bfffffafffbfffffffff7fffffffffefffffef7f7faf7f3fffffffefff7fffff3fafffffefffffeg11/eff",
  "fffff7fffffffffbffeg13/6fffe6g13/effefbffffeffffef2fffe66effe6ffffffaaffeeeaffef6efff6",
  "ffffffeefff6g10/effefbfafeffe2ffffeag13/efffefff7f2feffeffeffe6fffbe2feffeefffffffef3f",
  "bfefff2fef7f7fef7e6ffffff6fffafffffffbfffbfefffag13/3fffafbfffffafffag17/efffffafefffe",
  "f2g20/7f77g11/7ff7f7fff7f7ffffff7fffff7ff7g14/7ff7f7g12/7ffff7fff7f7g12/7g12/bfffffeff",
  "ffbaffffffffag11/efffffffbaffffffffafffffeffffffffeffefbaffafffffeffaffbfffffefffffeff",
  "ff7fffbffaffbfffbg10/b2fffffffff7efffffeefffffffbffefffffbffbffeafffffffbffb7fff3e2fbf",
  "fb3fff7e7fffff6fffff7efffbffefffafef7f3eff7e6fffffffeffeffffffffef7f3eeffafeeffaeefffe",
  "2fffffffeffb6eef7e6eefff2fffff7eeffeeg108/"]

/-- Packed bitset 72 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask72 : Nat := sunMask% [
  "g131/7g42/7g58/eg11/bg21/7g43/bg12/7ffff77g14/7f77ffff7ffffff7ff7g38/7ffff7g15/7f7g12/",
  "efffeg11/ef7fffbfffffff7g18/efffffeffag13/6effeg463/eg14/7e76g11/6ff7fffffffffefbfbeff",
  "ffffffbfb2g11/aeffff2fffffbffffb6effefeg15/bffffbg12/bg103/6g11/6g11/bg17/7g17/7ffff7f",
  "fffffefffff6g17/eg23/eefffffefffffeg16/ag23/bg128/7f7g22/bag19/efff2fffffffef7eeg13/ef",
  "fe6feg15/7fff7g12/eg10/7efefffbfffffffeeg11/efffffefffffef7af3g18/effffbfffbfefffeg125",
  "/eg17/bg17/ag35/bg11/bfffffeg35/bg35/bg29/bg266/efffffffff7fefff3fffffffeg17/efffffeg1",
  "1/eg20/eg13/7g39/ee6eg15/eeeffff7ffff7ffffffeffff6g15/bfafffff6g29/2fefffffeffeeg29/3f",
  "ffff7fffff6ffffff6g17/efffbg13/bfffafbfffffag27/afefffff3g20/7ff7g14/7fffff7g14/7ff7g1",
  "7/7g14/7g23/7g116/7ffffffag17/b3fffffffff7efffffeg17/bg17/b7fffff2fffffffff7f7fffff6g1",
  "0/bffffffefff7fffffff7g21/7g12/ag17/bg23/eeg108/"]

/-- Packed bitset 73 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask73 : Nat := sunMask% [
  "g131/7g113/bg65/efff7ffffffff7ffff7g15/7g14/7g41/7ffff7g15/7f7g42/7g24/eg16/6eg10/6g45",
  "2/7f7g15/3e3eg11/7ff7g14/ag11/ag11/aeffef2fffffaffffb7g21/bffffbfffffbffffffbg103/eg59",
  "/7g17/7g17/eg24/efffffeg22/ag11/bg140/7f7g17/bffffbag33/7e6g16/eg18/7fff7g23/7ffeg11/e",
  "eg23/ef7ffbg23/affffffff7g126/bg35/eg35/ag11/bg469/eg41/eeg16/efffff6g16/7g15/bfafffff",
  "2fffffag25/efffffeffeeg29/2fffff7fffff6ffffff7fffbg71/bfffffff7g38/7g41/7g14/7g23/7g12",
  "3/bg17/bbfffffffff7efffffeg35/b7fffffafffff7g11/6g10/bffffffag11/eg52/bg12/2g10/eeg108",
  "/"]

/-- Packed bitset 74 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask74 : Nat := sunMask% [
  "g131/7g23/7g18/7g28/7g18/7g17/7g11/7ffffffff7ff7ff3g19/efffffeg17/eg126/efffeffffffffe",
  "ffeg23/bffffffffeffefeeffeg13/eeffeg457/7ff7f7eg14/7e76fffefffffff7ff7g11/bfbaeg10/aff",
  "ffbffffffaeffef6ff7ffbffffb6fffefeg15/affffbfffeffffffffeg14/eg14/effeffeffefffffeffff",
  "feg11/eg22/7g17/6g59/7g11/efffff6g17/effffffeg16/eefffffefffffeg16/ag152/7f7g13/effeg2",
  "6/efff6fffffffef7eeg13/effeeg17/7fff7ffffffff7fffeffffffffef7efffffefffffff7ef7effffff",
  "ffefffffeffef7ef7ef7eg19/7ffbefffffff7efffffeg128/effefffffeg14/effaffefffffeffeffffff",
  "ffefffffefffffeffaffffffffeg14/eg11/ag29/efffffeg35/eg258/bfffffffff7fffffffffefffffef",
  "ffffef7f3fffffffefffffffff3g33/7g12/eg13/7fffeg19/bffffeg12/6efff6ffffffaeffffeffffffe",
  "fff6ffffffeffff6g15/bfaffffe6g29/2fefffffeffeefffff2fefffeg13/efffafff7f7fff7f6ffffff7",
  "g35/bfffbfbfffffbg27/bfffffff3g20/7ff7g14/7fffff7g14/7ff7g14/7ff7g23/7g14/7g24/eg20/ef",
  "fffffffeffffffffefffffeg13/beffaffffffffeffffffffefffffeg11/ag18/7g10/efffffeeg10/eg12",
  "/bg10/bffffff6g17/6ffffffefffbffffffefffff7efffe7g21/7g12/eeeffff2g10/bg19/efffeeg108/"]

/-- Packed bitset 75 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask75 : Nat := sunMask% [
  "g131/7g132/7ff7g17/bfafffffebg16/eg126/efffeffbg44/efeeffeg13/eeffefffffffeg449/7ff7f7",
  "eg14/7e7g12/7ff7g14/eg11/eg11/eeffef6g11/7fffff7g15/bffffbg99/bg40/3g18/bfbf3g12/6g17/",
  "7g17/eg24/efffffefffffeg16/ag11/bg140/7f7g16/eg26/efff2feffeffef7e6g13/effeffbg19/7fff",
  "fffff7g14/7g14/7ef7g15/effff7ff7ffbg18/bffffbffffffff7g126/effbffffffffeg23/effefffffe",
  "ffeg14/efffffeffaffbffffffffbg23/eg35/eg29/efffffeg11/bg344/bg40/bg17/eefff7ffffffaeff",
  "ffeg22/7g10/effffbfafffff6g23/efffff2feffffffffeefffbf2feffeeg11/bfffffafffffffff7f6ff",
  "ffff7g75/bfffffff7g22/7g15/7f7g36/7ff7f7g12/7ffff7fffff7g12/7g123/ag28/7efffffeeg34/bf",
  "fffff6g17/6fffff7ffffbffffffag31/eg15/eeffff6fffffffeffbffffff7g16/eeg108/"]

/-- Packed bitset 76 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask76 : Nat := sunMask% [
  "g111/eefffffffffceffffcffdfffeedffffffffcfeffffeffffeeefffffffffdeg16/cfefffcefdffcg16",
  "/eceffffbffffe8efffeeefffffffdfffbfffcffffffdbfdfeag11/9ffffffffbffffffff9ffdfecefffcg",
  "125/cefeffeffeffcdffffccg16/caffffd8fafffffffffbfbffedfbg15/cfeffecfffff9ffffddfffffbg",
  "120/efffffefbfffffffffcg25/bfffffffffdfbg21/efdg133/eeefffeeafbfefefffffefffeeag11/bff",
  "fffbfffffffffefafbfffffbffffffffefffffeefffeeg16/cdfedfebaaffffffffeeefffeg11/c8feffc8",
  "fafffffffffbffffc99bbffffbbffffffff9ffdffeefffc8feffdddfdffbffffeceffffaeafffaefffcfef",
  "ffeffefffffbffd9ffffcfeefffafafffbffffefeffffffbfffffffffcfffffeeeffddffffddg18/aafffc",
  "cafffffffffdfefffcaafffceffffd9ag11/bg27/cceg20/eeffffefffffefffffeg11/eaffffcfffffeg3",
  "6/8fffffcffdg31/dafffffdffffddfffff9fffff8g11/ag10/dfffbg20/cfffff8g11/bg17/eeeffeg11/",
  "eeaaffeaeffffaaaffeafaffffffffefabg15/afafffefeg27/efafff8g10/ddg13/effdcdefffffbfffbf",
  "fffd9fbg21/cdfffd8fefffddffffbg112/cfefffffffffdfafffefefffcfefffffffffcfefffcfffffefe",
  "fffffffffdg25/efffcg18/cfefffffffff8aag15/9fffffbfffff8bafffeeefffbfffff9affffffbfffff",
  "ffff9ffdffcfedff8g11/bg226/eaafffefafbfffffffffcfffefefffcfag21/ddffffffffbffffffffeff",
  "ffeccfdffffffffddfdffbffbfdcfefffbg10/ccg10/eafeg21/bffffc9ffbg14/afeffedfeffeag11/bff",
  "bg14/eefffeeffffefcedfeffeffefeeffefcedfeeg31/effffdfdffffeffffdfdg115/ddg11/dg10/ddg1",
  "6/ddg35/dg10/ddg22/efefffceefffeeefffffffffefeaffeafeffffffffeeeffffbfbffffeg16/afafff",
  "eefdfcbfeffdfffdffbfffffdcefffbbbfffbafbffdg12/aafffffeffffcedffbbabffffbfff9abg15/9fb",
  "dffdfedg14/bffbffffffffbfbffc9febfcdcfdfdfcedfe9efffd9g17/bfbffefeffffffbbg10/adffffff",
  "fddg14/bg108/"]

/-- Packed bitset 77 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask77 : Nat := sunMask% [
  "g128/cffdfffffdffffffffdffffffefffffeg11/eg22/eefdffcg52/dfffffffbg40/eefffcg143/ceg37",
  "/bffedfbg20/ecg138/eg17/cg25/bfffffffffdg25/dg134/eefffffffffeg31/bfffffffffefffffffff",
  "bg15/efffeeg24/ag10/eefffeg12/dg32/bg14/eefffecfffffddfdg15/efffffffffcfefffeg11/dffff",
  "fcfeg17/eg27/ddffffddg18/bg35/dg40/edg39/eg66/cg41/dffffddg11/dg22/dg24/cfffffeg148/dg",
  "35/ddg23/cdg10/ddg556/eeg17/cfffffffffdg23/ddg22/eccfdffffffffddfdg67/ddg23/dg20/bg19/",
  "efffffffeeg14/efcfdg39/dfdg151/ddg16/ddg46/ddg34/eeg13/bg51/effdfeg25/bg35/cg17/abg23/",
  "edg17/bg19/ddffffdfceg29/bffeffffffffbbg19/ddg14/bg108/"]

/-- Packed bitset 78 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask78 : Nat := sunMask% [
  "g122/cg13/edg21/eefffffffffdeg16/cfefffcefdffcg29/cg14/dg14/dbfdg32/dffdffdeg138/effcd",
  "g29/dfag11/bffeffbg15/cfeffecg353/eeffffeafbfffffffffeg23/bfffffffffefafbfffffbfffffff",
  "feffffffefffeg53/ecfeg39/dffdffeffffecfffffddg18/ag17/efffffbffffffffcffefffffafffffff",
  "feg29/dfffffdg19/affffcg11/dg17/ddg41/cg33/eg23/efffffeg36/cfffffcffdg44/dg11/dg22/dg3",
  "0/dg30/eeg20/eg11/effaffffffffefeg18/afffffeg27/efafffeg11/dg13/effdefeg14/ddfbg21/cdf",
  "ffddfffffdg130/dfag21/efefffcfffffefefffffffffdg25/eg361/bfffffffffdg33/ddffffffffbg14",
  "/ddfdffffffffddfdg88/effedfeffeg43/cedg13/efcedg39/dfdfffffffffdfdg205/dg29/dg23/effef",
  "fffffffeffffffffbg23/affffffdfcfffffdfffdg15/bbffffeg18/bfffffeffffdeg16/abg17/bdffffe",
  "dg28/bffcffeg10/ceg29/bffefffffffffbg10/bffffffffddg123/"]

/-- Packed bitset 79 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask79 : Nat := sunMask% [
  "g128/dffdfffffdg115/dg53/dg143/cdg16/dg20/bfffdfbg27/dg176/bg233/bg74/dg52/edfffffdg34",
  "/eg11/dg197/eg108/dffffddg11/dg22/dg30/dg148/dg35/ddg35/dg586/dg23/ddg35/dffdg67/ddg44",
  "/bg28/edg211/ddg64/ddg49/bg59/eg33/dg37/bfffdfbg42/bg216/"]

/-- Packed bitset 80 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask80 : Nat := sunMask% [
  "g122/cg12/eedg20/eeg30/efffdffdffdg30/eg213/ddg43/bfffffbg15/dfffffdfffffdg138/efbffff",
  "fffffeg25/bfffffffffdfbg23/dg134/efffffeafbfffffffffeg23/bg11/bfbfffffbffffffffeg65/cf",
  "eg39/dffdfffffffecfffffddg23/eg12/efffffbg35/bg20/dg30/cebfffffffffdfefffffbg52/dg33/e",
  "g66/cffffffffdg44/dg11/dg11/eg10/dg24/dfffffcg30/eeg65/ag87/dg23/ddfffddfffffdg132/ag3",
  "5/eg70/eaag33/eeg10/dfffffffbg15/dffdffcg248/bfffffffffdg33/ddffffffffbg14/ddfdfffffff",
  "fddg90/efffdffffeeg14/bg14/eeg11/cedg20/eg36/dfdffffeffffdg207/dg56/eg17/bg30/dfdffeff",
  "dg25/afbg40/bffffbbg17/bdfffffdg17/bg216/"]

/-- Packed bitset 81 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask81 : Nat := sunMask% [
  "g110/eecdffefefffeeffffeff7ffdec5g20/eeffffefefffdeeg12/dffcecfffefcdffeg17/cfffff9g20",
  "/dg20/abg10/bbffffaffaffbffaff9bfdffebfcffaffeg121/ccfcfffffcff88f9ffc4feg15/7fdffffff",
  "fff7ffffbbfaffe7fafff6fffffafeffe4fcffe2fdffb3g11/7g329/77ffff6ffffaeefafef7f7fff6g10/",
  "6g10/e6ef2ffeeffff7ef2fffff3fbfffbfae6fffbeffffafff6ff7ffffef6ffffd7c5feg11/ef7e6g14/c",
  "fcfffffffffeffeffffeffeddeefeeffefecfccfedfccfee7efffdfdfffddfffefff6fff5fffbffcffcbbf",
  "ffcf7ffffffcg11/dffffffffb3fffffbfeffe35effa7ffffabfeffe77fffa73fff97fdfff75g15/bcf8ff",
  "bcfafffffffff5ceg38/bfffbfbfffbff7ee6fff9edg19/dcffffbfffffefffffeg17/eeg10/afffbg14/a",
  "g10/a8fffffaffdg20/5ff7g14/5ff7ffdff7ffffffff5g10/bbg10/dfff3ff7ffffb9g11/7ff7f91ff7fd",
  "5ff7fffff7fff5d5g43/e3ff7fffeeffc56e6g13/e1284feb9cfffffffff19d5fe76f6feffffff0fafffff",
  "fffcf5efff5feffffffffef7effffffffbfbffffefefff13affe6fffffdg10/a21effc9fefff11bffeffeg",
  "110/dffdffeffcff8fa8ffef7effff6eg11/dffffffffef6fffbffaffdf7bffafffffeffdffaf28ffbfbdf",
  "fffffffdff9ffffeefffcfcfffff8fffefafffdg17/efcfffffffffeg11/dfafffefffffefcfffdfcfffef",
  "cfffcfcfffffbfffffeg112/ef7fefffff8fafefdfff4g13/efeg13/efffffffcf2f6g11/cfff2f5faf9ff",
  "fcfffefdf1f5g14/bffffbbffbfffffffff5g10/dg10/bfffbfffffffd5ff7fbbff3fbfffbff37f7fffdfd",
  "fffffffd9dfdff77fffd4fdffe0fdffffffffc4ff6ff7ffeg20/affag13/e6ff6fffffffe9ffffa3ffffe2",
  "ff2fffffffe7ff6fccecffe6feffaaafafd4fe6ff5cccffffffffdfdffffffffa2ff2fbaebfffffeefe3ff",
  "2fe8fcefefaaffaa9c9fa9fcafd9bbdff76e6g109/df5f7g14/77f7fff5f7g32/77f7g14/77f7fff7f7fff",
  "ffffffdffff7ffffcffcdfafffffdfffffeffefffffeffffffffeffeffffffffeffffffffafffffeffffff",
  "ffeffcffaffefffffcdf8ffcffdff9fffffeffffccfffff9ffffafbfff7fffff5c4g10/cg16/eaffff2bff",
  "ffffbfffffffffb9dffffc0g17/6feffe7ffffbffeffeafefff7ffffe7g19/efff6ffffbfffffe6fffff6f",
  "ffffbfeffa6fffff3feg11/effeeg108/"]

/-- Packed bitset 82 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask82 : Nat := sunMask% [
  "g116/efefffeg41/efffffffeg17/efffefefffeg66/bg11/bffffeffag154/effaefbg38/bffaffeffaff",
  "feg11/efeffeeffffbg353/bfffag31/efffag11/afffffbg19/ag54/efeg12/effffeffffffffeeffeg46",
  "/effffbg42/effeffeffeg17/efffffbg26/bfffeg106/eg23/eg42/efffffeg178/effffffffeffeffeeg",
  "16/aefeffeg27/efag26/effeffffffffbffffffefefffffag20/eeffffeg14/eg122/bfbeg32/efffffbf",
  "fbffffffffag14/ag23/eg11/afffefag21/efeg23/afffeg17/efefffeg244/bfffbg31/bfffbg13/bfff",
  "bg89/eg13/eeffeg13/efffffeeg14/effffffffefeffeeg41/eg49/eg254/effeffffffffeffffffffaff",
  "fffeg17/efffffeffag14/eg11/bg29/eg17/effffbbg17/bfffffeeg17/eg10/bffeffeag31/effffffff",
  "bfffffeefffffeg10/bg23/eeg108/"]

/-- Packed bitset 83 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask83 : Nat := sunMask% [
  "g131/7g135/bg19/afffffefffffffffbfffffffeg130/effag44/effeffeg14/effeg462/7g15/7e6g34/",
  "effffffffefffefffffffeffeeffffeg18/6g10/effffbg42/effff7eg11/eg10/3g11/7g18/bg62/bg83/",
  "bfffbg165/7f7g47/7fffffffff7f6g16/befffbg17/7g23/7g15/ef7fffffffffbg13/7fffeg17/bf7g11",
  "/7g126/effaffefffffeg32/bg11/afffffefffffeffeffbg20/eg11/afffffeg47/eg11/efffffefffffe",
  "g284/bfffbg11/7fffffbfbg31/7g25/7g43/efff7fffffffeg27/7g10/effefbfafffff7g47/2feffeeff",
  "fffffffbebfffffafffffffff7f6g113/7g17/7g39/7f7g17/7fff7f7g55/eg11/effffffffefffffeg11/",
  "effaffefffffeg17/eg11/bg29/eg17/eg23/bfffffe6g17/6fffff7ffffbffeffeag31/efff7g11/effff",
  "f6fffffffeffa6fffff3g16/eeg108/"]

/-- Packed bitset 84 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask84 : Nat := sunMask% [
  "g122/eg35/eeffffefeg23/efffffffffeg65/eg17/effag154/effaeg40/bffafffffbfffeg11/efeg357",
  "/efffffeffag20/eg11/eefefffefffffffbfffffbffffffffeg10/eg54/efeg17/efffffffffeffeg35/e",
  "g10/eg47/eg59/affbefag104/eg54/eg11/eg76/bg15/bg99/eg24/beg23/eg10/bg38/bfbg11/bbg164/",
  "bfag106/efag21/efefffffffffeg13/bfffeg23/eg244/bfffbg31/bfffbg17/bg104/effeg19/eeg28/e",
  "eeg34/efffffeeg36/eg287/ag23/effffffffaffeg23/bffffafbg22/eg17/affffbbffffffbg10/bg24/",
  "eg10/bffeffeag40/bg23/ag24/eg108/"]

/-- Packed bitset 85 in the quad geo3r07pos z certificate. -/
noncomputable def certificateQuadGeo3R07PosZMask85 : Nat := sunMask% [
  "g122/eg35/efffffffeg33/eg241/effeafbg39/bfefffffffffefffffbfefffefefffbfffffbg341/77ff",
  "ff7ffffffffbg20/7g10/e7ff2g17/3fffffbfff7g16/7g14/7g44/effeffffeffffffffeeffeg35/6g10/",
  "eg47/eg22/7fffff3g11/7g16/efbffbffbg56/bfffbg79/bg18/ag11/efffffbg23/7ff7g43/bbg17/7ff",
  "ffbg24/7g12/7f7g47/7g27/7b6ffbg11/3fffff7g11/7g30/7fffffffffbfbg33/b73g10/7g130/bg41/b",
  "g11/afffffeg11/bfbg12/bg17/afffefag21/eg11/eg17/eg13/efffffffffefefffffbg120/7fffffffb",
  "g39/eg27/7f7fbfbg11/3g16/bg40/bfffbg13/bfffbfbfffbff77f7g20/7fffff7fffff3g41/ag29/bfff",
  "ff3fffff6g11/7ff7ffffffff6feffeeg35/6g16/e7ff7feefeg17/eg126/7g74/7ff7fffff7g14/7g52/e",
  "ffffffffeg17/efffffeg11/efffffbg17/bg29/eg17/eg23/bffffff7g28/bffeffebg31/efff6g17/6ff",
  "fffbffffa7fffff3g16/eeg108/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R07PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R07PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R07PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R07PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R07PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo3R07PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo3R07PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo3R07PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo3R07PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo3R07PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo3R07PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo3R07PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo3R07PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo3R07PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo3R07PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo3R07PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo3R07PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo3R07PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo3R07PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo3R07PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo3R07PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo3R07PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo3R07PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo3R07PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo3R07PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo3R07PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo3R07PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo3R07PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo3R07PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo3R07PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo3R07PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo3R07PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo3R07PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo3R07PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo3R07PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo3R07PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo3R07PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo3R07PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo3R07PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo3R07PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo3R07PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo3R07PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo3R07PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo3R07PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo3R07PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo3R07PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo3R07PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo3R07PosZMask47
private noncomputable def m48 : Nat := certificateQuadGeo3R07PosZMask48
private noncomputable def m49 : Nat := certificateQuadGeo3R07PosZMask49
private noncomputable def m50 : Nat := certificateQuadGeo3R07PosZMask50
private noncomputable def m51 : Nat := certificateQuadGeo3R07PosZMask51
private noncomputable def m52 : Nat := certificateQuadGeo3R07PosZMask52
private noncomputable def m53 : Nat := certificateQuadGeo3R07PosZMask53
private noncomputable def m54 : Nat := certificateQuadGeo3R07PosZMask54
private noncomputable def m55 : Nat := certificateQuadGeo3R07PosZMask55
private noncomputable def m56 : Nat := certificateQuadGeo3R07PosZMask56
private noncomputable def m57 : Nat := certificateQuadGeo3R07PosZMask57
private noncomputable def m58 : Nat := certificateQuadGeo3R07PosZMask58
private noncomputable def m59 : Nat := certificateQuadGeo3R07PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo3R07PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo3R07PosZMask61
private noncomputable def m62 : Nat := certificateQuadGeo3R07PosZMask62
private noncomputable def m63 : Nat := certificateQuadGeo3R07PosZMask63
private noncomputable def m64 : Nat := certificateQuadGeo3R07PosZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo3R07PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo3R07PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo3R07PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo3R07PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo3R07PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo3R07PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo3R07PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo3R07PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo3R07PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo3R07PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo3R07PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo3R07PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo3R07PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo3R07PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo3R07PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo3R07PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo3R07PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo3R07PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo3R07PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo3R07PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo3R07PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [69881, 25256, 8126, 75789, 69909, 74529, 240045, 25438, 94354, 115851, 154021, 74694, 39177,
    123723, 31679, 266584, 211149, 51636, 203160, 144391, 8324, 102549, 20266, 74582, 145167, 272,
    27433, 8291, 25515, 407, 51770, 20533, 50743, 26017, 102382, 153979, 118533, 59170, 197443,
    116028, 198592, 49805, 175171, 157507, 70552, 154550, 168699, 280072, 85311, 223820, 166073,
    47309, 258821, 92798, 304241, 33298, 163195, 74660, 1493, 52667, 76854, 48724, 1001, 120277,
    95256, 1014, 26321, 206344, 1300, 47624, 76905, 198703, 48556, 249182, 266596, 38724, 175196,
    9777, 21058, 60267, 223838, 21380, 198743, 60180, 70737, 241848, 70607, 100292, 145679, 1156,
    110376, 21158, 21685, 76875, 203244, 49553, 25693, 48458, 39864, 45948, 240811, 9562, 165468,
    9823, 9603, 28924, 247962, 29429, 96207, 59618, 118171, 93332, 91509, 52340, 75076, 218183,
    198656, 50825, 168766, 229223, 198767, 110050, 91321, 1545, 60130, 85421, 204121, 118214,
    145378, 70927, 100617, 2221, 271450, 165533, 2419, 155239, 71914, 46198, 50145, 198873, 61874,
    143778, 151166, 86141, 198966, 86818, 278049, 53162, 11701, 203529, 297691, 208046, 173922,
    244440, 131325, 46057, 206630, 245912, 37235, 219439, 228388, 246352, 109594, 199579, 224619,
    34196, 237817, 70774, 60543, 124215, 142521, 154856, 22989, 189048, 77928, 26161, 204473,
    27610, 79701, 266723, 29204, 93442, 198083, 110653, 157904, 110670, 61053, 136244, 61080,
    11784, 157928, 61541, 241938, 246249, 29600, 23180, 231835, 108618, 103122, 136794, 86396,
    23411, 307464, 175645, 54843, 111472, 131641, 271079, 13793, 112280, 204843, 102420, 33825,
    158347, 97246, 119896, 97258, 62537, 22029, 105303, 165748, 117419, 175802, 62716, 138836,
    204207, 203464, 207731, 63541, 12838, 49841, 73062, 224697, 77800, 208429, 259496, 22966,
    146724, 26481, 144635, 80870, 171987, 92576, 32512, 214087, 29263, 77524, 166677, 85938,
    261598, 157874, 35991, 138557, 211352, 95352, 94684, 13130, 158235, 32017, 268350, 157937,
    217528, 182287, 163604, 131498, 124908, 32034, 194291, 13196, 316877, 71563, 12103, 2608,
    41352, 3752, 219392, 12129, 55131, 274139, 61671, 116666, 4984, 111667, 117342, 30530, 218714,
    151667, 155297, 240459, 152473, 12557, 259671, 266697, 86653, 260790, 248389, 256945, 152574,
    147669, 105396, 86111, 124827, 132006, 77767, 97688, 246187, 56057, 248566, 132031, 146638,
    11626, 117442, 224713, 155067, 56108, 131791, 83486, 240213, 257579, 189934, 26683, 131481,
    104703, 128428, 123180, 55865, 294561, 54743, 86015, 116612, 206168, 205797, 50869, 294589,
    236973, 81124, 207438, 105328, 49053, 96690, 111879, 94718, 12874, 55670, 55690, 274284,
    159075, 246404, 329047, 205238, 169796, 142597, 316528, 309957, 98405, 281766, 167506, 302205,
    87852, 320266, 65524, 266901, 246537, 221912, 256154, 266921, 291956, 321560, 191870, 289224,
    170138, 144262, 266954, 66036, 112741, 272648, 216597, 172927, 112823, 267014, 267103, 231093,
    242763, 267113, 119332, 220259, 319106, 293265, 42814, 236527, 119358, 88526, 113030, 274691,
    220330, 267209, 267231, 230779, 170539, 209690, 297117, 320111, 88727, 93221, 297149, 203917,
    173054, 38061, 153359, 160693, 279364, 250887, 189460, 267333, 16387, 16414, 136153, 267349,
    275940, 7110, 31206, 284682, 160932, 113685, 113703, 177432, 182688, 126524, 267404, 305531,
    56966, 197334, 187383, 260055, 209873, 89115, 73804, 251049, 312594, 170870, 189475, 218413,
    57015, 276989, 190901, 16610, 308274, 57130, 211529, 267455]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [188718, 201594, 136905, 161525, 277108, 184996, 201754, 121110, 7641, 207750, 326372, 167668,
    210128, 277240, 80158, 251211, 187687, 220897, 212404, 50619, 267491, 203977, 17170, 234093,
    207772, 295443, 288024, 195713, 296595, 195754, 244522, 295860, 68198, 329060, 68235, 305714,
    177732, 300964, 154289, 44560, 259248, 179886, 114749, 255620, 68349, 212047, 34836, 187860,
    130766, 84646, 149813, 222314, 267587, 57844, 323372, 68456, 130276, 171153, 267605, 58004,
    267644, 267690, 187923, 204042, 202261, 215832, 295205, 267699, 227278, 305131, 267721,
    202326, 305773, 165084, 119663, 171249, 92666, 267733, 234333, 90441, 181353, 228757, 106720,
    316296, 317341, 287051, 127350, 320671, 38466, 18388, 259281, 247504, 95584, 234396, 315153,
    326162, 296446, 267795, 292462, 190677, 258617, 128857, 202785, 275606, 45187, 48262, 268290,
    216122, 323586, 323600, 196172, 19221, 279393, 222138, 267882, 241314, 104021, 267904, 183382]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 49430, 28288, 28282, 58931, 69937, 25461, 25273, 51687, 25526, 20318, 32289, 203151, 69972,
    32237, 25488, 165421, 203184, 92703, 198537, 28511, 51904, 50805, 263662, 49927, 203229,
    31816, 198507, 130469, 130371, 691, 92340, 145242, 244405, 94445, 79830, 47118, 399, 8545,
    247936, 189177, 8260, 189160, 104602, 198524, 27374, 102336, 130987, 230875, 48345, 48095,
    51606, 8704, 198651, 52418, 253256, 52565, 198728, 35919, 52633, 1670, 22181, 104131, 26032,
    198707, 82849, 81923, 70577, 165693, 77385, 207327, 206103, 20557, 51844, 82917, 70889, 21128,
    70933, 70804, 59604, 21287, 3116, 156826, 28885, 52782, 82281, 60429, 33259, 59969, 131284,
    131830, 139014, 22739, 679, 92374, 203330, 52368, 116231, 35941, 110307, 116141, 103078,
    151084, 1683, 120630, 95516, 151364, 218701, 169229, 246037, 29472, 21782, 173844, 188311,
    217508, 96304, 146198, 121460, 199645, 119221, 111099, 199342, 199673, 139027, 203638, 146580,
    83916, 83940, 27443, 145634, 232065, 93363, 52912, 59718, 1185, 9022, 28613, 1652, 905,
    269249, 60745, 32501, 248343, 61224, 206614, 75228, 118589, 72562, 257712, 47748, 46042,
    75371, 203578, 23067, 129861, 246351, 204188, 306269, 48846, 40548, 45900, 55802, 146267,
    41305, 163640, 41650, 185888, 54982, 29800, 62260, 268754, 240276, 105267, 206436, 13448,
    135468, 35270, 72886, 37651, 219492, 63481, 132104, 155313, 257736, 169427, 72997, 203654,
    104937, 248764, 83323, 26264, 239942, 103547, 182253, 199410, 116760, 203317, 124115, 11644,
    182373, 84046, 137415, 206212, 250124, 148191, 276428, 73333, 159740, 301300, 207857, 246593,
    15216, 265681, 300753, 312558, 221986, 253309, 250730, 67178, 201397, 246918, 279249, 160788,
    140556, 143574, 293444, 135668, 134192, 134425, 153433, 226955, 121590, 126965, 68215, 311989,
    221038, 264737, 57810, 255727, 227248, 74126, 99348, 269223, 213320, 268153]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [8082]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [74550, 8173, 35562, 109792, 47167, 25329, 256034, 27378, 115860, 115838, 8495, 194199, 76718,
    231933, 554, 9734, 184393, 8725, 185684, 229255, 60763, 204998, 71813, 61707, 192631, 75866,
    519, 9537, 26054, 208100, 9056, 165706, 228316, 84838, 206501, 157595, 102858, 198940, 75339,
    144503, 61508, 71937, 82298, 4887, 136965, 37487, 145033, 158729, 155532, 256977, 268685,
    314822, 173098, 155822, 57297, 177720, 161711, 211735]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 25362, 51444, 82737, 8495, 39317, 204533, 8725, 52508, 207818, 92322, 49484, 39426, 115838,
    82818, 277649, 70161, 8562, 231933, 96180, 82989, 60763, 145716, 144503, 110825, 232317, 8831,
    213355, 85531, 144183, 1636, 213086, 229255, 266629, 240192, 71809, 191230, 50067, 21897,
    120391, 280324, 84966, 93654, 158031, 32953, 179114, 4332, 219507, 63625, 285175, 123499,
    106253, 320475, 268685, 125755, 7799, 290593, 315598, 243200, 161711, 76572, 44882]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [35562, 47167, 184417, 8495, 92322, 76718, 115838, 194199, 49484, 231933, 70161, 211195, 8562,
    27692, 206501, 74841, 60763, 145716, 144503, 93654, 75843, 208100, 71075, 165706, 144183,
    228316, 1636, 141231, 84838, 92420, 102858, 198940, 3273, 71809, 75271, 50067, 206720, 21896,
    136080, 206782, 61508, 120465, 71937, 82298, 186022, 72058, 136965, 240830, 179114, 199107,
    40819, 61659, 221787, 37668, 219507, 116742, 285175, 106253, 256977, 268685, 112929, 242830,
    279351, 295831, 226810, 57297, 57447, 7799, 211735]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [58931, 35562, 69937, 25461, 25273, 8173, 32237, 145128, 203151, 85103, 25526, 115789, 59039,
    231886, 184393, 28511, 115838, 20557, 51904, 198537, 69972, 38856, 25478, 50805, 47118, 8495,
    154320, 115860, 189177, 203229, 51606, 104131, 47167, 399, 8260, 145138, 212079, 118548,
    245617, 75903, 25586, 263662, 94445, 141190, 8545, 31816, 198464, 107457, 198524, 121679,
    80386, 691, 52044, 80369, 256034, 231933, 244405, 76718, 26032, 130987, 3116, 185684, 253256,
    52565, 1358, 1670, 9986, 228210, 198728, 679, 50907, 1123, 39691, 52633, 151208, 28885, 84838,
    22181, 166057, 131048, 27360, 104602, 76839, 70933, 22167, 48095, 110159, 27414, 77385, 75947,
    198649, 198707, 21110, 9056, 102825, 1175, 1683, 222185, 3443, 216385, 136102, 207413, 259580,
    26054, 48505, 144456, 165700, 9134, 9022, 206501, 38898, 79683, 27537, 151364, 11018, 257712,
    235016, 146116, 49606, 139014, 112495, 146580, 138849, 199410, 116330, 208100, 59718, 26345,
    228316, 151084, 110404, 116827, 155169, 203578, 23067, 129861, 122430, 61508, 10579, 48842,
    119182, 172067, 86429, 169339, 71543, 3652, 3798, 136965, 80724, 62260, 206436, 145033, 13958,
    5020, 203638, 163748, 158140, 147688, 83323, 87164, 83940, 52368, 9537, 49974, 141231, 1654,
    20858, 131029, 258736, 32501, 86125, 61224, 198940, 72562, 93593, 196373, 129723, 11104,
    116900, 222713, 35927, 116441, 10137, 100760, 22414, 152153, 82298, 124634, 168863, 108848,
    118714, 199491, 172408, 141530, 205059, 97005, 163555, 199520, 208272, 182141, 124314, 141550,
    41305, 163640, 4887, 29800, 248360, 37487, 40819, 49002, 61659, 35270, 241687, 199340, 12498,
    111784, 37661, 63481, 72985, 199673, 139027, 169427, 37692, 203654, 157016, 104937, 147388,
    118370, 63596, 79743, 97737, 103547, 11644, 206212, 78338, 325421, 159653, 42424, 169893,
    155532, 301300, 207857, 250227, 268367, 15216, 193717, 174261, 325836, 160219, 222266, 265642,
    205407, 112929, 125768, 221955, 160434, 226222, 221986, 265337, 148874, 177279, 250722,
    220649, 201397, 279249, 190878, 280994, 78649, 295831, 170690, 293444, 84540, 89130, 182806,
    16654, 212212, 79524, 184246, 38246, 57297, 134192, 277085, 121590, 7799, 311989, 221089,
    305729, 306648, 324859, 303363, 141100, 156095, 74126, 134815, 92221, 264887, 221199, 99348,
    211735, 202591, 69010, 265058, 19297, 47558]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 49430, 74548, 51687, 25329, 27378, 92703, 32289, 192631, 92340, 79828, 173673, 203184,
    70528, 84865, 70110, 8673, 102336, 82281, 229255, 59969, 519, 33259, 39885, 230875, 82917,
    21128, 141243, 82849, 26140, 60763, 218701, 204998, 71813, 75339, 146198, 206103, 212996,
    22739, 248764, 8704, 247936, 8725, 21679, 80235, 25641, 35941, 207308, 52418, 151231, 52821,
    28613, 269249, 60745, 248343, 246037, 124243, 53306, 188311, 121460, 71937, 53620, 55802,
    146267, 221752, 199644, 40848, 111099, 135468, 72886, 155295, 204350, 245646, 84046, 137415,
    65298, 148191, 159740, 200787, 314822, 16353, 155822, 143574, 153433, 68107, 126965, 264737,
    269223, 207786, 19099, 127852, 268153]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [51548, 26, 20105, 31659, 74548, 25329, 65, 27376, 192631, 79828, 211195, 26313, 70110, 990,
    49484, 8991, 70273, 519, 35600, 110007, 27697, 39885, 39395, 82917, 21128, 59887, 52556,
    26140, 77824, 219238, 204998, 71813, 175619, 47456, 63646, 37774, 151092, 141259, 166080,
    141243, 1185, 52821, 124243, 219447, 180299, 221744, 82020, 23657, 87360, 139086, 200787,
    88437, 16353, 155822, 17606, 322183]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 20105, 31659, 28288, 35115, 28282, 74548, 49430, 25329, 92703, 32289, 203184, 79830,
    228188, 8673, 194199, 102336, 33518, 230875, 70577, 26313, 203330, 70889, 21128, 110007,
    27692, 52418, 204998, 146198, 206103, 92340, 49484, 211195, 8562, 51844, 8704, 247936, 232065,
    35941, 28613, 82281, 157595, 33259, 269249, 248341, 26452, 246037, 245111, 136080, 121460,
    204188, 53620, 55802, 146267, 135468, 257001, 63411, 175711, 100962, 22739, 96686, 137415,
    64623, 65298, 148191, 226463, 143574, 289546, 57446, 207626, 268153]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [51548, 31659, 20105, 74548, 32289, 65, 25329, 35146, 59072, 33266, 79828, 84865, 213933,
    228188, 217092, 26313, 70110, 20867, 211195, 141243, 8991, 52418, 70273, 49484, 110007, 27692,
    27697, 70969, 39885, 77942, 83585, 95181, 8562, 35600, 230875, 21128, 59887, 33762, 204998,
    33806, 245111, 235600, 247936, 141259, 39547, 35941, 268538, 121429, 136080, 110753, 146198,
    55802, 34121, 221752, 96686, 146468, 137415, 160048, 16353, 309347, 161377, 322183]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 35115, 49430, 8134, 28282, 58931, 51687, 27333, 69972, 25382, 32289, 51606, 20318, 203151,
    277649, 92703, 20635, 48489, 263662, 184417, 203184, 20436, 204533, 59244, 211195, 130371,
    36356, 92374, 33518, 25362, 51444, 48345, 39317, 92322, 85112, 8495, 8831, 32683, 189160,
    49484, 104131, 399, 115838, 203219, 70161, 35919, 59184, 230875, 145242, 189179, 228188,
    95823, 679, 166513, 194199, 35206, 754, 198728, 198524, 75843, 51844, 52418, 151208, 92420,
    207327, 8562, 104602, 85531, 287522, 70577, 92340, 3092, 145634, 70932, 82951, 59587, 116141,
    52633, 108597, 77385, 79963, 218701, 198651, 59838, 213355, 1526, 49974, 70804, 27692, 36593,
    84865, 35941, 110307, 1568, 52782, 151364, 102858, 60763, 29472, 131284, 77518, 10494, 146198,
    22414, 111288, 38816, 55802, 104767, 102156, 199673, 112495, 50312, 63646, 38856, 27443, 1037,
    203330, 70889, 70756, 21128, 232065, 151182, 145399, 26345, 1636, 25862, 33259, 185750, 60745,
    100465, 32501, 137230, 199142, 246037, 261137, 248681, 118589, 204659, 245111, 50067, 206739,
    50953, 71849, 237596, 165849, 86837, 223058, 34029, 151276, 110741, 173844, 188311, 236585,
    121721, 217508, 37248, 29038, 120465, 166531, 224320, 204188, 306269, 82298, 241621, 45896,
    186022, 26252, 86257, 72058, 62180, 41305, 206103, 97141, 313496, 41650, 242146, 63761, 41670,
    158574, 228991, 185888, 29800, 199645, 261549, 105109, 240830, 34273, 102981, 239452, 105267,
    72168, 117318, 123470, 117401, 22739, 248333, 132104, 260530, 257736, 219507, 121793, 96686,
    248764, 93529, 174003, 87132, 103547, 285175, 116760, 123499, 4728, 11644, 26290, 84046,
    14428, 250088, 301879, 250124, 258916, 132709, 268839, 291464, 125342, 300625, 148191, 268597,
    154242, 170022, 34567, 268685, 92053, 266118, 279351, 149127, 16416, 293444, 226810, 283213,
    327541, 89396, 289546, 130263, 295487, 276231, 74126, 323215, 171499, 162332, 227411, 314137,
    99348, 244284, 178150, 69351, 265108, 286488, 279410, 268153, 282427]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 47941, 28288, 76687, 47606, 165421, 28511, 8704, 51904, 59219, 59139, 8260, 82737, 198484,
    82818, 52508, 28692, 25488, 79830, 26032, 240192, 32237, 102336, 52368, 198707, 144183, 1670,
    70720, 82281, 61224, 29503, 206614, 75371, 203578, 144503, 80317, 32953, 131830, 119221,
    139027, 310594, 14787, 216575, 300648, 139761, 279249, 134192, 316641]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [28288, 27266, 69937, 25273, 244405, 47167, 52046, 59139, 31816, 51904, 28511, 59219, 102336,
    26032, 8704, 32237, 8260, 79830, 22181, 25488, 20557, 28936, 77884, 21938, 203638, 52368,
    93363, 1670, 1683, 84838, 1654, 206501, 82281, 60440, 239914, 61224, 29503, 206614, 116827,
    53306, 95529, 74779, 75371, 54442, 203578, 96304, 48842, 146267, 240276, 221787, 63481,
    139027, 208343, 11559, 146580, 124115, 64439, 216575, 300648, 256977, 139761, 279249, 134192]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [7, 47941, 28288, 74523, 76687, 47606, 165421, 253918, 8704, 59219, 59139, 82818, 52508, 154533,
    33973, 28692, 82737, 25419, 8440, 45811, 80262, 144183, 123882, 52653, 95276, 70720, 60440,
    124160, 46271, 181939, 75371, 144503, 2411, 80317, 32953, 4880, 119221, 158587, 100962,
    221787, 265588, 158729, 169496, 224683, 199401, 14787, 216575, 81362, 196550, 319687, 279249,
    134192]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [47941, 31659, 70010, 47606, 47167, 27315, 59139, 288616, 326, 253918, 45712, 28511, 8704,
    60360, 32237, 28936, 154533, 35648, 8539, 102336, 33973, 22181, 235885, 116827, 128404, 8440,
    21349, 102825, 198674, 1185, 123882, 52653, 228316, 28692, 60440, 60345, 94188, 33762, 138493,
    61224, 198940, 252763, 33806, 29533, 54442, 96304, 26664, 199219, 224254, 54615, 158208,
    173889, 175711, 124516, 221787, 63481, 265588, 102165, 158729, 224683, 216575, 300648, 196550,
    319687, 256977, 282036, 279249, 316641, 227365, 58436, 294871]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [28282, 35115, 49430, 31659, 58931, 35562, 69937, 27266, 51687, 32237, 203151, 51617, 32289,
    231886, 145128, 28511, 51904, 154320, 228188, 20436, 47167, 228198, 33266, 391, 92322, 25586,
    74715, 211195, 263662, 8811, 244405, 8495, 52088, 198520, 123596, 25478, 141190, 8545, 253918,
    189179, 115838, 51844, 33518, 27692, 8991, 39691, 194199, 104131, 247936, 110007, 84838,
    28936, 230875, 198649, 52418, 166057, 94184, 213355, 84865, 52782, 22181, 100304, 49484,
    104602, 59838, 165700, 145399, 102825, 145449, 151208, 3116, 246013, 168748, 211916, 240489,
    144456, 21128, 198674, 1636, 1683, 206501, 110159, 116827, 33806, 257712, 8562, 85508, 53123,
    9151, 70969, 138493, 146198, 169339, 206103, 29800, 146580, 55602, 37779, 26347, 35941, 28613,
    110404, 239914, 33762, 151364, 32501, 61224, 246037, 77884, 23005, 121429, 245111, 21896,
    83546, 54403, 206782, 203578, 116441, 119089, 146116, 188311, 96304, 166531, 10548, 53626,
    23209, 71542, 228983, 280445, 235600, 54147, 208639, 38856, 48505, 151182, 8928, 27414,
    248341, 26452, 4819, 128335, 118589, 110594, 211216, 35927, 77518, 223058, 206798, 22414,
    10579, 91453, 141517, 118714, 199491, 237073, 54763, 254093, 34147, 63137, 185892, 37018,
    199107, 268764, 206436, 40848, 50266, 81087, 175711, 12498, 37661, 22739, 248333, 221787,
    63481, 257736, 219507, 96686, 112495, 158140, 203654, 100707, 199756, 239942, 182253, 199420,
    285175, 124115, 186253, 137415, 186310, 250036, 250107, 317122, 65298, 314337, 300648, 268867,
    301300, 246593, 15216, 268685, 112929, 240725, 160434, 292667, 195206, 261310, 266118, 160788,
    256772, 78649, 295831, 272870, 170694, 285027, 268921, 182806, 170893, 226810, 114111, 161377,
    89398, 261375, 180553, 327447, 8049, 231676, 74211, 227365, 171503, 162332, 106805, 269007,
    207872, 265058, 294871, 213460, 196188, 121359, 216146, 181499, 268153, 282427]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26, 25273, 27333, 25382, 25526, 8173, 92703, 92340, 26032, 185592, 85112, 203229, 69972,
    277649, 184417, 145138, 130987, 198728, 8260, 20557, 47118, 102336, 8673, 253256, 77385,
    51606, 679, 232065, 82281, 157595, 33259, 74841, 138849, 189160, 70214, 92374, 203330, 116141,
    196373, 173844, 207413, 120465, 50312, 79743, 83940, 52368, 70889, 70756, 49974, 59718, 1185,
    151084, 28885, 1654, 3122, 3273, 146055, 152028, 47453, 86837, 110741, 129861, 169287, 217508,
    204188, 60650, 93654, 41305, 3798, 239452, 40819, 266686, 199673, 208343, 87132, 4586, 63646,
    103547, 11644, 206212, 268367, 312558, 221986, 201397, 279249, 190878, 143574, 293444, 212212,
    289546, 134738, 141100, 293758]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [65, 25273, 20105, 8173, 51606, 70273, 213933, 59072, 138003, 47118, 203229, 79828, 75903,
    185592, 35146, 69972, 115860, 231933, 1358, 80487, 25526, 20557, 145138, 217092, 121679,
    52565, 95181, 80369, 157595, 253256, 77385, 236929, 198464, 100252, 9056, 39547, 59887, 83585,
    52025, 214143, 10053, 49974, 85374, 33607, 48095, 207967, 72058, 180299, 79743, 679, 21349,
    59718, 27697, 9134, 228316, 151084, 1654, 38898, 131029, 180371, 182009, 261137, 196373,
    47453, 10137, 110741, 129861, 110534, 100760, 40549, 101726, 194286, 172067, 34121, 182141,
    188339, 232149, 136965, 40819, 5020, 199673, 208343, 4586, 87164, 11644, 176262, 325421,
    207857, 302855, 160048, 218331, 122703, 205407, 139946, 328016, 221986, 195234, 201397,
    190878, 43977, 309347, 304040, 57297, 289546, 134738, 215797, 141100, 156095, 293744, 69365,
    19297]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [8134, 27333, 25362, 51606, 25382, 20304, 85112, 8424, 189160, 204533, 69972, 32731, 39317,
    70010, 45712, 184417, 277649, 75843, 9051, 198728, 92703, 36528, 326, 679, 77385, 8407, 35648,
    203219, 70161, 8539, 232065, 82951, 145471, 163235, 173844, 80369, 92374, 1526, 49974, 85531,
    59697, 110307, 116141, 52633, 25862, 235885, 130483, 60440, 261137, 50067, 151276, 120465,
    204188, 50312, 21349, 70932, 228316, 1568, 151084, 216240, 38898, 29503, 222195, 95306,
    189308, 236585, 121721, 217508, 79385, 102789, 36868, 100326, 40595, 11947, 62180, 173889,
    239452, 23581, 265588, 199673, 87132, 26282, 103547, 122668, 4728, 11644, 258916, 179529,
    319687, 125563, 170346, 205407, 254634, 279249, 149127, 43977, 319662, 89130, 260490, 289546,
    266246, 177982, 58436]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [7, 8134, 20200, 27333, 115798, 138003, 8173, 59072, 92703, 75903, 213933, 277649, 9051, 25526,
    25382, 145138, 217092, 39317, 8424, 8687, 52025, 85374, 326, 8407, 8539, 253248, 86837, 20867,
    32731, 59697, 145471, 1358, 116141, 130483, 83585, 50312, 224681, 21349, 203330, 228316,
    151080, 146095, 124615, 287178, 194286, 132048, 72706, 182141, 265588, 87132, 324909, 14893,
    283267, 301295, 122703, 190878, 149127, 43977, 267425, 304040, 260490, 182888, 289546, 295189,
    266246, 269199]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [51548, 31659, 8126, 8173, 65, 69937, 85103, 80361, 123596, 8189, 145128, 198464, 231886,
    213933, 211141, 35550, 25478, 20276, 192675, 76929, 25488, 75903, 20588, 25515, 198507, 47118,
    20557, 26313, 59072, 144391, 141190, 145138, 51828, 391, 51904, 33266, 49484, 211195, 52132,
    198537, 8523, 48039, 115973, 217092, 190692, 28718, 8621, 561, 217555, 280072, 20867, 207933,
    52025, 121679, 39547, 39691, 52667, 22181, 59306, 222343, 118214, 110007, 35600, 96255, 9317,
    144456, 165700, 85374, 145679, 145378, 26345, 8991, 53123, 240811, 118171, 168071, 25881,
    204121, 173700, 74762, 231424, 102386, 128988, 70515, 10053, 116328, 221577, 60130, 253256,
    9777, 76905, 100304, 36565, 154783, 104602, 168832, 39864, 1175, 9134, 77164, 165468, 21534,
    21287, 9118, 33581, 222691, 33599, 27414, 1092, 145449, 141231, 110404, 9176, 22167, 50159,
    259496, 157757, 51194, 11701, 33699, 211216, 72607, 94628, 28980, 214087, 257579, 85890,
    155239, 100760, 53660, 199203, 163517, 40212, 108848, 35991, 108618, 60681, 31978, 95516,
    33762, 40394, 269244, 108830, 138527, 154856, 151166, 207824, 183684, 144614, 207094, 230434,
    121429, 136080, 53470, 174872, 30119, 29249, 154697, 32845, 2419, 182082, 39943, 258780, 3571,
    241935, 248158, 271266, 237531, 96130, 91283, 36876, 285905, 222409, 245437, 102883, 216342,
    62076, 157937, 83585, 229370, 158557, 75501, 180299, 188339, 136965, 124354, 40669, 63309,
    78111, 230512, 108953, 185805, 48978, 147571, 147669, 131752, 12706, 152660, 79743, 112010,
    37142, 199401, 71253, 144094, 143778, 26452, 182009, 83467, 204713, 116827, 23005, 76238,
    21896, 11090, 157904, 207852, 222713, 206782, 203578, 10137, 10583, 102079, 146298, 74969,
    123121, 222416, 72008, 83575, 130446, 199518, 80664, 184190, 95360, 124314, 37007, 185194,
    34190, 104756, 37018, 158351, 199654, 2667, 230714, 193330, 30451, 189821, 2694, 244019,
    116642, 80938, 55299, 23496, 33896, 259083, 118781, 179325, 163993, 96686, 147238, 87058,
    112468, 235597, 208376, 199756, 77769, 63596, 246187, 146580, 47818, 147414, 87164, 11626,
    30645, 158840, 83365, 130609, 261260, 143127, 86141, 26502, 71358, 145839, 35927, 62050,
    31855, 199491, 23411, 33820, 182141, 13788, 269305, 167214, 62155, 245131, 117079, 185892,
    242055, 53863, 103294, 193372, 189838, 83715, 103361, 214355, 204875, 12335, 55421, 4126,
    158626, 219484, 204330, 249517, 111847, 143493, 154406, 111875, 11559, 147351, 83330, 241275,
    96862, 132031, 146638, 38954, 135360, 75452, 30277, 172048, 32034, 37473, 166107, 87385, 4681,
    236638, 218281, 231845, 105488, 32592, 64247, 129640, 303803, 158973, 237913, 200033, 269439,
    103620, 200051, 222237, 186253, 87644, 200127, 242352, 164197, 64623, 159296, 186349, 5287,
    276153, 269530, 159337, 109638, 164229, 269536, 132521, 105983, 249336, 182460, 261947, 51096,
    223212, 297983, 259459, 310591, 148280, 301300, 207857, 159839, 182561, 320970, 269568,
    200735, 125481, 322317, 160048, 191902, 133136, 101188, 218331, 122703, 24221, 245219, 265640,
    312882, 167554, 186796, 223989, 130648, 307486, 179601, 144821, 269670, 269692, 269711,
    274701, 160434, 269731, 231413, 66518, 117520, 313508, 6316, 84358, 240509, 235821, 240513,
    194975, 125957, 269855, 66677, 235410, 226281, 269861, 302386, 269886, 201065, 311439, 32167,
    192149, 209585, 311054, 220516, 265337, 308825, 133679, 307048, 140468, 292152, 84436, 195238,
    88773, 203913, 16170, 269935, 148984, 88822, 133773, 126261, 254977, 209762, 177349]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [43800, 220716, 173129, 190878, 279268, 295831, 7103, 16414, 314887, 28179, 31206, 113672,
    133839, 157198, 269941, 304734, 260463, 31233, 277634, 282726, 290011, 309347, 174479, 270080,
    231780, 243063, 270099, 38197, 229031, 122260, 182888, 307745, 201612, 317671, 136905, 259058,
    277085, 184322, 279831, 195565, 307204, 57542, 44100, 49185, 182955, 34757, 167044, 291839,
    292319, 309688, 149540, 221103, 17428, 187815, 114686, 270361, 305729, 270373, 17490, 259248,
    271143, 245749, 304123, 153674, 261375, 295679, 57875, 324590, 308368, 320640, 268202, 195884,
    177947, 270480, 270508, 267605, 210367, 322183, 270565, 68599, 318096, 202326, 184362, 101225,
    178008, 161981, 117905, 74141, 196766, 322222, 299493, 290609, 134817, 270614, 270636, 270640,
    268417, 99170, 174632, 128810, 202470, 92221, 184806, 38486, 292436, 320785, 239037, 104414,
    167827, 259205, 162336, 167855, 298299, 215940, 262912, 312719, 239060, 171557, 247573,
    196793, 258617, 193137, 123368, 293819, 270789, 49730, 297825, 270806, 99422, 119977, 120200,
    115259, 210712, 303419, 270853, 153728, 150156, 284984, 227586, 202780, 322270, 221458,
    150307, 99830, 270908, 270927, 270940, 222912, 153801, 263057, 312872, 107285, 165370, 101623,
    325065, 153886, 247868, 297517, 128020, 95625, 107345, 210999, 45477, 79093, 150584, 150604,
    163038, 302615, 249685, 325137, 20069, 268177, 256023]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [69881, 75789, 20105, 25273, 74548, 58931, 20162, 32237, 115851, 31679, 35562, 25438, 51606,
    189177, 8260, 35146, 266584, 47167, 51651, 109785, 115912, 26032, 79828, 184935, 27360, 70273,
    185592, 26017, 38856, 51770, 29088, 28511, 8495, 25586, 76718, 115860, 104131, 8291, 27376,
    70110, 95181, 102382, 218161, 286, 231933, 157533, 79624, 95804, 157501, 21158, 70552, 80369,
    36472, 198703, 166038, 245617, 214143, 3116, 39177, 163195, 32343, 1654, 229223, 48604,
    212075, 48556, 21679, 50907, 26321, 59718, 976, 207308, 77824, 39885, 10015, 52565, 256034,
    223820, 52044, 249182, 29429, 1156, 45948, 27697, 20858, 32411, 21305, 9424, 9603, 118667,
    20436, 49974, 102825, 84838, 76854, 79683, 60180, 70737, 222185, 131029, 219289, 235600,
    49841, 141259, 21380, 168818, 48095, 27537, 94184, 142521, 204998, 77928, 271079, 245637,
    132046, 131791, 76089, 110364, 76839, 9056, 110376, 1358, 110159, 100292, 86125, 3206, 76205,
    86152, 85637, 26161, 11018, 169236, 122318, 110688, 157928, 259580, 276498, 152115, 154940,
    241938, 54588, 219447, 60650, 85938, 86379, 119182, 96399, 182287, 172067, 169339, 102420,
    54982, 232149, 185390, 253565, 118370, 37837, 87360, 14048, 206344, 70933, 151084, 248662,
    32501, 223601, 198940, 208046, 80870, 173922, 83546, 184509, 235016, 189309, 157797, 122430,
    214196, 71925, 46315, 124634, 53118, 53696, 111369, 112112, 224472, 94587, 141530, 54763,
    131641, 13793, 83666, 29800, 248360, 112318, 237815, 86613, 93770, 86653, 102179, 4586,
    139086, 208429, 159075, 91822, 221916, 266921, 193717, 24200, 66415, 141959, 42755, 221955,
    285487, 6323, 220649, 78649, 16353, 267333, 80112, 113766, 271120, 189504, 220724, 38179,
    57130, 57297, 57844, 136925, 271840, 144958, 156095, 31387, 227278, 231676, 117920, 120188,
    58307, 317341, 234396, 90604, 211733, 270765, 258785, 282450, 288922, 183458, 58660, 129079,
    19818, 299233, 162923, 128119, 268010, 135280]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [8141, 49889, 20147, 25774, 94355, 59039, 94445, 69972, 20659, 115789, 25256, 138003, 115838,
    94461, 85337, 175171, 31816, 188973, 25329, 154021, 145167, 519, 184925, 28924, 25461, 184393,
    50023, 151231, 198743, 221744, 139027, 112495, 20533, 74715, 247962, 9537, 151092, 102901,
    52836, 52912, 1300, 223838, 218183, 29146, 35198, 206015, 146724, 110670, 11784, 23067,
    136102, 110753, 166693, 146267, 41305, 82020, 96712, 286274, 37774, 199410, 200787, 139838,
    75671, 204487, 140417, 173054, 201594]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8141, 49889, 154045, 25774, 59039, 25776, 28495, 94355, 20350, 94445, 115798, 123610, 115789,
    20253, 25256, 138003, 94461, 92692, 184393, 519, 85337, 49551, 50023, 156419, 174839, 28897,
    75881, 50169, 158333, 145910, 25461, 217467, 95140, 9537, 151092, 102901, 52836, 223838,
    151231, 228270, 168899, 173499, 120518, 166693, 152198, 10766, 29303, 122551, 34121, 72713,
    120733, 82020, 34363, 151697, 23657, 286274, 220118, 201397, 205583, 68397, 179907, 289792]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [240045, 49889, 115798, 27266, 94445, 94354, 20659, 153979, 20533, 138003, 154021, 115789,
    27433, 115838, 74715, 100252, 52556, 25256, 145167, 175171, 184927, 50825, 28924, 247962,
    91509, 110670, 23067, 21905, 34121, 112495, 230875, 52912, 223838, 151231, 146724, 79701,
    33792, 223506, 11784, 110753, 206798, 128428, 213560, 97688, 37774, 199410, 137415, 139946,
    119332, 319217, 113030, 328016, 204487, 173054, 201397, 251049, 201594, 161377, 179907]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [8141, 49889, 27266, 154045, 25774, 153979, 28495, 94355, 115798, 20659, 115789, 123610, 138003,
    85337, 25256, 74715, 92692, 8409, 129591, 175171, 145167, 49551, 8725, 50023, 151231, 174839,
    28897, 75881, 50169, 206798, 120518, 40549, 158333, 78073, 145910, 230875, 101683, 102901,
    52836, 59592, 206015, 168899, 174893, 11238, 253999, 166693, 208271, 152198, 29303, 218235,
    34121, 72713, 223692, 72058, 34363, 151697, 207020, 215046, 173054, 201397, 68397]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [20105, 74548, 8141, 38700, 20129, 49889, 20162, 94355, 32236, 115851, 115798, 25438, 20350,
    35562, 115781, 25774, 189177, 35146, 25776, 8260, 154045, 28495, 31679, 92692, 47167, 38856,
    138003, 184935, 76657, 266584, 26016, 25586, 95181, 8495, 173, 217467, 31751, 49551, 70273,
    27376, 29088, 79828, 70110, 8409, 70143, 104131, 264, 193974, 79624, 85186, 123610, 59718,
    51167, 21158, 150940, 20858, 47964, 76718, 240184, 39177, 95140, 32343, 52044, 93323, 1652,
    174839, 10015, 76089, 21679, 166080, 207298, 32411, 26408, 9424, 39885, 120329, 10037, 256034,
    129591, 212075, 80369, 50907, 27697, 1607, 32894, 28897, 118306, 245617, 8725, 70933, 82251,
    9088, 180767, 219289, 108811, 53558, 61132, 34363, 82736, 151121, 85337, 50023, 1358, 85599,
    84838, 48095, 145358, 156419, 107520, 70737, 9603, 33996, 116080, 75881, 141444, 276498,
    154940, 39001, 37326, 116482, 92861, 158333, 235600, 22906, 192764, 102901, 9056, 102825,
    59592, 976, 28610, 241330, 94184, 80831, 137164, 50169, 173801, 86125, 168899, 86152, 11018,
    83546, 157818, 10531, 241938, 271525, 120526, 10651, 96151, 204687, 228337, 188321, 30210,
    208271, 152198, 85938, 23241, 53118, 224402, 29303, 53692, 72713, 78073, 151697, 86653,
    155045, 112530, 207020, 118370, 94501, 48556, 93364, 49974, 52836, 27716, 39518, 287159,
    206015, 142521, 223601, 198940, 189729, 85637, 206021, 146770, 77076, 92576, 169236, 122318,
    71411, 157797, 122430, 185358, 38977, 253999, 10670, 104225, 166693, 219445, 231839, 22474,
    123964, 80655, 100577, 219590, 122551, 119182, 94228, 172454, 172067, 34121, 169586, 86889,
    105060, 72058, 248360, 185390, 41419, 105207, 46323, 208560, 232456, 81029, 4153, 40966,
    93770, 62763, 104202, 259689, 145910, 286274, 123473, 41525, 152685, 4586, 64009, 63664,
    139086, 14048, 55690, 37168, 142346, 241016, 105615, 214736, 221916, 271953, 193725, 5965,
    125539, 276026, 174260, 262233, 67506, 244689, 302477, 174535, 68397, 271840, 180553, 44783,
    260947, 57999, 156095, 31387, 58050, 258533, 321093, 58144, 292417, 162104, 251465, 101956,
    211733, 270765, 202689, 120209, 134925, 271382, 24918, 202707, 222896, 288167, 196891, 58660,
    129079, 162923, 163013, 303492, 211119]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [25273, 69881, 58931, 27360, 51606, 286, 185592, 198703, 163195, 36472, 51651, 20253, 26032,
    3460, 115860, 28511, 20436, 223820, 8839, 229223, 152044, 53696, 94461, 59829, 29429, 151092,
    70901, 76854, 79683, 131029, 151863, 204998, 163490, 157928, 124634, 10766, 91592, 217528,
    54763, 263219, 220118, 284852, 160389, 183458, 299233, 289792, 135280]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [25273, 25570, 27360, 224020, 20253, 185592, 102722, 36751, 115860, 135841, 95825, 26032, 3460,
    8344, 35224, 8839, 47631, 277499, 204624, 205900, 152044, 124634, 10766, 94664, 105396, 39218,
    224078, 136212, 229195, 150880, 59829, 145624, 95983, 207818, 131029, 173729, 11791, 157928,
    123994, 217528, 37396, 86905, 55114, 146363, 107891, 263219, 259644, 91733, 13703, 105695,
    65577, 284852, 160389, 173049, 238701, 161372, 190414, 227568, 289792]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [25273, 69881, 27266, 27360, 8291, 185592, 115860, 20511, 26032, 135841, 92725, 20436, 92374,
    105396, 110159, 151863, 11791, 206798, 124634, 53696, 94664, 39218, 28511, 230867, 94461,
    229195, 110364, 76839, 8928, 47631, 45948, 131029, 157928, 11238, 40549, 49053, 259634,
    105695, 160389, 113766, 300519, 282450, 303483, 183458]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69881, 47079, 74577, 27306, 25570, 8587, 36751, 20511, 135841, 92725, 212483, 92374, 181870,
    3460, 8344, 39218, 48532, 110159, 277499, 11791, 206798, 230867, 136212, 59829, 93397, 47631,
    95983, 207818, 129711, 11238, 123994, 213560, 23443, 86905, 263219, 311601, 158474, 259644,
    13703, 112694, 75587, 105695, 206195, 65577, 160389, 173049, 238701, 206287, 280164, 17996,
    167726, 284244, 303483, 166466]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [69881, 49430, 75789, 25273, 58931, 32237, 115798, 27266, 31679, 35562, 35146, 266584, 8260,
    47167, 154021, 153979, 49551, 166038, 154320, 28511, 25586, 74596, 8495, 138003, 8295, 109887,
    74715, 145167, 104131, 228198, 95181, 8407, 157533, 9051, 236921, 79624, 289, 206560, 253918,
    245617, 27692, 214143, 92374, 21158, 175171, 198649, 198674, 20858, 120277, 60470, 45948,
    168445, 136747, 230875, 48556, 48458, 1300, 241886, 110364, 29429, 48505, 102825, 76854,
    28897, 100292, 21349, 247962, 145545, 84838, 21424, 110159, 70737, 207967, 174839, 236929,
    77940, 257712, 206798, 235600, 241641, 92384, 76839, 21380, 843, 28954, 110556, 204473, 77964,
    146095, 36217, 77076, 91438, 271525, 120526, 39001, 26698, 111312, 72058, 266083, 94718, 4748,
    20976, 228316, 21685, 131099, 32501, 146724, 128335, 138273, 11018, 85712, 33792, 169236,
    157797, 271450, 266614, 223058, 157928, 122430, 77524, 61508, 61541, 198997, 40549, 23209,
    101726, 29303, 213560, 34121, 276728, 86452, 169352, 136826, 53790, 131641, 199842, 34196,
    204843, 30426, 72124, 132104, 112450, 86653, 49053, 199701, 35742, 232317, 83916, 151080,
    1693, 166613, 308526, 198886, 40410, 297691, 245111, 83546, 54403, 304932, 240983, 189713,
    174893, 157641, 71435, 116441, 37235, 182271, 110802, 251897, 96304, 22414, 166677, 156770,
    77550, 208271, 185094, 229560, 96323, 124872, 118714, 54763, 182287, 224587, 183698, 62173,
    105060, 13793, 34259, 263807, 147210, 194379, 256953, 245637, 241999, 208341, 203464, 147388,
    121837, 12874, 23701, 246406, 73301, 205238, 142597, 242426, 283267, 268867, 246593, 274624,
    269116, 268378, 79519, 139905, 279629, 139946, 209419, 221959, 122734, 328016, 282984, 271259,
    43599, 43737, 173054, 173056, 267333, 272870, 170694, 197317, 113642, 43977, 307955, 304040,
    57084, 226810, 82718, 299460, 295189, 309016, 144958, 156095, 161931, 82397, 58100, 231676,
    313122, 115174, 103888, 328490, 18400, 234396, 315153, 190353, 90604, 202938, 150254, 282450,
    210917, 288922, 303483, 183458, 207660, 227986, 123413, 180212, 268505, 128119, 20038]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [240045, 74548, 20105, 94354, 25256, 189177, 115851, 326, 185592, 79828, 29088, 157501, 231933,
    184927, 1156, 25438, 36472, 59718, 207308, 60451, 286, 70273, 70552, 70110, 38856, 102382,
    256034, 28859, 52044, 1654, 77824, 27433, 26017, 223820, 101683, 27697, 3116, 60180, 184935,
    115860, 33298, 198703, 21679, 49974, 1358, 50825, 52565, 46057, 80369, 70933, 223838, 1493,
    60267, 39885, 9603, 240489, 94184, 248341, 79701, 172067, 169339, 271079, 248360, 49841,
    14048, 39177, 163195, 249182, 50907, 9056, 70927, 110376, 35941, 1636, 38898, 229223, 91509,
    83453, 85637, 26161, 203529, 208046, 80870, 40081, 110534, 146198, 241938, 219447, 37326,
    104664, 119182, 96399, 141550, 102420, 232149, 175802, 34363, 138836, 208239, 118370, 132046,
    131791, 159075, 266921, 193717, 205407, 66415, 119332, 201397, 201594, 161377, 57844, 130276,
    215797, 31387, 204042, 227278, 317341, 293744, 211733]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [49889, 74548, 20105, 20162, 28495, 326, 115851, 189177, 45772, 29088, 79828, 20659, 231933,
    157501, 36472, 1156, 51167, 109785, 39218, 70273, 26017, 135841, 123610, 59718, 976, 70110,
    38856, 102382, 212075, 52044, 198703, 59592, 207298, 1654, 256034, 52072, 27697, 27376,
    184935, 20511, 20436, 76089, 101683, 141259, 102901, 1358, 3116, 60180, 80369, 21679, 39570,
    49974, 70933, 71702, 145358, 32411, 39885, 9603, 94184, 60702, 206015, 276498, 152198, 119182,
    172067, 248360, 232149, 34363, 163195, 50907, 26321, 9056, 93364, 110376, 39552, 48095, 86125,
    3206, 208046, 296862, 110536, 36788, 152115, 241938, 11238, 253999, 219447, 10698, 104664,
    85938, 22474, 53696, 94587, 96399, 169339, 119188, 253565, 146468, 96690, 145910, 158474,
    118370, 102179, 4586, 14048, 131791, 193717, 66415, 141959, 285487, 197811, 213754, 271120,
    300519, 68397, 217424, 215797, 31387, 271856, 227278, 318359, 251465, 165162, 211733, 129079,
    19818, 162923, 108734]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 94354, 20200, 69933, 28282, 326, 286, 32303, 27433, 39177, 25256, 223812, 145399, 38856,
    39218, 304241, 135841, 171827, 8539, 102382, 20436, 1001, 59697, 1358, 131010, 60180, 33298,
    50825, 221537, 71733, 46057, 198703, 9056, 223834, 1493, 71702, 211916, 21058, 60267, 111020,
    172552, 138836, 22890, 26017, 59838, 110376, 47624, 21251, 35941, 248341, 4819, 110478, 26161,
    248681, 144635, 80870, 173922, 40081, 296862, 110536, 129414, 246352, 36788, 194286, 72706,
    223682, 199241, 117117, 62182, 3744, 248333, 175802, 12591, 4444, 208400, 199420, 123499,
    4726, 131791, 159075, 266921, 119332, 292667, 6983, 113537, 244668, 268921, 114111, 161377,
    238765, 266244, 57844, 266262, 130276, 269199, 136728, 227278]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 35095, 20105, 32303, 27306, 20200, 45772, 69933, 27433, 28495, 256034, 129593, 48095,
    184935, 144174, 46057, 326, 39218, 8533, 29088, 59697, 207298, 1358, 60702, 76089, 102901,
    9056, 71702, 156758, 110536, 36788, 194286, 111020, 119188, 62182, 48872, 259589, 12591,
    86676, 259634, 208399, 22890, 138858, 54146, 41974, 297755, 297847, 272242, 269199, 31387]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35095, 20105, 20129, 69933, 20162, 115798, 27266, 25438, 138003, 35562, 20350, 35146, 27306,
    28495, 92979, 74577, 184935, 141171, 45772, 25586, 26016, 76657, 8291, 49551, 173, 70110,
    153979, 8260, 70143, 39218, 28511, 27376, 95181, 70273, 29088, 31787, 8409, 505, 193976,
    123610, 157501, 8587, 59592, 77109, 95140, 85186, 48358, 8725, 21251, 79268, 32277, 150940,
    92374, 1300, 174839, 231805, 217070, 258829, 229195, 85599, 118306, 256034, 214143, 76089,
    20858, 92725, 48095, 184488, 224078, 144174, 28677, 29429, 39570, 9056, 22945, 145358, 104524,
    61541, 108763, 47170, 151121, 60470, 52836, 39552, 976, 241330, 138344, 11186, 26232, 40589,
    230875, 92384, 93397, 9000, 207298, 28954, 61393, 240983, 156758, 157797, 122430, 206798,
    61128, 116482, 157667, 152198, 22474, 92861, 34363, 12591, 235600, 108893, 101683, 49532,
    8928, 35893, 145690, 241913, 271888, 11791, 234937, 118272, 37235, 228331, 36788, 184554,
    241938, 271525, 120526, 11238, 253999, 204687, 219447, 231839, 208271, 104664, 29303, 112090,
    96399, 29702, 86035, 72058, 259589, 158333, 53893, 35742, 146468, 86676, 194379, 306285,
    232317, 259634, 121837, 37168, 49553, 93364, 1693, 145649, 61865, 206015, 189729, 54403,
    169236, 184509, 199005, 123964, 84991, 122551, 112116, 94587, 213560, 132056, 37396, 86889,
    211249, 119188, 105060, 2516, 48872, 185390, 37525, 146341, 208574, 236146, 232456, 83755,
    180477, 175673, 23620, 146457, 40966, 27905, 249944, 4444, 208399, 94718, 62941, 152685,
    54146, 34411, 139086, 272409, 323777, 105615, 223852, 105695, 144336, 206205, 236836, 73301,
    42487, 65604, 297847, 268867, 322872, 5752, 98820, 235902, 193717, 5965, 276026, 161041,
    307100, 113851, 189491, 329074, 57084, 114046, 226836, 114364, 211605, 275434, 201992, 301392,
    157294, 247374, 303271, 212429, 288552, 217424, 31387, 271856, 68567, 258533, 321093, 134815,
    98937, 288261, 165103, 273282, 167726, 162104, 115174, 251465, 58390, 68827, 328303, 121290,
    115243, 323691, 134915, 190414, 202707, 69232, 34975, 204059, 282450, 284244, 307839, 102007,
    32206, 303483, 196891, 193206, 173451, 180212, 99968, 166466, 295596, 268721, 258804, 115764]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [69881, 25273, 74548, 47079, 32237, 94355, 115781, 189177, 266584, 115851, 20405, 79828, 47167,
    141259, 31679, 222185, 74715, 52044, 80369, 1607, 228196, 79624, 82251, 32894, 9464, 53558,
    110364, 21679, 102901, 102825, 45948, 21380, 39885, 80831, 137164, 85938, 53118, 72713, 86653,
    207020, 118370, 55585, 104131, 8495, 245617, 48556, 247962, 50907, 47631, 21158, 240184, 9088,
    131099, 276702, 94184, 32501, 198886, 83546, 157818, 276498, 40549, 219590, 119182, 78073,
    49053, 14048, 91777, 125539, 17639, 260329, 294224, 309016, 17996, 211733, 183458, 129079,
    123413, 162923, 128119]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [69881, 74548, 47079, 32236, 94355, 20198, 25776, 25774, 115781, 189177, 212483, 25570, 115851,
    154045, 47167, 79828, 20524, 31675, 8533, 36200, 102383, 79624, 141257, 9424, 39885, 80369,
    95983, 32894, 141444, 55585, 228171, 228196, 104131, 21679, 21158, 21380, 1607, 48532, 9464,
    80831, 23241, 53118, 53692, 72713, 86653, 118370, 52044, 85337, 50907, 137820, 96049, 28610,
    156419, 9603, 137164, 211235, 157818, 189914, 85938, 219590, 86905, 107803, 37436, 78073,
    263219, 96693, 155053, 311601, 207020, 146601, 318897, 125539, 260329, 17996, 262810, 211733,
    303492]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [69881, 74538, 49430, 47079, 32237, 20200, 91166, 212483, 74596, 20405, 31679, 47167, 74715,
    47701, 85616, 39885, 228196, 8495, 45948, 131099, 230348, 245617, 110364, 21679, 102901,
    102825, 41186, 110536, 11962, 224587, 118370, 22894, 192764, 198649, 247962, 198674, 21380,
    198886, 83546, 157641, 182271, 157818, 27817, 96304, 229560, 124873, 23385, 86452, 107803,
    49053, 174002, 91777, 268800, 51276, 182647, 274670, 285624, 294224, 309016, 82397, 316439,
    262810, 90604, 162921, 268505]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [74538, 49430, 39158, 47079, 74548, 32236, 198458, 25776, 20200, 94355, 91166, 20405, 228171,
    32730, 20524, 115781, 25570, 36372, 70046, 231903, 95983, 36200, 52193, 154037, 95825, 79624,
    141257, 48532, 69986, 228196, 80369, 198674, 85616, 96049, 60162, 131099, 118370, 22894,
    120856, 30628, 245631, 189194, 192760, 102901, 1607, 204631, 137164, 263722, 165714, 41186,
    120404, 85863, 110536, 189914, 38816, 23385, 182112, 86905, 107801, 229289, 78073, 146352,
    232565, 4970, 62749, 71572, 207020, 268800, 319157, 255219, 164892, 57855, 260329, 82397,
    17996]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [7, 28282, 31659, 58935, 75789, 8134, 35115, 49430, 8173, 32237, 94354, 115851, 20200, 39177,
    27333, 59015, 25362, 123596, 145128, 135, 203181, 123743, 272, 118667, 115838, 59032, 51617,
    203184, 326, 51687, 184417, 192675, 31894, 20648, 48489, 8440, 9051, 109900, 28857, 39317,
    538, 20304, 92703, 198552, 33298, 33518, 253918, 51961, 52007, 585, 25618, 198520, 115888,
    32731, 8539, 59244, 211195, 118533, 35648, 1206, 203379, 28613, 204121, 50825, 181853, 1493,
    191000, 156663, 203278, 154663, 36139, 1092, 74715, 33199, 92384, 48724, 198649, 151208,
    128304, 9151, 70969, 207818, 185617, 116154, 60088, 188973, 239914, 888, 59838, 96207, 52508,
    754, 21058, 1003, 228316, 151080, 9603, 120277, 144456, 21128, 232065, 59697, 70932, 217976,
    27692, 52912, 198674, 21158, 287522, 110376, 223834, 29415, 52653, 33973, 108830, 29525,
    313905, 21896, 137311, 54371, 22367, 151350, 60543, 143127, 128335, 110594, 281585, 180630,
    297691, 135360, 118342, 211216, 157780, 63071, 51349, 54442, 86837, 223058, 151276, 110007,
    33762, 137230, 198966, 248681, 141366, 272346, 207094, 85785, 147472, 237054, 53375, 29204,
    189200, 30119, 189308, 154697, 10494, 131334, 146139, 29038, 169541, 63077, 103320, 111043,
    143824, 102434, 2812, 232240, 83330, 29403, 22910, 37779, 260747, 4753, 269080, 206004,
    207344, 171978, 224303, 54403, 2211, 135962, 274250, 157930, 168467, 272394, 136794, 254093,
    97038, 131498, 54790, 48900, 219672, 228991, 169097, 94693, 158365, 63205, 55050, 2706,
    167327, 158368, 80942, 86605, 41746, 2768, 219112, 223085, 179287, 62394, 232571, 62443,
    81053, 199107, 193852, 105267, 81058, 111667, 104822, 96654, 182219, 100962, 152473, 105328,
    224924, 244034, 72250, 62728, 147310, 279534, 224963, 118626, 123475, 87132, 50312, 199401,
    122668, 96924, 123499, 63036, 4748, 185703, 229532, 86315, 86335, 124286, 31857, 204774,
    269141, 34147, 232216, 72706, 63151, 2488, 189259, 86023, 72058, 86057, 62180, 61622, 224619,
    78032, 173889, 83649, 313496, 3752, 29800, 13257, 62300, 102981, 72124, 147041, 63309, 230512,
    62340, 55381, 188360, 304492, 120763, 23571, 279298, 272362, 175711, 34345, 109005, 105303,
    224897, 240586, 130809, 163993, 22761, 37668, 265588, 12583, 63937, 96686, 62749, 145882,
    22836, 120805, 32417, 174025, 4681, 5125, 4726, 324380, 324087, 200191, 222470, 5307, 109634,
    98205, 164247, 166271, 132462, 218820, 42152, 188568, 84157, 250107, 296532, 143904, 42316,
    132709, 317122, 254334, 65298, 34555, 253862, 98624, 169929, 196550, 256965, 209160, 153023,
    319687, 142968, 5764, 268628, 141880, 132884, 253724, 31044, 225833, 148428, 268685, 66036,
    200802, 218858, 125563, 292010, 130324, 272650, 306852, 66253, 15514, 66352, 160324, 94840,
    276836, 66554, 43206, 129757, 43239, 245925, 283758, 6513, 203839, 207056, 281492, 140183,
    56690, 130672, 6634, 148669, 148719, 140333, 133602, 292667, 148904, 148917, 43698, 265476,
    282036, 269935, 272806, 126254, 38061, 175048, 226414, 126354, 6983, 257147, 149115, 67267,
    149127, 272870, 267349, 149144, 113676, 260007, 275195, 182706, 304734, 31229, 215348, 187416,
    255064, 282088, 262403, 189475, 218413, 94980, 252037, 126707, 130843, 187446, 325002, 7287,
    311136, 161377, 89396, 217001, 136905, 238765, 289546, 195578, 272965, 272997, 89664, 270221,
    114528, 255295, 261375, 273158, 266197, 7940, 17719]
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [69881, 26, 28296, 47941, 69909, 8126, 74523, 154533, 20266, 277982, 74582, 31679, 47606,
    204533, 45712, 288616, 123723, 266582, 136645, 304241, 51651, 74660, 230875, 649, 679, 8831,
    35919, 27433, 102382, 391, 51444, 35206, 51844, 1045, 203219, 49484, 49502, 8495, 95256,
    52782, 235885, 108597, 198767, 38856, 70161, 75843, 249180, 85508, 230685, 1158, 242124,
    26017, 59184, 153979, 104596, 80262, 85531, 39864, 82951, 36593, 59626, 25862, 76854, 28692,
    77165, 92426, 151332, 46271, 32501, 124213, 248341, 131284, 80870, 94246, 2608, 41352, 263709,
    208639, 185592, 52679, 1014, 45811, 203330, 49553, 25693, 110050, 110307, 21381, 1636, 22172,
    33259, 80829, 173782, 252125, 246037, 86131, 189048, 85813, 53384, 151472, 46057, 165849,
    188311, 2411, 86465, 131641, 100856, 204847, 102420, 83673, 104767, 97246, 34273, 151626,
    158649, 239452, 240459, 147238, 158729, 86111, 93529, 169496, 12781, 86765, 224683, 73062,
    14428, 87812, 258916, 268839, 216575, 81362, 125314, 200540, 170022, 289234, 101865, 144262,
    283213, 188718, 201594]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [25273, 25256, 70132, 145167, 8704, 69972, 52131, 93332, 1037, 107511, 25419, 116141, 52418,
    79223, 75035, 82818, 100407, 48556, 26345, 52633, 60130, 59859, 203244, 77825, 77385, 10816,
    124160, 173844, 129850, 80317, 41305, 33825, 261549, 23591, 199673, 97578, 14465, 34567,
    249028, 266118, 31206]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [74694, 47167, 25438, 25256, 145167, 21349, 33996, 1037, 107511, 26347, 116141, 52418, 27472,
    116827, 197997, 223955, 224117, 52633, 75076, 84838, 9562, 203244, 77385, 28954, 138493,
    29472, 116441, 173844, 129850, 80317, 230754, 23591, 222380, 97578, 103547, 14465, 266118,
    31206, 316641, 266246]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [31764, 142163, 8718, 59279, 52131, 93338, 128988, 59073, 25419, 25452, 9526, 52601, 52418,
    10816, 92518, 116827, 224480, 197997, 75035, 33218, 223955, 82818, 60004, 224117, 102662,
    39893, 26347, 52633, 52905, 59858, 77825, 110325, 120688, 173844, 129850, 80317, 97131,
    185195, 23591, 33925, 97578, 109493, 55482, 249028, 180330, 258962, 266246]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [47167, 31764, 142163, 145167, 59279, 21349, 93338, 185635, 33996, 128988, 59073, 102662, 52601,
    206501, 123798, 116827, 224480, 223955, 31722, 224117, 26347, 84838, 52905, 144335, 28954,
    138493, 31998, 284795, 120688, 23593, 214517, 199342, 222380, 33925, 97578, 121663, 55482,
    55657, 124572, 272604, 266954, 180330, 296590, 258962, 266246]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [8126, 47167, 27266, 166038, 74582, 25586, 154021, 35550, 277649, 70014, 20266, 145167, 35919,
    31679, 51864, 391, 51636, 27433, 51844, 20749, 197443, 52025, 35207, 32303, 228198, 59271,
    142163, 8693, 8407, 8424, 8495, 266582, 102549, 49484, 230867, 180596, 76854, 231954, 123856,
    20867, 109887, 95830, 26017, 223955, 21349, 102825, 84865, 53123, 84838, 52905, 203302,
    243860, 36751, 26408, 33591, 213355, 39864, 185635, 131056, 1220, 243881, 153979, 95256, 1300,
    1636, 108597, 198743, 39706, 28954, 33996, 33806, 284795, 11748, 33266, 110364, 247962, 1380,
    48458, 8928, 235885, 206501, 123798, 27414, 168137, 248341, 77424, 246037, 4819, 77928, 11077,
    53384, 80870, 46057, 48556, 70889, 29429, 85508, 224117, 21534, 26347, 131099, 80829, 74883,
    32501, 138493, 142250, 185827, 146724, 154856, 274035, 179060, 110489, 138275, 116827, 21783,
    11701, 13014, 23036, 33638, 40081, 85824, 244440, 206782, 146116, 3540, 182279, 47788, 276530,
    236067, 152247, 263684, 83227, 107934, 107702, 30530, 222380, 240459, 2913, 47818, 224681,
    73062, 63668, 271933, 208639, 192764, 49553, 25693, 45948, 9157, 198656, 50145, 22966, 61224,
    86131, 23005, 61278, 256622, 242028, 193465, 245111, 257712, 83546, 121450, 229116, 174893,
    116441, 188311, 287178, 144207, 131609, 199491, 185151, 116530, 132056, 54763, 83585, 13788,
    86452, 204843, 186034, 111525, 237817, 53911, 63276, 46322, 47500, 79410, 244764, 4047, 4055,
    83755, 4970, 23593, 179034, 72948, 199340, 49643, 37661, 175365, 244781, 12518, 132104,
    256953, 146525, 141661, 121663, 49100, 152660, 180319, 199420, 228361, 274284, 325477, 244096,
    147827, 311473, 321538, 283267, 320264, 259459, 93961, 320283, 91923, 139699, 272604, 101865,
    273582, 24200, 242608, 259726, 226028, 273596, 317181, 43144, 194973, 216629, 274838, 56653,
    303953, 88593, 136872, 186985, 304663, 191047, 133590, 66931, 43599, 43977, 117716, 317810,
    161017, 183852, 260055, 57015, 260490, 229031, 283213, 184241, 201594, 114111, 266246, 273651,
    297258, 130276, 322198, 227278]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69881, 47941, 69909, 154533, 25256, 203151, 288616, 231886, 47606, 204533, 304241, 59859,
    123723, 25805, 145471, 20635, 8385, 28511, 203219, 102382, 679, 175171, 52418, 59803, 51444,
    440, 70161, 104131, 75843, 74660, 1014, 151182, 21381, 75076, 218183, 107511, 216240, 198767,
    230754, 185592, 70774, 47624, 20976, 1063, 39691, 110307, 59626, 25862, 60130, 28692, 130483,
    33259, 165468, 163235, 60267, 151364, 222195, 85813, 32512, 163362, 104767, 165868, 97246,
    268764, 236973, 63481, 86653, 97578, 112495, 102165, 158729, 86111, 182253, 14428, 258916,
    216575, 81362, 314337, 174092, 179529, 205405, 31206, 281562, 16797]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [69881, 69909, 25256, 69937, 154533, 115798, 138003, 231886, 35562, 8325, 48039, 213933, 35614,
    8991, 51904, 108585, 20780, 74660, 304241, 141232, 145471, 52418, 141190, 28511, 440, 104131,
    102382, 175171, 151182, 31722, 22953, 165700, 20976, 85374, 75076, 1693, 59803, 216867,
    168445, 223682, 146580, 203330, 249182, 48505, 145399, 47624, 21381, 52667, 60130, 60267,
    154373, 71733, 151364, 265268, 3340, 246231, 236973, 281634, 77714, 185410, 86653, 55474,
    182253, 83976, 266954, 43800, 238614, 195345, 295189, 269199]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [69881, 47941, 69909, 154533, 203149, 35590, 288616, 74523, 47606, 204533, 31764, 59073, 304241,
    51822, 8325, 20550, 198458, 8385, 74660, 123723, 51444, 141232, 75843, 52601, 96035, 77165,
    130483, 33259, 163235, 198767, 31998, 83504, 167143, 158588, 25805, 185592, 38856, 102382,
    49502, 1045, 151182, 47624, 1063, 110307, 25862, 165468, 223400, 237519, 85813, 129955,
    120688, 151472, 34029, 11206, 194101, 124872, 138421, 166738, 163362, 54825, 142272, 2608,
    83673, 104767, 165868, 33927, 147238, 97578, 158729, 182253, 124572, 258916, 216575, 106423,
    144258, 218331, 176627, 205405, 180330, 267382, 16797]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [69881, 47941, 154533, 165450, 203149, 27306, 115798, 35871, 35590, 51554, 35562, 8325, 69933,
    31764, 256041, 198458, 51822, 20550, 440, 20780, 273877, 231878, 141232, 184935, 28511,
    104131, 82825, 22953, 47624, 145471, 85374, 21310, 83504, 222738, 158588, 48039, 60470, 1693,
    71702, 59803, 110404, 83417, 223400, 26161, 120688, 229097, 11206, 75452, 122531, 194101,
    54825, 142272, 97141, 221744, 165868, 268764, 147168, 168431, 77714, 83268, 185410, 167262,
    169636, 203654, 158729, 64622, 174092, 179529, 200530, 180330]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69881, 28296, 207106, 47941, 74523, 154533, 82191, 123723, 74582, 358, 47606, 28714, 204533,
    45712, 115973, 59550, 197443, 31764, 142163, 175145, 288616, 266582, 92979, 8325, 304241, 679,
    198458, 185592, 51444, 59073, 35206, 35919, 59279, 8831, 27433, 20550, 8407, 25419, 1045,
    184935, 228196, 20867, 33218, 95256, 39893, 93338, 156700, 185635, 49484, 8495, 51844, 60004,
    25693, 85508, 39864, 59733, 1636, 82778, 70161, 26017, 59184, 60108, 116211, 80260, 110050,
    71670, 230685, 85531, 207714, 131105, 235885, 108597, 59858, 25881, 92426, 26408, 163235,
    49488, 223955, 104596, 249180, 102662, 36593, 82431, 59626, 22172, 123798, 243860, 144335,
    46257, 71761, 32501, 124213, 248341, 77424, 31998, 256622, 120377, 53309, 189282, 80870,
    224307, 259143, 138421, 167143, 108921, 239452, 240459, 109493, 158729, 61813, 51926, 21340,
    39591, 45811, 203340, 59767, 9063, 166500, 224125, 52601, 48458, 26347, 47347, 110307, 45959,
    95276, 9157, 28692, 39706, 33259, 165468, 93561, 246037, 156900, 257726, 53409, 71367, 222715,
    120688, 151472, 246229, 2411, 129154, 265566, 103126, 166738, 185151, 138577, 163362, 132056,
    80680, 137342, 86465, 131639, 185195, 100856, 97204, 94246, 83673, 107649, 129015, 185944,
    163978, 111134, 40326, 72948, 33925, 263709, 41501, 147351, 246307, 232178, 169496, 12781,
    121663, 175587, 224683, 199420, 313945, 5528, 258916, 232928, 81362, 312410, 309982, 87913,
    320961, 106423, 289234, 225871, 310723, 262046, 225990, 129531, 226028, 273596, 56311, 259883,
    196954, 177031, 300810, 274099, 318484, 195401, 229031, 283213, 296590, 258962, 212740]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 31679, 277982, 8126, 25246, 230875, 203219, 20488, 75843, 197997, 74660, 9526, 52633,
    282770, 102549, 75035, 391, 110272, 52679, 224146, 1014, 70879, 217213, 1158, 26071, 9248,
    77825, 128988, 198767, 22233, 92518, 29472, 110441, 118981, 129955, 102420, 62638, 268839,
    273604, 302429, 249028, 89175]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [69892, 25246, 166046, 26305, 59282, 230875, 277982, 102564, 75843, 21349, 74660, 128988, 33996,
    284795, 153979, 168663, 1014, 49553, 217213, 70957, 786, 130483, 198767, 206737, 145839,
    185168, 63124, 277304, 48923, 102420, 138994, 200540, 321963, 56182, 302429, 34731]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 69892, 277982, 25246, 59282, 230875, 26305, 45756, 75843, 74660, 45796, 9526, 253948,
    75035, 20488, 70879, 217213, 786, 77825, 10816, 118981, 277304, 48923, 102420, 232263, 138994,
    62638, 282770, 200540, 321963, 126080, 309597, 180821, 249028, 89175, 89225]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [69892, 25246, 35590, 26305, 230867, 51554, 102564, 59250, 20951, 52025, 192764, 9526, 128988,
    33996, 118981, 284795, 110294, 21349, 70879, 52855, 217213, 70957, 786, 38926, 252125, 10816,
    63124, 277304, 48923, 129385, 138994, 12762, 2921, 321963, 309597, 180821, 255086, 89175,
    89225, 258980]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [69881, 69892, 207106, 47941, 74523, 36327, 51554, 154533, 166038, 35590, 70014, 82191, 358,
    28718, 31764, 288616, 198458, 8325, 26313, 51822, 185592, 168663, 92979, 52025, 59279, 230867,
    20550, 8407, 228196, 35919, 51444, 184935, 28511, 102564, 20867, 70161, 35207, 223959, 51844,
    39893, 1636, 26408, 185635, 59858, 168137, 51926, 224117, 71670, 59733, 22172, 60047, 235885,
    77165, 25881, 243860, 21310, 128988, 46257, 256622, 76238, 33638, 284795, 21349, 80262, 59767,
    166500, 102662, 82431, 28692, 786, 60162, 129615, 71761, 189282, 206737, 85824, 71367, 222715,
    48796, 259143, 167143, 48923, 232322, 192764, 95254, 45811, 203340, 31722, 52601, 48458,
    102825, 21693, 118175, 95276, 253533, 104549, 252125, 50939, 142250, 248343, 2007, 77424,
    185827, 151863, 223400, 72532, 154858, 31998, 274035, 206609, 4819, 100629, 53309, 53384,
    257712, 120688, 229097, 145839, 46057, 2411, 129154, 194101, 166738, 185151, 163362, 132056,
    185168, 63124, 54825, 142272, 277304, 97204, 83673, 249873, 246109, 107649, 185944, 179034,
    147168, 232261, 138994, 40326, 72948, 224947, 41501, 256945, 146521, 104917, 12762, 2913,
    86765, 175587, 104258, 50321, 41553, 252575, 312410, 164354, 303567, 274054, 272604, 144810,
    218331, 56182, 189387, 244137, 226028, 56311, 274099, 43599, 296680, 148984, 226355, 43932,
    285028, 190163, 238672, 183852, 67642, 34731, 229031, 226768, 79524, 277085, 215502, 212740,
    258980]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [123723, 74582, 115820, 20266, 47606, 35871, 145167, 59250, 102549, 266582, 49484, 108763,
    92426, 198743, 28954, 27315, 33218, 197443, 25693, 85508, 230685, 163235, 74883, 32501,
    108921, 26017, 49488, 8495, 60004, 49553, 110050, 85531, 39864, 1300, 84865, 156700, 80829,
    124213, 110489, 53409, 151472, 246229, 271450, 34029, 138421, 137342, 63796, 240459, 109493,
    158729, 199420, 309982, 106423, 177031, 300810, 317810, 283213, 296590]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [204272, 69933, 165450, 213923, 118932, 256041, 217047, 27266, 8495, 28389, 49484, 35871, 59250,
    108763, 49553, 198743, 39706, 28954, 206721, 33266, 145679, 48505, 22953, 1300, 84865, 53123,
    166636, 205912, 193465, 265514, 243941, 75452, 103165, 222738, 63796, 131532, 109092, 133645,
    297163, 317810, 283213]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [204272, 25246, 28288, 47606, 118932, 74695, 28389, 27266, 59250, 85508, 230685, 217213, 35871,
    33218, 197443, 183669, 157622, 39706, 191309, 26017, 49488, 8495, 116211, 60004, 39591, 39862,
    131105, 206721, 151472, 185195, 63796, 131532, 237010, 109493, 158729, 305972, 317899, 226035,
    300810, 309597, 43553, 283213]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [204272, 69933, 165450, 28288, 118932, 82796, 74695, 217047, 27266, 28389, 59250, 137921, 35871,
    36372, 25419, 85152, 198743, 49488, 217070, 197443, 206721, 33266, 145679, 39591, 49553,
    217213, 1462, 203239, 193465, 230434, 174893, 62035, 103165, 188490, 131532, 175684, 151663,
    109493, 312392, 305972, 214100, 297163, 317810]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [69933, 35562, 27266, 20200, 166038, 59015, 51585, 25570, 123743, 25586, 25509, 213923, 118932,
    51636, 76657, 203181, 8325, 154320, 20405, 79172, 203160, 109887, 407, 70320, 28511, 70452,
    35207, 8539, 59170, 59279, 223959, 116008, 224078, 153979, 32683, 48039, 74596, 8407, 20867,
    118533, 49551, 123771, 189194, 39570, 224117, 1300, 151080, 145690, 20573, 27354, 95703,
    135841, 70417, 85274, 59660, 206980, 108585, 237468, 9051, 120307, 32277, 538, 184927, 45948,
    84865, 71702, 230875, 82825, 171827, 188275, 96255, 59838, 48095, 79348, 35614, 8587, 92374,
    145679, 60470, 22953, 145378, 59697, 141232, 198674, 82936, 173700, 166057, 243898, 144456,
    70701, 9157, 28894, 206501, 60180, 28954, 60276, 168445, 168832, 52905, 60162, 60440, 174839,
    236929, 145002, 32814, 166598, 81923, 921, 221537, 70485, 131056, 36139, 205900, 9464, 27759,
    49524, 60060, 123856, 26054, 3092, 48505, 120077, 151184, 118306, 272333, 198743, 208100,
    77940, 2064, 180632, 29525, 257712, 60618, 37207, 245912, 37235, 39943, 146890, 194253,
    271276, 40549, 26698, 131466, 257685, 60681, 75148, 61224, 189729, 32000, 191309, 146095,
    33792, 29221, 53427, 230977, 143803, 261063, 288977, 274250, 229097, 61465, 119089, 189914,
    287178, 61989, 3571, 80637, 96304, 37290, 199005, 10565, 199203, 241621, 231839, 163517,
    208271, 35991, 96276, 216301, 185827, 72532, 22989, 274035, 207832, 75229, 40010, 278049,
    26181, 1797, 242028, 11077, 110886, 116853, 245111, 211216, 174857, 155215, 129105, 3398,
    188291, 85824, 274211, 39930, 29558, 3415, 241915, 136315, 168298, 222713, 174872, 229116,
    174893, 234937, 71435, 116441, 146116, 129867, 110536, 119128, 11206, 271525, 120526, 96130,
    172301, 146221, 26232, 77550, 131481, 229560, 10249, 29303, 102883, 222416, 96955, 111388,
    11962, 199518, 132056, 111020, 54825, 86452, 11443, 138636, 53790, 86035, 2530, 48872, 146341,
    62373, 4055, 147096, 37068, 274143, 117355, 46389, 117373, 185410, 232317, 175587, 123473,
    22906, 50321, 269321, 87154, 50145, 151378, 60891, 107607, 60925, 221714, 2113, 193465,
    154674, 2221, 271232, 11797, 46042, 40126, 29038, 79385, 120018, 122531, 224473, 175450,
    36950, 269141, 169059, 223682, 180975, 117117, 180299, 72808, 186057, 263807, 72124, 224744,
    47788, 41403, 124429, 166107, 47500, 12288, 203628, 244764, 4047, 191362, 46374, 83755,
    143169, 100951, 109005, 224879, 199340, 77714, 144693, 35742, 46448, 237010, 219412, 256953,
    86081, 112637, 158811, 213629, 97623, 199736, 207731, 2913, 29941, 121649, 224978, 257704,
    63668, 112025, 23701, 269340, 171978, 237064, 86281, 268550, 118714, 11913, 123180, 61603,
    208454, 205069, 13130, 103165, 138029, 54763, 105054, 111472, 108940, 63137, 242146, 63796,
    199645, 237805, 55131, 37525, 192864, 97321, 87273, 63309, 166585, 214482, 182300, 23515,
    120750, 146352, 261649, 232456, 124765, 180477, 158626, 77299, 40799, 131532, 4994, 142311,
    105299, 168431, 163995, 12591, 62749, 141661, 121837, 94718, 152646, 152698, 179329, 79754,
    5152, 4726, 124115, 131609, 183698, 95360, 34305, 40303, 156992, 112445, 237005, 22890,
    180319, 158840, 188405, 139099, 167361, 268784, 64135, 242261, 93868, 272444, 208751, 268800,
    141807, 105615, 304520, 245817, 144336, 218576, 182373, 132262, 274288, 41974, 236644, 248886,
    98094, 188991, 73301, 274377, 231566, 263276, 42087, 274393, 246452, 218820, 164264, 232770,
    132521, 176144, 273548, 310773, 272506, 321538, 274448, 254290, 159512, 14720]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [139428, 274480, 225525, 274502, 132656, 225606, 139464, 42229, 109691, 312177, 176317, 49160,
    84162, 328904, 322673, 236673, 139560, 316099, 205327, 241716, 314337, 191782, 42352, 237210,
    283267, 188608, 65526, 164354, 65589, 245510, 197730, 266939, 191833, 274054, 153023, 274608,
    293245, 225789, 231584, 320283, 15089, 159925, 272604, 125481, 269585, 133012, 274624, 272228,
    144785, 170157, 274662, 91985, 170173, 218856, 289277, 56220, 88242, 190802, 298056, 229704,
    209388, 181615, 242763, 66426, 88415, 133240, 42713, 209419, 310273, 291060, 298100, 94859,
    317986, 250460, 274680, 274691, 274716, 88554, 133356, 267177, 240316, 66518, 140076, 274751,
    274771, 43095, 194944, 245925, 274790, 66592, 274838, 308784, 66677, 326398, 140183, 198247,
    269886, 329102, 126004, 6723, 282738, 189429, 299377, 80092, 275787, 260653, 274876, 195052,
    177108, 274922, 51514, 201211, 274966, 187120, 126116, 148787, 220464, 258188, 126193, 292667,
    133656, 73638, 275020, 148904, 296680, 275050, 67159, 81563, 297149, 309928, 282036, 324315,
    250817, 303154, 78609, 264519, 170598, 321031, 260837, 173129, 323883, 6983, 43883, 293383,
    275091, 279268, 155820, 272870, 136449, 129226, 43977, 160912, 238614, 130177, 67457, 317810,
    226602, 197514, 260463, 197361, 133932, 277644, 307100, 81590, 183852, 67596, 134000, 195386,
    255064, 276989, 307133, 315336, 326123, 275216, 217383, 114046, 7235, 308901, 122260, 279805,
    184241, 95059, 161402, 299460, 215502, 140790, 260087, 307206, 266244, 161598, 27098, 182955,
    49206, 306381, 275333, 119457, 7534, 243132, 275356, 122895, 177488, 275382, 89738, 223779,
    275418, 149319, 89809, 275466, 179779, 114528, 57768, 290192, 222053, 304809, 207750, 252993,
    167668, 68052, 230025, 260169, 244249, 223278, 140955, 44387, 177608, 195713, 201861, 68168,
    222077, 243200, 17329, 320340, 127027, 188796, 89936, 291624, 301080, 46683, 177732, 277256,
    212029, 255529, 309339, 188814, 321380, 275519, 68339, 44641, 263560, 17655, 280206, 90161,
    79782, 320640, 7935, 7940, 255687, 268200, 266262, 157329, 161905, 227246, 82397, 289635,
    58179, 115067, 273242, 243510, 210434, 328343, 162126, 18187, 18202, 316439, 222862, 183184,
    58426, 287396, 299774, 253646, 278983, 127527, 289748, 292477, 171553, 247573, 180021, 121290,
    115243, 47926, 119977, 213864, 35438, 272138, 255863, 255889, 275559, 227586, 306172, 122984,
    196834, 38598, 34975, 79555, 79017, 265079, 275606, 243719, 221391, 289782, 19188, 324142,
    275628, 275660, 45309, 227692, 267882, 162711, 275674, 135109, 123049, 109333, 288904, 150192,
    185492, 178613, 202980, 74371, 227872, 304213, 251727, 309085, 288176, 92227, 188232, 183458,
    99936, 171706, 153886, 193206, 295877, 180212, 119756, 135176, 271702, 19864, 163003, 163060,
    239317, 268721, 19936, 268050, 167994, 293998]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 35115, 49430, 8134, 75789, 47103, 115798, 8173, 31659, 32237, 69937, 32303, 141190, 123596,
    47167, 138003, 27306, 20276, 154021, 145128, 75805, 8189, 207897, 102549, 51828, 52132, 31679,
    35550, 49484, 240408, 198520, 39218, 431, 440, 33266, 115838, 207915, 52025, 79236, 240076,
    150940, 145482, 326, 192675, 20780, 253918, 217092, 204544, 175166, 39547, 245617, 21251,
    21685, 9777, 214154, 231886, 102343, 142163, 129593, 39691, 27414, 131099, 52667, 203403,
    145505, 247962, 102825, 228316, 85616, 36751, 84838, 22181, 129316, 228198, 198649, 21349,
    29429, 145545, 52838, 96207, 27692, 1693, 116362, 33286, 48556, 60380, 8928, 110007, 53123,
    85374, 110159, 222691, 1092, 137237, 121429, 151276, 232065, 21534, 165700, 110368, 26345,
    240811, 110404, 33762, 269244, 198886, 151166, 11694, 110594, 230434, 72607, 28980, 138344,
    154697, 223058, 157818, 182082, 168467, 4111, 41534, 33199, 192764, 92384, 145471, 151803,
    165816, 204436, 166613, 154858, 157757, 116827, 61278, 85712, 36217, 135360, 207094, 26530,
    3361, 83546, 29249, 46057, 34121, 83585, 229370, 97172, 3752, 204843, 188466, 169097, 13284,
    172552, 111043, 46322, 236067, 2768, 55366, 4069, 4970, 111667, 105336, 76321, 174025, 47818,
    55602, 224681, 52805, 40394, 138493, 26452, 86131, 297691, 54403, 206782, 3486, 258780, 36788,
    199491, 71497, 124286, 31857, 23385, 194286, 72706, 13196, 86057, 75501, 13793, 158032, 34259,
    94693, 248314, 230714, 80942, 143824, 33871, 259083, 63334, 243909, 232565, 188360, 13369,
    63366, 268764, 40848, 205797, 62537, 186096, 175711, 40885, 281634, 136349, 111784, 61728,
    13510, 22739, 47688, 143493, 241999, 147310, 12706, 83330, 142578, 4444, 93811, 12874, 199401,
    208400, 87644, 274284, 319360, 274308, 242352, 164197, 274362, 185546, 242426, 78342, 242473,
    302686, 275758, 98382, 311518, 317122, 197714, 34555, 316923, 259459, 156564, 268867, 132964,
    323191, 272242, 5965, 284738, 259726, 303687, 308696, 66352, 186927, 43214, 176762, 6513,
    319882, 186985, 246826, 325403, 220380, 318093, 133590, 289380, 296264, 43599, 292152, 43737,
    213949, 88822, 209762, 189460, 56789, 197317, 201547, 238672, 244668, 283213, 238782, 57417,
    161602, 189097, 183056, 255281, 261375, 322950, 266197, 177947, 269199]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [69881, 51548, 28282, 58935, 94354, 27333, 115851, 8126, 39177, 20266, 277649, 135, 272, 51844,
    51617, 59072, 104131, 145138, 33298, 59032, 266584, 51904, 197443, 8991, 203184, 118667,
    35648, 8495, 143481, 1001, 59317, 144174, 211916, 239914, 27433, 163195, 39317, 1493, 60130,
    207967, 110322, 31982, 1380, 151208, 843, 71733, 32501, 4819, 251897, 22038, 50312, 123499,
    391, 36565, 120277, 48458, 223834, 52508, 75076, 76854, 80829, 154373, 22966, 60543, 108830,
    110478, 110556, 11701, 256622, 135408, 21896, 224303, 257579, 296862, 35927, 206630, 155239,
    182141, 173889, 313496, 185892, 104756, 188339, 132104, 96686, 147238, 146525, 146580, 87708,
    303707, 320970, 242608, 153251, 67021, 277777, 113672, 275175, 309347, 322376, 114111, 161377,
    130276, 227278]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [35095, 20129, 58931, 51548, 85103, 8126, 198458, 59072, 75903, 20588, 65, 51904, 145138,
    184935, 222343, 102386, 60130, 45772, 910, 35146, 25478, 91166, 29088, 59306, 144174, 110322,
    77109, 391, 8991, 31978, 144094, 51617, 8495, 843, 108830, 4819, 169236, 251897, 107803,
    188339, 50312, 62941, 123499, 47170, 120277, 45811, 76839, 101683, 48458, 39893, 76965,
    146724, 40436, 145975, 86152, 240983, 203578, 35927, 10137, 216342, 119188, 185892, 37018,
    259589, 158351, 4153, 23620, 96686, 147238, 146468, 87058, 183768, 118370, 146580, 54146,
    237139, 303707, 159839, 312201, 268378, 57725, 17878]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [49891, 28282, 58935, 35871, 27333, 115851, 198458, 94354, 51554, 8126, 35590, 39177, 203149,
    20550, 272, 25362, 51687, 104131, 51844, 118667, 31764, 165450, 135, 184935, 33298, 27433,
    8495, 154601, 59032, 51617, 20304, 198552, 104489, 203278, 154663, 21310, 51926, 95830,
    273877, 197443, 52912, 910, 137068, 231954, 239914, 144174, 39317, 217976, 235885, 138189,
    205912, 1003, 95254, 203340, 9063, 31722, 70932, 151208, 80829, 108830, 77424, 4819, 100629,
    256622, 172216, 206721, 120688, 50869, 22038, 123499, 70014, 48724, 49553, 48450, 52508,
    128304, 1493, 151350, 22966, 60543, 135408, 53384, 21896, 155239, 173889, 228991, 253540,
    147041, 40276, 40757, 62394, 62443, 62514, 34345, 151663, 240586, 96686, 146468, 102171,
    146525, 37129, 4589, 83976, 124572, 257786, 252575, 5660, 179529, 160324, 264348, 148669,
    153251, 43698, 272806, 297163, 262403, 57725]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [51548, 49891, 27333, 51554, 198462, 39177, 228171, 8523, 51167, 29088, 224048, 51844, 135,
    31764, 91166, 77109, 104489, 33298, 121710, 154601, 95830, 240062, 910, 174729, 33581, 165450,
    25362, 59032, 136212, 101683, 31722, 36200, 184935, 273877, 144174, 39317, 121645, 51822,
    39552, 59733, 110322, 198591, 48724, 39781, 38876, 52508, 76965, 236052, 32474, 145975,
    100629, 172216, 206721, 46293, 246109, 166782, 86958, 103361, 40757, 13927, 9941, 29415,
    108893, 52653, 128304, 9151, 168071, 1493, 84855, 224520, 60799, 108830, 205912, 51194,
    256622, 151974, 173920, 280324, 156756, 35927, 1856, 119188, 173889, 313496, 107803, 169085,
    158365, 30451, 12246, 147041, 111587, 40720, 40966, 96686, 147238, 146468, 86716, 211960,
    276067, 122220, 118370, 63582, 211422, 123499, 257786, 252575, 200234, 225369, 165927, 109659,
    179529, 174762, 176454, 148329, 233116, 287717, 34567, 276026, 148483, 200847, 43608, 67021,
    140443, 262278, 126261, 126354, 249077, 7339, 210007, 57725, 149840]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [35095, 51548, 20129, 74538, 39158, 8173, 115798, 65, 47103, 69937, 198458, 8126, 59072, 228171,
    27306, 145128, 70046, 20588, 95140, 8189, 138003, 115838, 70118, 51828, 211141, 29088, 20276,
    52132, 92979, 25478, 228196, 45772, 91166, 39218, 505, 231886, 33266, 77109, 94170, 184935,
    102703, 221577, 910, 108763, 173673, 253918, 144174, 48358, 25718, 123782, 121645, 100304,
    70339, 240811, 1092, 129593, 245631, 110322, 110343, 193, 8523, 80386, 47170, 181821, 1693,
    85616, 36200, 150940, 29429, 8928, 39547, 128304, 154804, 192760, 21251, 39552, 53123, 110404,
    32845, 76091, 33198, 60380, 52836, 26345, 26432, 60872, 41186, 50988, 138344, 29249, 23066,
    96380, 83585, 37129, 77769, 240408, 110364, 92384, 101683, 39901, 165700, 35893, 85374,
    168071, 22181, 222691, 61865, 219307, 224520, 71253, 60799, 108830, 144094, 3206, 151166,
    54403, 169236, 240983, 156756, 206782, 35927, 258780, 1856, 251897, 206798, 253999, 230348,
    38816, 40589, 120096, 22474, 10798, 112090, 122551, 23411, 172496, 62198, 107803, 184027,
    37473, 103294, 4069, 97485, 40966, 97521, 147238, 146468, 241275, 118370, 63582, 146580,
    12874, 132031, 54146, 211422, 102202, 108893, 145449, 76965, 52667, 145649, 124579, 154858,
    169229, 157757, 184509, 145787, 61053, 54416, 28980, 154697, 54458, 146942, 204687, 185094,
    152198, 71979, 108848, 62060, 111330, 31854, 75452, 124873, 224448, 216342, 84991, 83575,
    213560, 31859, 237073, 23385, 97010, 142550, 211249, 119188, 117079, 75501, 13793, 188466,
    259589, 30451, 189838, 36173, 80942, 2768, 103361, 232565, 188360, 219484, 175673, 81136,
    23620, 147224, 63954, 96686, 311601, 183768, 147310, 154417, 203464, 174002, 4444, 62931,
    4589, 22943, 120856, 272419, 32592, 64247, 266782, 87563, 237139, 200101, 87644, 223724,
    300316, 84041, 49677, 125213, 322779, 200127, 318117, 276128, 208886, 297755, 268867, 159839,
    170055, 84263, 174206, 5965, 276026, 15315, 126697, 322359, 233840, 283213, 184322, 255219,
    114364, 35377, 17428, 114686, 270361, 201992, 256324, 245749, 261375, 57855, 57875, 324590,
    276233, 269191, 161931, 258533, 195944, 103790, 68672, 273282, 167726, 106884, 193137, 328303,
    69066, 328424, 202707, 318783, 314177, 107345, 99968, 231399, 150679]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [49430, 31659, 47167, 35146, 20162, 32303, 75903, 173, 74577, 59306, 49484, 217070, 102386,
    28495, 32730, 391, 222339, 192675, 74715, 145138, 39333, 35550, 69986, 256034, 141171, 47118,
    85186, 36446, 76798, 45811, 976, 100569, 10053, 247962, 110007, 8991, 102825, 21685, 131099,
    124198, 229314, 157667, 245437, 72008, 194286, 224587, 172552, 208399, 83365, 74811, 21349,
    145545, 39691, 137820, 84838, 173782, 165816, 33762, 269244, 40436, 26452, 83546, 53470,
    157641, 10137, 157818, 182082, 116477, 229539, 61541, 156770, 71965, 111304, 168849, 199491,
    94587, 92861, 172048, 80664, 182112, 158032, 131830, 158351, 185386, 53893, 199654, 189821,
    29385, 33871, 12530, 105336, 87058, 83330, 246187, 91777, 105695, 312456, 319360, 242426,
    259459, 200501, 297847, 303707, 272242, 231780, 309016, 327662, 273932, 257364, 150156,
    128020, 162921, 203116]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [49430, 47079, 31659, 35146, 70143, 75809, 20162, 35590, 28314, 173, 25438, 74568, 75903,
    231903, 49484, 32236, 74577, 69986, 224048, 217070, 102386, 32730, 192675, 70273, 145138,
    222339, 28495, 35550, 20350, 47607, 245960, 25921, 95983, 241330, 47118, 391, 32343, 154037,
    20604, 85186, 123610, 976, 28625, 104524, 85337, 10053, 47631, 8991, 20839, 131099, 110115,
    124198, 151250, 120404, 154722, 157667, 182112, 53893, 199654, 208399, 74811, 151121, 1257,
    137820, 96049, 218685, 269244, 26452, 53470, 122430, 182082, 71965, 111304, 168849, 74969,
    123988, 108618, 199491, 72008, 92861, 11978, 172048, 80664, 2600, 136965, 78073, 185390,
    189821, 29385, 87058, 71572, 83365, 37168, 105695, 200501, 65640, 297847, 322872, 258029,
    288628, 226836, 327662, 17996, 288261, 234326, 210510, 257364, 247649, 263392, 81740, 153956,
    241612]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [49430, 51554, 32303, 135, 82201, 74568, 224048, 154021, 32730, 49484, 217070, 28495, 25765,
    192675, 245960, 85186, 39333, 193236, 39317, 174729, 35550, 74715, 110057, 166493, 69986,
    247962, 21100, 36446, 29415, 21349, 232065, 86367, 45811, 85337, 35249, 145545, 110368, 8991,
    102825, 20839, 21685, 38876, 116362, 145505, 124168, 46257, 154838, 151250, 241389, 229314,
    107634, 194286, 224587, 122220, 33286, 52805, 47333, 212094, 137820, 228316, 96049, 84838,
    236052, 269244, 204436, 49995, 75192, 205912, 40436, 26452, 280324, 46057, 157818, 182082,
    231486, 181733, 71965, 111304, 123988, 108612, 71497, 117090, 158032, 242055, 172552, 147041,
    33871, 249187, 243909, 296866, 87058, 223467, 147271, 83330, 93811, 41534, 104258, 109023,
    91777, 105695, 242371, 242426, 257935, 276330, 87946, 65830, 272242, 288628, 238672, 327662,
    162021, 150156, 263392, 128020, 234825]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [27250, 38863, 20162, 25438, 102383, 32303, 51554, 35590, 173, 231903, 224048, 20350, 32730,
    192675, 217070, 47607, 74568, 28495, 245960, 39333, 95983, 25839, 85186, 32343, 25921, 28625,
    154045, 91138, 69986, 47118, 116018, 174729, 231972, 21100, 75903, 20604, 35249, 110057,
    110115, 154838, 86367, 21349, 45811, 85337, 10053, 1264, 198779, 47631, 20839, 218685, 40436,
    151250, 10137, 229539, 229314, 194286, 71574, 122220, 74811, 29415, 1257, 70668, 47333, 93397,
    102825, 137820, 9134, 96049, 124168, 49995, 124198, 2007, 181940, 155146, 53470, 249399,
    46290, 203578, 116477, 231486, 230377, 241389, 71965, 111304, 168849, 123988, 108612, 72008,
    80664, 182112, 2600, 242055, 234982, 185386, 29385, 33871, 87058, 41005, 86661, 147271, 96824,
    104258, 112052, 109023, 105695, 82141, 167407, 242371, 42477, 297847, 301250, 98715, 65830,
    24118, 258029, 288628, 226640, 307610, 308001, 17440, 243337, 306473, 17583, 17996, 162021,
    288261, 234326, 196812, 257364, 263392, 81740, 153956]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 204272, 49430, 8134, 75789, 35871, 31659, 8173, 47103, 198462, 51554, 32289, 39177, 135,
    8313, 228171, 20550, 25362, 35590, 165450, 20276, 123596, 154021, 145128, 47593, 35550, 20304,
    76720, 82796, 39218, 184935, 115838, 79600, 76738, 189801, 192675, 207915, 217070, 31764,
    142163, 196347, 28389, 109900, 144170, 231878, 326, 198591, 39264, 245617, 85599, 77165,
    59032, 198552, 217047, 85152, 154601, 173681, 52912, 20983, 59733, 21310, 180794, 95830,
    25839, 39317, 85616, 1493, 123798, 247962, 70932, 217976, 100617, 84838, 93423, 137068,
    231955, 138189, 228196, 32731, 33973, 60088, 36751, 236052, 1092, 243881, 48724, 27692,
    102825, 52653, 228316, 236549, 33762, 3245, 46024, 198651, 45811, 21111, 110007, 38876,
    128304, 116362, 76965, 253533, 59933, 1220, 124145, 46257, 77424, 131386, 204968, 155161,
    110594, 284795, 72606, 206721, 206737, 22348, 154697, 228330, 111099, 242208, 61725, 192764,
    29415, 21349, 52805, 232065, 110376, 52508, 237029, 60799, 205912, 2007, 154858, 40436,
    100629, 13014, 204473, 256622, 230434, 26514, 173920, 120688, 62224, 246109, 29849, 166782,
    37494, 147041, 143852, 2812, 249187, 4021, 13343, 40757, 4069, 62537, 81058, 111667, 33919,
    179034, 186096, 128381, 83268, 33959, 33286, 1104, 9063, 35249, 31722, 39901, 173720, 84855,
    224520, 142250, 185076, 145975, 31998, 155146, 206609, 13000, 30037, 207094, 275958, 147472,
    53384, 199166, 130559, 2256, 28980, 54442, 243941, 2411, 151533, 62035, 194101, 26756, 124286,
    31857, 23385, 104988, 97038, 222748, 83585, 172496, 13196, 157990, 71563, 173889, 221752,
    83649, 313496, 208503, 48923, 29800, 169085, 34258, 249873, 86566, 103278, 13284, 253540,
    63295, 143824, 33871, 2768, 40720, 232240, 243909, 188360, 62443, 13369, 129385, 211285,
    175711, 130589, 151663, 72948, 33927, 240586, 111784, 12518, 105336, 266736, 244034, 72985,
    47688, 245468, 102171, 13578, 276067, 257786, 252575, 159344, 167479, 225453, 257888, 258896,
    284344, 5660, 317122, 205334, 225679, 242508, 326082, 197714, 276415, 106253, 84237, 312410,
    316923, 259459, 179529, 174762, 303567, 15024, 176454, 287717, 196572, 233132, 259726, 170346,
    242796, 176762, 325403, 130927, 264348, 153128, 148669, 155575, 274099, 128559, 299420, 66950,
    43599, 291336, 43698, 272814, 297163, 73681, 126354, 226617, 33135, 262403, 322359, 121064,
    89369, 79524, 249077, 114148, 189097, 183056, 130216, 177569, 315575, 205696, 7751, 273076,
    24687, 244522, 325671]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [35115, 58931, 207106, 28282, 27333, 82191, 32237, 115851, 94354, 51687, 70014, 272, 71670,
    92979, 20780, 253918, 1206, 203278, 51617, 33266, 51926, 108763, 175166, 39547, 53123, 92703,
    59250, 431, 203340, 39691, 1693, 154663, 203239, 75805, 1003, 95254, 108893, 8928, 203379,
    168137, 222691, 151350, 86131, 135360, 118342, 313905, 111043, 198520, 48450, 145471, 21158,
    235885, 131099, 83417, 4819, 95310, 77928, 276490, 223058, 172059, 228991, 169097, 80942,
    62394, 62412, 40848, 62514, 12435, 61728, 169636, 224947, 112493, 145882, 147310, 302686,
    306852, 272686, 160324, 186985, 148515, 133590, 133645, 213949, 283213]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [35107, 92292, 207106, 32237, 82191, 76928, 69937, 33266, 25478, 25419, 38863, 136212, 29088,
    20780, 240408, 253918, 175166, 21251, 53123, 104489, 9415, 8189, 95804, 79236, 108763, 110057,
    71670, 8928, 203403, 75805, 431, 223834, 20839, 145449, 222689, 48358, 108893, 9514, 80517,
    129316, 203239, 151166, 138344, 182082, 13927, 147123, 198520, 145471, 168772, 204436, 229307,
    23005, 151974, 135360, 3361, 223058, 80502, 157818, 124873, 80882, 172059, 13793, 248360,
    103294, 230496, 80942, 259083, 63334, 4111, 219486, 123651, 40848, 62514, 86716, 249828,
    306813, 304530, 302686, 166943, 159547, 98378, 148094, 268867, 233116, 233141, 200847, 272686,
    233509, 264361, 320530, 201236, 238672, 283213, 228666]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [69881, 69892, 35115, 28296, 58931, 74523, 28282, 207106, 8157, 27341, 82191, 51687, 92979,
    94354, 74695, 70161, 51617, 253918, 32237, 115851, 203239, 38863, 33266, 51926, 25419, 203340,
    203278, 92703, 272, 59250, 49488, 95276, 168137, 22270, 313905, 82782, 1003, 95254, 60004,
    80262, 71670, 48450, 21158, 145449, 82417, 1693, 235885, 276490, 145839, 124873, 224613,
    228991, 169097, 152323, 12443, 145886, 109493, 147310, 312392, 305972, 87946]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [35107, 28296, 92292, 207106, 32270, 8157, 82191, 74695, 193, 51687, 92979, 193427, 25478,
    25419, 76928, 136212, 82782, 71670, 179, 219215, 70111, 59434, 91138, 28406, 79236, 203395,
    9415, 75805, 115912, 59250, 431, 29088, 110057, 20839, 145449, 91483, 38863, 49488, 108893,
    8928, 168772, 203239, 222689, 144094, 2053, 138344, 120568, 60004, 9514, 52838, 107502,
    157595, 229307, 3206, 154870, 4801, 151974, 276490, 128405, 29237, 3361, 131564, 30119, 80502,
    111330, 228983, 230496, 123651, 147123, 12435, 86661, 299671, 328670, 105840, 194521, 84109,
    166943, 194599, 147923, 281761, 197799, 196687, 270116, 228666]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [204272, 28296, 8126, 74538, 39158, 35871, 47103, 51554, 198462, 69937, 32303, 135, 228171,
    25362, 27306, 165450, 192654, 95804, 76928, 38863, 431, 193, 70046, 35550, 35590, 8189, 29088,
    70118, 25478, 50743, 115838, 228196, 94170, 32730, 39218, 79236, 92979, 70181, 231886, 489,
    240408, 79600, 184935, 25839, 59051, 8908, 207915, 217070, 154804, 76885, 48436, 121696,
    20790, 136212, 79963, 70668, 110057, 47632, 217560, 153995, 168699, 38876, 168362, 203395,
    266596, 181511, 84800, 85222, 145242, 116018, 48358, 28625, 189801, 217115, 245617, 39317,
    31831, 180794, 142163, 198591, 115951, 32795, 85599, 96049, 154601, 104489, 108893, 35893,
    9415, 189868, 212317, 29415, 1104, 45811, 35249, 52838, 8928, 59632, 231955, 122040, 82800,
    59992, 33198, 198651, 9514, 21111, 47333, 52470, 20839, 145449, 1693, 168772, 76965, 80517,
    203239, 124168, 211285, 85337, 212094, 110376, 168071, 222689, 33320, 46257, 218685, 224520,
    49995, 75192, 60763, 60799, 144094, 3206, 151166, 171959, 175408, 13014, 121425, 284795,
    206721, 199166, 10408, 2256, 54416, 138344, 206782, 151561, 85677, 10234, 86367, 116512,
    83585, 172496, 29849, 166782, 147041, 83268, 244780, 192764, 92384, 123137, 39901, 173773,
    165700, 128304, 168149, 124145, 71249, 138493, 205912, 2007, 40436, 173729, 11701, 30037,
    256622, 151974, 266727, 168161, 92590, 77483, 50984, 249407, 280324, 2355, 229539, 231486,
    181733, 128261, 230377, 230348, 146942, 166550, 189938, 40589, 241414, 229314, 185094, 124873,
    84991, 71497, 157990, 41670, 86566, 103278, 30451, 22592, 33871, 2768, 249187, 13343, 243909,
    4069, 77615, 123651, 285967, 147168, 242208, 72948, 117399, 130602, 61728, 204948, 97521,
    146468, 41005, 86661, 204203, 83323, 96824, 93511, 48724, 21349, 137820, 36751, 236052,
    138504, 154838, 41186, 206609, 157757, 259514, 13000, 207193, 29237, 248788, 173920, 120452,
    95529, 61066, 120688, 2322, 46057, 206798, 237531, 253999, 241389, 23181, 146287, 123988,
    182043, 62060, 111330, 124266, 142271, 224456, 93620, 180451, 213560, 31857, 237073, 23385,
    117090, 13793, 184027, 37473, 86553, 13284, 103294, 253540, 107859, 4021, 13927, 205797,
    147127, 213710, 232489, 97468, 222380, 179163, 61751, 242088, 105336, 86624, 63954, 37692,
    40345, 146489, 172616, 223467, 49065, 147271, 111927, 13578, 276067, 272419, 109023, 125062,
    91777, 109054, 266782, 237139, 185231, 82141, 322779, 242371, 317365, 147813, 51096, 159547,
    147927, 34541, 225679, 65361, 242508, 197714, 84237, 159669, 228454, 179529, 73342, 42477,
    200549, 159839, 87946, 79493, 233116, 93944, 256164, 159888, 319098, 15626, 242815, 268907,
    42775, 278337, 6159, 220364, 233443, 176762, 235386, 325847, 325403, 264348, 292928, 133526,
    117570, 113362, 264361, 155575, 43608, 153252, 73681, 187322, 288628, 31233, 314906, 215369,
    226640, 322718, 270116, 89369, 249077, 114148, 184746, 244222, 114364, 195663, 258391, 273062,
    315575, 168328, 7751, 187815, 17440, 114687, 149642, 243337, 34819, 304123, 141021, 265201,
    162021, 103790, 234326, 313151, 267752, 193137, 122960, 99432, 328424, 234419, 80180, 318783,
    244716, 309762, 49749, 221392, 214000, 202875, 118017, 38652, 101992]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [35095, 7, 35107, 20129, 31659, 92292, 138003, 154021, 8173, 47593, 20550, 27250, 219215, 20780,
    145128, 306322, 230393, 79926, 59032, 20276, 108763, 813, 115798, 33762, 108830, 9063, 232065,
    231972, 1092, 204436, 84855, 258780, 156804, 101683, 52805, 31722, 116362, 110404, 173720,
    72498, 28980, 35927, 182082, 112090, 75452, 122551, 194286, 173889, 221752, 208503, 104756,
    239512, 120568, 186096, 111784, 244034, 263223, 96686, 33019, 33959, 87563, 109192, 98378,
    311518, 322862, 196572, 233141, 167012, 283213, 210007, 201992]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [51548, 35095, 20129, 65, 8173, 27250, 138003, 102383, 115798, 231903, 20276, 20350, 47607,
    219215, 145128, 74568, 245960, 39333, 20588, 505, 306322, 95983, 80386, 49512, 33202, 813,
    156429, 110343, 207702, 108763, 101683, 1143, 231972, 108830, 35335, 232065, 31722, 212517,
    110404, 1092, 190706, 112090, 91138, 50926, 145649, 20890, 72498, 151250, 181940, 53470,
    258780, 204687, 122551, 83575, 94228, 182112, 2600, 234982, 141598, 188360, 78131, 257179,
    4165, 40966, 49025, 96686, 147238, 71574, 33019, 64247, 105695, 87563, 84041, 257803, 208886,
    235472, 35377, 308001, 270361, 17996, 288261, 195944, 68634, 68672, 81740]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [35095, 7, 35107, 31659, 32270, 74695, 92292, 207106, 154021, 27250, 8173, 47593, 20550, 70111,
    20276, 76720, 28389, 219215, 59434, 145128, 59032, 306322, 76738, 198552, 230393, 110007,
    193427, 52805, 27692, 52912, 100617, 253533, 33202, 120329, 60303, 84855, 3245, 60108, 101683,
    232065, 70932, 50926, 138189, 173720, 155161, 46293, 71563, 208503, 37494, 143824, 46322,
    143852, 120568, 131961, 186096, 111784, 244034, 72985, 83814, 33959, 64124, 282551, 257803,
    109144, 166943, 109192, 196572, 233141, 262403]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [35095, 25266, 92292, 20129, 32270, 27250, 20550, 138003, 69956, 47593, 20350, 70111, 219215,
    25419, 59032, 102383, 104542, 79926, 306322, 39333, 110290, 102720, 180366, 20448, 8780,
    142182, 52805, 1143, 110043, 91138, 76738, 91126, 212517, 230393, 231972, 60303, 79369,
    231903, 181793, 245976, 198708, 1257, 21368, 232065, 50926, 253533, 95983, 33202, 813, 156429,
    84855, 151250, 112090, 230496, 206168, 34321, 193489, 207702, 52795, 101683, 205883, 9063,
    145649, 110404, 167176, 3225, 53470, 241935, 53082, 224397, 74968, 35335, 234982, 86958,
    63295, 4165, 111738, 34363, 49025, 71574, 33019, 64124, 87563, 257803, 14791, 264140, 322862,
    196572, 233141, 167012, 235472, 210007, 264609, 153426, 177569, 255309, 179812, 245285,
    264847, 68634, 202635]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (3, 3, 5) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (3,3,5) (7,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (3,3,5) (5,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (3,3,5) (3,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (3,3,5) (1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (3,3,5) (-5,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (3,3,5) (-7,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (3,3,5) (-3,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (3,3,5) (-1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo3.R07.PosZ
