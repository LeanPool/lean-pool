/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R07Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R07.PosZ
/-- Packed bitset 0 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask0 : Nat := sunMask% [
  "ffffff9dbf5599bf559fbfdd99bff5d9ffd599bf55ffffffbbbf77dbff559fbf55dfff55bbbf77f9ff55fd",
  "ff55f9bf759fbf55bbbfff99bfdd99ffddfb3ff98e2f019a2f018fff81ffffff8e2f058a6f0fffffff8b2f",
  "a18aff8ddf6f459bff91fffffffa6ff58aff49ff7f55ceeffdffffffcaef89faaf8d883f01af2f23982f41",
  "9fff89882fa1882f018a3f01ffffff8a2f01aaff059fffa1993f15bf3f3ff9af8988ffc9f82f01aa2f01aa",
  "2fffceefcdf82f05ffffffbc2f11b8af99ffffd5b82fb1f82ff1b82f11fffffffaff11baff15bf2f1ffd7f",
  "f5bb2fb3f8af91b8ff51f82f91ba2f13ba2fffffffffb82f158f3f4f8eff03ffffff8f2f819b3fb5882f11",
  "882f01fffffffa2f278aff059f6f01993f11ab2f23f86f01afff4ff8af018a2f41aa2fff99bf9d8c2f25df",
  "7ff59d3f91993f919f3fb1997fb1993f91bb7fb3ffffff9b3f919bffd59fffb1bb3ff3bbbfbbf93f91ffff",
  "fffb3fb39b3f91ff7fffb9bf99993f95ffffff8c2f118f2f018f2f81882faf993f1f882f05ffffff8f2f0f",
  "ceff059f2f019d3f1fbb3f33fe2f3fcfff41fa6f05ce2f81bb3fff8caf8d882f158aff8d8faf058a2f058f",
  "2f85fa2fb58a2f0faa2f27ffffff8aff05ceffcd9f3f55fb3f15ab3f27faff158aff45faff05ffffffaaaf",
  "ff8aaf9d8a2f05aa3ff3fefff3aa2ff3af2ff3ae2ff3ee6ff7aa7ff3ffffffaa2ff3bafff7fffff7bbbff3",
  "abfffbfa2ffbaafff7fb3ff3aa6fffaafffffaaffbaaaff7fa3f0fae2f29fa2f0fbf3f9faaefabaa2f01bb",
  "3f11ffffffaa6f41aaff95bf2ff1bbbf99abff23fa2f01efff51faaf01ae2f01aa2fffbbff9ffb3f158f3f",
  "419f3f41ffffff9f2fc18fafe98f2f41cf2f41ffffff8f2f418fff459f2f41df3f5fff2f63ff2f418fff41",
  "ff2ff18f2f41bfffff8faff9ff2f6d993f11ffffff993f919f3ff199ffb1ffffff9d3f11ffffff9b3f119b",
  "ff159f3f11b93f1fbfbfbffd7f5599ffd9f93f319b3f11ff7fff9dbf9f993f15f83f0d8c2f4988ff09cf6f",
  "ef882ff9882f098c2f0g13/8aff0f9f2f0dbb3f3bbb2f2bf9af0fccff4df82f0b8a2f09ffffff88af89f8a",
  "f0ffcbfcb8caf8ba8af8b8fafabffffff88bf8ba8af8bffffff8aaf8b8affcfdfefcfddffdfabafabf8aff",
  "b88ffcff8afab8aaf8beeefffccefcf88afag121/983f0fffffffaa2f23cfaf898cafa9882f019caf0ffff",
  "fff8a2ff18aff059f2f4g14/82f0188ff45f86f018aaf89ffffff88aff9882f0fbfff6fff2f699f2ff99f3",
  "ff9ff2fe9bf3f6b9f2f6bffffff9f2fe9bfff6d9f3f69ffffffbf2f6bff2fedffffffff2f69ffffffbf6ff",
  "f9fafe99faf6dg120/af7f6fafefebbfff73af6febafefebafeffbaf6f63ffffffaf6f63afff67bf7f73ff",
  "ffffef6f67ff6f6befff63ff6f63af6f63af6fffafefebaf6f678e7f218c2f01882f218f2f81de6fe5a82f",
  "f18a2f61ffffffaa2f018bff459f6f01993f11fb6ff3f82f01b9ff51ff2f238a2f01aa2fff98af89f82fa5",
  "aafffb8cfff9affff38ffff38afff588fff188fff1ffffff8fffff8afff59ffff5b9fff1abfff7f8ffff88",
  "fff1f8fff1cafff1eeffff88fff988fff5g120/bb3f339d3f11993f119f3f91997fb19b3f1199bf99fffff",
  "f9b7f119bff159f3f11g13/9ff99d9ff53ff7f5d9b3f15bb3fff9dbf9dffffffdf7f459c2f01982f01df6f",
  "e59a2fa19f2f01982f01g12/9aff059faf8fbb3f33bbbfbfffffff98ffc3fc2ff19eaf01bf2fffb8af8999",
  "2f05883ff1ff7fa3883fc18f7f81ffffffec7fc5883f81ffffff8a3f898aff8f9f3fff9d3f91abffa3fc7f",
  "c5aaffe3f83f818aff81aa3fff88bf8b893f858a3f0f8e3f218a3f018f3f81eabfe9aabf898aff21ffffff",
  "8a3f01caff0ddf7f45bb3f33fb3f23fe3f098aff41fe3f818b3f09aa3fffcabf898afff5883f1fcc6f5599",
  "ff1fcf2f95g12/882f31ffffffcbaf998fff1f9f2f11993f15ab2f33fd2f11aaff73fcff55ffffffaaafff",
  "8caf99c82ff5fa3f8ffeff9ffaaf1fff3fbffa6faffb2f0ffeffcffffffffe2f0ffaff0fffaf0fff7f5ffb",
  "3f3ffaaf8ffag12/2f0ffbfffffbaf8ffaaf8f883f418cff43ffffff8f2fe1882fe1cc6f45882f41ffffff",
  "8b2f418aff459f2f41993f51fb6f63fa2f6388fff1f82f41fa2f41bf3fff88afc9aa2ff7bb3f3fbf3ff39f",
  "ff11ff7fd5997fb5993ff1bb3f33ffffffdb3f139bff159f3f119d7f1fbbbf33fb3f11d9ff51f93f11db3f",
  "31bb3ffff9ff99ffffff"]

/-- Packed bitset 1 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask1 : Nat := sunMask% [
  "ffffff9dbf5599bf559fbfd599bff599ff5599bf55ffffffbbbf779bff559fbf55ddff55bbbf77f9ff55dd",
  "ff55f9bf559bbf55bbbfff99bfdd99bfddfb3ff18e2f019a2f018fff81ffffff8a2f018a2f0fffffff8b2f",
  "018aff8ddf6f459bff11fffffffa2ff18aff41ff7f55ceeffdffffff8aaf89faaf8d883f01af2f23982f01",
  "9fff81882fa1882f01883f01ffffff8a2f018aff059fff01993f11bf3f3ff9af8988ffc9f82f018a2f01aa",
  "2fffccefcdf82f05ffffffbc2f11b8af99ffffd5b82fb1b82ff1b82f11fffffffaff11baff15bf2f1ffd7f",
  "f5bb2f33f82f11b8ff51f82f11ba2f13ba2fffffffffb82f158f3f0f8cff03ffffff8f2f81993fb1882f11",
  "882f01fffffffa2f238aff059f2f01993f11ab2f23f82f018fff4ff82f018a2f01aa2fff99bf99882f25df",
  "7ff59d3f91993f919f3f91993fb1993f91bb3fb3ffffff9b3f919bff959f3f91bb3fb3bbbfbbf93f91ffff",
  "fffb3fb39b3f91ff7fff99bf99993f95ffffff8c2f118f2f018f2f81882faf993f1f882f01ffffff8f2f0f",
  "8aff059f2f01993f1fbb3f33fa2f3f8fff41f82f018a2f01bb3fff88af89882f158aff8d8f2f058a2f058f",
  "2f85fa2fb58a2f0faa2f27ffffff8aff05ceffcd9f3f15fb3f15ab3f27faff158aff45faff05ffffffaaaf",
  "ff8aaf9d8a2f05aa3ff3fefff3aa2ff3af2ff3aa2ff3ee6ff7aa3ff3ffffffaa2ff3bafff7fffff7bb3ff3",
  "abfffbfa2ff3aafff3fb3ff3aa2fffaafffffaaffbaa2ff7fa3f0fae2f01fa2f0fbf3f9faaafabaa2f01bb",
  "3f11ffffffaa2f01aaff15bf2ff1bbbf99abff23fa2f01afff51fa2f01aa2f01aa2fffbbbf9fbb3f158f3f",
  "419f3f41ffffff9f2fc18fafe98f2f418f2f41ffffff8f2f418fff459f2f419f3f5fff2f63ff2f418fff41",
  "ff2ff18f2f41bfffff8faff9ff2f65993f11ffffff993f119f3ff199ffb1ffffff993f11ffffff9b3f119b",
  "ff159f3f11993f1fbfbfbffd7f5599ffd9f93f119b3f11ff7fff99bf9f993f15f83f098c2f0988ff09cf6f",
  "cf882ff9882f09882f0g13/8aff0f9f2f09bb3f3bbb2f2bf92f0fccff4df82f0b8a2f09ffffff88af89f82",
  "f0ff8bf8b8caf8b88af8b8faf8bffffff88bf8b88af8bffffff8aaf8b8aff8fdfefcfddffdfabafabf8aff",
  "b88ffcff8afab8aaf8beeefffccefcf88afag121/983f0fffffffaa2f238faf8988afa9882f01982f0ffff",
  "fff8a2ff18aff059f2f0g14/82f0188ff41f82f018aaf89ffffff88aff9882f0fbfff6fff2f699f2ff99f3",
  "ff9ff2fe9bf3f6b9f2f6bffffff9f2f699fff6d9f3f69ffffffbf2f6bff2f69ffffffff2f69ffffffbf2ff",
  "f9fafe99f2f6dg120/af7f6fafefebbfff73af6fe3afefebafeffbaf6f63ffffffaf6f63afff67bf7f73ff",
  "ffffef6f67ff6f63afff63ff6f63af6f63af6fffafefebaf6f67883f018c2f01882f018f2f81dc6fe5882f",
  "f1882f01ffffff8a2f018bff059f2f01993f11fb2ff3f82f0199ff51ff2f238a2f01aa2fff98af89f82f25",
  "aafffb8cfff9affff38ffff388fff188fff188fff1ffffff8fffff8afff59ffff199fff1abfff3f8ffff88",
  "fff1f8fff18afff1aaffff88fff988fff5g120/bb3f339d3f11993f119f3f91993fb1993f1199bf99fffff",
  "f9b3f119bff159f3f11g13/9bf9999ff53fd7f559b3f11bb3fff99bf99ffffffdf7f459c2f01982f01df6f",
  "c5982fa19f2f01982f01g12/9aff059faf8fbb3f33bbbfbfffffff98ff43f82ff19a2f01bf2fff98af8999",
  "2f05883ff1ff3fa3883f818f3f81ffffffcc7fc5883f81ffffff8a3f818aff8f9f3fff993f91abffa3fc7f",
  "c5aaffe3f83f818aff81aa3fff88bf8b893f858a3f0f8e3f018a3f018f3f818abfa98abf898aff01ffffff",
  "8a3f018aff05df7f45bb3f33fb3f23fa3f018aff41fa3f018b3f01aa3fff8abf898afff5883f1fcc6f5599",
  "ff1f8f2f91g12/882f11ffffff8baf998fff1f9f2f11993f11ab2f33f92f11aaff73fcff55ffffffaa2fff",
  "88af99882ff5fa3f0ffeff1ffa2f1fff3fbffa2faffb2f0ffeffcffffffffa2f0ffaff0fff2f0fff7f5ffb",
  "3f3ffaaf8ffag12/2f0ffbfffffbaf8ffaaf8f883f418cff43ffffff8f2fc1882fe1cc6f45882f41ffffff",
  "8b2f418aff459f2f41993f51fb2f63fa2f6388fff1f82f41fa2f41bf3fff88afc9aa2f77bb3f3fbf3ff39f",
  "ff11ff7fd5993fb1993ff1bb3f33ffffff9b3f139bff159f3f11993f1fbb3f33f93f1199ff51f93f119b3f",
  "31bb3ffff9bf99ffffff"]

/-- Packed bitset 2 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask2 : Nat := sunMask% [
  "g10/dg15/bfffffffdg29/5fffffdfffff7ffdff5g35/dg122/d3fffffag17/3fffff2g16/e2g16/dbg16/",
  "efffffcg24/eg10/ceg23/ag34/dffffffeg10/efffffdg22/bfag13/afffffffef6fffffffffbf2g16/ea",
  "fafffffff9f6f8f9dff9ffffffffdff8g11/eg21/2fafdf7fffddbf9fffffff9f7fffbf7fbfdg19/3f9fff",
  "ffffdfffbg17/9g33/3g131/afffffffff9g11/bf3g16/eg10/9f7fffffbg15/bg29/df2g23/6fffff3g22",
  "/eeg17/bg10/ebg35/bg10/effeg59/dfffff6g17/cg23/7g19/bfbfffbfbfffeg39/dg11/cfag33/ef9d7",
  "f5g13/9f3fffbfffbg21/bfbg26/d7f5fbffffffdff7g26/dfffffeffeg13/bfffff8fff8g25/dfff4fbff",
  "fbfffff6ffdff0feeg32/affdffdf8cef8fffffffafafffffffff8fff8g13/ceaf8fffffffdfefffdfffdf",
  "fffffffcbfffbffffffcffeg19/afafag125/7g13/eg11/afffag13/eg11/bfff6g17/2fag29/efff2g19/",
  "9f3fffff3fffbg29/9g19/3g33/bg245/9fffffbfbfbfffffff9g11/bfbg17/bg28/dffdg33/bfbfffffff",
  "fcg10/9fffffbg35/dg18/cfffffefffffeg150/3f7f9dbf9g17/bf9fff9g15/7f5fffffffbf7g16/dg14/",
  "5g32/cffcg23/eg25/dfffcg20/efffffcg22/dfff4fbfbg15/ag29/eebf9fffffffbg18/cffcffeg28/ef",
  "bfafffbfffffffafffffffff3fffffbfffffbf8g14/e3f2g23/6ffeg40/9fbg45/dfffbfffffff9fffbg11",
  "/7fffbfffbeg28/dg25/3g29/ag11/eg17/bg35/efff9dbfdf8cffcfffffff8g11/cfeg15/cfafefffffff",
  "9ffffffdffdfffffeffeg42/3g17/7fffff7g25/bfffffffff7f9fffff9fffffffff3fdg37/"]

/-- Packed bitset 3 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask3 : Nat := sunMask% [
  "g26/bfffffffdg29/7g14/dff5g35/dg122/dffffffag23/2g58/cg24/eg10/eg24/bg34/dg17/eg28/bfb",
  "g13/ag19/bf2g27/bfffaf9fff9g11/9g11/eg21/ag11/bf9g15/7fbg35/bg51/bg131/bg21/bf3g27/bf7",
  "fffffbg15/bg31/ag29/3g41/bg11/bg35/bg10/effeg83/eg95/dg11/dfeg35/dd7f5g74/d7f5ffffffff",
  "dff7g26/dfffffeffeg19/9fff8g29/6g14/dff1feeg32/bffdffdf9fff8g19/9fff8g45/bfffbffffffff",
  "feg19/afbfbg151/bfffag25/bfff6g17/3fag29/efffbg27/3fffbg29/bg19/3g33/bg607/3fff9fbf9g1",
  "9/9fff9g25/bf7g16/dg14/5g59/eg29/eg49/dfffdfbg59/bg18/dffdffeg32/bg11/eg23/dg87/bg57/b",
  "fffbg15/bfffbg97/eg53/efffffbffffeg174/7fffffffdfffffffff7fdg37/"]

/-- Packed bitset 4 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask4 : Nat := sunMask% [
  "g10/dg15/bfffffffdg35/dffffffffdffdg35/dg122/dffffffag17/bfffffag58/dg24/eg10/deg23/ag",
  "41/eg16/dg24/eg13/efffffffefeg11/ag17/ag11/efffbfffbg11/8g11/eg25/dfffffdfbfdfffffff9f",
  "ffffffffbg23/9g29/9g33/bg131/afffffffff9g11/bfbg35/bg45/dfbg23/efffffbg22/eeg17/bg10/e",
  "bg35/bg13/eg59/dfffffeg17/cg43/bg11/eg39/dg11/cg35/eg19/bfffffffffbg21/bfbg77/eg19/aff",
  "fag41/efffffag35/affdffffddefffffffffbfbfffffffffbfffag13/dfefefffffffffefffdg12/cbg10",
  "/cffeg19/bfafag139/eg11/afffag29/eg17/ag31/efffag19/9fbfffffbfffbg49/bg33/bg245/bg17/d",
  "g11/bfbg17/bg28/dg36/bfbffffffffdg10/9g60/dg162/bfffddbfdg19/bfff9g59/dg32/dffcg23/eg2",
  "9/eg26/eg22/dfffcfbfbg15/ag29/eebfbg26/dffcg31/efffag11/eg23/dg17/eg23/effeg92/bg27/bg",
  "89/ag11/eg17/bg35/efffffffffdfffefffffffcg11/efeg15/cfafeg23/eg113/dfffffffffbg39/"]

/-- Packed bitset 5 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask5 : Nat := sunMask% [
  "g10/dg15/bfffffffdg29/5fffffdffffffffdff5g35/dg122/dffffffag17/3fffff2g34/dg23/cg24/eg",
  "10/ceg23/ag34/dffffffeg10/eg28/bfag13/ag21/2g33/9fff9g11/8g11/eg21/7fffdf7fffdfbf9g13/",
  "bf7fbfdg33/bg17/9g33/3g131/ag21/bf3g29/7fffffbg15/bg31/2g29/3g41/bg10/ebg35/bg10/effeg",
  "83/eg23/7g25/bfbfffeg39/dg11/efag37/7f5g23/bg50/d7f5fbffffffdff7g26/dfffffeffeg13/bfff",
  "ff8fff8g29/4g17/0feg33/bfffffdf9fff9g19/9fff8g27/eg17/bfffbfffffffffeg19/bfafbg151/aff",
  "fag29/6g17/2fag29/efff3g27/3fffbg49/3g33/bg389/bg54/dg162/3f7f9fbf9g19/9fff9g27/7g16/d",
  "g14/5g59/eg29/cg20/efffffeg22/dfff5fbfbg76/cffcffeg28/efbfbg11/eg23/dg44/eg104/bg15/bg",
  "101/eg53/efffffbfdfffffdg59/dg113/9fffffdfffffffff3fdg37/"]

/-- Packed bitset 6 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask6 : Nat := sunMask% [
  "g26/bffffbffdffbbfddg22/5dg13/bff7dfffffdg22/dffffffdg121/dfff5ffag20/3ff2fffff7ff5g25",
  "/dg11/dbff9fffffffcg24/6ff5fffffffdg23/93ff3f9fff1g25/d7ff7g13/dfffdffff99g20/bf1d9fff",
  "dfbfffag13/bf3fb7bf2fd3ff3ffbg18/9fff839f3fbg11/8g11/abg12/bfbf9fff2ff7ffffff9dbf9g15/",
  "7fbfddffffff7fb7g18/9fffbfbfbff3ffffffffbf9g11/bbg18/df3ff5g120/bbffffffag16/abfffba2f",
  "ffffbg21/bf7ffffb3ff7fffffffafff7bbg22/eeefffff2ff7g24/ee3ff3ffffffff7ff3g26/bffbeffff",
  "ffa3ffbfag23/aaffbefaff7fffffffeffeg23/6ffffff7g23/7ffffffeffff7ffff67fffffffeffeg23/7",
  "g25/bfbffbfffffbffbfd9g40/d9bg10/bg12/bfbfffffbffd997f55g19/bffb3fffffffd3f11g25/bbfbf",
  "fffffffd7fd59ffff9fdff3dg13/dffdfdf7f55f9ff5dfcffcg13/aafffb98ff0bfdff1g19/dfff4dffff7",
  "ffffffff9ff0fccfffdg19/eff8bffffbffdffdf9fff8g19/98ff8bfdffdg19/dffffffdffffeg11/99fff",
  "ffdffabg12/eeffef8fbfbg125/dg19/bfffbb9ffff7g24/9fff4g17/038g23/afffff8fff1fffffffffag",
  "17/3ffbbffffbffbg21/bf7ffbffffffffefffff3g14/bg14/affbbffffdg602/3fff9fbf9g13/bf7fbf9f",
  "3f17g24/bf7ff7g13/dff9g11/5g13/bdbf9g36/7dfff4fffff55g18/dfffcfffff77g19/cfffdg13/cffc",
  "fdfff5f9dfff1g25/dffd7g24/9fffffdffff3fffffffcffc5feg22/afffcbdfffb5dfffffdfffeg14/eff",
  "effeffcg25/dfffcdg13/efffdfffffffeg27/dd9bfffdeefdg26/bbffbg18/9fefb9ddffffefeffffdbf9",
  "9aafffbfcffddg12/acaf9bcfaffdg25/b7g35/efffff7g16/bg23/befffffeffffd3f5ffcffdg14/e7feg",
  "33/7ff9f9bffbfffffffa7f6bfcfffdfdfff9g56/7ff7g26/7fdg12/7ffffd5g28/dfffffff"]

/-- Packed bitset 7 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask7 : Nat := sunMask% [
  "g26/bfffffffdg29/5g17/7g29/dg135/ag23/2g34/dg23/cg24/eg10/dg23/dbg34/dg48/bfffbfffffff",
  "ffag19/bf2fdg25/9fff8f9fffbg11/9g11/eg21/ag10/dff9g17/bffdg32/bg183/bg21/be2g27/bfffff",
  "ffbg15/bg23/eeefffffag29/3g41/bg11/bg28/eafffffbg10/effeg71/7g11/eg49/bg57/dfbg23/bg13",
  "/7f7g74/d7fdffffffffdff7g29/7ffeffeg13/bfffff9cff8g25/dfff4g14/dff1feeg23/eff8g13/9fff",
  "8g19/9fff9g25/dffffffdg16/bfffffffffeg13/eeffefafbg153/9g29/9fff5g17/5fbg23/bfffffdfff",
  "dfffffffffeg17/3fffbg29/bg13/efffff3g29/afffbg607/3fff9fff9g19/9fff9g25/bg18/dg14/5g13",
  "/bdbg43/eg25/dfffcg44/cffcfdfffdg61/bg18/dffdffeg22/efffcfffffbg11/eg20/effcg29/cg57/b",
  "g57/bfffbg15/bfffaefffffeg18/bfbfeg115/efffffefffff3f7ffcg18/7g53/7f7ffffffffdg92/dg17",
  "/dg29/dfffffff"]

/-- Packed bitset 8 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask8 : Nat := sunMask% [
  "g64/5g17/7g224/dg23/dg59/9g35/dg17/dffffffffdg23/dfbfffffbg17/bfffffbg35/bg60/dffdg17/",
  "bffdg32/bg29/bg176/eg76/eeg137/eg26/6g47/7ffffffffeg52/bg57/dfbg23/bg15/7g74/dffdfffff",
  "fffdff7g26/bff7ffcffcg13/aeffff9fff0g29/4fffff7ffffffff9ff1fecg26/8g13/9fff8g19/9fff9g",
  "49/bfffffffffag13/efffef8g189/7g17/5fbg23/bfffffbfffdg31/bg83/bg611/9fff9g13/bfffff9ff",
  "f1g44/dg14/5g13/bdff9g37/dfff4g29/cfffff7g38/cffcfdfffdg67/dg18/eg22/afffefdg15/eg17/e",
  "ffeffcg29/cg26/eg35/eg56/bg19/aafffffeg20/bfeg114/bg14/7g23/eg53/7g101/dg17/dg29/dffff",
  "fff"]

/-- Packed bitset 9 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask9 : Nat := sunMask% [
  "g34/dg29/5g17/7g29/dg128/dffffffeg23/6g34/dg23/cg24/eg10/dg59/dg17/dg44/ag19/bf7fdg29/",
  "9fdg15/8g11/eg21/6fffffffff9fff9g15/7fbfdg33/bg17/9g33/7g155/7g29/7g46/eeg35/7g52/efff",
  "ffeg24/eg16/effeg83/eg23/7g25/bg59/bg23/bg11/9d7f5g23/bg50/d7fdfbffffffdff7g14/dffdfff",
  "fffffdff5ffeffeg13/bfffff9fff0g29/4g14/dff0fecg23/eff8fffffbfffffdf9fff8g19/9fff8g49/b",
  "fffffffffeg13/efffefag129/dg25/9g33/4g17/0fag23/afffffcfff1fffffffffeg17/7fffbg43/eg35",
  "/efffbg607/7fff9fff9g13/bfffbf9fff1g27/7g16/dg14/5g13/bdg40/dfff4g29/cg26/cg17/cffdfdf",
  "ff5fbg78/cffcffeg22/efffcfffffbg11/eg23/cg44/eg40/ddg62/bfddg11/dffdfaffffffdffdg13/ad",
  "ff9fcg67/eg47/efffffefffff7f5fffffdg15/7g35/7g19/7g69/7g29/7fdg17/dg29/dfffffff"]

/-- Packed bitset 10 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask10 : Nat := sunMask% [
  "g31/bffdffbffdg23/5dg16/7dfffffdg155/7g35/5g25/dg15/bfffffffdg27/dg31/dg35/dg17/dfffdf",
  "fffdg23/ddg24/bffff7bg10/bg23/bg29/bg12/bg17/dfffdg17/bfdfffffffffb7g22/bg29/bbg23/dg1",
  "51/eg39/7g37/eg137/effeg23/6g30/7g11/7ffff77fffffffeg52/bg15/dg43/bg35/bbg23/bfff3ffff",
  "fffdfff1g37/dfff59ffff9fdfffdg23/dfbff7fffffeg13/bbffff98ff0ffdff3g23/4fffff7ffffffff9",
  "ff1fccg26/8g13/9fff8g19/9fff9fffffdg43/9fffffffffabg12/efffefag149/bffffb9g33/5g17/739",
  "g23/bfffffbfffdg30/bbg34/bg29/bg17/bbffffdg606/9fff9g13/bfffbf9fff1g30/7g13/dff9g11/5g",
  "13/bdff9g36/7dfff4fffffd7g22/cg30/dg13/cffdfffffdfbffff3g60/dffff7g11/7feg22/afffcbg16",
  "/eg20/effcg29/cg26/eg29/bg35/bfffbg22/b9ddg11/dff99aafffbfdffddg16/9beffffdg109/bg14/7",
  "g60/9g16/7bg11/9g88/dg12/7ffffd5g28/dfffffff"]

/-- Packed bitset 11 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask11 : Nat := sunMask% [
  "ffffff9dff7g13/bg11/bg27/7fdfffffffff7ffdff7g13/dfff7fbg11/9dg36/6f2ffeffbfffffffff7fa",
  "fffffffffefefffffbffffffffeeg11/7f7g26/dffffffef6g15/7fbfffeffffeg11/e6f2g14/dffffffff",
  "3ffdffbffffffffc6f6fffff7fff7g10/cefafffffffbceg23/eg29/effffdffffffeffffdeg10/defffbf",
  "ffffbeefffffffffbceg13/efffffffcf7fffffffffef6fbfafffbfffffffff6fefffffffff6fff9fffbfa",
  "fefbfff6fafffffffffefef9f7fffaf6g11/7fffdf7fffdg11/9f7fffbfffbg11/bfffffffff7fbfbg17/b",
  "fffbfff7fbfffffffff7fffff7fbfff7fffffffffbf7fbg11/7fffffffdfffffbfffbfbfff3fbdffbfffff",
  "ffdfff3g11/7fffffffbfff3fffff3g11/7fdg17/9dff7f9fffff9fefefffffff9g11/bf7f2fbfffbg11/2",
  "fffffffff7f7fffffbfbfffafffffbg19/bfeg11/6f2fbg17/afffffff7fffef6fffag11/ee6fffbg24/ee",
  "g22/eg10/aeefffffff7ffeff6g65/6g17/6fffff7ffeg14/7fff7f7fbfff7fffffffbf7fffbfffffeg23/",
  "bfffffffefefffffffffefffffef6fffffffff7fffbfffffbg15/efbf7f7g13/bf7fffbfffbg11/bg11/bf",
  "bg15/bfffffffff7f7g11/7fffffffff7g16/dfffffeff7g13/bfffffafff3fafffbg13/bfffffffff7fff",
  "ffffbfff3fffff3g13/bg18/cff3fffffffdg11/bg11/bfffag13/dfefefbfffffffefefdfffffbfefafff",
  "eg11/efefdg17/bfefag139/cg11/af6f2fbfffbg13/bfffffff6f6g17/2g13/bfffbg13/8f6f2g19/9fff",
  "ffff7fffbf7f7fbg11/df7g21/bfffffff7g11/7f7fffffffbg11/bfff7g123/7g59/7g11/eg17/eg11/6g",
  "17/7fffffeg17/7fffffeg17/efbg27/efbfffffffff6fffff7fbfff6g11/6fbffffffffdg10/9fffffbg1",
  "2/dg28/bdg11/dg160/bf7f7g15/7fffffffffbfff3ffdffbfffffffdf7f7fffffffff7f7g14/dffbg11/7",
  "f9fff7g19/dfff7fdcff6fffffffdfffffbfffbfbfff2fbg27/efffffffbfffbg14/effffbfff3g13/9dff",
  "2fbfffffffffefffffffag17/eeg16/bg15/bffffffffcffeffffffffdffffbfffbffeg10/adffafffff7f",
  "dfff6fffffffcf7g13/efeeg10/cf7f6g23/6ffeff6fffffffff7fffffff7g13/ceg44/bfffffffffefbff",
  "fffffffeg11/efffffef7g11/7g21/eg10/eg24/ef6g14/eefefffffffffeg37/3g14/eefff9fffff9fffe",
  "fffffff8g11/efefffag11/cfefefbfffffffefefffffffffefefffeg45/bg17/bfffffbfffffbfffbffff",
  "fffdfffbg13/ddffffbg27/bfbg17/"]

/-- Packed bitset 12 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask12 : Nat := sunMask% [
  "g79/dg35/dg83/eg48/eg23/eg34/dg11/dg47/deg23/eg34/dffffffeg40/dg14/efffffffcg13/eg29/e",
  "fffffffbfffffffffefag11/efffffffefeg15/dg17/dfffffffffbg23/bg29/bg71/bg17/bg29/bg45/ef",
  "efffffffdg51/bg11/bg21/eg13/ag80/eeg49/eg65/eg17/eg87/efeg15/efeg35/eg29/bg23/bg101/bg",
  "47/bg35/bfffffffdg27/ag13/dg13/efffdg13/eg13/eg23/ag139/eg15/ag29/eg17/ag31/efffag19/d",
  "g459/bffffffffdg10/dg60/dg194/bg92/dffeg17/bfffffag29/eg49/ddffag19/eg60/cg34/edffbg11",
  "/eg65/effeg92/bg129/eg57/dfffffdg11/eg13/eg15/dg31/eg87/dg17/dg53/"]

/-- Packed bitset 13 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask13 : Nat := sunMask% [
  "g64/7g14/dff7g32/dg83/eg41/dffffffeg17/7fffffeg16/eeg16/dg11/dg11/c7g11/7g10/deg10/eeg",
  "23/eg29/effffdffffffeg16/dg22/bceg13/efffffffef7g11/6g17/efefffffffff6fff9fffbffffffff",
  "f7fag11/efffffffaf7g11/7fffdf7fffdg11/9f7fffbfffbg23/bg29/bg21/7g11/7g269/7g23/eg28/eg",
  "47/effeg65/eg17/eg23/7g19/bfffffbfffffeg31/efefffffffffefffffffefffffffff7fffffffffbg1",
  "7/bf7f7g13/bf7fffbfffbg23/bg27/7f7g11/7fffffffff7g22/eg16/bfffffafff3g29/7g17/3g32/eff",
  "bfffffffdg11/bg11/bfffag13/dfefefffffffffefffdfffffffefeg17/eg19/bfefbg151/afffag29/6g",
  "17/2g31/afff3g19/9fffffff7fffbfff7g45/7g11/7f7fffffffbg11/bfff7g243/7g23/7g65/7g11/7g1",
  "1/7fbffffffffdg10/bg48/dg11/dg162/7f7g29/3g27/7g16/dg14/7g43/dg15/6g29/eg26/eg22/ddff7",
  "fbg17/eg51/bffffffffcffeg31/edffbfffff7fffffeg23/eg17/eg23/effeg12/7g22/eg56/bg29/7g11",
  "/7g75/eg11/eg52/eefff9fffff9fffefffffff8g11/eg17/cfffeg23/eg73/bg17/dg17/ddg52/"]

/-- Packed bitset 14 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask14 : Nat := sunMask% [
  "g157/eg41/eg48/eg19/bfffeg43/bffdffbg32/dffafffffffffeg23/eg41/efffffeg34/dg36/efffeg2",
  "5/eg13/bfffefafffffffffefefffffffefeg15/dg17/dfffffffffbg23/bg23/bfffffbg55/dfffffffff",
  "bfffffbfffffbfffffffdfffbg23/bfffffbg31/ddg44/bg41/bg21/eg13/ag19/eg17/eg42/eeg115/eg1",
  "7/eg89/eg17/eg35/eg29/bg11/bg11/bg101/bfefffbg35/bfffffbg35/bfffffffdg27/bg27/efefffff",
  "ffffefefffeg11/efeg23/ag153/efbg27/efeg17/ag17/bg13/efffeg19/dg29/dg265/eg53/eg23/eg19",
  "/bg27/eg19/bg17/bffffffffdg29/dg41/dg194/bffdffbg38/dffbg37/dfffffddg20/bg47/bg23/bg13",
  "/ddffag37/eg63/bg13/efffbfffffffdg11/cg18/eg10/dg27/effeffeg77/bg11/bg21/efffffeg71/eg",
  "87/dfffffdg29/eg11/dg13/eg17/eg79/bfffffffdg51/bg19/"]

/-- Packed bitset 15 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask15 : Nat := sunMask% [
  "g114/ddg38/bffeffbg11/bg26/eg48/eg23/eg17/7g28/dg12/eg11/7g10/dg11/eeg23/eg41/effffdeg",
  "11/eg22/cg36/eg17/7g11/6fffffffffefefbfff6fafffffffffefefffffffef7g15/dfffffdg11/dffff",
  "fffffbg11/bg11/bg23/bfffffbg35/bg19/dfffffffffbfffff3fffffbfffffffdfff7g23/bfffff3g11/",
  "7g19/ddff7g35/3fffffbg11/3fffffffff7g13/afffffbg35/3g51/7g28/eeg34/eg11/eg68/eg17/6g87",
  "/efeg15/eg41/7g17/7fffffffbg11/bg11/bg27/7g13/7fffffffff7g45/efff3fffffbg35/bfffff3g32",
  "/effbfffffffdg27/bg27/efefffffffffefafffeg11/efeg163/dg11/efef3fffffbg21/6feg17/2g31/c",
  "fff7g19/dg15/7g13/df7g311/7fffffeg23/eg19/bg27/eg11/eg11/7g13/bffffffffdg29/dg41/dg162",
  "/7g31/bffdffbfffffffff7g11/7g16/dffbg43/dcg10/dfffffffffbfffff3g41/bg37/ddff3g115/efff",
  "bfffffffdg30/eg10/dg27/effeff6g89/bg21/efffffef7g11/7g59/7g80/effffdfffffdg11/eg11/eg1",
  "7/dg111/bfffffffdg71/"]

/-- Packed bitset 16 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask16 : Nat := sunMask% [
  "g18/9ffffd9ffff5ffffdfffffdg17/55ffff55dfff75fffff7ffff55ffffdg19/9ffffd9fffddg10/93g1",
  "0/83fffffffeef8ffeffafffffffffefabfeff8fff6fcffffff7fffffffe6ff7feffcfff7ff7g13/eeg10/",
  "dfff9ffeffbg11/9fd7ffdfeeffffefffdfffffffeeffffefffdfffff9fdfffdfffffffdfff9fcfffbfc6f",
  "fdg19/deffdffffffbfff9bg46/9dfffffffdfffdbffffffdff9dfdffdbffffdg19/bdff9dg10/03ffffff",
  "af7fb39f7fb7efff5fffff13ffffffffefafffff17ff6f13ff7f7faf6fafff6f03afff4fffef47g12/9fff",
  "9f8f6fffdf7ff59fff93ffffff9f7fb19f7fb1dfffffffffb3ffffffdfff9dbfffd5ffffbfffffffbfffbb",
  "ff7f9fffffffff7ff7g16/dfdf7f97g247/efff3ffffffef7ff3ff7ff3fffffffefff3ffffffefeffbfeff",
  "f7g11/7effffbfeeffbfeffffff7ff7g14/effbefeff7ffff7ffeffeg20/eff6g20/efff7fffff7g11/7ff",
  "ff67ffff77ffff6g23/77ffffffdfffdfffffff9fffc39ffffb8fffcfffffc3ffffff8fefcfafffc7ffefe",
  "bdfffffff6ff7ff6fe38fffc3ff7ff7g12/8feffbff6fff9d7g15/9f7ff99dfff1fffffffdfff1ffffff9f",
  "fff9fffff5ff7ff1fdg11/d7ff59ffffbfd7ff5g13/dg12/7f5dfeef7fffffffcffffffd7ff98eef1fffff",
  "bg13/aeff3fff6f1dff7f7fbfefbbfdef1fccff5g20/cef99feefffffffdbbfffdbffffff8fffabffffff8",
  "fff8fffffcg17/cfffefffffffffafefafffeffb9fffdfffefeg13/cfefefafefbg121/bf7g15/dfff9f9f",
  "ffbf8fefffffff0fffffffafefffafff8fff6f4g17/0f8fff4fffefcg13/afefff8f6f1fbfffffffeffbff",
  "ffff9f7ff9ff7ff9bfff7fffff7bffffff9fffe9ffff6fffffebffffffbf6fefffeffdffffffff7f7dg14/",
  "efef9fef7dg360/bffffbfdfffbg12/dfffffdffffffdfff3ffffffbfffffbffff7fffff7fdfff7fffff7f",
  "dfffffdg22/9ffffbg128/7f77dfff1g11/95ff7fb5dfff1ffdff9dffffffdffffdffff17ff7ff5g13/dff",
  "9dddff77ff7f5dg12/ddff9dg24/dfffe59fffb19fff0ffefff9g13/eff0fffff8fffffffbfffbfffffff9",
  "cffc3fcfffdg12/bcff9f9dff1f9d7ff9ffffafffffffcfffcfffffffeeffcg13/8eff89feff8fff7fffdf",
  "7fffffffabfc7fcdaeffeg19/8cff8bcd7f9dff7f7ffeff6g19/eeffcffeff6fffffffefffeffeff5g17/e",
  "ffe7f4fcfff4ffe7feg13/dfffdfffffffddg16/efffbg14/cfff9ffffffcfffb9efffbfffff99ddfffdef",
  "effffdef99affffbfdfffdg12/8cef99cceffdfffffffeg29/eg12/effffeffffffeg47/effffeefff9f7f",
  "539fff43ffffff8f7fe19f7ff5cfff4fffff63ffffff8fffc9ffffc5ff7f41df7f75g10/738ffff3ff7f47",
  "g24/bfff7fbffff3ffffffff7fd5ffffffbfffffffffbbffffffdfffdbfffffdff7f5fdd7f7fbfffb3ffff",
  "d5ffff5g20/dffddffffff"]

/-- Packed bitset 17 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask17 : Nat := sunMask% [
  "g40/dg23/5g17/5g35/dg11/bg21/efefffffbg11/afffffffffefeg14/eg41/dffffffeg23/eg16/eeg16",
  "/dg11/dfffffcfffffcg24/eg70/dg17/dg44/8g19/efffffffff9fffffffffefefffffffff6fffffffffb",
  "fffffff7f8g11/cg21/7fffffffff9fff9g15/7fbfdfffffffffbg11/9g11/bg17/9g33/7g269/7g23/eg2",
  "8/eg47/effeg83/eg23/7g25/bfffffefffffffffdfffffffefefefffffffffefefffffffffefffffffefb",
  "g35/9f7g76/d7fffbffffffdg32/5ffeg22/8fff3fffffbg23/5fffffffbffffffdff1ffcg38/dfffffdg1",
  "9/8fffafffffdg21/efffffffffafefffffffffbfffffffffeg19/afefbg151/8feg15/efeg11/ef4g17/0",
  "fbg29/8fff1fffffffffeg17/7fffbfff7g37/bfeg19/7g19/bfef7g603/7g27/dfff3ffdff9g21/7g16/d",
  "fffffdffffffff5g55/dfff6g29/cg26/cg22/dfff5fbf7g45/eeffafffffffff7g16/c7fcffeg28/ef7fb",
  "g11/eg23/eg13/efffeg26/eg40/ddg35/dg10/cfffbg11/bfddg11/dffdfbffffffdg22/cg55/eg11/eg5",
  "3/efffffffdfffffdg41/eg97/bfffffffffbfffffffdg15/dfdfffffbfffffffffdg37/"]

/-- Packed bitset 18 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask18 : Nat := sunMask% [
  "g24/bffff7ffffdfffffdg23/55g16/57g30/bg15/bg23/efffffbg11/efffffffff7feg14/efffffeg23/",
  "eg11/dfffdg35/dffffffffeg28/dfffbfffffffdg27/dg85/dffffffffdg23/ddg24/bf7ff7g11/3fffff",
  "fffeg14/3ffffffbfffffff7ff3g24/bfffffff6fffffffff9fff9g15/7fbg11/bfffffffdfff9g11/bg17",
  "/bg33/7f97g394/6g30/7g11/7ffff67g10/eg23/7g11/dg13/bffffbffffdfffffdbffffffbfffdg30/bb",
  "g35/9d7g26/3fffffffdfff1ffffffbg30/d7ff79ffffbfdfffdg28/5g29/1fffffbg23/dfffffffbfffff",
  "fdff1fccg23/eff9g11/dfbfffdg23/cfffffdg31/ag11/9fffffffffeg13/efffefag125/bg23/bfffbg2",
  "1/eg11/ef4g17/af8g23/afefffafff1g27/7ffbffff7fffff7g23/ebffffffbfeg19/7g15/efffbfef7dg",
  "605/7ffffdg15/7fffffff5ffdffdg21/7ff7g13/dffdg11/5g17/dg36/7ffff4ffffffdg22/cg26/dfffd",
  "g13/cffdfffff5f9f7ff9g28/dg13/9effafffffffff7g14/bfc7fcffeg22/afffcbef7fbg35/cg17/eg26",
  "/eg11/effeg17/dfffffffddg35/dfff9ffffffdfffbg11/b9ffffffefeffffdff9beffffbfdfffdg12/ad",
  "ef9beffffdg50/eg11/eg47/efffffefffff7f5fffffdg15/7g25/efffffffff7ff9g16/7bfffffbg30/bg",
  "39/bbg10/dfffffffff7fdfffffffbffff3ffffd7g28/dfffffff"]

/-- Packed bitset 19 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask19 : Nat := sunMask% [
  "g59/5fffff7g11/7g36/9ffffdg34/bffeffbg11/bfffffbfff6g16/eeg44/bffeffbg11/9g13/efffdg17",
  "/dfffff9g13/dfffbffffffff7g22/deffdffffffbffffbg46/bg20/dffbg31/bdffbdg24/bfffbg11/bg1",
  "7/bfff7fffffffffafefafff6fag11/eg21/7fffdf7ffd9ffffbffffff9f7ff9bfffbbdfffffffffbbg10/",
  "bdbffffdffffbfffffffbfffbbff7fbfffffffff7g278/3g11/bfffff3g11/bg11/bfffff7g19/eeg33/ef",
  "eff7ffff7ffeg57/7g11/7g16/6g23/7g19/bffff7bffffbafffeg13/bfffffbffff7ffefebg11/7ffeffb",
  "ffffffff7g23/6fff9f7g15/9f7ff9bffff3g11/9g11/9fffff5ff7ff1g13/d7ff7ffffffff7g31/7g24/b",
  "8fff3fffffbg13/bfff3g13/bfffbbffff3g32/eg15/bffffff8ffffbffffffcfffeg27/efffffffffafef",
  "afffeg13/eg19/eg143/dfffffbfffbf8fffffffffbg21/6feg17/2g31/8f7f7fbg17/9g11/bfff7g13/9f",
  "ffffffff7g13/bfefffffeg33/9fef7g398/dfffbffffffbg10/7fffff7g11/7fdg164/77g17/7ffffffdf",
  "ff7ffdg10/dfffffffff7fff7ff7g13/dg12/7f7g43/dffff7bfffb39fff2g23/3g13/bfffbg37/9dff3fb",
  "f7ff9g52/bfff7g17/7feg31/ef7fbdffff7g29/effeg20/7g17/effeff6fffffffff7g68/dg10/bdffffb",
  "fffffbfffffffffefffffefbg33/eg40/eg24/eg52/eefffbfffffdg11/affffbffffffcg10/bffffff9ff",
  "ff9fffffdffffe9g60/bffffbg11/dffffffbfffffffffbbffffffdffffbg22/bbg42/"]

/-- Packed bitset 20 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask20 : Nat := sunMask% [
  "g65/dg48/bg36/effaffeffeg11/bffeffafffefeg14/eeg29/eg14/bg25/efffffefffdg13/efffffffff",
  "9g13/dfffbfcfffffdg107/dfffffdg29/dfffdg24/9fffbg29/bg13/afefffffefafffffefffffeg17/bg",
  "396/bfffffffefffbg30/effffbffeffbg26/effbefeg34/effeg20/eg26/eg11/eg31/dg17/9g23/9ffff",
  "fbg29/dg35/9dg23/dfffbfffffffdfff9ffffff9g16/9g18/dffffffdfffdg13/dg35/dfffbfeffbg19/a",
  "effffffefbg14/defbg26/defbbfeeg267/dfffbg33/efeg17/afdfffeg21/efffafefbg59/efffffeffff",
  "fffbfeg35/efffbfeg640/dfffdg23/dg29/dg48/9fffb9ffffbffeg17/effafffffafffffffbg12/effef",
  "fdfffdg13/dffbfbfffbf9ffff9g28/eg42/bffffeg25/efffbbefffbg32/effeffeffeg14/eg28/dfffef",
  "feffeg25/ddg35/cfff9ffffffdfffbfefffbffffffdffffffffeffffdefbbfffffffdfffdg12/edeffbed",
  "g41/eg17/effffffeg47/effffeeg37/effffffbg16/effffff9g17/bg10/eg25/bg40/bffffffdg28/bg4",
  "2/"]

/-- Packed bitset 21 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask21 : Nat := sunMask% [
  "9bfdf9g18/13f11113f319f3f591ffffffbbfbbfffffff73f11153f5317bf7f31ff111d7ff57fbff9f9bf9",
  "9fffffff1bf1f333ff7319ff5111ff9g13/11ff1f11ff1131ff3g13/33ff3331ff1911ffb533fff39fff11",
  "51ff13f1ff99d9ff9ffffffff9ff13b9ffd9f0f848f1ff1g20/0f2f8f0ff08fffffff8f98ff2f23ef0f008",
  "f0f42g10/098f0ff0af0ff0afcf88ffffffff8f40af1ff59ffffff75f55g13/64f44564f65476ff66fffff",
  "fecfccfeffeeeffffff7cf46467f6f66ff4f464ff46f4ffc4effeefffffff6cf446f4ff4422fe6211ff1g1",
  "3/02f50100f65011f511fffffff8fc8f22f62331f5133ff62a23f6f38ff40000ff02f0ff0088fc8fffffff",
  "0cf50f20g10/19f31g13/00f22f00f25058f624ffffffcffccf26f2f2a4f00f10f460fff6f28fff884fff4",
  "ff2ff2288f88fffffff4cf44f20ff50g120/ccfcfc5ff5g14/76f6f7f4f6f4dffcfcffffffccfcfff6f6ff",
  "64f5f4d4f4f5ffffffeffcfc44fff6f5ffffeefeffffffff4efff6g126/23fa6333f33g13/a2f2272aff33",
  "77f66fffffffaafaaf22f22323fa23baffab23f6f32ff223f2ff63f2ff2baafaafffffff2ef23f33ff63fb",
  "f9dff9fd9g14/9ff9ff9fb9ff9fd9ffffffff9f99ffbfbfff9f99ff9fdbg10/9dff9ff9ff9ffbffbfbbg14",
  "/dffdf00f8fff1f1g14/10f4f100f2f0f4f6f0ffffff98f8fff2f2f2a8f8f89afcffffffff5ff6f410fff2",
  "f4fff4g18/20fff0ffffff1ff11g13/10f80100f61010f400ffffffa8f88f2af22264f44454f66623fff20",
  "ff20f44ff46g18/0cff0230ff40ffffff1fff1g13/0ffff10ff2105ff401ffffff8ff88f2ff26f2ff0f03f",
  "f5f52ffef2ffffff0fff2affff008ff89fffffff4ff4662fff40g25/0f841f0f210f6f666fffffffef98ff",
  "2f222f0f000f0f420fffffffff000f2ff22ffff2ff8f88ffffffffcf003f0ff4001ffff11f53g13/01f401",
  "0ff6f19dfef8ffffff89fc8ffff66623f44111f420ffffff4ff48001ff02f9ff00edfccfffffff09f4fb21",
  "ff42ffffff9df99g13/80ff4922f23a11f51g13/22f2aa20f008fff62a2ff6faffffff00ff4ff1ff1988f8",
  "8fffffff0ef4fa30ff4c09f8c059f19g13/09f21109f21219f400ffffffcfff8f2bf23229f08f19ff306ff",
  "6f60ff0001fff0ffdff4489fc8fffffff09f00239ff7133fa6g19/a2f223ffffff3ffff2ffffffaafaefbb",
  "fbbb33f33732f6222ff6f26ff22266ff66ffff22aafeafffffff2afffb33ff7399fff9bbfbbg13/9df99db",
  "ffb9999ffd9fffffffdffdfbbfbbbf9f99999fdb9fffffffffddd9bff9bfbfffb99f99fffffff99f99bb9f",
  "fd9g121/9fdg21/1f751f1f751f1fff1fffffffbfffffbfffbf1f551fffffff3f7f3fff755f1ff5ff1ff51",
  "f9fddffffffffdf553f1ff5100f8f41g17/22ff0500ff1f10f604ffffffccfccff2f22620f1f410f424fff",
  "fff0ff614g10/4488f88fffffff08f00620ffff54ff6455f55g13/55f5555cf65474f644ffffffdffddf76",
  "fe6674f44f54f466f7f7fe5fff4476ff66f5fff4dcfcfffffffffcf44f7fff4f04f8f0g24/00f250g12/88",
  "f8afffffff20f84010ff60fbfefa5ffc4402ff26f8fff888f98fffffff0af102a9ffcf62f84ffff13g13/4",
  "8f00140f618f0f400ffffffeafaafeafeaa62f00052f42063f6f34ff00f6fff22f0ff00eafbafffffff48f",
  "00affffff90f85fd1f51g13/91f111ffffff90f410ffffffc9ffbfa2f232a0f01094f430a7f6fa8ff010a2",
  "ff32f0ff1188f8ffffffff88f012e0ff5012f8f613f1g14/02f9f38afaff1af4f2ffffff8ffcff22f2f622",
  "f0f292f4f26ffef68ffffa02fff2fafff2fag11/af0ff22fff2fff84fffff1g16/001fff210fff420fffff",
  "ffff88ffff2a2fff220fff531fff6f2fff400ffff02ffff88fff88g17/d033fb7g19/d6ff4532f211bafea",
  "bffffff9ff8cf32f6f376f00312f42133fff39ff401f6ff47faffa99af8fffffffffaf00bfaff41"]

/-- Packed bitset 22 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask22 : Nat := sunMask% [
  "9bf9f9g18/13f11113f311f3f511ffffffbbfbbfffffff33f11113f53133f7f31ff11157ff57fbff9f9bf9",
  "9fffffff1bf1f333ff7311ff5111ff1g13/11ff1f11ff1111ff1g13/33ff3331ff1111ff3133fff31fff11",
  "11ff13f1ff1199ff9ffffffff9ff13b9ffd9f0f848f1ff1g20/0f2f8f0ff08fffffff8f98ff2f23af0f008",
  "f0f42g10/018f0ff0af0ff0af8f88ffffffff8f00af1ff59ffffff75f55g13/64f44564f65476ff66fffff",
  "fecfccfeffeeeffffff74f46467f6f66ff4f464ff46f4ff44effeefffffff6cf446f4ff4422fe6211ff1g1",
  "3/00f50100f61011f511fffffff8fc8f22f62331f5133ff62223f6f30ff40000ff02f0ff0088fc8fffffff",
  "08f50f20g10/11f11g13/00f00f00f21010f420ffffffcffccf22f2f220f00f10f420fff6f28fff884fff4",
  "ff2ff2288f88fffffff4cf44f20ff50g120/ccfcfc5ff5g14/76f6f7f4f6f4dffcfcffffffccfcfff6f6ff",
  "64f5f454f4f5ffffffcffcfc44fff6f5ffffeefeffffffff4cfff6g126/23fa6333f33g13/22f22322ff33",
  "77f66fffffffaafaaf22f22323f223baffab23f6f32ff223f2ff23f2ff23aafaafffffff2af23f33ff63f9",
  "f9dff9f99g14/9ff9ff9fb9ff9fd9ffffffff9f99ffbfbfff9f99ff9fdbg10/99ff9ff9ff9ffbffbfbbg14",
  "/dffdf00f8fff1f1g14/10f0f100f2f0f0f4f0ffffff98f8fff2f2f2a8f8f898fcffffffff5ff4f410fff2",
  "f4fff4g18/20fff0ffffff1ff11g13/10f00100f21010f400ffffff88f88f22f22264f44454f46623fff20",
  "ff00f44ff46g18/08ff0230ff40ffffff1fff1g13/0ffff10ff2101ff401ffffff8ff88f2ff22f2ff0f01f",
  "f5f12ff6f2ffffff0fff22ffff008ff89fffffff4ff4662fff40g25/0f001f0f210f6f666fffffff8f98ff",
  "2f222f0f000f0f420fffffffff000f2ff22ffff2ff8f88ffffffff8f003f0ff4001ffff11f51g13/01f401",
  "0ff6f199fcf8ffffff89fc8ff7f66621f40111f420ffffff0ff40001ff02f1ff00cdfccfffffff09f4f321",
  "ff42ffffff99f99g13/00ff0922f23a11f51g13/22f22a20f008fff62a2ff6faffffff00ff0ff1ff1988f8",
  "8fffffff08f0fa30ff4809f84019f11g13/09f01109f21219f400ffffff8fff8f2bf23229f00f19ff306ff",
  "6f60ff0001fff0ffdff4489f88fffffff09f00239ff7133fa6g19/22f223ffffff3ffff2ffffffaafaafbb",
  "fbbb33f33332f6222ff6f22ff22266ff66ffff22aafaafffffff2afff333ff7399fff9bbfbbg13/99f9999",
  "ffb9999ff99fffffffdfddfbbfbbbb9f99999fdb9ffffffdffddd99ff9bfbfffb99f99fffffff99f99bb9f",
  "fd9g121/9fdg21/1f551f1f751f1fff1fffffffbfffffbfffbf1f551fffffff3f7f3fff551f1ff5ff1ff51",
  "f9fddffffffff9f553f1ff5100f8f41g17/00ff0500ff1f10f404ffffffccfccff2f22620f1f410f424fff",
  "fff0ff014g10/0488f88fffffff08f00620ffff54ff4455f55g13/55f55554f65454f444ffffffddfddf76",
  "f66674f44f54f46677f7f65fff4476ff66f5fff4dcfcfffffffffcf44f7fff4f00f8f0g24/00f210g12/88",
  "f8afffffff20f00010ff20fbfefa5ff44400ff22f8fff888f98fffffff08f102a9ffcf40f84ffff11g13/4",
  "0f00140f210f0f400ffffffeafaafeafaaa60f00050f42063f6f34ff00f6fff22f0ff00eafbafffffff48f",
  "002ffffff90f85f91f11g13/91f111ffffff90f410ffffff89ffbfa2f232a0f01090f430a3f6f28ff010a2",
  "ff32f0ff1188f8ffffffff88f012a0ff5012f8f213f1g14/02f1f38afaff12f4f2ffffff8ff8ff22f2f222",
  "f0f212f4f26ff6f68ffffa02fff2f2fff2fag11/af0ff22fff2fff84fffff1g16/001fff210fff420fffff",
  "ffff88ffff222fff020fff531fff6f2fff000ffff02ffff88fff88g17/5033fb7g19/56ff4512f211bafea",
  "bffffff9ff88f32f2f332f00312f42133fff31ff001f6ff47faffa99af8fffffffffaf003f2ff41"]

/-- Packed bitset 23 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask23 : Nat := sunMask% [
  "g25/7ffb3f3fffbffffd5g19/7ff31ffffb1fbffffffff75g10/9g30/7g25/7fff7g25/7g63/bg35/dg41/",
  "9g11/bg23/dg30/77fff7fffff7g24/7dff757g12/dfffff7ffd5g22/dd3ffff3bg17/3ffff33ffff3ffff",
  "f7g12/2fffffbffffb3fffffbg22/3g12/bfffffag11/ddffdg14/3ffbfd1fff1fffff7g12/3ffff7bfff9",
  "f31fff1g19/7ffbbg22/ddg151/6g35/7fff7g19/7g16/eeg154/e6ffe77eg22/efffff77ff67ffffff6ff",
  "ff7ffff77fffffffeg38/dg71/dg37/7g24/efff7g11/7g24/dg16/7ddfffffcfff7g34/dg13/beffff1ff",
  "fffffff4g13/2fffaff4ff4f77ff7f7fffffffff1fccg22/afff8g13/bfffbg19/9ffff9ffffddg29/dbg1",
  "1/9fffffffff99g18/bg125/3fffffbg17/3ffff33ffff7g23/73fff53g17/bbffffbg18/bffffbbfffdg2",
  "5/afffeb3ffffbffff7g17/af3fffabffffffaffffbg16/3bg17/bbffffdg24/7fffff7ffff7ffff67g12/",
  "7fff777fffef7fff7f6ffff7ffff77g10/67g12/eg497/9g17/37ffbf15g26/373ffff7g16/9dg10/5dg12",
  "/bfffbg32/7fff75ffffdffff47g16/67feffcf77ff77g23/5g13/effcfffffdf77g28/74fff5g24/34ff6",
  "1f5ff71fffffbffff77feg35/bg26/effeffffffffddg19/effedfffffffbg17/effeg14/affdg128/3fff",
  "7g18/6ffff7bbg22/2fffff37fff3b7fff36ffff7g17/3g13/bffffafffffffff7g23/eg29/effffff9fff",
  "f79fffffbffff5bg37/7g29/7fff1ffffeg23/8ff7ffbff7fff3ffff91fefffffeffa9g16/9bffffff"]

/-- Packed bitset 24 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask24 : Nat := sunMask% [
  "g25/7g15/dg22/7dfffffffbffffffff7dg197/dg77/dg30/7ffff7g30/7dfff77g12/dfffffffffdg23/d",
  "3fffffbg17/3ffff73ffff7fffff7g24/3fffffbg41/ag12/dg17/3ffbff1fff7fffff7g22/bff3fff7g19",
  "/7ffbg24/dg151/6g35/7fff7g19/7g17/eg160/7g34/7ffffff6ffff7ffff7g157/7g24/efff7g61/dg52",
  "/beffffbfffffffff7g23/7f7fff7f7fffffffff7ffcg26/ag13/bfffbg19/bg53/bfffffffffbg19/bg14",
  "9/bfffff7ffff7g28/7g19/bg23/bfffffbg35/3g41/ag41/bffffdg606/bg17/37ffbf37g33/7g16/bg11",
  "/7g13/bfffbg32/7fff7g10/7g23/eff7ff77g23/dg13/effeg37/74fff7g31/7fff7g11/7feg62/effeg6",
  "2/eg14/eg154/6g42/7ffffeg36/bg14/7g23/eg36/dg16/7g38/7g29/7fff7g47/5g36/"]

/-- Packed bitset 25 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask25 : Nat := sunMask% [
  "g25/7ffbbg11/dg23/9ffffbbg10/7dg10/bg150/bg35/dg41/bg11/bg55/7fff7g30/7dff757g12/dffff",
  "fffffdg23/d3ffff7g18/3g10/7fffff7g24/bfffffbg41/ag12/dg17/3ffbff1fff3fffff7g25/1fff1g1",
  "9/7ffbbg23/dg151/6g35/7fff7g19/7g17/eg154/e6ffe7g30/77fff7ffffff6g167/7g24/efff7g61/df",
  "ff7g48/bg15/6g20/5ffff77ff7g11/7ffdg26/eg247/3g23/3ffff3fffff7g24/3ffff3g18/bffffbg18/",
  "bfffffbg29/ag35/3g11/ag41/bffffdg606/bg17/37ffbff7g28/3ffff7g16/bdg10/7dg16/bg32/7fff7",
  "g10/6g20/efffff7ff7g24/5g13/effefffffff77g29/4fff7g25/4fff1f5fff1g10/77g37/bg29/eg29/e",
  "fffdfffffffbg35/ag135/7g18/6ffff7g36/b7fff3eg22/3g13/bffffbfffffffff7g60/bfffffbg10/7b",
  "g37/7g29/7g51/dfeg34/"]

/-- Packed bitset 26 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask26 : Nat := sunMask% [
  "g25/7fff3f3fffbffffdg23/71fffff5fbffffffff75g41/7g25/7fff7g89/bg35/dg41/9g35/dg35/7fff",
  "ff7g25/dfff5g13/dffffffffdg23/ddg24/bffff7fffff3fffff7g24/bfffffbg22/bg12/bfffffag12/d",
  "ffdg14/3ffbff1fff3g28/bff7fff7g19/7ffbbg22/ddg425/7ffffffeffff7ffff7g47/dg71/dg66/7g11",
  "/7g41/7fffffffdg38/dg13/beg14/5g23/4ff7ff7g11/1fecg26/8g271/bffffbfffff7g28/5g18/bbg23",
  "/bfffffbfffdg25/bffffbfffffbg29/bffffffbffffbg17/bg17/bbffffdg606/bg17/bfffbff7g33/7g1",
  "6/9g11/5g13/bfffbg32/7fff7g10/d7g22/cff7ff7g24/dg13/effdfffffdff7g29/4fff7g31/7fff1fff",
  "ffbfffff7feg62/effeg32/eg29/eg14/eg131/3g65/7g41/bg14/7g23/eg36/9ffff79fffffbffff7bg37",
  "/7g29/7fff3g28/dffffffff7fff3ffffd5g10/b9g16/dfffffff"]

/-- Packed bitset 27 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask27 : Nat := sunMask% [
  "g25/7ffb3g31/7ffb1ffffb1g10/75g10/bg86/7g63/bg35/dg41/9g11/bg55/7fff7g30/7dfff57g12/dg",
  "33/dffffffbg17/3ffff7fffff7fffff7g12/2g11/3fffffbg22/7g18/ag12/dg17/3ffbff5fff5g18/7ff",
  "ff7ffffbf75fff5g19/7ffbbg23/dg384/e6ffeffeg29/7ffe7ffffff6fffffffff7g182/efff7g11/7g41",
  "/7fdfffffdfff7g48/beg14/6g13/2fffeff5ffff77ff7g11/7fecg22/afffeg247/bfffffbg22/3fffff7",
  "g23/7g24/bg23/bfffffbg29/ag15/7g17/afffffafffffffag21/3g19/bg611/bg17/37ffbff7g26/37ff",
  "fff7g16/bdg10/7dg16/bg32/7fff7fffffdffffeg17/67ffffeg30/5g24/77g29/6fff5g25/5ffeff7ff7",
  "1g10/77g37/bg29/eg77/ag131/7fff7g23/7fbg29/7fffff7fff3g23/3g13/bg14/7g23/eg29/effffff9",
  "ffff7bg10/7bg37/7g29/7fff1g31/7g15/1g10/b9g16/bbffffff"]

/-- Packed bitset 28 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask28 : Nat := sunMask% [
  "fffffbg19/7f733g11/5g18/7fffb1ffff317ff7fffff775g10/bg32/dg16/77g35/7ffff75g27/dg23/df",
  "ffb7bg34/6dg15/37fffffedffff6g10/7f9g10/6bg17/bg30/77f777f7fff7g13/dg16/7dff757ff7ff7f",
  "fff5fdfffff7fff5g23/d7ffff77g17/2g10/6fff7f5g12/2ff7ffffffffbffffe6ff7fffff7f5g11/dg18",
  "/ag11/7fff7g14/2ff3ff3fff2g18/6ffbf3efffaf32ff62g19/7ff2ag12/eeffffaffffeg126/7g24/7ff",
  "feg24/effffef7fff7g19/7g17/efffeg132/7ff7g14/eef767fffffffff76g13/efffff67ffe7ffffff6g",
  "12/eg22/eg68/bg69/dg17/efff7fffff6fffff6fffffffdg17/eg10/7ffff7fcfffffdfff6g18/effffef",
  "fffff3ff37g13/33ff6g10/76fffffffbfffff2ff36ff7ffff77ff7fffffff3ff37feg23/ag251/7fffff3",
  "fff7g13/3fff73fffff5fffffdg17/73fffffbffff9g12/bffffbffff7g13/bfffffbg29/ag14/77g16/ba",
  "f6fffafffffafbff7g18/3g13/afffffbg611/bg17/22ff2ff7g25/32724fff6g12/3ff735g10/6cg12/ea",
  "fbbeg10/77g19/7ff77fffff6fff7eg20/6ffeffeffeg18/efffff7g24/75g29/1fff0g12/bdffbfffffff",
  "f5ffe1f1ff60fbffff7fff77fffffeg31/3fbg23/7g13/dfffffffbg11/6fffcfffffffff7fffff3ffffff",
  "fef7fffeg13/bfbg128/77g22/7ffff7fbg16/bfffff3ff3ff3ffffab7fff27g11/bffffefffff3g13/bfb",
  "ffbffffeg10/3g16/737fffff2g16/bffff3a3ffffa2ffffb3fff7fffff731g36/77g29/7g22/bfffff7ff",
  "fff36g10/bff7fffeg34/"]

/-- Packed bitset 29 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask29 : Nat := sunMask% [
  "g25/7ff33g11/5g23/1ffffb1g10/75g97/7g63/bg35/dg41/bg11/bg55/7fff7g30/7fff757g12/dfffff",
  "ffffdg23/d7ffff77g17/3g10/6fffff5g12/6g11/bffffeg42/ag11/7g18/2ffbff3fff2g18/6ffff7fff",
  "fff32ffe2g19/7ffaag18/effffeg185/ef7fff7g19/7g17/eg154/eeff67g10/6g13/efffff77fff7ffff",
  "ff6g192/efff7g37/eg10/7ffff7fcfffffdfff6g23/eg24/bg15/6g13/6fffeff7ffff77ff7fffffffbff",
  "f7feg23/ag251/7fffff3fff7g13/3fff73fffff7g23/73g23/bffffbg18/bfffffbg29/ag33/af7g11/bg",
  "21/3g19/bg629/33ff3ff7g26/3f3ffff7g16/bdg10/7dg13/bffbg32/7fff7fffffeffffeg20/6g33/7g2",
  "4/77g29/1fff0g25/5fff1f1ff64fbffff7fff77fffffeg31/bg39/dg19/efffcg23/efffffeg144/7g23/",
  "7ffff7fbg22/7fffff7ffffab7fff2g23/3g13/bffffbffffeg10/7g17/7g29/effffffafffffbg10/7bg3",
  "7/7g29/7g35/6g17/eg34/"]

/-- Packed bitset 30 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask30 : Nat := sunMask% [
  "g41/5g23/1ffff3bfff7g105/7ffff7g110/b7g11/6g23/6g56/7fff7g30/7fff757ff7fffffffffdfffff",
  "7fff5g23/d7ffff77g28/6fffff5g12/7g11/bffffeeg22/dg18/ag11/7g24/7fff6g18/7ffbffefffff76",
  "ffe6g19/7ffaag12/eefffffffffeg126/7g53/effffff7fff7g19/7g154/7g32/76g19/67fff7g19/eg18",
  "9/6g31/eg17/efffffffff6g23/eg39/7g17/7fff7fffff7g16/eg23/ag257/3fff7g24/7g23/73fffffbg",
  "22/bffff7g19/bg44/77g17/af6g11/bff7g18/3g13/afffffbg636/7g25/73f2efff7g28/edg13/affbg1",
  "1/77g29/eg59/7g24/77g29/3fff0g25/5fff1f1ff64fbg15/eg31/bg59/efffcg23/efffffeg144/7g30/",
  "bg25/3ff7ffffabffffag23/3g13/bfbffbffffeg10/3g46/3affffffafffffbfff7g45/7g29/7g35/6g17",
  "/eg34/"]

/-- Packed bitset 31 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask31 : Nat := sunMask% [
  "g25/7ff33g35/1ffff39g22/bg50/7g35/7g63/bg35/dg23/dg29/bg48/77ff77f7fff7g31/dff757g12/d",
  "fffff7fff7g23/dffffff7g17/3g10/6fffff7g12/3g11/bffffe6g41/ag11/7g18/3ffbff7fff7g18/7g1",
  "1/77fff7g19/7ffbbg390/7g21/77g10/7g20/7fff7g203/7fffffefffff7g25/eg17/cfffffdfff6g23/e",
  "g24/bbg28/3ffffff7ffff77g16/eg23/ag257/3fff7g18/3fffff7g58/7g13/bfffffbg29/bg15/7g17/a",
  "g13/bg21/3g19/bg629/37ff7ff7g26/27fefff6g28/ecg12/eaffbg32/7ff77fffffeg25/6fffffeffeg2",
  "4/7g24/77g29/7fff4g25/5fffff3ff60fbg15/eg31/bg39/dg19/eg47/bg130/77g22/7ffff7fbg22/3g1",
  "1/b7fff27g22/3g13/bffffbffffeg10/3g17/3g29/affffffafffffbg168/"]

/-- Packed bitset 32 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask32 : Nat := sunMask% [
  "g65/5ffff7dg55/dg53/7ffff75g27/dg23/dg151/7fff7g31/dff757g18/7fff7g23/d7ffff77g28/6fff",
  "ff7g12/3g11/bffffe6g41/ag11/7g24/7fff7g18/7fffffefffff76ff66g19/7ff2ag12/eefffffffffeg",
  "126/7g24/7fffeg24/effffff7fff7g19/7g154/7g33/7g19/e7fff7g42/eg166/eg31/eg27/6g18/effff",
  "effffffbg47/bg12/7g40/eg257/3fff7g24/5fffffdg18/3g33/7g19/bg45/7g17/af6fffffffffafbg21",
  "/3g13/efffffbg636/7g26/3726fff7g28/edg13/affbg11/77g29/eg59/7g24/77g29/3fff0g12/bdffbf",
  "fffffff5fff1f3ff64fbg47/3g47/bg11/7g47/bg130/7g30/bg16/bg11/3fffffbffffb7g22/3g13/bfff",
  "fbffffeg10/7g24/2g16/bfffffa7fffff2fffff3g48/7g53/bfffff7fffff3g53/"]

/-- Packed bitset 33 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask33 : Nat := sunMask% [
  "g24/b7ffb3f7ff9df7ffdg20/7ff11ffff77fffff35fff55dfffdfffff9g13/1ffff3bffffffdfff5fdff9",
  "g13/77ffbffdff9df5ff7g17/bff5ff5d77fff7ffffffdffff5ddffdff5ff9dg16/7ffdfffdf4fff9f7g23",
  "/cfffdf6fff9fffffffeg11/5fff9f6g15/9fcfffbfdfffbg48/75fff5f5ff55g30/7ffff77ffff77ffff5",
  "fdfffff7ffd7g12/7fff57fdffddg10/1g13/1fffb7ffff57ffff57g10/bf2fff37ffff577fff7f2fffffa",
  "fff17g10/17g12/1fff1fag11/3dff9g14/5ffbff5ffd5fdg10/dfffdf37fff7f5ffbf77fff7ffffff9fff",
  "bffffffff7ffb3g12/7ffffffdffddg366/37g16/a6ffeffeff77f7ff7fffffffbeffefaefffff7ff63fff",
  "fff67fff3afff63fffffbf6ff6bg12/2fff7fbg15/9g14/dffbffdff9g17/9g11/bg23/dfffffbg20/dffd",
  "fccg23/4fff3fcfffdf4fff1ffffff9ffffff7fff7fdfff9feg10/5ffff5ddfffbf4fff5g30/7fff7g13/1",
  "4fffff4ff5fffffcg13/2eff6ff5ffcf76ff7fffffff0fff4fccffcg19/0fff4ffeg149/5fff5f7ff15f7f",
  "f77g10/9fffffbff7ff11f7ff7g11/55fffffbffff3g17/57fdffdd8fffff3fff3g13/4fffag23/ag11/4g",
  "13/6fffafcfffcfffff2g13/0fffffafffdg25/85ffeff7ff7ff5ff5g14/7ffafffff2fffffff2g18/5ff1",
  "g19/bdffdfcdffcf7dffdg13/afffbffdff5ffdff4fffffffdfff8f3fffbffdffcfffff7f6fffff0fff0fd",
  "fffcffdff4g13/0fff1fbg366/dg23/5fffdf5fffdfdfff9g19/5fff9g17/dg11/bg17/bfdfffda6fff53g",
  "17/26ffe7f6ff5ff4ff45fffffffeffeff6ff67f5fff5feffefffffff2fffdg11/4dg12/2fff47aeg28/d5",
  "fff5feff5df4ffc5g13/6ff67fdffcff6ff6fffffffdfffcdfeffeff5fff5g16/5fffffdfc4fff5g25/6ff",
  "55g12/9effaffffffff5ff4f76ff67fffffb7fff67feg28/edffdfe6g23/efffff6fffff6g11/efffffeff",
  "fff7ffff76ffff67g10/effffff6g16/4g11/dcffffffff9g13/9dffb9fffffffcffd9ffffffdfffbfeeff",
  "bffdfffdfeffffefffffcfff99effffbfdff99g12/afffbbedffddf6fff7f7g17/efff3fefffffefff3g13",
  "/6fffff7fffff6fff7fffff7g11/bg25/effffffff4fffff1g17/a7ffff15ffff73g10/8fffffa7ffff21f",
  "fff77g10/01fffffbffff8bg24/b7ff7g26/7ff55fffffbffffffdfffdf37fff7f7ff5f77fff737fff3dff",
  "f55g10/b9g16/1bffffff"]

/-- Packed bitset 34 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask34 : Nat := sunMask% [
  "g24/b7ffb7f7ff9ff7ffdg23/15g11/7ffff75g10/bg19/bg10/7g31/7g87/bg35/dg23/dg17/9g11/bg58",
  "/7g42/7fffff5fdfffff7ffd7g22/ddg24/bffff7g11/7g12/ag17/bg10/7g11/7g12/bfffffag12/dffdg",
  "14/7ffbffdg16/dfffdfbffff7ffffbg17/bffffffff7ffbbg22/ddg385/7fffffeff7ff7g11/effefeg10",
  "/7ffffffe7fff7ffff77g10/eg35/dg23/dg17/dg92/7fff3fffffff5fff1ffffffbg10/7g23/5ddfffbf5",
  "fff5g48/b7fffffcff5fffffcg13/afffefffffcg17/5fccg26/cg247/bg63/5g43/bfffffbfffdg25/bff",
  "fffffff7fffff7g17/afffffafffffffbg21/3g19/bg605/bffff7bg17/bffffff7ff5g23/77fffff7g16/",
  "dg11/5g13/bfffdg32/7fff7ffff5ff4ffcdg16/6fffffcg30/5g16/dfffffdff7g29/6ffdg13/9effag24",
  "/bfffffffeg65/efffffeg53/eg65/cfff9ffffffdfffbfefffbffffffdffffffefffffffff99effffbfdf",
  "fddg16/bbefffddf7fff7g23/7g11/bg47/bg34/7fffffdg18/7g10/73g10/efffffe7fffff1g16/51ffff",
  "fbg30/b7g29/7fffffffffbg12/bfffffffffdfffffffb7fff3ffffd5g28/9bffffff"]

/-- Packed bitset 35 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask35 : Nat := sunMask% [
  "g24/b7ffb3f7ffffffffdg20/7ffb1ffff77g22/9g19/bffffffdfff7fdffdg14/7fffffdfffdg25/7ffff",
  "f7g26/ddg23/dfffffbg35/9g23/dg29/bg48/77fff7f7fff7g35/77ffff7fffffffdfffff7ffd7g16/dff",
  "fffddg24/3ffff7fffff7fffff7g12/2g11/7fffff6g22/7g18/ag12/dg17/7ffbff5fff5g16/df3ffffff",
  "fffbf77fff7g19/7ffbbg22/ddg385/7fffffeg17/effeffffffff7ffe7ffffff6ffff7g16/eg35/dg41/d",
  "g67/ecg23/7fff7fffffffcfff7g43/dfffff4fff7g48/37g28/2ffffff7ffff77g40/eg251/bfffffbg57",
  "/dg49/bfffdg25/bg15/7g17/afffffafffffffag21/3g19/bg42/dff4g20/dffcfffff7g23/4g386/dg23",
  "/7fffffffffdfdfff9g19/7g51/bfffffdffffffbg17/37fffff6fffffeff67g16/e7f5fff7g28/4dg12/e",
  "fffeg32/7fff7fffffffeg20/67ffffeg20/efffffffff7g24/e5fff7g25/7fff5g12/bfffaffffffff5ff",
  "cf77ff77fffffbg40/dff6g29/eg17/eg11/7g29/eg149/7g27/7g11/bg19/7fffff7fff7fffff7g52/9g1",
  "7/b7fffff7ffff73g10/8fffffa7fffff3ffff77g17/bg30/bfff7g30/5fffffbg12/bg11/7g27/b9g16/9",
  "bffffff"]

/-- Packed bitset 36 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask36 : Nat := sunMask% [
  "g34/9g29/9dg16/dfffffdfffffbg13/dfffffbg39/9g23/bfffffdg56/cfff9g25/efffffefff9fffffff",
  "eg15/bg19/cfffffdfffbg49/dfffdffffdg50/dffffffffdg20/dffddg24/9fffbfffffdg17/bfefffbff",
  "fffdfffffffafffffafff9g11/9g13/dfff9fag516/eg17/effeg19/efffffefffeg11/eg53/bfffff9g17",
  "/9g35/dg29/dfddg23/dfffbfffffffdfff9ffffff9g16/9g18/dg60/dfffffeg22/aeg22/ag29/dffffff",
  "eg158/9g17/9g12/bg28/bg17/dfffffffbg23/dg27/ag11/eg13/efffafcfffffffffag19/ag29/9g33/a",
  "fffffafffffffbg41/bg486/dg23/dfffdg35/dg53/dbffffdg18/bfffffffffdffdfffdg23/dg12/bfffd",
  "g11/ddg16/dg31/ddfffdfeffdffefffdg13/effefffffcg20/efffffdfffdg22/dfcffffdg28/dg13/9ff",
  "fag11/cg12/bffffeg31/efffdfeeg29/efffffeg17/eg28/effffffeg16/dg11/dcg35/cfff9ffffffdff",
  "fbfefffbffffffdffffffefffffefff9beffffffdfffdg12/efffbbedffdffeg35/eg17/eg59/effffffff",
  "eg23/bfffff9ffffffbg10/8fffffaffffff9g16/9bg10/8bg144/"]

/-- Packed bitset 37 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask37 : Nat := sunMask% [
  "g64/bbg11/bg16/bg18/bbg130/bg35/bg53/bg168/bg29/eg17/eg41/ag491/bg17/bffffffeg16/beffe",
  "g11/ebg11/bg16/ebg18/bg39/bg17/bg108/bffffffbg16/bg78/bffffffeg22/ag53/eg165/bg17/bg11",
  "/bbg60/bg45/ag11/eg29/ag19/ag29/bg33/afffffafffffffag21/bg19/bg57/afffffbfffffeg29/eg4",
  "26/bg23/bg29/bg17/bffffffbfffffbg17/bffffffeg26/eg49/efffeg44/eg20/efffffeg55/eg47/bff",
  "fag11/eg12/bg36/efffffeeg29/eg59/eg16/eg12/eg22/bfffbbfffffffefffbg10/bfefffbg13/eg21/",
  "bg19/eg46/bg106/bfffffbffffffbg10/afffffafffffabg174/"]

/-- Packed bitset 38 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask38 : Nat := sunMask% [
  "fbfffbg18/b3f333f7f7g14/bg12/7ffb3fbffbbfbf7g15/bffbg13/7bf3f7fffffb7fff77g18/77ff7fff",
  "ffff7g21/77f7ffff77g44/77fffffffffbfag27/3fafffffeg15/3fffffffeg29/bg15/7g32/77f777f7f",
  "7f7g33/7777ff7g15/7fff7g30/3g17/3bfff7fefff67ffff7fffffffaffff3g10/73ffffe6g18/afff6g1",
  "2/7fffffag11/7ff3g15/3f33ff7f7f77ff7g14/3ffbffffffbf77ff77g19/3ff3bg12/7ff7fffffffbg36",
  "0/73fb733ff3g14/bbf337fefffbg12/baffaffffffff3ffe3fefffffff7g18/abffffefffffff6ef33fbf",
  "fffbg25/bg23/bffbg14/bg23/bg28/eeg23/7fff7fefffefefff6fffffffeg15/efeg23/6fff6g30/3ffb",
  "g14/33fbfffeffff7ff7fffffffffaffff3ff3fff7ffff76f7g38/6g156/7ff77f7f3fafff7f6g10/bffff",
  "ffff3ffa2f7f767g28/eg11/67g12/3ff77g14/3fff3fff7f7g13/bffbffffffff3ffff33fff3g19/bff33",
  "g15/7ffbffffbg24/bg11/7g21/afffffafffff2fbg21/3g13/6fffffbg33/bffffff6fffff6g10/afffff",
  "b7fbffeffbff36g22/6g17/66ffffff73fb7g19/bffbbbg18/bbffffbffbbbf7fff737f7337ff7g18/33g1",
  "2/7fffffbffffbg384/33ff77f6ffff7ff7f6g15/3e7f3fff6baffeeg28/efffffff6ff366effffff6fff6",
  "f7f77g14/7ff77fff7f6fef7f7g16/67f7ffeffeffeg24/7g22/ef67fff7g25/7fff6g12/bfffaffffffff",
  "3ffef33ff62fbg21/ag18/bfffef62g22/7ff7fffef7g15/afffffffffbf3ffff7afffb7ff7g15/afffbg1",
  "2/7bf7g129/7g27/7fffffffff7f7g15/3fff3fffff3f7f3g23/3g13/bf3fffffffag10/7g16/333fffbf2",
  "fff7f7g10/affff3a3ffffa2ffff73g47/ag120/"]

/-- Packed bitset 39 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask39 : Nat := sunMask% [
  "g24/b7ff33f7g29/7ffb3ffffbbfbg17/bffbg30/7g18/77g35/7ffff77g57/bg89/bg48/77ff77f7fff7g",
  "34/777g18/7fff7g48/3ffff7fffff6fffff7g12/3g11/bffffe6g22/6g18/ag11/7g18/3ff3ff7fff7g18",
  "/7fffffffffbf77ff77g19/3ff3bg12/7g377/3g17/bfff77g18/beffeffffffff7ffe3g28/ebg12/6fff7",
  "fbg30/bg23/bg70/eeg23/7fff7fffffefefff6g25/eg23/6fff6g30/bg17/bbg23/effffbg12/eg40/eg2",
  "57/3fff7g83/7g19/bg29/bg33/afffffafffffffbg21/3g13/6fffffbg629/3fff7g29/e7fffff6g42/6f",
  "ff76g31/7ff77fffffefeg23/7ffeffeffeg24/7g24/67g29/7fff6g12/bfffaffffffff7ffef37ff62g49",
  "/2g47/ag11/7g29/ag17/bg131/7g27/7g31/7fffff7fff3g23/3g13/bfffffffffeg10/7g17/37fffff6f",
  "ffff7g10/afffffa7ffffa2ffff73g168/"]

/-- Packed bitset 40 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask40 : Nat := sunMask% [
  "g65/7g54/7fff77g53/7f7ffff77g44/77g101/bg96/7g18/7fff7g30/7g28/6fffff7fffffffaffff7g16",
  "/e6g41/eg491/7g28/bg12/baffaffffffff7ffe3g42/6effbfbg125/eeg33/efffff7g23/efeg23/7fff6",
  "g30/3g47/3g11/77g40/6g257/3fff7g55/3g27/7g19/bg63/efffffefffffeg23/7g13/6g669/e7fffff7",
  "faffeg37/6fff77eg40/efeg23/7ffeffeffeg24/7g24/6g34/eg12/bfffag11/efbfffeag49/3g47/bg11",
  "/7g47/bg131/7g69/bg23/3g13/bfffffffffeg10/7g24/2fffff7g10/afffffa3ffffa2ffff73g168/"]

/-- Packed bitset 41 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask41 : Nat := sunMask% [
  "g65/7g42/7ffff7g10/77g18/7fff7g29/77ffffff7g45/77g47/eg23/eg29/bg48/7fff77g41/7g23/7g4",
  "8/3ffff7g11/7g12/3g11/7ffffeeg22/6g12/7fffffag491/3g17/bfff77g18/beffeg12/3g28/ebg16/7",
  "fbg57/bg67/eeg27/7g11/7g23/efeg23/efff6g48/bg29/bg12/eg40/eg159/77g11/6g22/a2ffff6g41/",
  "67g12/3g59/7g27/7g19/bg29/bg33/afffffag29/3g13/6fffffbg57/afffffbfffffefffff7g23/6g17/",
  "7g511/3fff77g11/7g16/e7fffff6feffeeg36/6fff67g34/77fffffffefff7g22/effeffeg24/7g24/eg4",
  "7/bfffag11/efffffeg49/eeg47/eg16/7eg23/eg16/7g160/7g11/7g77/eg28/bffffff7fffff7g10/aff",
  "fffe7ffffa2ffff77g168/"]

/-- Packed bitset 42 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask42 : Nat := sunMask% [
  "g125/7g53/7g53/7g11/eg27/3fbfffffeg53/bg15/7g103/7g30/7g42/effff7g17/eg18/eg511/bff7g4",
  "2/effeg14/efffffff7g35/3ffbg57/bg67/eg40/7g23/eg29/6g30/bffbg57/eg40/eg166/bfffff6g22/",
  "a2ffffeg42/7g12/3ff7g23/7g80/bg63/efffffefffffeg37/6g669/effffff7feffeg37/6ff7f7g45/7g",
  "24/effeffeg24/7g22/efeg47/bfffag11/efffffeg43/bfffefeg58/bg35/bg183/7f7g53/3g15/bfffff",
  "ffag33/bf3fff7f7g10/afffffe7ffffa2g53/eg120/"]

/-- Packed bitset 43 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask43 : Nat := sunMask% [
  "9dfdf99df8fb9df8f9bffafbffffffdff8ffbdf8f9ddf8fbfdfbf9bdfdfdbffafb9ff8f9fdf8f99dfdfbff",
  "ffffddfcfdfffffffdfff9ddf9f99df8fd9fd9f98ed8fb8fcca98fd8b9ffffff8ec8bf8ec8b9dfccedffdb",
  "b9aefcad9ecfa98ec8a98ec8a98ecdebffffffdfddfdaeeaaf8ec8ffcfcced9fd9bdbffbbb8deffb8ce8af",
  "8ff8a99ffdb98ee8bf8ee8f9efeabfddfbbfacfcad9ceaa98ce8a99df9bd9dfdbbffffffccededaeeaab9d",
  "f9f98de8abfde8ad9df9f98ec8fb8cc8a9cffcfd9dddb98ec8ffffffffedc8a9fffffffcfcad9cfcff9ce9",
  "e9cccfa98dcfabfffffffcccedaefaab8cc8f9bffbbb8ccfadbffbbf8cc8ff8dc8efffffff9fddbfdeccff",
  "8ccaafcfc8affffbfffcfcaf9cc9af8cc8af8ccfafaccdafffffffccccefaeeaff8ecfff8dc8afddddg122",
  "/9fdfbbfeeafbfcc8a98fdaa99fddbf8ec8bf8cc8a9ddddbbddfbf9bcfcad9cc8a98cd8b99df9b9aeefbbf",
  "fffffcfccedeeeeef8dcff98dc8e99dd9bdfddfb9fdcfffffcfa9ffdfa9fddfb9ffcfbffdcfa9ffefabfdd",
  "fbffdffadfdcfa9fdcfa9fdcfa9fddfbbfffffffdffffffefefffcff9fdcfa9ffefaf9fd9fbccc8fb8cc8f",
  "b8fd8fb9dddfb8ef8ff8cc8fbddd9ffddfbfbbdfdffffffffccc8fb8cc8fb8ccdg16/eafb8cc8fbcdc8fb8",
  "cc8ffbdd9b9aeeafbffffff8fd8abfdddb9cec8bf8dc8afcdc8fffddbb9acfcad9cf8a98cffa9fce8abaee",
  "fafffffffcccfedaeeaab8ccff98dd9af8ec8ad9dd9f99dfffbffffff8fdfe99ddff9cedaff8cfae9cdf8e",
  "9fdfff9acfcfdbeeaebddfff98ef8e98ccfebffffffddddffaefaeb8cf8f98fc8e9fccced9df9b9fcf9fb9",
  "ce9ad8ffba99dfdb98eefff8ce9a9cde9a9ddfbb9bdfdbd9ce9b99ceba9acefaf8cfdabffffffccedfdbef",
  "bab8cf9fdade9a9ffffff9fddb9fce8fb8dcfb9fffffffdddf98ec8bf8fc8bfddf8bfddfbb9acfcbd9cc8b",
  "f8cc8b98cc8b98ccfbbffffffccccfdaeeabb9cf8fb9dc8b9eefabf9ff9b9afeafb8fc8ef8fd8f99fddb98",
  "ff8bf8fc8a9cfcaa9ffffffbffcad9fcce99fd9b9cfcced8fcdbbffffffcfccedafebfbafc8f9cfccedcfd",
  "cedg134/efab9fddb99dddbb8eccbf8ccca9cfcca9dddfb9affcad9cccabedcce9cccca98cfdabffffffcc",
  "cffdaeeeabbeeefbfdcfa98cccedddfdb9fdfdfbdcfca9dffca9fdffbbdeecbfddeca9ddeca9ddffb9fcfc",
  "addceca9dceca9dcefa9fcffag14/eeeabdcecf9fdecaddeecadg248/cafbffc8b9ffddfdffddb9ffc8bff",
  "fd9b9ffc8b9ffdbb9fffcbdffc8b9ffc8b9ffc8f9ffedbbffffffffeeffffeabbfff9f9ffcab9ffc9bdg12",
  "0/bfffbbaeeafbffffffaffaab9dddb99ec8ffffffffcdc8a9ffffffacfcbd9cc8e9acc8af8cffa98ccdab",
  "ffffffccccedbeeaabffffffcdccedffffffddd9b9fffffffffbbbfffbbbffffffdfd9bfddd9b9ddfdfddd",
  "dbb9fdfdfdddd9b9ddddb9ddd9b9ddddbbffffffddddfdfffbbbffffffdfd9b9ddd9bd9dffb99cf8fbfcff",
  "a9dffced9dffb99ff8bfbef9fffdf8a9ddfbfffcfcaf9cf8f9befaaf9df9bfdffdg11/eefbefaabdef8f99",
  "dfca99cfcad9ff9b98fe8fb9ff9f9fff8a9ffffff8fecbfafe9abcfe8a9ffffffaffdad9ffaaf8fe8afffe",
  "8a9cfedefffffffcfecedeffaab8fe8f98fe8b98fe8adg12/ddddffffffffddddffffddffddddffddddffd",
  "ddffffdfdg14/ddddffddddffffffffddg10/ddddffdfddffffffff9df9b9fefbff8cebadcffded9dfdb9f",
  "ee9bfccefa9cde9a9ddfbb9acfdad9ce9af8ce9a9fce9fb8cedabffffffccffedaeebab9ce9f98de9f9cce",
  "dbffffbbbffeafffffbbffffaabffffbbeeeabfeeeaafefeaabfffffbeefeafffeaafffffffefeaabefefa",
  "fffffffeffeefefefefeeeaffefebabeeefafbffbbbccccff8cc8b9affaab9dddb9cefcff8ccaa9dfcfadd",
  "dffb9aefcad9cc8a98cefa9ffffff8ccdabffffffccccefaeeaabaee9f98fcfa98cc8ad9fdfb98ccffbfff",
  "fff9fdfe99fdff98ecfff8ccfa9cdcfa9ddfff9acffaddcffedcccfed8ecfa98ccfabffffffcccfedaeefa",
  "b8ecff98dcfa9ffffff"]

/-- Packed bitset 44 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask44 : Nat := sunMask% [
  "9df9f99df8fb9df8f9bffafbffffff9ff8ff9df8f9ddf8fbddfbf9bdfdfdbffafb9ff8f9fdf8f99dfdfbff",
  "ffffddfcfdfffffffdfff99df9f99df8fd9fd9f98ed8fb8fc8a98fd8b9ffffff8ec8bf8ec8b9dfccedffdb",
  "b9aefcad9ecfa98ec8a98ec8a98ecdabffffffdfddfdaeeaaf8ec8ffcfcced9fd9bdbffbbb8deffb8ce8af",
  "8ff8a99dfdb98ee8bf8ce8f9efeabfddfbbfacfcad9ce8a98ce8a99df9b99dfdbbffffffccededaeeaab9d",
  "f9f98de8abfde8ad9df9f98cc8fb8cc8a9cffcfd9dddb98ec8ffffffffcdc8a9fffffffcfcad9cf8ff9cc9",
  "a98ccfa98dcdabfffffffcccedaefaab8cc8f9bffbbb8ccfadbffbbf8cc8ff8dc8afffffff9dddbfdeccff",
  "8cc8afcfc8affffbbffcfcaf9cc9af8cc8af8ccfaf8ccdafffffffccccefaeeaff8ccfff8dc8afddddg122",
  "/9fdfb9feeafbfcc8a98fd8a99fddbf8ec8bf8cc8a9ddd9bbdddbb9bcfcad9cc8a98cd8b99df9b9aeefbbf",
  "fffffcfccedeeeeef8dcff98dc8a99dd9bdfddfb9fdcffbfdcfa9ffdfa9fddfb9ffcfbffdcfa9ffefabfdd",
  "fbffdffadfdcfa9fdcfa9fdcfa9fddfbbfffffffdffffffefeffdcff9fdcfa9ffefaf9fd9fb8cc8fb8cc8f",
  "b8fd8fb9dddfb8ef8ff8cc8fbddd9fbdddbfbbdfdffffffff8cc8fb8cc8fb8ccdg16/eafb8cc8fb8dc8fb8",
  "cc8ff9dd9b9aeeafbffffff8fd8a9fdddb98ec8bf8dc8afcdc8bfdddbb9acfcad9cf8a98cffa9fcc8abaee",
  "fafffffffcccfedaeeaab8ccff98dd9af8cc8ad9dd9f99ddffbffffff8fdfe99ddff98ed8ff8cf8e9cdf8e",
  "9fddff9acfcfdbeeaeb9dfff98cf8e98ccdebffffffddddffaefaeb8cf8f98fc8e9fccced9df9b9fcf9fb9",
  "ce9a98ff9a99dfdb98eefff8ce9a9cde9a9ddfbb9bdfdbd9ce9b99ce9a98cefaf8cfdabffffffccedfdbef",
  "bab8cf9f98de9a9ffffff9fd9b9fcc8fb8dcfb9fffffffdddf98ec8bf8fc8bfddf8bfddfbb9acfcbd9cc8b",
  "f8cc8b98cc8b98ccdbbffffffccccfdaeeabb9cf8fb9dc8b9aefabf9fd9b9afeafb8fc8af8fd8f99fddb98",
  "ff8bf8fc8a9cfc8a9ffffffbffcad9fc8a99fd9b9cfcced8fcdbbffffffcfccedafebfb8fc8f9cfccedcfd",
  "cedg134/efab9fddb99dddb98eccbf8ccca9cfcca9dddfb9affcad9cccab8dcca98ccca98cfdabffffffcc",
  "cffdaeeeabbeeefbfdcfa98cccadddfdb9ddfdfbdcfca9dffca9fdffb9deecbfddeca9ddeca9ddffb9fcfc",
  "addceca9dceca9dcefa9dcfdabg13/eeeabdcecf9fdeca9dcecadg248/c8fbffc8b9ffddfdffddb9ffc8bf",
  "ffd9b9ffc8b9ffdbb9fffcbdffc8b9ffc8b9ffc8f9ffcdbbffffffffeeffffeabbffd9f9ffc8b9ffc9bdg1",
  "20/bffbbbaeeafbffffffaffaab9dddb99ec8ffffffffcdc8a9ffffffacfcbd9cc8a98cc8af8cffa98ccda",
  "bffffffccccedbeeaabffffffcdccedffffffddd9b9fffffffffbbbfffbbbffffffdfd9bfddd9b9ddfdfdd",
  "ddbb9fdfdbdddd9b9ddd9b9ddd9b9ddddbbffffffddddfdfffbbbffffffdfd9b9ddd9bd9dffb99cf8fbfcf",
  "fa9dffced9dffb99ff8bf9cf9ffddf8a9ddfbbffcfcaf9cf8f9befaaf9df9bfdffdg11/eefbefaab9cf8f9",
  "9df8a99cf8ad9ff9b98fe8fb9ff9b9fff8a9ffffff8fe8bf8fe9abcfe8a9ffffffaffdad9ff8af8fe8afff",
  "e8a9cfedefffffffcfecedaffaab8fe8f98fe8b98fe8adg12/ddddffffffffddddffdfddffddddffddddff",
  "dddffffdfdg14/ddddffddddffffffffddfdffffffffddddffdfddffffffff9df9b9fefbff8ce9a9cffded",
  "9dfdb9fee9bf8cefa9cde9a9ddfbb9acfdad9ce9af8ce9a9fce9fb8cedabffffffccfdedaeebab9ce9f98d",
  "e9f98ce9bffffbbbffeafffffbbffffaabffffbbeeeabfeeeaabefeaabffffbbeefeafffeaabffffffefea",
  "abefefafffffffeffeefefefefeeeafbefebabeeefafbffbbbccccff8cc8b9affaab9dddb9cefcff8cc8a9",
  "dfcfa9dddfb9acfcad9cc8a98ccfa9ffffff8ccdabffffffccccefaeeaab8cc9f98fcfa98cc8ad9fdfb98c",
  "cffbffffff9fdfa99fdfb98ecfff8ccfa9cdcfa9dddfb9acffaddcffedcccfed8ccfa98ccfabffffffcccf",
  "edaeefab8ccff98dcfa9ffffff"]

/-- Packed bitset 45 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask45 : Nat := sunMask% [
  "ddffffddffffddg29/dfffffdfffffdg82/efffbg11/bfeeffbfffefffffffbfeeffffffeg16/eeg22/eeg",
  "22/defffffefefffffag14/effffffffbffdffbffcffffffffeffffffffdffbffdffbfffffffffefffffff",
  "bffdg11/dffaffffffffeeffffcefeffffffffdg17/dffaffffffffcg16/edefaffdefafffffffffefefff",
  "ffbffdg10/ecg12/eg27/efffefffffbg15/efffffffffcfefafffefafffffffffefefffffffcfeg142/ef",
  "fffffffefdfffffdfffffffffbfeeffefffffbfddfffffcffffffffefffffffddffbffeffbg11/efffffff",
  "fdg10/ddg18/efefffffag11/bfffffafffefbg35/bg21/eg13/ag13/cfefffdg17/eg43/eg23/eg16/dff",
  "fffeg29/dg17/eg17/dffeg17/effffffffcg16/dfffffdg11/cfffefdg15/efffffefffffffefffffffef",
  "efffffffcfffffffeg21/cg15/eg41/bg11/bg29/bg49/cg12/dffffffffbfefffbfffffffddffbffdg16/",
  "ddffbfffffbg19/dcg11/effbfffffffffefffffeg19/bfffffeg21/efefffffffffefefffefbfffffffff",
  "efeg23/eg139/dfffbfdfffffffffbfefffafffffbfffffbfefffffffefefffffffffefffffffaffffffff",
  "fefffffffbg13/cfffefdg17/dg29/dg23/dg29/dg11/dg253/eg43/bfffffffffeg17/eg11/efffffffbg",
  "17/bg128/eeg15/ddg17/dffafffffffecffffffefeffffffffdffeffcefafffffffffefeg59/bffdffbff",
  "ffffffdfffffdg17/dffbffdffbg37/dfffffdcfffffeffefdfffffdg12/effffffffbffffffffcg16/ddf",
  "fbg23/bg13/dcffafffffffffeg25/bfefffffffefffffffffeg25/eg19/bfffefffffffffefffbg14/dg1",
  "1/dg22/ddfffffdg17/dfffffdg74/bfffffafffefafffffbfffffffffefeg15/efag11/efffffffffeg23",
  "/eg13/ag17/efffefbffffffffeg59/eg10/dfefffcfeg21/efffefffffffdfffffefffffffeg17/efbg17",
  "/bfffeg15/dfffffdfeg13/efdg11/eeffeffdffbfdffffffcg16/cfeffffeeg19/bfceeg15/"]

/-- Packed bitset 46 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask46 : Nat := sunMask% [
  "ddfffffdg134/bg11/bfffffbg11/bfffffffffeg16/eeg22/eg24/efffffefefffffag41/eg11/bffdffb",
  "g20/dg11/dffaffffffffeeffffcefeffffffffdg47/defafffefag11/efffffbg14/dg40/eg25/effffff",
  "fffefefbfffefbfffffffffefefffffffefeg142/effffffffefdfffffdfffffffffbg13/dffffffefffff",
  "fffefffffffddfffffeffbg11/effffffffdg10/ddg20/efffffag17/bg41/bg21/eg13/ag13/dfefffdg1",
  "7/eg43/eg94/eg20/eg17/effffffffeg80/eg37/eg15/eg41/bg11/bg29/bg49/eg12/dffffffffbfefff",
  "bfffffffdfffbg19/dfffbfffffbg35/bfffffffffefffffeg19/bg27/efefffffffffefefffeg11/efeg2",
  "3/eg143/bg11/bg27/efeg17/ag17/bg13/efffefdg17/dg29/dg23/dg41/dg253/eg43/bg27/eg11/efff",
  "ffffbg17/bg129/eg55/eg11/efffefeg71/bfffffbg38/dffbg37/dfffffdcfffffeffefffffffdg30/eg",
  "16/dg41/ddffeg37/eg63/bg13/efffbg14/dg11/dg47/dfffffdg80/bg11/bfffffffffeg17/eg23/eg37",
  "/bg103/dg29/eg11/dg13/eg17/efbg37/dfffffdg41/dg23/dg27/bfdg17/"]

/-- Packed bitset 47 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask47 : Nat := sunMask% [
  "ddg140/bg11/bfffffbg11/bfffffffffeg17/eg47/efffffefefffffeg41/effffffffdfffffdg23/dg11",
  "/dffeffffffffeeffffeefeffffffffdg46/edfffffdffafffffffffefeg19/ecg66/efffffffffcfefbff",
  "fefafffffffffefefffffffcg155/dfffffdfffffffffbg13/dg23/dfffbfffffbg31/dg21/efffffag11/",
  "bfffffbg41/bg35/ag13/efffffdg17/eg43/eg115/eg17/effffffffeg38/eg39/efeg15/eg21/eg15/eg",
  "41/bg41/bg49/eg12/dffffffffbfefffbfffffffdfffbg19/dfffbfffffbg32/effbg15/eg47/efefffff",
  "ffffefefffeg11/efeg23/eg139/dfffbfdfffffffffbfffffbg21/efefffffffffefffffffafffffffffe",
  "fffffffbg13/cfffeg19/dg29/dg53/dg11/dg253/eg43/bfffffffffeg17/eg11/efffffffbg17/bg278/",
  "dg41/dg40/dfffffdcffffffffefdfffffdg12/eg34/dfffbg23/bg13/ddffag37/eg63/bg13/efffbg26/",
  "dg47/dg86/bg11/bg27/eg61/bg103/dfffffeg23/eg11/dg33/bg17/bg19/dg47/dg51/bfdg17/"]

/-- Packed bitset 48 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask48 : Nat := sunMask% [
  "g49/dg88/efffbg13/efffffffefffffffbfffffffffeg17/eg23/eg31/efffffag23/bg17/effffffffdf",
  "fbffdffbg17/bffdg14/ag14/effeffffffffdg20/eg26/dffefffffeg83/bg15/efffffffffefffbfffff",
  "bfffffffffefffffffffefeg151/efdfffffdfffffffffbg11/bfdg15/efffffffdfffffffffbg31/dg21/",
  "efffffag17/bfffffbg35/bg35/ag19/dg17/eg43/eg23/eg118/dg34/eg35/eg17/eg29/eg57/bg11/bg7",
  "9/eg12/dg10/eg11/dg23/dg29/dcg78/eg11/efefffefbfffffffffeg25/eg155/bfefffffffffbg15/eg",
  "19/afffffffffefffffffbg13/efffeg19/dg29/dg65/dg297/bg27/eg11/efffffffbg17/bg167/eg17/e",
  "g11/efffefefffffffffeg61/bg14/dg23/dffbffdg53/effefdg36/eg16/ddg40/dg39/bfeg17/eg45/bg",
  "13/efffbg26/dg47/dfffffdg80/bfffffafffffbfffffffffeg17/efeg21/eg37/bg23/bg109/eg11/dff",
  "fffefffffffeg19/bg21/eg37/efdg11/efffffffffbfdffffffeg23/eg20/bfceeg15/"]

/-- Packed bitset 49 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask49 : Nat := sunMask% [
  "g55/dg82/efffbg13/efffffffefffffffbfffffffffeg17/eg53/efefffffeg32/dffffffffeffffffffd",
  "fffffdg23/dg14/eg14/eefeffffffffdg17/dffeffffffffcg23/dffeg20/dg62/bg25/efffffffffbfff",
  "ffffffefffffffffeg153/efdfffffdg21/bfdg15/efffffffdfffffffffbg31/dg19/efefffffag11/bff",
  "fffbfffefbg35/bg35/ag19/dg17/eg43/eg142/dg34/efffffdg29/efffffffefffffffffcfffffffeg21",
  "/cg57/bg41/bg49/eg12/dffffffffbfefffbfffffffdfffbffdg16/dfffffffffbg19/dcg14/bg15/eg47",
  "/eg11/efffffefbfffffffffeg25/eg145/dfffffffffbfefffbfffffbfffffbfffffffffefeg17/afffff",
  "ffffefffffffbg13/cfffeg19/dg29/dg53/dg11/dg325/eg11/eg171/ddg17/dffefffffffecffffffffe",
  "g14/cefefffffffffeg82/dg17/dfffffdg58/dg36/cg16/ddg40/dg41/efffffffeg35/eg19/bg13/efff",
  "bg26/dg29/dg17/dg80/bfffffbfffefbfffffbg27/efbg59/ag23/bffffffffeg100/eg11/dfffffeg27/",
  "bg61/dg18/dffbfdffffffdg44/bg19/"]

/-- Packed bitset 50 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask50 : Nat := sunMask% [
  "9ffdffffffffbffafbbffbfbfffffffff8ffbff8fffffffbfffffdbffdfdfffffbfffffffff9f9g15/cfdg",
  "12/dff9f9bff9fdffffff9ffbffafefbf9ffbbfffffff8ffabfaffabfffcfffffdbbfaffebfffcfbg13/9f",
  "eg27/cfceffbffbfffffbfbfdeffbffeaeffffbf9fffffffefafffefaf9ffeffffffbfffcfeedfffae9fff",
  "ffffdfffffdfffbfffffffdfffdfffbfffffffffdeaebfdebfd9df9fb9fd9fbg12/9dfdb9dff9fffffffff",
  "dffb9fffffffdfdg14/dfdffdddg11/dfdffbffbfbffffffbffbbbbddfbdffffffffcg15/9fffbfdffcffb",
  "fffbfffcfbg10/dbfffdfffffffffcfcfafafedafffffffffefefbg11/9fcdafffddg122/9g14/eab8fffb",
  "99ffdbfdfffffaffcbdffffbbdffff9fffcedfffea9ffffff9ffdb9efffbbg10/edg12/8fffedbffdfdg12",
  "7/cfffbaefafb9fd9fb9dfdfbcffcffacf8fbffdffffffffbbdfdg14/8cf9fb8ceg18/bfbffffffefeafba",
  "ccffffdd9f9fffbfbffffffffd9effdfdfffefffffdf9fffdg11/cfcedfffaf9fffffffcf8ebfeffeg11/e",
  "dg13/dd9efffffff9fd9ff9g11/8fffef9fffffcefaffbffbffffffefffffffaefcffffeaeffffffffefcf",
  "faeeg12/dffbffbffffffff8fc8fffecdff9ff9g11/bffdffbf99ffdfbffffffbffff9ffffffdffffdfffd",
  "fdfffffdg12/9ffdfbfffffffffdfdg15/9ffffffff9ffdfdffefffafefbbfffffffdfdf98ef9bfaffbbff",
  "dffbfdffbb9beffbfffcbbfffffffdfdffdafefbg12/dbffbbfffffff9de9b9eefbbf9ff9fbffffffafeae",
  "f8fd9fbffffffcffeffeffcefffcfabffffffbffcafffefefffffffefccef8fedbbffffffffecefbffbfbf",
  "fffffcfcdefeg141/bfdfddbf9ffdbf8efcbfaefeafffefafffdfbfffffffffcfaffffffffecdaf8efdaff",
  "fffffffefffffffbfffffffffcfafafcdffdffdfffffdffffffffdffdbfffffffdffdbffffdbfffffbfdff",
  "fbffffdbfffffbg11/bg23/bg16/dg250/cbfbffeafbffddfdfffffffff8fffff9f9fffffffffbfbfffdfd",
  "ffcafbg14/edfbffffffffeefffffbg10/caf9ffc9fdg120/bfffffbeebffffffffaffbffddfdff9ef8fff",
  "ffffffdg10/acfcffffcag14/ccedg10/ecffbffbffffffffcdccg11/bfbg11/bfffffbffffffdff9fffdf",
  "bfffdffffffdffdfdfdfdfffbf9fffffffdd9f9ddfdfbfffffffdfdfdfffbfbffffffdfdff9ffffff9ffff",
  "99dfffbffffabdfffed9dffb9bfffbfbeffffffffa9dffffffcffaffffff9ffffff9dffbg19/bfffbbffff",
  "ff9dffb9bcffbf9ff9f9ffe9ffbffbfbg12/cffcffeffdefffefag11/affffaafffffffffe8a9cfedeg16/",
  "bbbffffff8fe8b9afefbdg25/dg11/dffffffdfffffdg21/dfffffdg29/dfdfffffffff9dfdf9ffffffbef",
  "fafefffef9dfdb9fefdbfecffa9fdefa9dfffb9ecfdafffffaffffffffcedff8dedabfffffffdffedg12/8",
  "dedf9ededg11/bfffffbbfffffabffffbbfffaffffffbfffffbbfffffbfefeeffffbbg46/babfeffffbfff",
  "fbdfddffaffebbafffab9ffdbfcffcffaffeabffdfaddfffb9affcadffdea9g12/8ffdabfffffffffcefbf",
  "ffbbffffffffdfedffffff9fdffbg12/dffffddffffdbfffffbdffb9fddfbfdffffbfdfffdfffffdg10/b9",
  "ddg16/bfffbbffffff9dffb9ffffff"]

/-- Packed bitset 51 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask51 : Nat := sunMask% [
  "g59/dg59/dg22/bg11/bfffffbg11/bfffffbfffeg17/eg44/bffeffbg11/9fffffffefffffefff9g13/ef",
  "ffdfffffbg13/dfffbg11/dg19/dfffdg11/bg13/dfffdg49/dg35/dffbdffffffffeg15/dfffffdg27/bg",
  "13/efefafffefafffffffffefeg163/dfffb9dfffffdg17/dg10/dffffbbg10/bbffffbg12/dg23/dg127/",
  "dfffbffffffdffffbfdfffbcffffffdfffbg11/bg18/effffffceg34/cfffffdg29/efffffdg17/effeg17",
  "/eg17/edg24/dfffffdg11/dfffefdfffffdg23/efffffffefeg15/eg62/bg17/bg41/bg61/dfffbceffbf",
  "ffffbfffffffdfffbbffffbg23/bg32/efffffffffbg12/cffffbffffffcfffffffffeg17/efffefefffff",
  "ffefefefffeffbffffffffefeg19/eg143/dfffbfdfffffcfffbfffffag21/efefffffffffefafffffafff",
  "ffffffeg21/eg23/dg29/dg319/eg14/dg17/dg20/eg17/eg11/eg26/dg144/ddffffdg48/dg70/dffffff",
  "dg15/dfffffdg19/dg15/dg30/ddfffbffffffdfffffdffffbfffffffeg17/effag17/bg38/dffbffffff9",
  "ffeg21/eg27/bg21/eg33/efffbdg25/dg11/dg87/dg35/dg10/bdffffbfffffbfffffffffefffffefbg12",
  "/dg46/bg32/eg59/efffffffffbdg23/cfffffffffebffffffdffff9ffffedffffbbg16/bg37/dg22/dg17",
  "/dffffffdffffbfffffdg16/bbg42/"]

/-- Packed bitset 52 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask52 : Nat := sunMask% [
  "g54/bg59/bffffdg34/bg17/bfefffbfffeg17/eg27/efeg14/bfffffbg19/efffffefff9g13/cffffffff",
  "f9g13/dfffbfffffffdfffdg30/9ffffbg12/9dffb9g25/dg23/dg35/dffbdg24/9fffbg29/bg13/efefff",
  "ffefafffffffffefeg17/bg378/bg12/bffffbfffffffefffbg11/bg19/efffbffeg29/effbeeeg34/eg23",
  "/eg17/efffffeffeg11/eg87/efeg15/eg35/efff9g28/bg11/9ffffffdffffdg11/dg17/bg11/dg49/dff",
  "f9feffbg13/dfffb9beffffffefbg15/efbg27/efbbfeg268/9fffbg23/bfffffffffefafffffffffeffff",
  "fffafffffffffeg17/efffafeg51/dfffbfffffbfffffbg541/bg18/dg29/cg23/cg77/dg15/dfdfffffff",
  "ffdg29/dg30/9dg16/9dffb9ffffbffeg17/cffag13/bg39/bbbfffbf9ffff9g52/afffffeg12/bffefeg2",
  "5/efefbbafefbg26/dg11/dg82/ddfff9g18/9dffb9fffffffcfff9ffffffdfffb9ecffbg14/eeffffdefb",
  "bfffffffdfffdg12/efeffbedeg58/eg59/effffbfffffdg17/9fffbg12/bffffffdfffb9ffffafffffa9g",
  "16/bbg10/eg25/9ffffbg42/dffffbfdg21/bg34/bbffffff"]

/-- Packed bitset 53 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask53 : Nat := sunMask% [
  "g142/bg13/efffffffefffffffbfefffbfffeg17/eg29/eg16/deg14/9fffffffefffffffffdg13/cffeff",
  "fffebfffffffdfffffdfffbg11/dg16/effdg29/dfffdg13/dfffdfffffffdg23/dg35/dfffdffffffffeg",
  "15/dfffffdg13/efbg11/bg13/cfefffffffbfffffffffeg19/bg143/efdffffddfffffdg15/bbdfffffff",
  "ffefffffebffffffdffffdffffbbg11/dg16/eg139/eg10/bfffffbffffffeffffbg11/bg18/efffffffeg",
  "29/eg40/eg11/dg35/effeg12/dg30/dg11/efffffdfffffdg23/efffffffeg17/eg62/bg17/bg41/bg44/",
  "efffeg12/dfffbdeffbfeg11/dfffbbffffffffeg17/efbg27/efbfeeffbg13/efffffcg11/dfffffeffff",
  "fffefabg10/afffeg19/bbffffffffeg21/eg149/dfffffdfffbfefffffffefafffffbfffffffffefeffff",
  "fffffefffffffafffffffffeg17/efbfeg23/dg11/dg17/dg319/eg14/dg17/dg20/eg17/eg11/eg17/eff",
  "ffffffdg127/eeg15/ddffffdg12/dg10/ecffffffeg16/ceg11/eg17/eg39/dg22/dfdfffffffffbfffff",
  "ffdfff9g17/dg30/ddg10/dffffdfffffdg16/effffffffcffeg13/ddg41/eg12/eg27/efffffffeg13/bg",
  "21/eg29/efbg32/dg46/dg76/dffffbffffffdffefbdffffbdffffbg21/efbg12/dg46/ag23/bbfffffbfe",
  "ffeg53/effeg16/eg17/dg10/bfffffddffffdefffeffffffbg16/bg29/eg30/ddffffdg13/dffbffffffb",
  "fdg21/9g34/bfffffff"]

/-- Packed bitset 54 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask54 : Nat := sunMask% [
  "g138/dg25/dfffffffffefffffffcg17/eg27/eg18/dfffbg11/9fffffffefffffffffdg13/cg17/dfffff",
  "dfffbfffffffdfffdg152/dg15/dg19/dfbg11/bfffdfffffffffcfcfffffffbfffffffffeg17/dfbg143/",
  "ebdffffddg21/bbfffff9ffffefffffefffffffdfffffffffbbg11/dg12/efffeg138/beefffffffffbfff",
  "ffbg11/bg11/bg26/eg29/effffeeg23/dg10/eg11/dg11/efffffffffbg11/bfeffeg12/dg14/dg40/eg2",
  "3/effffffeg16/eeg29/cfffffeg21/dffff9dffffbg11/9g11/dg29/bg11/dg36/efffbbfffffffdfff9f",
  "effbg13/dfffb9feffffffcg17/efbg12/dg14/efbfeeg262/dfdfffdfffffffffbg11/efffdfbffffffff",
  "fcfafffffffffcfffffffafffffffffeg17/cfafefeg21/dfffbg11/bg11/bfdfffbfffffbfffffbg559/d",
  "dfffffeg11/dg11/cg23/cg77/dg15/dfdg17/dg21/dg14/dg15/dg11/dffffdfffffdg16/eddffffffeff",
  "eg13/dg42/eg149/dg11/dffffffdg27/dg37/dg25/afffffffdffff9ffffbffffff9ffffa9dfffb9ffffa",
  "g15/efffffffabg11/dg12/efefffefeg19/bffffffbg22/bbfffffbfeffffffffbg47/affeg10/dfdfffe",
  "fffbbffffbbg17/bffdffddffffdffffafffdfbbg16/bbg156/"]

/-- Packed bitset 55 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask55 : Nat := sunMask% [
  "g132/efffffeg17/efffffffeg27/efffffffeg17/efffefeg27/eeffffcfffafdfffffdeffbfeffffdfff",
  "fbfddffbffdfffdfeffebfffffffdfffdddffbbg11/dfeffafdg15/ag14/effeffffffffddffdg13/dffed",
  "fffffffcfffffcfffffcefeffffffffdffefffffffffcffffeg21/dg26/dg17/cfag15/dfffffcfafefdff",
  "fffdfbfffffffffcfffffefffefcg151/efdfffffdfffffdg15/bbdffff9fffffdffffebffffbfdffffdff",
  "ffbbg11/dffffffdg11/dg21/efffffag11/bfffffb9ffefbg12/dffffebffffbg11/bbg20/eg13/ag19/e",
  "g10/bffffffeffffbg11/bg14/eg11/eg17/effbffeg35/dfaffffffffeffffffffbffdg15/dfcffebfcff",
  "bffffffbfeffbfffffffffdffdffffffffdg33/efffffdfffffdg23/eefffffeg10/cfffffdg23/cg39/bg",
  "17/bbg90/eg12/dfffdfeg16/dffffdfdfffdfffffffddfffcddffdg17/dffffffdg11/eg35/dfffffffff",
  "b9ffefabg20/dfbfffcffddfefbbffffffffcfffffeg19/eg145/dfdfffdfffbfefffffffcfafffdfbffff",
  "fffffdg15/dfffafffffffffcfffffefag37/dfffbfffffffdfffbfffffbfffffbfdfffbg47/bfdg11/dg2",
  "65/dffffffffbg11/9g11/bffffffffdffbffcg11/eg11/efffffeffbg17/dg144/ddffffdg12/dffeffff",
  "fffedfffffdffeffdcfaffdffffddcfafffffffffcg61/bg17/b9fdfffdfdfffbg11/bdddffbffffffffdf",
  "ffffffbg13/dfffbdg18/dg10/ddg12/dfffdfffffffcfffffdfffffeffefddg40/dg41/efffffffefbbff",
  "ffffeg19/effbffeg14/dffffbfefefffffffffeg30/dg18/dg10/dg16/ddffffdg25/dg31/efdfffeg11/",
  "bfefffbdffefaddfffbdeg13/efafffffffdfefbg17/afdfefffffffffcfffbg37/efffbfffffbbfffffbe",
  "eg16/eg27/efeg11/eg35/dfffffeffff9ffefffdfffffeffffdffdffbffefffffffffdfdfbg17/ebffeff",
  "fffffffefffag19/dfffefdfdff9feg11/ddfbffffffbfcfffdfffffffccfeffffff9feffabg13/effefff",
  "cg15/"]

/-- Packed bitset 56 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask56 : Nat := sunMask% [
  "g132/efffffeg17/efffffffeg27/efffffffeg23/eg37/ag23/bffdffbffdffffffffeffffffffdfffffd",
  "ffbg17/bg17/ag14/effeffffffffdg20/effffffffcg23/dffeg83/bg25/efffffffffbfffffffffeffff",
  "fffffefeg151/efdfffffdg21/bfdg15/efffffffdfffffffffbg31/dg21/efffffag17/bfffffbg17/eg1",
  "7/bg35/ag37/eg43/eg23/eg35/dg71/dg11/dg33/efffffdg29/eg17/cfffffdg23/cg39/bg17/bg104/d",
  "g22/dffffffdg46/dg57/bg33/cfffffefbfffffffffcg25/eg147/dfffffffbfefffffffefefffdg11/dg",
  "19/afffffffffcfffffffbg37/dg29/dg65/dg265/dg41/dg17/eg11/eg171/ddg20/efffffffedfffffff",
  "feffffffffdffffddefeg71/bg20/dg22/ddg34/dfffbg19/dg36/cg16/ddg40/dg41/efffffffefffffff",
  "ffeg25/eg19/bfffefffffffffeg30/dg29/dg17/dffffdg25/dg37/eg17/bfffefafffffbg27/efbg17/b",
  "fffeg61/bg109/eg11/dfffffefffffffdg19/bg21/efffffffffefffbg23/efdfdg19/bffffffffcg48/c",
  "g15/"]

/-- Packed bitset 57 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask57 : Nat := sunMask% [
  "g132/efffffeg17/eg95/efffffcfffefffffffdefffffffffdffffffdffffffdfffdffffebg11/dddfffb",
  "g18/dg15/eg14/effeffffffffdfffdg13/dffedfffffffcg23/dffeg36/dg44/dfbg15/dfffffffffefdf",
  "ffffffbg19/efdg151/efdg11/dg15/bbg11/dffffebffffffdffffdffffbbg30/dg21/efffffeg18/dg17",
  "/dg58/eg30/bffffffeg16/bg47/bg38/dg10/eg11/dg15/dg44/dg33/eg11/dg23/eg17/cfffffdg23/cg",
  "39/bg17/bg91/eg12/dfffffeg16/dffffffdg46/dg11/eg35/dg10/dfffffbg30/dfffbbg186/dfffbfef",
  "ffffffdfafffdfbfffffffffdg15/dfffag17/bg37/dg11/dg17/dg65/dg265/dg41/dg202/dffffdg12/d",
  "ffefffffffedffffffffeg13/ddffeg71/bg18/dfdfffffffffbg11/bddg34/dfffbdg18/dg10/ddg24/cg",
  "16/dg41/dg41/efffffffffbg53/bg44/dg18/dg33/dg25/dg37/eg11/bfffffbdffffadffffbdg28/bg17",
  "/bg65/bffffffffeg94/dfffffeffffdffffffdfffffeffffdffdffbg16/bg18/bg40/effffff9feg11/dd",
  "fbffffffbfcfffdg17/9feffabg20/dg15/"]

/-- Packed bitset 58 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask58 : Nat := sunMask% [
  "g132/efffffeg17/eg35/eg59/eeffffcfffaffffffffeg14/bfddffbffdfffffeffeg13/dg21/bfdg15/a",
  "g14/effeffffffffdg17/dffeffffffffcfffffcfffffeg98/ag23/bg31/eg155/dg27/bg25/dg29/dg11/",
  "dg21/efffffeg41/eg53/eg19/eg17/eg103/dfeg41/effeg36/dg33/eg35/eg17/efffffdg23/cg39/bg1",
  "7/bg104/dfffffeg16/dffffffdg16/eg87/bg33/dg191/dfffffffbg15/dg49/bg37/dfffbg11/bg11/bf",
  "dfffbg47/bg13/dg531/effffffffdfffffdffeg13/dfdg73/bg17/bffffffffdg16/dfdg33/dfffbg19/d",
  "g36/eg11/effefdg41/dg41/efffffffffbfffffffeg45/bg44/dg18/dg10/dg22/dg25/dg31/efffffeg1",
  "7/bfffffafffffbg47/bg17/bg47/bfffffffeeg100/eg11/dfffffeg23/dfdg37/bg23/efffdffffeg23/",
  "dg11/effeg33/dg15/"]

/-- Packed bitset 59 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask59 : Nat := sunMask% [
  "g156/eg65/eg29/efffffdg11/deffffeg11/ddfffffdfffffeffeg37/dg15/eg165/dfag27/dg27/efdg1",
  "53/dg11/dg15/bg25/dg63/eg24/dg17/dffffeg91/eg16/bg47/bg38/dfbg17/bg18/dfcfffbg11/bfeg2",
  "4/dg45/dg23/eefffffeg10/cg29/cg39/bg17/bg104/dfffffeg16/dffffdfdfffdg42/dg57/bdfffffbg",
  "35/bg186/dfffbg11/bfffdg49/bg37/dfffbfffffffdfffbg11/bfdfffbg47/bg529/dg15/effffffffdf",
  "ffffdffeg89/bg17/bdfffffffdfffbg11/bg40/bdg18/dg11/dg16/dfffffffeg16/dg83/efffffffffbb",
  "g29/bg22/bfeg42/dg18/dg27/dg31/dg31/efdg17/efffbfffffaddfffbdg46/bg17/bg41/bfffffbffff",
  "fffeeg46/eg47/dfffffeffffdffffffdfffffeffffdfffffbg35/bg16/bg19/dg12/eg21/bfdfffdg19/e",
  "fffbg20/dg15/"]

/-- Packed bitset 60 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask60 : Nat := sunMask% [
  "g126/eg29/eg17/eg71/cdg10/dg11/deffffcffffdffffffddffffecfffdfcg15/dfdfffbfffffffdfffd",
  "g19/dg132/dg21/deg12/dfaffffffffeffaffddfffffffffcfdffffdffbfffffffeg19/dfaffdg140/abd",
  "g11/dg15/bbfffff9ffffedffffabffffffdffffdffffbbffffffcffffdg16/efffffbfffffffffdffffff",
  "fefffdg20/dffffffffdffffdffedffdg11/dffdg32/dfeg14/effffeefffbg11/bfeffffeg16/bg18/eff",
  "ffffeg35/eg24/dfbffffffffeg11/dfffffddfb9ffffbdfcfffbg11/bfeffag12/dg14/dfag13/dg23/de",
  "ffffdg17/eefffffeg10/cffffffeg10/dg19/dg25/afffffbg23/eg11/bg23/ag29/ag19/efffbbffffff",
  "fdfff9feffbfcg11/dfffb9fdfffdg19/effbfffffffccfffdg14/dfbfeeffbg13/eg16/9dfffffcffffdf",
  "ffffbg10/bdg22/bbffffffcg23/eg141/efdfdffffdffffffffbg11/affddfbffffffffddfafffffffcff",
  "ffffdffafffffffcdg18/dfafefffeffffffffdffffffffbfdfffbfffffffdfffbfdffffffdffbfddffbff",
  "fffbffdffbg14/dffbg285/dg35/dfffffdg11/dg11/dg35/dg154/dffffdg12/ddfffffffffedfffffddg",
  "16/dg10/cdg18/dg25/bbg16/bg14/dffbdfdfffdfdfffbg11/bg12/ddfffdg14/dfbffdffbdffffffdg11",
  "/dg10/dg16/eddffffffeffeffeg10/dg42/effedffffffcg10/bg12/dfffffefffffffffbbg10/bfffffb",
  "g12/bg12/cffffdg16/bg32/dg10/dfffffffdg27/dg37/dg25/afdg10/9ffffbfefffffffffa9dfffb9ff",
  "ffag23/abffffffeg23/eg21/bg14/effbg11/afffffffeeffefffffbg17/afffffffeg21/afeeffafffff",
  "fffedfffeeffbbffffbfffffffdeffffefffffffdffdddffffeeffadfddfbbg16/bbffffffdg21/efecffa",
  "dg18/dg10/ddeg11/ddfbffffffbfcffedfcffeg14/cffabffffffdcfffdg16/afffffff"]

/-- Packed bitset 61 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask61 : Nat := sunMask% [
  "g126/eg29/eg17/eg71/cdg10/dg11/deffffeg11/ddfffffdfffffcg17/dg35/dg132/dg35/dfbg11/bff",
  "fdfffffffffefdfffffffbg27/dfbg143/efdg11/dg15/bbfffff9ffffedffffebffffffdffffdffffbbg2",
  "8/eg23/eg24/dg16/edg52/eg43/eg16/bg18/eg67/dg10/eg11/dg15/dfcfffbg11/bfeffeg27/dfeg13/",
  "dg23/dg23/eefffffeg10/cffffffeg30/dg67/bg53/bg19/eg12/dfffffeg16/dffffdfdfffdg54/eeg34",
  "/dg16/bg10/bg23/bbg190/bg11/bfffdfbfffffffffdg19/bg27/dfbg25/dfffbfffffffdfffbg11/bfdf",
  "ffbfffffbg309/dg101/dg154/dffffdg12/dg10/edfffffdg17/dg30/dg62/dfdfffdfdfffbg11/bg32/d",
  "ffffdfffdffffffdg11/dg27/edfffffffeg16/dg42/eg149/dg18/dg27/dg37/dg25/efdg15/bfeffffff",
  "fffaddfffbdffffbg23/ag31/eg51/bfffffffeeffeg53/efeeg12/dfffeg17/dg13/dffddfffffefffadf",
  "fdffbg16/bbg28/eg25/dg24/ddfbffffffbfdfffdg19/dg32/bfffffff"]

/-- Packed bitset 62 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask62 : Nat := sunMask% [
  "g247/dg41/dfffffcfffffdg29/dg156/dg35/dfbg11/bfffdg11/dfffffffbg27/dfbg143/ebg28/bbfff",
  "ff9ffffefffffeg17/bbg28/eg140/eg15/bg23/bg61/eg24/dg40/dfffbg11/bfeffeg12/dg14/dfeg62/",
  "eg23/eg30/dg145/bbfffffffdfff9ffffbg17/b9g25/effbffffffffcfffdg16/bffeffbg84/bg176/dg1",
  "3/bg11/efffdfbfffffffffdfag17/ag27/dfag41/bg11/bfffffbfffffbfffffbg303/dg101/dg154/dg1",
  "7/ddg10/dfffffddg47/dg26/bg31/dfffdfdfffffdfffbg29/dg14/dffffdfffdg46/edg67/eg168/dg65",
  "/dg25/ag12/9ffffbg11/abffffb9ffffag23/eg53/bg29/bffffffffeffffffffbg47/affeffbffffffff",
  "fdfffffffbbg26/dffdg10/afffffbbg16/bbg156/"]

/-- Packed bitset 63 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask63 : Nat := sunMask% [
  "g247/dg41/dfffffdfffffcg53/dg168/dfag11/bg15/dg35/dfbg143/bg29/bbfffff9fffffdg17/dffff",
  "fbg173/bg122/dfbg35/bdfcfffbg11/bfeg30/dfag62/efffffeg48/dg121/bg32/dg27/dfdfffdg19/eg",
  "35/eg51/bg10/bg24/bg190/bg11/bfffdg59/dfbg41/bg11/bfffffbfffffbg375/dg35/dg184/dfffffd",
  "g48/dg43/bg17/bdfffffffdfffbg11/bg32/dfbffdffbdg46/edfffffffeg59/eg168/dg65/dg25/eg17/",
  "bg11/a9ffffb9g29/bg52/bg29/bffffffffeffeg53/effeg11/eg36/dffdfdfffffeffadfdfffbg17/bg3",
  "1/effag54/bfdffedg19/efffbg28/efffffff"]

/-- Packed bitset 64 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask64 : Nat := sunMask% [
  "g247/dg41/dfffffcfffffcg186/dg35/dfbffffffffeffbfffdg11/dfffffffbg27/dfbg180/9g29/bg29",
  "6/dfbg27/dfbffffffffeg17/effag27/dfag62/efffffeg194/bbfffffffdffffffffbg18/9g25/effbg2",
  "7/dfbffeg87/bg181/dffffffffbg11/bffddg10/dffbg17/bg27/dfbg14/dffffffffbg17/bffffffffdf",
  "fbffdffbfffffbfffffbg17/bg285/dg35/dfffffdg23/dg35/dg172/ddg10/dfffffddg47/dg26/bg16/b",
  "g17/bdfffffffdfffbg44/dfbffdfffdg46/eg68/efffdg164/dg65/dg25/ag17/bg11/afffffb9g28/eg5",
  "3/bg17/bg11/bffffffffeffffffffbg17/ag29/affeg12/dffffeffbbg26/dg10/effafffffbbg16/bbg3",
  "1/cfffdg120/"]

/-- Packed bitset 65 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask65 : Nat := sunMask% [
  "911151fffffff7f7331f9111fffffff3f3111539fff33ff337bf7b111313f11f91fffffff111f1g12/1199",
  "19g12/1f11113f19f1ef2266ff99fdffffff5f11155f1915fffa9c6f22ffff94f5ff191f4f0206ff0f8cff",
  "ffff4ff8f4g12/4fc01g13/4ff0046f00f48082f031d3f137b3f31fd3f9fffffffafaf802a2f0f2b6f3f1f",
  "bf94882f6f18ff2ffffff018ff0g13/4a2f0g12/0f92f4ffffff919151b999f93733331f1ff1111f11f3f3",
  "11fffffff19ff5ffffff99bbdff11f95ffffff5f11f1g12/55df55g12/1f3111fd9b99800f4c3f1ff5263f",
  "27ff1f15111f95faff9c113ff5f05ff7f11f3d00ff07f54fd4ffffff090ff4g12/2aaf36g12/1f0f85241f",
  "1cg120/8ff040bff3f1fffa629ff1199ff591fff2109ff0f0fff4f19ff9198ff202ffffc4ffffff9ff1f3g",
  "12/aff232g12/8ff000aff812g120/e263f27377f3eefaff7f73f3fffbfbf2f2f26662f2f276f3777ffbff",
  "fffffb6ff2fffffff766f6g12/62e2f2g12/6f62f2eeeffa9111513333ffffffff1f131f111111faf210ff",
  "fffff154f91119199d9bfbf1fff0ffffff0101f1g12/0f9110g14/000f3f1151f0006ff311fff6f32fff51",
  "1ff11f1ff2ff1ff131fff014fff1fd1ff00a0ffb2f8ffffffff5f0g15/5905g15/c8aff4401f890844ffff",
  "ff77fee61f1939119911f3fa190138f0f91cf1111f59f10a02fb8f88ffffff0f08g32/0f080f250f1fafae",
  "ebfdddfdafbeab9f9df9999d99fafe998cacfff8fdf9d99f9988cecbf98f8bffffffcddffdg12/888c99g1",
  "2/8f8f89ac8e9ba222f23333f32632f21f11f31111fbf2f2fa0020f2f676f7ffffff0602f3f10ff2g24/04",
  "80f2g12/0f00f22500f2800040ffffff2fb2223f9111555555f2ff102020f0fffcf9911f19fffffff30f80",
  "ffffffff00f0g12/00c010g12/0ff001f400149888ec3111f52632661f1135f11135fff23488a8fcf056f5",
  "311f3d401226f10fa5ffffff0301f4g12/4fc034g12/0f002c240f349004ff3115ff26762f5f153f33773f",
  "f2f63f113dfff015ff11fd3f04062ffb3faffffffff11cg14/01853g13/4f446f35153fb3f37f33f3ff36f",
  "a2f1ff31f99fb9ffefe5f90f2fff0f6ff11fb1f10f20ff1ff8fffffff55f6g14/14fa3g13/5ff64f34f21f",
  "ff115ffffff1ff3222ff1f13fff999fff214ff20f0ff14f1ff3959ff0303ff4fc4ffffffff00f8g14/8011",
  "g14/1111ff0010g120/b2f2fa31f1f17732f3ffffff31f1f9f6f6f43030f0f014f13119f93412ffff5ff8f",
  "fffff3158f2g12/30b0f0g14/10f47590f0ffffff3111f1f6f2f21f51f11151f1f2f2f00020f0f89cf9191",
  "9f92002f2f10ff4ffffff0100f2g12/8f80f0g12/4f44f4fc00f0880f40fffffffeff63ffffff191f51faf",
  "f58082ff0f89ff9f91f5d880fc2f9fff0fffffff9g16/088f50g12/0f0f403d1f51ffffff3115f5ffffff1",
  "f1111111f13fff21000f3f1ff14f11f3919000203f10ff0ffffff1111f1g12/618010g18/240011af0061f",
  "fffff2f3223ffffff1f11f1fffe5d0f21f1ff34f91f1919ff0203ff0f81ffffff0f00f3g12/0f9011g12/0",
  "f00f7af8899f1f1f37333f37f33f35ff1f3ddfdfff3f3fb5131f3ff15f35119fbf99bfbf33ff3ffffff5f9",
  "1f3g13/bbffbg12/5f11f3f733f39c88e9b99ffdaebaab9f9999999999fefa9988b9f9fc9df9999999888b",
  "8bfddfedffffffcdcdfdg12/a88899g12/afaaabedccdff745d4fffffff733b2ff1159f91911f3f290f1ff",
  "f0f1f4f1f1191bf10202f1ffaffffffff140f0g14/9111g14/0800fdff92a676623715f1aebeaa3f373315",
  "1513f6f6102637f2ff1df1153d19f49602f73fa2g24/049412g12/8f1404241410g120/"]

/-- Packed bitset 66 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask66 : Nat := sunMask% [
  "911151fffffff7f3331f1111fffffff3f3111131fff337f3333b3b111313f11f91fffffff111f1g12/1191",
  "11g12/1f11113f11f1ef2266ff99fdffffff5f11155f1115fffa9c6f22ffff14f5ff191f4f0206ff0f84ff",
  "ffff4ff0f4g12/4f801g13/4ff0046f00f48082f03193f137b3f31f93f1fffffffafaf800a2f0f2b6f3f19",
  "bf90082f2f18ff2ffffff018ff0g13/0a2f0g12/0f92f0ffffff911151b999f93733331f1ff1111f11f3f3",
  "11fffffff11ff1ffffff99bb9bf11f91ffffff1f11f1g12/55df55g12/1f3111fd9b99800f443f1ff5263f",
  "27ff1f15111f15faff9c113ff5f01ff7f11f3d00ff07f54fd4ffffff010ff4g12/22af36g12/1f0f05241f",
  "14g120/8ff040bff3f1fff2229ff1119ff111fff2109ff0f0fff4f19ff9198ff202ffffc4ffffff9ff1f3g",
  "12/aff232g12/8ff000aff012g120/e263f27373f3eefaff7f73f3fbfbfbf2f2f26262f2f276f3737bfbff",
  "fffff36ff2fffffff766f6g12/62e2f2g12/6f62f2eeeffa9111513333ffffffff1f131f111111f2f210ff",
  "fffff114f1111919999bfbf1fff0ffffff0101f1g12/0f9110g14/000f3f1111f0006ff111fff6f32fff11",
  "1ff11f1ff2ff1ff131fff014fff1f91ff0020ff12f8ffffffff1f0g15/1901g15/88aff4001f810840ffff",
  "ff777e661f1931111911f3fa110138f0f11cf1111f19f10a02f10f80ffffff0f08g32/0f080f250f1fafae",
  "ebfdddfdafbeab9f9df9999d99fafe9988acfff8fdf9999f99888e8bf98f8bffffffcddffdg12/888c99g1",
  "2/8f8f89ac8e9ba222f23333f32632f21f11f31111f3f2f2f20020f2f676f7ffffff0002f3f10ff2g24/00",
  "80f2g12/0f00f22500f2800040ffffff2f32221f1111555555f2ff100020f0fffcf9111f19fffffff10f80",
  "ffffffff00f0g12/008010g12/0ff001f400109888ec3111f52632261f1135f11135fff23488a8fcf016f5",
  "111f3d001226f10fa5ffffff0101f4g12/0f8034g12/0f0024240f349004ff3115ff26362f1f153f33373f",
  "f2f63f1135fff015ff11fd3f00062ff33faffffffff114g14/01853g13/4f446f35153fb3f37f33f3ff36f",
  "22f1ff31f99fb9ff6f65f10f2fff0f6ff11fb1f10f20ff1ff8fffffff55f6g14/10f23g13/5ff64f34f21f",
  "ff115ffffff1ff3222ff1f13fff999fff210ff20f0ff14f1ff1919ff0303ff4fc4ffffffff00f0g14/8011",
  "g14/1111ff0010g120/b2f2f231f1f13732f3ffffff31f1f1f6f6f43030f0f014f13119f93012ffff1ff0f",
  "fffff3110f2g12/30b0f0g14/10f03510f0ffffff3111f1f6f2f21f11f11111f1f2f2f00020f0f89cf9111",
  "9f90002f2f10ff0ffffff0100f2g12/0f80f0g12/4f44f4f400f0880f40fffffffe3f63ffffff191f51faf",
  "f50082ff0f89ff9f91f59080f42f9fff0fffffff9g16/088f50g12/0f0f403d1f51ffffff3111f1ffffff1",
  "f1111111f13fff21000f3f1ff14f11f1919000203f10ff0ffffff1111f1g12/018010g18/2400118f0061f",
  "fffff2f3223ffffff1f11f1fff6550f21f1ff14f11f1919ff0203ff0f81ffffff0f00f3g12/0f9011g12/0",
  "f00f3af8899d1f1f37333f37f33f35ff1f3ddfdfff3f3f35131f3ff15f35119fbf99bfbf33ff3ffffff5f1",
  "1f3g13/bbffbg12/5f11f3f733f39888e9b99ff9aebaab9f9999999999fafa9988b9f9f89df9999999888b",
  "8bfddfedffffffcdcdfdg12/888899g12/afaaabedccdff54554fffffff73332ff1111f11111f3f210f1ff",
  "f0f1f4f1f1191bf10202f1ffaffffffff100f0g14/9111g14/0000f5ff12a636623515f1aebeaa3f373315",
  "1513f6f6102637f2ff15f1153d19f41602f73fa2g24/049412g12/0f1400241410g120/"]

/-- Packed bitset 67 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask67 : Nat := sunMask% [
  "bffffbg10/bbg15/bff9ff9fffffffbfffffffffbbfffdfb9ffffffffdbf9g12/dff9bg13/dfd9f9bfdffd",
  "fffffffff9g23/abfefeaffffdffdfffbbfefdaafffcfadg24/cfe8g14/cffcedefefffedcaf9fddffbfff",
  "bg15/efaffeeeaf9fefffffdfbf9ecdafffdcffbffffffeddff9g13/dfbf9g15/bg14/bfd9fbbffbbbffff",
  "ff9dffb9fffbfffffffffdfffdffffffbdfbg14/dfdbfdg12/dg24/ddffdffffffffdfffag11/ddffbffef",
  "fff9dfffffcdfffffffbfecffaffddfffffffff8dcg15/aeefbg13/dfdfbffddg374/bfefag11/bfbfffef",
  "ffeebfbg50/eafbg15/afbfeefffbffbfbbffbg17/bfbfefag14/bfffffbffbfffffffbffffffefebfbg12",
  "/affbfbg15/bffbfffffffc8efffdfffffffbffffffffdffbffeffbffdfbfffdfffffdffbffcdfffffefaf",
  "fffffffdfeg15/df8g16/d8fffccfff8fc8g11/eg11/9fbfffafffffaf9ffdfffdfdffdffffffffcff9g54",
  "/afeffbffffffaffffbfffffffdfff9feffff8ffffffcfffdffdff9aefffffdcffbg24/8dfff9g12/dffff",
  "9fccg125/dce9fffffffffbabfffffffdfdfdfeffbffcfcfdfffffbfddfb9g10/a9ffffffffdaf9g15/8bb",
  "g15/cedfcdffdffffffbdfdffbg12/dfdfffffebf8cecfffffffffddfbfffffffffcfafffffff8fcg15/cf",
  "ecbg15/dcafafcg123/bffbffffffffbeffafffffffddfffffefeff9cfbfffcffffffffbfbdfbbffdffeff",
  "fffffdffeg15/cg16/dffeffbdg375/bfefefbfffffffdfdfdfeg11/cfff9fffffffcfefffdfffdg27/cf9",
  "g15/cfdfffffd8ddfedfffffffeg10/bffffffefffffcfffdfffffffddffdfcdfeffdfffdfffffffdg34/c",
  "fdfefbddfffffffffbdfdg14/9dffbbfffabfacfbf9fffffb9ff9f9fcfaaffdfff9ffffff9dfbfdg13/dff",
  "b9g18/bfffffefcdedffffffaffbabg18/afe9f9fffffb9fd9b9ffdbbfffdfefffffffffcbfbg12/8ff9b9",
  "g12/cfd9ffafcg28/dfdffffffffddffffffdffffdddg22/dg33/dfddfffffffffdffe9bfffffaeffaffff",
  "fff9dffb9feffbf8cfff9fcfff99dffb9ecffaffdffedfffffffdg16/adffb9g12/efffabedfffffffdfdf",
  "ffffffffbbg10/9b9fffabffffffdfffff9fff9bbg10/ag12/dg33/8a9ffffffaffeefffddfbaffeabffff",
  "ff9ffdbbffffbfbffffbffdff9dffdb9ffdeafffffabg24/cffcbbg18/ag125/"]

/-- Packed bitset 68 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask68 : Nat := sunMask% [
  "g17/bg29/bg17/9g11/bg12/dg17/dffffbbffffdg34/bg17/bfefffafffffeg25/dg21/eg12/bfffffbg1",
  "9/efffffefff9feg11/efffffdfffbg25/dg52/ddfffdg13/dfffdg67/dfffdg12/ag11/dfffbg29/bg13/",
  "ag35/dfffbg378/bfeg15/bfffffffefffbg71/bfefffffffffbg25/eg33/bg11/bg67/dffbffeffbffdff",
  "fffdffffffffbffeffffffffag26/dg23/cffff9g28/bg11/9ffffffdffffdg11/9g66/affffbfffffffdf",
  "ff9feg11/cfffffffff9befffffdg46/dffffbfeg296/bg11/ag25/dg23/ag618/efffbfffffffdfffdfeg",
  "11/efffdg13/dfffdg29/dg23/dfdfffdg31/dg23/dfffdg49/dg10/bdg16/9dfffbfffffffefffffffffb",
  "fffffffeffeffdg10/bg18/dfffdg18/bfffffeffffdffffffbffffbg30/9fffb9g10/eg12/bg36/ag30/d",
  "g11/dg70/dg12/dfff9ffffffbeffbfffffff9fffb9fffffffcfff9fcfff9dfffb9feffbffdfffdg29/dg1",
  "2/effffbedg33/bg17/bfffffbg70/eg11/bbg10/bfffffbffffffbfffff9ffffb9ffffafffffabg174/"]

/-- Packed bitset 69 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask69 : Nat := sunMask% [
  "g255/bg17/bfffffffbfffffffffbfbg41/bg172/bg25/efffbg13/ag21/bg17/bg487/bffbfbbffbg17/b",
  "g20/bg16/bg11/bg17/bg15/bffbffffffffbg30/bg17/bg11/bg55/effbg29/bfffffffbg23/bg83/bg13",
  "/efffffffffbaefffffffffbg29/bg17/bfeg139/bag17/bg12/bffffbbg10/abg46/eg13/bg45/bg11/af",
  "ffffffag21/bg19/ag141/eg35/bfffffbfffffeg428/eg33/bg47/bg24/bg12/eg10/bg30/effeg49/eff",
  "fefbg11/bg17/bffffbfffbfffffffbfffffbbffbfbg18/bg22/bg18/bfffffeg15/ag31/bfffbg11/eg49",
  "/ag138/effbg11/bbg11/bfefffbffffbbfeffbg35/bg17/bbg21/bg11/bg19/bfffffbg57/bg12/eg11/a",
  "g11/bfffffbffffffbfffffbffffbbffffefffffbbg28/bbg144/"]

/-- Packed bitset 70 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask70 : Nat := sunMask% [
  "g156/efeeffffdffdg14/cg45/effeg11/afbfdfffbg21/bffffeef9fefffffdfbfdecfffffdeg10/dg17/",
  "dfffdg15/bg136/dfffbg15/bg15/dg13/afffdfffffffffafcg17/eg17/dfbg378/bfefbg13/bffffffff",
  "effbg69/afffeeffffffbfbfffbg55/bffffffffebfbg33/bg10/dg22/dg11/dfffffdfffffdfffffcg35/",
  "dg18/dffffdefffbff9g25/bg11/9g78/afeffbffffffaffffbfffffffdfff9ffffffaffffffcffffffdff",
  "9befffffdcffbg29/dg17/dfeg271/dffffffbfafedg10/dfbfffffffffcfafffffffefcg17/eg17/ddafa",
  "feg628/dfdg15/cfffdfffffffcfffffdg31/cfdg15/cfdfffffffddffdg43/dfffdfdfffffdg48/dffffd",
  "g13/dg85/dg169/dg11/dffffffdffffddg59/dg10/dfff9fffffffeffag11/b9ffffbffdfff9fefffffdf",
  "fb9fcffaffdg53/dg19/bbg11/bffffbg13/bfffffbg10/bg46/bafffffffbfffffffddffafffbbffffffb",
  "fffffffffbfbffffbffdff9ffffbbffffafffffbbg27/cg146/"]

/-- Packed bitset 71 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask71 : Nat := sunMask% [
  "g167/dg10/efffffedg42/efffefefffffeffefffffffbg21/bfffffff9fffffffffbfdeg17/effffbg33/",
  "bg156/bffffffffdfffffcg11/effbffdg10/eg21/bg17/bg380/efag13/bg81/ag11/bfbfffbg55/bffff",
  "fffffbfbg33/bg11/bg12/bffffffffdffffffffbffdfbfffdfffffdffbffeffffffffag26/dg19/dfffff",
  "fffeff8g11/eg13/bfffbfffffaf9g103/dfff9ffffffaffffffcfffffffff9bffffffdfffbg24/bdfffdg",
  "19/eg139/bag17/bffdfcfdg10/bg11/adg60/bffdg15/dfdffffffffbffdg12/bg11/afffffffbg20/dbg",
  "19/bg125/bffbfffffffffeffeffffffffdg10/bdfbfffcffffffffbfbfffbfffffeg10/eg15/dg19/effb",
  "g390/dfdg19/9g13/dfffdg27/dg17/cffffffffadfffdfffffffeg10/bg30/effeffdg46/efffefbg11/b",
  "g22/bfffbfffffbfffffffbfffbfbg60/bg21/bg19/bg15/bg37/bg23/bg54/dg71/dfff9bfffffffffag1",
  "1/b9ffffffbffffbfefffffdffb9feffaffdfffdg57/dg11/bbg10/dbg18/bfff9bbg10/ag46/9efffffff",
  "effefffffdffeffeag12/bffffbffffffbfffff9ffffbbffffefffffbbg27/dbg19/eg125/"]

/-- Packed bitset 72 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask72 : Nat := sunMask% [
  "g125/7g18/7g11/7g22/7g30/7g22/7ffffffeffffe7ffffbfff3g17/bfb7ffffafff7fbfffbfb7g17/aff",
  "ffbg17/bg12/7ff3g32/7ffff7g17/7g42/7ffff7g30/7fffffffffbfffffff7bffb7ffffff7bfff7fefff",
  "ffbffff7affb7fffff7ffffffeffffeg12/7bffb7g12/7fffbffeg485/bfbf33ff3g15/bf3b7fff3b3ffff",
  "fffff7fb3bffbffffffffbfff3fffffffbf3f3g15/7bbg15/3bf3ffff3fafbeffff7fffff3affffffffbff",
  "ffffffbg14/bffbffafffffbffag28/7g21/effffeffbg25/7fffbfbfbfbf2fffff33bfffbfffffffbfffa",
  "ffffffeg71/bbfffbfffffbaffffffefffbfbfffbfffffbfffffbg24/bbfffbg12/effffffefffbg135/3a",
  "g10/7f7ffffbbfff7f6fffffffbffbbfffffffbffa2g46/e7g12/3ff7g15/bfffffff7bfag15/bffeffeff",
  "bffafffffffag20/7bg19/aeg125/bg11/effeg20/bfffffeffffffffbffbffbffbg50/eg35/bg358/7f7f",
  "ff7fbfbfff3fffffbg13/bfff7fffffffff7g17/7f3g15/7fffffff3fbfff7fffffffeg10/3bfff7g13/eg",
  "11/affeffbfff6g42/6fffe63ffff7fffffffff7g19/3fff3f3fff3f3fffff3fffbfbfffff3fffff2g29/3",
  "g23/3eg15/afffffff3g11/ag11/bfffbg11/eg25/3g17/6fffffag38/7g11/7f7g17/7fffffffff7f7g43",
  "/effebbfffffffffaffffffffbffbbffffffbffffbfefffbfbffbbfafffbg52/ag22/bbg10/bb7ffffbfff",
  "fff3fffffbfffbbffbfffffbffag12/6g15/7b3g15/beffffff2fffffffff7fbffffag11/bbffffb3fff7f",
  "3fffff3ffffbbffffe7ffffa2g48/eefff6g120/"]

/-- Packed bitset 73 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask73 : Nat := sunMask% [
  "g156/7g22/7g53/7g21/3g17/bfbfffffafff7g49/bg48/7ffff7g17/7g47/7g40/bfffffff7fffbffffff",
  "f7ffffffeg10/7effbg13/eg21/bg13/7fffbffeg487/bf33ff3g17/3f7fffff3fffffffff7ffbg16/3g29",
  "/bg15/3ff3ffff7fffbg30/bg17/bg11/bg55/effbg29/bfbfffff3ffffffbg16/ag78/bffffbfffffbbff",
  "ffffeg15/bg35/bg12/effffffeg139/3ag12/7ffffbbfffff6g10/bg11/a2g46/e7g12/3ff7g23/7ffbg1",
  "5/bg11/afffffffag21/bg19/aeg140/eg35/bfffffbg89/bg360/7fffffbfffff3fffffbg17/7g29/bg23",
  "/7g13/eg10/3ffff7g13/eg11/effeffffff6g42/6fffe67g14/7g19/3fff3fbfff7f3fffff3g11/3g35/3",
  "g24/eg15/afffffff3g11/bg11/bfffbg11/eg49/ag38/7g11/7g209/bbg12/7ffffbffffff3fffffbffff",
  "bg11/ag46/beffffff6g16/ag11/bbffffb3fff7f3fffff3ffffbfffffe7ffffa2g53/6g120/"]

/-- Packed bitset 74 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask74 : Nat := sunMask% [
  "g125/7g18/7g11/7g22/7g53/7g11/efffffffff7g17/bfbfffffffff7g49/bg15/7g32/7ffff7g65/7g30",
  "/7g17/7g11/7ffffffeg10/7eg16/eg42/eg487/bf37g20/3f7g15/7ff7g16/7g29/bg15/3ff3ffff3fffb",
  "g30/bg17/bg11/bg55/effbg29/bfffffff7ffffff3g16/bg78/bffffbfffffbfffffffeg15/bg35/bg12/",
  "effffffefffbg135/3ag12/7ffffbbfff7f6g10/bg11/a3g46/e7g12/3ff7g23/7g21/eg16/ag41/aeg140",
  "/eg35/bfffffbg53/eg500/eg10/3g18/eg11/efffffffff7g42/6ffff77g34/3fffbfbfff7f7fffff3g11",
  "/3g35/3g23/3g16/bfffffff7g27/bg100/7g11/7g29/7g179/bbg12/7ffffbffffff7fffffbffffbg11/a",
  "g29/b3g15/beffffff2g16/ag11/bbffffb3fff7f7fffff3ffffbfffffe7ffffa3g53/6g120/"]

/-- Packed bitset 75 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask75 : Nat := sunMask% [
  "g179/7g30/7g22/7g12/7ffffbfff3g17/bfb7ffffafffffffffbg20/eg22/bg15/3g156/bg14/eg11/eff",
  "bg13/eg21/bg17/bg490/bfb3ffbg17/7f7fff7f7g11/bg17/3g11/bg15/7g17/3ff3ffff3fffbg12/ag17",
  "/bg17/bffeffffffffag50/efffffffbg29/bfbfffbf2g30/eg71/bffffbfffffbaffffffeg15/bfffffbg",
  "24/bffffbg19/efffbg135/3ag10/7f7ffffbffffff6g10/bg11/a7g60/3ff7g23/7ffbg27/afffffffbg2",
  "0/7bg19/bg168/effffffffbfffffbg448/7fffff7fbg11/bg17/7g27/7f3g15/7g13/7fffffffeg10/bg3",
  "0/eg52/efffe63g14/7g19/3fff3f3fff3f3fffff3fffbfffffff3g35/3g23/3g16/bfffffff3g11/bg11/",
  "bfffbg37/bg23/bg38/7g91/bbfffffffffag11/bbffffffbffffbfeffffffffbffefffbg52/ag22/bbg11",
  "/b7ffffbffffff7fffffbfffbbg11/ag12/eg15/7bg16/beg16/7ffffffag11/bbffffb3fff7f3fffff3ff",
  "ffbfffffe7ffffb3g48/effff6g120/"]

/-- Packed bitset 76 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask76 : Nat := sunMask% [
  "g179/7g30/7g22/7g11/e7ffffffff3g17/bfb7ffffbfff7fbffffff7g40/bg15/3g153/bffbffffffffbf",
  "ffffefffffbfffffeffbg13/eg18/bffbg17/bffeg489/77g20/7f7fff7f7g12/7g16/7g45/7ff7ffff7g1",
  "6/bg17/bg17/bg11/bg88/bfffbfbf3fffffb3bg11/bfffbffffffeg71/bbfffbfffffbbffffffefffbg11",
  "/bg30/bbfffbg12/effffffefffbg135/3ag10/7f7ffffbbfff7f6fffffffbffbg11/a3g46/e7g12/3ff7g",
  "15/bfffffff7ffbg18/efffffbg10/bg41/bg126/bg35/bfffffeffffffffbffbffbffbg50/eg500/eg10/",
  "3bfff7g25/afffffbg46/effff73ffff7g29/3fffbfbfff3f3fffff3g11/3g35/3g23/3g16/bfffffff7g2",
  "7/bg100/7g11/7f7g207/bbg12/7ffffbffffff7g10/bg11/ag29/bg16/beffffff6fffffffff7ffffffag",
  "11/bbffffb3fff7f3fffff3ffffbfffffe7ffffb3g48/eefff6g120/"]

/-- Packed bitset 77 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask77 : Nat := sunMask% [
  "g158/eeffffdffdffdfffffffeg16/efdg14/eeg17/eefffeeffffaafbfddg11/dffdfffffffffbffffaaf",
  "dffbefffdfbfffcfffffdeg10/d9ffdg13/dbffdg14/bag130/8fffff9fffffbg13/bg15/dffffddffffef",
  "fbffddg10/d8g16/eefbg15/cfaffdg127/efbg15/dfdfffdf9fffffffffdfffffffbfffdf9g39/eg19/dg",
  "139/eg15/bfffbffffeg35/eeg15/efag16/eafffeeffffdf9f9ffbbg17/db9g13/dfdf9fddfbdfdfffbfd",
  "fff9g11/bg14/bfbdg14/c9afffb9fdffeeffffbfffffffbffffffffdffbfffffbfffffffffbefffdffbff",
  "cffffffffag10/eg15/dg18/cefffdeeffffc8g12/eg11/bg12/dffdcffffdg11/cfbfffffffffcg35/dfb",
  "fffefffffaffbffffffffbffbffdffffdfff9fffffffdaffffeffffffdff9fffffbffeffbg25/ceffdg14/",
  "8ffdfcffffffaffbffffffffbffbg73/dg23/dffffffaag10/bfag17/bffffeg12/bfffffffffefbg27/ea",
  "bg20/efafffffffffd9fffffbfefffddfffdfdbfffffbffffffffdfffffddfbffffffffdcfag10/dg16/ef",
  "bg15/8dafffag126/bg21/dg11/dfbfffcfefffffffffcfffffdg29/cfbg17/efffcfaffff9g13/efffdff",
  "ffffffdfffbbfffbbfdffbefffffbfdffffffffcfedffffffffbbg17/bfdg14/bbbfffaag267/dfdfffffb",
  "fffffffffc9cf9fffffffcfffbfdcffdg26/a8fdg14/ccg10/aff9fffffffeffebg31/dfffdfcffebfdfff",
  "9g44/8fedfdfffdfffffffffdg11/dfdg21/dfdfffdg23/dfdg14/ecfdg19/efcfdg164/dffffddg59/dg1",
  "0/daef9fdbfffffbfaffffffdfdffb9ffffbfffbffffebffffdffb9fcffabfdfffdg44/aefffdeeffffddf",
  "dffffffffbfbg10/dbdfffbbffffffdfffcfdffd9bbfffffbffffafffffffffdcfbg32/99adfffffffffef",
  "bffddfffebfabfffffffdfffbffffbfffbfffffddf9ffffbffcffabffffbbg25/dfdbg20/cfcfdg120/"]

/-- Packed bitset 78 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask78 : Nat := sunMask% [
  "g158/eeg71/eg10/eafffdg25/bffffeafffffffffdfbfffcfffffdeg10/dg17/dg19/bg136/dg35/dg10/",
  "effbffddg10/dcg16/eefbg15/dfbffdg147/dfffffbfffffffffdfffffffbfffff9g39/eg19/dg139/eg1",
  "5/bffffffffeg35/eg35/eafffeeffffff9fdfffbg19/dg20/dffdg11/bg11/bg17/dg14/dbfffffffdg25",
  "/dg23/dfffffcg19/eg15/dg18/cefffdeffffff9g37/dg95/bfffffffdfff9ffffffffeg11/dff9ffffff",
  "ffeffbg25/cfffdg14/cffdfeffffffeg88/dg23/dg144/ddfffdffffffffbffffffffdfffffddfbffffff",
  "fffcfag10/dg16/efbg15/cfafffeg628/dg17/cdffdfffffffcfffffdcg29/ecfdg14/ceg25/bg31/dfff",
  "dfdfffffdfffbg44/dffdfdfffdfffffffffdg11/dfdg23/dg27/dg17/dfdg21/dfdg230/dg10/deffdg10",
  "/affffffffdfff9ffffbffffffffeffffffffb9fcffaffdg48/effffdeffffffdfdg10/bg16/bfffffffdf",
  "ffffdfffbfbg10/bg10/cg35/badg14/ddfffeffbbfffffffdfffbg14/dffdfffffffeffafffffbbg25/df",
  "dbg20/eg124/"]

/-- Packed bitset 79 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask79 : Nat := sunMask% [
  "g158/eeffffdffdg10/eg52/eefffefffffeeffffdg24/bfffffffdfffefffffbg10/eg11/dg20/dg15/bg",
  "136/dg19/bg15/dg10/effbffddg10/dcg19/bg17/bg380/eg15/bg44/eeg35/afffeeffffffdfdg21/dfd",
  "g15/dffffdg14/dg29/dg15/dg24/bffffffffdffffffffbg14/dffbffcffffffffag26/dg30/c8g37/dff",
  "dcffffdg11/cg11/dg62/bfffffffdfff9g13/effffffdffffffffbffeffbg25/dfffdg17/dfefffffffff",
  "bg11/bg73/dg44/ag17/bffffeg12/bg11/bg80/dfdffffffbffffffffdffffffdg11/cfag29/bg17/afff",
  "eg126/bg21/dg11/dfbfffcfeg45/dg19/efffeg408/ddf9fffffffdfffbfddffdg27/dfdg15/dg13/dfff",
  "ffffeffeg38/cffeffdfffdg46/eg16/dg41/dg41/dfdg265/dfff9fdffffffffag11/b9ffffbffffffffe",
  "g17/dfffdg57/dfdg10/bg10/dbdffffbffffffdfffcfdfff9bg11/ag12/bg33/9edfffffffffefffffdff",
  "feffabfffffffdfffbffffbg10/df9ffffbffcffefffffbbg27/dbg20/eg124/"]

/-- Packed bitset 80 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask80 : Nat := sunMask% [
  "g170/dg26/dg49/dg41/dfffffcfffffdg186/dg35/dg10/effbffddg11/dg19/bg15/dfag180/9g59/dg2",
  "96/dffdg56/dfeffffffdg25/dg23/dfffffcg59/dg45/dg95/bfffffffdg24/dff9fffffbfffffbg44/df",
  "fdfcg119/dg132/dg11/dffffdffffffffbffffffffdffffffdg10/dffbg29/bg15/dfbg650/ddg10/dfff",
  "ffddg47/dg26/bg31/dfffdfffffbfdfffbg44/dffdfdfffdg77/dg37/efffdg230/dg25/ag17/bg101/bg",
  "17/bffffffdffffffffdffffffffbffffbfffffffffdg35/dfadg246/"]

/-- Packed bitset 81 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask81 : Nat := sunMask% [
  "g159/eg18/eg16/efdg33/eefffeg36/bfffffbg11/bg59/bg136/dg19/bg15/dffffddfffffffbffddg10",
  "/ddg19/bg17/bg130/eg25/bfffffffffdg73/dg155/bg44/eeg40/effffffdfdg21/dfdg15/dffffdg44/",
  "dg27/eg12/bffffffffdffffffffbg14/dffbffcffffffffag26/dg19/eg10/ccg12/eg24/dffdcffffdg1",
  "3/bfffffffffcg62/bffdffffdfff9fffffffdg12/dffffffffbfffffbg29/dg19/eg95/dg44/ag17/bfff",
  "feg12/bg75/dg11/dffffdfdffffffbffffffffdffffffdg10/dffbg29/bg17/bg166/bfffefeg65/efffe",
  "ffffffdg13/eg16/bbffffbfdfffefffffbg10/dfeg30/dg15/bbfffeg298/dfffbfddg32/dg37/effebg4",
  "0/ebfdg50/edg57/dg43/dg271/dffffffffag11/b9ffffbg26/dg49/eg11/dfdg10/bg10/dbdfffbbffff",
  "ffdfffcfffff9bffffffbffffbg12/bg33/bedg246/"]

/-- Packed bitset 82 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask82 : Nat := sunMask% [
  "g131/dg23/dfffeffffdg11/cfc7g15/efdg16/dg16/ee7ffefffffcefcffdbf9g21/bf9fffbfdffbeffff",
  "fbffffcg17/8g17/bff9g15/bg136/1fffff3g10/bff9fffffdff93ffff85ffffddffffeffbffddfdfffff",
  "fff9cg16/bffbg17/9fff7g364/b7ff3ff77f7feg15/bfff7f3ff77f7fafeffff7g10/bg12/eefeg17/bg1",
  "7/6feeffafff5fdg21/5d5fff7d7fffffffffdffffdddg12/5g28/dg16/5dffffff7fa77fffb31fffeffaf",
  "fffffffdffffffff9ffff1fff93ffff9fd9ff87fcffbff8g26/dffdg16/dg10/4cf4g10/e6g15/bb9fb7af",
  "4ff5cffff5fdfffffffffdf8fffffffffdeg55/dfffffbfffffff9fff9fffff9fdbffffaffffffdfffffff",
  "fbfffffbg25/9bff9g19/efffbfb3ff3ffffffff3ff3g17/bffffffff7g11/5g34/dfff7g23/7g14/bfa6f",
  "ffffffdf5d5ffff9ffd70f4ffffffff5f9fffffffffdf85g62/b1g15/9f5fffff3bfffa9fff87fffff5fff",
  "f8dfaffbdfag10/bg18/bg21/eg124/bf7fffff7g15/dffdfffffdff9f2fff8feg15/bg11/dfeg15/dg19/",
  "6g10/dg13/eg11/dfffff9g17/dfffcfcfffffeg47/bfffeg124/bf6fef9f1fdg13/9f5fffffff5f9f0fff",
  "8g11/cfffffffffdfffffff9fafeg13/dfff5g15/0f4fffffefffffffdddfdg13/bf7f7fff7f9g19/95ff3",
  "f9dff5g26/bff1g15/5fffffffffa2ff2fffffffefff3fffffff9ffd1ffffddg13/bfffff8cfdaf9g50/d4",
  "fffff3fffffffd55f5g13/bffb3fff391f9f3f5ff3fffff79dff95f93g31/9bf91g23/3g123/7g29/7ffff",
  "7g10/d7dg13/7g55/cfff9f9fffdffffaffffffffbff99ffff9bfbfffffeffffffff9ffffffffdfffdg46/",
  "eg10/5g12/bg10/df5ffff93fffff5fffcfffff99ffffffeffffag12/ag16/bg16/9c5fffffffefff2ffff",
  "f7feffabg10/bbffffb3fffff7g10/bfffffe7ffffb3g28/b3g19/efff6g120/"]

/-- Packed bitset 83 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask83 : Nat := sunMask% [
  "g176/efeg57/efffffeg30/bg17/bffffeg17/eg36/bg153/bffbg26/effbg14/beg16/bffbg17/bg380/e",
  "g15/bg13/eg17/bg51/efefffag121/bfffffffbfffeffag17/bffffbfffffffffbffbffafffffbffag57/",
  "eg14/eg16/bffffffeg22/bg72/bfffffffbfffbg13/eg15/bfffffbg49/efffbg136/ag17/bffffffeg10",
  "/bg11/ag80/bffffffffbfffeffffeg17/bffag29/bg21/eg124/bg35/bfbfffeg17/bg92/bg77/bfffeg2",
  "98/bfffbfbg59/beg10/eg41/eeffefbg51/eg371/bfbffffffffaffffffffbffbbg13/eg92/bg17/bg16/",
  "bbg11/ag12/eg16/bg16/beg12/bfffffffeffabg10/bbffffbg17/bfffffefffffbbg28/bg20/efffeg12",
  "0/"]

/-- Packed bitset 84 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask84 : Nat := sunMask% [
  "g179/7g53/7g11/eg27/bfbg15/bg43/bg15/bg153/bffbffffffffbfffffag11/effbg32/bffbg17/bg51",
  "4/7f7fff7f7g29/7g45/7fffffff7fffffffff7ffffffag17/bg17/bg11/ag60/7g11/7g15/bbbfffff7g2",
  "2/bg72/bfffffffbfffbfffffbfffffffbg75/bg136/b6fffffffff7f7ffffbffff7f6g10/bg11/b7g63/7",
  "g15/bfffffff7fffffffffag11/afffffbg179/bg35/bfffffag17/bg92/bg77/bg274/7f7fff7fbg25/bf",
  "ff7g29/3g25/bfff7fffffffefff7fffffffbfff7g25/afffffbg51/7fffff7g29/3fffbf3fff3f7ffffff",
  "fffbfffffff3g35/3g23/3g245/bfbffffffffaffffffffbffbbg13/effffffffbg59/eg23/bg12/7ffffb",
  "ffffff7fffffffffbbg11/ag29/bg16/beg20/effabg10/bbffffb3fffff7g10/bfffffe7ffffb3g49/eff",
  "f6g120/"]

/-- Packed bitset 85 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask85 : Nat := sunMask% [
  "g178/eg16/eg35/eefffeg36/bfffffbfffffefffffbg59/bg153/bffbg26/effbg14/beg16/bffbg17/bg",
  "380/eg15/bg13/efeg28/eeg39/eeffag133/effag17/bg17/bffeffffffffag57/eeg12/eeg16/bg10/eg",
  "18/ag10/eg61/bfffffffbfffbg35/bg49/efffbfbfffbg11/bg118/bg17/bffffefeg10/bg76/bg15/bff",
  "fffffbbffffffffbg20/bg10/bg18/bg146/bg35/bfafffafeg15/bg13/eg35/eg24/eg17/bg29/eg47/bf",
  "ffeg268/bg29/bfffbfbg71/efffbg31/bfffffffffafbg57/bg367/bffffffffaffffffffbffbbffffbff",
  "bfffffeg92/bg17/bg10/efffffbbg11/ag12/ag16/bg16/beg12/afffffffeffabg11/bffffbg23/effff",
  "fbbg49/efffeg120/"]

/-- Packed bitset 86 in the quad geo6r07pos z certificate. -/
noncomputable def certificateQuadGeo6R07PosZMask86 : Nat := sunMask% [
  "g176/efe7g53/7ffeg257/bg10/bffbg26/effbg14/beg16/bffbg17/bg369/7ff3ff77f7feg15/bfff7ff",
  "ff7ff7feffffff7g64/efffag27/7f7fff7g31/7g45/7fffffff7fffffffff3ffffffag17/bffff3g12/bf",
  "ffffefffffag57/eff7g11/7g16/bfff7ff7ff7fffff7g13/bg72/bfffffffbfffbffffffffbffffbg75/b",
  "fb3ff3ffffffffbg29/7g50/7g23/7g14/bfb7g16/bfff73f6ffffffff7fbg12/7g63/bg15/bf7fffffbff",
  "fffffffb7fffff7ffffbg19/bg165/bfffffff7g27/bf3fffag17/bg49/7g42/bg77/bfffeg124/bfffefb",
  "g17/bf7fffffffffbf7fffag29/bfbg19/7g15/bfeg31/bf7fffff7g21/b7ff3fbfff7g26/bff7g25/b2ff",
  "7fffffffefff7g38/effffbg51/7fffff7ffffffff7ff7g27/7ffff7fffff7fffff7ff7g59/7g158/7g11/",
  "7g76/bffffffffaffffffffbffbbg13/eg92/bg12/7ffffbffffff7fffffffffbbg11/ag29/bg16/beg12/",
  "2fffffffeffabg10/bbffffbffffff7g10/bfffffe7ffffb3g29/7g19/efff6g120/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R07PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R07PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R07PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := certificateQuadGeo6R07PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo6R07PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo6R07PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo6R07PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo6R07PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo6R07PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo6R07PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo6R07PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo6R07PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo6R07PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo6R07PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo6R07PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo6R07PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo6R07PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo6R07PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo6R07PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo6R07PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo6R07PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo6R07PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo6R07PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo6R07PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo6R07PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo6R07PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo6R07PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo6R07PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo6R07PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo6R07PosZMask29
private noncomputable def m30 : Nat := certificateQuadGeo6R07PosZMask30
private noncomputable def m31 : Nat := certificateQuadGeo6R07PosZMask31
private noncomputable def m32 : Nat := certificateQuadGeo6R07PosZMask32
private noncomputable def m33 : Nat := certificateQuadGeo6R07PosZMask33
private noncomputable def m34 : Nat := certificateQuadGeo6R07PosZMask34
private noncomputable def m35 : Nat := certificateQuadGeo6R07PosZMask35
private noncomputable def m36 : Nat := certificateQuadGeo6R07PosZMask36
private noncomputable def m37 : Nat := certificateQuadGeo6R07PosZMask37
private noncomputable def m38 : Nat := certificateQuadGeo6R07PosZMask38
private noncomputable def m39 : Nat := certificateQuadGeo6R07PosZMask39
private noncomputable def m40 : Nat := certificateQuadGeo6R07PosZMask40
private noncomputable def m41 : Nat := certificateQuadGeo6R07PosZMask41
private noncomputable def m42 : Nat := certificateQuadGeo6R07PosZMask42
private noncomputable def m43 : Nat := certificateQuadGeo6R07PosZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo6R07PosZMask44
private noncomputable def m44 : Nat := certificateQuadGeo6R07PosZMask45
private noncomputable def m45 : Nat := certificateQuadGeo6R07PosZMask46
private noncomputable def m46 : Nat := certificateQuadGeo6R07PosZMask47
private noncomputable def m47 : Nat := certificateQuadGeo6R07PosZMask48
private noncomputable def m48 : Nat := certificateQuadGeo6R07PosZMask49
private noncomputable def m49 : Nat := certificateQuadGeo6R07PosZMask50
private noncomputable def m50 : Nat := certificateQuadGeo6R07PosZMask51
private noncomputable def m51 : Nat := certificateQuadGeo6R07PosZMask52
private noncomputable def m52 : Nat := certificateQuadGeo6R07PosZMask53
private noncomputable def m53 : Nat := certificateQuadGeo6R07PosZMask54
private noncomputable def m54 : Nat := certificateQuadGeo6R07PosZMask55
private noncomputable def m55 : Nat := certificateQuadGeo6R07PosZMask56
private noncomputable def m56 : Nat := certificateQuadGeo6R07PosZMask57
private noncomputable def m57 : Nat := certificateQuadGeo6R07PosZMask58
private noncomputable def m58 : Nat := certificateQuadGeo6R07PosZMask59
private noncomputable def m59 : Nat := certificateQuadGeo6R07PosZMask60
private noncomputable def m60 : Nat := certificateQuadGeo6R07PosZMask61
private noncomputable def m61 : Nat := certificateQuadGeo6R07PosZMask62
private noncomputable def m62 : Nat := certificateQuadGeo6R07PosZMask63
private noncomputable def m63 : Nat := certificateQuadGeo6R07PosZMask64
private noncomputable def m64 : Nat := certificateQuadGeo6R07PosZMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo6R07PosZMask66
private noncomputable def m65 : Nat := certificateQuadGeo6R07PosZMask67
private noncomputable def m66 : Nat := certificateQuadGeo6R07PosZMask68
private noncomputable def m67 : Nat := certificateQuadGeo6R07PosZMask69
private noncomputable def m68 : Nat := certificateQuadGeo6R07PosZMask70
private noncomputable def m69 : Nat := certificateQuadGeo6R07PosZMask71
private noncomputable def m70 : Nat := certificateQuadGeo6R07PosZMask72
private noncomputable def m71 : Nat := certificateQuadGeo6R07PosZMask73
private noncomputable def m72 : Nat := certificateQuadGeo6R07PosZMask74
private noncomputable def m73 : Nat := certificateQuadGeo6R07PosZMask75
private noncomputable def m74 : Nat := certificateQuadGeo6R07PosZMask76
private noncomputable def m75 : Nat := certificateQuadGeo6R07PosZMask77
private noncomputable def m76 : Nat := certificateQuadGeo6R07PosZMask78
private noncomputable def m77 : Nat := certificateQuadGeo6R07PosZMask79
private noncomputable def m78 : Nat := certificateQuadGeo6R07PosZMask80
private noncomputable def m79 : Nat := certificateQuadGeo6R07PosZMask81
private noncomputable def m80 : Nat := certificateQuadGeo6R07PosZMask82
private noncomputable def m81 : Nat := certificateQuadGeo6R07PosZMask83
private noncomputable def m82 : Nat := certificateQuadGeo6R07PosZMask84
private noncomputable def m83 : Nat := certificateQuadGeo6R07PosZMask85
private noncomputable def m84 : Nat := certificateQuadGeo6R07PosZMask86

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [75385, 75394, 82029, 75429, 80209, 261389, 27486, 102354, 127019, 50695, 248679, 9198, 75609,
    129403, 27521, 50758, 91435, 91454, 136145, 50901, 391, 130021, 164319, 240, 30041, 9331,
    27931, 163383, 34206, 23093, 54970, 53927, 28017, 111534, 172731, 9364, 63346, 91537, 75961,
    38361, 55150, 214971, 109619, 63610, 170052, 170090, 164364, 624, 52761, 188627, 64354, 91693,
    215191, 51031, 10943, 215215, 10755, 31356, 290772, 83753, 40468, 76268, 64324, 76175, 64587,
    191596, 219626, 1263, 63827, 10050, 164641, 83371, 10682, 54025, 100788, 185150, 183020,
    98613, 109764, 164699, 56199, 127984, 82357, 221465, 28155, 164724, 10982, 10166, 155273,
    215102, 76140, 10093, 11009, 76497, 219548, 263240, 120242, 77166, 10254, 55617, 85893,
    219577, 23410, 88867, 104446, 240893, 236606, 101413, 100860, 1547, 63877, 55723, 120330,
    104950, 48457, 190120, 155199, 230697, 222523, 31899, 279750, 65979, 11760, 221583, 80614,
    86987, 51721, 154248, 161068, 165260, 152747, 236089, 287306, 134169, 220025, 103973, 171157,
    80903, 1931, 1947, 215667, 2528, 11626, 42117, 65902, 90060, 35749, 262147, 25255, 146471,
    30407, 25288, 219812, 220070, 260805, 50378, 147006, 37930, 56494, 135186, 235075, 13398,
    92370, 14547, 226427, 226621, 226292, 89929, 190082, 159024, 238272, 215244, 117970, 65702,
    155700, 28002, 241549, 41436, 288957, 215648, 57741, 236850, 234901, 41636, 100313, 32230,
    286888, 197937, 188783, 164968, 262317, 48427, 306088, 120879, 131957, 282929, 173485, 243509,
    35784, 28240, 11338, 109950, 131975, 183549, 65582, 220151, 200856, 87248, 130058, 57961,
    136257, 122083, 105989, 232813, 58040, 13172, 25562, 226843, 13224, 88999, 67666, 306194,
    98864, 115132, 58124, 200231, 13327, 250912, 58150, 290892, 156189, 114511, 294978, 189110,
    248966, 155113, 132017, 256316, 110048, 58244, 101278, 240407, 110120, 102760, 127876, 110229,
    209356, 159585, 88575, 138950, 121802, 148171, 219894, 161793, 105622, 3082, 12764, 87591,
    144574, 118392, 216087, 230725, 67261, 177155, 115484, 189954, 43726, 92491, 91142, 90346,
    43736, 105810, 207358, 77925, 105895, 43085, 249293, 49665, 35719, 24329, 42043, 290934,
    225099, 2550, 290847, 12363, 221590, 48694, 11277, 195345, 170745, 240339, 137820, 87450,
    348178, 316756, 101063, 11377, 42390, 104741, 137401, 105907, 152779, 242334, 112534, 25523,
    240380, 203246, 13186, 92972, 227007, 92290, 290858, 112462, 13347, 51908, 115185, 203420,
    67720, 203806, 57365, 93790, 135291, 14796, 173538, 123033, 290953, 241374, 147670, 12735,
    198331, 279843, 156339, 290966, 32491, 165801, 173931, 243398, 317309, 67292, 143411, 66355,
    192371, 123291, 224391, 78746, 99025, 261432, 29396, 58592, 290424, 285053, 224482, 181900,
    24250, 67577, 67593, 188835, 31828, 87168, 91006, 247347, 98708, 206378, 102685, 309698,
    283032, 250315, 252355, 102991, 13311, 185999, 226922, 67778, 29219, 114707, 41912, 147709,
    78601, 175608, 220319, 30517, 114906, 263496, 115534, 54676, 99081, 156904, 279875, 320675,
    296959, 287393, 267769, 223815, 346778, 189226, 15925, 110491, 267836, 338188, 244392, 273195,
    16395, 139684, 302263, 26088, 259288, 16555, 272601, 267906, 149075, 291334, 90683, 291350,
    291363, 266770, 251967, 212274, 82791, 172953, 16923, 332587, 272656, 281528, 116982, 274569,
    233441, 311854, 190570, 203494, 17147, 157310, 54224, 186753, 360749, 291488, 291530, 271484,
    309890, 313943, 132656, 291660, 291685, 32943, 6043, 291708, 208303, 186910, 350167, 186935]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [71179, 6229, 300972, 334004, 208406, 244865, 132727, 274629, 149671, 289444, 238982, 239000,
    123623, 228148, 294263, 341547, 291904, 358204, 351515, 18065, 18092, 95674, 320988, 72245,
    124282, 146253, 45902, 266506, 196327, 239267, 220940, 268568, 145773, 174616, 237679, 187221,
    291973, 46128, 84868, 174654, 292006, 7640, 81855, 228669, 18354, 236418, 344615, 204786,
    245332, 200494, 187384, 190907, 35134, 362265, 202930, 254632, 304984, 360686, 18546, 351406,
    152485, 319561, 201878, 179366, 268906, 292179, 292203, 196487, 96195, 326829, 270820, 234097,
    362945, 179522, 338877, 125049, 125069, 217948, 179582, 153072, 179603, 240677, 345646,
    294401, 284945, 194254, 150731, 174723, 264559, 174751, 292243, 239451, 19385, 229015, 318510,
    229032, 292288, 265638, 135790, 205034, 172318, 283922, 329585, 8686, 73231, 292332, 363260,
    224699, 292373, 280932, 224714, 85003, 310260, 53781, 79723, 248371, 73363, 187596, 292400,
    254960, 241133, 363463, 174867, 311339, 194328, 272028, 275576, 218250, 305665, 292447,
    323966, 255067, 33138, 230770, 252170, 292465, 245916, 292483, 230422, 292502, 288462, 264747,
    218357, 158756, 234247, 335960, 284047, 284072, 151014, 311515, 354622, 356119, 187797,
    169220, 130800, 293762, 245970, 88114, 290126, 145341, 151047, 53818, 47316, 260207, 292608,
    8944, 281158, 292639, 292662, 337390, 352286, 292684, 292698, 246143, 286487, 276056, 239707,
    205386, 206764, 274693, 341652, 294638, 201120, 269583, 288507, 188211, 189825, 313182, 20664,
    321236, 292774, 202421, 234508, 62466, 361184, 232321, 143911, 180619, 208829, 292810, 133923,
    292838, 294664, 263076, 21422, 184540, 126563, 323329, 324669, 342643, 339075, 250734, 292880,
    292906, 352254, 292940]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 52518, 60, 257015, 27459, 90904, 9099, 75457, 35268, 27589, 34173, 103804, 75797, 127,
    214905, 48203, 31087, 175, 127267, 83084, 48186, 52718, 91476, 55056, 219437, 40328, 27680,
    219485, 86262, 53973, 383, 22653, 52935, 206200, 99636, 49486, 214811, 102525, 34248, 9505,
    111536, 27793, 35557, 29870, 27616, 40301, 214892, 83217, 9892, 63628, 215072, 215112, 214848,
    30003, 76752, 184653, 83481, 23350, 23046, 119577, 88451, 76145, 35387, 55397, 272451, 89534,
    55787, 1417, 80426, 120423, 76653, 729, 225023, 37855, 113779, 120733, 120627, 101101, 222209,
    51143, 249227, 55765, 153582, 50303, 64413, 64721, 104027, 55028, 30133, 55993, 91911, 32186,
    91743, 170516, 121315, 221968, 161641, 106089, 293989, 165897, 163668, 55599, 170988, 104526,
    63943, 160937, 64701, 31302, 215149, 219706, 99698, 160499, 64198, 87097, 30057, 1193, 64521,
    56176, 88678, 104414, 219945, 48495, 321794, 219983, 56260, 30354, 145857, 261476, 65909,
    138023, 215498, 197958, 30245, 51845, 92224, 38678, 4456, 215786, 352712, 13414, 195451,
    93126, 32356, 13444, 145978, 93178, 171401, 2980, 78480, 39579, 224368, 4147, 220271, 127671,
    147691, 66270, 48850, 43707, 303860, 3111, 143431, 103023, 159657, 138349, 23650, 136960,
    215162, 1163, 236609, 188689, 52962, 170389, 275752, 89618, 65095, 114284, 226525, 114308,
    170561, 65275, 166002, 80664, 90015, 11609, 25154, 165342, 267361, 103837, 77342, 56816,
    322027, 92173, 293833, 3476, 57810, 65445, 152113, 48668, 53123, 215551, 165473, 215340,
    315186, 143159, 252759, 66752, 189166, 315209, 123023, 200391, 225157, 138267, 289156, 105565,
    115360, 3067, 106553, 153205, 110280, 131227, 36418, 88775, 84322, 220329, 201580, 24908,
    128604, 90435, 115620, 129725, 12969, 302504, 238530, 306421, 44313, 16488, 216693, 116709,
    220528, 267972, 294089, 190501, 167427, 99185, 204331, 116865, 157294, 270475, 270533, 146168,
    190765, 157460, 349550, 228526, 315655, 45950, 261358, 7688, 39883, 150306, 124474, 320452,
    302171, 228977, 350446, 330779, 222099, 317009, 19552, 179845, 224725, 19704, 218374, 229224,
    162500, 218421, 61747, 363481, 284135, 97301, 221226, 145348, 175053, 128991, 218842, 338497,
    219064, 21561, 21568, 219132, 21630, 21717]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [9058]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [29835, 27453, 40807, 37562, 22569, 98399, 164290, 318455, 27821, 134807, 9149, 127166, 201529,
    29954, 439, 599, 10902, 37618, 203572, 209095, 158870, 117777, 9503, 215033, 80778, 89336,
    143186, 173435, 118343, 52090, 209214, 226669, 25820, 83102, 88853, 252664, 28052, 101439,
    111128, 103519, 112097, 176347, 249271, 12216, 84135, 252716, 192280, 122208, 338077, 14825,
    53238, 14903, 341880, 225184, 304049, 204073, 357543, 91277, 268311, 46156, 18959, 221178,
    224996, 21070]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 153139, 30935, 127166, 54564, 173116, 89201, 50841, 215033, 1304, 99604, 137273, 40807,
    82051, 10103, 175635, 145375, 31260, 23256, 99554, 52556, 9503, 23673, 89357, 231726, 249271,
    65028, 31707, 120821, 53344, 265369, 247222, 9522, 88853, 260734, 113800, 100868, 225914,
    114366, 243283, 166095, 144246, 51795, 152920, 83700, 272348, 147598, 58277, 43857, 14825,
    128582, 209214, 272494, 24193, 4338, 304049, 32735, 280027, 334642, 167398, 116727, 167489,
    140167, 342469, 179833, 245771, 283980]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [29835, 27453, 153139, 37562, 98399, 229979, 164290, 318455, 127166, 52556, 99554, 82051, 37618,
    99604, 58277, 158870, 9503, 120821, 173435, 118343, 53238, 209214, 4338, 83102, 75713, 9522,
    28052, 101439, 111128, 103519, 100868, 65028, 243283, 173208, 122208, 14825, 86380, 51626,
    156520, 294892, 58640, 304049, 204073, 32735, 331005, 238848, 145147, 270252, 46156, 283980,
    47373, 21070, 199785]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [257015, 27459, 29835, 9099, 27453, 37562, 75457, 27589, 35268, 9149, 103804, 34173, 40787,
    40328, 52718, 75797, 48186, 219437, 127166, 22653, 175, 201529, 48195, 31087, 214905, 251505,
    55056, 219485, 75558, 49486, 172800, 164290, 53973, 113779, 82095, 127092, 383, 9503, 158870,
    102525, 83102, 134051, 181304, 9612, 98399, 27698, 117777, 214892, 214947, 48150, 9505,
    172711, 27616, 35557, 599, 196714, 23046, 41391, 83217, 51652, 30133, 111128, 215112, 88853,
    80454, 215072, 104387, 120627, 89534, 41323, 89563, 87097, 29974, 246978, 85557, 146856,
    318455, 225893, 104526, 170516, 88678, 120212, 55397, 63628, 215178, 249227, 50277, 37618,
    91743, 203572, 120303, 275752, 10482, 131601, 82251, 29856, 28052, 112097, 50303, 83481,
    183513, 3465, 173435, 92193, 203788, 1117, 252664, 129556, 91911, 56038, 120258, 240809,
    297400, 2027, 56839, 131947, 293833, 197958, 92228, 200361, 200912, 176567, 352712, 106089,
    243585, 135236, 165897, 51280, 136216, 160937, 23839, 103519, 64521, 224197, 85907, 2202,
    48495, 89618, 219983, 318952, 226525, 102603, 238035, 90015, 236193, 128005, 235990, 162528,
    215498, 155760, 51845, 252743, 80941, 127505, 112162, 102937, 267536, 122052, 190250, 247211,
    222358, 14345, 276213, 222403, 163587, 66752, 104027, 13414, 128377, 189166, 14825, 118343,
    136312, 127671, 106553, 52090, 155978, 209214, 152248, 173597, 110296, 225184, 85513, 133793,
    132594, 3111, 159657, 12969, 120599, 101439, 35613, 56007, 170389, 56176, 64783, 219738,
    215268, 166002, 132222, 225746, 30354, 34369, 2383, 11609, 195414, 252716, 3476, 24030, 48668,
    215551, 326527, 11863, 121104, 234994, 331389, 78246, 318888, 122033, 192263, 136733, 128227,
    67682, 111205, 128282, 147580, 238302, 192280, 215786, 110110, 267569, 145978, 338077, 226632,
    210229, 123023, 200391, 224215, 3067, 106531, 86380, 36428, 53238, 48850, 88775, 220329,
    175477, 156459, 177454, 123257, 156520, 290485, 32089, 213760, 272950, 67508, 58640, 67534,
    138339, 43892, 204073, 227558, 149098, 171926, 99185, 204331, 91277, 216944, 329405, 247900,
    140002, 270475, 362961, 294220, 251348, 327417, 208370, 190765, 210407, 88639, 328887, 217531,
    145147, 228526, 295657, 283522, 45950, 46156, 124474, 18478, 268822, 292151, 60464, 327443,
    320440, 234092, 286120, 130696, 228977, 350446, 330779, 19552, 19704, 288364, 125623, 252406,
    97075, 19972, 141681, 218374, 218421, 61747, 145348, 97374, 224996, 128991, 213257, 250632,
    246198, 355815, 20409, 269563, 237843, 97657, 348450, 21070, 52385, 117444, 199766, 236520]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 60, 52518, 127054, 209095, 22569, 134807, 127, 31004, 439, 83084, 29954, 75984, 40301,
    214848, 75630, 27793, 9892, 272451, 89916, 55765, 119577, 99636, 35387, 41229, 249271, 86260,
    76752, 28704, 80778, 64701, 89336, 32186, 3233, 28832, 261476, 221968, 115167, 4456, 220271,
    226669, 111536, 64200, 1193, 64742, 104414, 64721, 219945, 118021, 65267, 322027, 164920,
    236747, 215721, 165473, 38694, 252759, 132400, 25820, 311094, 84322, 236792, 90435, 163668,
    306421, 357543, 220528, 268311, 239226, 302171, 18959, 222099, 125541, 19681, 229224, 21630]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26, 54780, 60, 127054, 153139, 75745, 209095, 81, 52556, 28105, 22569, 29952, 229979, 134807,
    439, 230668, 75630, 9892, 214848, 55452, 215947, 76752, 28704, 80778, 10214, 64200, 83456,
    3233, 4456, 226669, 86260, 89916, 85867, 50932, 64701, 32186, 64506, 109970, 64742, 64239,
    41229, 237878, 28832, 12195, 31708, 103543, 145823, 78182, 68530, 203709, 77739, 236792,
    250973, 267132, 268311, 302171, 18959, 288424, 218339, 218604]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 37195, 52518, 60, 153139, 127, 91476, 52556, 83084, 40301, 229979, 119577, 91360, 214848,
    99636, 9892, 76752, 176347, 28105, 89916, 55765, 76653, 35387, 86262, 134590, 101101, 222209,
    160499, 64198, 1193, 221968, 115167, 4456, 246940, 9522, 111536, 81039, 64701, 32186, 76145,
    211751, 219945, 65095, 65267, 56260, 236747, 165473, 315186, 252759, 132400, 144727, 220267,
    163668, 347423, 302504, 300681, 306421, 216693, 334439, 357543, 357758, 220528, 238848,
    315655, 302171, 229224, 219064]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [54780, 127054, 81, 153143, 75745, 230849, 35346, 134807, 52556, 28105, 229979, 22571, 23203,
    88659, 127, 91360, 63264, 75630, 103437, 230668, 214848, 80251, 241168, 1193, 12195, 9522,
    80778, 243071, 32186, 89581, 41229, 3233, 171134, 221968, 78182, 226669, 246940, 86260, 28704,
    80304, 85867, 219706, 109970, 76653, 64239, 28832, 251531, 31708, 103543, 145823, 101594,
    121547, 131986, 159219, 247540, 92317, 163527, 200422, 203709, 183663, 35025, 236794, 163668,
    347423, 250973, 116709, 220589, 59194, 293656, 254180, 238848, 291811, 268311, 62481]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [26, 37195, 52518, 9110, 257015, 90904, 30935, 22527, 127, 235477, 153139, 48203, 100633,
    164241, 83084, 127267, 91476, 219437, 51081, 383, 22779, 40328, 206200, 82051, 127166, 22548,
    34747, 91496, 219475, 37855, 569, 214892, 104143, 99636, 99554, 229979, 317394, 55204, 175635,
    34248, 109585, 40301, 75713, 9503, 145375, 50841, 215072, 232516, 54564, 37254, 52556, 63420,
    113779, 197601, 63618, 215112, 30003, 86363, 99604, 76145, 246940, 315090, 118901, 183825,
    63360, 80426, 818, 35387, 211751, 55028, 83481, 225023, 88853, 76753, 104526, 101439, 135059,
    221778, 76341, 127707, 82226, 9522, 1117, 55599, 89534, 101101, 222209, 120423, 241168,
    100868, 55765, 76653, 65028, 88945, 1798, 138550, 104768, 120733, 23650, 63943, 55742, 98576,
    127409, 243071, 23673, 51143, 32186, 160499, 64198, 64500, 30057, 236609, 1193, 170389, 25095,
    219945, 64854, 209989, 114366, 221968, 173394, 120821, 56862, 65868, 173208, 103563, 92193,
    161641, 171278, 101170, 315186, 114369, 101605, 49941, 38678, 2744, 66814, 43364, 232999,
    92345, 32356, 2980, 66969, 66167, 43630, 25771, 156459, 248799, 160667, 13995, 185798, 143427,
    57615, 103023, 163668, 100810, 80739, 170988, 120599, 171006, 55787, 23350, 219706, 129556,
    99620, 215156, 1163, 99698, 112066, 55846, 87099, 76624, 52962, 54014, 236801, 170561, 65267,
    283015, 56260, 12129, 295084, 188881, 243283, 133638, 103837, 215687, 48525, 266312, 85930,
    226557, 57810, 265369, 235757, 155760, 145823, 30245, 56520, 272348, 109825, 64959, 230876,
    183625, 42278, 165473, 105050, 11887, 215330, 11935, 269936, 143307, 170759, 51894, 236242,
    65603, 184929, 223667, 31780, 4501, 58277, 357026, 93126, 251797, 93178, 211081, 313060,
    263393, 78480, 220267, 106553, 176654, 153205, 295003, 86380, 209214, 215599, 67218, 51626,
    220329, 122728, 165897, 32566, 14021, 53257, 133835, 272950, 93418, 132196, 43752, 243849,
    134330, 4775, 103635, 247238, 302504, 282409, 32735, 313870, 347212, 293603, 294767, 216682,
    216693, 294089, 94590, 167489, 107562, 281510, 99185, 204331, 81771, 349550, 315655, 45950,
    289732, 290288, 176060, 39864, 7688, 39883, 358376, 141088, 337760, 320452, 302171, 245593,
    39905, 204910, 269191, 162500, 298978, 61747, 361182, 47266, 246035, 83067, 145348, 47373,
    293779, 61918, 311490, 175053, 143813, 361421, 248519, 99468, 345613, 188308, 338497, 246531,
    278373, 299174, 308517, 354249, 21441, 142404, 27211, 21717, 278407]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [7, 50197, 60, 30959, 27459, 75849, 103804, 31087, 224837, 86262, 154038, 210843, 242787, 63331,
    173116, 27680, 214868, 225668, 63299, 27616, 76384, 31604, 119577, 34173, 52935, 89201, 53973,
    111536, 260734, 30133, 31302, 91911, 219983, 267493, 23832, 215141, 1417, 55993, 38731,
    266020, 91743, 231726, 165152, 321794, 31707, 76913, 83501, 252706, 43124, 65909, 66752,
    104027, 13414, 195451, 13444, 58809, 225157, 105565, 252477, 200950, 115620, 129725, 138349,
    304049, 44313, 261358, 194031, 349864]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [60, 27459, 29842, 75457, 103804, 31087, 100622, 9099, 83217, 63331, 86262, 111536, 27616,
    34173, 52718, 27680, 22653, 53973, 318455, 63299, 154038, 225668, 100761, 37618, 224197,
    119577, 55056, 52935, 163396, 91743, 170516, 261258, 219983, 104027, 106531, 120627, 51107,
    30133, 1417, 55993, 91911, 103519, 153582, 188689, 10045, 64521, 56176, 64568, 31528, 203650,
    166002, 77342, 252706, 235505, 85947, 163233, 153593, 51845, 92224, 48668, 215551, 240877,
    66752, 4456, 352712, 106089, 13414, 13444, 127671, 191748, 83982, 93309, 105780, 24193,
    306421, 203477, 296652, 289695, 261358, 205816, 72914, 218374, 218421, 26929, 318079, 357166,
    117444]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [7, 50197, 30959, 82034, 75849, 33562, 196946, 224837, 9547, 210843, 90930, 173116, 242787,
    63331, 27643, 63299, 9432, 225668, 52935, 89201, 160589, 203230, 23832, 247045, 112085, 31604,
    219983, 326507, 252706, 136672, 10544, 34270, 131770, 38731, 23256, 76384, 64568, 24307,
    155789, 165160, 89939, 32210, 271162, 203650, 243141, 262137, 83501, 43124, 25241, 235043,
    170717, 215697, 66752, 106073, 200270, 267493, 13444, 118315, 105567, 42755, 106531, 211434,
    247663, 66445, 15576, 115620, 273114, 5456, 356203, 289695, 96248, 326157, 251413, 205816,
    274687]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [50197, 27459, 30959, 33562, 75849, 82034, 31087, 196946, 63693, 34173, 251505, 9547, 318455,
    181293, 91617, 9663, 100761, 64712, 113746, 242787, 63299, 163396, 224197, 111536, 9432,
    225668, 160589, 76126, 112085, 64681, 34270, 102220, 252706, 42323, 2755, 1002, 28373, 203230,
    131770, 91743, 170516, 31604, 257213, 64568, 32210, 271162, 303825, 170547, 226525, 203650,
    243141, 166002, 76913, 43124, 92135, 170717, 48668, 206396, 159460, 200270, 110110, 32448,
    105567, 112886, 191748, 171683, 105780, 247663, 24193, 15576, 107116, 5456, 203477, 342911,
    356203, 289695, 96248, 326157, 205816, 297061, 130696, 237843]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [37195, 52518, 27459, 257015, 37562, 75457, 29842, 34173, 35268, 31087, 251505, 230849, 100622,
    127, 153143, 55056, 91360, 48203, 80251, 40328, 172800, 35346, 232516, 40301, 246940, 375,
    158870, 22548, 229979, 99554, 52556, 113779, 127166, 246950, 27698, 569, 9663, 9503, 214888,
    185164, 9505, 315090, 230652, 37618, 31528, 109585, 267341, 120303, 261705, 196714, 224197,
    29974, 120212, 109648, 318455, 100761, 131770, 261258, 183513, 197601, 88853, 120159, 55224,
    275265, 51652, 41323, 103519, 76753, 170988, 120627, 89534, 170516, 102216, 9522, 55028,
    63618, 241168, 87099, 76126, 1193, 28765, 91743, 76653, 211751, 1117, 55599, 203230, 222209,
    1161, 41200, 357026, 203788, 160589, 51280, 63943, 88678, 297400, 226525, 1798, 267361,
    221968, 287112, 153593, 200361, 222358, 200912, 163527, 14411, 106089, 100412, 132594, 101439,
    243071, 219706, 50277, 120423, 37589, 54014, 88945, 225720, 48495, 89978, 203650, 166002,
    25154, 91030, 77342, 215687, 91967, 82416, 92173, 28508, 92193, 56520, 51845, 129608, 56590,
    43201, 315186, 101605, 127505, 121222, 102937, 203740, 122033, 192263, 92980, 205701, 192280,
    184929, 13414, 189166, 251797, 112705, 66175, 248799, 106762, 94071, 85995, 114971, 176748,
    103023, 163668, 98576, 55601, 35613, 236801, 209989, 294849, 65267, 90015, 128005, 170635,
    137373, 100594, 196284, 67616, 68491, 2060, 147128, 130458, 57810, 32252, 155760, 151970,
    163233, 155598, 48668, 171278, 185300, 172891, 206396, 165473, 201462, 80941, 221613, 242316,
    144503, 176824, 184168, 138057, 98731, 247184, 247215, 89689, 247540, 92317, 252924, 242361,
    145890, 43364, 232999, 39458, 181756, 110110, 57346, 210229, 144727, 23801, 14825, 115360,
    258866, 25771, 153282, 112886, 122490, 191748, 86380, 53238, 209214, 83982, 93243, 67218,
    183663, 173597, 220329, 93309, 106670, 156520, 105780, 32089, 15082, 84395, 83988, 53257,
    133835, 262735, 93418, 132196, 181849, 43752, 243849, 57615, 293929, 347423, 302504, 300681,
    94482, 212044, 260977, 198425, 32735, 237637, 5456, 208057, 334439, 203477, 357758, 116709,
    212260, 244462, 171926, 167489, 296652, 355435, 162118, 283174, 293656, 178743, 59347, 26274,
    264163, 294220, 273472, 285847, 238848, 59664, 340392, 342469, 291811, 187007, 88639, 349550,
    145147, 124170, 343003, 289695, 99379, 46156, 283551, 39864, 124474, 150340, 248118, 262855,
    187371, 292151, 309483, 60361, 206035, 72693, 268920, 334940, 283711, 205816, 130696, 260059,
    218374, 218421, 47220, 49269, 218533, 350692, 61849, 97374, 47373, 224996, 200610, 110749,
    62216, 328630, 294620, 117241, 248507, 20471, 239831, 240706, 240730, 324430, 327495, 182860,
    234636, 142440]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26, 90904, 9099, 27453, 175, 164290, 75797, 40787, 98399, 206200, 219437, 120143, 219485,
    22653, 9149, 48186, 9892, 83084, 99636, 83217, 219499, 91476, 215112, 34248, 27616, 127707,
    35387, 83481, 100633, 91496, 49486, 111536, 55765, 196371, 104027, 165897, 52718, 203528,
    75814, 215072, 120733, 104526, 252664, 101101, 55993, 32186, 160499, 100868, 64198, 64521,
    112097, 119577, 80521, 219945, 219983, 56260, 4456, 352712, 58277, 243585, 160937, 1144,
    30133, 114343, 23046, 188689, 10045, 170389, 82226, 56176, 275752, 65028, 166095, 145857,
    215498, 293845, 92228, 272348, 215551, 66752, 92362, 93126, 32356, 145978, 338077, 2980,
    52090, 78682, 290485, 3111, 294739, 4775, 58640, 67534, 204073, 294922, 306421, 294767,
    178366, 99185, 204331, 270475, 208370, 270533, 146168, 362148, 190765, 295657, 315655, 270252,
    45950, 261358, 39883, 302171, 39905, 298978, 145348, 311490, 117444]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [27453, 9099, 82034, 75745, 81, 224846, 175, 219437, 9149, 222133, 75558, 82095, 22653, 75797,
    40787, 80346, 164290, 98399, 219485, 242907, 48186, 49486, 88659, 214947, 63264, 85557, 91476,
    127092, 103437, 31642, 83231, 158937, 134051, 9612, 252664, 23046, 112097, 203572, 35623,
    52718, 203528, 136208, 28052, 55993, 120258, 83481, 196371, 176567, 352712, 243585, 93126,
    145392, 86260, 215072, 80304, 104526, 160937, 114343, 129556, 41391, 64239, 226111, 55397,
    219983, 105050, 112585, 222403, 104027, 118343, 152248, 165897, 3111, 48150, 28704, 104387,
    85867, 215178, 89581, 188689, 64521, 109970, 170389, 56176, 176347, 275752, 275325, 318952,
    251531, 145857, 215498, 35766, 56880, 191669, 293845, 215551, 105033, 131986, 331389, 267536,
    122052, 67682, 163587, 238302, 132400, 114513, 226563, 338077, 170811, 181872, 67495, 58640,
    67534, 294784, 294922, 193007, 59194, 140002, 270475, 362961, 59606, 208370, 146168, 309243,
    217531, 350450, 315651, 234092, 286120, 323582, 199268, 20409, 324851, 62462, 321367]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [9110, 30935, 90904, 82034, 30959, 164241, 219437, 206200, 33562, 127267, 34843, 214835, 9399,
    100633, 219475, 91496, 242911, 242787, 113746, 91476, 9416, 75713, 82051, 317394, 38464,
    76341, 31642, 215112, 9547, 154038, 120258, 83481, 181347, 145392, 37648, 215072, 103489,
    101101, 135059, 112085, 236609, 35387, 165897, 181293, 28373, 127409, 104423, 160499, 202455,
    30057, 52962, 82226, 257213, 234880, 145699, 318952, 76921, 43126, 92135, 191669, 132271,
    51894, 200270, 216138, 120733, 104526, 120599, 34270, 99620, 112066, 55846, 100868, 103951,
    127707, 65028, 219945, 147203, 42053, 3341, 101518, 143189, 226557, 191843, 272348, 105050,
    170759, 153484, 122099, 58063, 319149, 138452, 247509, 163587, 238294, 2755, 92362, 58277,
    93126, 132106, 78480, 32462, 51626, 156459, 78682, 171683, 294892, 35025, 325515, 67495, 4775,
    339147, 294922, 244323, 281510, 99185, 204331, 157295, 70821, 182280, 270252, 39883, 158200,
    233997, 268969, 96248, 321048, 39905, 298988, 311490, 269451, 117109, 142404, 21717, 321367]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [7, 9110, 27453, 126982, 22376, 30959, 224846, 82034, 221444, 9149, 222133, 82095, 80346,
    164290, 98399, 9547, 242911, 75558, 63264, 88659, 214947, 82115, 31642, 144238, 9399, 219499,
    23203, 134051, 137209, 145392, 86797, 104423, 33562, 75797, 34843, 134926, 56152, 49893,
    76341, 202455, 145699, 136208, 1144, 100949, 55993, 89581, 65028, 159197, 43126, 50450,
    247509, 58640, 222026, 81039, 188689, 127707, 170389, 82226, 275744, 114180, 197000, 276269,
    147203, 247257, 112257, 147100, 120821, 154296, 131986, 163586, 57322, 114513, 39416, 352712,
    243585, 282510, 170811, 89032, 339816, 320545, 39637, 325515, 294739, 247663, 67495, 177840,
    4977, 240511, 294784, 252489, 107545, 70821, 59194, 340937, 217107, 17366, 60973, 39905,
    357626]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [54780, 35268, 75394, 27453, 257015, 9149, 81, 75457, 80346, 9194, 144238, 54848, 100622, 48160,
    119929, 119864, 100697, 136145, 22808, 222133, 75558, 98399, 22653, 28105, 63264, 83521,
    27680, 82095, 22828, 27931, 214811, 49486, 163383, 158870, 55056, 35346, 52556, 229979,
    164290, 55012, 375, 214905, 55332, 9467, 50231, 134051, 120159, 146732, 271066, 22948, 203302,
    134832, 63755, 23203, 240169, 196714, 230668, 63628, 188631, 88659, 40310, 196946, 219513,
    83186, 10982, 41323, 1263, 170389, 41401, 112097, 81039, 215178, 136208, 100949, 89581,
    190020, 28704, 50277, 1485, 1317, 82369, 10093, 160589, 64354, 111506, 83388, 275752, 11009,
    29974, 144012, 112224, 89534, 55993, 64521, 251648, 240185, 27897, 221465, 120212, 109648,
    76851, 80442, 51652, 188689, 28765, 83753, 10254, 98576, 241193, 183020, 241155, 964, 35647,
    80752, 100860, 51129, 1280, 35677, 134590, 76624, 251612, 23839, 104508, 80304, 55601, 1761,
    147203, 100275, 2574, 287112, 215498, 102905, 109948, 56622, 236013, 285186, 127505, 127520,
    197797, 65651, 294849, 295084, 3392, 31708, 25154, 171157, 176478, 247343, 225103, 92767,
    121315, 11626, 190122, 28966, 249337, 188783, 166150, 290847, 262155, 65909, 173435, 261863,
    57810, 80673, 232426, 92794, 215514, 131957, 105033, 11863, 80941, 114378, 127820, 112162,
    112206, 65598, 104767, 242316, 147793, 190147, 25533, 163576, 200912, 163586, 58150, 290892,
    156189, 163527, 114513, 248966, 147925, 106089, 13414, 90179, 295100, 24593, 109952, 191713,
    210875, 226676, 28632, 211693, 52140, 171006, 81077, 275325, 225720, 154111, 65109, 184659,
    200220, 102603, 309687, 231187, 2338, 98555, 28002, 241549, 236089, 159197, 241262, 66530,
    236850, 83510, 257360, 25255, 120990, 38975, 56880, 295142, 28544, 326527, 101594, 112212,
    57961, 131986, 102937, 284516, 152996, 37364, 164036, 119144, 232813, 128227, 13186, 290995,
    98864, 12602, 222403, 295135, 13347, 345597, 192280, 3589, 252924, 101696, 235075, 226561,
    100412, 80721, 128353, 243585, 203788, 138550, 147973, 102760, 338077, 112705, 54665, 271315,
    165576, 215833, 231516, 181777, 93884, 225135, 132060, 177596, 166382, 94215, 93981, 58528,
    165665, 3966, 119259, 282510, 106584, 85707, 143264, 165042, 336164, 221620, 122797, 156520,
    35025, 224391, 66385, 14005, 213760, 276440, 77817, 181849, 285053, 293298, 59138, 135375,
    77126, 236193, 84117, 219788, 42256, 41717, 170745, 203740, 242320, 176824, 25503, 284220,
    78256, 81379, 110012, 67682, 147539, 112462, 112637, 186017, 147895, 122208, 177325, 171350,
    257626, 66936, 128495, 138899, 101329, 37465, 283100, 166885, 68053, 28653, 29296, 166973,
    123188, 316792, 93309, 143404, 77718, 177454, 226957, 263496, 290920, 290485, 237689, 15082,
    94071, 220373, 118441, 181857, 66447, 293933, 2360, 120674, 2060, 247540, 138119, 81428,
    143240, 148001, 138198, 156224, 173869, 24767, 123304, 243931, 333390, 34597, 291057, 216254,
    15645, 69112, 311904, 357703, 319301, 356584, 156904, 177832, 177891, 350974, 111741, 186417,
    78951, 211639, 240493, 295263, 44036, 49043, 276577, 327617, 233265, 167108, 259124, 363488,
    167134, 198497, 90621, 272601, 149056, 278086, 193007, 149098, 216822, 294115, 212284, 247758,
    167669, 149305, 295404, 107641, 220561, 86508, 295427, 361832, 81743, 17086, 237820, 139978,
    113310, 44791, 186751, 94896, 184014, 59194, 340937, 295498, 336539, 295513, 264082, 295546,
    285788, 362961, 294220, 251348, 71192, 300936, 295552, 146141, 340392, 309243, 212508, 59715]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [187007, 310570, 294263, 239034, 360570, 324337, 153028, 287852, 144617, 217242, 123768, 332080,
    328344, 362160, 363518, 295593, 71620, 222991, 281881, 157618, 295605, 244935, 168024, 239127,
    174505, 354809, 270746, 295657, 217600, 295686, 362795, 72183, 305483, 196327, 343789, 214641,
    290288, 7515, 268637, 46156, 18331, 248095, 124416, 217790, 236418, 248118, 321012, 292098,
    292151, 252019, 338292, 264341, 124768, 335751, 350882, 60464, 235857, 245449, 349624, 158337,
    281995, 309330, 46343, 349871, 234097, 179507, 362945, 125049, 205814, 295878, 179582, 286164,
    352391, 130696, 345252, 72967, 295919, 8205, 282619, 19183, 295946, 348834, 204950, 199121,
    179686, 205834, 194204, 343411, 153226, 223121, 279544, 296010, 213147, 79731, 96932, 288364,
    286300, 205112, 282686, 269281, 340083, 125694, 134509, 264657, 296031, 292465, 292483,
    269357, 20036, 287164, 158756, 133199, 185030, 296053, 97234, 61712, 61799, 206670, 237839,
    305873, 53818, 61828, 351559, 83067, 88132, 61921, 230795, 237010, 329087, 143830, 110749,
    230448, 296150, 343526, 20334, 62190, 62216, 151238, 126202, 201120, 189825, 326364, 324851,
    218879, 202421, 37002, 240710, 308421, 348450, 296227, 188308, 308434, 324119, 126291, 21177,
    126341, 265702, 270086, 108719, 318644, 355217, 296323, 327903, 74873, 181087, 301939, 188374,
    293550, 322817, 246752, 27313, 119509, 221303, 241530, 322834, 21976, 297259, 248630, 269918,
    321439, 206183, 299504, 136087, 325700, 117757, 213679, 176257]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [75385, 82029, 27459, 22338, 29835, 127019, 34173, 27486, 37562, 48150, 219437, 134807, 40918,
    50901, 127239, 202231, 40328, 75609, 175, 40879, 48186, 119833, 127054, 52718, 75745, 251505,
    31087, 31088, 9503, 127092, 50695, 203528, 127112, 48195, 29952, 9331, 103437, 28017, 27698,
    113779, 54970, 254, 83102, 111534, 27616, 104108, 109619, 75630, 29856, 86260, 137207, 10166,
    10336, 28118, 22569, 52759, 599, 91537, 242942, 155273, 51052, 85557, 22548, 214947, 215102,
    51031, 318455, 172719, 104526, 50932, 23177, 75961, 170044, 56094, 50303, 34491, 64324, 10755,
    10783, 102216, 120726, 120627, 160937, 28155, 80778, 89563, 103519, 64506, 91743, 56176,
    85907, 120303, 240809, 55397, 109764, 215947, 129867, 104950, 120330, 40450, 41391, 87097,
    76497, 83456, 41229, 131601, 237929, 145823, 78182, 131975, 251752, 105989, 3111, 154431,
    132196, 120242, 1117, 104387, 88867, 85867, 30133, 114343, 55617, 23046, 129556, 111128,
    10045, 37618, 109970, 236606, 92028, 86987, 101156, 90015, 12195, 220025, 11609, 147251,
    121337, 103543, 290655, 279750, 196630, 56995, 215551, 243509, 121547, 11401, 104896, 190250,
    192263, 103570, 222358, 276213, 352712, 267569, 67720, 203709, 13885, 317287, 327538, 177147,
    77739, 32089, 67534, 67577, 159657, 48978, 77166, 51280, 252664, 101413, 28052, 101439,
    249227, 56161, 82357, 219577, 51721, 219983, 51734, 211298, 265357, 165260, 166002, 251531,
    215648, 134169, 128005, 80903, 162528, 138023, 222523, 130458, 258728, 135007, 114329, 28240,
    221612, 87442, 348178, 159219, 283032, 226803, 98731, 136733, 57239, 247211, 206436, 222368,
    122899, 222311, 105213, 290858, 152140, 12623, 130525, 132400, 32322, 104027, 155334, 135236,
    251803, 226669, 243394, 225935, 32064, 156443, 177159, 51640, 92491, 67363, 113905, 58640,
    87724, 250973, 94482, 227614, 331425, 287687, 91277, 281528, 149548, 140002, 240595, 254180,
    95159, 270475, 208303, 327417, 157407, 337054, 208397, 268311, 145147, 230286, 18354, 124474,
    327443, 268924, 345646, 194354, 288424, 19974, 218374, 218421, 97374, 352286, 73836, 250632,
    355815, 296613, 97659, 356529, 240730, 345371, 286699, 360148, 98227, 246828, 142903, 360071,
    275047, 295057, 219342]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22307, 9117, 9099, 102355, 153139, 91433, 52897, 23093, 102525, 80454, 164319, 201529, 181304,
    56038, 146856, 9612, 31356, 27589, 127166, 51102, 206029, 40787, 80251, 439, 10214, 64742,
    120258, 215191, 37342, 11377, 25562, 101278, 92370, 132594, 224482, 12969, 89336, 91911,
    10050, 31402, 154161, 171134, 103973, 24030, 112144, 121210, 235789, 226843, 247506, 294978,
    215786, 203420, 173597, 200950, 123257, 57522, 5012, 107616, 220589, 178600, 247900, 193817,
    124282, 362942, 358323, 218604, 73878, 99437, 300238, 218848, 225982, 272753, 312621, 325351,
    279663]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [9117, 9099, 224846, 102355, 30977, 126982, 201529, 22863, 52897, 247038, 191335, 146856, 27589,
    102525, 51102, 181304, 439, 10214, 175427, 235931, 109567, 101094, 31361, 111079, 112144,
    243520, 132594, 34420, 24956, 103396, 197349, 49893, 10207, 56007, 241168, 91911, 82185,
    171134, 57652, 84135, 24026, 121210, 138036, 78247, 306177, 247506, 164058, 215786, 90334,
    173597, 200950, 105668, 34408, 123257, 35049, 57522, 78810, 192613, 107616, 220589, 178600,
    247900, 265541, 124282, 260236, 133219, 73878, 129029, 223987, 312621, 325351, 62897]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [261389, 9099, 126982, 102354, 91433, 224846, 23093, 29842, 153143, 102525, 52897, 164319,
    172731, 56038, 181304, 9612, 31356, 127166, 51102, 76653, 98613, 13027, 25560, 40787, 80251,
    54025, 120258, 103973, 91967, 28508, 226847, 92317, 92370, 132594, 30041, 10207, 56007, 91911,
    10050, 132222, 41436, 262317, 147130, 112144, 11377, 78247, 267536, 258745, 112585, 251776,
    203420, 101278, 173597, 200950, 123257, 106670, 163668, 12969, 347423, 293658, 6229, 300972,
    193817, 124282, 362265, 196487, 99437, 62481, 272753]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [9117, 102355, 224846, 126982, 153143, 172731, 29842, 22863, 9401, 52897, 164319, 181293,
    191335, 37234, 224456, 109567, 51102, 10214, 76653, 31361, 13027, 25560, 80251, 10015, 35572,
    161640, 112144, 243520, 226847, 92317, 105861, 134926, 197349, 49893, 241168, 54005, 82185,
    154161, 80642, 57652, 147130, 24026, 112052, 78247, 306177, 189019, 247506, 112585, 81392,
    251776, 203420, 243604, 156420, 57522, 107534, 293658, 193817, 347810, 124282, 362265, 320463,
    284986, 325166, 62481, 336651]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [9117, 22321, 102355, 22338, 40284, 52897, 127019, 34172, 27459, 126982, 27486, 37562, 48150,
    40328, 48186, 40918, 75601, 202231, 224846, 40879, 27698, 109567, 31088, 134807, 75745, 9503,
    22569, 29952, 103437, 48195, 30948, 219421, 80237, 22863, 9205, 113779, 219437, 235931, 33639,
    75630, 28016, 127239, 9401, 146743, 175, 83102, 54351, 86260, 10166, 23018, 181293, 251505,
    232, 28118, 191335, 131689, 82185, 242697, 183157, 56094, 10336, 35708, 103396, 51102, 28168,
    89200, 91537, 164421, 41013, 41391, 89563, 10045, 34910, 117808, 34491, 41229, 31361, 10755,
    10783, 318455, 31191, 120726, 120627, 49893, 64506, 109970, 54005, 50303, 175427, 10789,
    262658, 129506, 170255, 237929, 170044, 101094, 23046, 35572, 56176, 102216, 314631, 78182,
    251752, 214424, 172719, 160939, 80778, 197349, 10207, 51058, 10214, 37618, 80813, 164510,
    76497, 103543, 145823, 224456, 191605, 181690, 306177, 226847, 165831, 24956, 132196, 67534,
    1117, 77166, 85867, 101439, 28147, 55617, 76222, 241168, 103519, 83538, 1305, 197439, 297395,
    154161, 226327, 147251, 24026, 57005, 215551, 28244, 221612, 87442, 348178, 87458, 159219,
    226803, 93675, 206436, 247506, 112585, 105213, 276213, 105382, 243604, 198067, 156428, 317287,
    327538, 177147, 215947, 77739, 57522, 3111, 24912, 154431, 134926, 10015, 101413, 28054, 1219,
    23858, 242213, 170518, 92028, 114180, 226229, 219757, 215258, 164888, 211298, 101156, 134216,
    12195, 57652, 155735, 153323, 303266, 137485, 23777, 241264, 282979, 241569, 32252, 258728,
    114333, 112369, 137820, 57942, 223647, 78247, 66655, 185635, 258745, 222372, 122907, 222311,
    152140, 164058, 12653, 130525, 159490, 155334, 68530, 145999, 177502, 166862, 51554, 105505,
    100053, 32473, 226669, 183662, 90334, 12806, 225935, 32064, 105670, 34408, 238246, 51640,
    92491, 113905, 50043, 58640, 296453, 327592, 191392, 192613, 267819, 344246, 331425, 91277,
    220589, 319975, 186861, 145147, 124282, 239238, 189597, 327443, 268924, 242540, 194354,
    125750, 158728, 218374, 284986, 245988, 284140, 325166, 256823, 260236, 352286, 73836, 133219,
    180231, 250632, 296613, 107951, 223987, 74303, 240730, 62481, 199676, 142349, 47849, 111024,
    353690, 240141, 21906, 356128, 98227, 62897, 48037, 142903, 360071, 98318, 336651]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75385, 254, 30977, 29835, 31087, 29856, 85557, 51031, 203528, 52759, 87097, 109764, 127092,
    90957, 30133, 155273, 243509, 11401, 22548, 27616, 75961, 104387, 50932, 243060, 120330,
    111128, 215098, 1275, 91743, 85907, 112144, 190250, 32089, 159657, 127054, 158903, 236167,
    86320, 104526, 252664, 129556, 82357, 219577, 236606, 86987, 219983, 165260, 30354, 171132,
    11609, 234994, 121210, 67720, 243394, 170874, 156443, 67363, 220395, 138339, 265819, 240595,
    355134, 254749, 288424, 218421, 155055, 350856, 155441, 269528, 355815, 97659, 345371, 180564,
    205479, 360148, 312621, 151831, 325351, 246828]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22276, 40258, 30977, 29835, 40946, 29856, 203528, 127092, 302053, 85557, 242830, 90957, 136897,
    104335, 85907, 38527, 303387, 109764, 175410, 13027, 104145, 27616, 75961, 9945, 243060,
    120330, 111128, 1275, 222192, 223612, 161640, 52812, 191771, 200983, 39727, 127054, 9384,
    158903, 86320, 80392, 50932, 252664, 127707, 82226, 225914, 23453, 86987, 114222, 302188,
    84135, 11609, 87428, 57094, 121210, 121561, 112564, 234927, 106018, 114460, 357026, 211081,
    106260, 128469, 170874, 156443, 67363, 35049, 173657, 159657, 347810, 355134, 254749, 124979,
    283861, 350856, 328193, 269528, 239967, 151535, 74640, 360148, 312621, 325351, 246818]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [75385, 40258, 153143, 9331, 127, 30977, 29835, 29842, 31087, 40946, 22703, 85557, 203528,
    29856, 109764, 127092, 302053, 155273, 99957, 13027, 25560, 22548, 75961, 9945, 120330,
    111128, 91743, 76653, 85907, 120303, 279750, 161640, 11401, 243534, 92317, 32089, 39727,
    105861, 159657, 127054, 27616, 158903, 236167, 50932, 252664, 127707, 219577, 82226, 236606,
    86987, 154248, 121933, 11609, 57094, 136940, 121561, 12458, 106018, 357026, 247570, 243394,
    156443, 67363, 200981, 265819, 293658, 193817, 347810, 362265, 124979, 18952, 245925, 328193,
    360148, 263148]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [22276, 75385, 40258, 30935, 30977, 31087, 40946, 231395, 22703, 302053, 82115, 155273, 104335,
    38527, 303387, 175410, 13027, 9384, 75961, 243060, 99957, 120303, 197694, 161640, 52812,
    243534, 92317, 191771, 200981, 39727, 173657, 127046, 158903, 275265, 50841, 113795, 1161,
    127707, 82226, 50964, 225914, 114222, 302188, 154248, 121933, 11609, 147330, 57094, 136940,
    121210, 121561, 12458, 234927, 106018, 114460, 357026, 66887, 35049, 32603, 296470, 354288,
    293658, 193817, 355134, 124979, 328193, 312621, 263148, 151847]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [75385, 52518, 82029, 27459, 126982, 34173, 48150, 37562, 224846, 134807, 29842, 91360, 127064,
    109567, 153143, 31087, 251505, 50794, 172800, 172731, 9503, 9335, 27698, 80260, 246950, 257,
    80251, 103437, 164319, 55150, 109619, 113779, 34802, 119983, 91537, 137209, 75961, 302004,
    37234, 231704, 28118, 9399, 38361, 907, 146843, 158937, 164364, 91743, 191335, 153739, 9945,
    56190, 258177, 31361, 184861, 109764, 318455, 104950, 76753, 37618, 109970, 120303, 31642,
    120627, 49893, 127984, 103519, 80813, 76653, 236606, 263230, 76497, 226111, 320530, 251752,
    87442, 32089, 240893, 160939, 55617, 155273, 241168, 12195, 28508, 103543, 57109, 262326,
    122004, 25560, 92317, 13398, 248799, 78778, 132196, 67508, 58640, 67534, 1117, 134926, 101413,
    203230, 24289, 120330, 76218, 104423, 219626, 56161, 219577, 166002, 80891, 251531, 128005,
    170635, 3411, 66559, 81220, 65819, 11693, 147128, 50454, 32252, 57005, 131975, 12452, 87458,
    90159, 200361, 296444, 243520, 112585, 132017, 226621, 175679, 115420, 3111, 67495, 163668,
    51280, 101439, 1161, 170518, 51721, 197000, 51734, 112257, 154248, 165260, 78076, 57741,
    91030, 86398, 147100, 221968, 2528, 67616, 154296, 25288, 202489, 151995, 131528, 152007,
    252329, 56520, 28240, 176429, 243358, 192246, 192263, 258745, 222358, 222372, 81392, 176865,
    184929, 94174, 83860, 2755, 251776, 203420, 155334, 67712, 77633, 183663, 243394, 13885,
    92491, 200981, 133835, 262735, 43085, 347423, 300670, 296959, 191392, 252489, 116709, 212260,
    227614, 149177, 225263, 59154, 283174, 304180, 293658, 17366, 95202, 6130, 348709, 71263,
    59606, 208370, 300972, 342469, 178880, 88639, 190771, 356054, 145147, 353783, 174528, 72245,
    347810, 168192, 124282, 174546, 283522, 95774, 268547, 145773, 187261, 268920, 312411, 60909,
    260020, 218374, 315918, 49269, 191036, 350692, 357626, 224996, 180168, 277626, 213270, 352286,
    344173, 355815, 297151, 62462, 180485, 62481, 324430, 143911, 182860, 113567, 102148, 142682,
    221281, 109211, 27343, 299372, 131022, 22044, 48037, 275047, 219328, 98318]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [102354, 82034, 261389, 127019, 91435, 75745, 203528, 219437, 50901, 230849, 254, 27486, 40879,
    127, 127054, 48203, 40328, 75609, 31088, 48186, 75630, 51031, 175, 28017, 89563, 10755, 22571,
    52718, 202231, 127092, 214947, 41229, 64587, 55397, 30041, 86260, 170988, 120726, 164724,
    64324, 98613, 28155, 23046, 87099, 1193, 50303, 120258, 261705, 102216, 147251, 65902, 78182,
    215551, 352712, 101278, 92370, 93126, 226659, 236794, 132594, 111534, 77166, 88867, 85867,
    104526, 252664, 28052, 55742, 215102, 82357, 10050, 54025, 83456, 64419, 86987, 219983,
    145857, 80903, 196284, 241583, 155760, 145823, 135007, 315186, 121547, 221612, 348178, 226803,
    222311, 152140, 237964, 110110, 189166, 67218, 177159, 106670, 92467, 181872, 167489, 91277,
    270475, 208303, 6229, 327417, 146168, 73836, 260267, 328630, 345371, 327495, 114030, 294725,
    272753]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [40258, 22338, 127019, 127239, 52897, 75601, 75745, 127, 31088, 40879, 54351, 40946, 50695,
    52718, 48186, 40328, 219437, 48316, 175, 181293, 76019, 75630, 86260, 56094, 29952, 22703,
    28017, 82115, 10755, 119833, 202231, 120726, 197349, 164510, 34491, 41229, 214424, 56152,
    1305, 10070, 50303, 64324, 226327, 258717, 215947, 22548, 77166, 23858, 23382, 215102, 23125,
    256919, 147251, 78182, 215551, 224456, 221612, 103570, 352712, 198067, 177147, 156468, 111534,
    224306, 1336, 85867, 28052, 23046, 120400, 1219, 76442, 102216, 86987, 211298, 101156, 155735,
    236212, 80901, 299538, 153323, 207106, 282979, 241569, 145823, 147330, 129608, 121547, 348178,
    105989, 206436, 92952, 122899, 106018, 222311, 247506, 276213, 152140, 12653, 357026, 66887,
    226659, 222059, 67218, 12806, 156420, 225935, 177159, 105861, 91277, 186861, 95159, 290210,
    208397, 296571, 189597, 73836, 296613, 180473, 199991, 111024, 98227, 263148]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 102354, 22376, 254, 75453, 127, 40328, 40946, 33562, 82034, 230849, 242911, 91435, 63178,
    275265, 221444, 9547, 29926, 82115, 164724, 23410, 30041, 28017, 56152, 230652, 64587, 83300,
    56679, 240225, 111534, 257047, 28373, 112241, 1144, 28155, 120400, 56016, 202455, 65902,
    242361, 352712, 155953, 39637, 176748, 77166, 10015, 88867, 32161, 91049, 82357, 127707,
    10050, 54025, 146818, 64324, 297400, 86987, 143189, 65400, 15271, 155117, 51962, 92370,
    247570, 166470, 67218, 173597, 317309, 25846, 261432, 302504, 167489, 272631, 54224, 70821,
    329165, 273472, 6229, 343003, 291973, 187371, 296571, 354460, 273889, 363525, 180110]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 37175, 40258, 30935, 127, 82034, 75453, 82115, 22376, 40879, 33562, 48316, 30041, 75745,
    63178, 202231, 31088, 50303, 40946, 9541, 48366, 120726, 202455, 48186, 120400, 23858, 82226,
    65236, 3225, 164667, 91049, 1305, 64761, 311112, 211298, 164899, 65263, 76710, 282979, 241583,
    145823, 188805, 271137, 283077, 155117, 51962, 247570, 67218, 177159, 39637, 202730, 39727,
    167489, 230315, 72979, 218398, 180110]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [37175, 22321, 30935, 40258, 22338, 75453, 126982, 148, 134807, 80237, 224846, 40879, 27486,
    153143, 29842, 37562, 127, 22863, 202231, 219421, 27698, 109567, 9331, 75745, 31088, 29952,
    31087, 127239, 48186, 48316, 103437, 40946, 75630, 172731, 63178, 158883, 9401, 425, 28016,
    28118, 164457, 181293, 76019, 183159, 120400, 33595, 242697, 56094, 76653, 214816, 37234,
    82115, 242830, 236167, 50841, 214975, 91049, 103396, 270203, 99957, 50303, 85380, 191335,
    252461, 158937, 41013, 49893, 164510, 114124, 262658, 129506, 320530, 197731, 302053, 10015,
    88866, 120726, 3225, 109970, 31642, 201544, 39249, 224456, 101063, 83317, 83300, 164667,
    10044, 1305, 82226, 50435, 13027, 145823, 223409, 136940, 243534, 25560, 67218, 39727, 76753,
    55617, 23858, 136914, 76442, 241168, 35572, 127707, 170518, 297395, 51721, 65263, 314642,
    76710, 65819, 282979, 128111, 161640, 144298, 153178, 24026, 28240, 12458, 243358, 87458,
    176843, 226847, 106018, 12653, 186036, 247570, 131412, 170805, 156428, 225935, 132196, 105861,
    67534, 134926, 25080, 203230, 83538, 80813, 219577, 64783, 80610, 165148, 101126, 156552,
    114180, 197000, 311112, 219757, 112257, 164888, 211298, 12363, 154296, 241583, 258728, 279750,
    57005, 166199, 147330, 258745, 206436, 222372, 122907, 222311, 112585, 92317, 176557, 252909,
    161681, 243576, 51962, 243604, 68530, 66887, 224099, 67919, 128469, 119241, 215892, 165653,
    166862, 38091, 203709, 41920, 78636, 226659, 198067, 32065, 177147, 248799, 177159, 51640,
    249148, 92491, 200981, 39637, 133835, 100088, 67495, 32603, 58640, 296470, 205712, 115762,
    106999, 359633, 195566, 209439, 186545, 91277, 60421, 327443, 46332, 124979, 60909, 290355,
    7967, 72979, 19741, 269326, 125714, 325118, 125748, 47059, 248420, 297450, 218398, 152699,
    175052, 73836, 33302, 296613, 108190, 180473, 180485, 202051, 269692, 301477, 328987, 302032,
    119666, 199676, 142349, 278352, 250187, 151535, 199993, 111024, 114031, 353690, 240141, 27343,
    98227, 263148, 98304, 336651]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [75385, 34173, 127019, 102355, 22581, 246948, 113779, 9503, 86260, 56190, 251505, 23018, 91537,
    170044, 10166, 91743, 34910, 146843, 102216, 80251, 34802, 85867, 51058, 10648, 37704, 27459,
    318455, 120627, 155273, 37618, 236606, 41229, 240809, 302542, 188721, 165831, 163668, 31191,
    86797, 75961, 1117, 77166, 76222, 23046, 10207, 10755, 32252, 87442, 348178, 121561, 247506,
    152140, 130525, 177419, 13885, 57522, 43085, 225263, 268924, 194354, 230403, 285068, 245925,
    19974, 218374, 325166, 213270, 62897]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [75385, 22278, 34172, 102355, 127019, 22374, 231395, 91487, 22508, 246948, 9541, 113779, 56190,
    251505, 86260, 170044, 91743, 104335, 34910, 50964, 38152, 111535, 91537, 38918, 51058, 10336,
    24056, 27463, 318455, 51094, 172719, 85867, 120627, 23371, 37618, 175427, 41229, 302188,
    52812, 31191, 1117, 76222, 113795, 10207, 10755, 10648, 226229, 272982, 284415, 348178, 65577,
    121561, 241209, 247506, 130525, 165831, 105670, 34408, 57522, 225263, 202307, 194354, 285068,
    218374, 145794, 133219, 318416, 203085, 74303, 196037, 62897]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [75385, 52518, 80218, 34173, 22376, 91360, 231395, 80260, 98462, 246948, 91487, 22581, 37219,
    251505, 34802, 302004, 146843, 27463, 33562, 91537, 136612, 51058, 91743, 56190, 80251, 9503,
    318455, 240893, 120330, 202455, 41229, 302188, 2672, 24056, 101243, 202730, 163668, 50794,
    274752, 1117, 76218, 64761, 164899, 263436, 66590, 188805, 56520, 284415, 121547, 36215,
    241209, 13163, 203420, 92370, 67508, 203910, 300670, 339326, 225263, 268920, 218374, 344173,
    355815]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [22278, 52518, 80218, 40774, 34172, 22376, 129380, 102355, 214794, 83114, 104161, 38324, 37219,
    91487, 22508, 22581, 34842, 64210, 251505, 98462, 246948, 302004, 50964, 27463, 104145,
    136612, 91743, 104335, 146843, 38152, 55505, 252543, 31191, 51058, 2672, 272982, 284415,
    65577, 121561, 241209, 202730, 50794, 276146, 90957, 86320, 80392, 38918, 23598, 23371,
    222199, 64761, 302188, 252422, 66590, 284858, 52812, 258547, 337515, 247506, 92370, 165896,
    57522, 339326, 96796, 296829, 151498, 74640]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7, 82029, 9110, 37195, 52518, 30935, 9149, 34173, 102354, 127019, 22376, 30959, 127, 48195,
    90930, 40301, 129867, 137151, 240, 127166, 33734, 22744, 51081, 9432, 230849, 129403, 33562,
    50758, 91450, 34843, 214888, 127184, 9547, 63420, 229979, 130021, 37648, 242911, 55224, 91551,
    75963, 22761, 569, 241997, 236154, 164421, 34248, 63661, 196946, 111647, 197601, 52761,
    275265, 86797, 111847, 64120, 206936, 175575, 219614, 173079, 23410, 10755, 206029, 261258,
    776, 80251, 790, 219667, 221465, 54025, 197677, 127370, 38203, 964, 203230, 56679, 241168,
    127470, 38931, 50999, 76140, 818, 315090, 225914, 203601, 160495, 76753, 53036, 120242, 35613,
    30057, 10050, 112085, 28373, 120599, 120433, 82226, 104768, 63925, 1161, 100868, 82357,
    131768, 10982, 202455, 127707, 76341, 265340, 65028, 88945, 236801, 190082, 238286, 215244,
    159404, 215281, 166002, 100294, 170584, 170635, 101531, 1931, 143189, 267408, 160589, 10265,
    222209, 170414, 28812, 209989, 65109, 238020, 81132, 170561, 243283, 144148, 288957, 134169,
    101518, 196621, 76921, 25194, 258193, 1952, 57758, 65391, 173394, 215687, 2574, 43126, 65400,
    190120, 67616, 266312, 186135, 65445, 50378, 37930, 35719, 336157, 247257, 164877, 203650,
    3341, 283015, 28006, 57741, 251706, 120798, 36183, 83658, 121337, 144246, 92135, 120821,
    25241, 85930, 262155, 121380, 173208, 147128, 56920, 13064, 219814, 260764, 152920, 132271,
    265384, 276498, 102242, 203163, 211333, 25640, 54475, 307490, 25659, 166826, 224107, 156224,
    184260, 58505, 243913, 122372, 148108, 119257, 91142, 90346, 39637, 294739, 94071, 39727,
    43049, 15576, 37477, 159657, 77126, 24307, 77969, 92051, 65095, 66464, 82617, 242320, 340909,
    250315, 252355, 247184, 66667, 58063, 25560, 112432, 13224, 115084, 147853, 205701, 138853,
    101661, 247509, 92290, 247540, 58124, 85463, 36273, 57322, 115173, 222555, 43364, 200270,
    190275, 357026, 43822, 256335, 154179, 114562, 13493, 15440, 297641, 128429, 67944, 265406,
    206637, 12673, 283092, 48802, 39555, 110229, 66175, 287287, 32448, 214432, 42707, 238143,
    105567, 138704, 66216, 293913, 42755, 3067, 106531, 33799, 67265, 248799, 171726, 14021,
    67394, 133835, 43752, 243849, 176748, 77884, 53532, 135376, 58682, 247238, 120674, 247482,
    161665, 164036, 14240, 189008, 122099, 258745, 92980, 293881, 36260, 263295, 267562, 42443,
    58244, 81428, 240405, 93140, 93768, 110120, 67720, 4602, 215986, 226621, 225028, 175766,
    90276, 166860, 191727, 101329, 253410, 25743, 313060, 13617, 24642, 173538, 42702, 159585,
    131448, 28619, 23801, 118356, 127892, 198331, 32050, 297674, 122562, 132135, 87636, 170811,
    48882, 165801, 161720, 42884, 24765, 13885, 101389, 42916, 111630, 177155, 67348, 285229,
    48627, 171683, 190359, 105780, 105803, 24146, 32089, 93418, 77842, 100007, 224482, 282847,
    177840, 163153, 209392, 267769, 236915, 190417, 354867, 273086, 279930, 360481, 330404,
    263615, 233218, 249647, 244200, 148621, 357943, 154571, 267870, 267873, 69714, 198479, 110496,
    69779, 331949, 297875, 116224, 253735, 212147, 244333, 148845, 171843, 5356, 257441, 262401,
    207985, 16488, 110637, 257172, 203477, 267967, 298000, 278485, 193007, 94590, 287645, 167471,
    291401, 247754, 212303, 94692, 298032, 16923, 272629, 294144, 298054, 157169, 298079, 139848,
    212312, 162078, 355435, 160090, 70670, 94845, 315469, 312203, 157295, 331319, 5889, 254049,
    256555, 59215, 95008, 283174, 17237, 254132, 319985, 295530, 32898, 34622, 291596]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [162948, 289372, 307809, 193292, 17521, 6556, 322969, 261678, 287852, 36727, 323645, 363541,
    345682, 225292, 17696, 212569, 262805, 307908, 328462, 268428, 71670, 59985, 193620, 172008,
    298236, 7057, 298291, 153383, 363565, 71853, 239085, 300471, 71902, 7191, 206959, 298355,
    281930, 360577, 268495, 189530, 343217, 204696, 239149, 331585, 298428, 333096, 305774,
    343003, 72245, 196327, 193913, 132914, 289695, 72431, 248025, 158089, 304381, 187261, 245212,
    18280, 343020, 298533, 7700, 128940, 193987, 298560, 248095, 292041, 228669, 124496, 298579,
    145671, 326809, 72599, 254634, 248190, 152472, 124801, 140997, 273889, 228788, 318632, 351434,
    96248, 270988, 290341, 350254, 124998, 280716, 347400, 7933, 205816, 245595, 201895, 297061,
    39905, 357065, 269191, 248314, 179603, 250405, 252117, 199029, 298601, 333367, 283834, 310801,
    53698, 310829, 279356, 168729, 298790, 362414, 296010, 158756, 298950, 73546, 97138, 97167,
    218479, 141759, 298988, 73624, 245968, 361168, 246025, 145348, 299008, 292608, 175038]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [75385, 26, 50197, 75429, 82034, 90904, 22527, 235477, 50901, 224837, 91435, 136145, 100676,
    242787, 30041, 37855, 75713, 54564, 52542, 153139, 111534, 63618, 55204, 145375, 146432,
    85298, 232516, 145392, 52556, 9503, 75849, 82051, 375, 28017, 91476, 88853, 215215, 40328,
    63360, 55028, 31604, 183020, 203528, 188627, 219475, 37254, 118901, 99610, 41290, 172731,
    257213, 35387, 1117, 76268, 83389, 77166, 101439, 55742, 127409, 23832, 55631, 164719, 1443,
    247045, 1508, 165160, 1002, 170988, 120733, 101101, 135059, 219626, 64625, 10463, 170380,
    31828, 32210, 24329, 197288, 261405, 64895, 65198, 332942, 54645, 326507, 42117, 2744, 105305,
    147598, 223667, 267398, 51626, 115484, 112946, 211434, 13995, 161331, 41996, 80749, 75880,
    164699, 240893, 34270, 155465, 171006, 98576, 10017, 120423, 38731, 55846, 85893, 56046,
    55765, 153580, 37589, 219638, 164641, 10093, 89929, 64854, 104817, 112364, 117970, 42053,
    243141, 1798, 65267, 83784, 131098, 127770, 270280, 221968, 322027, 65868, 230697, 57810,
    56395, 65943, 120879, 103563, 92193, 170717, 215697, 51253, 184929, 66814, 235083, 106073,
    2755, 232999, 92370, 58277, 226427, 138550, 186268, 4567, 185772, 42668, 148171, 144408,
    13713, 81457, 121855, 118392, 43636, 32491, 170850, 316792, 170928, 14965, 67313, 243830,
    122728, 222068, 123291, 165897, 68334, 160667, 32566, 57551, 210128, 247663, 67495, 67516,
    103635, 99081, 66461, 67593, 163668, 77925, 105895, 302504, 107116, 139332, 340280, 244118,
    285507, 107562, 263974, 342911, 107633, 167742, 281528, 81771, 52289, 17147, 18092, 302850,
    279000, 356203, 146253, 168251, 168301, 305112, 301805, 46113, 158142, 204786, 316535, 358376,
    141088, 269041, 326157, 245542, 7947, 7998, 269124, 179582, 338901, 204910, 96481]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [75394, 164319, 170090, 317394, 40919, 127128, 164364, 83481, 214701, 85351, 210843, 63877,
    64354, 10682, 64307, 219548, 83457, 120501, 80539, 27643, 100860, 81059, 100788, 117831,
    159369, 105019, 100810, 54535, 104526, 51143, 50946, 98598, 23256, 1263, 32186, 103519,
    112346, 118033, 262137, 144325, 176792, 2528, 110048, 58271, 14547, 267493, 51992, 209356,
    52851, 118315, 340232, 122508, 87591, 216085, 93287, 30517, 173601, 58592, 127966, 115620,
    272969, 107091, 282409, 273114, 280076, 274569, 311854, 216988, 45749, 288055, 146274, 337760,
    302171, 146566, 274687]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [75394, 27486, 164241, 164319, 317394, 170090, 75532, 22779, 163396, 164364, 83481, 35708,
    224197, 219548, 31642, 214701, 242675, 63877, 64354, 30080, 10682, 117831, 252706, 181756,
    100860, 98598, 55830, 1263, 32186, 103519, 197000, 271162, 118033, 1947, 2528, 2550, 57833,
    191669, 110048, 14547, 68113, 122508, 86380, 216085, 89032, 93287, 325515, 14040, 58592,
    282409, 244410, 5456, 211560, 267906, 263967, 274569, 311854, 45749, 288055, 314703, 302171]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [230802, 317394, 170090, 48177, 27430, 75532, 40919, 158962, 35298, 83241, 85351, 63407, 63265,
    55078, 83481, 120501, 91345, 214701, 242675, 10682, 83457, 80539, 27643, 27676, 98598, 23256,
    64306, 100794, 144012, 81097, 325515, 55331, 54535, 104423, 50946, 144860, 55830, 91931,
    197000, 11488, 80642, 112350, 105019, 262137, 78173, 188944, 191669, 39458, 58271, 270945,
    13409, 14547, 267493, 118315, 210229, 68113, 220247, 340232, 226497, 93287, 225934, 173601,
    238241, 14040, 15138, 94431, 282409, 198376, 192877, 280076, 116481, 244410, 216774, 216988,
    45749, 146274, 302171, 284469, 315734, 358852, 274687, 18943]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [230802, 98399, 164319, 317394, 48177, 27430, 75532, 63407, 158962, 163396, 35708, 40919,
    164364, 55078, 63265, 242675, 64354, 224197, 120501, 31642, 203619, 10287, 100794, 163311,
    144012, 81097, 24289, 104423, 50946, 98598, 144860, 55830, 33862, 197000, 11488, 147203,
    80642, 112350, 105019, 258097, 146952, 2485, 57833, 78173, 191669, 28536, 13409, 118315,
    68113, 340232, 177402, 89032, 93286, 225934, 59061, 325515, 14040, 114971, 15138, 94431,
    280076, 116481, 244410, 5456, 216774, 216988, 194003, 146274, 286164, 18943, 245654]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [82034, 35268, 22527, 29842, 75532, 100724, 27698, 153139, 164319, 37855, 136145, 100676, 30041,
    375, 91435, 232516, 145392, 55048, 23203, 55028, 9399, 246950, 9416, 164364, 63618, 9503,
    55204, 113746, 119983, 52556, 31151, 88659, 37255, 183232, 35708, 35346, 63399, 665, 261778,
    203619, 146843, 41068, 55631, 215191, 31642, 50874, 137296, 252642, 38527, 29974, 265289,
    28017, 318455, 28168, 136185, 932, 1117, 35639, 104150, 172731, 88853, 171006, 219526, 224197,
    33862, 265268, 41290, 1002, 104423, 103951, 88678, 257213, 146752, 242675, 120627, 55742,
    24289, 85893, 76268, 188689, 28765, 118901, 42117, 34270, 120423, 64625, 248707, 54014,
    272820, 279800, 81159, 290655, 103563, 92193, 137761, 37589, 219569, 197000, 164888, 294863,
    137373, 267361, 272834, 290405, 65868, 230697, 28508, 28996, 191669, 94215, 58592, 120543,
    170988, 240893, 101439, 215102, 32210, 147203, 89978, 154248, 161068, 54645, 65267, 188900,
    24395, 1872, 221968, 134238, 2081, 57810, 57833, 32252, 279750, 220070, 28536, 102897, 260805,
    56520, 24030, 152783, 203765, 143322, 188726, 92317, 81392, 137842, 163527, 115140, 3757,
    195459, 122336, 48734, 52617, 112726, 138885, 87322, 121802, 144408, 118392, 175679, 240435,
    67218, 93286, 137909, 325515, 41996, 114971, 24250, 163668, 28147, 98576, 219638, 1193, 76653,
    98815, 155647, 65142, 42053, 173364, 98823, 31842, 90015, 120906, 83784, 12272, 91030, 196284,
    322027, 82416, 92771, 2060, 154296, 152007, 65979, 102937, 275844, 105129, 25523, 203246,
    147839, 92972, 227007, 200231, 112652, 2744, 159460, 184929, 51908, 235066, 235083, 145890,
    2755, 232999, 181756, 92370, 100412, 12663, 39048, 257626, 32441, 154335, 177539, 42545,
    51554, 2915, 152205, 37465, 13645, 220247, 13713, 4181, 191748, 3074, 156339, 24731, 42835,
    114794, 89032, 32065, 170928, 257389, 25846, 35025, 118408, 123291, 106762, 57551, 14040,
    210128, 297524, 247663, 67495, 4813, 67508, 14140, 67593, 347423, 139332, 148564, 296963,
    204033, 322074, 49043, 300724, 148655, 346798, 167159, 300812, 5456, 119402, 211560, 252489,
    116709, 90683, 291350, 149234, 263967, 263974, 341139, 5778, 281528, 247801, 300903, 293656,
    313662, 182280, 313943, 17294, 217107, 17366, 299744, 186884, 217190, 362160, 363518, 322343,
    299823, 208548, 350639, 224255, 300549, 210510, 197375, 287961, 299904, 304349, 278792, 45851,
    189537, 245154, 46113, 26690, 200494, 295781, 206035, 72710, 179366, 268920, 334940, 245499,
    326829, 358376, 146639, 245573, 204910, 345252, 168546, 96685, 46569, 298780, 194418, 8879,
    130824, 245952, 350692, 277578, 260207, 292639, 187861]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [75385, 50197, 90904, 75394, 75429, 257015, 50901, 9198, 27463, 75713, 54564, 251505, 170090,
    146432, 75849, 222165, 215215, 82051, 64354, 9281, 111534, 31604, 181347, 120212, 22779,
    40328, 312, 113779, 247045, 64307, 145699, 183020, 242787, 203528, 23093, 219475, 135059,
    91743, 64587, 31087, 188627, 101101, 103519, 10093, 64059, 117831, 234880, 35387, 65943,
    67666, 120733, 63943, 219626, 55830, 1263, 55846, 164724, 56046, 164641, 236606, 197288,
    170547, 42043, 117970, 131383, 236850, 225103, 2528, 2550, 25288, 120879, 145841, 272348,
    240380, 13186, 138452, 115098, 114511, 110048, 92345, 101278, 192331, 118217, 14547, 110110,
    14586, 4567, 92491, 211434, 85995, 103635, 99081, 77925, 105895, 302504, 107116, 267906,
    281510, 204331, 311854, 18092, 279000, 146253, 158200, 124742, 152530, 283711, 362945, 274006,
    125049, 7947, 269124, 338901]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [75385, 27453, 75394, 257015, 22471, 75457, 50901, 75429, 224846, 27463, 126982, 9198, 251505,
    37562, 63178, 98399, 50231, 158870, 80346, 9365, 82115, 86824, 55056, 111534, 120212, 40328,
    312, 113779, 91743, 10093, 64354, 23093, 31087, 134926, 55816, 64587, 184861, 88867, 51280,
    1263, 103519, 236606, 64059, 51721, 24005, 13186, 248966, 282510, 284624, 85995, 58640, 51652,
    80304, 89534, 51152, 219626, 145527, 235491, 86987, 11521, 236850, 2528, 2550, 232046, 50450,
    25288, 65435, 131528, 131986, 25503, 222358, 237785, 163586, 155330, 203788, 123033, 226676,
    339816, 92491, 290485, 78746, 105895, 302504, 107545, 145147, 18092, 300197, 283711, 179505,
    60973, 224996]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [75385, 50197, 75429, 22471, 27430, 50901, 85298, 27463, 63178, 75713, 52542, 109543, 98399,
    22646, 214794, 54564, 145375, 100782, 604, 75849, 40919, 63265, 222165, 86824, 64354, 82051,
    146432, 9281, 111534, 158962, 83241, 181347, 215215, 9365, 247045, 31604, 145699, 183020,
    75553, 203528, 55078, 275253, 164755, 135059, 83389, 40328, 84049, 31309, 10463, 55816,
    144860, 81097, 80642, 41475, 51253, 67666, 122258, 188627, 155465, 49893, 231691, 55846,
    56046, 153580, 1508, 10287, 252588, 35387, 86987, 171033, 221526, 197288, 112364, 112257,
    11521, 117970, 332942, 258097, 57690, 131098, 2485, 91979, 56395, 102918, 138037, 90159,
    247503, 114481, 36242, 13409, 4567, 185772, 226596, 111284, 122440, 339816, 211434, 15138,
    99081, 324894, 87740, 115879, 244341, 16302, 49062, 59182, 275464, 18092, 289678, 302850,
    146245, 237226, 194003, 158200, 245418, 141010, 152530, 274006, 60973, 18943, 245654]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [75385, 50197, 126982, 37839, 75453, 54802, 37562, 27430, 50900, 224846, 22646, 109543, 75713,
    9365, 63178, 214794, 9178, 214945, 27463, 98399, 251505, 312, 222165, 202231, 86824, 146432,
    23182, 80346, 50231, 158962, 137168, 120212, 50794, 31087, 113779, 83241, 188627, 276146,
    146669, 134926, 49893, 55078, 51652, 10463, 64059, 51721, 81101, 30107, 41475, 51253, 122258,
    253240, 98598, 231691, 76442, 144860, 55846, 10287, 252588, 165148, 171033, 221526, 66530,
    50450, 226823, 337515, 114481, 101695, 241341, 192331, 118217, 155330, 148154, 13689, 226676,
    339816, 78692, 211434, 284624, 85995, 57560, 216138, 24179, 15138, 177891, 198376, 256972,
    333847, 107545, 198745, 59182, 59285, 289678, 302850, 300197, 124742, 245418, 141010, 283711,
    60973, 363445, 201435, 245654, 83039, 297078]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [75385, 50197, 90904, 230802, 27430, 75532, 129380, 235477, 30041, 246918, 136145, 104161,
    100676, 98399, 232516, 145392, 85298, 40919, 50223, 242795, 203528, 37855, 9365, 54564,
    214794, 75849, 48177, 143, 153139, 23203, 75713, 31233, 145375, 146432, 9399, 246948, 270204,
    197256, 604, 55204, 35298, 63407, 158962, 83241, 202231, 52556, 9503, 317394, 33613, 37254,
    222165, 22646, 63265, 55028, 188627, 28017, 175564, 203619, 63360, 31604, 183020, 181347,
    55078, 242675, 257213, 118901, 64306, 99610, 41290, 28168, 136185, 27643, 120423, 33862,
    100794, 265268, 163311, 89242, 52528, 120543, 171006, 64625, 55816, 144860, 55846, 85893,
    56046, 83389, 35387, 93604, 1002, 127409, 23832, 155273, 10017, 40457, 113800, 98598, 247045,
    1508, 91931, 27897, 284397, 188900, 258097, 57690, 80749, 56195, 120733, 101439, 219626,
    231683, 55830, 164725, 64500, 10287, 76268, 85582, 164795, 2188, 159057, 171033, 137655,
    81097, 65126, 215259, 197288, 112350, 261405, 332942, 152746, 65267, 24395, 143132, 250294,
    1872, 65868, 41475, 57833, 103563, 203765, 188726, 137842, 2744, 191379, 4501, 122258, 118256,
    122417, 13645, 68127, 220247, 53197, 144408, 13713, 341880, 161331, 41996, 127560, 28155,
    155465, 23041, 104423, 50946, 38731, 10463, 153580, 63828, 89929, 165160, 164814, 64854,
    102798, 221526, 32210, 80642, 51397, 272820, 170547, 54645, 243270, 120742, 131383, 12272,
    196284, 271125, 154124, 65918, 165383, 40438, 191669, 155562, 28536, 51253, 131989, 102937,
    90107, 138037, 190137, 128182, 191707, 105129, 189024, 92972, 290995, 138470, 143322, 66090,
    114481, 159460, 105305, 93725, 235066, 145890, 215789, 243554, 270945, 58277, 52592, 243590,
    186268, 4567, 185772, 42668, 153369, 210229, 78480, 243692, 340232, 13689, 52065, 143263,
    4181, 294867, 89032, 225934, 186065, 325569, 238241, 170928, 122764, 271217, 211434, 59061,
    68334, 32566, 13995, 325515, 14040, 247663, 67495, 67508, 15138, 163656, 94431, 115938,
    262796, 281818, 198376, 340280, 15940, 349956, 320300, 300812, 116481, 244410, 5442, 139631,
    91230, 299435, 172953, 70701, 247826, 216988, 247900, 294171, 244662, 293658, 212387, 182280,
    210475, 275450, 210510, 45602, 304349, 212630, 337665, 302850, 328928, 168301, 46113, 259762,
    259818, 158140, 194003, 190907, 158200, 338052, 245418, 141010, 152528, 358376, 60716, 146274,
    284469, 315734, 249938, 46377, 7998, 269124, 358852, 286164]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 82034, 22527, 91345, 91435, 224837, 82051, 375, 214701, 80539, 215215, 91476, 40328, 22728,
    261778, 98516, 1443, 10560, 27676, 321726, 83457, 65198, 219475, 111534, 54535, 101101,
    135059, 164719, 1262, 170380, 76384, 40350, 144012, 117970, 42053, 41436, 322027, 57810,
    56395, 153270, 120879, 92370, 138550, 263393, 93287, 160667, 99081, 263974, 167742, 305112,
    301805, 254573, 141088, 245613, 331683]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [75412, 82034, 54818, 22527, 91435, 28097, 82051, 111876, 35708, 9915, 215215, 48223, 40328,
    172731, 113746, 261778, 242943, 49893, 1117, 145699, 31309, 10442, 850, 57810, 67666, 111534,
    164364, 164755, 54535, 101101, 135059, 55631, 170380, 144012, 24329, 271162, 117970, 42053,
    41436, 120906, 322027, 120879, 92193, 319149, 147528, 92370, 160667, 114971, 24179, 99081,
    148564, 263974, 167742, 305112, 301805, 252012, 194081, 72710, 141088, 361569]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [26, 75412, 119999, 127064, 22527, 224837, 82051, 54818, 80539, 28097, 9915, 48223, 160474,
    263182, 30999, 40328, 175469, 23182, 75631, 111534, 55787, 51121, 1443, 176358, 165296,
    106594, 48284, 22728, 54535, 98516, 101101, 37614, 221778, 91894, 243011, 1262, 63847, 76384,
    850, 83457, 40350, 49665, 219982, 37348, 164888, 271162, 242013, 219770, 127749, 120762, 2432,
    153270, 120879, 203420, 14546, 138550, 306231, 160667, 24179, 99081, 100481, 240551, 167742,
    200470, 299904, 301805, 141088]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [75412, 82034, 54802, 119999, 54818, 9178, 50900, 22527, 28097, 111876, 22999, 9915, 35708,
    91420, 48223, 63378, 160474, 88657, 30999, 261778, 242943, 49893, 113746, 263182, 175469,
    23182, 75631, 197357, 31309, 91894, 850, 176358, 1644, 54535, 55631, 38507, 243011, 1262,
    11119, 63847, 252588, 40350, 219982, 104977, 164888, 120906, 127749, 120762, 235991, 2432,
    92370, 14546, 94048, 114971, 24183, 156902, 87705, 100481, 240551, 263974, 200470, 299904,
    305112, 252012, 72678, 194081, 141088, 361569]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [75385, 50197, 75412, 82034, 35268, 27430, 27463, 54802, 75532, 109543, 100782, 50900, 246918,
    63178, 100684, 98399, 214794, 203528, 48223, 40919, 9178, 9365, 54564, 28105, 111876, 31087,
    75713, 9399, 246948, 23203, 40312, 202231, 604, 113746, 37855, 146432, 145392, 63407, 86303,
    9915, 75553, 158962, 665, 88657, 22646, 222165, 261778, 10133, 242943, 55028, 146669, 203619,
    28168, 23182, 850, 257213, 64306, 64210, 55078, 242679, 197357, 49893, 188689, 31604, 83389,
    265268, 136185, 37255, 1002, 31309, 113800, 64383, 144012, 164755, 104423, 98598, 55816,
    144860, 55846, 56038, 144703, 93604, 57690, 24289, 40457, 23041, 231691, 10463, 76428, 55830,
    55884, 10287, 23920, 27897, 219741, 197000, 171033, 81101, 221526, 147203, 197288, 80642,
    11556, 243270, 90015, 30361, 250294, 91030, 235991, 92753, 41475, 57833, 203765, 137842,
    92370, 122258, 67218, 35025, 106740, 324894, 163664, 10015, 84049, 23658, 155465, 55631,
    103951, 153580, 11119, 252588, 248707, 32210, 24329, 261405, 164888, 272820, 31842, 65267,
    188900, 120742, 120906, 236630, 12272, 322027, 272834, 82416, 50450, 154296, 2081, 191669,
    155562, 28536, 102897, 51253, 138037, 90159, 25533, 189024, 337515, 138470, 147528, 143322,
    188726, 114481, 159460, 106081, 118256, 118111, 53197, 13689, 4181, 191748, 42835, 173280,
    165028, 93266, 89032, 339816, 165848, 238241, 185393, 170928, 118408, 263496, 211434, 186108,
    94048, 14040, 57560, 114971, 247663, 67495, 24179, 134333, 163656, 82298, 87705, 198376,
    340280, 333847, 183388, 59182, 244662, 356668, 212387, 146516, 210510, 197375, 299904, 304349,
    212717, 217616, 302850, 308014, 124317, 259762, 26690, 259818, 124433, 290331, 194003, 338052,
    124742, 245416, 72678, 194081, 152530, 284469, 261125, 146639, 60973, 361569, 7998, 286164,
    245654, 83039]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [54818, 85298, 37839, 91420, 164319, 75631, 52556, 136145, 35298, 55204, 175564, 28017, 52528,
    9503, 145375, 120423, 30041, 63378, 1117, 41290, 31642, 146843, 99610, 181347, 318455, 101439,
    215191, 163311, 112350, 2485, 28508, 242795, 63360, 171006, 23832, 10017, 51136, 64625,
    247045, 104977, 89978, 51397, 112257, 170547, 24395, 196284, 91979, 102937, 2744, 145890,
    203806, 340232, 144408, 51626, 325569, 25846, 41996, 115879, 240470, 148564, 299435, 70701,
    216988, 300549, 237226, 358376, 315734, 204910]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [221760, 75453, 29842, 35346, 37839, 91487, 52556, 86824, 28017, 120423, 41290, 31642, 63378,
    9503, 318455, 37234, 146843, 75776, 263168, 1117, 101439, 85893, 137982, 2600, 30107, 80346,
    134926, 51652, 171006, 51136, 98541, 247045, 219638, 54645, 24378, 207201, 155735, 137373,
    24395, 53314, 120762, 1865, 49922, 147186, 102937, 226823, 101695, 145890, 118217, 226676,
    175679, 115879, 156980, 139332, 148564, 107545, 17324, 300549, 280480, 358376, 363445, 204910,
    297078]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [221760, 119999, 29842, 54818, 91420, 30986, 91487, 35298, 37839, 263168, 30999, 120423, 75631,
    63378, 28017, 52528, 30041, 9503, 224027, 175469, 63828, 176358, 41290, 242795, 10017, 63787,
    91894, 152746, 127749, 2744, 51652, 55969, 98531, 247045, 91931, 219638, 28435, 89978, 112350,
    51397, 24395, 120762, 1865, 2432, 91956, 91979, 30107, 177226, 147186, 56460, 102937, 290999,
    13343, 236262, 14546, 203806, 325569, 94431, 115879, 240470, 299435, 100481, 300549, 280480,
    358376, 349270, 204910, 245669]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [221760, 75453, 29842, 54818, 249168, 35346, 91420, 91487, 89228, 37839, 86824, 113764, 75631,
    263168, 38324, 52528, 63378, 219543, 75776, 63787, 155169, 137982, 155735, 2600, 80346,
    242795, 27643, 134926, 51652, 55969, 1049, 51136, 98541, 247045, 51397, 207201, 128005,
    137373, 185269, 1865, 2432, 2485, 30107, 177226, 147186, 226823, 101695, 236262, 118217,
    155330, 14546, 53500, 166482, 325569, 115879, 156980, 148564, 214405, 245669]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35268, 27463, 30935, 40258, 82034, 75453, 37562, 29842, 22376, 30959, 127, 9178, 80346, 75532,
    98399, 151919, 63178, 219411, 145392, 50794, 153143, 100684, 224846, 172800, 22581, 33562,
    91450, 9365, 137151, 27698, 27925, 80260, 9399, 23203, 127320, 242830, 76196, 37255, 9547,
    63346, 63407, 242679, 172731, 34747, 50231, 119983, 391, 75776, 31087, 109567, 130021, 553,
    112241, 91049, 91743, 146732, 86289, 131649, 88659, 231704, 151949, 80378, 134872, 137182,
    83239, 86824, 275265, 100228, 63693, 137162, 302004, 10015, 203230, 31309, 37234, 63628,
    76442, 145527, 318455, 196946, 181293, 134926, 202455, 158962, 188631, 1163, 10287, 38931,
    51152, 89581, 103951, 76293, 191335, 258177, 241168, 1294, 219577, 28765, 131768, 252588,
    297613, 38203, 223612, 86036, 10648, 153580, 41200, 10044, 146752, 190020, 64521, 215191,
    34524, 183513, 184861, 129506, 265258, 29951, 127707, 164010, 34478, 183862, 64324, 240225,
    64644, 137296, 31642, 89432, 50303, 88451, 745, 64568, 224197, 64210, 80642, 314642, 236850,
    143189, 24005, 198156, 223409, 197707, 251756, 285186, 214036, 80610, 80891, 30361, 76921,
    261873, 322027, 92771, 137758, 215514, 56534, 56622, 127520, 316756, 43274, 132301, 222295,
    112060, 64761, 64783, 98634, 35719, 65651, 294863, 67600, 224330, 90015, 24378, 155735,
    146952, 91030, 92115, 65391, 100313, 54429, 65400, 290655, 50450, 153178, 56520, 24026,
    147330, 25355, 252721, 101063, 243358, 87458, 251674, 152783, 242334, 226823, 252355, 243520,
    81408, 154179, 83886, 42545, 134279, 145555, 253240, 148154, 32462, 290699, 105539, 243692,
    238143, 238226, 175679, 114794, 67218, 257389, 202730, 186108, 57551, 14040, 148232, 85995,
    114971, 181849, 156552, 238272, 272820, 65263, 65744, 250294, 196621, 299538, 1952, 121337,
    87393, 76710, 82416, 38975, 134668, 128111, 154296, 49922, 279750, 151970, 151995, 87221,
    36215, 143307, 122004, 66057, 293628, 92317, 200231, 13347, 184929, 163101, 200270, 92370,
    300652, 4602, 83723, 32441, 138666, 165655, 166862, 101343, 42579, 152217, 175802, 37450,
    258866, 3020, 201714, 114707, 265418, 221865, 67116, 147724, 68195, 231835, 41920, 156420,
    101363, 220319, 32065, 284864, 123207, 101389, 170928, 66340, 177159, 221628, 106740, 3096,
    132570, 133835, 247663, 285043, 121899, 105861, 165126, 30122, 40565, 121933, 128005, 30107,
    165507, 92290, 98878, 101695, 241341, 106081, 155330, 14654, 118280, 195459, 295100, 197892,
    257618, 67971, 132079, 88759, 175782, 319953, 115389, 138712, 78586, 161821, 66274, 121864,
    67161, 82658, 171553, 251833, 105780, 270230, 284624, 100007, 37477, 276473, 209198, 247482,
    200274, 52065, 106716, 85513, 290485, 262735, 138983, 34597, 249543, 275864, 243957, 311904,
    238385, 275880, 69160, 357703, 115762, 160798, 320662, 69270, 297831, 300681, 110491, 186473,
    220414, 339218, 221876, 300724, 272311, 233295, 233296, 204193, 269973, 224114, 302110,
    346823, 116211, 297875, 116224, 16235, 300736, 216569, 285710, 309778, 49062, 278075, 331838,
    356330, 273182, 300812, 5456, 16395, 183994, 294057, 327668, 252489, 319421, 208088, 193007,
    174231, 79026, 209555, 186592, 94692, 341139, 295462, 254057, 186751, 352221, 54224, 298119,
    186753, 59182, 360749, 283174, 316901, 327196, 291561, 59285, 336946, 329165, 212404, 264148,
    235242, 217107, 17324, 326040, 6119, 143526, 189477, 208370, 160870, 312299, 88639, 123691,
    300985, 359252, 6473, 340219, 301011, 328344, 149829, 309133, 211241, 324955, 140374, 193697,
    301065, 239085]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [259561, 301097, 209746, 261594, 140664, 174528, 241851, 303508, 244995, 72245, 124317, 95774,
    326749, 140763, 353800, 132957, 39864, 323316, 268721, 321012, 301189, 304429, 251989, 60314,
    315000, 150360, 354460, 160277, 195867, 350882, 72678, 194109, 124854, 228803, 334949, 320440,
    282439, 46332, 60973, 245573, 295878, 213003, 7967, 201435, 83039, 297078, 19230, 46569,
    234231, 221028, 19352, 150704, 265587, 218077, 133047, 239451, 363578, 232479, 158609, 363185,
    152622, 301251, 290746, 73204, 218181, 174831, 73245, 346139, 264569, 320354, 150839, 39965,
    19633, 363598, 73326, 272062, 301308, 46960, 49192, 301327, 301340, 266560, 190983, 324763,
    145303, 47059, 49207, 245916, 97076, 281571, 275741, 288454, 218344, 8783, 218496, 191511,
    298988, 73638, 304609, 310328, 73712, 81978, 218655, 143830, 229357, 205322, 107892, 260251,
    62216, 36924, 110802, 151238, 318418, 299113, 239753, 300069, 294620, 20431, 194501, 117241,
    188088, 206764, 335389, 315962, 301424, 180407, 180473, 360100, 360907, 342072, 348502,
    180619, 292814, 329311, 281216, 296829, 35244, 289112, 47495, 301459, 196065, 88164, 336025,
    301890, 85112, 142349, 205506, 343612, 108719, 176181, 263004, 151472, 318146, 199708, 301525,
    234722, 344724, 199810, 329710, 213568, 109023, 234747, 136051, 265081, 363612, 113540, 47772,
    361710, 111018, 301552, 142682, 109129, 301571, 297350, 246709, 246733, 265155, 29714, 119509,
    109211, 27343, 88307, 200088, 117680, 80145, 80171]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 37195, 52518, 9110, 27453, 82029, 75457, 9149, 126982, 34173, 49471, 158870, 230849, 48160,
    100724, 127166, 261608, 55332, 312, 85364, 55012, 113746, 40946, 52556, 256885, 665, 246950,
    35346, 569, 91551, 75961, 82115, 225995, 214888, 63501, 230668, 82226, 55224, 76653, 241155,
    964, 303, 51652, 3225, 10093, 11009, 89269, 98576, 104423, 164602, 120303, 38527, 120212,
    111543, 22932, 28704, 88866, 56679, 10982, 219691, 29974, 240893, 49893, 55617, 82357, 54014,
    146843, 164513, 76753, 50277, 63925, 231691, 232570, 54645, 56802, 24289, 104493, 88678,
    197000, 51734, 147100, 65823, 257360, 188805, 57005, 184253, 94071, 134333, 293298, 35613,
    144452, 65028, 165148, 2310, 152747, 263310, 120906, 137373, 57741, 66530, 57758, 221968,
    215687, 67616, 120990, 57833, 32252, 295142, 252329, 25503, 25560, 143322, 51908, 118217,
    81428, 343981, 128469, 57519, 12673, 282510, 166470, 42835, 28632, 42916, 248799, 92491,
    39637, 294739, 93418, 77817, 32116, 176748, 58640, 81077, 51721, 114180, 147203, 164877,
    112257, 12272, 131098, 120821, 2060, 177226, 220070, 260764, 152007, 131986, 102937, 284516,
    192246, 101661, 14328, 293881, 36260, 36273, 163586, 163527, 252924, 242361, 110120, 203257,
    247570, 67773, 132422, 132060, 90276, 58956, 253201, 93931, 111686, 119259, 13645, 121802,
    293980, 67025, 66216, 13713, 24731, 177124, 143404, 238241, 238307, 231238, 57578, 297524,
    67495, 32603, 77884, 163668, 300670, 177891, 312014, 204062, 244192, 353697, 148655, 113160,
    85748, 178154, 265535, 280102, 207985, 361099, 116709, 220521, 275419, 149234, 352483, 272631,
    295487, 153831, 241118, 293656, 296775, 17366, 295593, 262805, 350639, 300549, 299904, 323707,
    145147, 225446, 295686, 283522, 289695, 214641, 251562, 301802, 298560, 248095, 344615,
    179202, 334500, 206035, 248213, 283637, 273889, 228788, 179507, 60909, 201895, 252117, 264537,
    296010, 221720, 169210, 191036, 350692, 180110, 141761, 262873, 246069, 224996]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [75385, 54780, 127019, 102354, 40301, 251505, 9198, 164290, 9503, 240, 63264, 55056, 144238,
    55028, 41074, 164364, 129867, 64354, 113779, 134051, 219626, 37648, 375, 89534, 41401, 120498,
    261258, 28118, 120627, 41323, 1263, 236606, 230652, 226111, 81132, 43126, 13186, 205701,
    247509, 248966, 66385, 41996, 30041, 100949, 76809, 23858, 76140, 1193, 10050, 907, 88945,
    262260, 166002, 2528, 25288, 56395, 132271, 153004, 203246, 138853, 188726, 81392, 57322,
    203788, 92412, 102760, 156384, 67394, 57560, 43752, 135376, 263615, 247801, 300903, 340937,
    217654, 343003, 288185, 319561, 252037, 268920, 249905, 39905, 53818]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [37175, 22321, 54780, 214794, 251505, 63264, 81, 136145, 82100, 91487, 202231, 55056, 83317,
    276146, 22828, 98462, 164290, 134832, 64354, 119848, 119929, 83114, 82095, 120498, 75558,
    9503, 48316, 375, 22948, 41401, 111506, 734, 31088, 164667, 1317, 137982, 65236, 271137,
    284415, 248974, 425, 83300, 28118, 80304, 120627, 251612, 55601, 100949, 76809, 120400, 1263,
    76140, 1193, 907, 221526, 241583, 2672, 153004, 13186, 81392, 58150, 203788, 102760, 175766,
    119241, 94215, 115434, 39727, 158175, 268920, 363524, 39905, 72979, 346738, 8205, 53818,
    237005, 277626]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [37839, 127019, 52899, 214794, 102354, 54802, 40301, 22646, 9503, 129867, 240, 202231, 117805,
    83108, 55078, 55028, 23182, 91487, 30041, 41074, 222165, 50758, 113779, 146669, 734, 276146,
    236167, 134832, 164421, 114105, 219614, 173079, 104150, 63435, 257213, 173241, 153996, 252642,
    261258, 340404, 22761, 1117, 53999, 120599, 89564, 127470, 10050, 155517, 88945, 190082,
    137982, 53314, 43126, 203246, 57322, 40905, 34248, 50999, 155465, 55830, 23920, 221526, 32210,
    11556, 262260, 166002, 134216, 185269, 41467, 155562, 132271, 56494, 51833, 250315, 226859,
    337515, 115084, 258763, 138853, 247509, 114481, 81392, 99776, 13493, 175766, 206637, 176972,
    253410, 147404, 13689, 209214, 240435, 174007, 43752, 100088, 235848, 163656, 135376, 198376,
    263615, 249647, 333847, 247801, 363630, 117066, 244759, 242643, 210510, 298355, 285913,
    333096, 288185, 268874, 252037, 268920, 245595, 39905, 204910, 141759, 246025, 237005]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [54780, 52899, 214798, 54802, 105, 54351, 9467, 83317, 31088, 98462, 54379, 91487, 155091,
    83108, 242768, 117805, 9194, 55028, 276146, 257825, 144238, 257540, 40905, 134051, 27722, 734,
    202231, 236167, 164427, 53999, 35677, 120498, 133981, 119848, 104150, 34248, 243081, 56016,
    1317, 41401, 114105, 191289, 38152, 164667, 1029, 251612, 23858, 89564, 127470, 173241,
    137982, 185269, 53314, 235991, 284415, 226859, 57322, 248966, 177596, 115434, 235848, 83300,
    76545, 1049, 100949, 76809, 232154, 23920, 221526, 11556, 166039, 147232, 41467, 166751,
    43126, 2672, 188944, 155562, 132271, 51833, 337515, 258763, 138853, 247509, 147925, 101718,
    203788, 99776, 14614, 106303, 119241, 176972, 253126, 284890, 243736, 249148, 43752, 100088,
    99049, 15138, 156980, 249647, 333847, 263945, 247801, 363630, 297241, 304180, 340937, 186861,
    326027, 244759, 242643, 257776, 72183, 91304, 288185, 196323, 268874, 135699, 363524, 245449,
    351630, 141085, 39905, 204910, 346738, 359316, 237005, 277626]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [37175, 54780, 80218, 22321, 40774, 27453, 126982, 75457, 9149, 81, 214794, 49471, 63264,
    127166, 105, 119848, 82100, 75702, 83114, 91487, 48160, 98462, 103396, 55332, 22828, 109578,
    202231, 246948, 83317, 48316, 40946, 425, 31088, 55012, 35346, 230668, 170127, 41013, 120212,
    37219, 276146, 27722, 82115, 271064, 136612, 109648, 964, 261608, 214971, 1317, 241155, 38152,
    242697, 302053, 51652, 120726, 89564, 1305, 120231, 31216, 80392, 164667, 251612, 76653,
    137254, 120498, 133981, 111983, 9467, 236167, 90957, 3225, 1029, 76809, 734, 65236, 65897,
    271137, 83300, 76753, 86320, 28704, 80304, 88866, 104493, 56161, 38603, 82226, 120990, 295142,
    293298, 23598, 100949, 63925, 127470, 83538, 104508, 41401, 165148, 137982, 51734, 112257,
    11556, 65819, 267531, 134178, 2672, 261863, 188944, 152007, 188805, 284415, 131957, 12409,
    112206, 241209, 101243, 153004, 337515, 222372, 12653, 163527, 118217, 186245, 81428, 38052,
    177596, 119259, 253126, 92491, 165896, 122813, 94071, 39727, 67495, 160589, 40415, 100860,
    49893, 55617, 120400, 23858, 34302, 1485, 10093, 240185, 81077, 51721, 147203, 100275, 164888,
    155700, 252422, 257360, 282979, 260764, 56464, 51847, 87062, 220118, 258547, 136940, 41757,
    133692, 100332, 87249, 242316, 25417, 37364, 147529, 138067, 114460, 147539, 295135, 290892,
    147925, 101718, 247570, 67773, 102760, 119183, 184253, 183334, 132422, 3853, 48772, 14677,
    106285, 93931, 119241, 282510, 166470, 93309, 143404, 284890, 115434, 42916, 92436, 243736,
    51640, 165084, 68888, 100088, 297524, 66447, 58640, 339119, 177891, 223815, 36569, 156980,
    113952, 275419, 263945, 167656, 363630, 248213, 363524, 245449, 141085, 363272, 179507, 60909,
    125019, 39905, 72979, 346738, 335820, 336351, 245837, 267292, 361038, 53818, 141812, 237005,
    176137, 282726, 110749, 218708, 269509, 231347, 229406, 33302, 199676, 242615, 250187, 62834,
    339733, 176257]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [52518, 22338, 22863, 375, 222133, 136145, 82095, 119929, 34842, 91551, 146843, 83614, 83186,
    183159, 240893, 76140, 13186, 164267, 100622, 75558, 80251, 134832, 28118, 104423, 111506,
    145823, 143322, 94215, 49486, 52556, 164290, 274756, 22948, 98576, 113795, 235672, 82357,
    56094, 54014, 302188, 274866, 11831, 102937, 284516, 101661, 293881, 203788, 58528, 163668,
    300670, 283637, 8205, 218398, 355815, 47572, 318644]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [52518, 22338, 27486, 80237, 22863, 375, 222133, 136145, 242768, 82095, 252543, 34842, 75745,
    9809, 146843, 119929, 183159, 76140, 120307, 75558, 83186, 31617, 111506, 262658, 155562,
    145823, 272982, 121561, 13186, 143322, 34172, 49486, 52556, 164290, 22948, 28118, 98576,
    113795, 235672, 56094, 104335, 302188, 271165, 284858, 284516, 101661, 293881, 152130, 94215,
    58528, 57522, 363646, 283637, 136385, 8205, 344641, 218398, 308355, 296613, 126319, 318644,
    151498, 74640]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [52518, 222132, 164267, 242768, 34842, 23196, 54802, 9809, 146843, 100724, 83275, 191289,
    183853, 251768, 100622, 40905, 258489, 80251, 22932, 164427, 50999, 243081, 1049, 104423,
    56679, 257540, 81146, 155562, 252759, 144988, 143322, 52556, 274756, 102388, 231691, 235672,
    82357, 54014, 164513, 65028, 221526, 57833, 284858, 132271, 284516, 147820, 203244, 226859,
    258763, 138853, 293881, 203788, 177497, 111686, 42835, 99049, 300670, 328753, 272629, 273889,
    245613, 271997, 252117, 251429, 316295, 108115, 47572, 74654, 27383]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [40335, 22338, 27486, 111535, 22863, 222132, 242768, 252543, 23196, 54802, 34842, 9809, 120307,
    119929, 252628, 82095, 183159, 83275, 191289, 164267, 119885, 258493, 49486, 27951, 55601,
    1049, 56094, 31617, 81146, 121561, 83186, 164427, 113795, 231691, 235672, 82357, 54014,
    104335, 23722, 221526, 271165, 132271, 144988, 25536, 3691, 111686, 42835, 32541, 238241,
    99049, 136385, 234043, 271997, 252117, 245875, 251429, 141996, 151362, 151498, 74640, 27383]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 221760, 52518, 9110, 82029, 37839, 9149, 214798, 49471, 54802, 126993, 50758, 9353, 127166,
    22646, 230849, 83108, 113746, 52728, 202231, 85872, 117805, 146669, 91487, 40946, 665, 155091,
    246948, 89228, 276146, 242943, 27969, 83152, 34843, 225995, 22932, 91551, 153996, 40905,
    55224, 236167, 164427, 35557, 53999, 100911, 252643, 265289, 249168, 104150, 27951, 50999,
    24289, 257845, 23182, 155202, 51652, 56679, 82226, 64120, 38527, 155517, 63925, 231691, 76428,
    64445, 257540, 196746, 240893, 3225, 213691, 932, 964, 243081, 251602, 40457, 100816, 104423,
    89564, 190033, 84049, 155465, 49893, 104493, 98541, 100868, 88678, 173241, 33862, 83389,
    203843, 197000, 185269, 247345, 258193, 35937, 57758, 43126, 128429, 138885, 53197, 138957,
    236690, 1049, 23383, 55830, 127470, 23920, 54014, 219741, 65074, 101450, 137982, 164877,
    247276, 2310, 11556, 98660, 263310, 120885, 236212, 53314, 121289, 143145, 235991, 41467,
    121305, 166751, 262214, 295142, 155562, 56464, 51833, 226859, 205701, 143322, 57322, 51908,
    118217, 81428, 122983, 48720, 15440, 177497, 58956, 106303, 48622, 253410, 258586, 253126,
    106613, 111622, 34302, 232154, 82357, 55884, 112085, 248707, 265340, 65028, 236801, 221526,
    147203, 100275, 188868, 238020, 109904, 81146, 173721, 134216, 207201, 120906, 236630, 252422,
    92135, 120821, 185914, 247369, 28938, 2081, 57833, 177226, 260764, 152007, 132271, 252329,
    25417, 242704, 189056, 337515, 290999, 138470, 258763, 138853, 14328, 293881, 247509, 176859,
    13311, 36260, 236262, 163527, 93768, 99776, 13493, 183334, 176972, 105497, 119257, 4013,
    192201, 177018, 147404, 241374, 13689, 293913, 191748, 67131, 34006, 24731, 42835, 238241,
    25836, 251818, 12836, 78692, 35025, 148220, 189954, 198376, 222731, 190417, 156980, 249647,
    244192, 353697, 198482, 69827, 113152, 244333, 116424, 280104, 263812, 333847, 70349, 263945,
    295473, 152332, 319985, 254156, 244759, 32898, 71031, 242643, 324485, 335362, 210510, 318688,
    299904, 259582, 304349, 298355, 305460, 285913, 333096, 289678, 91304, 196323, 268552, 245416,
    248176, 248213, 194081, 363524, 356916, 228788, 363272, 125019, 39905, 271997, 252117, 8268,
    228948, 96871, 320231, 174723, 250063, 73129, 292272, 357595, 302329]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [37195, 34173, 102354, 127019, 100724, 145491, 240, 75963, 146432, 219614, 55078, 50874, 9833,
    219543, 63378, 303, 222165, 83420, 35346, 22761, 120599, 173079, 146843, 152747, 55631, 98598,
    10050, 76653, 257213, 790, 241155, 51721, 114180, 190082, 188752, 262260, 57741, 170670,
    101661, 175740, 76753, 98576, 10463, 30057, 56089, 136185, 88945, 165148, 32210, 54645,
    340404, 166002, 66530, 267375, 120990, 41475, 219814, 220070, 183053, 250315, 114481, 48802,
    13645, 166412, 166425, 278596, 282510, 211397, 248799, 177891, 263615, 148655, 148845, 345075,
    71670, 295686, 305774, 283522, 124815, 18749, 245595, 204910]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [37187, 34173, 235655, 105, 54379, 40335, 75457, 48160, 27453, 222132, 31088, 83520, 63787,
    219543, 35346, 27722, 114105, 120212, 303, 256885, 1317, 261608, 85364, 27643, 55631, 222232,
    76225, 41401, 76653, 10711, 57741, 131098, 2432, 2672, 284415, 177596, 104108, 83300, 76753,
    164667, 1029, 38603, 144452, 219691, 241153, 51721, 165148, 242226, 166039, 147232, 25161,
    153309, 66530, 220070, 203244, 222372, 101661, 163586, 247570, 14614, 132422, 119241, 105577,
    119786, 282510, 173291, 284890, 115434, 248799, 249148, 177891, 5425, 361099, 153831, 332392,
    323707, 295686, 288185, 141085, 245613]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [75385, 37195, 75412, 9133, 27430, 34173, 102354, 91420, 54818, 113764, 75713, 127019, 40335,
    55078, 240, 146432, 219614, 246918, 222165, 219543, 105, 75631, 35346, 89246, 63787, 76225,
    48223, 83520, 63378, 52528, 98598, 257213, 57741, 27643, 1060, 10463, 30057, 136185, 32210,
    170670, 2432, 189024, 147528, 14546, 53500, 166482, 248799, 249148, 239117, 145155, 18749,
    245595]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [37187, 9133, 235655, 105, 40335, 54379, 222132, 48160, 113764, 119929, 31088, 197257, 127112,
    145491, 89246, 222165, 63787, 51020, 219543, 246918, 75631, 31062, 83420, 55166, 262537,
    63378, 303, 256885, 83520, 27643, 52528, 82316, 76225, 98598, 56089, 1317, 2432, 165357,
    166482, 85364, 83300, 76753, 28704, 164667, 1029, 222232, 247064, 1060, 10463, 235672, 117874,
    76653, 1533, 176347, 241153, 165148, 32210, 242226, 271165, 56692, 153309, 66530, 170670,
    232987, 220070, 135155, 155953, 14546, 247570, 14614, 132422, 159519, 38052, 48772, 106285,
    53500, 166412, 114738, 278596, 282510, 240436, 284890, 249148, 177891, 242017, 361099, 263871,
    231263, 361000, 71658, 354013, 288185, 18749, 141085]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [221760, 27453, 80218, 40774, 37839, 75457, 214798, 54802, 49471, 54379, 119929, 235655, 113764,
    113746, 127166, 83108, 40335, 105, 164267, 52728, 75702, 48160, 246948, 91487, 222132, 83520,
    202231, 109578, 104108, 209086, 34842, 40946, 85364, 31088, 53927, 1317, 85872, 76085, 303,
    261608, 40905, 27951, 63243, 117805, 242943, 104493, 197257, 256885, 665, 267250, 249168,
    9817, 37219, 276146, 9569, 243081, 35557, 27969, 56679, 235672, 82226, 409, 241981, 251602,
    89564, 206316, 3225, 164667, 1029, 63787, 76653, 219543, 290772, 49904, 225995, 236167,
    164427, 55166, 83300, 80392, 28704, 53999, 24289, 1049, 222232, 63925, 54014, 40457, 23383,
    231691, 51020, 98541, 248707, 252643, 196746, 86363, 50999, 51652, 100816, 215156, 38603,
    184874, 114105, 10711, 33687, 38527, 197271, 51833, 86320, 49893, 82357, 83538, 41401, 31617,
    83573, 257540, 134648, 35320, 137982, 242236, 271165, 210051, 153309, 2432, 42126, 81358,
    251768, 144988, 203244, 135155, 241296, 36260, 12645, 118217, 4013, 53197, 253126, 76753,
    155465, 100860, 1060, 34302, 232154, 127470, 23920, 173241, 86853, 231053, 165148, 81146,
    11556, 134216, 147232, 236212, 236630, 66530, 131098, 235991, 162719, 215687, 166751, 92135,
    185914, 2672, 188805, 92223, 252329, 284415, 258547, 100332, 25417, 147820, 226859, 242704,
    290999, 34994, 51908, 3691, 14614, 253030, 132422, 67996, 253205, 119241, 171421, 253410,
    138957, 253334, 293913, 211403, 284890, 238241, 243736, 251818, 12836, 249148, 84049, 120400,
    219683, 241153, 65028, 51721, 101450, 221526, 100976, 112257, 164888, 247276, 98660, 76696,
    56692, 263310, 120885, 120906, 53314, 121289, 143145, 252422, 120821, 257360, 28938, 134178,
    57833, 260764, 56464, 132271, 87048, 87062, 43177, 215356, 136940, 311895, 101243, 241616,
    284180, 337515, 240844, 263365, 106046, 290892, 101718, 266111, 247570, 38052, 48772, 106285,
    59054, 135291, 119767, 13689, 119786, 114738, 12764, 34006, 24731, 258586, 282510, 42835,
    13897, 171623, 35025, 181827, 203894, 223767, 139210, 300670, 177891, 36569, 156980, 249647,
    5425, 361099, 149051, 333847, 113952, 275419, 263945, 301717, 152332, 319985, 299688, 337979,
    346289, 250890, 71167, 182355, 264220, 295595, 318688, 299904, 304349, 323707, 333096, 295686,
    72183, 91304, 288185, 196323, 335751, 150417, 363524, 296716, 228788, 351630, 141085, 79578,
    363272, 60909, 125019, 351766, 201895, 245613, 39905, 271997, 346738, 252117, 359316, 361294,
    292272, 265977, 292304, 302327, 347079, 19764, 336351, 245875, 252182, 332763, 19953, 361038,
    355800, 246185, 229406, 180363, 255312, 108115, 142359, 74654, 319132, 21579, 153889]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [37175, 7, 22321, 37187, 9149, 22646, 230849, 170127, 155091, 120212, 274756, 22932, 104423,
    964, 126982, 88678, 877, 85542, 100275, 155202, 76225, 23858, 55830, 252628, 109900, 155700,
    247369, 295142, 188944, 152007, 222372, 57322, 81428, 138891, 177596, 119259, 111622, 181823,
    101892, 250357, 223815, 228948, 340600, 267292, 292488, 245925]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [37175, 54780, 9149, 81, 22321, 111535, 126982, 252543, 119885, 120212, 425, 1305, 120498, 964,
    120231, 120726, 76809, 104335, 23722, 22863, 22828, 22932, 31216, 89529, 56161, 35362, 877,
    175437, 188944, 242697, 234872, 113795, 164684, 23858, 252628, 100275, 155700, 282979, 295142,
    152007, 51847, 165449, 112206, 25536, 81428, 138891, 177596, 138632, 119259, 78683, 223815,
    234043, 267292, 272589, 250187, 151498]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [37175, 7, 9149, 37187, 22646, 230849, 75631, 131689, 155091, 56089, 50758, 22932, 1533, 64671,
    104423, 10463, 100868, 35362, 155517, 138885, 166482, 111622, 155202, 82316, 89529, 164684,
    76225, 76428, 55830, 262537, 88678, 30336, 100275, 41475, 295142, 163527, 57322, 155953,
    81428, 99776, 119257, 78683, 101892, 317444, 265818, 250357, 69895, 280104, 239298, 228948,
    277441]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [37175, 22321, 22646, 75476, 230849, 111535, 119885, 75631, 27643, 120212, 114142, 22863,
    252543, 155091, 22932, 104335, 23722, 64671, 242853, 82316, 89529, 76428, 55832, 35362, 877,
    85542, 175437, 100275, 41697, 92265, 109859, 110222, 166482, 111622, 234872, 113795, 55633,
    164684, 76225, 23858, 41249, 262537, 85401, 80603, 109900, 155700, 188944, 165449, 242297,
    252759, 137568, 25536, 222372, 247509, 85465, 57322, 155953, 138891, 106303, 68137, 78683,
    250357, 223815, 239298, 308219, 228948, 277441, 267292, 245925, 200610, 107976, 316295,
    272589, 151496, 288912]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (3, 3, 5) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R07.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,7,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,5,8) (1,1,0) R07.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,3,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,1,8) (1,1,0) R07.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,7,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,5,8) (1,1,0) R07.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,3,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,3,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,1,8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,1,4) (1,1,0) R07.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-1,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-3,8) (1,1,0) R07.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (3,3,5) (7,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-5,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (3,3,5) (5,-7,8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-1,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-3,8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-1,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (3,3,5) (3,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-5,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-7,8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-3,4) (1,1,0) R07.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (3,3,5) (1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,7,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,5,8) (1,1,0) R07.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,3,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,1,8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,7,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,5,8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,3,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,3,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,1,8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,1,4) (1,1,0) R07.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-1,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-3,8) (1,1,0) R07.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-5,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-7,8) (1,1,0) R07.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-1,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-3,8) (1,1,0) R07.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-1,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (3,3,5) (-5,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-5,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (3,3,5) (-7,-7,8) (1,1,0) R07.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (3,3,5) (-3,-3,4) (1,1,0) R07.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (3,3,5) (-1,-1,2) (1,1,0) R07.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (3,3,5) (0,0,1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo6.R07.PosZ
