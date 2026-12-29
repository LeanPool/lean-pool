/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R08Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R08.PosZ
/-- Packed bitset 0 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask0 : Nat := sunMask% [
  "f99ff7999f1fb99fffffffff9bfff5g10/77ffffffbfffb7999fd5ffffffffbfb7f9df15bbbff5ffffff99",
  "9f9d9d9f15ffffffee5f4ffe674fdec6f5cef645cff7fdffffffef66e7g12/ce4655g14/5f55fe4f45df5f",
  "55cf664ddfdfdg115/ba32f398025f9980f99af0f59bf1f1g18/dc6ff5980011ffffffdc4f55fcff55f80f",
  "119b1113ffffff9f1111g114/8810a39e058fbaa2f388f989cff5f5ffffffaa2febffffff8c2291g12/cc6",
  "fcff84ff5aa0f81993195880099bf5191ffffff883017bc004fdcc6f588f411cff5f5ffffffaaa2f3fffff",
  "f8c2a11bb333fffffff999f3ff80ff5bf1f11d91191cc464dbf3373ffffff8a1003ba0a0f9a82f58af0018",
  "bf1f1ffffffbb3373ffffff8e221fce5445ffffff8b0f09fb1f1fffffff9bf111ae232bbf1515ffffffaf3",
  "227bf2f2fbfa2f3g18/af2263ffffffaf2633eff667ffffffaf2fa3ff3f37af2f2bbf3333ef676fbf3b33f",
  "fffffa81083b8400fffffffb8ff01aff1f1ffffffaa62f7ffffffac2f11e8ff01ffffffe80f81ffffffa80",
  "f01bb3333a8f0ffbd113fffffff9f11139f02ffbfa0f18ff00f8ff1f1ffffffbf3373ffffff8fa211g12/c",
  "f4ff5ff2f37afff219f71f19f02099f1151ffffffc81003da000ff8c0f1c8f00fcbf1f1ffffffea2f63g12",
  "/cc4c45ffffffcf0f41f91f15f80f09f91111c80009dd1359ffffffcf545f9f200f9f80ff8ff80g13/af22",
  "efffffffff221f8f000fffffffff0f0fff4f0fffffff9f11ffafa22f9f111fffffff881903d8090f9889f3",
  "f9f9138bfffbffffffaa2f67g12/880923ffffff880f03f90f27aa4f03999d13aafb2b9d1913g116/3227f",
  "80f0ff888f9f8f011fff1f1fffffffb2263fffffffeaf99f8f801fffffff82f81f91f95f80f01f91111f88",
  "88fff3333ffffffeff223ff666fbfb3f3ffffffeff7f7ffffffaf2263ffffffbf2233ffeeffffffffafafa",
  "bff2f37bfff23bf3333aff22fbf333g115/af7a23ffffffbfeffbaff223aff3fbffffffaf6f63ffffffaff",
  "233af622fffffffaf7f23ff6f27ffffffbf77f3af63fbbf7b33ffffff8910f39bf0ffb9f0f189ff01eff3f",
  "3ffffffab226bffffff8f2211890401ffffff890f01f90f05b93f1199f3158900899d1115ffffff88f0f39",
  "8f8fffffffffcf0f18ff1ffffffffaaf2f7ffffff8cf6f1g12/aafff3f8fff5b9fff1b9f9f988f0f99df3f",
  "1g222/effcffdf644fdfe5ffcff44fcffdg20/cf765fcf66ffffffffdfff4fff6f4fef6f4fdf757fdf644g",
  "19/99bf9f98aff988ff898bfff9ffffffaaafebffffff8caf999aaff9ffffff88af8ffeffcdf8af8999bf9",
  "999bf9bbfbffbffffffaa7a23ba332fbab2f3aaf323g13/a7263ffffffaebfbbg12/ef7f67fa3f27aa3f27",
  "bb3733aa32fbbf3b33ffffff88101398001f9881f188ff198bf1f5ffffffaa2273ffffff8c2f11888c99ff",
  "ffffc80f15fc4f15a80f11df55559913199dff11fffffffa9003fec00ffaa0f1faf01ffbf1f1fffffffee6",
  "67ffffffffb351fb9f11ffffffffef45fa8f25fa8f09ff9f13fa8049ff9311ffffff8ff8cbbf004fbfe2f3",
  "9ff1518ff1f1ffffffaf2263ffffff8f2251cf4445g14/0f45ff1f51df5f558f024g13/88104398c24f988",
  "4f3f8f043cbf1f3ffffffaaa263g12/880057ffffff880f43f88fcfa8ff679991538a004b9d1153ffffff"]

/-- Packed bitset 1 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask1 : Nat := sunMask% [
  "f99ff7999f1fb99fffffffff9bfff5g10/77ffffffbfff37999f55ffffffbfbf37f99f15bbbff5ffffff99",
  "9f1d9d9f15ffffffee5f4ffe674fdec6f5cef645cff7f5ffffffef6667g12/ce4655g14/5f55fe4f45df57",
  "55cf664ddfdfdg115/ba32f398025f9980f19af0f59bf1f1g18/dc6ff5980011ffffffdc4f55fcff55f80f",
  "119b1113ffffff9f1111g114/8810a39a018fbaa2f388f989cff5f5ffffffaa2fe3ffffff8c2291g12/cc6",
  "fcff80ff5aa0f81993195880099bf1191ffffff883017b8004fdcc6f588f011cff5f5ffffffaa22f3fffff",
  "f8c2211bb333fffffff991f3ff80ff5bf1f11991111cc464dbf3373ffffff8a1003ba020f9a82f58af0018",
  "bf1f1ffffffbb3373ffffff8e221fce5445ffffff8b0f01fb1f1fffffff9bf111aa232bbf1515ffffffaf3",
  "227bf2f2fbfa2f3g18/af2263ffffffaf2633eff667ffffffaf2f23ff3f37af2f23bf3333ef676fbf3333f",
  "fffffa81003b8000fffffffb8ff01aff1f1ffffffaa22f7ffffffac2f11a8ff01ffffffa80f01ffffffa80",
  "f01bb3333a8f0ffbd113fffffff9f11139f02ffbfa0f18ff00f8ff1f1ffffffbf3373ffffff8f2211g12/c",
  "f4ff5ff2f37afff219f31f19f02099f1151ffffffc81003da000ff880f1c8f00fcbf1f1ffffffea2f63g12",
  "/cc4445ffffffcf0f41f91f15f80f01f91111c80009dd1351ffffffcf545f9f200f9f80ff8ff00g13/af22",
  "6fffffffff221f8f000fffffffff0f0fff0f0fffffff9f11ffaf222f9f111fffffff88190398090f9889f3",
  "f9f9138bfffbffffffaa2f67g12/880923ffffff880f03f90f27aa0f03991d13aafb2b9d1913g116/3227f",
  "80f0ff888f9f8f011fff1f1fffffffb2263fffffffeaf99f8f001fffffff82f01f91f15f80f01f91111f88",
  "88fff3333ffffffaff223ff666fbfb3f3ffffffeff7f7ffffffaf2263ffffffbf2233ffeeffffffffafafa",
  "bff2f37bfff23bf3333aff22fbf333g115/af7223ffffffbfeffbaff223aff3f3ffffffaf6f63ffffffaff",
  "233af622fffffffaf7f23ff6f27ffffffbf77f3af63fbbf7333ffffff8910f39bf0ffb9f0f189ff01aff3f",
  "3ffffffab2263ffffff8f2211890401ffffff890f01f90f05b93f1199f3158900099d1115ffffff88f0f39",
  "8f8fffffffff8f0f18bf1ffffffffaaf2f7ffffff8cf6f1g12/aafff3f8fff5b9fff1b9f9f988f0f99df3f",
  "1g222/effcffdf644fdfe5ffcff44fcffdg20/cf765fcf66ffffffffdfff4fff6f4fef6f4fdf757fdf644g",
  "19/99bf9f98aff988ff898bfff9ffffffaaafebffffff8caf999aaff9ffffff88af8ffeffcdf8af8999bf9",
  "999bf9bbfbffbffffffaa3223ba332fbab2f3aaf323g13/a3263ffffffaebfbbg12/ef7f67fa3f27aa3f27",
  "bb3733aa32fbbf3333ffffff88101398001f9881f188ff118bf1f5ffffffaa2273ffffff8c2f11888c99ff",
  "ffff880f15f80f15a80f11df55559913199dff11fffffffa9003fa800ffaa0f1faf01ffbf1f1fffffffee6",
  "67ffffffffb351fb9f11ffffffffef45fa8f25fa8f01fb9f13fa8049ff9311ffffff8ff8cbbf004fbfa2f3",
  "9ff1518ff1f1ffffffaf2263ffffff8f2251cf4445g14/0f45ff1f51df5f558f024g13/88104398024f988",
  "0f3f8f0438bf1f3ffffffaa2263g12/880057ffffff880f43f88fcfa8ff679911538a004b9d1153ffffff"]

/-- Packed bitset 2 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask2 : Nat := sunMask% [
  "g24/9bfff5g11/7g10/bg18/7fddff5fffff5g11/dg20/e7fffffefffff6eg15/7eg16/eeg21/e6fffff7f",
  "ffffefeg123/b7fff9bffffdffffdffffffff7g21/dffffff97g15/dfffff99g142/eaffffeaeffddffdde",
  "g11/bg11/eeafbbg12/effffffceffdbfbffb9dbfbffcaff9g122/beabfffffffe9efffffcffbbg31/eeff",
  "fffffbbffabfbdfdfffffffdffdfffeefeg15/77afffefffffe6f3g18/bf7eg30/abffffbfff6g11/6feg2",
  "0/cf5g12/effff7fdfffffffeg20/cg20/eg11/cg16/df9f9bffbeffffbfffdffccg28/eddg12/efffffff",
  "bfbg10/dffffbfc9g12/cf54cfffbfffffffffddffcfcbfffdfffffffb3g17/dce7g14/1fd5f89ff9fd15f",
  "ffcbfcdg120/dfdfdffceffffccff7fdg17/e7ff7g14/cff7g14/7ff7fe4fffdddff7feg131/effffffaef",
  "ffff7f7fff7g10/3eg18/bffffffffeffa7ffffffff3ff7ff77f7g23/bffe6fffff7ffffffffeg11/bf3g1",
  "8/effffffffaffffbffffffbffffbbff7fbg234/efbefbfffefffffcffffffffeffffbffffffffbeg16/ec",
  "eg11/ebffffffbfbff9bffffdg37/cf4ffcg11/bbfef7ffffffeefff7g19/cfff7b9fff3bffffbfcfffbg3",
  "55/effeg13/babg11/bffbffaffbffffffaafffffeffeffaaffbbfbfbbfffffbg120/cff4fffffffffef7f",
  "7dffffdcg11/bbfef7ffffffcffff5fffcfbffffffeafffffefff7aafff3fffff7fffff9g15/dfffeecfff",
  "eadfbfefeg15/efeg10/bffbfffffbg14/effffa8fffffbfffffaffbg12/dffddfffaeffffeffbffffffaf",
  "fffbffffffbffeffffffffcfafdbffcedg17/efffffffdfdfffffffcg121/"]

/-- Packed bitset 3 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask3 : Nat := sunMask% [
  "g24/9g27/bg21/dg41/e7g11/6eg15/7g17/eeg22/6fffff7fffffefeg124/7fff9g19/7g28/97g22/dg14",
  "2/eeg65/efffffbffffdbfbfffag126/eefffffffffbefffffffffbg31/eeg32/eefeg17/afffefffffe6g",
  "20/bf7eg36/bfff6g11/6g22/cf5g12/eg14/eg20/eg53/9g16/eeg28/edg23/bg17/cg13/effeeg17/efc",
  "g31/dcg16/dfdffddffffddffffdffdg121/dfffdffcffffffdg22/e7g17/dg17/7fffff5fffdddffffeg1",
  "38/aefffff7g16/3g19/bg21/3fffff77g28/e6fffff7g22/3g18/eg266/effefffffeg14/eg13/bg17/ef",
  "eg21/bfffbg671/effeg35/effffffffeffffffffeffffffffebg10/ag36/efeffffeffffffeg15/eg36/e",
  "ffffbeg11/eg18/ddfffag41/afffffcg29/dfffffffdg121/"]

/-- Packed bitset 4 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask4 : Nat := sunMask% [
  "g24/dffffdg22/bg30/dg32/eg12/eeg16/eg17/eg21/eeg11/efeg123/bffffbg48/9g22/b9g143/bg41/",
  "bfbbg26/bffbg11/bg122/beebg15/effbg33/efffffffbbfffbffdg12/dfffeefeg17/ag31/bg34/bg22/",
  "eg20/cfdg12/eg35/eg32/cg16/dfff9bg12/dfffeg43/eg27/c9g15/effffbg15/ebg11/bbg18/eg16/bf",
  "fffabffbg134/dffffceg10/dg36/dg22/ecg10/eg162/bg28/eg12/bg63/bfbg18/effffffffaffffbfff",
  "fffbffffbg245/bg18/effffbffffffffbg17/eg14/bffffffffbg51/dg11/bbg40/b9fffbfffffffdfffb",
  "g355/effeg13/beg18/efffffffffaaffffffffeffaaffbg132/dffcg14/dfffffcg14/effffffffefffff",
  "fffcffffffffeg11/eg16/dg19/eeefffffffffefeg17/eg10/bffbfffffbg14/effffaag11/effbg12/df",
  "fdffffaeg19/bffffffbffeg17/eg18/eg17/eg121/"]

/-- Packed bitset 5 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask5 : Nat := sunMask% [
  "g24/9ffffdg22/bg21/dffffffffdg11/dg20/e7g11/6g16/7eg17/eg21/e6g11/efeg123/b7fffbbffffd",
  "g13/7g28/97g21/99g353/beabffffffffbffffffeffbg32/eefffffffbbffabg19/eefeg15/77afffeg27",
  "/bf7g31/abffffffff6g11/efeg20/cf5g12/eg35/eg32/cg16/dfff9bg46/ddg12/eg27/cdg12/cff4cg1",
  "4/dffefcbfffdfffffffbg19/cg21/cfffdfdf5fffcffcdg122/dfffffefffffdg23/7ff7g14/cg17/7fff",
  "ff4ffffffff7g140/bffffff7f7g14/3g28/effa7ffffffff3ff7fff7f7g26/e6fffff7g22/3g18/eg13/b",
  "g15/7fbg234/efbg21/eg13/bg17/efeg11/efffffffffbg48/7ffdg11/bbfff7g11/7g24/bffff7fffffb",
  "fdfffbg552/cffcg14/dffffdg15/ef7ffffffcffff5fffcffffffffeg11/effff7fffff7fffffdg19/efe",
  "fffffffbfefeg17/eg13/bg20/effffaeg11/effbg15/ddfffaffffffffbg11/bg20/efdg23/eg17/cg121",
  "/"]

/-- Packed bitset 6 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask6 : Nat := sunMask% [
  "g24/9ffffdg22/bg25/bg15/bdg20/e7fffffefffff6f7g14/7ef7g14/e6g19/7ffefffff7ff7ffefeg121",
  "/bff7fff9fffff9ffffdbfffffff7g28/d73g14/dff5ffd5fffff5f7g127/8ffffbfeefefffffff9dff99e",
  "ffffdffffffaffffbffffffccff9bg19/cfffdbfdffd9dffbdfcef99g120/eff62bfaeffffbe6f7ffffffe",
  "bf7ffffffffbb7ff3g12/eff66fffffffab7f2bfbff7g10/777fe6f2bg12/bfff2fffef6fffe6f3g18/bf7",
  "eg10/6633fff66fffffffbf7fa3ffff37ff6g11/6f6g13/effefffcf47g11/eg14/efeffffffffeeff7fef",
  "ff6g20/dffffffff7g22/d9bffeeffffeefffffe8ffffff9g11/bffffffffeefdg17/dffffbg10/dffffff",
  "8dg12/cffcdffffffffdddf9c9ff9fcbfff9ffffffeag16/cfdcffffffffefdff9fbff9dfcdffdfdddbbfc",
  "ff99g124/dffdfffffcdffffdg16/ee7ff7g12/cfdf7fffffffec5f77ffff77fe5fffffff77feg127/62ff",
  "fef6ffffffff9f4f5g33/c7ffffffff8ffa5fbfffff95ff5fd5575fcef8g18/bffe6fffff7fbfffffffff7",
  "g10/7efbfffffffffefffffeg13/bg252/affefffffeg14/eg29/efefeg11/ag13/bfffbfffeg558/eeffe",
  "ffeffffeffeg20/effffffffeeg16/eg11/eg12/eg16/8ffc9bf8e43fffffff9fff99g13/bfef3ffffffcd",
  "ff15cfccbfffffffe85ffffcff1fa84ff5ff5575fd7f19g15/efffefefffeeg10/bfffbfffffffefeg13/b",
  "g25/bg12/effbg15/ddfffe77fffeffbfff5d1fff7f1ffffffff7ff3ffffffff6751ffc57g17/ddfffffff",
  "f7ffdffff5g121/"]

/-- Packed bitset 7 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask7 : Nat := sunMask% [
  "g24/9g27/bg63/e7fffffefffff6g16/7g17/eg23/eg11/efeg124/7fff9g19/7g29/7g231/cg17/ceg123",
  "/eff6eg22/7g26/efffefffffffefffeg21/6feg17/afffefffffe6g20/bf7eg30/afffffbfff7g11/6g15",
  "/effffffcfdg12/eg14/eg10/efffffefffeg20/dg43/efffffeg29/eg56/cffcdfffffffffddffffffffd",
  "g29/cfddg18/dffcdg10/cffdg125/dffdg29/e7g15/cfdg22/e5g10/eg145/7g35/dg21/97g10/dg25/6f",
  "ffff7g22/7eg11/eg272/effefffffeg14/eg29/efefeg11/eg580/eeffefffffffeg23/eg51/eg16/effe",
  "g33/bfeffffffffefffffefefffffffffeafffffeffffeg13/7g18/efffefeffffeg10/bg11/eg41/bg12/",
  "eg18/ddfffeg18/7g10/7g11/6fffffcg37/dg121/"]

/-- Packed bitset 8 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask8 : Nat := sunMask% [
  "g24/9ffffdg22/bg41/bg22/7g28/7g55/eg121/bff7fff9fffff9fffffbfffffff7g30/bg162/bg16/bbg",
  "68/ef99g123/7ffffeg15/eff7ffffffffbf7g15/efffefffffffeg25/6febg120/effffffcfdg12/eg25/",
  "efffffefffeg52/dfbffefffffeg14/dg20/effdg274/dg31/ef7g15/cfdg23/5g154/bfff7g47/7ffffff",
  "f9dff7g29/bfff7fffffffbg20/7g32/bg252/bg651/effeg100/afffbbfbg14/bbg13/bg10/efffbfefef",
  "bfffffffeag10/eg15/bbg26/eg10/bg27/bg38/effbg15/ddfffe7g13/3fff7f5ffffffff7g11/67f3ffc",
  "g37/dg121/"]

/-- Packed bitset 9 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask9 : Nat := sunMask% [
  "g24/9ffffdg22/bg42/dg20/e7fffffefffff6g16/7eg16/eeg22/eg11/efeg124/7fff9fffffdg13/7g28",
  "/d7g21/ddg354/7bbfaeffffffef7fffffffbf7ffffffffbb7ff7g15/6efffffffbb7fabg19/e6feg17/af",
  "ffeffffffff3g18/bf7eg30/abffffffff7g11/6feg20/cf5g12/eg14/eg20/eg20/dg32/9bfffffffffeg",
  "13/dg21/efdg40/cdg12/cffcdffffffffdfdf9ffffffcbfff9ffffffebg16/cffcg21/cfffdfffffffcff",
  "ddg124/dg31/ef7ff7g12/cfdg23/5g138/eafffeg12/6f7g33/dfffffffffaffa7fffffff97ff5g29/bff",
  "e6fffffffbg20/7g18/eg13/bg252/eg23/eg29/efffeg11/eg685/cffcdffde4g29/ef7ffffffcdffd5cf",
  "ccffffffffeg11/ed5ff5fffffffd7fddg21/effffeg14/bfffffffffeg13/bg38/effbg15/ddfffe7ffff",
  "effbfffffffff7f3ffffffff7ff7ffffffff67d7ffd7g36/dg121/"]

/-- Packed bitset 10 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask10 : Nat := sunMask% [
  "g24/9ffffdg22/bg42/dg21/7g11/7g16/7g180/7fffbg19/7g30/bg376/73bfbeffffbeff7ffffffebf7f",
  "fffffffbb7g15/eff76fffffffef7f6g20/e6f7g121/effffffffdg12/eg26/eff7feg56/dfbffefffffeg",
  "14/9g20/eg277/dg31/ef7g15/cfdg23/5g138/77fffff7g10/7f7g34/7g12/5g41/bffe7fffffffbfffff",
  "ffff7g10/7g32/bg322/bg581/eg44/eg41/eg16/cffd9bfbfdbg26/bg10/cfff9fcfcdbfffffffeadffff",
  "fffffeecffdg10/d9g26/eg14/bg23/bg38/effbg15/ddfffe77fffeffbfff7f7fff7f1ffffffff7g11/67",
  "53ffd57g35/5g121/"]

/-- Packed bitset 11 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask11 : Nat := sunMask% [
  "f9fffff9ffffffdfffffffff9bfffdg22/bg17/bg12/dg12/9dffbffffffffeffeffeeg10/efeeg15/eeg1",
  "7/eg21/eeg11/efeg122/afefffaeefffdddfffefefffbg23/eefffffccfffffffffeg11/8cg15/bfdg226",
  "/bg11/ddffdfdfffffffffdffffffbbg28/bbg15/dfffffdfddffdg12/dedc8bfaceffffdffdfffffdbg11",
  "/bbg14/bfdfdecdffffffbbff8bffdg10/bfdbdfeefefffdfddfffffffffeag31/bg29/efffabffffffefe",
  "fefffffffffefeg14/effeffccdg12/effffffdffffffffeg11/efffffffedg31/cfffffdddffffffffdff",
  "f9bg42/eg17/eg27/cd9g11/eafeabfbg16/ebfffbffffffebg16/effeeg20/affeffbffbg21/dddfffeff",
  "fffddffdg17/efeeg12/bfdfcc9g11/dfffdg17/eg17/dfefffcg15/dg13/efeg13/dfcdeg17/efffcfcg1",
  "41/dffff9ddfbg20/efeg26/afffbfffffff8efcff9fdfbg10/bfffffffeffeabg18/eg11/afefeg16/eff",
  "ffffffaffffbffffffbfffeffffffbffffffbfffbg119/bbg15/eeffffffbg21/ebbffeeag11/bbffefeg1",
  "2/bfffffbffffbffffffff9fdfbfffdfffdfdf9ddffffeffffbffffffebeg17/efbfffffffabffbbffffff",
  "b9fffdfdfffffdfffdfdfdfdffffffd9fdfbg17/ddg11/bbg15/bg12/bbfffbffffffbffffdfffdfdfdfff",
  "9fffffdg337/dfffffbfffbfcffeg13/aeefefffffffffeffbffefffffffffaaffffffffeff8efcdfbffb9",
  "fdg237/bfffefffffffbfffefffffffbffffffffeeg13/bfffffbg14/efffffeffffffffbffeffbg12/dff",
  "ddfffccfffffffbffffffaffffbffffffafeeeg13/cffedg17/eg15/cfcg121/"]

/-- Packed bitset 12 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask12 : Nat := sunMask% [
  "g24/dffffdg22/bg30/dg43/eg19/eg17/eg21/eeg142/bg11/eg29/eefffffccg21/acg280/bg28/bg41/",
  "dfdf8bg18/bg31/dfefffffffbbffabffdg12/dfffeefeg17/bg31/bg33/bbffffffffeg11/eg22/dfdg48",
  "/edg31/cg16/dfffdg61/eg27/cdg36/ebg10/ebg19/eg21/ag193/dg198/eg26/eg11/eeg31/ag31/afff",
  "eg16/effffffffaffffbffffffbg263/dfffffeffffbffffffeg19/eg14/bg72/bbg40/bffffffffdfffdf",
  "ffbg355/cg16/ag19/efffffffffaag11/8effdfffffffdg253/efffffffbfffffffffeg13/bfffffbg14/",
  "efffffeg11/effbg12/dg28/bffffffbffeeg16/eg18/eg139/"]

/-- Packed bitset 13 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask13 : Nat := sunMask% [
  "g24/9bfffdg22/bg30/dg32/eg12/eg16/eeg17/eg21/eeg11/eg126/efffaeefffffffffefffffbg23/ee",
  "fffffccg21/8cg463/ag31/bg33/abffffffffeg11/efeg20/cfdg12/eg35/eg32/cg16/dfff9bg60/eg27",
  "/cdg12/effeeg19/ebg10/ebg16/effeeg20/afffffbffbg181/dffdg196/eg28/eg40/efffag19/eg11/a",
  "feg18/effffffffaffffbffffffbg10/bg258/eg45/bg12/dg60/bbg40/bg12/dfffbg669/eg11/effffff",
  "fbffffffffeeg13/bg20/efffffeg11/effbg12/dffddfffeeg14/affffbffffffafeeg14/effedg17/eg1",
  "7/cg121/"]

/-- Packed bitset 14 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask14 : Nat := sunMask% [
  "f9fffff9g16/dffffdg22/bg17/bg12/dg62/eeg17/eg21/eeg136/afffffbg11/efeg35/cg21/bg245/bg",
  "64/bg24/ddg127/bg31/bg29/efffbbg20/eg22/dfdg19/dffffffffeg11/efffffffedg31/cg16/dg47/e",
  "g45/eg14/affeg19/eg11/eg20/eeg85/effeg17/ebg73/dg32/dg24/dg171/efeg38/eeg31/bg31/efefe",
  "g16/effffffffeffffbg10/eg137/bg17/eg29/bffffebg11/bg61/eg13/eg17/efffffffffebg23/dfffd",
  "g48/bbg15/bg12/bbfffbffffffbffffdg11/bg372/efeg11/eg15/eg13/efddg261/eg16/eeg34/efffff",
  "eg27/dffffffffdg26/bg20/eg18/eg15/cg123/"]

/-- Packed bitset 15 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask15 : Nat := sunMask% [
  "f9fffff9g16/dffffdg22/bg30/dg16/bffffffffeg36/eeg17/eg21/eeg11/eg124/afffffbeeffffffff",
  "fefffffbg30/ccfffffffffeg11/9cg15/bg228/bg17/dg46/bbg15/dfffffdfdfffdg124/bg31/bg34/bf",
  "fffffefeg11/eg16/effeffdddg28/eg11/eg40/cffffffddffffffffdfffdg43/eg45/cfdg11/eaffaffb",
  "g16/ebg10/ebg16/effeeg20/bffffffffbg23/dg13/dg17/efeeg12/bfffccdg11/dg21/eg39/dg32/dg1",
  "66/dg29/efeg26/afffbg10/cg25/efffbbg18/eg11/efefeg16/effffffffeffffbg10/eg17/bg224/9g1",
  "6/ddffffeg12/bg29/bg15/dfffffffdfffdfdfffdg42/bbg15/bg12/bbfffbffffffbffffffffdfffffff",
  "bg669/eg11/eg16/eeg13/bg26/eg14/bg12/dfffdfffeeg14/bffffbffffffbg20/edg33/efdg121/"]

/-- Packed bitset 16 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask16 : Nat := sunMask% [
  "f9dff7f9ffffbfdfffffffff9bfff5g11/7ffffffbfffbf9fffdg12/7ffffffbbfff5g16/77fffffffedfc",
  "fffeffffffef5fef6fffff7fdffffffff6ef7g14/46dg20/e4fdfff5ff5ff67ffffdfdg116/b73fff9dbff",
  "9ddbffdfffff9bf3g28/511fffffffdf5f5ffffffff95f1fdf555fffffffdff5dg439/ef722fffefffbffb",
  "f3g18/af62f7ffffffaf6633g12/bf7fb3ffffffaf6f2fff7333ef6f7fffff77fffffffefee7fdfcg12/45",
  "g13/ef6f7fffffffcff55g16/d7fffffffdfffffff777fcfffffdf57fffffffdffb93fffbfffffbf1fffff",
  "fdffbf1fffffffffbffffffffefffd5g12/cffff7g10/a5fffdf5fffbdddffdd7ffffffc8f2fffbf8fff9f",
  "9fffdfdffebf3ffffffffeag16/cffcffffffffcg12/cfffff9f9ffffffffddf7ffffffffcf5e5fffecfff",
  "fefffdffc5g13/ef6eg10/6e5g15/5f5g13/df7dffefefffff7f7fffffffff5f87ffcfff9fcff3fffddf8f",
  "fffbffffffef6ff7g12/8f492g19/af4f27bfff33bffb7bff5dd7g117/227ffdg10/cf455g14/e3f7fffff",
  "ffeff99fffe6ffffffffaff83g13/bf333f8e9dffff777ffffffeffe2bffeeg14/eff7ffffffffaf6g18/e",
  "ffffffffafffabffffffbfff3fbf773faff77fff777g223/e9f3f7fff9ffb9fffdffffffeffff7fffffffb",
  "g10/8ff315bfff2ffffffffbff07fffffff9ff159ff315a9f1fdddf5d5ffffffd9fbfbf9fdfffffffffdff",
  "f7g12/bbf3f7ffffff9ff7f3g12/bbfff3ffffffbffff7bbf9fbb9f9fbdg230/efffffcffdffdfffff4ffd",
  "g23/cff6ffcff6ffffffffdg11/efff4fdff57ffff75g229/ccfedffdccffdccdf5deff5deff7f7ffffffe",
  "f66f7ffffffcc6fd5cfccdfffffffce5fdffffffffd5f55ffd555fd775dddfff5fffffffffaaffffaffffe",
  "eg11/bfbffffffffeeg11/bfbg16/eg11/bfffffbfffebfbg12/cfffcbffefffbfeffbdff555aff7f1ffff",
  "ffaf67f7ffffffff6759cf555g25/dffffdafff5g20/befff98cfffffffffcbg10/aag16/8fff5fffffffc",
  "adfffffffffa8ff6fdddf5faa6f5fdd5fdfffffff"]

/-- Packed bitset 17 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask17 : Nat := sunMask% [
  "g24/9ffff5g11/7g10/bg18/7g11/5g32/eg12/6g16/6eg17/eg21/eeg11/eg126/7fffbfffffddg10/bf7",
  "g28/d5g21/9dffffff5g455/6ag31/bf6ef7g28/bbffffffff6g11/eg22/dfdg12/eg14/eg14/7g17/dfff",
  "fffffdg11/cg20/9bg11/dg35/dg33/dffffffddg12/cff6fffffffffdfdffffffffebf7ffffffffebg16/",
  "cffcg21/cfffff9fdg136/efffffcff7g18/ef6ff7g12/cfcf7g21/4fffffff77ffff7g142/6f5g14/eg19",
  "/7ffffffffafff7g15/777g22/2bffeeg17/7g10/6g18/eg13/bg15/7g245/dg14/eg45/bg12/dffffbg35",
  "2/eg11/effdg23/dfffffcffeg30/7fffff5g229/cffedffdecffffffffdffffdeff7g11/effffffffefff",
  "f7cfccdfffffffef5fdffffffffd5ff5fff575fdff5dg21/effffeeg13/bffffffffeeg13/bg38/effbg16",
  "/cbffefffffeffbg11/9g20/efddffffdg30/dffffdg121/"]

/-- Packed bitset 18 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask18 : Nat := sunMask% [
  "g24/9ffffdg22/bg70/efffff6g16/7eg16/76g34/7g126/7fffbffff9fdg10/bf7g28/573g21/5f7g568/",
  "efffffcg12/e7g13/efefffffffffeff77g16/d7g40/9bg23/9g52/ag11/dg233/dg17/dg31/cf5d7g21/5",
  "f7g11/7g124/62g14/ef6f5g33/e6ffffffffaff87g19/eefdg18/bffeeg17/7g10/6g18/eg12/abg22/7g",
  "241/bg45/bg11/bg685/cffedffffcg12/ddg15/effffffffcfffdg13/efdfdfffffffffdfddg10/ddg15/",
  "efffffeffffeeg13/bffffffffeeg13/bg38/effbg16/dbffeffffffffbfff5d5fff7f1ffffffff6g11/6f",
  "5fff557g35/5g20/befffbag10/eg11/aag20/7fffffffeag10/aaff7ffffffffe6f7g13/"]

/-- Packed bitset 19 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask19 : Nat := sunMask% [
  "fbfffffbg17/bg26/bg26/bg29/eg36/eeg39/eeg11/eg124/bfffffbg17/bg32/bg20/bg463/ebg31/afe",
  "eg26/bffffbffffffefefffffffbbffeg16/efeeffffeg29/eg51/eg20/bbg42/eg59/eafefffbg16/ebg1",
  "0/ebg16/eg53/efffffffeeg11/eg14/efeeg52/eg19/ag31/eg17/efffag19/afffffffffbg146/efeg16",
  "/eg28/afffbg13/bfffbg18/efffafffeeg14/eg11/afeg27/ag11/bg246/bg35/bg29/bg11/bg11/bg17/",
  "bfffbg30/bg16/bg12/bbfffbffffffbg16/bg237/eg11/eg26/effeffeg381/affffeg28/eeg13/bg16/e",
  "g17/bffffffbg17/bffeg15/bffffbffffffbg78/beg27/eeg29/ag11/ag11/aeg15/"]

/-- Packed bitset 20 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask20 : Nat := sunMask% [
  "g24/bg23/bg63/eg34/eg179/bfffbfbg14/bbg31/bbg20/bffbg460/abg31/afeeffffffffafeefbg12/b",
  "ffffbg18/efeg18/eeffffeg27/eg53/eg19/bbbfffbg17/bfbg52/ag141/eeg11/eg14/efeg11/eeg38/e",
  "feg19/afffeg45/affbeg19/afefffffffffbffffbg123/eag14/efeg27/efffbg13/afffbg39/eafffeeg",
  "28/eg720/efffffeg11/eg26/effeffeg27/eg352/aaffffag28/eeg11/bfbg16/eg11/bg12/bg16/ebffe",
  "g20/bg20/eg64/beg27/aag16/ag12/ag11/affefffffffaaeg15/"]

/-- Packed bitset 21 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask21 : Nat := sunMask% [
  "bffd19bbff15ffffffb35951fbd9b9fffffff37dffffffffb759f3b3591fff5f55bf5f11g19/37919f7ff7",
  "7f75f5566ff466fdff6fedfef665f76ffdfdfffffffe65fffffffff6efff6ffffff6f5f47ee5ffefffffff",
  "fdfeeffffff667f66765f46fffffffeff88fad88cfac9c8fbd99ffac898g19/ec8faffffffffdfccfaef88",
  "fffffffacfa8fffffffbfd99fececcfecccc2ef0012ac0243a4f482b4f0faad8f9fffffffa44g14/2e4f0f",
  "ffffff2a4f00ffffff2b4f20ffffff2af0ff7ef4c4eecccc3ef01022d04c324a48eefcccaac8fafffffff3",
  "55ffffffff3759f322414f2f5ff0fe4f44ffffff66ffc6ffffff337911feccdc674464aefa00a2c004b2f8",
  "48b35115eeccdcffffffe244ffffffffa658f2a2400fefff44g12/e26f00ffffffbaec88fe5544e6444g10",
  "9/b6f52022c0a4324868ffffffaaefb8fffffff355ffffffffaec8fa22662f2f5ff1aa4f20ffffff33ff39",
  "ffffff226060fe446566546cg108/26f850aec8fc375ff9264040g12/e644ffffffff6660f2a650ff3f5f5",
  "f2f4f40ffffff375f51g13/64444e6c444fff999fbc88ffec8c8fffbfbfac898fffffffbddfffffffffecc",
  "feffffffffdfc8fecf8ffffffffaefaafffffffaf88ffefcccfeccccg216/2fff00ffd88cbf6f6a2f420fe",
  "fc898ffffffff44ffffffff2f62f22f404f6f5f642f4f00ffffff2f4f28ffffff2ff222ffcccc6f4444f6f",
  "008f3f155fff848f2f000faf8b8g19/6f0f2f2f20fffff01g16/00fffffffaf88af6f444f6f4f427f60022",
  "c604ffffff22c680aadf98ffffffe2efffffffff26c6f26fc64f6fdf80aacf01ffffff22cf00ffffffaaee",
  "8f76c64466c746f6f8f0f6c444f2484afffffffeccdcfffffff244fffffffffe40faf2f00fffdfc8fa4f8f",
  "fffffff35ff1fffffff66800f64454f644fda7f00023c004ffffff335311abcf98ffffffe344ffffffff2f",
  "40f323f00f6f5f442f6f00fffffff34f10ffffff236000776c546f444466ff6effffff326f6aa66ffaaaef",
  "baffffffe26fffffffff266ffa226f2fbf7f3f2f6f2affffff22ff2affffff66ef6efeeffe666f6eaefc8c",
  "aaca8dbaefeeffffffafc89dg18/aec8feaacc8fafdf8caadf8cfffffffbdf9dffffffaae8fcfececceecd",
  "ccg109/7f119fbf3fff3f95df3f9f9g13/3f7fffffffff7f5fbf3f11fffff19fbff19fffffff7ff1ffffff",
  "ff7f119fffffff7f5dd26f2ff22c0ff3249ffffffffaad8fffffffff2f4g14/3f40ff2f5fff6e4ffffffff",
  "faacfffffffff2260ff764cff6e66g117/aca8dfac8cffaf889facf99fffffffaecfffffffffeeffbfac88",
  "fffdf89g13/acf8dfffffffaecf9fececdfecdfde6f0ff62c0f4f24848624100eae898fffffffbccffffff",
  "ff6e40ff624f0f6f5f006e4f4cffffff624f00ffffff626020765444665c4f26f81322c014ffffff22d050",
  "aac89affffffe3c4ffffffff26c1f22fc01f2fff322adf9fffffff22cf10ffffffa2e01076c45466c456bf",
  "f003afc006ff4c5eef4f46bfd99bffffffef44ffffffffaf40faaff04faf5f82af6f02ffffffff5f1bffff",
  "ffaf6012ff4c46ffcf46fef010f2e23ff24858f35111fac898fffffff244fffffffffec8fbf6445fff5f10",
  "ff4f54g19/2f810fffffff75f5526f04022c044324f48226362aac8d8ffffffe254ffffffff2644f2226f4",
  "f3f5f412a4f40ffffff235f40ffffff666c44764f4ff75555"]

/-- Packed bitset 22 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask22 : Nat := sunMask% [
  "b7fd11b3ff15ffffffb35951bbd9b9fffffff37dffffffffb759f3b3591fff5f55bf5f11g19/37911f77f7",
  "7f75f5566ff466fdff6fedfef665f76ffdfdfffffffe65fffffffff66fff6ffffff6f5f476e5ff6fffffff",
  "fdfeeffffff667f66765f46fffffffeff88fad88cfac9c8fbd99ffac898g19/ec8faffffffffdfccfaef88",
  "fffffffacfa8fffffffbfd99fececcfecccc2ef0012ac0243a4f482b4f0faad8f9fffffffa44g14/2a4f0f",
  "ffffff2a4f00ffffff2b4f20ffffff2af0ff7ef444eecccc36f01022d044324a48eefcccaac8fafffffff3",
  "55ffffffff3751f322414f2f5ff0fe4f44ffffff66ff46ffffff337111feccdc674464a6f200a2c004b2f8",
  "48b35115eeccdcffffffe244ffffffffa650f2a2400fefff44g12/a26f00ffffffbaec88f65544e6444g10",
  "9/36f52022c024324868ffffffaaefb8fffffff355ffffffffaec8fa22662f2f5ff12a4f20ffffff33ff31",
  "ffffff226060764465665464g108/26f050aec8fc375ff9264040g12/e644ffffffff2660f22650ff3f5f5",
  "f2f4f40ffffff375f51g12/764444664444fff999fbc88ffac8c8fbfbfbfac898fffffffbddfffffffffec",
  "cfeffffffffdfc8facf8ffffffffaefaafffffffaf88ffefcccfeccccg216/2fff00ffd88c3f6f6a2f420f",
  "afc898ffffffff44ffffffff2f62f22f404f6f5f642f4f00ffffff2f4f20ffffff2ff222ffcccc6f4444f6",
  "f000f3f155fff848f2f000faf8b8g19/6f0f2f2f20fffff01g16/00fffffffaf88af6f444f6f4f427f6002",
  "2c604ffffff22c600aadf98ffffffe2efffffffff26c6f26fc64f2fdf002acf01ffffff22cf00ffffffaae",
  "e8f76c64466c746f6f0f0f6c444f2484afffffffeccdcfffffff244fffffffff640f2f2f00fffdfc8fa4f0",
  "ffffffff35ff1fffffff66000f64454f644f527f00023c004ffffff335311abcf98ffffffe344ffffffff2",
  "f40f323f00f6f5f442f6f00fffffff34f10ffffff23600077645467444466ff6effffff326f6a226ffaaae",
  "fbaffffffe26fffffffff266ffa226f2f3f7f3f2f6f2affffff22ff2affffff666f6efeeffe666f6eaefc8",
  "caaca8dbaefeeffffffafc89dg18/aec8feaacc8fafdf8caadf8cfffffffbdf9dffffffaae8fcfececceec",
  "dccg109/7f119f3f3fff3f95df3f1f9g13/3f7fffffffff7f5fbf3f11fffff19fbff19fffffff7ff1fffff",
  "fff7f119fffffff7f55d26f2ff22c0ff3249ffffffffaad8fffffffff2f4g14/3f40ff2f5fff6e4fffffff",
  "ffaacfffffffff2260ff7644ff6666g117/aca8dfac8cffaf889facf99fffffffaecfffffffffeeffbfac8",
  "8fffdf89g13/acf8dfffffffaecf9fececdfecdfd66f0ff62c0f4f24848624100eae898fffffffbccfffff",
  "fff6640ff624f0f6f5f006e4f44ffffff624f00ffffff62602076544466544f26f01322c014ffffff22d05",
  "0aac89affffffe3c4ffffffff26c1f22fc01f2fff322adf1fffffff22cf10ffffff22e01076c45466c456b",
  "ff003afc006ff4c5eef4f46bfd99bffffffef44ffffffffaf40f2aff04faf5f02af6f02ffffffff5f13fff",
  "fffaf6012ff4446ff4f46f6f010f2e23ff24858f35111fac898fffffff244fffffffffec8fbf6445fff5f1",
  "0ff4f54g19/2f010fffffff75f5526f04022c044324f48226362aac8d8ffffffe254ffffffff2644f2226f",
  "4f3f5f412a4f40ffffff235f40ffffff666444764f4ff75555"]

/-- Packed bitset 23 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask23 : Nat := sunMask% [
  "fffdfbg15/9fbffdbfdg21/bffffd9ffffdffffffffbg22/bbffffffffdffdg16/eg20/67g28/eg24/7feg",
  "17/9bfeff8fffc9c9fff99ffefbfdg20/c9fbffffffffdfcffffff9fffffffecfadg10/99g12/3ff1dffbf",
  "bffbbffdffbff9fbffbg30/bfffffff7g39/dg109/affffbfbe98ffffffffbf99feecffdffffffebfdffff",
  "ffffefd9fbffffffefffdg13/eaef8dffffffbfef89ffffffffdddg109/bfffbbf2efff33ef6ffffffffae",
  "g10/b7g15/766f6f3f7ffffe7ff7g18/3f6f6bffffff767feg109/6ffffffefdg11/dc7g15/dffffffff6f",
  "ffffe7ffff7fff5f7ffff5g34/d5fff9fbffeffffffbfffffbffffebfdfffffffffdg10/edg28/eg247/9b",
  "fff98g10/3dg31/6f51ffefffff6f5ff5ffffff2f5fafffffff3fff2bffffff7f55d5g108/7fffffffff7f",
  "fffffff3ffd7bbdffdg18/3ffff77fffffffdfdfbffff5ffffff3bdfd5ffffffbg13/dfdffffbfbffe76ff",
  "f7bfbffffffffeg11/6g12/bfbfffb2fffffeg15/7g11/7f2g10/7fffffffff3f37ffffffff3f3f7abg10/",
  "e36fffffffff7f67f763ff6fef7f6f3f7ff7fffffffb6ff7ffffff3f6f6fffffff7fe7e7g108/bfffbffff",
  "bbfbbg13/bg23/bfffbg11/bg11/bg10/bg560/bfffafbfffffffffbffbbg13/bg44/ag12/bfffffffeffe",
  "g109/bffbfffffbffffefffffffffbffbffffffffefefffffffffbffffbg12/eg25/effbg15/ddbfff77ff",
  "f4d59fff5d3ffcffdffffffff4dg10/effbff457fff7f7g29/5fffffffff7ffd2ff1cbf2e36f735f4ff3f3",
  "e3efcbg27/66f6f3fff4f2a5ff1ffffff2bfff5ffffff7f6f4dffffffff55d5"]

/-- Packed bitset 24 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask24 : Nat := sunMask% [
  "fffdg25/dg64/bg29/eg20/67g55/eg121/3ff7fffbfffffbfffffbffbg35/bg162/bfffdfffffffffbffb",
  "ffefffdfffffffbfdg39/bg12/efb9g128/eg47/efeg33/6f6bg120/6ffffffefdg12/eg16/dffffffff6f",
  "ffffeg56/dffffeg20/dg20/eg29/eg297/efdfffffffff6fdff7ffffffffdg145/7ffffffff3fff7fbfff",
  "dg41/5g41/bffe7ffff7ffbg20/7g14/bg270/bfffffffffbg644/eg222/eg21/eg16/bg38/effbg15/dfb",
  "fff77fffcdf9fffff3fffffdffffffff5dg16/cg37/7g13/effffffaefeffbffeffbffebeg31/efeffffff",
  "ffbg10/abg12/efeg13/"]

/-- Packed bitset 25 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask25 : Nat := sunMask% [
  "fffdfbg17/bfffffdg21/bfffff9g13/bg22/bbg28/eg20/6g75/bffffag14/efbfdg21/9fbg10/effffff",
  "dg10/ag12/9g12/3ff7fffbfffffbfffffbffbfbg33/bfffffff7g156/bf9bffffffffbffbg16/dg39/bff",
  "bg11/b9g180/3g29/3ffffbg120/6ffffffffdg11/dg17/dg71/9g11/bg11/bfdg21/dg293/7g35/dfffff",
  "fff6ffffdg18/7g125/7fffffffff7ffffffff3fff7bffffdg36/bffff5g18/bg32/bg35/bfffffbg57/3f",
  "37ffffffff3f7f7g13/7g13/7f7g10/7f3ffff7g18/3fff7g121/bffffffffbbg16/bg23/bg38/bg560/bf",
  "ffbfbfffffffffbffbbg13/bg44/bg133/bffbfffffbg14/bg11/eg16/bg12/eg28/bg17/bfff77ffffff9",
  "fffff3fffffdfffffffffdg54/7g20/bfbfffbfffffbfffbeffbg32/bffffffbg10/abg15/dg12/"]

/-- Packed bitset 26 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask26 : Nat := sunMask% [
  "fffdg25/dg27/dg66/eg20/67g53/7g126/7fffbffffbfffdffbg38/bg157/effffbffedcffffffffbfd9f",
  "eefffdffffffebfdffffffffefdffbg25/bff9dffffffbfffd9g336/effffffffdg12/eg16/dg71/dfbffe",
  "g20/dfffffffffdg10/eg29/eg247/dffffddg11/dg33/ddg22/5g145/7ffffffff3fff7fbfffdg41/5g41",
  "/bffe7fffffffbg20/6g14/bg280/bfbg77/bg639/eg147/eg23/eg14/bg38/effbg15/ddbfff77fffcd59",
  "fff5d7fffffdffffffff4dg10/effbffddg36/5g13/eff7eff3e76ff3ff6ff3f7e3eg41/bb7ff3ffffffab",
  "fff7ffffffff6f7g13/"]

/-- Packed bitset 27 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask27 : Nat := sunMask% [
  "fffdfbg15/bfbfffbfdg21/bfffff9g13/bg22/bbg28/eg20/67g53/7g20/bffffag14/efbfdg20/cg20/d",
  "ffffffffefag11/b9g12/3ff5g18/bfbg33/bfffffff7g149/affffbffedeg10/9bfeedffdffffffeffdg1",
  "0/dbg26/eeefadffffffbfffb9g336/6ffffffffdg11/df7g15/dffffffff7g17/7ffff7g39/9fbffeg12/",
  "bfffffffdg20/eg29/eg248/bfffbag10/7g34/d9ffffffff6f5ffdffffffafdfag143/7ffffffff3fff7f",
  "bdffdg41/5g44/ef6fff7bg22/7g12/bg40/7f3g20/3f37ffffffff3f3ffebg10/e36fffffffff7f67g14/",
  "3f7g21/3f7f7g776/bg11/bffbg14/bg44/bg136/bg10/eg12/bg10/eg14/bg38/effbg15/dfbfff77fffd",
  "d79fffdf7ffdffdffffffffcdg10/effbg40/7g13/7ff1fbf3f37f735f7ff3f3f3ffdbg38/7b5ff5ffffff",
  "fbg10/7f7f7dg12/"]

/-- Packed bitset 28 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask28 : Nat := sunMask% [
  "fffdfbg15/bfbfffbfdg21/bfffff9bfffffffbffff9g22/bbg11/dg16/efffffffffdfffffffffe65g21/",
  "7f5ff7ff5g11/dg11/7g20/bfffdadg13/efbfdg20/c9fbg10/effffff9ffffffffefag11/b9g12/3ff5g1",
  "8/3fbg13/7dg18/bfffffffbg23/3g133/ebaefffffffffbbg13/eeg10/bffbf6fff3ffefff77g12/eeefa",
  "fffffffbfffbbfffffff7f7g110/bffffaffffffbbefeafffffffeg11/bg10/bffbfa777f7f3f7ffbfeeff",
  "efffffffbg10/3f6ffaffffff76ffeeg108/6ffffefffdfe7ffffffffdf6g15/dffffffff7ffffff7ffff7",
  "fffff6ffff6g39/9fbffeg12/bfffefffcfffffffbg13/dg15/eeg10/aeg22/eedg218/bg21/effffbfcff",
  "fffffffdg11/bfaffddg10/dffcffffffbfdfag21/ddfdg108/3ffffbf7ff77ffffffffdff3bfdffdg18/3",
  "fdff37fffffffdffdbffff1g18/bg11/77dff7fffbfef7ef66ff7b7g36/ef7f33fffffeeg13/bg12/6f3ef",
  "ffffffff7fffffffef3f135ffffffffd3b7effffcffffffe37g15/77ff3fff5f742f6ff6g18/3f7f3effff",
  "ff7ff5f4g14/effeffeffaaefffeg24/bfffbfbfffbfafeffaffffffaag12/eg10/eefeeg336/bbdffffff",
  "fffeedbfffffffff3g16/3ff1ff3fdfff6ecg21/3feg10/eeg222/bfffbebfefffffffff3bbfffbfefffff",
  "ffbeg12/3g15/e6ffeffffffffefbg20/e7g111/bff3fbfff7ffffeffeffefffbffbg20/bfe7fabffbffff",
  "fffbaffff2g20/effag11/efffbfaf7f77ff3ef7afffb73fefbfffffffffaeg11/effbg10/bg29/3ffffff",
  "ff7fff7fffffff3f1fff35fffffe3ffeedbfffffffff3g10/bfddfff77fffbfdfffaacfffffffffabg12/6",
  "g11/dfff"]

/-- Packed bitset 29 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask29 : Nat := sunMask% [
  "fffdfbg15/bfbfffffdg27/9bg12/9g22/bbg11/dg16/eg20/6g27/7g47/bffffag14/efbfdg21/9fbg10/",
  "effffff9g23/9g12/3ff5g18/bfbg33/bg166/bbg10/bbg13/eg14/bfeg36/bfffbbg120/bffffbg59/bff",
  "fffeg23/affffff7fffeeg108/6ffffffffdg11/df6g15/dg31/7g39/9fbg15/bfffffffcg21/dg294/eff",
  "ffffcg21/bfafffdg13/cg33/dfdg108/3ffffff7ff7g12/7bffffdg23/7g11/dfffff5g18/bg11/77fff7",
  "g10/6ffffb7g40/bbfffffeg29/3g20/bfbbg10/3f7g13/3g20/bfffff777ffff7g18/7fff7fffffff7fff",
  "f7g759/bfffbfbg12/bbfffffefffffffbg33/eg31/eg112/bffbg20/bg28/bfffbfffffffbeffffbg23/b",
  "g17/afff77ffffffafffff3g70/7g12/7fffffffbfbfffbfffffffbfffffbg39/ag10/ebg28/"]

/-- Packed bitset 30 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask30 : Nat := sunMask% [
  "fffdfbg15/bfffffbfdg27/9ffffffffbffff9g22/bbg28/eg20/67g26/7ff7g23/7g20/bfffdadg13/eff",
  "fdg41/9ffffffffefag11/bbg12/3ff5g18/bg35/bg31/3g133/ebaefffffffffbbg14/eg15/efffbg20/e",
  "eefafffffffbfffbbg336/effffefffdfefffffffffdf6g15/dffffffff7g17/6ffff6g39/9fbg15/bffff",
  "fffcg21/dg28/eg23/edg247/cg23/effddg10/dffcffffffbfdfag21/ddg115/bfffff7g11/3ffdffdg23",
  "/7g11/dfffff1g32/dg10/7ef6fff7f7g62/bg12/7f3g20/3f13g10/3ffeg11/e37g15/7fffbfffffff3f7",
  "g21/3f7f3fffffff7ff5g448/dfffffffffeedg10/7g19/dfffffffffedg21/7feg11/eg226/bfffeg10/b",
  "bfffffefffffffbg33/eg10/bg133/bffbg10/eg12/bg22/efffbffbfffffffbaffffbg20/effbg17/afff",
  "77fffff7bg20/eg11/eg13/bg29/3g20/3f3fff35ffffff3ffffdbg27/77g10/bdg10/bg12/7g11/dfff"]

/-- Packed bitset 31 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask31 : Nat := sunMask% [
  "fffffbg15/bfffffbg29/bbfffffffbffffbg22/bbg28/eg20/77g29/7g49/ag14/eg54/eg13/bg13/3ff7",
  "g18/bg35/bg31/3g133/ebbeg10/bg14/eg19/bfffffff7g12/eeefffffffffbfffbbfffffffff7g115/ef",
  "fffffffefeeg50/effeg20/eg123/eg10/eg11/6g42/effff6g57/bfffefffeg37/eeg10/aeg272/eg41/e",
  "ffffffbg137/3ffffbfffff7g11/7g30/7g11/bffff3g18/bg24/7ef6g44/7ffbg20/bg12/6f3g18/efffb",
  "g11/bffeffffeffffffebg27/eafeffeg59/bbeg28/bfffbfffffbfafeffaffffffaag376/eeg11/7g28/6",
  "eeg21/7feg239/eg14/bfffffefffffffbeg32/effffffffeg135/bffbfbffffffffeffeffeffffffbg26/",
  "bffbfffffffbaffffag20/effbg15/bfaf7f7g11/bfffefbg10/eg25/bg29/bg20/7f3fffbfffffff3ffff",
  "fbfffffffff3g17/7g11/bg11/bg12/7g15/"]

/-- Packed bitset 32 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask32 : Nat := sunMask% [
  "fffffbbfff37fffffffff971ffdbf9ffffffff7dg10/5bffbff9ffffffffbfff71g21/df9ffff77ff5ff56",
  "fffff6fdff7feffeff6ff7fffdfffffffffe65g10/efff7g12/ee5g11/dg17/dfdg12/bfbf88dfac9c9fff",
  "ffffad8f9g19/eceg15/aff89fffffffecfedfffffffbffd9ffdfdfffcccd7ff3ffbfdbbf3f5f5fffffffb",
  "fd9g28/5f1fffffff7g13/df7fffffff3fffff7ff5dfffdddg541/6ffef7effcfdfffffffff445g12/e6fc",
  "ffffffff76fef7f7g10/6fff45fffffff7ff55g13/7f57ff7f555fffbfbfbeb8g10/bfffafff9fffffffbf",
  "dg27/effcffffffffaefaffffffffafddffffdddfefdcdg221/7ffd88fbf6f6ffffb9fffdcfbg24/3f515g",
  "19/afcf2fffffff2ff67bffdddfefcccffff3fbf3fb55fffb59fffffffbfbf9g23/bf7f35g23/55fffffff",
  "bfffbffffddf7f7fdfffff3ffdf25fffffff2f681fbdff9fffffff2eg10/6cff3fff77ffffffffadf81g19",
  "/eeedfffd775fecfcffffefff7ce6ffb5f7g10/efffffffff74eg10/4eg16/5faffffffff3dg11/7e7ff7d",
  "77fff57ffeff2ff23f8fffffffff3f3ffabg10/ebfcffffffff6ff6ff7ff7ffffffff3g12/3g16/77fdff6",
  "ff6g329/3fffffbfff3f9fff3f9g15/7g11/7f7fffff1fffffffffbff1ffffffff7g13/d5ffffffff7f5df",
  "6ff7ff67eefff6cdffffffffeedcg26/7fdg10/edfffffffffeecfffffffff6ee6fff7ffffeee6g221/6ff",
  "6bdcfff25c4ffeff8feg12/bdfffffffff6e7g15/6f5f4fffffffefdf0fffffff6a74ff77557ff65c4feff",
  "ffbg13/2ff5faag10/e3g10/26fff3g12/2aff9fffffffa3fff7ffffffaaff5977ff7577ff57fffafffffa",
  "afffeeg11/bfbffffffffeeg11/bfbg16/eg11/bfffffffffeefbg10/effffffbf3ef3fff6d59f3f555fad",
  "df9fffffffa4dfffffffffeeffbf7555g32/aff5ffffffff77fff7ff3f333fb7f335f79f3f373fbd9f9fff",
  "ffffbddffffffff3757f3b77f5fffffff7f5f55ffffffb3ff75ffffff7f7d5d775fffff5557"]

/-- Packed bitset 33 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask33 : Nat := sunMask% [
  "g21/9fdfffbfdg21/bfffff9g37/dg28/eg20/67g180/3fffffbffbfdfdfffffffbffbg28/dfbg21/df7g5",
  "65/effffffffdg11/dc5g12/effdfffffffff6fff7g16/d5g39/bfbffeg12/bfffffff9fffffffffdg40/e",
  "fag11/dg238/98g10/b9g31/bf59g20/afdf2fffffffbfff7bg130/7ffffffff3f7d5g34/7g11/d5g22/dg",
  "21/ef6g27/6g31/ag23/7g899/eg26/eg32/eg25/effffbg16/dfaag11/bg10/aeg16/aaffdfffffffabg1",
  "0/bfffd9g15/bfffffbffffeg12/bfbffffffffeg12/bfbg38/effbg17/bffef7fffff59fff5d5fffff9ff",
  "ffffff4dg10/efffff557g35/5g16/3fff3fb7ff3ff7g10/bg28/7f7fffffffff7f77fffffffbff77fffff",
  "fff7f7g13/"]

/-- Packed bitset 34 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask34 : Nat := sunMask% [
  "fffffbg15/bfffffbf9g27/9ffffffffbffffbg23/bg28/efffffffffdg10/65g29/5g11/dg36/9ag14/ed",
  "bf9g41/9ffffffffefeg12/bg12/7ff7g12/dfffffffbg33/bfffffff7g15/7fffffff3g557/effffffffd",
  "g11/5f7g12/effdffffffff7ffff7g12/6ffff7g33/5fffffbfbffef8g10/bfffffff9fffffffffdg40/eg",
  "24/dg240/dffffffbg26/59g20/afdg23/dddg114/bg13/3ffd3fbdff9g20/dff3g17/1g22/dfffffffffd",
  "fdfffffffffef6fff7g35/7g41/7f7g10/7fffffffff3f9fffffffff3f3ffebg10/ebfdffffffff7ff7g14",
  "/3g35/6ff7g329/bfffffffff7fffff3fbg15/7g19/bg36/5g11/dg328/7g33/bg30/7g13/eg23/eg112/b",
  "g10/eg12/bfbffffffffeg12/bfbg38/effbg17/bffef3fff7f7bffff7g15/6g11/effbg40/7fffffffff7",
  "fff7ff3fbf3fb7ffbdffff3f373fffbfffffffffbfdg15/77fffffffff7f5ff5fffffffbff75ffffff7f7f",
  "5fffffffff55df"]

/-- Packed bitset 35 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask35 : Nat := sunMask% [
  "g10/bg16/bg93/eg23/eg79/aeffaebfbfffffffafbfbg49/eeg10/bfffbg15/bfffffbbg13/bg65/bg557",
  "/effefffffeg11/eeg13/eeg28/efffeg40/bfbfffbag18/bg303/bafbfeg39/bffbg20/afeg30/bfbffff",
  "fffffbfbfffffffbfffbg27/bg33/bfffbg17/bffffaffffffffafebg44/afffbg19/eeg18/effffeeeg27",
  "/eeg30/ag472/bfffffbfffbfbfffbg37/bg12/bg469/effffbg13/affffaag40/afffbfffffffag11/aaf",
  "ffbg15/afffffaafffeeg11/bfbg40/eg11/bfffffffffeg20/bffefbffffffbg20/eg177/"]

/-- Packed bitset 36 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask36 : Nat := sunMask% [
  "ffffffbg20/bfbg36/bffffbg23/bg12/efffffefffffffffeg19/eg29/eg50/beg14/afbfbg37/bfffbff",
  "fffffeeg14/bffffffffefeffffbffbffbbg16/bg62/bg557/efffffeg15/eg13/eg29/eg44/bfbfbffag1",
  "4/afffbfffffffbg29/eg11/ag273/bg24/bffbg20/afeg21/efeffffffbfbfbg17/bfbfbg27/bg37/bg22",
  "/affffffffbffaffbg41/ag38/efffffffffefeffbg94/efffffabfbfffffffffbffffebg10/ebg397/bff",
  "fffffffbfbfffbg37/bg56/efefffffeg10/eg41/eg10/eeeg11/eg237/eg17/eg41/eg11/eg11/eg17/ef",
  "fffbg18/bbg40/ag11/ag11/affffbg15/bffffffafffeg12/bfbg52/bfffffffffeg13/effffffbffeg16",
  "/eg11/eeg177/"]

/-- Packed bitset 37 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask37 : Nat := sunMask% [
  "bffffbbfffbg10/bfffffbfbg24/bffbbfffffffbffffbg22/bbg12/6fffff6fffffffffeg19/e67g14/7g",
  "14/7g13/eg13/76ffeg16/bag14/eg41/bffbbfffffffbefag11/bbg12/3ff7f3bfffbffffffbff7fbffff",
  "ffbffffffff7g19/bg31/3fffff7ff7f7g12/eg17/eeg12/7fffffffff7f7ff77g13/7fffffffffeeg10/7",
  "f7ff7ffffffff7fffaffbf3b7e327ffffeff77b37eeg11/eg12/7ff7ff7ffffffff7g12/eeef2fffffffbf",
  "ffbbff7f77ef77eg325/affbfbaffbffbffffbfff3f3g12/eg11/7ff7f7bffbffffffff2ffff3ffffffbg1",
  "8/efff7g13/bebag10/bfffaffbbfffffffbg29/effbffffffffaeg16/effefffeg224/7g22/bbg18/6fe7",
  "f7g12/2fff3bffffffafeg19/ef6fe7fffffffbfff777ffffeff7f363fbfbfbg21/7f7f7fffffffff7g16/",
  "7g12/bg17/3ffffb7fffffff7f7b3ffffbbfffffff7g26/bfffff33g43/7ef6ffbg65/bg12/7f3ff6g10/e",
  "fffffabebaffffffffbfbbfebg10/ebeg27/afffbg31/efffef7g13/effbfffffbbaffbbg18/efefff3fff",
  "bfffffbf2f7f3bffffffaag10/7g11/ef6feg331/67e7ffffefffffffffeeg11/7g18/7g10/e7fffffffff",
  "eeefffffffff7f6fffff7fffff77g118/efefffebeffffbabg14/eg18/bbfffffbbg14/efefffffffffeff",
  "fffffefffeffffff7ff6fe7g12/ebebfffbfffffffbefffffffff7f67ff77g10/6e7fffffffffeaefeffff",
  "fff7f7fff7f77ff7g116/bffffefffffefffffeffffffbfbffffffffeg11/effffffbfffffffbfffffbg20",
  "/effbffffffffeffffff3f3f7f77ffffffff3fb7ffafbbbfffffffaeg11/eg13/bg29/33g120/"]

/-- Packed bitset 38 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask38 : Nat := sunMask% [
  "fffffbg15/bfffffbfbg27/bffffffffbffffbg23/bg28/eg19/e67g29/7g49/ag14/eg45/bffffffffefa",
  "g11/bbg12/3ff7g18/bg35/bg31/3g557/affbfbfffbffbffffbfff3f3g12/eg17/bg11/2ffff3g43/bffa",
  "g10/bfffafffbfffffffbg29/eg11/aeg23/eg248/bg48/bg156/7f7g93/7ef6g68/bg12/7f3g20/bfbbff",
  "ffffffbfbbfebg10/ebg28/ag35/efffeg457/eeg41/eg22/7feg268/bg30/7g13/eg136/bg10/eg12/bfb",
  "ffffffffeg18/bfffffffbfffffbg20/effbg15/bfbf7f77ffffffffbfb7ffafbfbfffffffaeg25/bg29/3",
  "g121/"]

/-- Packed bitset 39 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask39 : Nat := sunMask% [
  "g21/bfffffbg26/bg11/bffffbg52/eg20/77g29/7g49/eg14/eg45/bffffffffefeg12/bg12/7ff7g16/7",
  "fbg67/3g41/eg54/eg35/7ef27g10/b7g13/eg27/7g12/eeefafffffffbfffbbfffffffff7g326/eg11/bf",
  "fffbfff3f3g30/bg11/affff3g46/ag10/bfffaffbg38/eg11/aeg271/bg37/bffffbffffffbg158/7g93/",
  "7ff7g68/bg12/7f3g34/bffebg10/ebg28/ag64/bfag28/3g11/2f7ffbffffffaag10/7g365/eeg41/eg22",
  "/7feg12/7g241/bfbg11/beg16/7g24/eg149/efffffeffffffbg10/eg18/bfffffffbfffffbg20/effbg1",
  "9/7g13/bfffefbbfffffffffeg25/bg151/"]

/-- Packed bitset 40 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask40 : Nat := sunMask% [
  "ffffffbg14/bfffffbfbg36/bffffbg23/bg12/6fffff6fffffffffeg20/77g29/7g31/eg17/eg14/eg41/",
  "bfffbffffffffeg14/bg12/7ff7f7bfffbffffffbg11/bg60/3ffffffff7f7g12/eg47/7g13/7fffffffff",
  "eeg10/7f7g11/7g435/effbfbag14/3f3g12/eg17/bg11/6ffff3ffffffbg18/eg17/befeg10/bfffbffbb",
  "fffffffbg32/bffffffffbeg19/eg228/7g22/bbg40/3fffffffafeg37/7fffffeffff373fbfbfbg25/7g2",
  "6/7g12/bg33/7g15/7g77/7ff7ffbg80/3ff7g10/efffffabffaffffffffbfbbfebg10/ebg28/eg39/eg44",
  "7/efffffffffeeg41/eg10/eeeg11/eg12/7g224/6g17/eg12/bg16/77g12/7fffffffffeg11/7f7fff7f7",
  "g120/bg10/eg12/bfbg27/bg13/bg20/eg18/bfbf7ff7g10/b7ffeg11/eeg55/7bg120/"]

/-- Packed bitset 41 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask41 : Nat := sunMask% [
  "g21/bfffffbfbg36/bffffbg36/6fffff6fffffffffeg20/77g29/7g13/eg35/eg14/eg53/befeg12/bg12",
  "/7ff7g13/bff7fbffffffbffffffff7g51/3g23/eg72/eg10/7ffff7g444/efffffag14/3g32/bffbfffff",
  "fffeg51/eg10/bfffbffbbg40/bffffffffbeg271/bbg36/bffffbg57/beffbfbg101/7g15/7g32/7g44/7",
  "fffffbg80/bg19/afffbg10/bbffbg11/bg87/bfffffffbfffbg38/7f7bfffffffbg366/efffffffffeeg4",
  "1/e7fffffffffeeeg11/eg133/efffffeffffbeg35/bg23/eg48/bfffffbfffffffbg40/ebg10/7f7g150/",
  "bfbg27/bfffffffbfffffbg39/7fff7g13/bfffeg38/bg30/3g120/"]

/-- Packed bitset 42 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask42 : Nat := sunMask% [
  "f9fa89f9d8f9ffffffffdf8dfffccdffd899f9d889fff88bfffabbg13/bfbabfffffff9db8dfbf9f9f9dff",
  "ffdfcedf9d899fefecdcfccfdg12/eeeccdfefccdcecccdfffccdeeeeffcfceedefefefeefeefffffffdec",
  "efffefdfdeeefefcfdcedffffff8cfa89cdfcfdffffffa8ec8fdcfccdffeccda8e8898ff889beeabb8de88",
  "9afefafaaeaabffffffd8ea8deaf98d88ef8fccfccd89e89988fa89abeafbffffffccccddccefddfce8898",
  "8ef898fff89aeeabb9dc889afefafaaeeafffffff89ca8fcaf98988cf8fccdecd88c899f9fb9ff9c8fffff",
  "ffffdcc8ffceccffcc88ffcc88ffffccffeefbfffeaafffffbfffeaag14/ef9fff9df9ffcddcfffc89g109",
  "/8aff8feg11/88df9dccffcdfcdf8988df89ffffffaeffbb8ddf99afffafbbffbbfffffff9dfbdcaff8dc8",
  "df8fecdfcd8fdfb9g108/99fa998bc8f9ffffff88cc9fceecddfcc8998cca99cffcddaeeabb8dc8f9afefb",
  "faafafbffffffaaeabffaf99988cf9fcddcdda8ca99ccfecdcdccfdffffffdfecdfcceccdfccccdfccccdc",
  "ffccfefefffcdccedffffffeeeeeg13/eefdcfcccffffcdcfdccccfd8afb8989f9f9ffffffbbffffddfddd",
  "fcf9c989f9898ff98feeffff8df9f9ffffffbaffabffffff8afb8dcbf98988ff8fcffdcf88fb9988faaf89",
  "f9g14/eefeeffeffaf88fcafcfffefffffff8df8afafffag13/99faafcff9afffffffdcfcefecfcffecffd",
  "df9c8f9ffffff89fc9dccfeddfcc89988c89faffafbbeeabb9dc899afefbfaaeabfffffffffcefdcff99b8",
  "8cf9ffffffff8f8998ffaa98fdaf9ffffffafdc8dcffccdffd8898fdf8dfffffffffaff8fd98defffeg13/",
  "8ffa8defffab9fdf8fcfdfcf8fd899g114/a9dcf9ffffffc8ccddg12/a8cfc98ffcc9aefefb8dcccdafefe",
  "ffaeefbffffff88cfcdcafdf98fcfcfccdccd99ccd9cffe89cfecf9ffffffcffc8deffccdfffd99cfefc9c",
  "ffc8fffffbbcfec89efefafefeefbffffffcfee8dcfff8defefffcffcddcfecf9g217/9fbf989c8f9fffff",
  "f8dcfddefeffffdc8d999ccd98ff8ddafeafb9dcad9ffefffabeafbffffff89caddcff9db89cfdffdfcdd8",
  "fc8d9g108/88fa89abfafbffffff98cc8dccfccdfcc889ececed8ff889ffffff8dc899afefaffaeaabffff",
  "ff98ca8fcaf98988cf8fccdccd8cc8f99bfbfdabfbffffffffaaffffccfdfdfdd9fdffffff8ff9fdffffff",
  "8dd9fdffffffaafbffffffff89dbfdfafbff9bdfffccddfd8cd9fd88fa9989f8f9ffffff88fcfdccfccdfc",
  "f8f988f8f98ff889aefafb8df8a9afffbfaffbbbffffff99ff8ddff9998fffcfcffccd99f999fffa89ffe8",
  "f9ffffffffeccfffeccfffea89ffedcdfffccdffeabbfffefdffefag15/ea8dfffb89ffef8fffffeffff89",
  "9g216/effeabeffafbffffffefffafffffffffeaabefeeafeffaabfffbbbefeaabefefafefeeefffffffef",
  "eaafffffabefffafffffffefeabb98fa8999c8f9ffffff98cc8ffcedcdffffff99d9999fff8dffffff9df8",
  "89ffefefbaeaabg12/dbf98998cf9fffffff98c8d988fa8fabeafbffffff89ec8dccefcdfcc88988df89cf",
  "f88fbffbbbadf889ffffaffaeafbffffff88ca8dcaf9998acf8fccfecd88d999"]

/-- Packed bitset 43 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask43 : Nat := sunMask% [
  "f9fa89f9d8f9ffffffffdf8dfffccdffd899f9d889fff88bfffabbg13/bfbabfffffff9db8dfbf9f9f9dff",
  "ffdfcedf9d899fefecdcfccfdg12/eeeccdfefccdcecccdfffccdeeeeffcfceedefefefeefeefffffffdec",
  "efffefdfdeeefefcfdcedffffff88fa89cdfcfdffffffa8ec8fdcfccdffeccda8e8898ff889beeabb8de88",
  "9afefafaaeaabffffff98ea8deaf98d88ef8fccfccd89e89988fa89abeafbffffffccccddccefddfce8898",
  "8ef898fff89aeeabb9dc889afefafaaeeafffffff89ca8fcaf98988cf8fccdecd88c899f9fb9ff9c8fffff",
  "ffff9cc8ffceccffcc88ff8c88ffffccffeefbfffeaafffffbfffeaag14/ef9fff9df9ffcddcfffc89g109",
  "/8aff8feg11/88df9dccffcdfcdf8988df89ffffffaeffbb8ddf99afffafbbffbbfffffff9dfbdcaff8d88",
  "df8fecdfcd8fdfb9g108/99fa998bc8f9ffffff88cc9fceecddfcc89988ca99cffcddaeeabb8dc8f9afefb",
  "faafafbffffffaaeabffaf99988cf9fcddcdda8ca99ccfecdcdccfdffffffdfecdfcceccdfccccdfccccdc",
  "ffccfefefffcdccedffffffeeeeeg13/eefdcfcccffffcdcfdccccfd8afb8989f9f9ffffffbbffffddfddd",
  "fcf9c989f9898ff98feeffff8df9f9ffffffbaffabffffff8afb8dcbf98988ff8fcffdcf88fb9988faaf89",
  "f9g14/eefeeffeffaf88fcafcfffefffffff8df8afafffag13/99faafcff9afffffffdcfcefecfcffecffd",
  "df9c8f9ffffff89fc9dccfeddfcc89988c89faffafbbeeabb9dc899afefbfaaeabfffffffffcefdcff99b8",
  "8cf9ffffffff8f8998ffaa98fdaf9ffffffafdc8dcffccdffd8898fdf8dfffffffffaff8fd98defffeg13/",
  "8ffa8defffab9fdf8fcfdfcf8fd899g114/a9dcf9ffffff88ccddg12/a8cfc98ffcc9aefefb8dcccdafefe",
  "ffaeefbffffff88cfcdcafdf98fcfcfccdccd99ccd9cffe89cfecf9ffffffcffc8deffccdfffd99cfefc9c",
  "ffc8fffffbbcfec89efefafefeefbffffffcfee8dcfff8defefffcffcddcfecf9g217/9fbf989c8f9fffff",
  "f89cfddefeffffdc8d999ccd98ff8ddafeafb9dcad9ffefffabeafbffffff89caddcff9db89cfdffdfcdd8",
  "fc8d9g108/88fa89abfafbffffff98cc8dccfccdfcc889ececed8ff889ffffff8dc899afefafbaeaabffff",
  "ff98ca8fcaf98988cf8fccdccd8cc8f99bfbfdabfbffffffffaaffffccfdfdfdd9fdffffff8ff9fdffffff",
  "8dd9fdffffffaafbffffffff89dbfdfafbff9bdfffccddfd8cd9fd88fa9989f8f9ffffff88fcfdccfccdfc",
  "f8f988f8f98ff889aefafb8df8a9afffbfaffbbbffffff99ff8ddff9998fffcfcffccd99f999fffa89ffe8",
  "f9ffffffffeccfffeccfffea89ffedcdfffccdffeabbfffefdffefag15/ea8dfffb89ffef8fffffeffff89",
  "9g216/effeabeffafbffffffefffafffffffffeaabefeeafeffaabfffbbbefeaabefefafefeeefffffffef",
  "eaafffffabefffafffffffefeabb98fa8999c8f9ffffff98cc8ffcedcdffffff99d9999fff8dffffff9df8",
  "89ffefefbaeaabg12/dbf98998cf9fffffff98c8d988fa8fabeafbffffff89ec8dccefcdfcc88988df898f",
  "f88fbffbbbadf889ffffaffaeafbffffff88ca8dcaf9998acf8fccfecd88d999"]

/-- Packed bitset 44 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask44 : Nat := sunMask% [
  "f9fffff9dffdg16/ddg37/bffbffffffffdffdg14/dfffdfbffbffeg22/eg11/efeeg14/effeffffffffee",
  "g11/eefffffffffefeg123/e8ffffbbg11/efeffedffdfffffffaaefafffffffffefbffdcc8fffffffaaff",
  "bfffffffa9cf8g15/dfdffaeebg217/ebff9g20/dffedffffffeg17/bfffbfffffafbbffbbffffffffdffd",
  "fffffffddfdg11/bg109/dfff9f9ffff9g12/cfffddffffffbfffbg23/bfeg11/bfffbfffffffefefdfdff",
  "dddfffefffeffeffdddg15/dffedffffffffeeg10/effffdcdfdfffffffeg23/cdfffffddfffeeeffdffff",
  "fdffffdg28/afffffffeg21/abffffffefffefffffffbfffefdfffffffffbfeaffafbbg16/eg11/eefeg14",
  "/affeafefffag14/bffag20/efeffffffdfffddg14/cfffdfffffffefeeg14/bfcc9fafffbg25/afeg12/e",
  "ffffffaf9g17/cfffcg11/eg13/bffd9fefffeg13/bfff8g11/eg11/bg116/9dff9g25/bffeg41/cdg13/d",
  "ddddfbefffcfffbg19/effdfdffffffefefeg16/effffffafeffffbg10/edffffffeffffffffdfdfffeg21",
  "9/9ffff9ffdf9g24/bg11/bffffbbg11/bbg10/bg11/b9dffffdfdfdg118/bfbffffbfffffffffeffdg13/",
  "eeg14/bfdfbbbfffbfffffbbffffffffcfffffffffbfcfffffddffffeg115/9f9ffffdg36/afffffaffffd",
  "afffbfbfffbfffffffbfff9dffffffbfffcg11/bfffff9ffffffdg26/eg11/efbg11/bg15/efddg22/bg22",
  "1/affffffbg26/eeag12/bfffffbffffafffffefffffffffeg13/eg10/ebfdbff9f9dddg11/eeffdfdcdff",
  "ffffbfffbg13/bdfcf9ffffeg26/9cfdffffffffbg10/bg18/dffcfffffffaeffafffffffbfffffadff9ff",
  "ffffffeg10/ecffafffffffeeefcfddffdfffffff"]

/-- Packed bitset 45 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask45 : Nat := sunMask% [
  "f9fffff9fffdg16/ddg40/bg11/dg14/dg227/affffbbg11/efefffdg12/efbfffffffffefffffccffffff",
  "ffbaffbffffffffbcg17/dg226/bg23/dg10/eg29/bg24/ddg123/dfff9f9ffff9g24/bfffbg25/eg11/bg",
  "15/dfdffdddfffffffeffeffdddg15/dffedffffffffeeg10/efffffedfdg32/dfffffddffffffffdg10/d",
  "g28/afffffffeg22/bg22/efdg12/affaffbg28/eg20/eg54/dfffdg15/cfffdfffffffefeeg16/eeg34/e",
  "g19/afdg17/dfffcg11/eg16/dg20/bfffcg11/eg128/9dg28/bffeg41/cg14/ddddg11/bg19/eg11/efef",
  "eg16/effffffffeffffbg10/eg294/bg13/bg23/9fffffdfffdg118/bfbffffbfffffffffeg16/eeg19/bg",
  "10/bbffffffffeg254/dg26/eg13/bg27/efddg244/bg103/dfffbf9fddg17/defffffffbfffbg16/eg34/",
  "cg123/"]

/-- Packed bitset 46 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask46 : Nat := sunMask% [
  "f9fffff9g21/dg40/bffffffffdffdg242/affffbbg11/efefffdg11/aefbg15/ddbfffffffbaffbffffff",
  "ffbcg244/bffdg20/dfffdg28/bfffffffbbg15/dfffffffddfdg121/dfff9f9g29/bfffbg51/efdfdffdd",
  "dfffffffeffeffdddg28/eeg10/efffffdffdg31/cffffffddffffffffdfffffdg33/afffffffeg45/efdg",
  "11/eeffag19/eg11/eg17/efffag53/dfffddg14/cg11/efeeg52/eg19/afdg17/dg15/eg16/d9g19/bfff",
  "cg11/eg129/dg28/bffeg41/cg15/ddffffffffefffbg19/eg11/efefeg25/eg15/eg242/dffff9ffdg26/",
  "bg16/bg12/bbg23/bfffffdfdfdg336/dg41/efffffeg11/bfffbfffffffbfffdg11/cg51/eg11/efbg27/",
  "efddg244/bg103/dfff9f9fddg17/dfdffffffbfffbg16/dfdg32/cg123/"]

/-- Packed bitset 47 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask47 : Nat := sunMask% [
  "f9fffff9dg58/bffbg32/bffbg218/cg17/efeffedg30/cdefffffffeeg12/efeg20/eeg223/9g20/dffeg",
  "35/bg26/dffdg11/bg109/dfff9f9ffff9g52/bfeg11/bg15/dfdffdddg114/dg10/dg94/bffeffag53/af",
  "eg51/dfffddg14/cg31/eg35/eg19/afbg17/dfffeg28/d9g35/eg11/bg116/9dg73/dg14/dfddffbfffff",
  "fffbg19/eg41/eg15/eg294/bg13/bg29/dfffdg120/bffffbfffffffffeg36/bbbfffbfffffbbffffffff",
  "eg23/eg230/dg40/bg11/bg15/efddg22/bg221/bg103/dbffbf9dddg11/eeffdfdeg28/dfbg31/9cg123/"]

/-- Packed bitset 48 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask48 : Nat := sunMask% [
  "f9ffffffdg58/bffbffffffffdffdg20/bffbg218/cg17/efefffdg30/cdfffffffffeg12/eg22/eeeg222",
  "/9g23/edg24/bfffbfffffbffffffbg11/dg10/dg11/bg109/dfffdf9g17/cffffdffffffbg53/efffdfdf",
  "fdddfffeg110/dfffffdg33/bfffffffeg21/efffffffefffefffffffbfffefdfffffffffbfefffag49/af",
  "ffafeg21/eg29/dfffddg14/dg29/bfffbfffffbg25/ag14/effffffafbg17/cfffeg25/bffd9feg33/eg1",
  "1/bg116/ddg28/bg44/cg15/ddfffbefffffffbg19/eg41/eg15/efffffffeg14/eg219/dffffbffdg26/b",
  "g16/bg36/bbfffffdfdfdg120/bg14/effdg29/bfdfbfbfffbfffffbfffffffffcfffffffffbfefffffddf",
  "fffeg115/9f9g47/affffdafffffffffbfffffffbfffddffffffbg15/bfffffbg47/bg11/bg15/efddg22/",
  "bg221/ag48/bfffffbffffbfffffefffffffffeg13/eg11/bfdbff9ffdddg11/eeffdfdedffffffbfffbg1",
  "3/bffdf9g31/9cfdg19/bg18/dffefffffffbg17/afff9g20/cffefffffffeeefcg13/"]

/-- Packed bitset 49 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask49 : Nat := sunMask% [
  "fbfafbfbfeg12/efffffeffffffffbfebbfffbfbfffag15/bffebg10/affffffbg13/bfabbfeffffefeg15",
  "/effeffffffffeeeeg14/eg11/eeg11/eefffffffffefeg18/aabfffeg11/ebffffeefffffffffeabbfffb",
  "fbffeabg27/eg23/eabbfbfbbfbbfbg26/bbffbbbffffbfffffffffbfbffffffbbg10/bbffbffbfbbbbbg1",
  "0/bbfbbbg216/efffffeg11/afffbfefffefffffffafffbbffffffafffbbafffbbffffffbffffbg16/bfeg",
  "11/bfffbbg109/bfabfbbg10/abfeffeffeffffffffafeabbefffffafeebbg12/bbfffbffffffebefbffbf",
  "bbbefefffffffffafeabffefeeffffeg15/effeffffffffeeg11/eg16/effeg20/eeg10/eeefffbfbbbeg1",
  "1/bg17/bbfbbfefffffefffffeg12/effefffffffaaffafffffffbag10/aefbbbeffaffaffbg14/effefff",
  "fffffaffeg14/affbg29/bg14/effeffefffffffeaffffffffaffebfeg13/eabfaffbffffeabg13/ag13/e",
  "ffffffbbfafeg12/abffffbafaffbffffffffbfffbfefffeg22/bffaffbag19/afffbfffffbbbg11/affbb",
  "g128/afeg15/aeffbfffffffefffbffffeffffffffafffbg13/bfffbffeg10/beefbeffeafefeeg14/effe",
  "efffffffefefffefffffffffbg13/eg15/bfffffbfeg11/efeeg219/bfbffbffbffffffffbg17/bbffffbf",
  "fbffbffbffbffbffffffffbbg11/bfffffffbffbbg10/bffbg110/eafabfaffaffffffffbafeffeeffefff",
  "ffffeeeefffffbffffffffaffbbffffffffaffafffffffbaefafffffffaaeg10/eeeg114/bfag11/ag17/a",
  "fffffafffffafffffag11/afffbfffffffbfffafffffffbg11/bfffbg328/eaffffbg28/eefffffbfbfffb",
  "fbffffebg10/eg17/bbg15/abbfafaabbbeaffffffffbafeaffeffefffffffbbfbbbg12/bffbebg30/baef",
  "ffffffffbbfbfbeaffafabeg15/eeffefffffffaaffbfefffffbfffffafffbffffffffag11/affaffbffbf",
  "aaeg10/bffbf"]

/-- Packed bitset 50 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask50 : Nat := sunMask% [
  "fbfffffbg29/bg44/bg26/eg36/eeg27/eg11/eeg11/eg124/bg77/bffbffbffbg271/bg11/bffffbbg11/",
  "bg153/bg19/eg11/afeeffffffffbfffbbg24/efefbfffffbbefeg16/effeffffeg28/eg11/eg16/eg23/e",
  "g20/bg43/eg29/efffeg25/eg23/eg11/eg17/eg61/eeg14/eg13/eeg10/eebg13/bg23/afeg19/ag19/eg",
  "29/afffag19/afffbfffffbg148/eg15/beg14/bg31/bfffbg18/efffafffeeg14/eg11/efeg27/eg23/eg",
  "450/affbffffefffffffffefeg15/efeg14/bfffbffffffffaffbffffffffag11/bg178/ag11/bfffbffff",
  "fffbfffbfffffffbg345/ag33/eeg13/bg16/eg17/bg23/bfffeeg26/bg55/eg23/eg27/aeg10/bfffffag",
  "12/eg11/effefffffffaeeg15/"]

/-- Packed bitset 51 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask51 : Nat := sunMask% [
  "fbfffffbg29/bg32/eg11/ag33/eg15/eg41/eg13/efffffffffeg20/bfbfffeg70/eg30/bbffffbg47/bg",
  "20/bfffbg460/abg19/eg11/bffbg26/bffffbffffffefefbffffbbbeg20/efffffeg81/eg19/bbbg33/bg",
  "30/eg11/eg245/ag17/bfeg29/affbeg19/afffffffffbbbg144/afeg15/bg20/effffffffafffbg13/bff",
  "fbg22/bfffeeg14/eg41/eg15/bfffffbfeg450/bfabffffafffffffffafeg32/bffbfffffffffaffbffff",
  "ffffag11/eg178/ag11/bfffbfffffffbfffafffffffbg345/affffbg60/eg17/bg22/aabffeag26/bffbg",
  "50/bg17/ebffeffbeg15/eg11/bbg16/ag24/affefffffffaag16/"]

/-- Packed bitset 52 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask52 : Nat := sunMask% [
  "fbg35/bffbg41/bg172/bfbfffffbffeag28/eg23/eafbg324/eg27/eg19/afffbbbfffbbg11/bg18/eg11",
  "/bffffbg112/bfbg17/eg11/bffbbfffffffbfffbbg24/efefbfffffffeg11/bffag150/bg29/efffffffe",
  "fffeg19/efffbbeffffffffbg44/affbg44/efffffeffffffffbg35/bfffffabg13/ag23/ag14/affffffa",
  "fbg17/efffeg25/affbag43/affbg147/bg66/eeffffffbg19/eg41/eg23/eg450/affbfbffbfffffffffe",
  "feg23/bffffffffbffbbffffffffaffbffffffffaefbffffffffag11/eeeg114/bfbg47/ag11/bfffbffff",
  "fffbfffbfffffffbg11/bfffbg329/ag42/bfffffbfffffbg10/eg35/bbfbffaffffbg11/eefffffefffff",
  "ffbbfbbbg12/bffbfbg31/bg10/bbfbfbffffffbg17/efffefffffffbfffbfffffffbfffffafffbg20/eff",
  "afffffffeeg14/bf"]

/-- Packed bitset 53 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask53 : Nat := sunMask% [
  "fbfbfbg31/bfffbg29/bg33/bfbffffffeg17/effeg38/eg13/efffffffffeg20/afbfffeg17/eg11/bfbg",
  "38/eg24/bg326/efffffeg29/bfffbbg16/bbg30/eg11/bffffbg111/bg20/eg11/bffbbg37/efefbfffff",
  "ffeg15/bg110/bfffbg31/bffbg29/eg11/effffffffbg14/bbg225/bg12/bfeg29/effbg47/bg131/eg15",
  "/bg20/eg44/bg10/efeg15/efffeg61/eg450/afaffbffafffffffffafefffeg28/bffbfffffffffeg11/a",
  "g11/ag130/ag29/bg17/ag11/afffbfffffffbfffbfffffffbg11/bfffbg334/bg48/eg47/bbfafbfbfbea",
  "fffffffffafefffeffefffffffbbfbbbg12/bffbfbg43/bfbfbg108/"]

/-- Packed bitset 54 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask54 : Nat := sunMask% [
  "ffffffffdg58/bfbbffffffffdg23/bffbg127/effffffffdfdffffffbffffbffffffbfefffffffffefeg1",
  "5/dffffdffffffafffffdffdff8fedfdg18/eefeffecg30/cdefffffffeefeffffffffefefeg20/cccg236",
  "/efffffedffedg24/bfff99ffffbffffffbfffffffdg10/edffcfffffffbfffbdg114/bffffbffffffeffe",
  "ffeg11/bffbfbg20/efbfeg11/bg11/effffffffeffbg124/dg28/bbffffffefffffbffffdg10/efffffff",
  "cfffedg18/efffbg10/bg15/effeg25/afffag19/bfffeg17/efeg12/dfdg14/ddfffdg37/efeg21/eg11/",
  "cfeddffffffbffbfbg12/effdedg24/bffd9feg41/affc9dg114/b9dg27/bbg22/afeg15/cfffcfffffffb",
  "fdfffdddddf9fefdg10/dg14/eg35/efefffeffeffffffffcfefcfffffffefeffffffcg230/b9d9g26/bff",
  "ffbffffffbffffbfffff9g18/bg18/dfdfdbfddfdg114/bffbfbfffffffffeefffffeg25/afdfbbafefbff",
  "fffabffffff9fffefffffffbfeffffffeff8fccfffffffffbfbg15/dfdg26/bg24/9dfffffffffbfdffffd",
  "dfffbddfffffffff9bfff9g24/bbg11/efffbafffbbafffffaffffbffffff9fffddffffffag11/9bff9dff",
  "fffffffdfdfffffffffefffffdg23/bg12/bg15/efddg22/bg235/efffeg17/bg19/efeffffffeefffffff",
  "efefffffffffefffefffffffffefbffffffffdd9fffffffffefeeffcfdedffffffbffbbbg12/bffdf9ffef",
  "ffbbfbbbg30/dcccfdffffffbg17/ccffefffffffbg11/bfffffafff8g20/ecfefffffffeefffffeffeffd",
  "df9f"]

/-- Packed bitset 55 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask55 : Nat := sunMask% [
  "ffffffffdg58/bffbg32/bffbg236/efeffedg31/defffffffeeg10/efffeg20/cg245/dg38/bg26/dffdg",
  "11/bg115/bffffbfffffffffeffeg39/bfeg11/bg148/dg66/efffeg23/bg59/ag23/eg49/ddg41/eg23/e",
  "g14/dfffffffbg17/effdedg27/d9g46/d9g116/9dg73/dg14/dfddfffffdg25/eg41/eg11/dfffeg16/dg",
  "230/bg41/bffffbg24/bg143/bffffbfffffffffeg34/dfffbfffbfffffbbg32/cdg170/ag17/9fffdg23/",
  "9g12/dg52/bg15/efddg22/bg332/ddg13/effdffedg29/9ffffffbbffbbg31/ddfffffffffbg17/efffeg",
  "19/bfffffffffag20/effeffffffffeg16/"]

/-- Packed bitset 56 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask56 : Nat := sunMask% [
  "g70/bg32/bffbg157/bg41/ag36/efeffeg41/eeg10/efffeg20/eg291/bg18/efffeg11/bg120/bffffff",
  "fffeffeg41/eg23/eg195/efffffffefffeg23/bg29/eg53/eg139/bffffbg12/eg273/eg49/eg41/eg23/",
  "eg470/eg48/bbg150/bg59/ag11/bg11/bg15/bg107/bg311/eg11/bg22/eefffffeg85/bg17/efffeg19/",
  "bg33/efffffffeeg14/bf"]

/-- Packed bitset 57 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask57 : Nat := sunMask% [
  "ffffffffdg61/bg172/dg20/bg29/dg17/dffdg27/efeffedg52/efffeg20/cfeg243/dg38/bg26/dffcg4",
  "15/efffeg103/bfffeg49/ddg41/eg23/eg14/dg25/effdg77/cg116/bfdg51/bg17/efffcg16/ddg31/eg",
  "41/effeffffffffcfffcg16/cg230/bg41/bg189/efffffeg35/bfffffabffffff9fffeg21/ddg27/dfdg6",
  "9/dfffffddfffffffffbffffbg37/efffbffffffbg10/bffffff9fffddg22/dg12/dg70/ddg262/eg46/ef",
  "fffffffeg51/effdffeg37/bbffbg32/cdg27/efffeg62/eg16/"]

/-- Packed bitset 58 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask58 : Nat := sunMask% [
  "g70/bg163/eg29/bg41/eg11/eg347/eg71/efffeg139/effeffeg41/eg11/bg11/eg203/efffeg19/eg33",
  "/eg49/bfffeg19/eg72/eg23/eg40/eg77/eg245/eg41/eg23/eg471/efffffeg41/abffffffbfffeg182/",
  "eg16/effffbg18/eg38/eg29/bg290/efffeg55/eg11/efffeg34/eeffeffeg37/bbffbbg31/eg28/eeffe",
  "g53/efffffffeeg16/"]

/-- Packed bitset 59 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask59 : Nat := sunMask% [
  "g37/bfbbffffbfffffbfbg16/bbg19/bg13/bfbg126/effefffffeffffffffbffbfbfffafbbffaffbffbfb",
  "ffffffaffffbg18/ag11/affbfbg115/bfbg11/eeffefefffffaeffffbfffffefffeffbffffbbg11/eg20/",
  "bffbg10/bbg127/efffffefffffffffbbbffffbffffffafffbfffffbbg11/bg18/efffefffffffaffffbg1",
  "17/bffffffffeefeffeefffffffabbbffbbfffffffaefabbbffbfbffffffeg11/aeg10/aeffbfffffffaef",
  "ffbg145/bffbbg28/efffffffefffeffffffffbg10/ebffbbfffffffffbg18/eg25/bfffbg23/eg19/eg12",
  "/bg26/bbfbffbffffffbbfffbfbfffbbffffffbaffbg20/eg11/affbbfffffffffbffffffffefffffeffff",
  "ffffbbbg15/bfffffbbg35/bfffffffeffbfbg126/effeg15/bfffffffeg44/eg35/efffffefffeg61/eg2",
  "40/bfbg23/bfffbfffffffbg11/bg33/bg13/bg131/eeffffeeg25/bffbbbfffffffbffabffffffbbffeff",
  "ffffffbffag127/bbg28/bbg11/effffbfffbbffffffaffffbffffffbg11/afffefffffffbbffbbg21/eff",
  "fffefffffefbg15/bbg52/bbbg225/bffffffffefffeg10/abbfffffffffafbfffbfbffffbbg18/eg11/ef",
  "ffag11/bbfffffffbfbfffffffffefeeffeffefffffffbbfbbbg12/bffbfbffffffbbffbbg19/eg10/bafb",
  "fbffffffbffbg14/eeffefffffabbfffbbfffbffbffbbbbffbbbg22/efffffffaeffaffffffffefbbb"]

/-- Packed bitset 60 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask60 : Nat := sunMask% [
  "g37/bffbffffbfffffbfbg16/bbg33/bfbg126/effeg14/bffbffffffffbffag38/ag11/bffbg344/effff",
  "feg23/ag22/bg18/eg11/bffffbg126/effeffefffffffffbbbffbffffffffbffffbg12/eg23/eg11/bfff",
  "fbg145/bffbg29/efffffffefffeg20/bffbbg28/eg53/eg157/eg10/bg15/bg53/bg147/bg94/eg65/eg2",
  "78/bg45/bg13/bg131/eefffffeg41/efffffffbg12/bg160/bg29/ag11/bg11/bg11/bfffbg343/eg15/b",
  "bg11/bfffffbg24/eg11/eg15/bbg19/efeeffeffefffffffbbfbbbg90/eeffefffffafbg11/bg33/effff",
  "fffeeg14/bf"]

/-- Packed bitset 61 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask61 : Nat := sunMask% [
  "g37/bfffffffbg25/bg33/bfbg135/effffffffbffbfffffbffbffaffbffbffffffffag23/ag11/bffbg13",
  "2/effeg26/bg17/eg20/bg160/bffffbffffffefffbfffffbbg30/eg11/bffffbg127/efeffeefffffffef",
  "fbffbbfffffffaefebbg24/eeg10/eeg161/bffbg29/eg20/bg11/bfffbg240/eg26/bfffffbg47/bg131/",
  "eg15/bg52/eg41/efffeg61/eg270/bfffffffbg11/bg33/bg13/bg132/efffffeg41/effffffffbffefff",
  "fffffbg160/bg12/effffbg11/ag11/bg11/ag374/eg11/bfffffbfbg53/bg19/efefffeffefffffffbbfb",
  "bbg12/bffbfbg43/bfbfbg108/"]

/-- Packed bitset 62 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask62 : Nat := sunMask% [
  "g53/bg16/bg163/effeg26/bffag14/ag23/ag146/eeffeg19/efffeg41/bffbg139/eg29/ag22/bg18/ef",
  "ffeg139/effeffeg23/bg17/eg11/bg11/eg203/efffeg53/eg53/eg92/eg23/eg40/eg26/bg182/effeg2",
  "3/eg86/efffeg61/eg278/bg45/bg146/efffffeg41/efffffffbfffeffffffffbg173/eg16/eg23/eg38/",
  "eg29/bg290/efffeg55/eg11/efffeg145/eeffeg16/bg36/efffffffeeffag13/"]

/-- Packed bitset 63 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask63 : Nat := sunMask% [
  "g91/bg142/effefffffeffffffffbg11/bffaffbffbffffffffag23/ag146/eeffefeg11/bfffffeg11/bg",
  "33/bffbg139/eg17/bg11/eg41/efffeg139/effeffeg11/bffbffffffffaffag14/eg23/efffbg158/bff",
  "bg307/eg26/bfffffbg176/effeg15/bg52/eg35/efffffefffeg61/eg278/bg11/bg33/bg146/efffffeg",
  "50/bg11/bg173/effffffffbfffffffeg23/eg363/eg35/bg35/ag229/"]

/-- Packed bitset 64 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask64 : Nat := sunMask% [
  "f373f3bf7b3fbbfbfbf37bb3b37333ff733fbb733bbf733g19/b7fbf3fbffbbbbfbbfffffffbbffbbf373b",
  "7bf77ff6f62f76f6a2fffeaefffffff6f6227ffe22fff733fff6267ffffffff7f27ffffff6f7e27ffffffe",
  "feeaf6f62676ffff77f73bfef66ffe262f3666a6fbaeaeb7262f3326a63f3737fb3737b3f6263ffffff22f",
  "363ffffffaafaebfaffebaaeaff2a6a6322ff63737377af666f7373f3337b3ffbfffb7373b33f7333f3f33",
  "f33733b3f7333fffffff7f37bg18/bbfbbb3373f333fff33f73f7bbf73ffbffffa2ff2fbaefef726f67226",
  "f27ffffff337f3f3f6f27ffffff227f67ffffff6f7fe7faffafeeefeff26fe723ff273b7f37a37f2g109/6",
  "ff2f36ffe6fbfffebfffaab3ff223fff33f3ff33b3ff223ffffff7ff323g16/effffaabfff2636fff673ff",
  "737bff6g110/7373ff326a2fbeeaeb72622b2a622bf2622f37733fff733bffffff2af32bffffff277a2bfa",
  "ffabaaeaab62626b22ff2b33733fab762feaeafb226a2fbaeaeb766223226f2bf26f2f337f7b3f622bffff",
  "ff337373ffffff62fa23faffabaafbab22626322ff23337b37a3662ff363fbf36b2fffefeff3632bf36f3b",
  "f3f32ffb733fff676ffffffff3732ffffffff37b2bfbffabfbebfbf363fbfbfffbf3737ff37f2g217/6a63",
  "f7ffffffbaebff7273332a6f33f2633g19/237373ffffff227f33faffbbafebfb666373f2ff33337337a36",
  "7ff6f62f33b7f7fbeeaeb76626322f263faeaff337b7f3f6263ffffff62736fffffffff7bf3faffebaafae",
  "b2f626f22ff63fffffff3e66ff26af7f26aaffffafff27627f27f27fffffff3733fff6227fffffffa7327f",
  "ffffff27a2ffbffbffffffff26267f6ff27f3ff37fbefaf6266ffa26e2fbbffff7266ff62662ff2f62f777",
  "77f3f663fffffffeeg10/a27e2fffffffaeefaf226e6f22ff2ff3f73fe3662f62f6ff22faafffffff72f2a",
  "f22f3aff3ffbfbbfbbfbfffag19/66faaffaffafffffff3bf3ffffffff37f3bff3f6afff62fbff6a2fffea",
  "ebff7bffff773bff733ffff33bff6a2bfffffffff33bffffffff7a2bffffabffffffff626fffff2bffffbf",
  "ff6e2g109/eafeffe67effffffff7276f7fffffff276ff3377ff7f76f7ffffffaag10/627ef7ffffffaafe",
  "ff3276f7e6fff73377f7affeff6262ff226a6fbaeaff7262af2262fff2622f33733f3f62ffffffff2273ff",
  "ffffff667f2ffaffeffaeeef66666ff2ff3ff3733ff7666g109/eaeaff226a2fffffff7262633b73bbf262",
  "2f33733f3f6223ffffff267323ffffff26fa23faffabafeaab3262f322ff23337337a3662g109/6262f36f",
  "6efffaeafb766a73666373f2727ffbfffb7f6273ffffff727f73ffffff627a73fffffbeaeafbf2627362ff",
  "737f737ff3e67feaeafb22fa2ffeeeef7a622f226f27f3f22f337f3b3f6223ffffff62732bffffff227a23",
  "ffffafafeafb226667a2ff23337b3fa3666ffbeafffbebafffeeeffbeaabfbfbabfbeaafffffffffeaabff",
  "fffffbffaffffffffbfaabfbffabfbfbbbfbeaebfbffafffffffffefaf6662f3266a2fffffff76622f6666",
  "67f67f2f3f773bg12/26f323g16/bbaeeaab26627326ff63ffffffe7662g109/"]

/-- Packed bitset 65 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask65 : Nat := sunMask% [
  "f373f3bf7b3fbbfbfbf37bb3b37333ff733fbb733bbf733g19/b7fbf3fbffbbbbfbbfffffffbbffbbf373b",
  "7bf77ff6f62f76f6a2fffeaefffffff6f6227ffe22f7f733f7f6267ffffffff7f27ffffff6f7e27ffffffe",
  "feeaf6f62676ffff77f73bfef66ff6262f3666a6fbaeaeb7262f3326a63f3737f33737b3f6263ffffff22f",
  "363ffffffaafaebfaffebaaeaff2a6a6322ff63737377af666f7373f3337b3ffbfffb7373b33f7333f3f33",
  "f33733b3f7333fffffff7f37bg18/bbfbbb3373f333fff33f73f7bbf73ffbffff22ff2fbaefef726f67226",
  "f27ffffff337f3f3f6f27ffffff227f67ffffff6f7fe7faffafeeefeff26fe723ff273b7f37a37f2g109/6",
  "ff2f36ffe6fbfffebfffaab3ff223fff33f3ff33b3ff223ffffff7ff323g16/effffaabfff2636fff673ff",
  "737bff6g110/7373ff326a2fbeeaeb72622b2a622bf2622f37733f7f733bffffff2af32bffffff277a2bfa",
  "ffabaaeaab62626b22ff2b33733fab762feaeafb226a2fbaeaeb766223226f2bf26f2f337f7b3f622bffff",
  "ff337373ffffff62fa23faffabaafbab22626322ff23337b37a3662ff363fbf36b2fffefeff3632bf36f3b",
  "f3f32ffb733fff676ffffffff3732ffffffff37b2bfbffabfbebfbf363fbfbfffbf3737ff37f2g217/6a63",
  "f7ffffffbaebff7273332a6f33f2633g19/237373ffffff227f33faffbbafebfb666373f2ff33337337a36",
  "7ff6f62f33b7f7fbeeaeb76626322f263faeaff337b7f3f6263ffffff62736fffffffff7bf3faffebaafae",
  "b2f626f22ff63fffffff3e66ff26af7f26aaffffafff27627f27f27fffffff3733fff6227fffffffa7327f",
  "ffffff27a2ffbffbffffffff26267f6ff27f3ff37fbefaf6266ff226e2fbbffff7266ff62662ff2f62f777",
  "77f3f663fffffffeeg10/227e2fffffffaeefaf226e6f22ff2ff3f73fe3662f62f6ff22faafffffff72f2a",
  "f22f3aff3ffbfbbfbbfbfffag19/66faaffaffafffffff3bf3ffffffff37f3bff3f6afff62fbff6a2fffea",
  "ebff7bffff773bff733ffff33bff6a2bfffffffff33bffffffff7a2bffffabffffffff626fffff2bffffbf",
  "ff6e2g109/eafeff667effffffff7276f7fffffff276ff3377ff7f76f7ffffffaag10/627ef7ffffffaafe",
  "ff3276f766fff73377f7affeff6262ff226a6fbaeaff7262af2262fff2622f33733f3f62ffffffff2273ff",
  "ffffff667f2ffaffeffaeeef66666ff2ff3ff3733ff7666g109/eaeaff226a2fffffff7262633b73bbf262",
  "2f33733f3f6223ffffff267323ffffff26fa23faffabafeaab3262f322ff23337337a3662g109/6262f36f",
  "6efffaeafb766a73666373f2727ffbfffb7f6273ffffff727f73ffffff627a73fffffbeaeafbf2627362ff",
  "737f737ff3e67feaeafb22fa2ffeeeef7a622f226f27f3f22f337f3b3f6223ffffff62732bffffff227a23",
  "ffffafafeafb226667a2ff23337b3fa3666ffbeafffbebafffeeeffbeaabfbfbabfbeaafffffffffeaabff",
  "fffffbffaffffffffbfaabfbffabfbfbbbfbeaebfbffafffffffffefaf6662f3266a2fffffff76622f6666",
  "67f67f2f3f773bg12/26f323g16/bbaeeaab26627326ff63ffffffe7662g109/"]

/-- Packed bitset 66 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask66 : Nat := sunMask% [
  "fbfffbbg12/bffffbbfbfbfffffffbfbg26/bffffbffffffbbg11/bfffbg12/effbffefeafffffafffffff",
  "fefebefffeeffffffbg17/bg11/afffffffefefbfefeaeg15/efffeeffffeffaeffaebebfffffffaeaebfb",
  "fffffbfbg14/eafbffffffffebffebffffffeeeffffafaebfbfffbffffffefeeeffffbffbffbbffffffbff",
  "ffffbffffbffffffbfffbg37/bfffbfbffbfbbffffbg13/bfffffbfffffaefeffaefeffaefeffffffffbff",
  "bg14/affeg20/eeffffeefeffbg14/eg328/bffffeaaffffaebffffffffeaebffeefffffbbg16/beg12/bg",
  "14/eaebg18/eefeffeffeefffffffffeeffeeefeffeeg33/eeffefffffffeeffffeeeeefeeg10/efeeeffb",
  "fbfbfbfbafffffeffffffffbfffbfbfffffbfbbg29/effffffffbfffffbfbfbfbg14/eg229/bfefffffffb",
  "fafeffbg24/affbg20/afefffefebfbfffffbffffffefeffffffafbfbfffffffaebfffffffffaebfafefff",
  "bg17/afbeg12/bfffffffafffffffaeffafffbfffffffffeeffafefffffeaffffefffafeag14/bffbg14/e",
  "ffeffffffffaffeg14/afeeffeg12/efeffbffffefeeeffbfffffbffffeefeeffbg23/eg10/aaffaffffff",
  "fbfffbfbaeeefaeg17/afefffbfafffffffffafefffafbfffffffffbfbg45/bfbg17/eg327/affffffffef",
  "fafffffafffffafffffag23/ag11/effaffffffffaffeffeffeffeg125/afaffabfaeffffffffafeefbbfb",
  "fbfffeffbbffbg13/aefbffffffffaeffabffffffafffafbffbfbaafffbg121/efeffeffefffefefffefef",
  "feefffffefeg21/eg10/eg11/eefffffefeffeeg13/effeafffbabffaffefffffaffefaaffeffbffffbbff",
  "bg25/afffafffffffafffffefffefaafffbffffffefffeffffefffffbafffeeffffefbffffbfbffeeg48/b",
  "fffeaeg15/efefeefafbafeaaffffffffeeebfeeeeefffffffbfffbg13/aefbag25/eeeeffaefffbg120/"]

/-- Packed bitset 67 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask67 : Nat := sunMask% [
  "fffffbg31/bg33/bfffffffbg11/bg16/efffffeg17/eg45/ag11/bg34/aeg14/efefffffffffbg29/bffe",
  "bfffffffeeg10/bg12/eeeffffbfffffbg80/bg452/bffffeeg61/bg39/efffffeeg10/eg45/effeg40/bf",
  "bffffeg26/bg32/effffffffbg11/bg14/eg239/bfeg29/affbg20/afeg21/efeg121/affffffffafebg14",
  "/bg20/effffffffag23/eg12/efefffffffffeeeg16/eg42/bg11/bg476/ag47/effaffffffffeffefffff",
  "fffeg127/affeffaeffffffffefeg32/affbffffffffag11/afffefffffffbg233/effffbebffbffffffff",
  "affffeeg11/bg28/afffbg19/aag19/effffffag71/bg23/effffafbffeaag14/efeg63/eg124/"]

/-- Packed bitset 68 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask68 : Nat := sunMask% [
  "ffffffbg20/bfbg36/bffffbffffffbg16/bg12/efffffeg17/eg45/eg47/effeefeffffffffafbfbfffff",
  "ffbg29/bffebg19/bfffbffffffffefeffffbffbfffbffffffbg11/bg48/bg11/bg30/eeffffefffffeg53",
  "/eg466/eg59/efffeg31/efffeffffbfbfbffag14/bfffbfffffffbg41/bg11/bg246/efffffffffeffffb",
  "g27/bg44/efeffffffbfbfffffffffbebfffffffffbfbfffffffbg41/eg11/afffbg22/affffffffaffag1",
  "4/bg29/affeg35/eg11/effbg53/bffbg44/bg11/bfffffbg11/bg413/ag47/effeffffffffeffefffffff",
  "feg127/bffafffeffffffffeffefbffbg26/bffbffffffffag11/afffefffffffeg238/bfffffffefffffa",
  "ffffbag40/bfffbfffffffbg11/bafffbg22/afffeg12/bfbg52/bg23/effffbfbffffeg14/eg69/bg120/"]

/-- Packed bitset 69 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask69 : Nat := sunMask% [
  "fbg35/bfbg31/bfffffffbg11/bg22/efeeg14/efeg53/efffffeeg29/eg15/efeeffffffffbg29/bffebg",
  "16/effbg125/bfffffbg12/efeffeefeg56/eeffffbg343/bffffeag16/eeg11/bg31/bg15/eg129/bfffb",
  "g31/bffbg50/bg254/bfeg32/bg26/eg134/eg15/bfeg15/bg20/eg28/eg26/efeg15/efffeg41/bg11/bf",
  "ffefefeg450/ag17/afffffeg41/effeffffffffaffeffeffeffeg125/efaffaffafffffffffefeg14/bg1",
  "7/affbffffffffag11/bg11/ag344/eg18/bg63/efeg19/effafbafeefffffffffeeeffeeeeefffffffbff",
  "fbg13/affbg26/efeeg128/"]

/-- Packed bitset 70 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask70 : Nat := sunMask% [
  "g114/eg17/efffeg41/eg38/effffffffeffeefeffffffffefeeffffffffbg29/bffebg13/efafffbg131/",
  "bfffffaefeffeefeg17/bg39/effffeeffffbg355/afbffffffffeeffffeg38/bg14/eafbg136/eg26/bg4",
  "1/bg11/bg256/eg62/bfbg21/efffbfffffffaeg16/eg45/afffffffafffag17/effffffffaffffffffafe",
  "ag14/bffbg44/afeg48/eg38/bffbg11/bffbefeg22/efffbg11/afeg63/bg347/effffffffeffffffffag",
  "47/effeffffffffeffeffeffeffeg125/efeffafffeffffffffefeeg10/eg20/bffbffffffffafffebffff",
  "ffafffefbffbfbag234/eg11/efffffaffeffeffeffffffffbffbg25/bfffag17/efbbg26/afffefffffeg",
  "11/eg49/bfffefeg22/effefffaffffffffeeeffeeeeeg11/bg16/bbg25/eeeeffeg125/"]

/-- Packed bitset 71 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask71 : Nat := sunMask% [
  "ffffffbg12/bfbfffbfbfbfffffffbg28/bffffbffffffbbg11/bfffbg12/6f7ff76g31/7f7g25/7fff7ff",
  "fffffefffefefffefffffff7f7g10/66ffff7ff6g14/effeffffffff37f7g26/effefffffeffbfffffffbf",
  "ffbff7bf7777fffffff7ff7f7bfffbffffffb7f77f3fffbfbffffff7f7fbg37/bfffffbffbfb3ffff7fff7",
  "f7g12/ebff6ffffffffeffeffbg10/7f7fbg27/7ff7ffffafeeefefffffef7fff77g444/eeffff2bffffff",
  "ffeb7ff323aaffabffffff7bff7g13/bffbffffffff6aff23ffffffaaffefaffbebg10/77g13/3ffeg10/b",
  "fffbffbbfffffffb77g28/7fbfffffaffbeffffffbfffbffffff77g224/6f6ff7g18/efffbg39/7f3g13/e",
  "ffffbffffff7f7777fffffffff7f7ffff7ffffffffef363fbfbfbfffffff3ff7g32/affeg10/bfffafffbg",
  "13/6ffffffffaffffffffef76fffffbffffffff3ff3g26/eff2ffbffbg11/efffffbg14/77ffff7fffffbg",
  "14/ag38/bffbfffffffffefafffffeffeffbff7g10/eeffffabffaffffffffafbafbbfbfffffffffbg28/e",
  "fffaffbffafffffffbffbg22/7fffffff6fffffebg11/bg38/7f7bffffeg11/eg236/67fffffff6ffaffff",
  "fa7g46/e7f6ffaffeffeffefffffeffeff3g122/eefffffffeffffffffeefe7fffbfbfffffff7g19/bg13/",
  "3feffefffefeffffffbfefff3fff7f7g115/667ff6ffffffeeffffefffffeg41/eg10/eeg10/6efff77f77",
  "fffffffffeg11/effff7aff6fbaffafffffff7fff3g25/3bffafffffffbg11/bbff3b77ff7fffffffffeff",
  "fffffafffefffffeffffffbabg41/bffffafffffbffffbefffffbg13/76f7f7e7ff6fffffff7e63fffeffe",
  "fffffff7f773g16/bbg17/bfffffffefffff6fff73g120/"]

/-- Packed bitset 72 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask72 : Nat := sunMask% [
  "g108/6fffff6g31/7g27/7fff7g11/eg26/6fffff7ff6g14/effeg65/7bf7777fffffff7ff7f7bfffbffff",
  "ffbff7ff7fffbfbg60/3ffffffff7f7g12/efff7g11/eg13/7f7g29/7fffffffffeeg10/7fff77g444/eef",
  "fffag14/7e7afffebffffff7g17/bffbffffffffeffff3ffffffaeffeg32/bffeg14/bffbbfffffffbg32/",
  "bffffffffbg249/7g18/efffbg41/3g28/7f7fffffffff7f7ffff7g14/bfbfbfffffff3g57/bg13/7fffff",
  "fffag10/76fffffbffffffff7g29/eff3g23/bg14/7fffff7fffffbg14/ag65/bff7g16/bbffaffffffffb",
  "ffaffbg11/bg86/ebg11/bg38/7f7bg253/7g11/bfffffbg47/eff7ffffffffeffeg11/3g338/6f7ff7fff",
  "ffffeg10/eg52/eeg10/efffff7f77g126/eg98/6f7f7f7ff6fffffffff77fffeffefffffffff77g55/3g1",
  "20/"]

/-- Packed bitset 73 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask73 : Nat := sunMask% [
  "g108/6f7fff6g31/7f7g29/7g11/eg13/7g12/66ffff7ff6g14/effeg38/eg11/bg14/7ff7777fffffff7f",
  "f7f7bfffbffffffbff77fbfffbfbffffff7f7fbg54/7fff7f7g12/eg18/bg10/7g42/eg10/7ffff7g444/e",
  "effffag10/bfff3f3ffffebffffff7g17/bffbffffffffeffff3ffffffaeffeg18/7g16/eg10/bfffbffbb",
  "fffffffbg32/bffffffffbeg243/6ffff7g18/efffbg41/3g25/7ff777g11/7ffff7g10/bfbfbfbfbfffff",
  "ff3ff7g54/bg13/7ffffffffag10/7ffffffbffffffff7ff3g26/eff3g23/bg15/7ffff7fffffbg14/ag51",
  "/eg13/bff7g10/efffffafffag10/bfffbg84/7g13/eg12/bg38/7f7bg469/eefffffffefffffffffeffff",
  "ffbfbg27/bg13/bffffffffefeg147/eg63/eg11/6fffff7f7g127/eg98/6f7f7f7ffeg10/bfffeffeg10/",
  "7bg54/3g120/"]

/-- Packed bitset 74 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask74 : Nat := sunMask% [
  "g113/76g59/7fff7fffffffefffefefffeg20/6fffff7ff7g14/eg11/37g48/bfffbff7ff7777g125/6fff",
  "fffffeffeg15/7fbg27/7fffffffefffefffffffefffff7g451/3g14/7f3g12/7g17/bffbg13/bffffffbf",
  "ffffbffbfbg28/eg26/bg32/bffffffffbfffffffbfffbg232/7ffff7g18/eg45/3g13/effffbfffffffff",
  "7f7fffffffff7f7ffff7ffffffffeffeg14/7g38/eg10/bfffag17/effffffffaffffffffef76g14/3ffbg",
  "32/bg14/efffffbg14/7fffff7fffffbg14/eg38/bffbg11/bfffffeffeffbff7g17/bffaffffffffaffag",
  "47/bffbg44/efffffeg51/7f7bffffeg11/eg236/6ffffffff6ffffffffa7g46/e7f7ffaffffffffefffff",
  "effeg125/eg17/effe7g13/7g19/bg13/3feffefffffeffffffbfefffbfff7f7g115/ef7ff7fffffffeg10",
  "/eg64/eeffff7f77fffffffffeg17/aff6ffeg10/7fffbg25/3fffbg19/bbff3bg22/afffefffffeg50/bf",
  "fffefffffbfffffefffffbg13/7ff7f7e7ff6ffffffffe67fffeffefffffff7f77bg16/bbg31/6fff73g12",
  "0/"]

/-- Packed bitset 75 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask75 : Nat := sunMask% [
  "g108/6ffff76g71/efffefefffeg20/66ffff7ff6g56/effffffffeffbg14/7ff7777g125/6g25/7fffbg3",
  "5/eg11/ef7fff7g451/3g14/7b3g12/7bg16/bffbg12/bbffffffbbffffbffffbg28/eg26/bg32/bffffff",
  "ffbg244/6ffff7g64/7g13/eg11/7ff77g10/7f7ffff7g12/bg13/3g57/bg13/effffffffag10/76g14/7f",
  "fbg47/efffffbg15/7ffff7g80/eg25/bfffag11/ag50/bg36/7g13/eg51/7f7bffffeg11/eg452/eeg17/",
  "efeg34/bg13/bfeffefffefeffffffbg140/eg63/eg17/7f7g127/eg97/76f7f7e7ffefffffffffe7g14/7",
  "ff7bg16/bbg31/6ffff3g120/"]

/-- Packed bitset 76 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask76 : Nat := sunMask% [
  "g122/eeffffffffeffeeffffeg46/efefffeeffeg20/effffffffbaeaeffeeefffefeefffffffbbffffffe",
  "aefffffffbbfbffffffffbag11/bffffbaefffbaffeg134/affefffefeffeeg10/bffffffefeffffffffbg",
  "24/effffaeffffbffbg121/effeffffffffbfffeffffeeffffefffffbffbffbfffffabg10/bbg23/bffffe",
  "efefffeg134/efafffeeefffeeeffffeafffffbg15/bfbg21/aeffffaeefffag161/bffbg14/bg35/bg256",
  "/effffffffbg21/bfbg33/bg16/eg12/effeffeefefefffefffeg11/efeg31/aeffefafefefbg20/eg11/e",
  "fffffeeg14/bffffffeeeffffffffbg29/beeffffffeg37/efefeg38/bffbg11/bfebefefeg20/eg15/eff",
  "eg17/bg29/bg14/bg37/eeg22/bffffebg11/bg28/eeeg235/eeg10/bffffffeefefeeg41/eg11/aefffee",
  "efeffaffbg140/eeeeg16/bbg16/bbfffffffeeffbfffffffefefafffffffefffag121/effeg17/effefff",
  "fffffeg11/eg41/effeg18/efefffffffffeeeeffeeeeffeefeffffeffbbffbfffefag23/bg13/bfeeefba",
  "ffag16/eg10/eeffffefefffffffffeag10/eaeffffffffbffbffffffffbg18/efeffbffag13/effeg15/e",
  "eeffeeeeefffffffbfffbg13/bffbbg19/eeefefaeeeffbg125/"]

/-- Packed bitset 77 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask77 : Nat := sunMask% [
  "g132/effffffffeg46/efffffeeg32/baebeffffffffefeefffffffbbfffffffbffffffffbffbffffffffb",
  "bg22/bbg137/bffefffefeffeeg58/eeffffbg140/eg19/bg21/bg23/bfffffffeg138/efafffefefffefe",
  "fffffefffffbg39/afffffefefffag161/bffbg50/bg256/eg32/bg33/bg139/efffffeg15/bg49/eg44/e",
  "fffeg53/bfefefffeg461/bffffffefffffeg41/eg11/ag11/ag164/bg17/bfffffffefffbg11/bfffffff",
  "eg146/effeffffffffeg53/effeg139/eeg17/eg11/bg40/eg40/eeeffeeeeefffffffbfffbg13/bffbg26",
  "/efeeg128/"]

/-- Packed bitset 78 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask78 : Nat := sunMask% [
  "g122/eeffffffffefffeffffeg46/efefffeeg33/eeg10/efefffffffffbffffffefeffffffffbfbg21/bf",
  "ffffeeffffbg137/ag23/bg17/bg24/effffeeffffbg353/efafffffffffefeg27/bfbg27/efefffag161/",
  "bg53/bg256/eg206/eg21/bffffffeg42/eg44/efffeg38/bffbg11/bfefefeg59/bg29/bg386/eg41/eg1",
  "1/afffffeffeffeg164/bg16/bbffffffffeg14/bfffffffeg158/eg53/effeg30/eg11/eg10/bbffbffff",
  "fag23/bg17/efbbg30/eg17/eg11/efeffffffffbg11/bg18/efeffbg40/eeeeefffffffbfffbg13/bffbb",
  "g157/"]

/-- Packed bitset 79 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask79 : Nat := sunMask% [
  "g198/eg30/afafffffffffefefffffffffbg17/bfbg21/bg11/bffeg134/bg11/eg29/bg35/bffbg142/ef",
  "ffffefffffbffbffbg17/bbg31/efffeg134/efafffefefffeg13/bg15/bfbg21/ag11/ag161/bffbg14/b",
  "g35/bg256/eg30/bfbg33/bg139/efffffeg15/bg94/efffeg523/bfffffffffeg56/bg11/bg164/bg17/b",
  "fffffffeg23/eg146/eg11/eg56/eg147/eg35/bg35/ag229/"]

/-- Packed bitset 80 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask80 : Nat := sunMask% [
  "g122/eg67/eg38/eg23/bg17/bfbfffffffffeg11/bg11/bg137/ag41/bg24/eg10/bffbg133/bg20/bffb",
  "g20/bbg31/efffeg134/efag39/bfbg21/ag11/ag161/bffbg50/bg265/bg21/bfbg128/bg11/bg32/eg21",
  "/bg137/bffbg77/bg29/bg52/eg41/bg278/bg66/bg11/bg164/bg17/bffffffffeffbg11/bfffffffeg15",
  "8/eg56/eg50/effbbffbg29/bg19/bbffag68/bffbffffffffbg23/bffbg229/"]

/-- Packed bitset 81 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask81 : Nat := sunMask% [
  "g113/7g60/7g11/effeefefffeg20/eeg22/eeefffffffffbg17/bfbfffffffffeffffffffebfbfffffeff",
  "fffbfffffffbg135/e6f6g13/7b7fbg14/bg10/7fffffffffefffeffffe7fef7bff3g350/efffbfffffffe",
  "eg11/77g15/bg11/77ffffbfffbfffffff277fbfafffff7f7g29/7b3g12/3bg16/bbfbfffffffffbffbbff",
  "ffffbbfbff3ff3f3g21/7g33/bg29/3ff3bfbfffbfbfbfffffffffbfffbfff3g224/6efff7g18/eeg41/3f",
  "f3ffafffbfffffff6ff7bfefff777f777ffffff7ff7g32/777g39/bffbff3f7b7fbg18/eeeg15/ef76g14/",
  "b77bg32/bg11/a736g21/7g10/bfffffe7fffffefeg38/37fbg11/bffbffeg22/eg15/affag13/bfffbg26",
  "/effbg14/bg14/bfffffffff77g11/eg23/7g17/bg10/7f7bffffeg11/eg127/effeg15/eg16/7ff7g26/6",
  "ffff7g12/7efff7fefff77ffff7ffffffe66fffffffffbfeffffaefefeeg41/67f7ffafffffaefffe67f6f",
  "fag125/eeeg15/aefe7g16/bg16/bbffffffff6ffbffaffebffefaff2f3f3fefffbfffbg116/6ef6f7ffff",
  "fffeefffff6ffffeeg40/eg17/e77f7ffffff7f77fffffffffeg11/efffffaff2ffeg10/33ffbg25/bfffb",
  "3g12/7fff67bbffffbfffbg35/eg26/bffbffffffffbfffbfbfffbfffbbfffffebfbffbg13/7ff6f7g13/e",
  "67fffeeeefffffff3f77bg13/bffbbg18/beeeeef3773f3g126/"]

/-- Packed bitset 82 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask82 : Nat := sunMask% [
  "g190/efefffeg21/eg34/bg19/bg21/bg11/bg204/efffffffeffbffbg350/eg77/ag53/bg16/bffbfffff",
  "ffffbffbfffffffbbffffbg60/bg41/bg11/bg302/bg146/eeg34/bg137/bffbg11/bfffffeg59/bg29/bg",
  "125/eg236/eg65/eg11/affffffffeffeg181/bg22/efeg242/eg11/eg23/bffbg29/bg17/efbbg104/eff",
  "fffbg53/bg16/bbg157/"]

/-- Packed bitset 83 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask83 : Nat := sunMask% [
  "g113/7g72/efffefefffeg20/eeg34/bg19/bfffffffffeffffffffeffbg172/7g39/eg11/ef7fff7g466/",
  "7bg13/7bg16/bffbfffffffffbffbfffffffbbffff3g60/bg29/7ffbffffffffbg19/7g224/6ffff7g64/7",
  "g17/7fffffff7ff77g43/77g40/bfffffffff7fbg18/eg19/76g14/b77bg46/76g21/7g64/bffbg17/eg41",
  "/ag47/bg39/7g65/7f7bffffeg11/eg302/6ff7ffag14/6g128/eeg20/7g33/bg15/effefffefeffff7f3g",
  "127/eg11/eeg52/eg41/eg11/effffffffag14/bffbg25/bfffbg19/bg125/7ffff7g14/6g15/7f7fbg17/",
  "bg19/eeefef7ffff7g126/"]

/-- Packed bitset 84 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask84 : Nat := sunMask% [
  "g190/eg62/bg17/bfbfffffffffeg11/bg11/bg179/bg35/bffbg350/eg41/bg29/bfffffbg161/bg41/bg",
  "11/bg418/bg11/bg54/bg47/bg89/bffbg14/bg62/bg26/effbg14/bg37/eg41/bg278/bg66/beg10/bg16",
  "4/bg17/bffffffffeffbfffffffffefag277/bbffbg29/bg19/bbg71/bffbffffffffbg23/bffbg49/bfff",
  "bg16/bbg19/eeefefbg131/"]

/-- Packed bitset 85 in the quad geo3r08pos z certificate. -/
noncomputable def certificateQuadGeo3R08PosZMask85 : Nat := sunMask% [
  "g113/7g76/eg277/7g39/eg13/7fff3g350/eg25/7g27/7g29/7f7g44/7bg16/bffbfffffffffbffbg13/3",
  "ffbg57/bg29/3ff3ffffffffbfbg17/3g225/efff7g61/bff3ffeg25/77g43/77g40/bfffffffff7fbg54/",
  "bf7g47/3g87/bffbg104/effbg39/7g65/7f7g181/7ff7g44/7ffff7ffffff7g12/eefffffffffbfeg52/6",
  "7f7ffeffffffefffffff7g167/bg17/bffffffff6ffbfffffefffefaffff7f7g127/eg11/eg131/bffbg49",
  "/bg75/bffffffffbg13/bg62/7fffbg17/bg19/eeffef3ffff7g126/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R08PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R08PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R08PosZMask2
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := certificateQuadGeo3R08PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R08PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo3R08PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo3R08PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo3R08PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo3R08PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo3R08PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo3R08PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo3R08PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo3R08PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo3R08PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo3R08PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo3R08PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo3R08PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo3R08PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo3R08PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo3R08PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo3R08PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo3R08PosZMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo3R08PosZMask22
private noncomputable def m23 : Nat := certificateQuadGeo3R08PosZMask23
private noncomputable def m24 : Nat := certificateQuadGeo3R08PosZMask24
private noncomputable def m25 : Nat := certificateQuadGeo3R08PosZMask25
private noncomputable def m26 : Nat := certificateQuadGeo3R08PosZMask26
private noncomputable def m27 : Nat := certificateQuadGeo3R08PosZMask27
private noncomputable def m28 : Nat := certificateQuadGeo3R08PosZMask28
private noncomputable def m29 : Nat := certificateQuadGeo3R08PosZMask29
private noncomputable def m30 : Nat := (sunMask% ["g3240/"])
private noncomputable def m31 : Nat := certificateQuadGeo3R08PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo3R08PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo3R08PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo3R08PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo3R08PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo3R08PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo3R08PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo3R08PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo3R08PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo3R08PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo3R08PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo3R08PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo3R08PosZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo3R08PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo3R08PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo3R08PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo3R08PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo3R08PosZMask47
private noncomputable def m48 : Nat := certificateQuadGeo3R08PosZMask48
private noncomputable def m49 : Nat := certificateQuadGeo3R08PosZMask49
private noncomputable def m50 : Nat := certificateQuadGeo3R08PosZMask50
private noncomputable def m51 : Nat := certificateQuadGeo3R08PosZMask51
private noncomputable def m52 : Nat := certificateQuadGeo3R08PosZMask52
private noncomputable def m53 : Nat := certificateQuadGeo3R08PosZMask53
private noncomputable def m54 : Nat := certificateQuadGeo3R08PosZMask54
private noncomputable def m55 : Nat := certificateQuadGeo3R08PosZMask55
private noncomputable def m56 : Nat := certificateQuadGeo3R08PosZMask56
private noncomputable def m57 : Nat := certificateQuadGeo3R08PosZMask57
private noncomputable def m58 : Nat := certificateQuadGeo3R08PosZMask58
private noncomputable def m59 : Nat := certificateQuadGeo3R08PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo3R08PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo3R08PosZMask61
private noncomputable def m62 : Nat := certificateQuadGeo3R08PosZMask62
private noncomputable def m63 : Nat := certificateQuadGeo3R08PosZMask63
private noncomputable def m64 : Nat := certificateQuadGeo3R08PosZMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo3R08PosZMask65
private noncomputable def m65 : Nat := certificateQuadGeo3R08PosZMask66
private noncomputable def m66 : Nat := certificateQuadGeo3R08PosZMask67
private noncomputable def m67 : Nat := certificateQuadGeo3R08PosZMask68
private noncomputable def m68 : Nat := certificateQuadGeo3R08PosZMask69
private noncomputable def m69 : Nat := certificateQuadGeo3R08PosZMask70
private noncomputable def m70 : Nat := certificateQuadGeo3R08PosZMask71
private noncomputable def m71 : Nat := certificateQuadGeo3R08PosZMask72
private noncomputable def m72 : Nat := certificateQuadGeo3R08PosZMask73
private noncomputable def m73 : Nat := certificateQuadGeo3R08PosZMask74
private noncomputable def m74 : Nat := certificateQuadGeo3R08PosZMask75
private noncomputable def m75 : Nat := certificateQuadGeo3R08PosZMask76
private noncomputable def m76 : Nat := certificateQuadGeo3R08PosZMask77
private noncomputable def m77 : Nat := certificateQuadGeo3R08PosZMask78
private noncomputable def m78 : Nat := certificateQuadGeo3R08PosZMask79
private noncomputable def m79 : Nat := certificateQuadGeo3R08PosZMask80
private noncomputable def m80 : Nat := certificateQuadGeo3R08PosZMask81
private noncomputable def m81 : Nat := certificateQuadGeo3R08PosZMask82
private noncomputable def m82 : Nat := certificateQuadGeo3R08PosZMask83
private noncomputable def m83 : Nat := certificateQuadGeo3R08PosZMask84
private noncomputable def m84 : Nat := certificateQuadGeo3R08PosZMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [25256, 25267, 28294, 8126, 75789, 74529, 240045, 35161, 25438, 94354, 115851, 32245, 69957,
    123723, 35596, 32265, 266584, 211149, 20278, 79172, 35536, 345, 25542, 20549, 184931, 51731,
    144391, 75862, 8324, 51636, 203160, 25515, 27455, 407, 50743, 49482, 108560, 102382, 95173,
    153979, 79843, 82259, 77108, 59170, 26017, 49503, 95132, 188992, 33308, 82213, 33510, 8656,
    92796, 304241, 80396, 85167, 100246, 71103, 249182, 1156, 25967, 110376, 20678, 70552, 47427,
    74660, 20720, 74681, 168699, 206344, 20569, 71087, 85587, 48724, 49553, 21380, 280072, 145378,
    1142, 91315, 60124, 76118, 50143, 52667, 9777, 266596, 74874, 45984, 241848, 60271, 100292,
    194201, 26321, 118171, 75084, 229215, 198743, 196347, 21058, 168766, 213082, 80210, 175188,
    45932, 218183, 100611, 60130, 231954, 191000, 229223, 76875, 223838, 59628, 85421, 48064,
    93332, 95256, 52340, 278049, 61286, 2221, 50984, 79888, 151848, 143778, 86818, 77928, 75244,
    13018, 144635, 110653, 110670, 244440, 61080, 11784, 26607, 174893, 131325, 181683, 245912,
    228388, 77840, 252125, 83436, 124215, 189273, 22989, 11694, 60949, 208046, 93442, 173922,
    184509, 26576, 30095, 75353, 131328, 130774, 214202, 77532, 155239, 46067, 45858, 45884,
    231835, 40586, 74963, 224619, 112280, 63242, 119896, 63251, 214477, 194425, 78157, 263684,
    12345, 107941, 61671, 77670, 4984, 77702, 63433, 78233, 204438, 61874, 49999, 75184, 77423,
    1971, 137226, 86141, 29478, 194234, 189048, 83486, 158154, 29204, 61053, 157928, 29001,
    241938, 26214, 26683, 35991, 124872, 268350, 217528, 307464, 172497, 32034, 175645, 199579,
    71561, 271079, 13793, 12103, 79971, 78054, 3752, 204843, 122623, 55131, 124394, 147041, 46322,
    230526, 191290, 204875, 103000, 103415, 55379, 224812, 83227, 40813, 274139, 206168, 72842,
    257007, 77663, 165748, 96690, 49841, 112682, 83948, 117442, 77800, 77395, 60757, 189743,
    136244, 189934, 184166, 157874, 130426, 86352, 93116, 85968, 294561, 158235, 157937, 54714,
    108915, 316877, 116612, 12129, 158347, 97246, 237815, 37510, 53962, 46153, 189958, 27896,
    4055, 63353, 36031, 131962, 131982, 40931, 117419, 12640, 124821, 77767, 146638, 208429,
    317855, 222401, 10746, 261598, 54656, 86371, 62169, 86047, 63797, 179287, 294589, 83766,
    259671, 46431, 86653, 49053, 63507, 27932, 305078, 111962, 109502, 41130, 94718, 87114,
    246187, 155067, 92883, 75632, 30799, 105786, 232719, 188985, 169796, 64588, 190009, 14448,
    225389, 46528, 317489, 64987, 179419, 249336, 287575, 193560, 314724, 190043, 42266, 220094,
    194624, 23987, 221912, 103695, 321560, 191870, 319852, 46576, 198164, 94806, 65917, 308674,
    31027, 66036, 272648, 300685, 194761, 24221, 88409, 119332, 319221, 221961, 319106, 293265,
    125776, 88526, 230779, 240340, 125929, 194956, 276836, 66531, 320839, 43146, 194965, 215125,
    192151, 302403, 315294, 194982, 291105, 280897, 294185, 259890, 177063, 148542, 195062, 43508,
    324190, 195113, 193413, 220476, 195146, 113419, 6853, 201266, 170539, 187189, 195200, 297117,
    140417, 209709, 94051, 88727, 297149, 81574, 130149, 254997, 195263, 279364, 201479, 195280,
    189460, 324821, 94965, 113703, 133850, 56926, 303198, 293497, 195359, 113750, 177432, 133893,
    126550, 277858, 95765, 73770, 56980, 133993, 170866, 218413, 57015, 276989, 329308, 195434,
    260474, 16610, 307145, 308274, 326121, 275226, 195440, 76508, 195504, 188718, 277108, 184996,
    121581, 222970, 317698, 190183, 48204, 212771, 50562, 195622]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [305692, 35801, 134355, 195638, 195654, 326372, 167668, 277240, 80158, 251211, 195713, 195733,
    129775, 195756, 295860, 329060, 195769, 195776, 195814, 17428, 177732, 255620, 327097, 121184,
    187860, 130766, 68405, 260340, 195872, 130276, 195893, 31360, 267653, 215832, 33145, 134803,
    195920, 195948, 171249, 68668, 90474, 214067, 316296, 317341, 287051, 99161, 311228, 68835,
    18388, 259281, 298621, 95614, 188069, 278983, 315153, 68928, 305883, 292462, 95467, 194132,
    298985, 188101, 167124, 78918, 78938, 192469, 196092, 38582, 81733, 69238, 196122, 265068,
    79033, 268290, 196186, 279393, 241322, 268137]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [74544, 39161, 69930, 69937, 32213, 51, 25354, 32237, 58966, 59062, 59014, 38856, 49927, 32289,
    20318, 49443, 51687, 69972, 79247, 76661, 8268, 59100, 185592, 198507, 189160, 189179, 47118,
    165421, 76700, 80405, 70262, 28368, 25596, 93267, 168020, 51918, 59232, 79299, 8545, 275742,
    39493, 129818, 31816, 21416, 51676, 85213, 60373, 1652, 94445, 76821, 80369, 70804, 82951,
    230875, 70425, 39315, 39401, 213535, 35878, 52940, 60304, 51438, 154505, 263662, 70764,
    116231, 145399, 60429, 70480, 80487, 130987, 25679, 52467, 74739, 9190, 76858, 60390, 33581,
    246013, 60239, 79350, 76911, 145634, 70714, 82849, 76761, 77120, 793, 76886, 51844, 59507,
    203330, 80235, 232065, 59689, 59696, 74848, 52418, 21287, 168348, 28772, 217485, 150993,
    95226, 61321, 92340, 76837, 21128, 144179, 59604, 9118, 9022, 39510, 59898, 70577, 137790,
    60072, 9590, 75947, 59969, 61207, 248343, 131284, 198037, 76238, 60995, 60623, 147502, 246081,
    2300, 75371, 35925, 26757, 26857, 54085, 131721, 26908, 1185, 70822, 76953, 80522, 144442,
    71036, 124139, 61196, 60533, 83114, 131402, 183684, 197082, 77206, 79711, 72572, 198085,
    91542, 61392, 61413, 116900, 246345, 154715, 63078, 48846, 208081, 152209, 54851, 241741,
    193816, 107694, 206436, 50268, 197109, 188504, 219492, 14002, 147688, 63621, 73068, 103547,
    20436, 130394, 197033, 77939, 75269, 129723, 240423, 61069, 2360, 39943, 121460, 104654,
    136758, 111288, 53620, 40548, 26694, 146267, 22469, 119037, 276315, 191254, 109449, 36942,
    96932, 136782, 11947, 136332, 224472, 180454, 81969, 213137, 131488, 86429, 54808, 118754,
    63123, 185885, 13168, 75466, 86458, 93148, 120551, 182052, 62260, 78085, 141598, 4011, 197655,
    63897, 180474, 22691, 13448, 186123, 155313, 80031, 46477, 12681, 208343, 213622, 11567,
    73033, 63653, 203676, 186278, 159121, 196451, 321303, 208986, 159497, 14697, 274471, 78419,
    220075, 159607, 78437, 300625, 198154, 266923, 301300, 137539, 98728, 284852, 264201, 65737,
    250203, 88154, 80069, 88211, 37904, 198207, 66342, 198224, 269854, 198245, 201099, 205474,
    201197, 80101, 198278, 250732, 261310, 126390, 256772, 140558, 129218, 266380, 293444, 249058,
    197340, 195382, 73856, 247139, 114091, 302136, 67824, 95040, 201586, 155875, 226955, 198332,
    289575, 7797, 177637, 325671, 221038, 292326, 114809, 46805, 130263, 202219, 253058, 255719,
    188023, 327611]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [8082]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [20, 35865, 8173, 25329, 28432, 27378, 31675, 198009, 145138, 519, 76677, 70086, 48399, 192631,
    76718, 32876, 9986, 118667, 25423, 59724, 185684, 240184, 100354, 38973, 59104, 48037, 231933,
    240062, 70870, 70735, 143050, 216385, 75339, 144503, 35216, 256034, 9537, 26347, 228318,
    151208, 52752, 22167, 48567, 91472, 157595, 296843, 274205, 71809, 79881, 61508, 46124, 63193,
    48672, 249192, 50238, 55421, 96548, 112342, 36001, 12498, 11499, 266461, 204203, 91804,
    287555, 301947, 275022, 177720, 329174, 58016]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [7, 58943, 51444, 154017, 8293, 76677, 79199, 25370, 31675, 92322, 79317, 28467, 25423, 277649,
    33269, 70932, 3108, 118667, 82818, 39426, 79923, 82989, 70025, 184417, 70161, 8562, 79644,
    116018, 70799, 109973, 36730, 40524, 26618, 72698, 279298, 208631, 74614, 109923, 231933,
    84812, 59838, 213355, 141248, 85531, 52752, 754, 165470, 296843, 80240, 145716, 71809, 23005,
    261063, 224299, 120726, 83718, 165872, 86081, 203652, 249871, 80041, 204203, 30639, 22131,
    196476, 84169, 320475, 212196, 264271, 66854, 275022, 290593, 177720, 122912, 136534]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [20202, 35865, 59120, 20328, 92322, 79199, 211195, 70025, 145138, 76718, 79317, 25423, 70086,
    184417, 76677, 28467, 118667, 28348, 245617, 9986, 231886, 277649, 85576, 100354, 197459,
    59104, 70161, 231933, 84812, 116018, 228318, 52752, 2322, 214290, 279298, 86638, 35216,
    109923, 79644, 79589, 26347, 151208, 165470, 84855, 274205, 145716, 29497, 21896, 261063,
    206782, 278001, 46124, 120726, 63193, 165886, 12498, 86081, 203652, 249871, 80041, 204203,
    72313, 22131, 250036, 264271, 137864, 197356, 305729]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [74544, 69930, 69937, 35113, 32213, 35865, 51, 8173, 32237, 58966, 49443, 59104, 59062, 198507,
    76718, 38856, 32876, 47118, 115838, 51918, 115860, 185592, 76661, 49461, 69972, 8260, 231886,
    189179, 70262, 48037, 80405, 51676, 118667, 145138, 25596, 94445, 8545, 93267, 28432, 28368,
    91472, 8677, 39493, 22167, 35216, 70086, 245617, 28348, 59232, 118548, 76821, 263662, 52940,
    168071, 168020, 256034, 85213, 154505, 197459, 76909, 60304, 130987, 192696, 231933, 51438,
    70764, 228318, 120634, 75947, 94184, 74848, 793, 100354, 59898, 60239, 20436, 130377, 31816,
    80369, 85305, 59507, 1358, 70735, 813, 95213, 39401, 25679, 52042, 76837, 92812, 49523, 70804,
    151208, 21287, 240184, 185684, 28772, 137790, 60072, 9537, 26347, 70480, 61207, 60533, 23005,
    246081, 12239, 204203, 70870, 116231, 59696, 70822, 52752, 71036, 96276, 61196, 84855, 60492,
    183684, 91267, 60995, 60623, 91542, 83053, 30066, 35925, 182082, 63078, 41235, 49610, 37326,
    191254, 109449, 46124, 11947, 208450, 97005, 81969, 86429, 63123, 72723, 3652, 80724, 96487,
    26857, 107694, 36001, 206436, 50303, 14002, 157016, 63621, 183782, 213387, 103547, 22131,
    9118, 9022, 39518, 31833, 197033, 77059, 252219, 72572, 129723, 61392, 216385, 116900, 75371,
    174899, 61508, 104654, 278001, 276315, 181898, 136782, 224472, 131488, 185885, 86458, 41297,
    55924, 62260, 103299, 141598, 143162, 48672, 4011, 50238, 146372, 188362, 63897, 55421, 55427,
    79435, 61659, 4252, 138745, 79465, 193507, 188496, 186123, 12498, 143489, 87058, 158811,
    276072, 11559, 141427, 73033, 182342, 158483, 281669, 206212, 250036, 78338, 81296, 208986,
    264098, 300625, 109696, 198154, 301300, 207857, 284852, 193599, 250203, 65766, 66086, 212661,
    287775, 37931, 274701, 329102, 187053, 67068, 250732, 160788, 293444, 197356, 195382, 189497,
    114091, 57205, 95044, 79524, 230591, 278712, 305729, 324859, 153652, 329174, 46805, 58016,
    142799, 74126, 188841, 188034, 99125, 68848, 320785, 310840, 212437, 196853]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [20, 39161, 74524, 192631, 25329, 70110, 519, 32289, 59199, 51929, 198009, 79299, 95892, 27378,
    21128, 82951, 82849, 79828, 39315, 35878, 59724, 51687, 59497, 145624, 80522, 76886, 59014,
    92340, 59429, 275742, 59689, 144179, 39636, 39885, 296843, 4844, 3447, 77586, 230875, 198612,
    145634, 232065, 59600, 48567, 168772, 77120, 9660, 59977, 124139, 100739, 81987, 75269, 79881,
    2300, 75339, 248290, 61562, 146267, 230916, 108620, 61621, 93148, 249192, 112342, 204350,
    11499, 86073, 266461, 91804, 287555, 232865, 98728, 170132, 201099, 177089, 78568, 275022,
    67824, 130263, 79043]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [35178, 65, 74524, 20129, 192631, 39161, 31659, 25329, 213933, 519, 70110, 211195, 25494, 51929,
    59199, 154324, 59724, 59014, 70037, 31675, 20336, 79828, 33607, 218161, 21128, 145624, 48089,
    4844, 59429, 94461, 27716, 48567, 39636, 39885, 287159, 10101, 77184, 79881, 3447, 75343,
    166664, 69987, 59484, 8617, 59497, 151092, 141259, 116328, 168772, 77002, 9660, 180383, 59977,
    75254, 146267, 95491, 61621, 77586, 138682, 72853, 204350, 11499, 266461, 203651, 167428,
    66342, 78568, 275022, 57099]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [20202, 74524, 39161, 31659, 79199, 25329, 25354, 59014, 211195, 82951, 32289, 203330, 25827,
    129818, 39315, 70577, 25423, 51844, 35878, 8617, 21128, 59689, 80522, 157595, 203278, 51687,
    45747, 213535, 232065, 59600, 46236, 60390, 80487, 29497, 242007, 77184, 53620, 92340, 230875,
    145399, 168772, 59969, 100739, 83114, 2300, 2322, 23081, 146267, 108620, 96932, 41772, 112342,
    50099, 14697, 232865, 98449, 159607, 266923, 98728, 269854, 201099, 177089, 197340, 67824,
    130263, 327611]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [35178, 20202, 65, 20129, 74524, 94137, 31659, 25329, 213933, 154324, 70110, 32289, 25494,
    51929, 21128, 25827, 39580, 211195, 79828, 253918, 39315, 33607, 75339, 217092, 35878, 108763,
    8621, 39636, 39885, 77184, 3447, 219447, 108854, 242055, 116328, 168772, 77002, 59977, 10101,
    61562, 95491, 71511, 237114, 61621, 83664, 266461, 203651, 167428, 98449, 235902, 226627,
    243446]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 35115, 32213, 20169, 69930, 20202, 25354, 51444, 58966, 32289, 59062, 20328, 25362, 51687,
    69972, 118667, 38856, 185592, 20635, 20318, 189179, 76677, 277649, 28368, 92322, 168020,
    80405, 76661, 32683, 211195, 51910, 82789, 25827, 245617, 129818, 92340, 116018, 31818, 28467,
    84812, 95703, 39323, 25423, 79644, 35878, 141248, 79695, 230875, 109923, 85213, 130377, 36502,
    203330, 70025, 184417, 51844, 130987, 223812, 52042, 198651, 85531, 52418, 754, 287522, 92420,
    39401, 70804, 82951, 70714, 28768, 70577, 60390, 144442, 130394, 20436, 52088, 213355, 80235,
    59696, 70932, 145399, 74848, 46236, 165470, 145716, 21773, 83053, 32438, 59838, 232065, 59689,
    151080, 76761, 9190, 80522, 28793, 60842, 60933, 131284, 272350, 35719, 219672, 204203, 70756,
    60373, 76837, 21128, 21416, 109973, 33259, 142515, 131382, 131402, 48609, 60623, 26540, 11097,
    11135, 261063, 120391, 94617, 61946, 2300, 35925, 11947, 167143, 63123, 185885, 29372, 303787,
    175777, 131721, 279298, 121801, 86638, 185976, 63551, 12991, 131785, 1037, 145634, 36593,
    151208, 59604, 85576, 124139, 100465, 168380, 300546, 29497, 102048, 23005, 72572, 21896,
    224299, 206765, 154715, 217508, 63103, 96932, 72706, 138617, 290734, 75466, 117088, 75501,
    62180, 120549, 112252, 34273, 41772, 78177, 179325, 72168, 26908, 165872, 130521, 219492,
    221785, 146504, 203652, 249871, 80041, 146557, 96788, 241275, 4419, 63646, 103547, 203676,
    22131, 125159, 274308, 159121, 248880, 196476, 276599, 186444, 14697, 159512, 78419, 220075,
    254362, 78437, 252803, 256152, 266923, 98728, 65737, 102487, 305357, 65945, 125567, 130324,
    212196, 133240, 196617, 264271, 15683, 186931, 216625, 269854, 203812, 299377, 177089, 133504,
    43498, 66854, 135907, 326052, 121002, 129228, 266380, 249058, 197356, 67520, 197370, 78688,
    31229, 307110, 308868, 134143, 328459, 201586, 256210, 251276, 136534, 44702, 38323, 243446,
    260306, 46805, 130263, 202219, 157385, 177982, 255719]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [58943, 74544, 51, 32237, 28307, 8260, 154017, 49443, 28357, 39493, 198484, 59232, 8448, 165421,
    49927, 793, 246013, 33269, 76821, 52467, 28692, 9328, 235885, 217485, 82989, 82818, 144183,
    9014, 74739, 100368, 59898, 150993, 80240, 26618, 22384, 206436, 59014, 79317, 231933, 49523,
    52940, 70822, 52752, 76953, 77120, 76858, 60444, 70480, 248343, 197561, 129723, 75371, 259532,
    2360, 80317, 63078, 72698, 83594, 86458, 120726, 83718, 63897, 62443, 152331, 63912, 97547,
    147688, 63621, 73068, 208631, 30639, 182383, 125255, 233070, 88211, 275022, 67824, 95040,
    114809, 135758]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [27266, 35865, 51, 74544, 58943, 32237, 8260, 69937, 8448, 49443, 59232, 51676, 49927, 8545,
    246013, 52467, 74739, 793, 235885, 197459, 150993, 231886, 32704, 79313, 45747, 9014, 59898,
    70480, 61196, 129723, 206436, 63621, 49523, 70822, 52752, 21287, 76858, 60444, 197082, 75371,
    2360, 63078, 136782, 86458, 120726, 63897, 107694, 208343, 147688, 11559, 72313, 73068,
    213387, 274471, 88211, 67280, 95040]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [27276, 58943, 74544, 74523, 28307, 135, 82737, 8539, 25805, 28357, 8448, 20480, 793, 25334,
    165421, 28692, 9328, 40444, 49927, 20541, 52803, 9063, 27717, 74739, 28759, 32374, 82989,
    59933, 888, 29087, 25814, 82818, 76821, 76858, 39510, 128237, 80240, 100740, 110778, 12614,
    79317, 49523, 27680, 59642, 235885, 100368, 150993, 124576, 147502, 74779, 136601, 2411,
    80317, 22384, 95491, 72698, 163362, 212996, 3635, 26825, 152331, 97547, 37072, 96732, 147688,
    30639, 182383, 87714, 125253, 286088, 167465, 139474, 155460, 253726, 233200, 122683, 245847,
    275022, 130366, 57447]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [27276, 35865, 58943, 32237, 28357, 8448, 793, 246013, 74739, 9328, 888, 40444, 31659, 253918,
    288616, 27717, 197459, 97501, 231886, 32704, 29087, 79313, 45747, 51438, 26347, 235885,
    100368, 10044, 116827, 40041, 129723, 61392, 110778, 22384, 12614, 63621, 28432, 52653, 59642,
    52752, 39882, 47238, 138493, 128404, 71312, 26618, 95491, 136778, 86458, 87223, 242055, 63897,
    49004, 120763, 62564, 167262, 224922, 111847, 63937, 72313, 182383, 125253, 286088, 108284,
    197714, 303900, 155460, 253726, 233200, 88457, 245847, 223863, 95040, 197523]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [31659, 35113, 27266, 69937, 20202, 25354, 35865, 32237, 51687, 145128, 32289, 79199, 38856,
    31900, 118667, 93267, 33266, 211195, 231886, 59120, 189179, 32704, 51676, 28368, 80405, 92322,
    45747, 8545, 25586, 25423, 33221, 31744, 20436, 39580, 25827, 108763, 21128, 198520, 82755,
    8617, 206980, 165700, 52782, 59344, 145399, 168071, 85213, 8811, 263662, 51844, 245617, 21287,
    47238, 166493, 8677, 59838, 213355, 197459, 131066, 253918, 223812, 35878, 76837, 100354,
    46236, 246013, 76909, 28936, 94184, 52211, 230875, 52088, 129818, 39315, 59689, 151208, 1636,
    36139, 180383, 116827, 40041, 51438, 59642, 104483, 172177, 23005, 30066, 46124, 26347, 52752,
    101749, 272350, 21896, 230977, 35925, 71935, 119203, 48900, 97184, 242055, 185391, 185946,
    63621, 55602, 287522, 60533, 138493, 83467, 91267, 242007, 259510, 196377, 146840, 129723,
    83053, 122318, 61413, 206782, 182082, 118293, 119037, 91453, 219727, 213560, 237114, 158001,
    29800, 276530, 50224, 41772, 97356, 77611, 63897, 55411, 4126, 78191, 49004, 206436, 186123,
    111847, 86638, 147310, 185976, 204203, 182342, 213385, 22131, 83095, 84855, 96083, 29497,
    10396, 188311, 10548, 10640, 10255, 136778, 81969, 54763, 86458, 63145, 72723, 206103, 78044,
    313488, 142730, 48672, 188362, 179325, 122138, 138745, 123462, 12496, 130525, 62653, 221787,
    146504, 96788, 118630, 72313, 182253, 105751, 274308, 159121, 250036, 196476, 105984, 14745,
    98449, 191721, 78437, 301300, 250203, 132884, 15132, 305357, 268685, 15333, 130324, 254661,
    88457, 266213, 125940, 6680, 43425, 187053, 196672, 257236, 326052, 261310, 175048, 201463,
    160788, 256772, 94959, 129228, 67368, 137864, 89018, 197356, 304734, 167620, 325601, 95040,
    283213, 114514, 305729, 243446, 180551, 31402, 230064, 99125, 115205, 259445, 101925, 90537,
    92221, 320789, 298299, 310840, 183280, 227474, 282397, 90806, 322270, 196853, 19046, 282427]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [74544, 69930, 32213, 51, 8173, 49443, 189160, 198507, 59062, 145138, 8260, 70086, 82951,
    185592, 168020, 59232, 47118, 92340, 91472, 76661, 184417, 70804, 9190, 60312, 28432, 48037,
    84812, 79644, 203330, 70756, 74848, 277649, 51918, 35216, 76821, 130377, 154497, 59898, 21325,
    72581, 8424, 85305, 79589, 59507, 59696, 80522, 157595, 120438, 60995, 61392, 219672, 69972,
    130987, 80369, 49523, 70822, 70714, 85576, 754, 793, 165470, 196982, 83114, 86125, 75371,
    53620, 86257, 112252, 29372, 50303, 146557, 31818, 232065, 59600, 151080, 9118, 39510, 95213,
    144442, 60239, 70480, 40444, 102048, 46024, 77059, 29539, 261063, 2300, 2322, 263185, 41235,
    11947, 224472, 213137, 54808, 54851, 221752, 141598, 146372, 96548, 107694, 279298, 165886,
    193507, 147271, 208343, 147688, 73033, 183782, 103547, 12991, 81296, 186444, 14697, 98728,
    15112, 88211, 212196, 274701, 264271, 269854, 113967, 153652, 46805, 130263, 293758, 327611]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [74524, 74544, 65, 35178, 8173, 51, 32213, 58966, 94137, 154324, 198507, 145138, 59062, 59104,
    70086, 31680, 185592, 48448, 213933, 8260, 25494, 47118, 91472, 59232, 48037, 217092, 185684,
    33607, 28432, 28348, 51918, 76821, 74848, 76661, 69972, 35216, 231933, 52042, 80369, 85305,
    154505, 168772, 793, 157595, 72828, 69987, 130377, 39401, 116328, 70804, 47356, 70822, 9118,
    60623, 216385, 34190, 204827, 206647, 103547, 70870, 1358, 228318, 39510, 70735, 77002, 70480,
    80487, 77059, 60995, 91542, 41235, 95491, 224472, 194286, 53824, 80724, 146372, 107694, 50303,
    193507, 107990, 179182, 208343, 73033, 56044, 105471, 183782, 132273, 81296, 188606, 324909,
    109696, 307486, 274701, 203827, 269886, 113959, 215795, 196800]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [35103, 15, 32213, 58935, 20169, 49443, 69972, 82951, 25494, 95903, 277649, 8448, 52042, 100368,
    185641, 31818, 203330, 74848, 70822, 9190, 8407, 70932, 116141, 27717, 181824, 10044, 142515,
    173844, 29372, 219672, 147698, 181795, 232065, 85531, 52653, 70714, 76761, 9328, 235885,
    40444, 102048, 131284, 46024, 71312, 173889, 107694, 120763, 167258, 63937, 147271, 203652,
    87128, 56044, 103547, 125253, 186444, 14697, 159512, 303900, 98728, 15112, 253726, 125567,
    67520, 223863, 161729, 256210, 253018, 46805]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35103, 7, 58935, 35554, 8173, 35178, 20169, 74524, 70086, 145138, 71065, 33603, 76661, 8260,
    95903, 92985, 35216, 561, 203330, 70822, 8407, 48037, 47356, 116141, 52653, 27717, 104191,
    41340, 29372, 219672, 147698, 181795, 116328, 59697, 1358, 9328, 1092, 83114, 40444, 102048,
    194286, 34190, 96539, 4019, 232571, 120763, 147271, 87128, 125253, 109696, 15112, 125567,
    223863, 182864]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [74524, 31659, 28294, 8126, 94137, 49893, 35113, 58966, 8173, 51, 35178, 65, 69937, 75811, 8189,
    145128, 231886, 213933, 92985, 51676, 20276, 35550, 8224, 76929, 25515, 27455, 198507, 47118,
    59040, 28432, 20268, 184931, 144391, 28463, 70415, 145138, 70086, 51828, 74641, 25827, 211195,
    8523, 94160, 31706, 48037, 391, 440, 52132, 217092, 28718, 49512, 561, 222343, 189800, 51438,
    280072, 122021, 22167, 70870, 91472, 25756, 168071, 263662, 36476, 118171, 675, 85168, 190692,
    207933, 92812, 8621, 26347, 21287, 48720, 76837, 52752, 92796, 92394, 21534, 240811, 116328,
    110007, 9118, 100611, 32800, 102386, 108789, 33607, 33581, 80432, 173700, 9292, 35253, 47427,
    39864, 60130, 211904, 77002, 136739, 207319, 180383, 92822, 181866, 144456, 48479, 52667,
    70735, 213082, 28812, 185066, 197459, 9176, 102838, 131097, 1092, 276688, 100412, 9120, 91212,
    46265, 183684, 26645, 10798, 109564, 61884, 84855, 203420, 61216, 76201, 29497, 204715,
    191180, 214202, 261516, 271266, 30186, 241948, 100760, 41235, 191209, 108854, 80825, 96276,
    83095, 143778, 151166, 26452, 86141, 181919, 189048, 116827, 91434, 21896, 86211, 11090,
    129723, 94628, 122505, 241919, 174872, 29001, 32845, 47766, 240993, 191242, 191254, 181898,
    123121, 81983, 130446, 63756, 184190, 182141, 158557, 92867, 168492, 2667, 124354, 72828,
    40669, 63309, 3984, 63897, 179325, 21721, 22989, 80844, 77930, 77059, 61278, 129119, 71358,
    61082, 28980, 30119, 214087, 257579, 75353, 206782, 182082, 77532, 85890, 96130, 189334,
    10704, 62050, 172343, 265561, 93116, 95491, 71511, 91584, 189253, 93471, 75501, 72723, 34190,
    109551, 117147, 242055, 76275, 30396, 103299, 30453, 116642, 23496, 259083, 109459, 63340,
    191391, 188362, 4086, 158626, 22659, 49004, 61686, 197109, 194346, 138745, 103468, 100988,
    283541, 46458, 86684, 131752, 12706, 51066, 108816, 294518, 76238, 191434, 222715, 29249,
    35927, 83575, 13778, 95366, 62155, 30307, 136816, 287110, 191347, 191477, 63231, 103294,
    193330, 185823, 55421, 4126, 108972, 249517, 268754, 206436, 206168, 123236, 108867, 72197,
    81077, 213721, 281634, 240459, 27919, 197609, 305078, 11559, 146580, 130609, 85718, 135861,
    230434, 11748, 100681, 167214, 117079, 37473, 243919, 61659, 130525, 63954, 33942, 87058,
    63507, 11523, 147351, 86783, 108649, 72313, 246187, 146638, 87154, 87174, 158840, 261694,
    236638, 81232, 30736, 282572, 64230, 101091, 64247, 129640, 303605, 200033, 289124, 109600,
    92624, 222237, 109066, 186253, 324370, 304340, 312456, 250036, 185542, 81296, 34512, 132378,
    325298, 14543, 191593, 326680, 84109, 321528, 64987, 191690, 275758, 261947, 144366, 191706,
    65084, 287505, 98384, 266849, 318162, 328904, 264098, 191721, 102234, 81385, 98559, 325421,
    125362, 14893, 191786, 290961, 254400, 155460, 109696, 301300, 207857, 182561, 225789, 93964,
    94288, 259358, 5840, 322317, 191888, 101188, 191990, 248416, 194728, 322093, 279554, 66122,
    254661, 312890, 167554, 84301, 286496, 130648, 94315, 88457, 307486, 179601, 220271, 42837,
    92931, 192070, 266213, 261268, 186867, 186880, 240509, 15648, 240513, 56664, 302386, 269886,
    209585, 294606, 305185, 311054, 190859, 78568, 43508, 277512, 192261, 192291, 279741, 157148,
    192313, 148738, 143003, 277634, 161238, 231780, 57099, 229031, 122260, 283213, 182864, 182888,
    184322, 279831, 195565, 307204, 144041, 218021, 44100, 212771, 281107, 153404, 203951, 89884,
    89888, 190227, 153496, 149540, 114686]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [201984, 256416, 302265, 31322, 304123, 17692, 177947, 270502, 322183, 90284, 106618, 92975,
    161981, 195920, 328166, 74141, 92662, 322222, 290609, 289672, 268417, 99170, 192387, 106768,
    92221, 292436, 320785, 239037, 192410, 221221, 285254, 192435, 193137, 192448, 281293, 123368,
    293819, 183280, 217663, 49730, 18863, 303419, 216785, 316342, 322270, 196853, 69269, 118909,
    79001, 324348, 253449, 107188, 316784, 192511, 192512, 153793, 263057, 211839, 101623, 153886,
    312258, 104102, 101638, 297517, 128020, 192531, 192554, 298993, 293961, 192565, 192585, 91051,
    163038, 217455, 128185, 325137, 268177, 256023]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [74548, 20162, 32245, 75789, 20129, 32237, 115851, 35161, 35865, 25438, 31675, 115860, 70110,
    51731, 25596, 115912, 70262, 75862, 25494, 51918, 59104, 28348, 51617, 76661, 20336, 28368,
    25542, 69987, 76718, 26017, 8545, 266584, 93267, 49482, 38856, 80405, 51929, 118667, 51636,
    8260, 1156, 245617, 218161, 71103, 102382, 20436, 8677, 185592, 79828, 20678, 80369, 92368,
    25967, 240184, 92688, 85213, 52042, 154505, 76875, 31833, 39636, 100246, 28515, 85292, 85305,
    192760, 1334, 168818, 70579, 71036, 168772, 39885, 131066, 228210, 287159, 35216, 85196,
    212075, 231933, 76821, 157501, 70822, 229223, 129689, 59977, 256034, 32343, 258829, 141259,
    206344, 49553, 71087, 52940, 47356, 91488, 79264, 70480, 9660, 52230, 33189, 85587, 185684,
    71717, 216385, 75343, 194249, 96487, 22131, 249182, 91311, 1358, 21380, 27716, 94184, 60698,
    137226, 189729, 77902, 144635, 110594, 208046, 91542, 146840, 83053, 26576, 235016, 26607,
    71400, 79888, 71435, 219447, 37326, 276315, 109449, 86352, 269303, 199579, 37408, 83664,
    12239, 166589, 112342, 107909, 12387, 61669, 32538, 81065, 4331, 105305, 143489, 203651,
    179182, 146515, 204203, 22090, 56044, 76118, 9022, 39518, 76909, 197012, 60533, 51328, 74915,
    198955, 77184, 75254, 85749, 60995, 173922, 189309, 26683, 33731, 61128, 74963, 86379, 224472,
    94228, 54763, 169339, 175645, 185885, 86458, 61621, 53824, 82016, 55131, 192866, 193366,
    46322, 214477, 46153, 246112, 55350, 78132, 56003, 55427, 79435, 151622, 4252, 79465, 249924,
    12498, 147643, 266461, 158811, 147310, 87114, 63621, 169164, 158483, 317855, 132273, 274308,
    300579, 186304, 327751, 190028, 125304, 188606, 108269, 65566, 274017, 297847, 284852, 228470,
    76373, 133043, 73456, 125700, 319221, 325372, 258065, 280897, 157133, 220426, 250561, 195434,
    239712, 195504, 238785, 184996, 7450, 287234, 177822, 90197, 130276, 327447, 215795, 31360,
    267653, 58016, 58050, 227278, 82397, 190393, 188150, 299585, 288935, 299651, 322000, 99920,
    69736, 135240]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [94354, 69957, 25256, 32213, 85119, 8141, 25267, 70037, 345, 59199, 59062, 79843, 115838, 94445,
    519, 31680, 145624, 25329, 25774, 49443, 69972, 59232, 60271, 39493, 39580, 59724, 188973,
    166664, 283505, 59497, 59696, 70943, 793, 60239, 60304, 61207, 163487, 4844, 61508, 21905,
    185789, 189179, 163176, 94461, 20573, 52688, 49523, 60124, 74848, 198743, 95213, 60072, 80210,
    54307, 104654, 107761, 75478, 41297, 77586, 138682, 274139, 73033, 87123, 103547, 92883,
    226912, 68668, 279038, 74486]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [51536, 8141, 25256, 85119, 70037, 59062, 59199, 39173, 519, 94445, 20253, 217467, 52000, 92314,
    39580, 96063, 52773, 59232, 108763, 253918, 145624, 35535, 94461, 59724, 228270, 51458, 25774,
    91168, 9078, 283505, 82251, 1693, 793, 77027, 60304, 163487, 166664, 138682, 85216, 185651,
    27397, 70778, 93364, 70943, 74848, 1652, 95213, 60072, 61203, 138504, 54307, 53002, 223506,
    11736, 54368, 85859, 40491, 213131, 104225, 185789, 75478, 41297, 277304, 87036, 107694,
    73033, 87123, 101053, 143876, 106303, 160219, 250997, 67800, 292315, 136624, 268668, 101877,
    68668, 109299, 74486]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [94354, 27266, 69957, 32213, 25256, 240045, 25267, 70037, 345, 31680, 59062, 39173, 115838,
    94445, 39580, 153979, 21128, 59232, 79843, 108763, 35878, 60271, 61203, 253918, 8656, 20573,
    39315, 793, 60304, 163487, 60623, 110670, 61508, 122623, 60124, 74848, 95213, 80210, 223506,
    21905, 41297, 80724, 274139, 77663, 287186, 73033, 103547, 280635, 235902, 161221, 226912,
    243446]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [27266, 25256, 8141, 25267, 145159, 70037, 35554, 25774, 79843, 96063, 39173, 47402, 153979,
    108763, 237458, 75941, 8407, 25600, 253918, 20573, 39580, 1693, 51458, 26419, 28822, 35535,
    74715, 129591, 27397, 93364, 9775, 184488, 39726, 172192, 174893, 10143, 61508, 91168, 185651,
    74848, 25983, 95205, 138504, 21741, 218970, 54307, 11736, 40491, 259570, 218235, 147096,
    107694, 124464, 143876, 304552, 106303, 177011, 250997, 307967, 161221, 57725, 268668, 44851,
    101877, 263398, 109299]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [74548, 8141, 20162, 32245, 20129, 115851, 35554, 35865, 25438, 70110, 25774, 25596, 51775,
    39173, 35126, 31675, 35535, 20336, 31751, 76657, 28376, 130968, 51731, 28348, 192652, 69987,
    75862, 47609, 264, 8545, 76718, 8260, 118667, 38856, 92692, 51918, 79828, 80405, 217467, 9078,
    237458, 85196, 218161, 50924, 266584, 154505, 151121, 77120, 51929, 76821, 80369, 91488,
    96063, 108763, 253918, 258829, 129591, 185651, 49805, 240184, 39636, 20678, 85213, 100246,
    192760, 91311, 25983, 185684, 9775, 52265, 32343, 28515, 50907, 198667, 28894, 1618, 32894,
    31831, 287159, 39726, 194201, 131001, 70778, 207298, 52773, 22189, 1652, 228270, 39885, 25600,
    212075, 47402, 27397, 52579, 71087, 1544, 27578, 1693, 27716, 168772, 92421, 79264, 60361,
    224402, 228909, 91168, 39580, 49553, 93364, 76118, 82251, 9022, 39518, 180366, 70579, 95205,
    75941, 228210, 9660, 52230, 71717, 138504, 74915, 189729, 75343, 146159, 121712, 38977,
    219447, 184166, 276315, 54646, 92861, 142696, 166589, 22641, 4193, 1358, 85349, 1565, 51458,
    205970, 94184, 60673, 197012, 51328, 35299, 41181, 77902, 53270, 33637, 86197, 85859, 216385,
    235016, 189314, 79888, 259570, 276498, 96151, 10670, 61128, 188321, 37326, 129912, 86352,
    94236, 172497, 180944, 86505, 13916, 112342, 40875, 143489, 203651, 12696, 22090, 61852,
    35216, 241330, 108809, 93039, 171964, 51184, 75254, 172192, 144622, 53292, 196377, 60995,
    208046, 54307, 211329, 11712, 92590, 259558, 83053, 189309, 10651, 104225, 74963, 48863,
    121515, 93628, 54755, 93647, 277304, 86912, 82020, 105121, 193366, 214477, 111586, 131519,
    56003, 151622, 12387, 124464, 61669, 152360, 4252, 51022, 79465, 147604, 102124, 186074, 4331,
    249924, 62629, 105305, 130802, 12498, 266461, 249944, 154417, 93813, 112663, 152685, 105471,
    75582, 55625, 317855, 218283, 289075, 241016, 132175, 91777, 14177, 101126, 23807, 143876,
    232652, 274308, 300579, 87802, 109162, 304552, 155428, 188606, 65387, 106303, 274017, 299162,
    106351, 172755, 287742, 193725, 177011, 207807, 113851, 307967, 185363, 325601, 114046, 95573,
    287234, 302477, 257167, 114491, 57725, 114543, 114849, 202050, 90197, 50637, 281517, 215795,
    31360, 31387, 268668, 58016, 58050, 44851, 106586, 90409, 292417, 103902, 329316, 188129,
    263398, 109299, 239140, 268123, 211815, 279038, 268270, 74304, 188234, 99920, 101592, 247846,
    69736, 150742]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [51536, 32237, 35161, 70037, 51636, 92314, 49443, 20253, 49482, 59199, 74577, 102382, 8839,
    115912, 85119, 70262, 85466, 93267, 8407, 145624, 70480, 52940, 131066, 54681, 115860, 26017,
    85305, 28534, 249182, 229223, 61203, 60533, 92527, 203554, 20436, 52042, 33189, 71103, 1156,
    70943, 1334, 47356, 21380, 85587, 77027, 26419, 77184, 146840, 53033, 94645, 185789, 86458,
    53901, 46153, 37568, 87036, 55350, 78132, 107909, 107694, 73033, 87123, 22131, 82108, 65566,
    284852, 67800, 292315, 278755, 74486]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [8090]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [27266, 32237, 74596, 48300, 145159, 31738, 79843, 81917, 49482, 70262, 8407, 95825, 102382,
    192661, 74577, 31787, 185592, 93267, 8677, 85466, 25542, 192677, 116060, 76875, 131066,
    115860, 27365, 31770, 52072, 85305, 1334, 21380, 218970, 92570, 182122, 26278, 20436, 135841,
    8587, 193976, 47356, 85587, 9478, 29478, 85749, 146840, 26607, 174893, 53033, 223664, 45884,
    100575, 37398, 86458, 53901, 61742, 49053, 204203, 62941, 13703, 29989, 103536, 22131, 125304,
    76373, 195504, 247575, 69532]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [35103, 47079, 27456, 192613, 26305, 74577, 145159, 25578, 49443, 31738, 8407, 95829, 31787,
    192677, 76721, 52848, 48560, 93267, 108778, 168714, 277499, 85561, 192661, 81917, 27365, 8442,
    31770, 193976, 21543, 145649, 207810, 246210, 207832, 182122, 96610, 104895, 102558, 8587,
    52072, 85305, 9510, 10051, 49524, 21380, 183667, 77027, 48532, 48602, 9478, 104611, 223664,
    194253, 94645, 100575, 37396, 168510, 61742, 34375, 204203, 62941, 13703, 29989, 103536,
    22131, 23781, 159028, 82108, 139758, 238701, 283976, 210355, 167726, 247575, 322608, 74486]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25267, 75789, 20202, 27266, 32245, 35554, 32237, 35865, 35535, 35596, 39173, 145159, 25596,
    240408, 93267, 118667, 76730, 79843, 25542, 74596, 69987, 70452, 266584, 8260, 8545, 31738,
    74715, 80405, 38858, 8407, 289, 79236, 35216, 21128, 153979, 39315, 39580, 70060, 20573,
    59344, 85147, 32784, 82854, 206980, 25967, 25983, 20678, 154505, 184915, 25600, 8677, 71087,
    241886, 26121, 245617, 9510, 10051, 100354, 76875, 253918, 35878, 8624, 49553, 60188, 71036,
    237483, 31833, 131066, 184488, 131001, 108763, 237458, 185651, 20700, 48448, 47356, 1693,
    104483, 198743, 241933, 46067, 100246, 198674, 36139, 60698, 146840, 194253, 51205, 21380,
    85587, 189729, 110439, 189713, 45884, 29061, 22486, 183698, 12080, 40612, 204827, 63783,
    122623, 143489, 172634, 9834, 80566, 60673, 137226, 29478, 110481, 196377, 136617, 216385,
    10121, 46291, 71435, 10143, 120526, 119037, 109449, 74963, 46124, 124872, 86352, 54763,
    116581, 86588, 46138, 40675, 214477, 46155, 189958, 232456, 55348, 147096, 107703, 206647,
    13484, 287186, 146525, 147310, 204203, 246319, 26278, 182342, 63676, 22131, 145983, 10912,
    77940, 245111, 30095, 26607, 174893, 146139, 229560, 103122, 175645, 105054, 29769, 86452,
    62173, 169352, 105060, 199579, 53807, 63266, 46322, 78132, 12345, 151618, 61669, 186115,
    12498, 37661, 263214, 49053, 97593, 12771, 83932, 4720, 274308, 188985, 132634, 33046, 125304,
    302224, 78437, 246527, 197730, 76373, 235902, 24158, 136371, 139905, 112929, 279629, 88409,
    319221, 93187, 325372, 276836, 265434, 258062, 286745, 194982, 280897, 250561, 167569, 201236,
    290557, 276989, 161221, 325601, 313583, 95040, 195504, 95573, 258356, 283976, 291616, 255464,
    277273, 44649, 265201, 215795, 31360, 82397, 58100, 211680, 298621, 315153, 211776, 78956,
    241557, 302832, 279393, 322000, 74304, 312831, 69532, 185020, 188232, 127991, 227986, 193200,
    211036, 150742]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [25256, 74548, 69957, 94354, 35161, 115851, 20129, 25438, 240045, 31680, 51731, 49482, 70110,
    115860, 102382, 154324, 28348, 1636, 345, 28368, 75862, 115838, 1156, 26017, 79828, 8656,
    70480, 60271, 51636, 185592, 51918, 80369, 168772, 76661, 20336, 20436, 256034, 231933, 85213,
    76821, 85305, 74848, 39885, 26419, 119896, 189179, 258829, 157501, 60124, 76118, 1358, 151208,
    91488, 60533, 219447, 219727, 119203, 78054, 203651, 249182, 1334, 70822, 9022, 185684, 9775,
    229223, 80210, 144635, 26683, 37326, 276315, 194286, 169339, 269303, 55924, 83664, 246112,
    112342, 274139, 4252, 107990, 266461, 179182, 157016, 208343, 105471, 183782, 181215, 250203,
    298180, 195382, 313385, 57205, 184996, 130276, 95614, 190393, 78918, 263019]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [74548, 20162, 20129, 115851, 35161, 31675, 192652, 51731, 70110, 49482, 28368, 102382, 96063,
    28348, 92688, 79828, 75862, 91168, 1156, 192661, 76657, 91488, 28894, 39644, 51636, 26017,
    52072, 193976, 192752, 47402, 168772, 192677, 51918, 20436, 85205, 80369, 157501, 77049,
    228210, 23249, 115900, 135841, 212075, 231933, 27716, 51458, 26419, 76798, 197012, 276315,
    41340, 20336, 76821, 28515, 141259, 116060, 207298, 1358, 143742, 48602, 39885, 9478, 74915,
    172192, 41205, 259570, 198105, 269303, 124328, 48872, 79737, 85186, 27397, 93364, 74828,
    76118, 9022, 185684, 205970, 287159, 59977, 138504, 218970, 11045, 144635, 110536, 129356,
    36788, 26683, 182043, 100575, 169339, 182122, 37398, 192844, 193366, 37568, 246112, 112342,
    12387, 4252, 40875, 102124, 62629, 266461, 203651, 179182, 97623, 105471, 188431, 61852,
    181215, 106303, 274017, 73456, 42726, 177011, 184996, 57725, 57768, 255436, 268668, 190393,
    247575, 263398, 322608, 268123]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [7, 35103, 47087, 25354, 35161, 94354, 69933, 25256, 102382, 49482, 25693, 60267, 76657, 28368,
    52007, 211149, 20436, 82213, 47402, 1358, 25423, 26017, 59697, 35945, 1465, 151208, 61991,
    41340, 48872, 219672, 260794, 28859, 60124, 70822, 27717, 48064, 33988, 110536, 259570, 36788,
    13043, 78054, 4019, 55363, 232571, 107990, 11500, 188431, 174063, 169796, 184241, 255436,
    17655, 130276]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [7, 35095, 20129, 47087, 69933, 31675, 20336, 96063, 115838, 52007, 192677, 228196, 256034,
    168045, 60276, 85186, 47402, 1358, 168772, 28894, 25423, 59697, 1465, 48560, 84788, 283144,
    92544, 228331, 41340, 48876, 260794, 28859, 27397, 35945, 207298, 183667, 22189, 33988, 28921,
    214180, 110536, 121712, 129356, 36788, 13043, 242034, 13205, 112342, 11500, 203651, 157016,
    231013, 103536, 188431, 174063, 139428, 274017, 106394, 142613, 272242, 184241, 57725, 183052,
    57768, 171014, 255436, 17655, 268200, 268668]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35095, 75779, 20129, 69933, 20162, 27266, 35554, 27456, 25438, 39173, 70110, 48300, 25578,
    35535, 20336, 25596, 93267, 28348, 28419, 35126, 69987, 192677, 8260, 74577, 31738, 92688,
    8545, 76657, 8531, 79843, 51918, 70273, 153979, 8677, 237458, 91168, 31770, 85186, 31787,
    108763, 108591, 52072, 8407, 253918, 193976, 49524, 70631, 217070, 185651, 8587, 154505,
    157501, 47402, 192661, 81917, 25600, 256034, 28515, 8624, 32771, 27578, 183667, 48602, 9834,
    150992, 258829, 207298, 91488, 96063, 79268, 75941, 241330, 205970, 39726, 35216, 20700,
    10051, 52579, 27716, 48560, 168772, 25983, 184488, 9478, 223664, 61545, 109449, 224078, 9510,
    27397, 74828, 1693, 28894, 22189, 51458, 231805, 157793, 11186, 121712, 22486, 208511, 41340,
    22131, 151121, 192752, 39580, 49553, 50924, 145649, 48099, 192831, 141330, 198877, 138504,
    189729, 189314, 122430, 228331, 217509, 219447, 26232, 40589, 100575, 29303, 92861, 182122,
    48872, 112259, 105237, 12387, 79465, 4331, 46415, 22759, 97623, 147341, 306285, 26278, 63676,
    108893, 70778, 93364, 116060, 47356, 1605, 104611, 35689, 35299, 48608, 85859, 50010, 53509,
    138344, 174893, 36788, 194253, 61128, 45884, 94668, 142696, 37396, 180944, 62173, 93633,
    124328, 2516, 71561, 72064, 80693, 147096, 12345, 107701, 49015, 124464, 137965, 41450, 72918,
    130802, 163995, 22787, 249944, 203651, 87078, 204203, 12781, 62941, 79737, 13703, 83932,
    103536, 4720, 316903, 245651, 87802, 139428, 132642, 328692, 311705, 109162, 125304, 192928,
    139598, 106303, 274017, 106351, 172755, 46566, 91901, 5752, 106394, 240294, 235902, 209227,
    139758, 184906, 113851, 185363, 329074, 325601, 137711, 95040, 226836, 95573, 183967, 283976,
    57725, 183052, 57768, 44649, 212429, 17655, 294395, 281517, 268668, 301484, 44851, 137119,
    187973, 101877, 104372, 273282, 167726, 90556, 292477, 247575, 193797, 115243, 323691, 263398,
    275568, 322608, 302832, 188232, 101592, 193200, 173451, 268050]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [20202, 32237, 115851, 74548, 47079, 35865, 28368, 32245, 228196, 31675, 79828, 266584, 51775,
    80405, 131001, 50907, 198667, 76875, 92421, 39885, 28921, 25542, 74715, 95829, 70452, 39518,
    185684, 228210, 235016, 74963, 86352, 143489, 141259, 71087, 1358, 21380, 1618, 9468, 74915,
    171964, 77902, 276498, 214477, 112342, 151622, 12498, 61742, 49053, 146515, 12696, 105471,
    61852, 317855, 274308, 114543, 268123, 150452]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [47079, 74548, 115851, 35865, 228171, 28368, 192613, 31675, 193, 218161, 150800, 79828, 228196,
    47609, 51775, 39885, 131001, 76721, 80369, 50907, 9808, 33988, 28921, 85561, 60361, 168714,
    82255, 198667, 39518, 48532, 92421, 60276, 228210, 246210, 145748, 86352, 25774, 95829, 85305,
    141259, 1358, 21380, 240184, 1618, 1565, 1652, 185684, 9464, 74915, 171964, 198824, 96345,
    77902, 146159, 146909, 74963, 95539, 124668, 214477, 46339, 168510, 96610, 21602, 12498,
    61742, 143489, 104895, 34375, 12696, 97683, 61852, 143876, 274308, 98774, 193725, 217383,
    184255, 286982, 268123, 74486]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [20200, 32237, 47087, 35865, 193, 228196, 39885, 131001, 198667, 20908, 33988, 110536, 25267,
    35878, 8892, 59697, 76875, 37753, 25542, 74715, 49543, 95829, 70452, 100246, 85587, 283144,
    28921, 60276, 197012, 41186, 145748, 241933, 46067, 74963, 143489, 22894, 51636, 35945,
    198674, 21380, 786, 241886, 214180, 246210, 10121, 284256, 124872, 13043, 36944, 242038,
    54927, 122623, 214477, 151618, 274139, 12498, 49053, 246319, 231013, 174002, 174063, 274308,
    208907, 285624, 16650, 217383, 184241, 184748, 171014, 321380, 268200, 195872, 298621, 228031]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [20200, 47087, 74548, 25251, 228171, 27343, 100213, 32675, 197, 233, 228196, 36372, 39885,
    70046, 47609, 9808, 33988, 110536, 51775, 425, 21119, 198779, 59697, 198667, 9561, 20908,
    236063, 85561, 104542, 91166, 49543, 168714, 80369, 1618, 9022, 48532, 216265, 41186, 40480,
    22894, 95829, 141259, 198674, 154804, 92421, 28921, 60276, 10067, 60925, 4803, 96345, 145748,
    120404, 54646, 95539, 86480, 107803, 107677, 274139, 96610, 12490, 34375, 97683, 120856,
    269332, 61852, 263887, 42198, 181322, 217383, 184241, 205578, 184748, 264589, 171014, 321380,
    195872, 265043, 228031, 74486]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [7, 31659, 58935, 75789, 35115, 20169, 25354, 8173, 32237, 94354, 115851, 27276, 20200, 59015,
    80357, 25370, 145128, 135, 118667, 38858, 184931, 51687, 76661, 33433, 203181, 184417, 25376,
    28432, 8224, 20268, 59032, 70415, 31706, 32767, 26047, 32438, 8539, 26031, 211195, 25827,
    32704, 32735, 198520, 59120, 25423, 198552, 33298, 48435, 217115, 59344, 108591, 52007, 51617,
    153995, 253918, 120010, 9051, 245617, 28859, 25618, 185651, 280072, 129302, 100368, 76839,
    198674, 9190, 754, 287522, 9328, 104483, 185641, 82448, 70693, 102680, 185695, 82911, 123813,
    45984, 185625, 82610, 188973, 888, 84873, 27717, 129316, 39882, 36139, 92394, 141248, 102907,
    59697, 151208, 151080, 48724, 198651, 191000, 156663, 154663, 21058, 110412, 1092, 59838,
    232065, 217976, 35641, 21128, 70932, 144456, 110376, 60985, 29204, 313905, 21896, 146840,
    136619, 129119, 261063, 146139, 155239, 31792, 110007, 52653, 93039, 40444, 23001, 297691,
    33802, 11135, 157780, 110715, 35925, 34031, 29593, 29415, 185701, 46265, 33762, 83436, 124211,
    108830, 137230, 206004, 185712, 29459, 29497, 100646, 11694, 259510, 26169, 10396, 26576,
    40524, 77235, 223058, 136601, 123920, 229522, 29038, 62180, 41322, 83649, 72749, 185900,
    124677, 158365, 185391, 102434, 223085, 290740, 179287, 47507, 40742, 130005, 137352, 244034,
    62728, 83330, 37164, 12991, 83407, 41628, 34012, 120698, 30119, 10494, 182281, 241401, 254093,
    53716, 12074, 29354, 2488, 189259, 13225, 224619, 173889, 313496, 48900, 29372, 297988, 3752,
    163677, 2706, 48665, 219112, 79418, 41772, 185823, 46357, 232571, 78153, 81053, 129011,
    185946, 279298, 182219, 118793, 13529, 12533, 32985, 12581, 63937, 40970, 96686, 62749,
    147310, 22836, 4419, 118626, 11593, 41534, 34393, 87128, 50312, 29403, 32417, 29966, 75577,
    46505, 158483, 269080, 185765, 123942, 186009, 86315, 83575, 213560, 31857, 97038, 232216,
    72706, 158255, 86023, 199842, 219672, 29800, 83177, 37472, 23484, 147041, 36163, 191290,
    97356, 188360, 120763, 112381, 32538, 123462, 105303, 185961, 224897, 12496, 120778, 37653,
    265588, 12565, 111847, 147271, 186243, 182383, 166844, 274308, 324087, 144741, 105807, 105831,
    196416, 30870, 169796, 125253, 64580, 33033, 222466, 186349, 5307, 314546, 310898, 186377,
    186394, 291934, 186431, 200314, 186444, 42152, 159512, 188568, 84157, 186458, 264082, 139474,
    191721, 254334, 65298, 98537, 78437, 152957, 306395, 34555, 186534, 316923, 35360, 200511,
    303900, 155460, 132855, 209160, 91909, 220160, 186566, 319687, 5764, 186576, 141880, 132892,
    184383, 27011, 15112, 109292, 159940, 159979, 42617, 15155, 253726, 305357, 65949, 176556,
    272228, 31044, 233200, 214998, 233252, 66036, 125567, 130324, 212196, 306852, 133193, 303687,
    139833, 160324, 94840, 186720, 125728, 235351, 133240, 278366, 220271, 326194, 196617, 323332,
    261199, 43107, 264271, 317569, 137644, 186896, 186931, 129757, 43239, 6513, 203793, 324508,
    136874, 56690, 176965, 187018, 187029, 43466, 299377, 50499, 197487, 140333, 187145, 133602,
    187189, 292667, 67052, 187232, 73669, 126254, 38061, 78630, 226414, 126354, 121002, 128576,
    121024, 266348, 289403, 6983, 295808, 257147, 149127, 266353, 252957, 144001, 129228, 149144,
    113672, 260007, 275195, 187289, 201547, 304734, 31229, 31232, 187372, 84501, 187416, 255064,
    323919, 251081, 57005, 218413, 130843, 134112, 223863, 89396, 238765, 211563, 190183, 187552,
    187574, 126848, 270221, 187610, 187769, 245093, 187811]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [188814, 255611, 187855, 245751, 187884, 227230, 315642, 7940, 17719, 161931]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [8126, 69957, 74523, 28296, 32213, 166046, 123723, 25334, 32245, 35161, 35596, 28307, 32289,
    25805, 277982, 25494, 36544, 49502, 79843, 185592, 108560, 102382, 192670, 188992, 28357,
    51444, 8809, 288616, 20276, 35536, 82221, 129818, 39323, 189802, 35878, 20318, 25519, 51844,
    230875, 249182, 25542, 31744, 51864, 70552, 85531, 59689, 52782, 60042, 345, 95173, 153979,
    74660, 28692, 235885, 80405, 77108, 49553, 82951, 59807, 229245, 10006, 47427, 36593, 21693,
    77165, 60180, 128237, 29087, 8448, 1033, 203330, 27680, 76118, 109973, 60153, 224220, 198743,
    189039, 61286, 31900, 28467, 82259, 95256, 213355, 48064, 243860, 145314, 165470, 60271,
    189273, 145716, 27606, 272350, 2411, 110778, 41683, 37510, 104596, 26321, 9063, 85508, 145399,
    74848, 118171, 28793, 80829, 131360, 100740, 235704, 189048, 60949, 53384, 83053, 2270,
    206765, 2300, 211240, 11164, 174893, 188311, 157928, 3540, 62159, 34167, 41352, 204843, 55131,
    236079, 61671, 62564, 97501, 96788, 41561, 30613, 190780, 63653, 12909, 112044, 22131, 1636,
    9145, 181824, 91212, 252125, 229307, 32511, 151848, 29478, 131284, 46024, 77928, 77059,
    119858, 48123, 244440, 2221, 217508, 22384, 124872, 306456, 167143, 108915, 163362, 83608,
    30334, 117063, 75501, 40612, 303787, 228983, 63797, 242055, 186034, 34224, 185905, 97246,
    93668, 13249, 276382, 27896, 152247, 4055, 83755, 62386, 263684, 12345, 83227, 151618, 12386,
    77311, 274139, 77663, 77685, 165872, 224922, 132104, 12614, 12640, 96732, 203652, 232317,
    86765, 49110, 94718, 50321, 257704, 152660, 182342, 30831, 105786, 248888, 276660, 33363,
    188985, 286088, 14456, 310174, 254269, 276599, 225496, 106060, 296142, 220075, 316107, 253864,
    152993, 321560, 319852, 46576, 198172, 326699, 94806, 191913, 196576, 144258, 225873, 325453,
    186661, 319221, 236532, 160471, 88593, 192202, 324788, 259938, 6943, 195345, 307110, 266168,
    282121, 121897, 283213, 188718, 277618, 129258, 122942, 7915, 328505, 164980, 157385, 177982]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [69930, 25256, 25267, 58966, 25462, 70132, 165421, 69972, 197997, 79223, 75862, 49482, 82789,
    93332, 80240, 228196, 36502, 52342, 20541, 82818, 82989, 110214, 240423, 189178, 121701,
    52803, 80235, 59604, 52667, 85411, 60390, 32374, 236124, 78054, 13984, 112530, 79313, 168834,
    166500, 92420, 130394, 74874, 248343, 110670, 75353, 131328, 80317, 63103, 268350, 12129,
    103000, 175777, 130521, 97547, 63507, 87114, 87174, 290896, 98728, 42658, 269854, 133504,
    133574, 126336, 126486, 243073, 215832]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [69930, 25256, 25267, 25438, 25462, 51636, 266584, 69974, 197997, 52042, 75862, 49482, 95903,
    36502, 93334, 181795, 52342, 85411, 110214, 36707, 236124, 189178, 20635, 20541, 95132, 31818,
    80235, 26347, 52667, 79695, 86141, 116827, 21783, 284795, 30095, 237815, 204203, 8407, 52803,
    92420, 74874, 138493, 110670, 75353, 131328, 80317, 268350, 78054, 97204, 214477, 103000,
    107941, 130521, 63507, 72313, 87114, 87174, 252803, 98728, 279629, 133248, 191047, 133504,
    272004, 275022, 197523, 316641, 46807, 141126, 215832]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [25242, 69930, 58966, 20218, 59073, 25462, 165423, 69974, 76745, 79223, 75862, 31764, 39263,
    95903, 197997, 228196, 82818, 21111, 80240, 33218, 20541, 20951, 120357, 52803, 52342, 32911,
    110214, 236124, 240423, 8250, 189178, 121701, 80235, 52667, 92420, 60390, 82989, 26379, 36707,
    120338, 30095, 8407, 79313, 36502, 60004, 168834, 80260, 26071, 26347, 173790, 218656, 248343,
    116827, 11017, 11728, 129833, 2304, 138352, 62011, 80317, 117023, 12108, 78054, 97204, 87114,
    4568, 83976, 324743, 290896, 323811, 42658, 126336, 126486, 89175, 229031, 319177]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [27343, 20218, 59073, 51636, 25462, 39263, 31764, 95903, 36502, 8407, 59271, 93334, 189178,
    31818, 21111, 110214, 36707, 10947, 236124, 70060, 228196, 85411, 28752, 60162, 32911, 26121,
    26379, 21781, 11017, 182019, 30095, 185195, 182236, 13669, 83074, 59767, 26347, 203383,
    110081, 138493, 248343, 31998, 33778, 116827, 40022, 11728, 13027, 129833, 131328, 62011,
    80317, 137801, 97204, 230754, 103221, 103250, 30453, 105336, 147698, 72313, 32106, 4568,
    232588, 29981, 83976, 26300, 290896, 42658, 279629, 43095, 191047, 229031, 319177, 296590,
    114849, 46807]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [35103, 8126, 25267, 25586, 32245, 35596, 35865, 35161, 32265, 25494, 70014, 20276, 35536, 391,
    51864, 79843, 29103, 51636, 108560, 59271, 39388, 31900, 188992, 95903, 39315, 153979, 108763,
    76774, 35878, 33266, 51844, 8677, 181795, 95132, 47733, 25542, 197459, 31744, 70060, 8407,
    49553, 48064, 345, 1636, 189011, 25936, 39580, 59689, 39864, 26347, 235885, 60162, 36707,
    189872, 184509, 30095, 25693, 80829, 83095, 147437, 102048, 189040, 288977, 54446, 189977,
    3540, 91212, 96083, 29478, 74938, 244440, 146116, 188311, 34167, 204843, 63797, 76275, 55131,
    147698, 271933, 34405, 213355, 1300, 138493, 168902, 37207, 206765, 10121, 77518, 131328,
    132056, 54763, 86452, 63137, 117132, 97204, 204827, 242055, 186034, 34224, 72808, 76291,
    40276, 97267, 46332, 189958, 4019, 152247, 55379, 83755, 263684, 12345, 83227, 107934, 151618,
    274139, 111099, 61671, 47798, 112423, 259671, 124804, 151762, 61792, 96788, 147351, 2913,
    72313, 152660, 182342, 112682, 22131, 14287, 174063, 105786, 188985, 218806, 87812, 14448,
    311473, 321538, 159525, 197714, 197730, 320287, 319852, 46576, 191905, 196576, 15333, 317810,
    190166, 182810, 325601, 16650, 277416, 328459, 95040, 67843, 283213, 184241, 188714, 247234,
    279831, 316641, 195622, 190214, 255281, 188770, 27126, 265201, 114849, 46807]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [25256, 32213, 69957, 32289, 28294, 8385, 20635, 28353, 49482, 304249, 85167, 173679, 266584,
    102382, 10006, 25519, 129818, 49503, 59807, 107511, 231886, 82221, 52782, 77165, 25805, 440,
    74660, 230875, 213082, 119779, 47238, 77428, 249182, 9063, 21380, 60042, 60271, 74874, 86141,
    11164, 26607, 29981, 12909, 80405, 203330, 26321, 85531, 47427, 145399, 75076, 181824, 229307,
    32511, 189273, 131284, 48123, 71312, 2270, 75353, 136778, 268350, 271079, 40612, 78054,
    303787, 41683, 237815, 37510, 103000, 107941, 167262, 63507, 203652, 86765, 62858, 49110,
    87114, 112044, 276599, 259419, 321560, 94806, 225873, 121897, 31345]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [25256, 47087, 27343, 51, 69937, 28294, 35554, 35178, 49482, 266584, 51676, 45724, 102382,
    25600, 48037, 173679, 213933, 49503, 304241, 8851, 82221, 163127, 59807, 213082, 231886,
    82259, 74660, 60267, 33778, 30066, 223959, 230875, 59767, 1693, 60042, 60533, 86141, 75353,
    440, 249182, 223838, 21380, 75076, 33988, 189273, 122318, 26607, 136778, 40612, 41340, 41683,
    63783, 83680, 237815, 244760, 78191, 179325, 63507, 62858, 49110, 47808, 81296, 190028, 14697,
    51088, 94806, 211544, 182864, 95573, 153496]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [27343, 59073, 28307, 8385, 74523, 32289, 28353, 20218, 25462, 51822, 102382, 10006, 45724,
    25519, 28499, 60267, 49502, 82221, 230875, 52782, 60153, 59807, 70487, 36680, 47236, 25805,
    82259, 21332, 21111, 60042, 77165, 77428, 110778, 74660, 28752, 138189, 33778, 11164, 29981,
    59767, 9071, 85531, 145399, 25967, 9145, 1693, 203383, 229307, 189273, 131268, 151848, 35299,
    31998, 48123, 2270, 2411, 22384, 86431, 13205, 117063, 188453, 105068, 41683, 185905, 30453,
    96528, 78191, 77311, 62673, 182236, 86765, 62858, 49110, 12909, 83074, 83976, 33363, 276599,
    225496, 106423, 94806, 42658, 144258, 266168, 121897, 213043, 247298, 212029, 129258, 122942,
    303319]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [69933, 47087, 51554, 27343, 51, 192613, 8385, 35535, 154017, 28294, 35178, 20218, 48039, 25519,
    8851, 45724, 59807, 60289, 9881, 28499, 223959, 230875, 9071, 60042, 1081, 20908, 28921,
    138189, 21119, 48051, 786, 70487, 2270, 48771, 11164, 184027, 249433, 440, 1693, 77165,
    229307, 151848, 190570, 33778, 75229, 40188, 216410, 103165, 86431, 13205, 188453, 48923,
    41683, 63783, 30453, 104784, 62396, 179325, 167262, 112445, 182236, 86765, 62858, 49110,
    235608, 47808, 124851, 83074, 130609, 228363, 109092, 293168, 14697, 315519, 121897, 182864,
    161531, 212029, 280206, 143714, 227246]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [207106, 8124, 74523, 28296, 123723, 25334, 27343, 20218, 32245, 25462, 28307, 32289, 59073,
    33218, 8323, 20276, 28499, 25494, 29103, 36544, 51864, 59550, 288620, 8809, 286, 51444, 49502,
    95903, 39263, 36502, 123760, 8407, 31764, 679, 189196, 189178, 31744, 20318, 25519, 228196,
    39323, 25542, 31900, 82221, 32385, 39591, 80260, 85531, 1033, 21111, 39864, 82949, 21693,
    10006, 345, 28463, 29087, 8448, 21332, 25693, 165699, 28692, 77165, 9260, 32911, 110214,
    120322, 10969, 95256, 60004, 120357, 59689, 36593, 26347, 84828, 28752, 20908, 31939, 77017,
    26379, 165470, 60267, 120338, 248775, 216306, 27606, 53384, 182019, 20531, 104596, 213355,
    224125, 74848, 118171, 9401, 224220, 243860, 229245, 21296, 36707, 102709, 249780, 71761,
    189273, 29478, 10911, 11679, 10947, 60949, 110418, 222715, 30095, 11164, 110778, 157928, 3540,
    41683, 63797, 147351, 147698, 26325, 9071, 25967, 27680, 1636, 26361, 9145, 203383, 110081,
    28793, 36680, 145592, 131344, 100740, 151824, 235704, 248343, 50198, 11017, 189282, 11728,
    129833, 304932, 188311, 2411, 62159, 117023, 131639, 276382, 124429, 131708, 62546, 62566,
    62673, 182236, 41561, 30613, 29981, 83074, 59767, 85508, 128237, 26408, 138189, 91212, 151803,
    224520, 131268, 151848, 31998, 116827, 40022, 77928, 53309, 48123, 244440, 2270, 2300, 2304,
    29251, 103122, 167143, 137007, 163362, 132056, 104992, 36976, 169352, 117063, 86465, 2522,
    75501, 185195, 100856, 61620, 34167, 12108, 97195, 97204, 230754, 103250, 30453, 104785,
    96497, 30495, 37575, 152247, 12345, 83227, 22696, 111099, 77685, 23581, 83268, 260530, 12614,
    97491, 96732, 12781, 232317, 4568, 232588, 138879, 37855, 83976, 37856, 125164, 30831, 33363,
    329335, 276599, 194581, 290896, 296142, 220075, 323811, 172743, 94288, 106423, 320287, 316404,
    289234, 33071, 308675, 15279, 42658, 56219, 319221, 15644, 125900, 137973, 88593, 233486,
    6612, 194982, 259883, 191047, 203869, 170539, 88689, 247028, 32643, 275095, 31190, 67377,
    31212, 281551, 290023, 229031, 283213, 296590, 300006, 255281, 46683, 277618, 129258, 189647,
    122942, 68431, 177982, 17900]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [69957, 25246, 277982, 35161, 165423, 197997, 32213, 69974, 31680, 35596, 192670, 483, 79843,
    20488, 189802, 20951, 74660, 60042, 189039, 35536, 77108, 79313, 188992, 230875, 207915,
    121701, 224146, 217213, 60153, 96105, 77059, 143792, 240423, 61098, 193366, 158102, 49110,
    32106, 8250, 52679, 168834, 203330, 47427, 26071, 109973, 48064, 59807, 60180, 181824, 80829,
    173790, 131360, 124239, 272350, 111387, 37382, 30334, 204843, 13249, 274139, 61671, 77663,
    96788, 94718, 50321, 324743, 125210, 310174, 198172, 128574, 307110, 89175, 141126]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [35103, 8096, 25267, 25246, 69892, 277982, 32213, 35596, 244573, 230875, 35536, 74660, 49553,
    60042, 35161, 188992, 108560, 48493, 79843, 189039, 153979, 60153, 83095, 129356, 102564,
    77108, 786, 37207, 13205, 48923, 3845, 147201, 96788, 62858, 49110, 228363, 188985, 319852,
    321963, 144258, 212029, 114849, 46807]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [8096, 69892, 25246, 8182, 69974, 277982, 32213, 64, 219211, 74695, 192670, 31680, 483, 74660,
    230875, 77108, 79313, 207915, 121701, 9715, 93553, 8250, 45724, 51887, 20951, 59250, 59282,
    224146, 77825, 96105, 77059, 143792, 129356, 158102, 32106, 20488, 109950, 52679, 36560,
    45796, 31916, 1155, 36484, 109973, 786, 9881, 124576, 22960, 116381, 129724, 240423, 289035,
    37382, 30307, 13205, 266088, 48923, 13249, 105336, 147201, 156707, 232322, 287701, 321963,
    226041, 125907, 284477, 212029, 329181]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [35103, 8096, 25267, 20106, 25246, 8182, 69892, 51554, 35596, 35536, 244573, 10026, 35161,
    48493, 39570, 83095, 96105, 102564, 20951, 1155, 786, 9715, 60162, 82677, 22960, 35337, 48923,
    158102, 147201, 62858, 287701, 106407, 321963, 212029, 260923]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [35103, 69892, 207106, 74523, 51554, 27343, 35596, 25267, 39173, 32289, 28307, 35161, 70014,
    20276, 35536, 51822, 20218, 25462, 48493, 244573, 28718, 28499, 51864, 207915, 36502, 29103,
    45702, 25519, 59271, 82677, 47236, 102564, 8407, 59858, 138189, 10006, 9881, 228196, 207714,
    28692, 786, 20908, 60289, 39580, 48064, 9260, 25494, 20983, 21693, 1636, 1081, 77165, 36707,
    74938, 83548, 41221, 30095, 129356, 59767, 26361, 45776, 60162, 83095, 71761, 2007, 11164,
    2411, 72064, 147351, 62858, 147698, 29981, 21332, 21119, 9071, 35945, 45967, 203383, 229307,
    248343, 35299, 146724, 72532, 109428, 107607, 31998, 2213, 37207, 2270, 182019, 188319,
    259143, 40540, 3540, 185845, 163362, 35337, 132056, 199529, 34115, 104992, 86431, 34159,
    13205, 188453, 105068, 75491, 61620, 34167, 48923, 97195, 97204, 41683, 29814, 34224, 97244,
    249873, 94701, 107649, 249385, 3845, 287112, 72808, 30453, 104785, 46332, 175504, 213153,
    62673, 147201, 12614, 156804, 182236, 2913, 235608, 34405, 83074, 83976, 228363, 42047,
    105864, 125247, 238094, 164354, 94302, 46576, 33071, 15279, 42656, 167012, 126650, 182842,
    136165, 34731, 188697, 188714, 258980, 293543, 126832, 275407, 300006, 255281, 247298, 46683,
    27126, 212029, 114849, 303319, 227246]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [8096, 32245, 33218, 20106, 192613, 35865, 49502, 108763, 39323, 31744, 59250, 175166, 49553,
    129833, 31900, 188992, 76774, 32385, 48771, 108560, 196920, 82221, 25693, 131105, 9145,
    189039, 36680, 77430, 110778, 39591, 80260, 213355, 249780, 100740, 147437, 29478, 244440,
    103250, 111060, 96732, 327687, 33363, 188985, 319852, 317810, 182810, 296590, 277096, 213043,
    190214, 114677, 122942, 46807]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [69933, 51, 20106, 35865, 192613, 224078, 230875, 150, 59250, 39315, 35178, 118932, 108763,
    217047, 175166, 49553, 39901, 76774, 110290, 59689, 48771, 153979, 9715, 28921, 48039, 213355,
    48051, 1693, 138493, 61224, 244440, 122529, 32026, 103165, 54763, 172059, 48876, 204843,
    184027, 249433, 116688, 49110, 188985, 144259, 317810, 260055, 182810, 283213, 182864, 182880,
    195622, 307987, 190214, 323015, 280206, 46807, 236872]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [8182, 8096, 25246, 8124, 20106, 8153, 192613, 33218, 49502, 32385, 82221, 1155, 1318, 1449,
    10026, 48771, 21451, 77430, 244440, 100856, 20531, 70150, 59250, 80260, 213355, 9401, 9715,
    36680, 26419, 249780, 100740, 22960, 35689, 96105, 48123, 32026, 22540, 111060, 5123, 208429,
    195440, 114677]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [25251, 20144, 69933, 8153, 8124, 51, 20106, 49502, 10026, 35865, 35178, 20812, 153979, 217070,
    32385, 21451, 39901, 59689, 1449, 28921, 36680, 48771, 48039, 80260, 217213, 39541, 9401,
    100740, 61224, 96299, 96105, 41296, 40611, 48876, 103250, 96732, 130023, 49110, 208429,
    278244, 216972, 182864, 182880, 185478, 323015, 46784, 46807, 236872]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35103, 25267, 47087, 75779, 35113, 69933, 35865, 35161, 35554, 51, 35178, 27276, 20200, 25775,
    51585, 25578, 35596, 27343, 93267, 25586, 25515, 35535, 76657, 33433, 203181, 192661, 118932,
    51636, 79172, 203160, 45724, 407, 59170, 59271, 223959, 224078, 32683, 79843, 48039, 153979,
    70452, 35207, 70060, 74596, 8407, 540, 49514, 123771, 181811, 206980, 95903, 95703, 49461,
    8677, 181795, 8851, 35878, 109906, 248211, 306330, 35614, 230875, 92796, 60276, 49567, 59642,
    28894, 168045, 48602, 9834, 33988, 36139, 1300, 84865, 48089, 20908, 70487, 174839, 236929,
    116108, 173700, 168445, 95946, 59697, 70701, 786, 104483, 189856, 145378, 48051, 49524, 74828,
    47356, 27717, 48720, 32771, 48064, 82936, 28812, 33679, 60335, 181866, 9510, 27397, 120077,
    45980, 39580, 48560, 45932, 25756, 96083, 181919, 172301, 96229, 45884, 10704, 46124, 35991,
    91443, 100575, 208100, 35945, 50143, 40384, 181971, 107607, 189729, 75229, 110536, 39943,
    194253, 120018, 146995, 29303, 29423, 96276, 283530, 72532, 60891, 60554, 60925, 207832,
    100646, 74938, 2221, 288977, 241915, 136246, 174872, 174893, 146116, 129867, 182086, 182096,
    29038, 80637, 47766, 120526, 229560, 188453, 180969, 72064, 2530, 63783, 2633, 72097, 72808,
    120750, 87290, 55337, 46368, 243919, 83755, 47690, 97623, 199736, 62858, 46172, 27644, 123473,
    151378, 49999, 109430, 3415, 237064, 119128, 96955, 138029, 34115, 182122, 183698, 13205,
    105068, 117117, 92867, 117132, 13795, 12080, 48872, 41664, 30396, 182073, 230506, 124429,
    63309, 63321, 261649, 4019, 191362, 4055, 147096, 40780, 109005, 111145, 117373, 12448, 77714,
    185410, 263210, 112445, 163995, 11500, 263164, 49027, 76310, 104869, 35742, 62749, 112637,
    158811, 213629, 182236, 231013, 29937, 121649, 232317, 121837, 49110, 34393, 224978, 182342,
    47808, 216301, 119089, 77550, 13043, 208450, 219625, 103165, 185845, 86431, 105054, 86452,
    223682, 63137, 96463, 41340, 105098, 63796, 86588, 237805, 30453, 224744, 41403, 46332,
    232456, 158626, 239443, 34325, 36031, 13484, 41450, 100951, 96668, 40902, 246319, 2913, 41104,
    188431, 278244, 311411, 174063, 42003, 182384, 14377, 14543, 246452, 273550, 292708, 152841,
    321538, 33046, 194580, 311705, 139464, 315463, 326365, 191737, 81385, 241724, 314337, 296556,
    182518, 35360, 164354, 182531, 182559, 320283, 15089, 78477, 182647, 249247, 144259, 214998,
    218856, 182716, 182729, 307090, 182746, 182790, 312989, 182810, 276989, 181322, 325601,
    315336, 326123, 217383, 315519, 233857, 95040, 182864, 279805, 182880, 184241, 299460, 215502,
    260087, 182911, 182922, 182931, 182953, 306381, 49714, 16986, 182986, 279842, 149319, 210102,
    321628, 183052, 57768, 312007, 285083, 320340, 312764, 291624, 320352, 46683, 171014, 277256,
    255436, 255440, 292355, 212029, 49280, 256416, 188814, 321380, 44649, 212425, 263560, 48240,
    34832, 17655, 280206, 188819, 190275, 114889, 36083, 7940, 255687, 268200, 195872, 157329,
    215780, 227246, 17772, 121247, 17935, 234289, 184354, 187973, 197869, 101290, 183129, 18187,
    316439, 90556, 183183, 287396, 18486, 278983, 127527, 183242, 292477, 183264, 327083, 247575,
    18761, 270783, 162516, 115243, 44965, 213864, 183322, 255889, 227586, 216053, 46885, 122984,
    196834, 322608, 18992, 241165, 302832, 101503, 99648, 275652, 99708, 307677, 286355, 165332,
    183411, 288904, 45375, 185492, 202980, 247823, 183427, 188232, 183452, 183468, 306213, 127945,
    273445, 127983, 19731, 203037, 298993]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [211843, 19864, 163060, 268721, 183542, 47577, 327462, 150762, 268050, 293998]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [7, 28294, 31659, 38858, 69937, 145128, 32237, 8173, 8189, 115838, 150, 35536, 20276, 49503,
    20812, 211195, 102343, 28432, 51828, 32767, 240072, 240408, 52132, 108763, 52007, 25827,
    253918, 39315, 175166, 76730, 25600, 245617, 28859, 440, 145505, 231886, 76875, 79236, 198520,
    25423, 76837, 1092, 213933, 48448, 203403, 21332, 21128, 75084, 1693, 85587, 923, 28921,
    29450, 80825, 83095, 146884, 71065, 185701, 147437, 218726, 33776, 184509, 30095, 189977,
    77524, 36788, 109564, 33762, 185712, 145983, 50984, 206782, 146139, 48927, 204843, 76275,
    37473, 103299, 260794, 108041, 76321, 10051, 82448, 32495, 138493, 35689, 185078, 26452,
    10121, 3486, 95491, 93603, 136778, 124286, 81983, 2488, 119203, 34192, 185900, 100907, 122623,
    86570, 13284, 104784, 285323, 3984, 23551, 259083, 47507, 232571, 188360, 4126, 179325, 22659,
    4182, 111772, 186115, 12496, 37653, 46431, 12565, 49053, 61792, 147310, 12706, 204203, 61824,
    86783, 63583, 152660, 208410, 4720, 87596, 245651, 274308, 235978, 232719, 312475, 188985,
    125253, 185538, 84053, 302686, 275758, 159525, 318874, 98382, 65298, 78437, 197714, 274031,
    138058, 272606, 15333, 80069, 16650, 73895, 223863, 283213, 89390, 184322, 184720, 307204,
    185237, 255281, 187610, 153496, 149540, 187815, 243412, 68341, 265201, 31402]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [74524, 58935, 135, 115851, 32245, 8126, 25354, 94354, 145138, 51676, 59032, 266584, 26017,
    70086, 51844, 163127, 345, 391, 122021, 153995, 569, 173679, 60130, 110343, 25542, 8523,
    85168, 33603, 60698, 3546, 26047, 185651, 39759, 59689, 110322, 86141, 216385, 75353, 95132,
    70870, 39856, 102838, 52752, 9328, 80566, 84855, 32845, 97184, 219672, 104756, 184027, 185391,
    63231, 62396, 12345, 107703, 151618, 244034, 96686, 22836, 246187, 290140, 159121, 169796,
    319852, 278712, 184996, 57725, 183060, 114686]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [74524, 20129, 65, 39173, 8126, 123733, 28419, 197, 145138, 222343, 163127, 122029, 51676,
    70086, 910, 184935, 237458, 391, 110343, 75887, 25542, 569, 82854, 9881, 233, 95132, 185651,
    85168, 60130, 843, 241886, 185344, 70870, 21119, 52752, 33607, 102386, 110322, 84855, 224520,
    75353, 41033, 41065, 8545, 47402, 35253, 39856, 118171, 183667, 25983, 84788, 214180, 249779,
    22214, 86141, 240983, 48771, 32845, 121712, 123121, 242038, 93471, 34190, 112259, 97184,
    184027, 63231, 103294, 63340, 151618, 61686, 249433, 244034, 96686, 87058, 183768, 246187,
    103536, 125213, 286117, 183967, 114686, 285701, 57827, 90284]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [20169, 58935, 20218, 135, 115851, 154017, 123733, 51687, 192613, 8126, 94354, 51554, 26031,
    184935, 153995, 59032, 77165, 82965, 110343, 118539, 26047, 185651, 21119, 235885, 1081,
    110322, 138189, 888, 102907, 9071, 185695, 39882, 229307, 224520, 22214, 41683, 86765, 95132,
    59689, 9881, 235704, 48771, 199058, 261516, 3546, 29593, 242038, 173889, 83649, 34163, 184027,
    185391, 147041, 40276, 244760, 12345, 62514, 105303, 185961, 249433, 244034, 22812, 96686,
    131771, 22836, 40378, 124821, 41507, 11593, 269080, 324087, 125213, 132291, 169796, 186534,
    185434, 186566, 42617, 16864, 273028, 57725]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [135, 8277, 228171, 123733, 25251, 39173, 197, 51554, 198462, 45702, 70086, 910, 59032, 184935,
    118539, 33603, 390, 569, 185651, 82854, 39820, 185695, 241872, 110343, 121645, 233, 8523,
    25936, 9071, 110322, 9881, 41186, 185344, 85168, 1081, 236052, 224520, 3546, 41065, 39759,
    21119, 173773, 59689, 183667, 168071, 25983, 135327, 249779, 22214, 4803, 145748, 48771, 2390,
    32845, 76256, 261516, 154715, 122551, 173889, 83649, 184607, 313496, 93685, 184027, 147041,
    55364, 107703, 105303, 249433, 244034, 96686, 41033, 40378, 48700, 12821, 269080, 164172,
    125213, 109659, 184678, 274591, 308634, 42617, 88130, 309659, 183967, 138092, 49263, 114686,
    134618, 255610]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [28294, 65, 25251, 8124, 20129, 184038, 75811, 70046, 69937, 8173, 145128, 228171, 39173, 233,
    184054, 115838, 95140, 211195, 390, 28348, 70086, 51828, 184422, 52132, 197, 27456, 184925,
    8892, 20276, 35536, 108763, 237458, 569, 253918, 80386, 35126, 184935, 25600, 185651, 70870,
    231886, 20812, 79236, 36476, 183667, 1693, 82854, 110322, 213933, 74641, 25827, 85168, 9808,
    28921, 94160, 8545, 76837, 96063, 910, 110343, 95929, 1481, 118171, 1605, 9881, 216265, 28928,
    228196, 49543, 108893, 47402, 154804, 9118, 145649, 103095, 121645, 36200, 180383, 10798,
    240408, 31787, 8523, 100412, 10051, 33607, 1092, 100314, 47984, 9478, 4803, 41186, 223664,
    32845, 146942, 22486, 184027, 103294, 39520, 21119, 9232, 35253, 47427, 168772, 25983, 231805,
    45836, 224520, 22214, 35689, 138504, 145983, 80844, 29497, 33776, 169236, 184509, 40480,
    40188, 77532, 240993, 11292, 109449, 81983, 36944, 184524, 48927, 76275, 103299, 4071, 40935,
    147224, 97521, 41469, 183768, 41033, 154417, 204203, 37753, 4720, 48448, 173773, 84788,
    249779, 46265, 109564, 145748, 48608, 122505, 50984, 240983, 48771, 206782, 261516, 121712,
    129356, 241948, 26683, 184458, 95491, 136778, 11946, 122551, 71511, 237073, 37396, 71561,
    97142, 184607, 112259, 32959, 97184, 234976, 41733, 93685, 287110, 37473, 122623, 86570,
    13284, 48646, 3984, 23551, 185823, 47507, 244762, 108972, 179325, 22659, 49004, 107964, 46415,
    240459, 12490, 13516, 32985, 249433, 30581, 13564, 96686, 33942, 61792, 147310, 158460,
    174002, 22894, 146580, 120856, 103536, 164172, 49677, 125213, 188985, 185542, 139598, 184678,
    174109, 23952, 108291, 46566, 91901, 98890, 88130, 308248, 170899, 183926, 185363, 322359,
    283213, 309659, 226844, 89424, 184322, 184748, 307212, 184758, 183967, 138092, 51145, 153496,
    149540, 114686, 306467, 201992, 255610, 243412, 68349, 285701, 278780, 90284, 38341, 58114,
    227344, 320785, 184271, 101952, 90821, 45241, 118017, 183399, 101621, 100154]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [20162, 74524, 31659, 58966, 198462, 28432, 51676, 20350, 183657, 256034, 47118, 145138, 217070,
    52007, 276702, 28859, 9134, 923, 131099, 38798, 111304, 69986, 28419, 425, 440, 85186, 52579,
    85587, 100611, 70631, 83095, 75353, 46067, 23151, 33747, 63231, 22131, 25423, 198779, 102386,
    150992, 26452, 86141, 96345, 10121, 108854, 123121, 62173, 34190, 34192, 63340, 63897, 61686,
    49053, 87058, 109502, 246187, 208907, 84053, 274031, 49182, 93964, 294395, 268668, 101247,
    104372, 90537, 251492, 185024, 74486]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [20162, 74524, 31659, 25438, 198462, 320, 47609, 20336, 183657, 47135, 47118, 145138, 70273,
    48532, 276688, 8448, 217070, 9134, 425, 168714, 85561, 38798, 48863, 69986, 25921, 198779,
    52579, 93360, 100611, 131099, 39726, 104542, 111304, 34190, 4484, 72378, 95829, 48554, 27552,
    102386, 150992, 241330, 26452, 86141, 96345, 146159, 108854, 62173, 191477, 63340, 105237,
    49015, 61686, 87058, 109502, 97683, 246187, 98597, 93964, 288628, 134618, 268668, 104372,
    210510, 263398, 228814, 153956]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [135, 51554, 8277, 28432, 198462, 190551, 116016, 217070, 52007, 25423, 32767, 276702, 69986,
    85186, 9071, 923, 38798, 146187, 111304, 198520, 8448, 236052, 131099, 29450, 33619, 166493,
    181511, 1931, 83095, 23137, 241389, 100851, 83825, 40378, 269080, 39759, 85587, 135327, 39733,
    218685, 26452, 96345, 3235, 100637, 10121, 2390, 146159, 3546, 46067, 231486, 30251, 108612,
    34192, 2554, 63761, 12218, 147041, 296866, 263820, 260794, 49053, 158824, 41065, 96824, 48700,
    12796, 82141, 30799, 98102, 274031, 80069, 288628, 134618, 101247, 90537, 185311]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [27250, 20162, 25438, 51554, 8277, 198462, 47607, 20350, 173, 47135, 47118, 116016, 190551,
    52007, 183657, 8448, 168714, 9071, 48532, 298, 425, 479, 123137, 198779, 9134, 38798, 181511,
    111304, 48863, 91138, 69986, 25921, 52579, 100611, 923, 27530, 150992, 33619, 85561, 39726,
    83095, 95829, 25423, 217070, 9296, 48554, 39664, 1599, 85587, 218685, 3140, 181940, 96345,
    3235, 274246, 53492, 146159, 46067, 241389, 108612, 34190, 34192, 109544, 61751, 263820,
    87058, 48700, 98031, 82141, 30799, 288628, 328655, 134618, 210283, 228814, 153956]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7, 20144, 20106, 25251, 20218, 135, 145128, 31659, 32289, 39173, 228171, 8173, 150, 20276,
    35536, 45702, 51554, 198462, 8473, 33510, 145257, 118539, 20812, 20707, 217070, 102343, 51822,
    184935, 32767, 241872, 173681, 20416, 25423, 1081, 77165, 910, 10026, 8448, 8986, 82965, 9808,
    39882, 888, 21128, 1092, 33320, 115838, 48448, 1481, 45967, 923, 138189, 9881, 173720, 46241,
    33762, 83095, 46024, 39759, 39901, 1220, 29450, 224520, 4803, 3429, 30095, 29583, 62180,
    244034, 46431, 260794, 41065, 25936, 21119, 9071, 20991, 52653, 135327, 46257, 1931, 32495,
    22214, 3199, 151400, 145975, 33776, 48771, 34031, 10480, 2390, 185104, 123920, 146159, 154715,
    71563, 41296, 173889, 83649, 313496, 34163, 40611, 34192, 48927, 185900, 3785, 13237, 169085,
    97244, 249873, 3845, 287112, 184027, 166782, 13284, 147041, 40277, 62340, 103381, 188360,
    61725, 182219, 72948, 105303, 33927, 224897, 128381, 12490, 111772, 12565, 22812, 76321,
    40378, 48700, 41507, 12821, 12837, 22894, 32576, 269080, 159089, 232659, 208832, 64557,
    185538, 167479, 14655, 179428, 257902, 159525, 317122, 32608, 326082, 274591, 186566, 308634,
    42617, 15155, 272606, 80069, 238743, 275276, 135655, 185478, 149540, 17430, 283319, 323015,
    134612, 315642]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [20169, 115851, 207106, 32237, 154017, 32438, 185651, 70014, 33546, 108763, 94354, 25376, 8655,
    76774, 39315, 76837, 26361, 175166, 9674, 1693, 229307, 25827, 235885, 203291, 26031, 10051,
    102907, 59689, 109564, 10121, 228396, 29368, 41683, 76275, 26885, 62546, 46387, 185961,
    186115, 169636, 96686, 86765, 188985, 169796, 64580, 302686, 275758, 166939, 318874, 65298,
    65359, 186534, 274031, 188636, 15279, 283213, 255611]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [92292, 69937, 298, 207106, 154017, 32237, 390, 108763, 39315, 79236, 33546, 76774, 76837,
    218685, 240408, 52132, 183637, 175166, 229307, 51828, 47180, 569, 71065, 173773, 39685, 39820,
    103095, 41186, 185358, 39599, 39664, 10051, 109564, 48112, 40480, 206782, 189977, 12218,
    219472, 120856, 139404, 98102, 109659, 302686, 318874, 65298, 184678, 274031, 94801, 201583,
    283213, 309659, 153496]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [74523, 69892, 20169, 8157, 28296, 115851, 207106, 390, 59858, 32237, 94354, 51864, 25827,
    183637, 36502, 49571, 70957, 26361, 1693, 235885, 39820, 229307, 26031, 39664, 82417, 1673,
    128989, 40480, 207421, 119107, 228396, 61620, 97195, 29368, 12218, 96686, 197609, 120856,
    41167, 312392, 169796, 64580, 238094, 305972, 274031, 188636, 15279, 134112]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [32270, 92292, 27254, 28296, 207106, 8157, 154017, 298, 390, 183637, 569, 107502, 70957, 91483,
    59858, 229307, 49571, 109564, 185358, 185196, 427, 33546, 82782, 39664, 10051, 39820, 157595,
    128989, 203291, 249779, 48112, 118692, 206765, 40480, 207421, 219472, 62546, 120568, 197609,
    223467, 304340, 94801]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [20106, 28296, 25251, 8124, 75811, 70046, 135, 51554, 69937, 198462, 228171, 39173, 8277, 298,
    59051, 35536, 118539, 115838, 102343, 95140, 20812, 47302, 8892, 184925, 95478, 27456, 390,
    217070, 48436, 52007, 190551, 25423, 217560, 116016, 168703, 69986, 79236, 35126, 184935,
    8448, 108755, 231886, 240408, 569, 183637, 39599, 39664, 183667, 108893, 9071, 1481, 75084,
    96049, 910, 213933, 228196, 49543, 50743, 25936, 71065, 32795, 50826, 9808, 33320, 9881,
    38798, 181511, 85677, 100412, 9296, 123137, 1693, 85587, 1605, 33603, 27530, 236052, 122040,
    888, 33619, 212317, 79963, 9478, 1931, 2207, 46314, 146942, 11292, 427, 39520, 10051, 27673,
    47427, 168772, 923, 128989, 36200, 95929, 47984, 21508, 77395, 83095, 224520, 41186, 80844,
    33776, 94513, 48112, 3429, 206782, 32845, 146187, 240993, 168999, 253991, 41274, 184027,
    37473, 46431, 260794, 21119, 35253, 48448, 39901, 173773, 168071, 154804, 39820, 48588,
    135327, 39733, 231805, 218685, 10288, 4803, 145983, 120452, 168292, 40480, 40188, 146159,
    206798, 241389, 40602, 108612, 224456, 32026, 36958, 144527, 48646, 48665, 40935, 61751,
    97521, 41469, 41065, 40378, 12821, 269080, 39759, 9232, 1081, 216265, 137052, 249779, 109564,
    3140, 60763, 22214, 138504, 50984, 291315, 11164, 2390, 76256, 261516, 46067, 231486, 241948,
    10777, 121516, 93603, 100793, 237073, 29328, 184565, 117090, 185196, 100851, 71561, 41296,
    78044, 184607, 40611, 34192, 2554, 48927, 109544, 12218, 193477, 147041, 40277, 23551, 55399,
    96559, 179325, 22659, 122138, 72948, 46415, 117399, 12490, 111772, 204948, 221785, 32985,
    263820, 111927, 158824, 48700, 295236, 93511, 192906, 22894, 37755, 120856, 30799, 98102,
    188985, 257902, 159525, 291543, 200479, 184678, 98631, 311751, 46566, 93944, 15155, 98890,
    88130, 288628, 31233, 183926, 185363, 137704, 322359, 309659, 126831, 183967, 153482, 17428,
    153504, 187815, 49263, 283319, 323015, 134618, 31323, 270431, 210283, 101247, 98963, 18249,
    320785, 99432, 328424, 184288, 288561, 24934, 90821, 322270, 216115, 45376, 204059, 271199,
    28245, 222590, 285160, 192531, 100037]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [7, 92292, 31659, 27254, 20144, 184054, 20129, 145128, 145257, 185651, 20276, 85168, 76837,
    110322, 8173, 8473, 211195, 52132, 51828, 103095, 25827, 121645, 46024, 30095, 94160, 20416,
    39882, 32495, 173889, 34163, 249873, 244034, 96686, 41507, 12837, 4720, 274031, 42617, 80069,
    283213, 153496, 255610, 247427]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [65, 27254, 184054, 8173, 47607, 183657, 20129, 20350, 154324, 145128, 184422, 491, 211195,
    36380, 80386, 479, 85168, 103095, 110322, 20276, 95829, 94160, 52132, 185651, 20707, 25921,
    47210, 1673, 121645, 190706, 207421, 26683, 48863, 38836, 141598, 296866, 96686, 4510, 91138,
    48554, 47402, 184095, 118171, 1599, 145649, 84788, 1092, 110343, 28928, 169236, 184505,
    274246, 249399, 22486, 95491, 81983, 71511, 97142, 41733, 76275, 96627, 97422, 30581, 33942,
    4720, 98031, 139598, 49182, 121890, 328655, 184758, 201992, 33174]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [7, 92292, 31659, 207106, 27254, 32270, 20144, 20218, 145128, 20276, 145257, 59858, 8173, 8473,
    21130, 30095, 207421, 20416, 479, 91483, 173681, 39882, 203291, 29450, 118692, 34163, 128381,
    244034, 4510, 12837, 292595, 42617, 44511, 247427, 215761]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [92292, 20144, 27254, 32270, 20350, 184054, 20129, 69956, 27283, 8223, 184422, 154324, 491,
    185651, 85168, 95829, 94160, 20707, 25921, 203291, 2277, 91138, 59032, 70183, 33546, 479,
    48346, 47210, 96021, 46024, 207421, 26683, 38836, 296866, 4510, 36380, 163158, 992, 184095,
    198708, 21368, 91483, 1488, 145649, 77165, 39882, 120404, 118692, 10569, 74968, 48863, 173889,
    34163, 3692, 41733, 97422, 4387, 117419, 23642, 12796, 12837, 101035, 276409, 65561, 42617,
    247427, 215761, 202635, 288157]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 0, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (4,0,4) (7,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (4,0,4) (7,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (4,0,4) (5,7,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (4,0,4) (5,5,8) (1,1,0) R08.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (4,0,4) (7,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (4,0,4) (7,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (4,0,4) (5,3,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (4,0,4) (5,1,8) (1,1,0) R08.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,7,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,5,8) (1,1,0) R08.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,3,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,3,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,1,8) (1,1,0) R08.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,1,4) (1,1,0) R08.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (4,0,4) (7,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (4,0,4) (7,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (4,0,4) (5,-1,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (4,0,4) (5,-3,8) (1,1,0) R08.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (4,0,4) (7,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (4,0,4) (7,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (4,0,4) (5,-5,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (4,0,4) (5,-7,8) (1,1,0) R08.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-1,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-3,8) (1,1,0) R08.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-1,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (4,0,4) (3,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-5,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-7,8) (1,1,0) R08.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-3,4) (1,1,0) R08.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (4,0,4) (1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,7,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,5,8) (1,1,0) R08.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,3,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,1,8) (1,1,0) R08.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,7,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,5,8) (1,1,0) R08.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,3,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,3,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,1,8) (1,1,0) R08.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,1,4) (1,1,0) R08.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-1,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-3,8) (1,1,0) R08.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-5,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-7,8) (1,1,0) R08.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,-1,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,-3,8) (1,1,0) R08.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-1,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (4,0,4) (-5,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,-5,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (4,0,4) (-7,-7,8) (1,1,0) R08.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (4,0,4) (-3,-3,4) (1,1,0) R08.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (4,0,4) (-1,-1,2) (1,1,0) R08.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (4,0,4) (0,0,1) (1,1,0) R08.union 0 :=
  done0

end Sun273568.Quad.Geo3.R08.PosZ
