/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R04Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R04.PosZ
/-- Packed bitset 0 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask0 : Nat := sunMask% [
  "767f66744f46f44ff4f45f46644f4c445f6cffffffcccfcccccfcccf6f4f6f6f6ececfce5f4f44fffffff4",
  "ffff5f5f7565ff4fffffff76f6fe74f4d654fff4d5ffd675f4de74f4f4fffffffcffdcdcfdfcdff5d67fff",
  "fefefefe54f4d4fffffff5f4df5ff5d5f4f6dfffffff777777755f57555fff555f5fffffff55577dffffff",
  "dddfdddddfddffffff7f7f7fffffff55f755ffffff555f5fffffff555f5fffffff67ff6f75e44f47efff47",
  "ff5f67e4cf45ecefffffffcdffcfcdffcfcfe44f6fef6fcfeccf5fe44ffffffff5f44f5ff5dfc5f45fffff",
  "ff6776e6744cc6666ff6445fc66c44cc4444e4ffffffcccffceccceccf65e46f6feeg18/44f4cf5f55d564",
  "44cg115/7f77777cc4764c4ff5fffffffc446ccc4466ffffffcccfecfecdfccf64646f6f6fceccecde4474",
  "ffffff4c556f5f5575g18/76f4474ffff466ff4677f5ff46f4e4ffffffceffcfcefccccfff447fff7fcffc",
  "cf57f44fffffff46f4ff5ff75546f4g14/7545f6f44ff454fff66444fc446cf4g18/cf64f4efeffeffffff",
  "dccdffffffff5f55ff7f55f5f4c4fffffffffe76f6f544f6c44ff5c45ff6e4c5fcf544f4ffffffdddffdcc",
  "ccfcdf75f5ff7fffceccfcd444f4ffffffc455ffdf55f5c4f4ffffffffeeffee74444f44fff44c5f4674c4",
  "4d446464g12/ccedcccf64447f7f7fcecccc544444ffffff44f44f7ff55544644fffffff6f76feffeeee6f",
  "7ffe7f7fffffffff6f666effffffffefeffffefeef666e6f6fffefefee7f766eg10/ef7f7f7f7f666g115/",
  "67766f776666474ff64d7fff75f46e4544f6ffffffcfcfefcdcceecf64666f6f6eefccee55fc66ffffff4f",
  "546f5ff57745c46ffffffff7fef6744c46444ff664df46e44cfef54ce4ffffffcccfcccccccccfec446fef",
  "6eefccccg12/cfdccf5f5d55646c4fffffffeeffeffccfffcceffdfffffffccfffcccfedfffffffddfddcc",
  "cffdcfeffdffefeffffffffcefcdffffffccdfcfdfdfffcfcfcfffffffee7666f464c6cccffcc45f46ffff",
  "fff44464ffffffcfcffcccccccdf75f5ffffffceccccd4c544fffffff4554fdf7555e6666ffffffff77777",
  "f5444ecf4ff4cddfeee54f4ec5446cffffffcdcfdfffffffcfefccffffffcfdccfd54544ffffffc554g20/",
  "6e7f677c6cf74c7ff54c7f47ecfccd7f7777ffffffccefedffffffef64f5efffefdffddd5cf4c5ffffff4c",
  "754f5f7575g13/6fe6ef6fc4e66fffc66fffe66f44c66f46cffffffefffdcfefcccfff44c6fffeeeefecc7",
  "eff4fffffff67f4ff7ff75d66f44fffffff"]

/-- Packed bitset 1 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask1 : Nat := sunMask% [
  "g23/7fffffdg17/eeffffeg12/cffffeg18/5g40/efffdfffffdfdg11/efffdfcfffdfeg11/eg18/dffdg1",
  "7/7f7g14/dg12/7fdg14/dffdg21/7f7g56/efffffeg35/efffffeg36/7f7g17/7g60/7ff7g11/7g116/7f",
  "f7g23/7ffffeg17/efffffffff7fefffffeg24/7g32/7ffff6fffffffff5f5g23/c7g14/7g14/5ff7f5dff",
  "5g31/7efc5ffffedfdg21/5f4efeg11/eg12/5ffffd5f5ffe7g37/dfffff5g12/eg10/dffffffcg17/eg10",
  "/7dg11/eg17/cfdffefffdg29/dfeg24/effdffffffffdffdffffffff6g17/7g13/eg24/7feg30/7ffffff",
  "fe7g134/5fffff7fffffffcdg23/dff7fefffffeg15/7fffff5ffdffffeg149/effdg12/efeffdffffffff",
  "eg11/efffffffffeg13/eg120/7f7g12/effffeefeffeg26/effeg15/7f7ffffffeff7g38/efffffeffdff",
  "fff7ffffffffeg17/efffffdffffffff7ffffffffeffdffdff5g32/7fffff7ff5fcfff5fdffffffeffffef",
  "ffffffff5fcg11/cg18/7ff7fdg12/"]

/-- Packed bitset 2 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask2 : Nat := sunMask% [
  "g23/7fffffdg17/eeffffeg12/dg152/7f7g27/7g16/dffdg21/7f7g56/eg47/eg276/7ffffeg17/efffff",
  "ffff7feg63/7ffff7fffffffff5g25/c7g29/5ffff5dff5g31/7efc5ffffedg23/5f4ffeg11/eg17/ddfdf",
  "fe7g37/dg18/eg10/dffffffdg17/eg10/7dg95/eg41/7g38/7feg38/e7g134/7fffff7fffffffcdg23/dg",
  "32/5ffdffffeg149/eg15/efeg11/eg35/eg120/7f7g18/efeffeg45/7f7ffffffeg50/dfffff7g41/7g17",
  "/dg38/7ff7fcfff7g23/7fcg30/7ffffdg12/"]

/-- Packed bitset 3 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask3 : Nat := sunMask% [
  "g23/7g23/efffffeg12/dffffeg18/dg50/dg13/efffdfcfffffeg11/eg18/dg20/7f7g14/dg12/7fdg14/",
  "dffdg21/7f7g381/7ffffeg17/eg80/7fffffffff5f5g23/eg15/7g14/5ffff7dff5g31/7efc7ffffeffdg",
  "21/7f6g14/eg17/dff7ffe7g37/dg18/eg17/cg28/7dg137/7g38/7feg38/e7g134/5fffff7fffffffeg35",
  "/eg21/5fffffffeg149/effdg12/efeg47/eg120/7f7g18/efeffeg26/effeg15/7f7g63/7g41/7g59/7fc",
  "fff7fdffffffeg14/7g13/cg36/"]

/-- Packed bitset 4 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask4 : Nat := sunMask% [
  "g23/7fffffdg23/eg165/7f7g27/7g41/7f7g56/efffffeg78/7f7g78/7ff7g11/7g119/7g23/7g32/7g65",
  "/7ffff7fffffffff5g25/c7g29/5ffff5dff5g31/7ffd5fffffdg23/5f6eg26/5ffffdffffff7g37/dg36/",
  "dg28/7dg70/eg24/eg11/dg29/7g38/7feg30/7ffffffff7g134/7fffff7ffffffffdg23/dff7g29/5ffdg",
  "154/eg29/eg35/eg120/7f7g18/efeffeg45/7f7ffffffeff7g44/effdfffff7ffffffffeg17/efffffdff",
  "ffffff7g14/dffdg32/7fffff7ff5fcfff5g23/5g32/7ffffdg12/"]

/-- Packed bitset 5 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask5 : Nat := sunMask% [
  "g23/7fffffdg23/eg165/7f7g14/dg12/7g16/dffdg21/7f7g141/7f7g81/7g11/7g143/7g103/6fffffff",
  "ff5g25/eg15/7g14/5ffff5dff5g31/7efd5fffffdg23/5f6g27/5ffffddfdfff7g37/dg18/eg17/dg167/",
  "7g38/7feg30/7fffffffe7g134/7fffff7g65/7g157/eg65/eg120/7f7g18/effffeg29/eg15/7f7ffffff",
  "fff7g47/dfffff7g41/7g11/dfffffdg38/7ff7fcfff7ffffffffeg14/7feg11/dg18/7ffffdg12/"]

/-- Packed bitset 6 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask6 : Nat := sunMask% [
  "g22/d77ffffdfffffeg11/cffffdeffff7fffffffdfffdeffff7g13/5ffff5ffff7g29/defffffffffdfcg",
  "11/edffdfcfffffeg11/eg16/dfdffffdffffdg10/7f7g12/5fdfffffffffdff7fdg12/dfdffdg21/7f7ff",
  "ffffffdg372/7fefffffeg14/efffffff76g11/eg15/77ffff7f7g35/6ffffffdff5f5ffffffeg11/effff",
  "effffffdffdfffff7g11/dff5ff7f5dff5g26/dffff6efc7fffffffcg20/e7f6g27/5ffffd7f5ffe7g37/d",
  "g12/dffffdcffffeg12/cffffcg23/7dg29/dfdfff7fcg21/dfffdfefe7ffffffffefeffffff7g11/7ff7f",
  "f7g32/7g35/eff77eg30/7fffffffe7g134/5fffff7g10/effffffcfffffcfcffeefeffeffffffefeffeff",
  "fff7ffffffffdfff7ffff7dfcg147/cffffdg10/dfcfcfffefeg29/dfffdfdfffffeg120/7f7g18/effffe",
  "eg23/efeffeg15/777fffffffff7g42/7g10/77g21/e7g11/ddffff7g11/dg44/6ff7fcfff77dffffffeff",
  "fddfffffffff7feffffffefffddg18/7ff7fdffff5fffffff"]

/-- Packed bitset 7 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask7 : Nat := sunMask% [
  "g22/d7g28/deffff7fffffffdfffdeffff7g13/5g39/dg10/dfdg11/efffffcfffffeg11/eg18/dfffffff",
  "ffdg10/7f7g14/dg12/7fdg14/dffdg21/7f7g381/7g22/efffffff7g29/7g42/7fffffffff5f5ffffffeg",
  "16/eg15/7g14/5ff7f7dff5g31/7efc7fffffffdg20/e7f6g32/d7f7ffe7g37/dg17/deg17/cffffcg23/7",
  "dg31/dfff7g31/e7g17/7g89/77eg38/e7g140/7g17/cfffffefcg17/eg21/7fffffdfcg152/dg12/efeg3",
  "9/dfffffffeg120/7f7g18/effffeg26/effeg15/7f7g63/77g100/7fcfff77dffffffeffffdfffffffff7",
  "feg11/dg21/7g14/"]

/-- Packed bitset 8 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask8 : Nat := sunMask% [
  "g53/eg12/dg23/5g40/efffffffffdfdg11/efffffcg36/dg20/7f7g24/dff7fdg14/dffdg21/7f7ffffff",
  "ffdg372/7g22/eg80/effffffdffdf5ffffffeg47/5ffff7dffdg31/6efc7fffffffdg56/d7f5ffe7g37/d",
  "g17/deffffeg41/7dg217/e7g158/efffffefcg17/eg17/dfffffffffdfcg147/dffffdg54/dg128/7f7g1",
  "8/eg50/7f7g63/7g98/effffffff7ffffffffeg23/eg26/7g14/"]

/-- Packed bitset 9 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask9 : Nat := sunMask% [
  "g29/dg23/eg17/eg18/5g128/7f7g14/dg12/7fdg14/dffdg21/7f7g381/7g22/eg42/7g47/5f5ffffffeg",
  "26/dfffff7g14/5ff7f5dff5g31/6efe7g28/e7f6g27/7g10/e7g37/dg12/dffffdeg185/7g38/7g32/7ff",
  "fffffe7g134/5fffff7g17/dfffffffcg17/eg21/7fffffdfcg152/dg12/efefffffeg33/dfffffffeg120",
  "/7f7g18/effffeg26/effeg15/7f7fffffffff7g53/7g41/7g11/dg44/7ff7fcfff7fdffffffeffffdffff",
  "fffff7feg11/dg18/7ff7fdg12/"]

/-- Packed bitset 10 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask10 : Nat := sunMask% [
  "g53/eg12/dffffeg18/5ffff5g35/efffffffffdfdg11/edffffcfffffeg11/eg18/dg20/7f7g24/dff7fd",
  "g14/dffdg21/7f7ffffffffdg372/7feg20/effffffff6g11/eg21/7g44/dffdf5ffffffeg11/eg32/dff5",
  "ffff5g35/6efe7g28/eff6g27/7g10/e7g55/dcffffeg41/7g138/7g38/7g40/e7g134/dg23/efffffcfcf",
  "ffefeffeg17/7ffffffffdg11/eg165/efcfffefeg33/dfdfffffeg120/7f7g18/eg31/eg18/7f7fffffff",
  "ff7g53/7g22/eg30/dg53/7ffffffffeg14/7ffffffffeg23/7ff7g14/"]

/-- Packed bitset 11 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask11 : Nat := sunMask% [
  "g23/6g30/dg164/7f7g27/7g41/7f7g30/eg23/efefffffeg21/efffffefeg33/eg11/6ff6g28/7cg20/cf",
  "fdffef7g21/6ff6ffff55ffefdcg116/7g26/4fffffcg17/dffdfffffff7fffffddg17/dff5ff5g32/7fff",
  "f7g11/5ffffffeg11/cffff5g30/5ffff5dg34/6ff76ffff7g21/eff6f6eg26/7g11/eg11/eg14/dfdff6f",
  "ffdffff4ef5g11/dffddfffffdffffffffdfddg14/cffdffff7ff7effdg26/dfdfffffddg38/dg17/dffdf",
  "fffffffdffdffffffff6g17/7g14/eg23/6feeg14/6feg12/7ffffffffeg116/7ffeg14/7fffff7ffcffff",
  "fcf7g18/dffcf6g15/ef6fffffffffeff5ffdf7dg151/effdg17/defffffffeg21/efffffdfffffcfeffff",
  "fffffeff6g29/7f5ffffffeffffdfffffdg21/7f7fffffffff5fffff5f7effeg11/7f7g12/dfdfffef4fff",
  "ff55ffffffffefefffffffffdffffeffffffdfddfffff7f7ffffffcff4g38/df7ff7effeffff77f7ffffff",
  "eg17/efffffdffffdfff7f7g12/5f77f5g15/eg14/7ffffe7ff4fffff4fdffffffeffffdfffffffff4g13/",
  "dg12/6ff4ff7ff7fdfffdffffffff"]

/-- Packed bitset 12 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask12 : Nat := sunMask% [
  "g219/7f7g27/7g41/7f7g30/eg23/efefffffeg78/6g29/eg23/dg26/6ff6g10/dcg116/7g26/6g98/7fff",
  "f7g35/dg30/5ffff5dg34/7fff6g29/6f7g27/7g43/7g71/7g39/dg59/dg11/dffffffff6g17/7g14/eg23",
  "/6g17/7g14/7ffffffffeg119/eg14/7ffffffffefffffeg23/eg29/eff7g157/eg29/eg35/efffffffffe",
  "ffeg38/eg10/dg33/5fffffdf7g15/7f7g18/efeg48/7f7ffffffeff6g43/7effefffff7ffffffffeg23/d",
  "ffffdfff7f7g12/dffff5g15/eg14/7fffff7ff4fffff5g23/4g26/effcff7ffffdg12/"]

/-- Packed bitset 13 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask13 : Nat := sunMask% [
  "g23/7g195/7f7g27/7g41/7f7g56/efffffeg78/7g29/dg23/dg26/7ff7g10/ddg116/7g26/7g65/7g37/7",
  "g11/5ffffffeg47/5ffff5dg34/6fff7g29/7f6eg26/7g38/dffff6g42/dg17/eg11/eg29/dfdffffffdg3",
  "8/dg20/dffffffffdffdffffffff6g17/7g38/7ffeg29/7g143/7fffff7g65/7g157/effdg17/dffffffff",
  "eg21/efffffdfffffefefffffffffeff7g31/5ffffffeg10/dg33/5fffff5g17/7f7g18/efeg32/eg15/7f",
  "7ffffffeff7g53/7g32/dffffffff7g14/dff7g32/7ffffe7ff5fffff5fdffffffeg14/5g13/dg12/effdf",
  "f7ff7fdfffdffffffff"]

/-- Packed bitset 14 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask14 : Nat := sunMask% [
  "g219/7f7g69/7f7g30/eg23/efefffffeg29/eg33/eg14/6g29/eg23/dg26/6ff6fffff5ffeffcg116/7g2",
  "6/6g34/7g27/7ff7g37/7g35/dg36/dg34/7fff6g29/6f7g27/7g52/4g59/7ff7eg38/dg59/dg20/6g17/7",
  "g14/eg23/6g32/7ffffffffeg119/eg14/7ffffffffeg29/eg29/eff7g157/eg29/eg21/eg11/efeffffff",
  "fffeffeg38/eg10/dg33/5fffff5g17/7f7g18/efcfffffdg35/ddfffff7f7ffffffcff4g44/effeg14/eg",
  "47/5ff7g17/eg14/7fffff7ff6fffffeffffffffeg14/6g26/6ff6ff7ff7g14/"]

/-- Packed bitset 15 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask15 : Nat := sunMask% [
  "g219/7f7g27/7g41/7f7g56/eg81/7ff7g29/dg23/dg26/7ff7fffff5ffffddg116/7g26/4fffffdg17/dg",
  "17/dg20/5ff5g37/7g11/5ffffffeg47/dffff5dg34/7fff6g29/7g29/7g23/eg16/dff7g23/dffdg17/dg",
  "27/eg29/dfdfffffddg38/dg17/dffdffffffffdffdffffffff6g17/7g14/eg23/7g32/7g125/7ffeg14/7",
  "g14/ef7g41/7g12/7ffff7g173/dg30/efffffdfffffcfefffffffffeff6g31/5ffffffeffffdfffffdg23",
  "/7fffffffff5fffff5f7effeg11/7f7g12/dfdfffefeffffffdg10/eg21/dfddfffff7f7ffffffcff4g38/",
  "dg71/5g20/eg14/7ffffffff6fffff6ffffffffeg14/7g26/6ff6ff7ff7g14/"]

/-- Packed bitset 16 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask16 : Nat := sunMask% [
  "76fff6f76g10/45ffe757ffd5g12/cffffdccffeff6g10/ecffedffff5fffffff4ffff5f5ff577g121/7f7",
  "f77g10/77g12/7g41/7f7fffffff7g11/77g27/dffffffffdffdffdg14/ddg16/dfffffdffdfffffffffdf",
  "dffdffdg15/7f7f7g12/755ff77ff5fd5ffdfdg13/dddfdff77g26/7ff7fffff5f57777g116/7ffff77eeg",
  "17/67fcdffff7ffffffdefffcfecfffff6ff6fffffffedffcdefffdfffffffeffff5f57f5g19/6g11/6fff",
  "f77ffff5ffff5ffffffceg10/effff7g12/5g11/ceffff5ffff57g18/77g10/6fff6e677fffffff7g18/ef",
  "77f6g13/eg13/7fffffffff7f7fffffffffefff6f76fffffffffd4dff6ffdffdfffdf5ffffffdfdffdcccd",
  "feg12/eeeffedcfdf5ffffffc6fdffffffffe7g118/6ffffeffefffffffff7g11/7ff7g22/e7ffffffffef",
  "fffeg18/7fffff7fe7g116/6ff7ff7g11/7fffff7ff7ff7ff7f7ffffffefffffeffffeeff7f6ffffffefff",
  "ff7ffff7ffffff7fffff7ffff7eff7g14/766fffffffff74dfffe44g15/cfefffeeefffefeg27/cfffffff",
  "7fff676g17/eg34/ddffdeccffdefeg16/cfffdffffffccffffdfdfffefefffffffffeff7feg12/dffff6f",
  "ffffffffdf5ffffffcffffccffdfcfffff7ffffffcffffcfffff7fffffffff5ffdff5ffeff7g11/7f7ffef",
  "ffffffffdfdfffefeffedffdffffffffcg13/effeffffffdfddfffff5f7ffffffcff5g27/eefffffffff5c",
  "7ffffcffff7g11/dcg22/dfffff5cg10/5cffff5f7g16/6fffeg12/76fffe76f5fc7ff5fdffffffeffffdf",
  "ffffdfff7feffffffeefffdfeg10/effdff7ff7fd6ff7ffffffff"]

/-- Packed bitset 17 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask17 : Nat := sunMask% [
  "g29/dg41/eg147/7f7g27/7g41/7f7g141/7g16/dg12/dg53/7ffffffff7g146/7g62/7ff7g49/5ffffffc",
  "g11/eg35/5ffff57g34/6eff7g29/7f6g27/7g11/7g31/6fffffdg12/dffffddg47/eg137/7g38/7g32/7f",
  "ffff7ff7g134/7fffff7g34/6g17/7g12/7ffff7g170/dfffefeg33/dfffffefeg12/7g19/eg11/5g11/cf",
  "ffdfdg17/efffff7fffffffff5fffff5fffff7g11/7f7g18/effffeg26/effeg15/7f7fffffffff7g146/7",
  "ffffe7ff7fcfff5fdffffffeffffdfffffffff7feffffffeffffdg18/7ff7fd6g11/"]

/-- Packed bitset 18 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask18 : Nat := sunMask% [
  "g20/dfff7g25/dg20/efffff7g12/5fdff57g122/7f7g27/7g41/7f7g143/7g14/dff77ff7ffdffdfdg14/",
  "dg36/7ffffffff7g124/7g21/7fedffff7ffffffdffffcg11/6g11/cg18/5fd7f5g36/7fffffdffff5ffff",
  "ffeg11/eg17/7g17/dffff57g34/6eff7g31/6g27/7g11/7g13/7g17/6g18/dffffddg38/dg146/7g38/7g",
  "32/7fffff7ff7g382/dfffeg35/dfdg38/efffffffffdfdg11/cfffffdg17/cg15/dfffffdg17/7f7g18/e",
  "g17/eg32/7f7fffffffff7g161/7ffffffffeg14/7ffffffffeg23/7ff7ff7ff7ffffffff"]

/-- Packed bitset 19 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask19 : Nat := sunMask% [
  "fffffff7g15/ef5g17/dfffffdg21/efffff7g17/7f7g121/7f7g69/7f7g79/dg59/7g18/dg28/dddg35/7",
  "fffff5fffff7g116/7fffff7eg19/7g19/cg23/cg18/5ff7fdg54/eg11/eg35/dffff57g18/7g15/6f6f7g",
  "26/eff7g15/eg13/7fffffffff7f7g13/7ffefffffffffdfdff6ffdg17/dffdffddg16/eg15/dffdffffff",
  "fff7g118/6g17/7g38/7ffffffffeffffeg18/7g125/7ff7ff7g11/7ffffffff7g29/7g19/7g12/7ffff7g",
  "169/ddffdffeg27/efffffdfffffefefffffffffeff7g14/dffffeg18/effffcfffffdg12/cffffcfffff7",
  "fffffffff5ffdff5ffeff7g11/7f7g12/dfdfffefeg29/efffffffffdfddfffff7f7ffffffcff5g45/cg40",
  "/dg23/5g18/6g16/7ffffefef7g14/eg14/7ffffffffeffffffeg10/efffff7ff7ffeff7ffffffff"]

/-- Packed bitset 20 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask20 : Nat := sunMask% [
  "f7fff7f7g12/dffefdg17/cfffffddg17/dffefffff7g12/dfdff5f7g121/7f7f7g67/7f7g19/7g97/dfff",
  "ffdg15/7g18/dg28/ddffffff7g29/7fffff5ff77f7g121/77eg34/dffffcffdg20/cfeg16/5ff7f5g66/e",
  "g17/7g17/dffff57g18/7g15/6eg29/eff7g29/7fffffffff7f7fffffffffefff7f7g15/6g18/dffffddff",
  "dg21/eg13/dfffffffff7g136/7g38/7ffffffffeffffeg18/7g239/7g11/7fffffeg17/cg11/eg41/6g54",
  "/dfffdfddg22/eg16/dfffffeg14/7g19/6g23/cfffffdg17/cfffff7fffffffff5fffff5fffff7g11/7f7",
  "g18/eg50/7f7fffffffff7g45/cg17/eg22/dg42/6g16/7ffffffeg16/eg14/7ffffffffeffffffeg16/7f",
  "f7ff6ff7ffffffff"]

/-- Packed bitset 21 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask21 : Nat := sunMask% [
  "10f0f8d5d6ff9888f811b9f1989af8f1f1f3ff81f19888f8ffffff9fe4f0ffffff1288f0b8c0f19ccff8f0",
  "80f91292f41082ff54fef4fffffffcdefff88af898a8f8888ag10/88f9faaafaffffffafeafeffffffaaab",
  "fa88c8f98afff8f9aaf9dedcfc8888ffccccfcf1f1f1119bff99d9f9f1bdff99bbff55fdf5ff91f19999f9",
  "g18/1f9ff17ff7f799dff9f999f99391f911d1ff55dff598f9f8ffffffbaffff98faf8dcfefd9cf8f8fff8",
  "f9bffafaffffff9ff8f8ffffff9afaf89cf8fd98fff9faf8f99ef8fa9ff8fffcfcfc10fff10092ff8898f9",
  "11fbf389baf944f4f5ff90f188b8f9ffffff8ff1f1ffffff4ffff508b9f100dff5f4f4f5ffffff00d0ff44",
  "dcf500f0f000f2ff88f8ff12fff088faf800f8fffff0f188fff8ffffffbffff2ffffff17f9f188f8f902ff",
  "f0f8f0f112f0f032f0ffc4fcf420f2f00093fffaaafa15bbf188aaf800f2f0ff86ff9f9af8ffffff8fe2f0",
  "ffffff229ef01882f1fffffff1f2f15692f02092ff44cef4f2f8f802daff8ef8f832a8f8aa8af806f8f0ff",
  "aaf38a88f8ffffffcfe8f0g12/0fa8fb02cff0f288f11a98f04f88fff6ccf4fff2f28192ffcdccfc95f8f0",
  "a9aaf8f1fff0ff80f38988f8ffffff8fe0f4ffffff9788f0c980ff99dffff191f1f390f09180fff7ccf4fc",
  "f8f080faffaafafaf4f8f19ffbfbfffffffff8f199f8f8ffffff9ff9f1g12/08fff52ffff2f0fff11af8f0",
  "00f9ff64fcf5g108/3ff8f02f92ffff8ff83fbdf1afaafa2ff0f1ffa6f3af88f8ffffffaff0f0ffffff2f9",
  "9f0ffa2f33fcfffff80f13f90f86f80ff6fccf408f0f01193ff8888f814e8f09f9bf900f0f0ffc5f5faabf",
  "affffff8fe0f0ffffff0288f0ffffff80cff0f080f11290f00080g116/88f8fa44d6ff8c88fa34a8fa8a8a",
  "fa80f0f3ff80f38f88faffffff8fe0f2g12/4fc4f7fffffff08ff312b0fa0080ff44eef688fdf80093ff88",
  "89f811a9f0ffffff00f1f0ff89f9fc89fcffffff8ff1f4g12/88a1f500eff8f8a1f39f91f00081g11/8f8f",
  "ffafffff8fffff8f8fffaf8fff8f8fff8fdfff8f8fffffffff8f8fffffffff8f8fffffbfffffffff8f9fff",
  "8fffff8fffffefc08f2f19092ff99d9f910a8f188fff9aafafbffa1f9a888f9ffffff8fe0f1ffffff139df",
  "1f880f120eff1f888fd1290ff0ff0ffffffffdcfcff899aff8888f810a8f0889afc00f1f1ff84f5c888f9f",
  "fffff8fe0f2ffffff0288f0ffffff0fdffff081f5g12/54ccf5f0f1ff0093ffcccffff1a9ff888bff00f5f",
  "fff81ff8889g10/e1ffffffff0f89ff2891ff91dfffffffff5291ff0f81ffdccdff"]

/-- Packed bitset 22 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask22 : Nat := sunMask% [
  "fffffeg12/5ffff7fffffeg36/5ffffeg14/dfff5fdff5g30/dffdfeg23/eg11/eg11/eg18/dffffddffdf",
  "ffffffff5f7f7g13/5fffffdffff55fffdg36/7ff7f7fffffffddfffffffff7ff7fffffffffdg16/dg47/d",
  "g23/dg130/6g17/6g23/eg11/7g35/7g15/7f6g12/7ffff7ffeffeeg23/effff6ffffff6ffffeffeg15/7f",
  "f7ff7ff7g27/7g10/d7fdf5g36/7g17/5ffff55ffdg27/7fff6efeffff7fff6g20/eff6g33/7f7f7e7ffff",
  "fffffefdf4g13/4g52/eeg11/6fffffffff5ddfdg121/eg12/7fffffefeffeg24/effffeffffff7g19/eff",
  "f7ff7ff7fe7g225/dg16/7dffffffdg15/dg29/7g13/dfff5g18/cfffcg14/effeffffffecfffcg18/efff",
  "feg13/eg11/eefffdfdffffdeg120/7f7g12/7fffffeg29/efefffffffff7fffffffe7f7g31/cg17/6efff",
  "fcfffffff7fffffffffcg12/eg29/eg22/6g17/7ffffeeffff77f7ffffffffeg23/6fffffeg17/77f7ffff",
  "f7ffffffff"]

/-- Packed bitset 23 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask23 : Nat := sunMask% [
  "g23/7g66/7ffff7g35/eg87/7f7g69/7f7g383/eg69/7g43/7g54/7ffff7g35/6g11/eg57/7f7fff7g875/",
  "7f7g18/eg50/7f7g63/7g98/effffffff7g32/eg26/7g14/"]

/-- Packed bitset 24 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask24 : Nat := sunMask% [
  "g18/7ffff7g42/7g64/eg87/7f7g69/7f7g383/eg36/eg76/7g59/7g47/eg57/7f7fff7g875/7f7g12/7ff",
  "fffeg41/7ffffffff7f7g63/7g98/effffffff7g32/eg26/7g14/"]

/-- Packed bitset 25 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask25 : Nat := sunMask% [
  "g18/7g47/7g23/7ffff7g35/eg23/eg11/eg51/7f7g69/7f7g357/7f7g23/eg29/6ffffff7g23/7ff7ff7f",
  "f7g43/7g59/77g34/6eg34/6g33/7f7fff7g103/7g138/7fffffeffffeg24/eg11/7g23/7ff7ff7ff7g386",
  "/eg164/7f7g12/7fffffeg41/7ffffffff7f7g63/7g98/effffffff7ffffffffeg23/6g23/7ff7g14/"]

/-- Packed bitset 26 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask26 : Nat := sunMask% [
  "fffffeg12/7g47/7ffffeg147/7f7g66/7ff7f7g18/7g338/7f6g17/7fffffeg29/6ffffff7ffffeg18/7f",
  "f7ff7ff7g80/7g22/77g70/6g35/7fff7g242/7g35/eg11/7g23/7ff7ff7ff7g242/7g71/7g71/eg164/7f",
  "7g12/7g47/7ffffffff7f7g204/efffffeg20/7g14/"]

/-- Packed bitset 27 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask27 : Nat := sunMask% [
  "fffffeg12/7ffff7g11/7g30/7ffffeg35/6g111/7f7g24/7ffff7g36/7ff7f7g18/7ff7g13/eg41/eg281",
  "/eg23/eg24/effffeffffffeffffeg71/7g36/7g17/7ffff77g10/7g35/6g23/6g39/7fffffff7g72/7g17",
  "/7g467/7g71/7g40/6ffffff7ffff6g18/effffeg17/7g17/7g123/7f7g12/7g40/7ffffff7ffffffff7f7",
  "g12/7ff7fffff7g41/7g77/7g62/6fffffeg17/7ff7g14/"]

/-- Packed bitset 28 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask28 : Nat := sunMask% [
  "fffffeg12/7ffff7g11/7g30/7ffffeg147/7f7g69/7f7g18/7ff7g13/eg41/eg281/eg60/effffeg71/7g",
  "59/77g46/6g63/7g566/7g71/7g40/7ffffff7ffff7g41/7g17/7g123/7f7g12/7g47/7ffffffff7f7g63/",
  "7g140/eg26/7g14/"]

/-- Packed bitset 29 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask29 : Nat := sunMask% [
  "g18/7g16/7g183/7f7g69/7f7g18/7ff7g13/eg41/eg281/eg60/effffeg71/7g60/7g46/6g63/7g686/7f",
  "fff7g41/7g17/7g123/7f7g69/7f7g141/7g62/efffffeg20/7g14/"]

/-- Packed bitset 30 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask30 : Nat := sunMask% [
  "fffffeg12/7ffff7g42/7ffffeg147/7f7g69/7f7g18/7ff7g13/eg323/eg23/eg24/eg11/effffeg108/7",
  "g22/77g110/7g566/7g112/6g30/eg22/7g17/7g123/7f7g12/7g47/7ffffffff7f7g204/6fffffeg20/7g",
  "14/"]

/-- Packed bitset 31 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask31 : Nat := sunMask% [
  "g18/7g16/7g71/7g111/7f7g24/7ffff7g39/7f7g18/7ff7g13/eg461/7g60/7g10/7g35/6g63/7fffffff",
  "7g558/7g112/effffff7ffff6g41/7g17/7g123/7f7g69/7f7g15/7fffff7g119/7g62/efffffeg20/7g14",
  "/"]

/-- Packed bitset 32 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask32 : Nat := sunMask% [
  "f5f7fcf7g10/55fffffdg16/dcdffcg18/56dffeffd7f5fffffff6d7fd56d7f477f7ff54fff4g18/dg53/d",
  "ffffdfffffdffffffdffffdffffffdffffdfdf7f577g11/5fffffdg12/dg33/7ff7f7dddffdffdffdf7fff",
  "f77ffffdddffdg109/5fff5g12/55fff7g18/ddfffdfffffffff7g20/55dff5f7f7f5ffffff77fffff5dff",
  "5g109/4fff476g10/55fff7fdfffeffffffffdfffdfdffcfffffffff7ffffffff76fffcdcdffdfffffff7f",
  "ff556d7f477f7ff55dff4ffffffe6g11/6fffffedg16/eg10/eg17/4fffff57fff5f6dff5dfdff57ffffff",
  "6fff7fffff6e7g11/7fff6g30/eff7g13/eeff7g11/7f7f7f7f6f7f7fff7fff6fcfff4f7g11/4fff7g18/d",
  "ffffdg24/dcfff5fffff7f6fff7fefffcfffffff6g117/6eg11/7ffff7fffffeg17/effffffeff7fffffff",
  "f6ffffffff7ff7ffffffff7f77ff7ff7ff7fffffff7fdfffdg13/dg18/dg27/dfdffdffffffdddffdffdff",
  "ddfdffdg126/67g10/77ffffffdffeffffffffdfffcffffeffffffeg31/dfff57fffeffffffd5fff6fcfff",
  "d6g11/dg24/cdffdffffffeff7g14/ccf7f5ddfffdfef7f7dfd7f57ff7g13/cg17/efffffeg17/cg23/cg1",
  "7/dg17/efcf7f7feg10/55fff7fcg16/ecg13/7ffffffff57dffffcd7f7f7fff7fedfff76f7g15/eg23/cd",
  "g11/dfffdcg22/57dg17/dg15/dcfffff6ffffeg12/7fffffedg11/dfffefdg12/7ffffffff6fdfffeedff",
  "ff7dfffffffff76d7ff7ff7ffffdfff"]

/-- Packed bitset 33 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask33 : Nat := sunMask% [
  "fffffeg12/5g47/dffffefffff7g12/5fdff5g30/dg71/dffffdg15/7f7g13/5fffffdg46/7ff7f7g18/7g",
  "120/7fff7g12/75fff7g61/7f7ffffffff77g123/7g23/eg12/dffffcg23/cg18/5fd7fd7ff7g27/6g23/e",
  "g10/eg17/7g17/dffff57g30/7fff6g63/7fffffffff7f7fffffffffefff6g13/4fff7g23/dg25/eg11/6f",
  "ffffffffdg125/eg12/7g10/eg24/eg20/7g14/7ff7ff7ff7g242/7fffffffdg15/dg108/dfffdffffffeg",
  "18/eg11/effffdfdg38/eg23/cg23/cg39/7f7g12/7g23/eg32/7f7g55/cg17/cg65/6g17/7fffffeg16/e",
  "g23/effffffeg16/7ff7fffff7ffffffff"]

/-- Packed bitset 34 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask34 : Nat := sunMask% [
  "fffffeg12/5g47/5ffffeffdff5g12/dffffdg30/dg53/dffffdg12/dffffdg15/7f57g31/dg33/7ff7f7d",
  "fdffffffffdffffff7g124/5g12/dffff7g18/dg35/dfdff5fff7f5g131/67g11/7ffff7fffffeg36/7fff",
  "feg17/77ff7ff7ff7g80/5fffff5ffff5fffffddffff57g17/eg92/7g13/cg66/dg22/dg125/eeg11/7g10",
  "/eg17/effffffeg11/7ffffffff7ff7g11/7ff7ff7ff7g242/7fffffffdg15/dg47/5g22/deg47/eg23/df",
  "fffdffffffdffffdg123/7f7g12/7g47/7ffffffff7f7fffff7ffffff7ff7g40/dg87/eg59/6fffffeg20/",
  "7g14/"]

/-- Packed bitset 35 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask35 : Nat := sunMask% [
  "f7fffef7g11/7g51/efffff7g17/7f7g121/7f7f7g67/7f7g19/7g119/7g17/5g37/7g29/7fffffffff7g1",
  "19/7fff7f6g21/eg12/dffffcg23/cdefffdg12/dffff5f7g17/6g11/6fffffedg16/eg10/eg17/dg13/df",
  "ffdffff5g19/7g11/7fff6g30/eg32/7fffffffff7f7fffffffffefff6f7g11/4fff7g18/dffffdg24/dcf",
  "ff5g17/dg125/eg23/eg24/eff7ffffffffeg26/7g256/dg15/dg11/eg96/dfffdffffffeg18/cfffdg12/",
  "dg22/eg17/eg23/cg23/cg39/7f7feg11/5fffffcg17/cg29/cf7f7ffffffffdg22/eg23/cg16/dcg42/dg",
  "22/6g17/7fffffeg40/effffffeg19/7fffff7ffffffff"]

/-- Packed bitset 36 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask36 : Nat := sunMask% [
  "fffffeg65/efffff7g13/efffefffffffefff7g18/dg58/dg17/dffffffdffffdfff7f7g69/7f7g19/7g11",
  "9/7g17/5g67/7fffffffff7g252/dg51/dffffdfffff5fffffdg11/7fffffef7g11/7g34/eg16/eeff7g11",
  "/7fffffffff7f7fffffff6fcfffcf7g11/4g53/cg17/efffcfffffff6g117/6eg16/7fffffeg17/effffff",
  "eg34/7g17/7fdfffdg32/dg50/dg152/dg15/dg66/dfffdeg36/cdfffffffffeg18/efff7dffffdfffff7f",
  "ffff5g121/df7f7feg11/5fffffcg17/cg29/cf7f7g13/ef7g15/eg23/cg12/dfffdcg58/dcfffff6ffffe",
  "g12/7fffffeg40/efffffeeg19/7fffff7ffffffff"]

/-- Packed bitset 37 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask37 : Nat := sunMask% [
  "g14/dffd7ffff5ffdg39/7ffff7fffff7g17/d7fffff7ffff5g19/cfffdfdg17/eg10/eg17/ecfffdeeg11",
  "/efffdfffffffcfffdf5f7f57g18/dg13/7fffdg27/57ff7f7fdfffffffffdfff7ff77f7fffdfffdfefffe",
  "g13/efffefeg45/efefffffeg15/efffffffefffffffffdffffffefdffffdg22/ecg22/effffdffffffecd",
  "ffdfffffdg235/7fffdg12/77fffdffdg52/7dffdfffff5fffffd7ffffff7fff7fff7fee7ffffeffffcf5g",
  "19/7fffdg10/eg16/4fff7g11/7fdfffffff7f7fffffff4fcfffdf7fffffffffef6g23/dfffeg24/7cffff",
  "7g10/dfefffd77ffff76g117/46fffffffdffc7ffff5fffffeg12/efdffeffffffeg11/7ffff5fffff77g1",
  "0/5ffffff6fffff7ffff4g222/7fffffffdfff7g25/dg62/7fcfffdefffffffdffff5fff5g14/dffffcdff",
  "fffffffeg18/efff7ecfffdfffff7fffff5f7g119/cf7f5f6f7ffffdffd75fffffcg13/7ffecg22/7ffff5",
  "fcd7f574fff5fffffdf6f7g15/effffefffffeffffffefffdfcdg15/ecg10/eg11/6ffff5ffffff7g10/5g",
  "12/7cfffdf6f7ffeeffffeffffff7fffffeg13/7ffeg23/6fffff6efffff7g11/6f7g14/"]

/-- Packed bitset 38 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask38 : Nat := sunMask% [
  "g18/7g47/7g10/7g29/7g111/7f77g65/7ff7f7g18/7g16/eg17/eg504/7g10/7ffffffeg92/7fffffff7g",
  "47/eg24/7g149/eg11/7g35/eg11/7g29/7g245/7g95/eg47/eg22/7g17/7g123/7f7g12/7g47/7fffffff",
  "f7f7fffff7fffffffff7g128/eg59/6fffffeg20/7g14/"]

/-- Packed bitset 39 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask39 : Nat := sunMask% [
  "g219/7f7g33/7g32/7ff7f7g15/7ff7ff7g13/eg17/eg126/eg23/eg353/7g10/7g75/7g23/7fffffff7g5",
  "58/7g95/eg16/7g30/eg22/7g17/7g123/7f7g33/7g35/7f7g15/7g125/7ffeg32/7ffeg23/efffff6g20/",
  "7g14/"]

/-- Packed bitset 40 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask40 : Nat := sunMask% [
  "g131/dg30/eg17/effffdg17/dg11/dfdf7f5g69/7f7fdfffffffffdfff7fff7fffffdfffdfffffeg17/eg",
  "71/eg31/dg23/cg35/efffffffffdg239/dg17/dffdg56/dfffff5fffffdg11/7fffffef7g11/7g19/7g14",
  "/eg16/efff7g11/7fffffffff7f7fffffff6g221/4eg16/5fffffeg17/effffffeg16/dg17/5g17/4g325/",
  "dfffdeg12/dfffdg19/cdfffffffffeg18/efff7fdfffdfffff7fffff5g121/cf7f7g13/5fffffcg13/7ff",
  "fcg29/cd7f7f7fff7fffffffef7g15/eg23/cdg16/cg59/dfffffef7ffeg12/7fffffeg13/7g26/efffffe",
  "efffff7g11/ef7g14/"]

/-- Packed bitset 41 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask41 : Nat := sunMask% [
  "g131/dg48/effffdg17/dg11/dfff7f57g32/7g32/7ff7f7g15/7g13/dfffffeg17/eg96/eg70/dg245/dg",
  "17/dg59/dg11/d7g10/7g75/7g11/7g11/7fffffff4g221/56g10/dfffff5g30/eg22/7g18/7g10/dg222/",
  "7g11/7g88/7fffffdeg16/5g20/dfffffffffeg22/7fffffdg11/5g123/7f5g33/7g35/7f5fffffdffffff",
  "fff7g20/eg19/dg80/dfff7ffefffffeg26/7g32/6g20/7g14/"]

/-- Packed bitset 42 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask42 : Nat := sunMask% [
  "eeeeeedccccdddfddddfccccccdfcfffffffeeeeeefffffffddddfcccceffffffffdcddcfcfcdcdfddfdff",
  "ffffeeeeeeccfeedeffeeefe67f65d44465df7f5ff44445c44cfffffffddcfccfc55447d557d5c4564g13/",
  "cff445c44c57f66665c44747e66e67ff6666766e6d74c4455f555g18/ddcccf65f544ff557d4ff46cfffff",
  "fcfdddcf5f4444544c54f44444544665544c46ff67ee76f6f74446ef5f7fffff67e6644ffffffffeccceee",
  "6c56e75d57f64c57effffffedcdfefff46ef444ef6f646f6ff46e64f5ee6ff66e6676efffffff55f5df5f5",
  "4cf5c54cffffffffefeefffffff7555df4554efffffffcdddfff6f6ff4f54cf6f76efc654ef4654effffff",
  "f6666e6ffffff55f55f5f44cf4444cfffffffccdcfc66454475557d5444f4ffffffdddddcf5f55d4444c56",
  "fe6f6444464ffffff6ff666777f7f54444f55ff5d5fc44c4f44dfffffffeefeee64474cf7555d54446cfff",
  "fffcdddfcf6f54c4446cd4f444c44f47cffffff6ff66e666666g14/444f444fcfffffffcccccc744544f55",
  "5dd444f64g13/4f4444645c5ff44c4c44f645c44c46ffe76e66766f76666f7f777ff6ff6f666fffffffffe",
  "eeeee66766f77f7fef6666ffffffefeffff6ff66e666e7ef6667eeefeef66ee6eff7666666765445445df5",
  "555f46444f46cfffffffdfcccc6445447fd55d4444e6ffffffcdcddcfdfccc444fc56f4444444c666c45c4",
  "6ff66677777fffffff77f777df5d555555dfffffffdddddd75fd5f75555dg12/dfddddf5f55f5555f55f55",
  "55ffffff5575d57ff77f67fe6677f76677f7f77ffe66f7f6efffffffeffefe7fff777ff77ffff6e6ffffff",
  "effffef7ff6e67f6e77fff7f6ff766ffffff7ff777eeeefeffefeeddfddddfccccdddfdffffffffeeeeeec",
  "fdccffffffccccecffffffefeffffdfecccccfdfefeeeecccffcfccccdfffeee6ef6e67ef676f7f7777ff6",
  "g14/eefeefe6f7767ff77f66f666ffffffeffffef6f666ffffff6ff6667fff77e6f6f6fff6e6ffffff5df5",
  "5f7ff77f5ff5dfddf5ffffffffddfddf7df55ffdf75f5df57fffffffddfddffdf55ffdf5ff5fff5ffdf77f",
  "5df5dffff77f666f67544f4455ff55ffffff555fdfffffffcccfdc667f66755ffdfeeffeffffffedcfdcf4",
  "ffc44f4fc56f4f44464f64444fc46fff6666776654544455f5f55ff4744454cfffffffeffeee64f544755f",
  "5d455464ffffffcfdddcf5f544ffffffff55c44454644674c46ff67676e667f4e44e77f7775fc466c4e4cf",
  "fffffffccccef4c54675d77f54c4f6ffffffcdcddef4f646c4e4c74fc4f644fff6ccccce6ffe6e7e6f7ffd",
  "4fffddff5f5f5f5fdc6fdffffffffccfff7c5f5f7f5f5f5f4f7ffffffffddfdffcffdf5c4fdf5f4fff5eff",
  "7f5c4fdf7fff7f76f6fefefeee77f77f7ff66e66f6eg13/66ff6effffffe6f66fffffffeffffefefeef77f",
  "7ff6ff67e66f6fe66f6eefffeef"]

/-- Packed bitset 43 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask43 : Nat := sunMask% [
  "eeeeeedccccdddfddddfccccccdfcfffffffeeeeeefffffffddddfcccceffffffffdcddcfcfcdcdfddfdff",
  "ffffeeeeeeccfeedeffeeefe67f65d44465df7f5ff44445c44cfffffffddcfcc7c55447d557d5c4564g13/",
  "cff445c44c57f66665c44747e66e67ff6666766e6574c4455f555g18/ddcccf65f544ff557d4ff46cfffff",
  "fcfdddcf5f4444544c54f44444544665544c46ff67e676f6f74446e75f7fffff67e6644ffffffffecccee6",
  "6c56e75d57f64c57effffffedcdfefff46ef444ef6f646f6ff46e64f5ee6ff66e6676efffffff55f5df5f5",
  "4cf5c54cffffffffefeefffffff7555df4554efffffffcdddfff6f6ff4f54cf6f76efc654ef4654effffff",
  "f6666e6ffffff55f55f5f44cf4444cfffffffccdcfc66454475557d5444f4ffffffdddddcf5f55d4444c56",
  "fe6f6444464ffffff6ff666777f7f54444f55ff5d5fc44c4f44dfffffffeefeee64474cf7555d54446cfff",
  "fffcdddfcf6f54c4446cd4f444c44f47cffffff6ff66e666666g14/444f444fcfffffffcccccc744544f55",
  "5dd444f64g13/4f4444645c5ff44c4c44f645c44c46ffe76e66766f76666f7f777ff6ff6f666fffffffffe",
  "eeeee66766f77f7fef6666ffffffefeffff6ff66e666e7ef6667eeefeef66ee6eff7666666765445445df5",
  "555f46444f46cfffffffdfcccc6445447fd55d4444e6ffffffcdcddcfdfccc444fc56f4444444c666c45c4",
  "6ff66677777fffffff77f7775f5d555555dfffffffdddddd75fd5f75555dg12/dfddddf5f55f5555f55f55",
  "55ffffff5575d57ff77f67fe6677f76677f7f77ffe66f7f6efffffffeffefe7fff777ff77ffff6e6ffffff",
  "effffef7ff6e67f6e77fff7f6ff766ffffff7ff777eeeefeffefeeddfddddfccccdddfdffffffffeeeeeec",
  "fdccffffffccccecffffffefeffffdfecccccfdfefeeeecccffcfccccdfffeee6ef6e67ef676f7f7777ff6",
  "g14/eefeef66f7767ff77f66f666ffffffeffffef6f666ffffff6ff6667fff77e6f6f6fff6e6ffffff5df5",
  "5f7ff77f5ff5df5df5ffffffffddfddf7df55ffdf75f5df57fffffffddfddffdf55ffdf5ff5fff5ffdf77f",
  "5df5dffff77f666f67544f4455ff55ffffff555fdfffffffcccfdc667f66755ffdfeeffeffffffedcfdcf4",
  "ffc44f4fc56f4f44464f64444fc46fff6666776654544455f5f55ff4744454cfffffffeffeee64f544755f",
  "5d455464ffffffcfdddcf5f544ffffffff55c44454644674c46ff67676e667f4e44e77f7775fc46644e4cf",
  "fffffffccccef4c54675d77f54c4f6ffffffcdcddef4f646c4e4c74fc4f644fff6ccccce6ffe6e7e6f7ffd",
  "4fff5dff5f5f5f5f5c6fdffffffffccfff7c5f5f7f5f5f5f4f7ffffffffddfdffcffdf5c4fdf5f4fff5eff",
  "7f5c4fdf7fff7f76f6fefefeee77f77f7ff66e66f6eg13/66ff6effffffe6f66fffffffeffffefefeef77f",
  "7ff6ff67e66f6fe66f6eefffeef"]

/-- Packed bitset 44 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask44 : Nat := sunMask% [
  "fffffffeeg14/eecg23/ddfffcg13/dffdfefffeg18/cdg121/7f7ff7ff7g63/7f7fffffffff7g17/7ffef",
  "ffff7eeg15/6eedg14/eg11/6g14/dfffffdffffffff7ffffffffdffecfdff6fffff6ff6g17/eg27/7ffff",
  "4df5g15/6g10/6ff7fffff5ffcefcg116/7fffff7ff6g16/d6g14/edffffffdfffdcf7g29/7ff5ff7fffff",
  "fff6ff7g22/7eg22/cffcg39/7f6ffffffdffeffeffffefffffffffefeg11/6f6f6g14/eg11/eff7g15/eg",
  "13/7f7fffffffeffffeff7f6eff6f6g17/eeff7g15/ddffdffdffdfdf7g10/dffffdfffdfffffffff7f4ff",
  "5ff7ecg59/ddg15/dfdffffdfdffffffffdffdg20/6ffff7fffffeffffff7ffff6fff7g29/7g19/eg12/7f",
  "fff7g12/effefefffffeg13/ddg20/effffffcg22/cffffffeffffedfdffdg11/e7ffff67ef6f6ffffff7f",
  "f7g25/efffffffeg19/7f6fffffffff7f67ffff7fefffffffff6g18/7g24/dfffffdffff7dg28/5g12/dg3",
  "5/7g16/effffff7g27/7ffffffeffff7fffff7efeffffffff7fffffff6f6g11/eg20/effdfdf5fffdg23/d",
  "fffffffff5ff5ff5ffcefcff6ff7fffff7f7g18/efeg17/cdfeffffffdff5ffffffffdfddfffff7f6fffff",
  "fcff5feg17/effffffffefffffffff7ffffffceg63/5g17/7ff6fefefeffffffff7ff7fe7ff6g14/eg12/e",
  "f7g15/eg10/6ff7ff7ff7fffeg10/"]

/-- Packed bitset 45 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask45 : Nat := sunMask% [
  "g50/dfffdg13/dg27/eg122/7f7g69/7f7g27/7ffeg25/eg27/eg41/eg11/6ff6g50/cffdg26/6ffffffff",
  "5ffeffcg116/7g26/6g26/dg35/7ff7g11/7g98/dfffffeg32/6g14/eg14/7g44/eg49/dffdg29/dg14/5f",
  "f7eg119/6ffff7g12/7ffff7g33/7g32/7ffff7g15/eg73/dg14/dg24/effffffff7g71/7g209/eg11/efe",
  "g18/eg32/effdfdfffffdg23/dg15/5ffeffeg11/7f7g18/eg20/dffffffffdg14/dfffff7f7ffffffcg11",
  "3/5g20/6fffffeffffffff7fffff7ff6g14/eg14/7g26/6fffff7ff7g14/"]

/-- Packed bitset 46 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask46 : Nat := sunMask% [
  "fffffffeeg16/dg23/ddfffcg13/dg27/edg121/7f7ff7ff7g63/7f7g27/7ffefffff7feg15/6feg27/6g2",
  "9/7g11/edffff7fffff7ff7g45/7ffffdffdg26/7ff7fffff5fffffdg116/7fffff7g20/7g15/dffffffdf",
  "ffdg35/7ff7ffffffff7ff7g46/eg51/dfffffeg30/6f7g26/eff7g29/7g14/eff7fffffef7g18/eg19/df",
  "fdffdffdg14/dffffffffdg14/dfffecg59/dg34/dffdg20/6g17/7g38/7g32/7g134/eg290/eg11/efeg1",
  "8/6g32/effdfdfffffdg23/dfffffffff5ff7ff5ffeffeff6ff7fffff7f7g18/efeg17/cdffffffffdg11/",
  "dfddfffff7f7ffffffcff5g45/cg64/5g20/6fffffeffffffff7ffffffff7g14/eg14/7g26/6ff7ff7ff7f",
  "ffeg10/"]

/-- Packed bitset 47 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask47 : Nat := sunMask% [
  "g24/eeg23/ddfffcg13/dg27/edg121/7f7g69/7f7g27/7ffeg24/eg28/eg41/eeg10/6ff6g17/eg32/cdf",
  "dg26/6ffffffff5ffcffcg116/7g26/7g14/edffffffdffffeg34/7g11/6ff7g23/eg67/7ffffffdffeffe",
  "g14/eg17/6g29/7g31/7g42/eg32/7g31/7ff7ff7feg59/ddg24/dffffffffdg23/effff7g17/7fff7g29/",
  "7g127/dg17/dg21/eg248/eg41/eg11/efeg18/eg11/eg20/effdfffdg40/dff5ffcefcffeff7fffff7f7g",
  "18/eg20/dffffffffdff5g17/7f7ffffffcg113/5g17/7ff6fffffeg11/7fffff6g14/eg12/ef7g26/6fff",
  "ff7ff7fffeg10/"]

/-- Packed bitset 48 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask48 : Nat := sunMask% [
  "g49/ddg17/dg28/dg121/7f7fffff7g63/7f7g55/eg71/eg67/7g35/5g131/6g16/d7g15/dffffffdffffe",
  "f7g35/7g11/7g49/eg41/6g17/efffffffffefeg11/efff7g29/7g31/7g15/7f6fff6g23/7g29/7g39/eg7",
  "8/dffffffdg37/7fffffeg11/6fff7g29/7g19/eg33/eg73/dg17/dg21/efeg95/eg133/7g23/7g27/7g11",
  "/7fffff7ffeffffffff7fffffff7f6g35/dfffdg43/5fffefefffff7fffff7f7g39/dfefffffffff5g17/7",
  "f6g11/eg17/eg25/eg85/6fefffeg13/efff7g27/ef7g35/7fffeg10/"]

/-- Packed bitset 49 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask49 : Nat := sunMask% [
  "fffffefeefffffffffdfcffcddg23/ddfffefeg10/dcffefffffcdfdffdffffffeffffeefffffeffffeg11",
  "1/7f7f77g42/7g23/7f7g14/7ff7f7g10/efffff7eeffeg11/e6eedg14/eeeffe7dfdff6fefffffffffede",
  "dfffffcfefcfcfffffcff6ffcfe6ffffe6ffefe77g16/dfdg27/7557ff7777g29/7ffff55ff7777g116/77",
  "ffff76f7ffffffff5fdffcff55g15/cfffcf7d5fd7777ffffffffddddfcfef5fcg11/d5ff5fcffffff7ff7",
  "feg20/cfff4fcg17/effdffffff6g22/5cfcffdfffff5cffff57feff7effff7eefffef7f7feg11/ef6f7g2",
  "6/eff7ffffffffeffffffeg13/6f7effffef7fff7fff7f6f6f6f7f667ffffffffdfcff5df47g16/ddfdffd",
  "5g16/effffdfcfdfccffdfff4f5dfccffffe7f7fffeff77f7g14/dfdffd575dg20/7775fdg14/ddfdfff5f",
  "fffddfddff5fdffffff7777f77ff7ff67fef6fffffeg11/6f7f7g20/7ff7fffff7ffffffffeffffefffffe",
  "g12/6ffffefffffffff7f7g20/dffdg49/dfffdg12/dfdffdg126/7g11/5fffffdffdg17/dffffffff7g11",
  "/dffdg26/7g11/77fff7g41/ef55ffdffefffffffffedfffcfcfff4cfcffdeffff45ffff66f6ff6fffff66",
  "ef7f67e76ffffffff5ffff4g18/effdfc7d5ffd6f7fffffffffcfdffcfdfff4fffffffff5f44f54f66f76f",
  "76ff6f6fff7f7fef6feffffffdfcfffc4e5g15/ccdfffffffff7e7g15/cf7f6eeeeffcff4fecffff6fffff",
  "feffffefeffffff7fffffffff5f5fffdcg17/effff7f5g16/ddffffcfffffeefffffffff7g17/76f6fefff",
  "efeffffff7ffffefff7g14/eg12/7f7ffffffffeffffffefeffffffffeff6fe6ff6fe6ff6ffffffff"]

/-- Packed bitset 50 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask50 : Nat := sunMask% [
  "fffffffeg12/dffeddg23/ddg17/dffffffffcg141/7f7ff7g66/7f7g36/7g17/7ffdg21/dg25/dg11/dff",
  "fffdg32/dfdg28/55ffffff7g29/7fffff5fff7f7g116/7fffff7eg18/d7g15/cffffffdg39/5ff7ffffff",
  "ff7ff7g22/dg75/7g18/7fffeg11/ef6f7g26/eff7g15/eg13/7fffffffff7fffffff7fefefef7g12/dfdf",
  "f7dfdg17/dffdffddg21/dfdfdfffffffffdffffddg32/dfdfffdfddg40/dffffffdffffffffdffdg20/6g",
  "10/eg11/eg33/7g19/eg12/7g239/7g11/7fffffdg132/ddffdg17/dfcfffdffffffefffffdfffffefefff",
  "ffffff6ff7g14/dg23/eg44/5ff5ff5ff6ff6ff6ff7fffff7f7fffffeg12/cfeg17/cg30/7f6ffffffcff5",
  "g14/effffeg24/dcg17/eg46/7g18/efefeg12/7ffffefff7g14/eg14/7g15/eg10/eff7ff7ff7ffeff7ff",
  "ffffff"]

/-- Packed bitset 51 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask51 : Nat := sunMask% [
  "fffffeg14/cffcfdg23/ddfffffeg11/effefffffcg17/eg11/eg111/7f7f7g43/7g23/7f7g17/7f7g85/c",
  "g11/cfffffcg11/efff7g16/dfdg28/55fffff77g29/7fffff5fff777g123/eg18/dg20/cffdffdff7g14/",
  "cfefffcg11/ddffffcg11/eg20/dfffefdg20/dffffffeg34/5dffff5g11/7fffffff7g15/efeg28/eff7f",
  "fffffffeffffffeg13/7f7fffffef7fffffff7fef6fff7g12/dfeff5g23/dfffdg21/dfcfdg11/7ffecg11",
  "/eg110/effef6g17/6g33/7ffffffffeffffefffffeg29/7g373/55ffdg12/effffffcfff5g11/7dffff7e",
  "f6fffffffffeff7feg12/dffff4g18/effffcfffffdeg11/cffffcfffff4fffffffff5f5dff5ffeff6ffff",
  "f6f6fff7f7feg16/eceg16/cg12/eg16/cf7f7g31/eg23/cg17/effffff7g58/6g40/eg23/effffffeg19/",
  "7ffeff7ffffffff"]

/-- Packed bitset 52 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask52 : Nat := sunMask% [
  "g20/dffffdg23/ddg168/7f7ff7g66/7f7g99/dfffffdg17/dg34/dg28/d5ffffff7g29/7ffff55g148/dg",
  "16/cffffffdg77/cfffffcg20/dg29/dg11/5g27/7feg11/eg33/7g29/7f7fffffefffffffff7f6g176/df",
  "fffffdg11/dg25/6fffffeg11/6g33/7g19/eg17/eg11/7g329/7g43/5dffdg17/dfffff5g11/5fffff7ff",
  "effffffff7fffffffff7g77/5fffff5g11/7fffff7f7g20/eg17/cg12/7g17/7f7g55/cg17/eg67/6fefff",
  "eg13/eg63/7fefff6feg12/"]

/-- Packed bitset 53 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask53 : Nat := sunMask% [
  "g20/cffffdg23/ddg168/7f7f7g43/7g23/7f7g17/7f7g33/eg51/efefffffffffefffffefefffffefffeg",
  "51/557fff7f7g29/7ffff55fff777g123/6g12/dfffffdg16/cfffff7dffff7g72/cfffffcg17/eg32/dg1",
  "1/dg23/efff7g13/eg33/7g29/6fffffffefffff7fff7f6g111/7g19/dg26/77fdg14/dffdfff5g11/5fdf",
  "ffffff777fffff7fffffef6g17/6g33/7g19/eg29/7g23/dg53/dg14/dffdg277/55ffdg17/dfffff5g17/",
  "7g11/7fffffffef7g13/4g29/dg23/4fffffffff5fcfff5f6fffffffff7f6fff7f7fefeg15/eeg16/eg11/",
  "7f7g17/7f7g55/cg17/effffffdg17/dg42/6fffffeg45/7g19/eg17/6fffff6ffffffff"]

/-- Packed bitset 54 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask54 : Nat := sunMask% [
  "ffffffffefeg11/efffdfdg20/ddfffffffefffffffffdg25/effcg19/ddg10/efffffcdg16/dddfffffdf",
  "ffdg37/dfffeg10/77f6ffff76g33/7eefffffffff76g16/7e6g10/6g28/77g10/77ff6f7g15/effffffff",
  "7fffff7g16/77ff6f7g11/7fffeg32/eg26/dffdffdf5eg10/dg11/7efffffeffef5fffeg35/ee6eg14/66",
  "76eff7f7ffef7g21/efeeffffffef6666eg14/7f7fffd64ffdffdfffffffffd7dg14/cf74fff5ffffef7g2",
  "1/cdedffffffffeff7g16/6f6g14/ee6fffffeg16/76eg10/6g17/cfffc7c7ffffc4g23/efffeeeg11/eff",
  "f6g18/6effff7ffff7g18/eefff7e7fffff7ffffeeg14/767g15/6f6ffffeeg14/6676fffff7ffff7g21/6",
  "efefffff7fff6e6ffeg13/77g17/77f7f7g15/5fd5ff5df5g15/dffffff55ff5d5f7ffff57g23/6ffffeef",
  "ffffffffe66fff6g18/7g10/7eg17/7effffeg11/66g55/dfdfdg29/dg13/cfffdffdffdg15/efefffffff",
  "ffeg21/eg11/effeg17/eg143/77ffef67g13/7g20/6ef7fffffeg21/6g10/eef6ff66feeffeg15/45g11/",
  "7g20/4f55ffdff5ffdg20/5g11/dffff57ffefcdg10/7f7g21/ddg16/54efffffffff5g17/746g11/effff",
  "fffffefeg14/dffffdffdfffff7ffeffdg14/eff7fffdf7g15/dfffffffdffeg11/eff7g16/6fefffeg11/",
  "7fefff6eg14/6ffeffffffffef7eg17/eff7f7fffffffef6f6fefefeffffffff"]

/-- Packed bitset 55 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask55 : Nat := sunMask% [
  "g49/ddg17/dg28/cg121/7f7g39/7g11/7g17/7f7g55/eg71/eg65/df5g35/dfffeg35/eeeg16/efffff7f",
  "fffeg36/eeg23/eg16/d7g15/dffffffdffffef7g71/eg23/7g43/7g27/eg17/6g29/7g31/7g61/76g12/7",
  "g39/eg53/dfdfffddg24/dg37/7g17/7fff7g29/7g127/dg17/dg21/eg11/eg33/eg185/7g23/7g48/eg18",
  "/eg33/5f5fffdg43/dfffefcg11/7f7g39/5g11/5g17/7f7g21/eg58/dg17/dg42/6fffffeg11/7fffff6g",
  "27/ef7g35/efffeg10/"]

/-- Packed bitset 56 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask56 : Nat := sunMask% [
  "g49/ddg17/dg28/cg121/7f6fffffeg45/7g17/7f6g55/eg71/eg67/7g35/5fffeg144/dg16/dffffffdff",
  "ffeg141/4g27/efeg11/eg33/7g19/eg11/7fffffeg123/7g21/7g23/7dg17/dffffff5g13/7g23/7fffff",
  "eg11/6fff7g29/7g19/eg17/6g55/dg33/dg13/dfffdg21/efefffffffffeg33/eg165/7g19/7g23/7g27/",
  "6g11/ef7fff6ffeffeg49/5fffffdg43/5fffeg13/7f7g21/dg29/5g17/7f6g11/eg43/eg24/dg17/dg42/",
  "6fefffeg13/efff7g27/eg33/efff6fefeg10/"]

/-- Packed bitset 57 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask57 : Nat := sunMask% [
  "ffeefffffefffffdffffdfffffdfdg20/ddg16/dfdfffffcdg23/eg117/67e6ff6f7efff7g35/7fffff76g",
  "16/7f6ffffffff6f6eff67f6g23/eg11/eg53/eg17/efffffeffffffff7g17/dg28/557fff7f7fffffffff",
  "dddg16/7ffff755fff777g23/5fffffefff64fdg14/64f5ff5577df7f7fffffffffdddfdfff7fffffeffff",
  "fffefcccg18/7fff7f7fffffffffdfffff5g16/45f4ff75ffff7g20/4g14/4g129/efff6fefff7f7fffffe",
  "g22/6fffff7ffff77g17/eeg16/eefffff7g116/777g10/7fffffffdg19/7ff5ff7575dg14/dffdfff55ff",
  "fffffff5f5dfffffff77ff7fffffffffef6fffffefff7f7fffef6ffffeg17/7g10/7eg17/6effffefffff7",
  "ffff766g15/eg17/efdg19/effeg28/eedg10/effdfffdffffeg11/eefffeg11/eg21/eg31/eeg40/7g41/",
  "77g16/dfffff77g11/7ffff77ffff7g10/7f77ff6f7ffffff5fffffff77fdg15/7f6ff57ffdg13/dfffdff",
  "fff4ffeg10/6ff66ffefeeg14/77fffff5g27/4ff5fffdf5ff7ff7g17/5fffffffff7fdfffd57g15/e667f",
  "ffffffff7fffffffff6efcg14/6cf4ff7df7ff7f7g17/6c7ffffffffcffff6g36/dffffeffdg14/effdfff",
  "df7fffff7ffffffffddfffffffdg34/6fefffefeg11/effffeg14/6ffeffffffff7ffeg16/eeg12/efff6f",
  "efff6efffffff"]

/-- Packed bitset 58 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask58 : Nat := sunMask% [
  "g49/ddg168/7f6ff7g48/7g17/7f6g187/dfffffff7g35/5g148/dg16/cffffff5g40/cg129/efffefeg11",
  "/eg33/7g19/eg17/eg169/7g18/dffffff5g37/6fffffeg11/6g33/7g19/eg17/6g15/eg19/dg19/eg33/d",
  "g13/dfffdg245/dg31/dfffdg17/dfffffcffeg10/efffeffeffeg15/7g83/5g17/6f7g51/7g17/7f7g50/",
  "dffffeg17/effffffdg17/dg42/6fefffeg13/eg19/6g45/efff6fefffeffffffff"]

/-- Packed bitset 59 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask59 : Nat := sunMask% [
  "g219/7f6g45/7fffff7g17/7f6g53/eg53/eg17/efffffeg61/7f7g28/7fffff55ffff7g160/4g11/7g35/",
  "cg129/efff6fffffff7fffffeg33/7g19/eg17/efffff7g137/dg19/7ffffff77fdg14/dffdfff5g13/dff",
  "ffffff7g12/ef6g11/7fffff6g33/7g19/eg17/eg15/eg19/dg19/eg31/efdg13/dfffdg129/7g41/7g23/",
  "7g40/effffffffdg35/dg17/dfffffdg38/77g40/dg35/7ffffff5g17/6f7g19/6eg16/6g11/7f7g17/7f7",
  "ffffffffcffffeg41/eg17/effffffdg16/ddg42/6fffffeg33/6g11/7g19/eg17/6g14/"]

/-- Packed bitset 60 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask60 : Nat := sunMask% [
  "g487/7f7g28/7fffff55ffff7g24/5fffffffff6cfdg14/64f5fff577df7g11/dddfdg19/dddg24/7g32/4",
  "ff4ffffffff7g20/4g14/cg383/7ffdfff77g16/dffffff5dfffffffffdfdfffffffff7g24/7f7fffff6g2",
  "2/7g29/7eg10/7ffff776g35/dg22/eg28/eedg13/dfffdg236/effffffffdg35/dg62/77g36/5fffdf5ff",
  "fff7g17/dfffffffff7fdffff57g28/7g41/7g78/dg17/dfffdf7fffff7ffffffffddfffffffdg59/eg14/",
  "6ffeffffffff7ffeg16/eeg16/7g14/"]

/-- Packed bitset 61 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask61 : Nat := sunMask% [
  "f6666ff6262fff2e2ff62faff63f2ffffffffef32ffffffff632fff7227fffaffffeaaaffe323fffaaafff",
  "eaeffee67ff7262ff6a22ffdc88cfd8f8dffbefefc8ffcfc8faefffffffc988cfc8f8cfc888cffaaeeff8f",
  "9cfca8fcfc988dfff88cffeaeefc888cfdae8efc8c8cfff337f7f73ffff33g22/3b7f7ff3ff7f737f7f377",
  "ffff37fff337fff7f7fffbbffff377fff337f7fff7f7ff37ff2fa6ff272fffaefeff2fa6ff6f27ffffffff",
  "2626ffef26ff26afff3777ff2f26ff26f6ff7667ffaeffff6666ff2626ff262effa6f7f51f15f5153dff9d",
  "9ff55fb7f73f37fffffffd111df5bf15f5139ff7737fffdf55ffffffff111dffbfbfff5155fd1515f57577",
  "fffffff6f636f4f4fdfff454feffbdfcff16g13/4ff14f4f414f7f676ffff9ff4f414fcf495fffc9cfffcf",
  "cfcfc9ef7f416f4f434f48f04f40f0fff2f27f48fa4f40f26fffffffcff84f48f04f40f04f72f76ff0f84f",
  "46f44fc5f45ff8ffcffff45fc5f44f52f16f48f04f40f05f40f2dff8f05f40fbdf40f07ffffffff2f27f4c",
  "f45f40fa5ff3f67ff0f05f40f45fd1f0dff8fddff5f45fc0f05fd2f07f68f05f43224f436adff3224f4bfa",
  "4f43f2efffffffc76f4f5bf35f43224f73366ff3f25f6ba24fc33a5ffbbacff7264fcbfacf5366ffff364g",
  "109/c41c4f6676fffff44f44fe4f54f46fffffffc4145f4cf44f44144f77377ff4f44ffc944fdd14dffede",
  "cff414cfffffff5654ef4c154f4f2f4f4f61dfff214f5ffb4f4ff96fffffffcf214ffff54f4f214fff277f",
  "fff5ff5f315feff37ffff9cfff254fff214f5ff16f4f6f5fc8cfcffbfbfffc88cfc8facff9f9ffffffffce",
  "c8cfe8fccfc88fcffaaeeffff8cfc888dfdfa8dff8a8cffeaeefd888cfdac8efc888cg109/c988cfcf40df",
  "ff004f62faff62ff6fffffffc1004f6fff4f40204ff2266ff1f04ff0f04ff1085ffffffffc8ccfc220cf52",
  "406f48034f40085f4450dff000df40fe5g19/48f25f41005f76667ff8f8df40007fc1005ff88cdff62f7fc",
  "f005f53517f4f015fc1004fc15fdff1024fd1fb4fc1f06fffffffd1004ff9f04fc1004ff3666ff1f84ffdf",
  "64fc30f5ff98fcff50c4fdf004ff3627fff666f44655f6262fff0225f51fb5f40f07fffffffc0005f4ff45",
  "f44ffff72267g13/c1185ff888dff4fc5fc0015fffffff4f005fe0f44fc1ffdff0f84fffffffc0f06fffff",
  "fff4f44fcff04fd0f04ff2f66ff2f0ffc0f24fcff45ff8facff4f44fe0ff4fd7ff6fcff8cf622fff6262ff",
  "fe22ff62faffeafaffffffffe22fff6af2ff7e66ff7af6fff2f2fffaaaffeb22fffaaafff626ffe22ffff2",
  "72fffa62f"]

/-- Packed bitset 62 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask62 : Nat := sunMask% [
  "f7f6fff766fffffffff66g28/677fff766g10/effffff6g15/ef6fff7e6ffffe6g113/7f7f7f7fffff7g33",
  "/7f7g23/7f7fffffffff7f7fffffff7fff7fffff7fffffeg17/eg27/eg19/eg15/efffffefefffffefffef",
  "ff5g17/55g22/dfffff55ffff777g28/57fffff7fff777g117/4fff4f66ffffffff7f4cff4fdcffeg13/cc",
  "ffcf64ffcf76g11/effcfcfff5g11/5fefff4f76ff6ffcff4f4fff5f66ffffffff7f44ffdfccg16/eeffff",
  "eeg17/cffffffffdffefffff5ff5fefff5ff6ff7ffeff7fefefef6f7fffffffff6fffefefffeg19/6fefef",
  "7f7g13/efff7g11/6fffefffef7f6fffff7feg217/7fef6f7f7fffff7f7fffff6fffffeg17/ef7fffffff6",
  "g19/7g11/7fff6g11/7f7fdfffdg11/dffdffdg71/dg129/6g10/6fffffeffeg17/eff66feffe6g10/effe",
  "g14/effffffffefff6f7ffeefefdfffdf76g34/ccffdf45ffdf7g17/cfff5ffefffff6ff7fffff5f77ff7f",
  "ffffffcf7f4fef7fffff7f5fdfff4fefffeg17/cfffffcg17/cfcfff5fffffffff7f5fff7f4fff7f7fff7f",
  "6fcf6f5fee6fffff7f7f5dff5fceg16/cfffdf4dfffffe6g15/cf7f5ffefffffcffdfeg13/6f5feg23/cg1",
  "7/cffffff4fffff6g11/dffffcg12/4g22/6f7ffffeffffff7fff76ffffeeg17/effff7effff7eg11/efff",
  "feg12/67fffff7ffff67fffff7ff"]

/-- Packed bitset 63 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask63 : Nat := sunMask% [
  "f7f7fff7g11/7g55/7g15/ef7fff7f7fffff7g113/7f7f7g67/7f7g19/7g97/eg17/efff7g17/5g37/7g29",
  "/7fffff7fff7f7g117/6fff6f6g11/5fff5fddffeg13/ddffcg23/cfefff5g11/5fefff4f7fffffffff6g2",
  "6/dg59/dffdfffffdg17/ef6g11/6fffefeg31/7g29/7fffffffff7fffffff7feg221/6g17/7fffffeg27/",
  "6g35/7g11/7f7g23/dg71/dg177/eg41/efffffeg46/dffdg25/cfff5g11/7fffff5g15/7f6g17/4fffffe",
  "g17/cg23/cfffff7fffffffff7f5fff7fffff7fffff7f6fff7f7feg17/cg17/cg13/6g15/cf7f7ffffffff",
  "dffffeg17/eg23/cg17/cg24/dg17/dg22/6f7g15/7fffffeg47/eg19/7fffff7ffffffff"]

/-- Packed bitset 64 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask64 : Nat := sunMask% [
  "g219/7f7f7fffffff7g59/7f7g19/7g115/efff7g85/7fffffffff7f7g117/4fff4f6fffffffff7fdfff5f",
  "dfffeg14/dg28/cg15/5fefff4f7ffffffdffcg17/7fffffdffdg50/dg11/5fffffdg17/ef6g11/efffffe",
  "g49/7g11/7fffffffff7f6fffffffeg221/6g17/7fffffeg17/efffffffffeg31/7fffeg15/dfffdg11/df",
  "ffffdg71/dg219/efffffefffdfffdg37/cdg28/cfff5g11/7fffff5f7g119/df7f7feg11/dfff7fcg17/c",
  "g13/eg15/cf7f7g13/eg17/eg23/cg17/cg65/ef7g21/eg47/eg19/7g14/"]

/-- Packed bitset 65 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask65 : Nat := sunMask% [
  "g219/7f7fff7fffff7g35/7g23/7f7g53/eg63/efffffffefffffeg55/7fffff7f7g28/d7fffff7fff7f7g",
  "135/cg23/efffff7fffff7g17/eg17/efffff7g123/efff7g13/eg33/7g29/6fffffffeg231/ef6g11/7ff",
  "fff6fffffeg95/dfffffdg71/dg129/6g41/7g47/eg58/dffdg23/5g17/5fffff7g11/6fff7fffff7f5fdf",
  "ff4fefffeg23/dg23/5fffffffff7fffff7f4g15/6f7fffefffff7f7fffffffcg17/cfffff5dffffff7g15",
  "/cf7f7ffffffffdffffeg41/cg17/cffffffdg17/dffffcg37/7g11/7fffffffffeg29/7g17/eg19/7g14/"]

/-- Packed bitset 66 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask66 : Nat := sunMask% [
  "g219/7f7fff7fffff7g59/7f7g35/eg17/eg71/efffffeg49/dg11/777g29/7g129/6fff6g13/cfff4fdff",
  "feg25/7g17/eg17/efff4fffff6g171/7g29/7g237/7fff6g17/7fffffeg27/eg19/7g47/dfffffdg71/dg",
  "129/6g142/dg32/5g17/5fffff7g115/ef7f7fffefffff7fffffffffcg47/cf7f5g13/eg17/eg23/cg17/c",
  "g12/7g16/cg35/ef7g16/7ffffeg29/7g17/eg13/7fffff7g14/"]

/-- Packed bitset 67 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask67 : Nat := sunMask% [
  "g127/dfffdfddg11/dffffeg13/effffdg10/cfffdfffefdfffffffefefffffefffddffdfff7f7f7f7ffff",
  "f7g23/7g35/7f7g15/7g19/eg11/efffffeg15/eg41/eg13/efffffffffeg16/dg22/dfffffdg33/dg17/d",
  "g121/cfffcfeg11/dfffcfdfffeg35/dfffffffcfffffffffdfffffffefffcfffffefdfffcfffffdff7fff",
  "fffff7ff7ffdffdg11/7g23/5ffdg11/dffdffdg11/dfffff7fffffff4f7fff6g11/cfffffcg11/df6g15/",
  "7g19/7g11/7fffffffff7f6g225/5fff4fffefffffffcfdfff5fffffefffffffffefffffffefffffffffeg",
  "19/7g15/efffffff6fdfefffffffdffffffffdffdfffffdg13/dg57/dg129/6fffffff6ff7ffffffffeg17",
  "/eg14/7g32/efffffffffefefdfffdffffffff5ffffc7ff5g19/cdg10/7ffffffdffdfffffffcfff5fffff",
  "dg11/5f7fff7g115/4f7f5fe7effff5ffffd7ff5fcg12/57fffcg29/cf7f5ffdffdfffffffefeg11/efdfe",
  "g23/cdffeffffffff5ffffcfffeffffffff7g16/cg29/dfffdfef7fffeg11/e7ffffeg11/e77g15/7g17/e",
  "g13/7fffef7g14/"]

/-- Packed bitset 68 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask68 : Nat := sunMask% [
  "g131/dg53/dg15/eg13/dfff7f7fff7g29/7g35/7f7g35/eg17/eg15/eg55/efffffffffeg45/dg285/dg1",
  "7/dffdg50/dfffffdg11/dfffff7g13/7g31/6g35/7g11/7fffffffff7f6g229/cfffefffffffdfffffdff",
  "fffefffffffffefffffffefffffffffeg35/efffffffeg231/7g99/dfffdg13/dfffdg19/cdg28/cfff5ff",
  "fffdg11/5f7fff7g115/cf7f5fefefffffffffdfff5fcg13/7fffcg29/cf7f5g13/efeg15/eg23/cdg16/c",
  "g59/dfffffef7g21/eg13/7g33/eg19/7g14/"]

/-- Packed bitset 69 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask69 : Nat := sunMask% [
  "g127/dfffdfddg46/cfffdg13/efeg91/7g35/eg17/eg15/eg65/eg45/dg285/dg17/dffdg35/dg14/dfff",
  "ffdg11/dg31/dg79/eg229/dfffefffffffdfffffdfffffefffffffffefffffffefffffffffeg35/efffff",
  "ffefffeg327/dfffdg13/dfff5g19/eg18/dg10/cfff5fffffdg11/5f7g119/4fff5fffefffffffffdffff",
  "fcg47/cfff5fffffdfffffffefeg40/dffeg186/"]

/-- Packed bitset 70 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask70 : Nat := sunMask% [
  "g329/eg17/eg71/eg55/dg173/cfffcg17/cfdfffeg43/dg17/efffcfffffeg115/eg17/efffffeg29/7g1",
  "9/7g11/7g245/eg19/efffffffffefffffffefffffffffeg35/efffffffeg11/dg11/dfffffdg13/dg57/d",
  "g140/7ffffffffeg17/eg47/eg17/dg17/5g53/5g17/5fffff7g115/cfffdfffeg15/cg47/cfffdg13/efe",
  "g43/eg17/effffffff7g52/ef7g16/7ffffeg12/77g15/7g17/eg13/7fffff7g14/"]

/-- Packed bitset 71 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask71 : Nat := sunMask% [
  "g127/dffffffdg11/dffffeg29/cfffffffefffffffffeg205/eg69/dg389/eg17/efffffeg307/eg29/eg",
  "17/eg286/7g41/7g65/7g41/dg154/cfffffffeg15/eg12/dg34/cg17/eg72/7g159/"]

/-- Packed bitset 72 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask72 : Nat := sunMask% [
  "g219/7f7fff77ffff7g27/7fffffff7fffff7g17/7f7fffffffff77ffff7g37/eg57/eg11/efefffffefff",
  "fffff7f7fff777g32/dg11/7777g27/555ffdf55fff7g12/6f6fffffffff5g13/eg13/4ff56fff7fdf7g11",
  "/dfdddfff6f7fffefffffcfffcfddg23/7ffffffffdg17/cffcff6ff4ffffffff7ff7g17/4g11/5ffcg127",
  "/efffff6g18/eg17/7g10/7g18/eg10/67fffffeg123/77e6g17/cg13/e7fc5f6ffc6ff55fdg14/dfddfff",
  "5cdffffefffdddfffffffff7fdg10/ef6fff77ffff7f7fffff6fffffeg11/effff7g11/7g17/77g10/7fff",
  "f776g15/eg19/dg13/effeffedfeg11/eg28/efffdfffdg129/6g30/effffff7fff7g18/ddfff6c5ffffff",
  "fffcdffff6fdffffc7g23/dfffffdg26/dffdg22/ddg22/dfffffffff7f76ff77fffff5f5fffff4fedffef",
  "ffffffdffd6ffdf57ffdffdffff7g18/5ffffffff75dffff574g14/76f7fffefffff7fffffffffeg11/c5f",
  "f7fffff7ff5g24/7f7ffffffff5ffffcfcg19/7g22/dg17/d7ffdffdffff7ffffffffddffdffff55ffffff",
  "ffdfdg12/7ffffffff76ffff76g15/eg11/e7ffff6ff7ffffffff7ff7g16/67g10/67ffff6ffff7fffffff",
  "ff"]

/-- Packed bitset 73 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask73 : Nat := sunMask% [
  "g219/7f7fff7fffff7g35/7fffff7g17/7f7fffffffff7g43/eg57/eg11/efefffffeg10/7g50/7f77g27/",
  "575ffff7ffff7g127/7g32/6ff7ffffffff7g20/5g11/5ffcg133/6g36/7g10/7g29/6g131/7g39/7fffff",
  "f77g23/7g22/7g12/ef6g11/7fffff6g22/7g29/77g10/7g42/dg67/dfffdg129/6g41/7g36/dffff6g67/",
  "dg22/ddg38/77fffff7f5fffff4ffdg19/5fffdffdffff7g18/5ffffffff77dffff7f4g15/6f7fffefffff",
  "7fffffffffeg24/dg24/7f7ffffffffdffffcg44/dg17/dfffdfffffff7ffffffffddfffffffdg34/7g21/",
  "eg17/6g11/7g31/7fffff7g14/"]

/-- Packed bitset 74 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask74 : Nat := sunMask% [
  "g225/77ffff7g41/7g17/7g11/77g42/eg57/eg13/eg55/dg11/7777g28/7fffdf7dg131/7ffffffffdg35",
  "/7ff7g17/5g11/5ffcg170/7g10/7g29/77g150/eg19/6fffeff7g24/7g42/7g18/eg16/7g11/7g17/7g11",
  "/7g42/dg20/dg46/dfffdg129/6g77/edffffffdg35/dg26/dffdg171/efffff7fffffffffeg24/dg40/cg",
  "44/dg17/dfffdffdffff7g17/5g11/dg44/eg17/6g31/7g11/7fffff7g14/"]

/-- Packed bitset 75 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask75 : Nat := sunMask% [
  "g226/7g32/7g44/7g42/eg71/efffffeg49/dg11/7f77g27/55dffdf5ffff7g24/5g27/6ff5ffff7fff7g1",
  "1/dfdfffff7fffffefffffefffcfdg24/7g26/effeffeg11/7g20/4g11/5ffcg363/cg17/df6ffcffff5fd",
  "g14/dffdfff5cfffffffffdddg11/dg16/77ffff7g25/effff7g29/7g11/7ffff77eg35/dg13/effeffeff",
  "eg40/efffdfffdg129/6g41/7g23/6eg16/7fdffffeg24/dfffffdg29/dg62/77fffff7g30/7g11/7g27/7",
  "ffffff77g28/7fffffffffeg11/ddg11/dg35/dffffcg44/dg17/dfffdfffffff7ffffffffddffdffff5g2",
  "4/7g15/eg33/6g31/6g11/6fffff7g14/"]

/-- Packed bitset 76 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask76 : Nat := sunMask% [
  "g347/eg57/eg13/eg20/77g33/dg11/7f77g28/7fffdf7g29/7g27/4ff5ffff7fff7g19/6g11/efffcffdg",
  "50/cffdffeg32/dg11/dffcg363/eg13/efffff6g31/7g61/eg16/7g29/7g17/7eg35/dg67/dfffdg171/7",
  "g23/6dg11/dffffffdg35/dg29/dg69/7g30/7g11/7g34/77g22/eg15/eg12/dg11/dg40/cg44/dg17/dff",
  "fdfffffff7g17/5g24/7g15/7g15/eg17/6g31/7g11/7fffff7g14/"]

/-- Packed bitset 77 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask77 : Nat := sunMask% [
  "g347/eg52/effffeg12/eeffffeg15/dfffffdg28/dffdg44/dffdg29/77feg23/4ff5efffffff7ff76g13",
  "/efeg15/cffdg23/cg12/cfffffefffffffcffcffeg15/effffccg10/cffffffefffffffcffdcffffdeg13",
  "0/7g21/7fffffff7ffffffff77fffff7g25/7g137/effffffffeg23/6ffeffffffff77fffff7g13/efffff",
  "eg34/effffff7ffffffffefffefffffffefeffffff7g10/e7fffff7ffffffffeff7ffffffeg10/7efffffe",
  "g20/dffdfffffdffdg10/dffffffdg46/dfffdffffdg125/ddffffffff7ffffffffeffffffff7efffffffe",
  "g14/7fd4fffffffffedg11/dffffffcg20/dfcdg11/dg22/eg11/efffdfcdg10/eg17/edffffdg124/eg15",
  "/eg12/dg34/cg17/cg27/dg16/ceg16/ceffffffff7f77ffff6g11/4fffffefffff5g27/7g10/e7ffffeg1",
  "1/e7ffff6g18/7g10/eg34/"]

/-- Packed bitset 78 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask78 : Nat := sunMask% [
  "g347/eg57/eg13/eg55/dg50/dg144/cfffffeg34/ddg10/dg14/efffcfffffeg169/7g32/7g244/eg19/e",
  "fffffffffeg17/e7fffff7g11/7g18/eg29/dfffffdg13/dffffffdg50/dg140/7ffffffffeg17/eg14/7f",
  "feg22/dffffffcg35/dg38/dffdg29/dg129/eg15/eg12/dg34/cg17/eg44/dg27/7f7fffff7g11/5g11/d",
  "g38/e7ffffeg11/e7ffff7g29/eg34/"]

/-- Packed bitset 79 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask79 : Nat := sunMask% [
  "g405/eg40/dg28/dg404/7g71/7g146/eg35/77fffff7g54/effffff7g22/eg17/e7g14/eff7g45/dg11/d",
  "g10/dffffffdg191/7g41/7fdg23/dg81/dg162/eg15/eg12/dg34/cg17/eg44/dg27/7f7g17/7g11/5g12",
  "7/"]

/-- Packed bitset 80 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask80 : Nat := sunMask% [
  "g347/eg57/eg13/eg20/dfffffdg28/dg47/dg32/7g26/4ff5efffffff7ff7g14/efeg15/cffdg23/dg26/",
  "cffdffeg32/dg14/cg383/6g73/effffff7g12/eg16/7g10/e7g17/7ffffffeg11/eg35/dg13/dffffffdg",
  "46/dfffdg131/dffffffff7ffffffffeffffffff7ffffffffeg14/7ff7fffffffffedg11/dffffffcg20/d",
  "ffdg11/dg38/dffdg159/eg15/eg12/dg34/eg17/cg44/dg17/dg11/7g17/5g11/dg27/7g16/eg11/e7fff",
  "f6g18/7g45/"]

/-- Packed bitset 81 in the quad geo1r04pos z certificate. -/
noncomputable def certificateQuadGeo1R04PosZMask81 : Nat := sunMask% [
  "g400/effffeg12/eg27/dg28/dg80/7g26/5ff5ffffffff7ff7g16/eg18/dg23/cg26/dffcffeg20/eg11/",
  "dg17/dg347/eg32/7g32/efffffeg41/7g29/7g11/7g14/eff7g57/dg10/dffffffdg191/7g41/7fdg23/d",
  "g27/dg53/dg162/eg15/eg12/dg34/eg17/eg44/dg17/dg11/7g17/7g11/5g127/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R04PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R04PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R04PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R04PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R04PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R04PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R04PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R04PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R04PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R04PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R04PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R04PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R04PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R04PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R04PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R04PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R04PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R04PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R04PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R04PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R04PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R04PosZMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R04PosZMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R04PosZMask23
private noncomputable def m25 : Nat := certificateQuadGeo1R04PosZMask24
private noncomputable def m26 : Nat := certificateQuadGeo1R04PosZMask25
private noncomputable def m27 : Nat := certificateQuadGeo1R04PosZMask26
private noncomputable def m28 : Nat := certificateQuadGeo1R04PosZMask27
private noncomputable def m29 : Nat := certificateQuadGeo1R04PosZMask28
private noncomputable def m30 : Nat := certificateQuadGeo1R04PosZMask29
private noncomputable def m31 : Nat := certificateQuadGeo1R04PosZMask30
private noncomputable def m32 : Nat := certificateQuadGeo1R04PosZMask31
private noncomputable def m33 : Nat := certificateQuadGeo1R04PosZMask32
private noncomputable def m34 : Nat := certificateQuadGeo1R04PosZMask33
private noncomputable def m35 : Nat := certificateQuadGeo1R04PosZMask34
private noncomputable def m36 : Nat := certificateQuadGeo1R04PosZMask35
private noncomputable def m37 : Nat := certificateQuadGeo1R04PosZMask36
private noncomputable def m38 : Nat := certificateQuadGeo1R04PosZMask37
private noncomputable def m39 : Nat := certificateQuadGeo1R04PosZMask38
private noncomputable def m40 : Nat := certificateQuadGeo1R04PosZMask39
private noncomputable def m41 : Nat := certificateQuadGeo1R04PosZMask40
private noncomputable def m42 : Nat := certificateQuadGeo1R04PosZMask41
private noncomputable def m43 : Nat := certificateQuadGeo1R04PosZMask42
private noncomputable def m43c0 : Nat := certificateQuadGeo1R04PosZMask43
private noncomputable def m44 : Nat := certificateQuadGeo1R04PosZMask44
private noncomputable def m45 : Nat := certificateQuadGeo1R04PosZMask45
private noncomputable def m46 : Nat := certificateQuadGeo1R04PosZMask46
private noncomputable def m47 : Nat := certificateQuadGeo1R04PosZMask47
private noncomputable def m48 : Nat := certificateQuadGeo1R04PosZMask48
private noncomputable def m49 : Nat := certificateQuadGeo1R04PosZMask49
private noncomputable def m50 : Nat := certificateQuadGeo1R04PosZMask50
private noncomputable def m51 : Nat := certificateQuadGeo1R04PosZMask51
private noncomputable def m52 : Nat := certificateQuadGeo1R04PosZMask52
private noncomputable def m53 : Nat := certificateQuadGeo1R04PosZMask53
private noncomputable def m54 : Nat := certificateQuadGeo1R04PosZMask54
private noncomputable def m55 : Nat := certificateQuadGeo1R04PosZMask55
private noncomputable def m56 : Nat := certificateQuadGeo1R04PosZMask56
private noncomputable def m57 : Nat := (sunMask% ["g2160/"])
private noncomputable def m58 : Nat := (sunMask% ["g2160/"])
private noncomputable def m59 : Nat := certificateQuadGeo1R04PosZMask57
private noncomputable def m60 : Nat := certificateQuadGeo1R04PosZMask58
private noncomputable def m61 : Nat := certificateQuadGeo1R04PosZMask59
private noncomputable def m62 : Nat := (sunMask% ["g2160/"])
private noncomputable def m63 : Nat := certificateQuadGeo1R04PosZMask60
private noncomputable def m64 : Nat := certificateQuadGeo1R04PosZMask61
private noncomputable def m65 : Nat := certificateQuadGeo1R04PosZMask62
private noncomputable def m66 : Nat := certificateQuadGeo1R04PosZMask63
private noncomputable def m67 : Nat := certificateQuadGeo1R04PosZMask64
private noncomputable def m68 : Nat := certificateQuadGeo1R04PosZMask65
private noncomputable def m69 : Nat := certificateQuadGeo1R04PosZMask66
private noncomputable def m70 : Nat := certificateQuadGeo1R04PosZMask67
private noncomputable def m71 : Nat := certificateQuadGeo1R04PosZMask68
private noncomputable def m72 : Nat := certificateQuadGeo1R04PosZMask69
private noncomputable def m73 : Nat := certificateQuadGeo1R04PosZMask70
private noncomputable def m74 : Nat := certificateQuadGeo1R04PosZMask71
private noncomputable def m75 : Nat := certificateQuadGeo1R04PosZMask72
private noncomputable def m76 : Nat := certificateQuadGeo1R04PosZMask73
private noncomputable def m77 : Nat := certificateQuadGeo1R04PosZMask74
private noncomputable def m78 : Nat := certificateQuadGeo1R04PosZMask75
private noncomputable def m79 : Nat := certificateQuadGeo1R04PosZMask76
private noncomputable def m80 : Nat := certificateQuadGeo1R04PosZMask77
private noncomputable def m81 : Nat := certificateQuadGeo1R04PosZMask78
private noncomputable def m82 : Nat := certificateQuadGeo1R04PosZMask79
private noncomputable def m83 : Nat := certificateQuadGeo1R04PosZMask80
private noncomputable def m84 : Nat := certificateQuadGeo1R04PosZMask81

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [54010, 17100, 19396, 17083, 31497, 33676, 30721, 53199, 134171, 25199, 33716, 76417, 61859,
    76480, 46080, 59589, 154596, 139287, 31254, 13913, 124671, 46385, 25511, 76509, 144087, 33918,
    5694, 183761, 13797, 13650, 153185, 71924, 38841, 71989, 97557, 51188, 49318, 206495, 149842,
    103650, 31027, 140085, 54611, 95643, 24264, 14930, 130839, 62039, 49329, 34084, 39712, 46322,
    30751, 22724, 200365, 6778, 39618, 34726, 23542, 183057, 6628, 119573, 54371, 91206, 174759,
    1057, 94675, 208713, 54233, 6710, 61888, 61297, 164675, 67785, 39000, 14501, 136924, 144730,
    90796, 72368, 66037, 56105, 46453, 147812, 136004, 150101, 80216, 61330, 141710, 6078, 134289,
    39592, 150173, 131029, 39607, 38921, 24381, 46546, 5996, 111504, 15709, 111645, 47236, 135246,
    63154, 63180, 35726, 98669, 118865, 31684, 94829, 128415, 39936, 92797, 189678, 140266,
    111741, 87369, 127747, 14755, 14774, 121648, 105473, 145631, 63365, 191927, 149522, 187417,
    47746, 127821, 73146, 63075, 15740, 92716, 77073, 181361, 2540, 112246, 174848, 51759, 66413,
    52574, 85127, 36105, 149915, 30260, 82316, 42199, 15848, 186451, 155616, 8819, 42023, 154627,
    134532, 103446, 53634, 8220, 3296, 24456, 147844, 35924, 115747, 41696, 66293, 70973, 82223,
    63923, 85927, 63452, 145054, 140797, 105535, 93058, 51362, 141877, 40745, 20774, 154571,
    122997, 131736, 176069, 24684, 119925, 41274, 8665, 99084, 92730, 94812, 95577, 51442, 179548,
    131473, 99135, 192417, 20965, 26519, 82458, 90213, 15900, 158053, 8866, 30391, 93012, 97846,
    79585, 60174, 176871, 27332, 168996, 54460, 115867, 141244, 63898, 68903, 122697, 3065, 15804,
    41818, 175611, 98292, 141283, 68589, 56901, 47589, 118223, 134553, 36294, 32248, 93039, 90827,
    40947, 211934, 213405, 207143, 219102, 109442, 203018, 194366, 9854, 190552, 132052, 204116,
    142198, 87961, 189824, 104078, 119262, 116182, 177431, 124319, 165323, 130432, 51998, 217998,
    137865, 177456, 219118, 53721, 177507, 214896, 33548, 172176, 199151, 27866, 183895, 190994,
    53785, 64776, 158599, 217812, 207466, 122361, 134574, 116390, 171617, 70084, 216921, 205226,
    218664, 128302, 134597, 43164, 3785, 88375, 43184, 110956, 116556, 116570, 67373, 198272,
    28089, 181427, 212944, 123359, 192608, 43385, 10636, 43401, 96012, 142474, 43468, 146621,
    53887, 151595, 203565, 203392, 213758, 216239, 184109, 90299, 127576, 178846, 93821, 43739,
    198947, 185237, 190068, 196532, 207071, 210723, 104194, 58196, 74556, 11279, 219122, 48566,
    194663, 74585, 219139, 83664, 123558, 130059, 213082, 60319, 209319, 179786, 187843, 199339,
    74833, 94119, 109743, 114538, 138941, 140623, 76033, 207348, 219156, 190408, 183197, 212804,
    124033, 200812, 108229, 23341, 25067, 52320, 216384, 38432, 157150, 206181, 197979, 70391,
    117738, 29404, 120709, 161007, 117775, 198482, 164534, 211587, 29474, 162478, 194083, 164546,
    167663, 200708, 115224, 206078, 170541, 168292, 167675, 60404, 153026, 29655, 111201, 124510]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [39, 13530, 13555, 38717, 13611, 18686, 19361, 17149, 118837, 134183, 24162, 145, 110163, 50334,
    134219, 97348, 32604, 50835, 153583, 134245, 101328, 59544, 86117, 31522, 141061, 65897,
    148342, 465, 80163, 39286, 134158, 25204, 168981, 19679, 183421, 51129, 6867, 54561, 17644,
    728, 17306, 130999, 135047, 33807, 81639, 39020, 51112, 50962, 153228, 23978, 121749, 52834,
    47682, 134404, 5828, 34736, 55976, 110628, 96130, 32072, 55794, 130799, 61315, 19923, 46312,
    60549, 68741, 111679, 131180, 77936, 51202, 1424, 18987, 26658, 168532, 59958, 159500, 77340,
    48069, 191980, 35642, 80676, 14149, 55442, 136562, 49696, 124715, 141793, 39920, 122862,
    47255, 49806, 15053, 91259, 2416, 102076, 102082, 26460, 98678, 27026, 114749, 102209, 148664,
    15674, 159592, 161858, 203768, 78211, 26793, 35614, 31123, 140428, 41929, 41398, 134525,
    98945, 205547, 189569, 87773, 2994, 82354, 23132, 87789, 55088, 41629, 203898, 158565, 109464,
    198907, 3664, 183995, 203979, 218520, 143873, 109569, 125533, 10784, 128840, 184122, 156424,
    83660, 70249, 38282, 70271, 52316, 162433]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [140030, 78259, 68, 61105, 13544, 82, 6175, 18724, 19867, 121217, 80648, 38757, 33271, 38893,
    56045, 25226, 130741, 61001, 14226, 25889, 25615, 34579, 62693, 79173, 119522, 39884, 162502,
    77038, 111797, 47136, 51536, 151170, 148178, 218421]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [17117, 110158, 82, 187357, 213, 55811, 6175, 13544, 18730, 5791, 61105, 61087, 90522, 25961,
    14226, 38964, 25226, 137027, 61001, 71970, 25889, 34579, 60484, 79173, 85645, 80648, 14210,
    115585, 134760, 47029, 32261, 177328, 151170, 180399, 128764]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [140030, 78259, 68, 82, 6175, 130918, 17204, 18724, 62778, 19867, 175567, 46164, 32515, 153726,
    33271, 56045, 6312, 135206, 159460, 33742, 67581, 25615, 137027, 39884, 90547, 162502, 77038,
    153951, 111797, 7957, 41839, 15475, 137415, 87748, 170843, 54445, 20465, 114995]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [140030, 38735, 17117, 78259, 68, 187357, 61105, 6175, 46351, 130918, 18724, 71970, 62778, 5791,
    80648, 33271, 175567, 135206, 32515, 34579, 79173, 119522, 154617, 137027, 131256, 162502,
    153951, 47029, 7957, 118116, 170843, 32261, 177328, 169179, 80920, 216210, 218421, 199027]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 13555, 153141, 38717, 13544, 19361, 17149, 13611, 18686, 118839, 17117, 110158, 187357,
    50334, 101328, 59544, 32604, 153583, 61001, 50835, 134838, 71970, 61105, 134245, 180210,
    21611, 31522, 18730, 65901, 17306, 14226, 118991, 183312, 183421, 134158, 6867, 137027, 32515,
    34737, 154617, 55811, 60506, 168981, 29922, 54575, 465, 72188, 47682, 34579, 162173, 61087,
    51112, 108851, 18961, 5791, 38964, 39020, 80648, 111542, 153228, 110628, 103796, 148664,
    130799, 14149, 17543, 22640, 55976, 79173, 19859, 94845, 30142, 39965, 68741, 77936, 51202,
    1453, 40151, 102076, 26460, 114749, 77341, 86268, 77489, 31336, 81639, 55442, 49696, 22626,
    7182, 39909, 161832, 155461, 111679, 131180, 49780, 144442, 102082, 1752, 18987, 167957,
    66135, 70871, 27026, 72808, 47029, 128123, 131705, 78211, 8006, 95732, 9104, 163127, 109267,
    35430, 73753, 26793, 105722, 41929, 118116, 41398, 98945, 60143, 87773, 32261, 54154, 177328,
    195881, 203898, 180399, 109464, 119322, 216402, 109569, 213897, 116730, 181478, 213924,
    116925, 146769, 83660, 216210, 184156, 37142, 65035, 196303, 38282, 182815, 179214, 89659,
    154170, 190477, 199027, 23909]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [213, 46059, 110163, 141061, 86117, 39286, 134183, 90522, 82, 121749, 148342, 55794, 80676,
    34445, 25204, 19923, 52834, 891, 60484, 113784, 728, 25961, 101626, 59843, 5828, 87279, 55949,
    188882, 124682, 168532, 159500, 73344, 24016, 31123, 140428, 181015, 18339, 110520, 203979,
    171800, 168187]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [5511, 13530, 38735, 54183, 213, 46059, 59615, 46287, 62794, 39286, 6995, 141061, 62429, 23756,
    86117, 891, 60484, 25961, 31299, 168532, 138, 17351, 6048, 19923, 119472, 188882, 56308,
    73344, 24016, 18339, 110520, 176614, 143873, 11413, 202686, 202649]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [13530, 38735, 140030, 54183, 25445, 110163, 141061, 86117, 62429, 39286, 121749, 134183, 19679,
    52834, 81848, 728, 162502, 168532, 7957, 23132, 15053, 131256, 15674, 159500, 189758, 140428,
    124302, 170843, 203882, 183995, 203979, 10784, 80920, 202686, 202649]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [13530, 38735, 54183, 59615, 25445, 38738, 62429, 6995, 31299, 19923, 891, 60484, 119472, 81848,
    114834, 162502, 56308, 23134, 6048, 34445, 135070, 204222, 188882, 150550, 73216, 189758,
    24016, 18339, 40915, 79050, 110520, 203882, 161690, 218106, 203979, 143873, 217513, 169888,
    11413, 75927, 59063, 202686, 202649, 218218, 122009]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 13530, 13555, 38717, 19361, 140030, 118839, 68, 150015, 134183, 97348, 96614, 60434,
    134245, 55712, 55788, 25445, 67581, 86117, 121749, 61152, 46164, 135030, 62778, 17513, 32515,
    14345, 153726, 148342, 154617, 200004, 134158, 46312, 39286, 76597, 19614, 52834, 19679, 728,
    51129, 101328, 1099, 54575, 137027, 135047, 59544, 33807, 33271, 139257, 130918, 175567,
    136903, 51112, 51142, 153228, 51202, 6182, 6327, 23978, 162502, 26793, 15475, 87053, 61315,
    47682, 60549, 81848, 21643, 194311, 122862, 203502, 167939, 34805, 155517, 148664, 153951,
    15189, 159592, 159460, 7957, 31097, 35614, 47524, 95697, 41398, 68131, 137415, 205547, 80676,
    34507, 134404, 34736, 25851, 55976, 15524, 136562, 186096, 124715, 40048, 47255, 47768, 2416,
    26460, 51637, 68541, 26658, 102209, 153935, 59763, 59958, 159500, 36541, 17881, 36121, 2750,
    105722, 119704, 127941, 148077, 181722, 124302, 120029, 170843, 48069, 40915, 40941, 73913,
    186172, 20465, 82354, 24847, 177328, 169179, 142221, 197225, 71150, 174187, 218106, 203979,
    201034, 184065, 114995, 109569, 213897, 106866, 125533, 142589, 74240, 129702, 43844, 102812,
    4607, 136720, 80920, 85359, 218421, 70249, 38282, 218000, 52316, 162433, 76233, 89902, 45937]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [18686, 153583, 50273, 78259, 110163, 50334, 50835, 46214, 17204, 465, 39251, 6175, 31522,
    24162, 33742, 141061, 25279, 533, 655, 39920, 30925, 41629, 38808, 55794, 80275, 25615, 56045,
    130999, 50962, 39884, 141793, 30142, 40460, 27026, 114749, 213384, 96287, 68060, 86776, 98945,
    87748, 56967, 55096, 9921, 83422, 156424, 186502, 117757]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [13611, 18686, 153583, 110163, 50334, 46222, 65901, 141061, 50835, 31522, 145, 183421, 24162,
    23640, 80163, 39920, 30925, 166739, 96287, 80275, 6867, 46351, 50962, 141793, 102082, 131256,
    27026, 114749, 59939, 213384, 68060, 159528, 86776, 98945, 32261, 41629, 203882, 203898,
    156424, 83660, 186502, 191738]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [110163, 50273, 78259, 33407, 50334, 50835, 17204, 46214, 65901, 68526, 39251, 55868, 868,
    33742, 141061, 25279, 39512, 24162, 71961, 80275, 533, 25736, 641, 72349, 131135, 39920,
    41629, 38808, 55471, 130999, 2361, 40460, 21754, 27026, 68060, 159528, 64130, 87748, 56967,
    32261, 9921, 156424, 158865, 161358, 173300, 120672, 117747, 191738]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [110163, 50273, 134838, 17117, 33407, 145, 46222, 65901, 79108, 155344, 80197, 62845, 183421,
    641, 533, 23640, 39512, 131256, 166739, 86776, 38808, 71961, 78157, 76737, 131135, 40460,
    166546, 41855, 189758, 68060, 159528, 35542, 67318, 87748, 15490, 166713, 56967, 32261, 9921,
    213581, 158865, 70382, 186502, 108673]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13530, 38717, 38735, 13611, 140030, 17117, 54183, 110158, 81620, 145, 46222, 46164, 25445,
    59544, 33820, 135031, 29806, 134838, 38738, 17963, 130764, 32515, 61152, 121749, 65901, 80197,
    62778, 31275, 154617, 76593, 19614, 6867, 183421, 79149, 23978, 137027, 51085, 153228, 240,
    61071, 34736, 127216, 23640, 5791, 25851, 22640, 130918, 51112, 24113, 68741, 51202, 130270,
    92367, 31350, 97482, 111679, 203502, 126953, 162502, 30925, 66157, 52834, 76737, 136562,
    81848, 21643, 131135, 54824, 8276, 131256, 18987, 103796, 70871, 177231, 59939, 128123, 7957,
    68056, 86776, 66492, 54987, 137520, 68086, 41534, 47129, 9417, 68131, 205547, 124302, 95267,
    7182, 161832, 149967, 166546, 167957, 122230, 150550, 175599, 41855, 189758, 159528, 36540,
    105697, 131765, 26793, 26808, 119704, 148067, 87027, 8786, 55031, 131601, 111887, 170843,
    40915, 87773, 32261, 82112, 54154, 203882, 177332, 61629, 169179, 136254, 180399, 194513,
    181264, 219180, 211088, 174187, 186132, 218106, 203979, 36664, 216402, 109569, 106866, 4292,
    126617, 219191, 213581, 205638, 16357, 186906, 172575, 139579, 107247, 169888, 37121, 190380,
    70271, 202686, 202649, 218000, 70382, 186502, 84651, 162433, 190473, 89902, 122549, 32419,
    29569, 49130, 89943, 126822, 38698, 181599]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 18686, 19361, 118839, 187357, 134183, 150015, 86117, 13555, 76524, 153583, 101328, 55712,
    61105, 18730, 134245, 50334, 71970, 31522, 54575, 33271, 19679, 50835, 46312, 134158, 153726,
    62429, 38964, 175567, 186096, 110628, 155517, 96287, 17306, 81639, 55442, 1099, 47682, 55976,
    60549, 55811, 27026, 26658, 102209, 153935, 153951, 59763, 159592, 47029, 57125, 9274, 118116,
    60143, 3284, 203898, 119316, 184065, 213897, 74240, 184156, 196303, 38282, 89659]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [39, 46046, 25144, 18686, 187357, 118839, 19361, 59615, 76524, 153583, 101328, 33774, 61105,
    150015, 183312, 18730, 31522, 34382, 54575, 14183, 38964, 465, 80648, 62429, 22626, 119472,
    110628, 56308, 13555, 17306, 55442, 34579, 55811, 1453, 102076, 27026, 26658, 47029, 8006,
    57125, 2750, 175568, 51821, 60143, 3284, 82354, 203898, 140463, 213897, 160148, 43844, 184156,
    38282, 122009, 108673, 199027]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [5528, 19361, 18686, 31056, 150015, 118839, 121244, 155344, 17513, 134245, 33407, 14345, 55712,
    60549, 19679, 90633, 54575, 22585, 39288, 134158, 55788, 153712, 46312, 165634, 52818, 175567,
    186157, 56147, 186096, 7303, 5756, 78157, 5978, 143622, 1422, 87043, 6048, 61315, 55976, 1595,
    90547, 47768, 102082, 51637, 26658, 153935, 153951, 59958, 31097, 2750, 9274, 47524, 73038,
    98824, 48036, 66559, 68593, 166713, 56967, 20465, 114347, 171608, 55207, 119316, 127176,
    43844, 85359, 70455, 201183, 198809, 134067, 108673, 45937]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [5528, 46046, 18678, 25144, 31056, 118839, 187357, 50349, 121244, 150015, 59615, 76524, 153583,
    155344, 17513, 55712, 29852, 18730, 31530, 54575, 22585, 56147, 13738, 90633, 17239, 78157,
    31336, 6048, 62429, 153248, 158042, 186110, 47768, 73613, 33407, 17306, 55746, 186157, 51637,
    153951, 47029, 2750, 175568, 9274, 47524, 48036, 3284, 48264, 155117, 164930, 55207, 119316,
    127176, 184156, 70455, 108673]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [13530, 17117, 30705, 25144, 38735, 18678, 5599, 61859, 76417, 50349, 17278, 59589, 33820,
    13744, 124671, 59569, 187357, 134196, 134838, 19614, 59615, 130766, 38841, 76524, 59542,
    32604, 135031, 31522, 86538, 5791, 33774, 31336, 34382, 6048, 17525, 6078, 92367, 19923,
    55811, 6842, 62429, 38964, 17592, 14303, 154617, 14930, 39043, 53096, 19980, 20489, 31027,
    31810, 22640, 6877, 175511, 200365, 135070, 97360, 25881, 158042, 52915, 22020, 34695, 95216,
    135078, 79149, 61205, 148444, 149842, 148470, 31358, 26002, 136903, 183421, 137027, 72231,
    72382, 110475, 119497, 81639, 119472, 147803, 153228, 6995, 38913, 76593, 150066, 202050,
    33449, 118850, 40151, 31370, 105446, 98066, 53255, 26225, 7182, 108989, 68741, 56983, 161805,
    177255, 111741, 8276, 125833, 104755, 141814, 176694, 35751, 91328, 98097, 78966, 145881,
    114828, 178515, 121840, 41016, 215537, 114749, 15189, 178313, 188277, 165657, 153802, 82379,
    72899, 52680, 137517, 105722, 51821, 126120, 9357, 140440, 98329, 111887, 168996, 40945, 8963,
    51024, 128506, 128415, 92811, 47746, 119601, 22817, 54393, 149886, 97994, 14751, 22356,
    120883, 154268, 137119, 7804, 177231, 8341, 59939, 35920, 59969, 78211, 122697, 60731, 9062,
    173576, 68056, 41857, 166106, 125099, 82405, 3165, 72963, 118116, 158447, 87027, 149584,
    90205, 54428, 41534, 157566, 9407, 145073, 134553, 32240, 77489, 168350, 51536, 3284, 23134,
    137242, 9470, 191927, 40402, 122243, 56213, 97957, 25281, 7488, 140770, 60006, 35380, 53531,
    42139, 30268, 27230, 164907, 47909, 192417, 49926, 155837, 137546, 101911, 146016, 15426,
    47129, 57235, 51244, 81534, 174914, 93035, 30458, 27359, 35710, 3015, 51442, 47931, 153345,
    53654, 82605, 215489, 53682, 60184, 116017, 145374, 64424, 174438, 197227, 189824, 127328,
    51998, 136223, 217998, 198175, 204132, 132193, 219201, 159905, 175617, 189015, 94964, 165491,
    209768, 136254, 180399, 106338, 109464, 94979, 18407, 54283, 217391, 122361, 43086, 199227,
    130452, 198260, 155117, 219180, 48282, 21158, 205736, 83025, 214323, 151331, 16153, 204882,
    3859, 214499, 116594, 218520, 85996, 212248, 176156, 78509, 36664, 163504, 151416, 88461,
    106866, 217513, 149737, 200736, 142505, 85798, 10719, 214761, 127357, 28282, 36980, 96744,
    216521, 219230, 167144, 178820, 74293, 126617, 142653, 125540, 93854, 116930, 198947, 88749,
    43784, 162197, 132925, 179701, 205636, 93935, 116992, 83515, 112762, 125674, 214925, 219247,
    109692, 88905, 74691, 80067, 195686, 112875, 58311, 182278, 107247, 184175, 50166, 156538,
    94119, 109743, 218440, 37252, 115091, 94154, 219262, 172694, 162338, 160505, 44203, 58414,
    138600, 44263, 154066, 189537, 196140, 138716, 172777, 89219, 182434, 122486, 191203, 138726,
    164096, 216746, 33494, 180189, 161439, 44679, 48792, 147226, 48847, 188565, 129148, 44817,
    100457, 94460, 107826, 182492, 172981, 29031, 177899, 147385, 29074, 50747, 219267, 179075,
    29088, 205932, 117474, 18599, 147398, 30562, 123896, 160753, 205061, 113230, 144035, 187937,
    217666, 197110, 70194, 113369, 182708, 147412, 121952, 195716, 202686, 205996, 68328, 174600,
    84667, 207817, 117738, 190473, 212872, 213166, 45649, 216188, 214462, 45676, 121703, 120769,
    168292, 192996, 186433, 206957, 184391, 62491, 157365, 17021, 89943, 212200, 199737, 38679,
    126822]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, -1, 2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [54010, 13609, 17100, 31497, 13544, 38717, 13555, 19396, 17083, 118839, 110158, 25445, 17318,
    5644, 153583, 17291, 50334, 17149, 25549, 76480, 46080, 30721, 154596, 17306, 18730, 55774,
    65901, 71924, 25552, 61105, 153185, 213, 76509, 31267, 22097, 46385, 136422, 61087, 183761,
    31919, 465, 95643, 108901, 127888, 119573, 34445, 14528, 140085, 690, 80648, 90796, 54233,
    150173, 71985, 25511, 31684, 54371, 61330, 155330, 46453, 34579, 62693, 136004, 14501, 51087,
    76713, 131029, 197021, 60901, 140266, 103796, 25346, 93122, 62403, 61297, 14149, 34670,
    134289, 17543, 891, 127224, 14183, 144730, 70930, 110628, 39936, 30142, 144442, 102082, 35172,
    34926, 98669, 167957, 113983, 137400, 70772, 22626, 92797, 155461, 49780, 204222, 192180,
    1453, 87369, 1752, 135293, 18987, 118865, 121648, 70871, 27026, 72808, 120957, 63898, 77341,
    24594, 8457, 56758, 166641, 8665, 99080, 41921, 163163, 102333, 41975, 26519, 90215, 47589,
    137381, 2923, 118223, 110520, 103446, 82523, 32261, 93188, 178606, 151170, 167736, 142361,
    110956, 112495, 216793, 181427, 212944, 62259, 116925, 172575, 114434, 219122, 133008, 48566,
    118448, 83660, 74784, 59063, 65035, 138941, 84651, 29404, 198814, 32455, 45888, 29655]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [23493, 39, 46046, 5511, 50301, 33672, 134158, 138, 46059, 17496, 79173, 62794, 168981, 63098,
    49696, 183312, 51112, 29700, 55794, 130799, 95486, 60484, 46322, 54561, 23812, 49452, 25961,
    176114, 38282]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [23493, 41, 46046, 5511, 50301, 61024, 33676, 134158, 138, 62794, 54575, 25961, 29700, 130799,
    49452, 134761, 110844, 55794, 54356, 95486, 60484, 23812, 155379, 168981, 158501, 38282,
    108673]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [23493, 41, 46046, 33676, 134158, 54575, 54183, 62794, 19361, 130799, 46322, 183312, 183057,
    51112, 60484, 49696, 41097, 218106, 38282, 202649, 89659, 108673]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [23493, 41, 46046, 5528, 33676, 355, 22743, 183057, 6479, 51112, 49452, 25961, 134761, 110844,
    55794, 97557, 23812, 186157, 111679, 15804, 41839, 144208, 71869, 218106, 202649, 108673]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [54008, 23493, 41, 13609, 46046, 50301, 31496, 33676, 61024, 38787, 13555, 5644, 17318, 23716,
    38717, 17436, 65897, 187366, 17149, 61105, 49452, 30721, 145, 71925, 71985, 465, 22743, 355,
    18730, 127888, 76713, 155379, 108901, 131035, 136004, 14512, 23812, 54371, 213, 55794, 81192,
    34670, 207113, 130716, 134761, 167957, 110844, 76670, 31905, 97557, 891, 62693, 95486, 186157,
    70930, 39936, 92797, 54624, 155461, 46811, 102178, 34926, 98669, 31382, 18987, 118865, 27026,
    159592, 113983, 111810, 8457, 2923, 118223, 49980, 60143, 82522, 32261, 9660, 191763, 69447,
    217779, 69474, 181781, 71869, 218106, 170337, 70213, 66985, 13375, 45888]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [17100, 5511, 94623, 138, 134158, 54356, 25961, 35172, 47357, 137400, 29404, 108673]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [17100, 5511, 94623, 138, 29700, 46079, 55442, 54356, 46584, 17497, 170705, 14446, 35172, 47357,
    63308, 143818, 36280, 121529]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [17100, 5528, 155344, 46079, 35172, 47357, 36280, 206204, 29404, 32455]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [5511, 55, 25198, 46079, 55442, 46584, 170705, 14446, 63308, 143818, 36280, 206204, 121529]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54008, 13611, 25160, 5528, 46046, 33676, 38717, 81620, 155344, 38738, 25445, 97341, 101330,
    55675, 23724, 18730, 94624, 145, 65901, 22097, 76480, 95643, 110158, 6419, 141525, 240, 465,
    184685, 140085, 55746, 70761, 14183, 108901, 90796, 153185, 97557, 81848, 21643, 76509, 51188,
    153248, 21995, 22743, 54233, 61888, 31684, 17543, 127224, 183057, 23640, 19044, 15592, 1057,
    14501, 51112, 54371, 131029, 140266, 1453, 102178, 103796, 80197, 95267, 186157, 54625,
    111679, 78944, 85867, 145982, 40088, 136157, 35172, 128460, 14755, 167957, 7863, 122230,
    66157, 25346, 8819, 90832, 96550, 25917, 174828, 20089, 87280, 111645, 92797, 49780, 59873,
    91259, 97933, 129552, 34926, 131256, 32781, 63365, 77298, 56693, 9014, 77341, 41106, 57125,
    15804, 189758, 119704, 164893, 148067, 66492, 96374, 165452, 14473, 90215, 41990, 47589,
    55033, 131601, 137400, 73613, 32261, 49999, 215653, 194521, 181264, 205224, 164930, 218106,
    110956, 165522, 212948, 160210, 127176, 16357, 172575, 133008, 202620, 104223, 100159, 202649,
    45401, 29404, 216168, 21516, 32419, 117993, 76294, 108673, 206967, 181221, 182897, 124156]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [17100, 19396, 13555, 118839, 134171, 154596, 25549, 31275, 25552, 31497, 46080, 30721, 25199,
    6212, 127888, 17083, 71924, 17318, 17306, 49329, 22626, 25851, 891, 46322, 162502, 153583,
    46385, 25511, 29852, 61105, 61297, 136004, 150173, 18274, 9417, 46453, 49318, 55976, 24381,
    144730, 110628, 39936, 111707, 63180, 98669, 14774, 118865, 120957, 63898, 8457, 47442,
    102333, 95829, 2923, 110520, 211088, 142361, 181427, 37121, 59063, 198814]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 17100, 50334, 31497, 46080, 17149, 33407, 17318, 6212, 127888, 71925, 49452, 30721, 153583,
    891, 5644, 29810, 61105, 14528, 150173, 150261, 13815, 55794, 81192, 136004, 23812, 150430,
    134761, 110844, 17306, 25511, 46453, 35021, 67770, 70930, 110628, 155461, 103388, 56421,
    135293, 14774, 18987, 118865, 141844, 96649, 120957, 8457, 96356, 2923, 73046, 118223, 110520,
    82523, 142361, 59063, 170337]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [17100, 161529, 19396, 76444, 134171, 154596, 30721, 121244, 31497, 46080, 122151, 33407,
    206495, 140030, 71924, 17083, 25199, 46322, 49329, 46164, 29810, 55712, 81664, 23818, 32515,
    17306, 17963, 29852, 81192, 34445, 105214, 25851, 136004, 22585, 97482, 150173, 137129, 63180,
    78157, 61297, 46453, 49318, 24381, 15524, 6658, 39936, 149967, 189678, 111707, 14774, 118865,
    121648, 159528, 135731, 141283, 9417, 118223, 181427, 184535, 37121, 108041, 122009]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [55, 161529, 76444, 46164, 90631, 17149, 55712, 33407, 125783, 17318, 17409, 121244, 127888,
    46079, 71925, 29852, 6212, 71985, 81192, 39194, 49452, 87229, 56602, 5644, 29810, 19515,
    92326, 34451, 122151, 6365, 34445, 105214, 891, 23818, 14528, 56397, 150430, 110844, 32515,
    25851, 35021, 24381, 15524, 6658, 76713, 110628, 189678, 111707, 1711, 135764, 103388, 147903,
    63308, 134761, 120957, 8457, 141283, 60760, 95829, 8806, 93002, 118223, 142068, 132531, 90365,
    170337, 196996, 212190]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [54008, 13609, 25160, 32687, 46046, 5528, 55, 31496, 33676, 155344, 25549, 38787, 5644, 17318,
    81620, 121244, 33407, 141525, 38738, 130512, 101330, 17149, 14528, 71961, 71925, 13711,
    170705, 46079, 355, 127888, 22743, 49452, 29810, 121758, 19515, 14183, 183057, 186157, 87229,
    18730, 71985, 76509, 92326, 81192, 131035, 155330, 13815, 127224, 94673, 55794, 97557, 102178,
    139315, 122230, 110844, 95486, 39151, 21995, 14446, 110628, 54625, 78944, 85867, 15592,
    150430, 129922, 34856, 72763, 70815, 56693, 8457, 26915, 40876, 63787, 31905, 67913, 891,
    35021, 95267, 14512, 174828, 94723, 190515, 1632, 70930, 67722, 49780, 1711, 91259, 40088,
    195604, 103388, 1453, 154320, 129552, 126962, 135293, 63308, 134761, 14755, 35371, 141844,
    96649, 120957, 53466, 158412, 139381, 63923, 36105, 92910, 164893, 148067, 66492, 165452,
    14473, 64145, 20893, 60760, 200819, 69322, 114254, 134329, 118219, 143818, 130295, 49980,
    2949, 62183, 82522, 191763, 82625, 206204, 71869, 199212, 70084, 114920, 205224, 205245,
    116498, 172287, 109566, 212944, 142493, 83207, 52116, 10989, 99916, 202620, 113358, 170337,
    214560, 196996, 125248, 207381, 29532, 212190, 117993, 66985, 13375, 219284, 124156]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [23493, 41, 61105, 38717, 17436, 108901, 150173, 23716, 23812, 6479, 187366, 136004, 54371, 145,
    240, 65901, 67770, 71520, 465, 76713, 34926, 31382, 18987, 167957, 118865, 7863, 96356, 2923,
    60143, 32261, 9660, 69447, 217779, 202649, 29232, 45401, 29404, 153130]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [23493, 41, 50301, 25198, 61119, 5552, 17130, 38717, 17436, 81648, 136004, 54371, 240, 70772,
    71520, 130716, 76713, 68871, 111768, 96356, 60143, 32261, 2318, 9660, 69447, 217779, 29327,
    121529]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [161529, 38717, 5552, 22097, 17130, 65901, 55746, 25445, 23818, 21643, 90631, 108901, 17436,
    23640, 56397, 1057, 122151, 19044, 240, 153712, 31684, 17543, 96550, 39000, 153248, 465,
    76713, 61385, 15004, 40399, 111707, 97933, 147903, 121549, 7863, 9014, 96374, 217779, 181264,
    213717, 132531, 160210, 29232, 216168, 21516, 219302, 32419]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 52468, 17130, 154607, 5552, 17436, 136949, 33948, 6479, 267, 187366, 136004, 9501, 131414,
    71897, 153712, 31719, 55976, 153248, 66095, 71520, 130716, 101310, 68871, 147903, 18163,
    195248, 98486, 60143, 2985, 32261, 43164, 196027, 107085, 12425, 175697, 121529]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [54008, 17117, 5528, 150015, 13872, 110460, 134169, 25199, 23724, 17319, 96614, 33407, 46214,
    76480, 25445, 97341, 38810, 17513, 32515, 121244, 31056, 134158, 80197, 71989, 65901, 55712,
    136065, 126897, 136955, 17963, 46385, 17239, 62778, 153712, 62047, 68769, 51038, 6095, 72209,
    144146, 22585, 154617, 19765, 55923, 62818, 51054, 206495, 162169, 155361, 39288, 14345,
    24298, 14512, 39705, 39000, 15524, 39140, 25851, 19854, 21643, 76781, 153218, 19620, 632,
    39592, 34313, 80676, 26090, 24381, 39471, 23640, 54371, 56147, 143622, 131135, 39607, 155331,
    31754, 13942, 890, 136903, 91586, 19921, 61177, 66037, 78157, 51169, 34490, 26077, 63180,
    154313, 122824, 131327, 27003, 87354, 125945, 72384, 92326, 59869, 34759, 141789, 63111,
    202050, 1422, 80251, 101726, 91259, 158704, 57308, 14691, 162502, 181710, 70791, 47682, 20089,
    154660, 128506, 104566, 47255, 203502, 167939, 7303, 161734, 189717, 35172, 51637, 122230,
    95267, 149967, 165675, 166535, 167957, 120080, 95769, 2530, 68034, 120910, 2070, 53357,
    149915, 159542, 175611, 2171, 47524, 91219, 105934, 97242, 154411, 200823, 8806, 131568,
    15890, 47129, 41541, 93014, 87043, 63874, 92716, 81302, 22964, 82223, 9062, 51697, 41729,
    47079, 163127, 95458, 143763, 67259, 93058, 68936, 122997, 114223, 60611, 176851, 85127,
    207757, 61958, 164878, 52680, 57143, 159528, 148509, 2750, 19137, 57389, 67280, 99084, 42199,
    47888, 73442, 15351, 105539, 14818, 50616, 166155, 98391, 48036, 73558, 47638, 77972, 9417,
    115312, 2233, 170843, 40915, 15490, 102527, 8934, 32267, 87789, 2301, 35675, 143731, 148040,
    79411, 147844, 159460, 147931, 87540, 47064, 112234, 32098, 113986, 36474, 105535, 115793,
    66413, 144804, 155614, 115969, 175599, 41839, 51427, 122963, 119704, 92762, 92946, 64185,
    15916, 101913, 57202, 105966, 77151, 79585, 90615, 104035, 181635, 137437, 20465, 15978,
    103823, 42065, 181667, 190718, 189595, 48115, 149296, 69452, 201393, 146157, 181781, 181799,
    187521, 189784, 57561, 217469, 57593, 121576, 209060, 42463, 57614, 199112, 183001, 194371,
    158524, 159824, 142198, 211168, 64606, 191372, 197225, 102571, 205214, 104078, 71125, 165323,
    42558, 218996, 137865, 198880, 134875, 193540, 120241, 116272, 218142, 10064, 132254, 180399,
    146370, 136266, 156092, 197083, 217805, 106379, 54283, 122708, 211190, 217838, 171608, 210655,
    71296, 206344, 70072, 155117, 194531, 218664, 205245, 153413, 48282, 205736, 174187, 33015,
    132471, 218106, 55207, 128687, 204882, 99694, 28004, 205670, 194550, 53087, 48372, 207692,
    86704, 114995, 109569, 43435, 156308, 78533, 88488, 163613, 202708, 48434, 118311, 219315,
    203565, 181492, 213758, 43595, 214761, 116744, 52700, 43640, 157792, 10824, 151713, 143908,
    151729, 4292, 10881, 219339, 216521, 192350, 167144, 172464, 93821, 86750, 93854, 142712,
    213581, 104900, 112745, 136749, 132948, 55337, 83537, 192666, 58196, 167215, 74556, 128930,
    103465, 156448, 219122, 212283, 80920, 85359, 160379, 158865, 83696, 173243, 217195, 202773,
    202628, 184308, 65081, 76033, 192079, 211014, 121130, 190408, 133809, 203259, 118937, 138967,
    12762, 199441, 68387, 164403, 21495, 45387, 164421, 212826, 219350, 59299, 185781, 127310,
    157105, 139041, 33552, 117738, 190473, 219369, 70519, 147709, 200127, 197825, 171650, 208384,
    124080, 13120, 192982, 84831, 193161, 195354, 200708, 201903, 136826, 201203, 117993, 29569,
    108673, 171516, 181221, 53172, 108757, 157406, 79973]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [89991, 153101, 79077, 203307, 195173, 111201, 23909, 76412, 84952, 153559, 59530]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [13530, 19396, 33676, 140030, 17083, 38717, 30721, 76417, 60434, 81620, 17204, 68, 121749,
    46164, 67581, 5719, 61859, 155344, 97348, 31275, 33742, 19614, 33954, 90633, 59589, 13797,
    86117, 49318, 62845, 165627, 31607, 165634, 95647, 71961, 68526, 533, 136094, 50937, 120873,
    71924, 1099, 1595, 149842, 6182, 79108, 72349, 131029, 61888, 135030, 130839, 17970, 46312,
    22127, 14501, 25816, 51085, 79148, 153184, 14930, 868, 55976, 6778, 19679, 141710, 175539,
    23978, 97685, 70817, 183057, 90565, 91206, 39512, 63365, 54647, 70913, 61315, 96847, 34736,
    46322, 155037, 25982, 175553, 31837, 135047, 144730, 641, 39231, 46519, 92797, 21754, 118850,
    24556, 98228, 15740, 30268, 95697, 205547, 41574, 5756, 61297, 52834, 67785, 136562, 60549,
    174759, 46546, 61194, 128415, 92552, 191325, 129929, 178540, 118865, 153935, 153937, 35248,
    68060, 166641, 15296, 82316, 121277, 121394, 15877, 171187, 118792, 102389, 105581, 112095,
    15475, 27332, 97557, 38913, 23542, 164675, 6615, 47266, 189678, 15053, 47768, 136157, 14774,
    77024, 113825, 73203, 15241, 35924, 59958, 8375, 146084, 41818, 53531, 125073, 174841, 166087,
    96295, 41295, 35614, 67318, 106018, 54987, 47969, 9387, 101950, 24738, 15442, 20403, 73599,
    181722, 69387, 68131, 137415, 87748, 120029, 134553, 174921, 24847, 92260, 42297, 177328,
    169197, 123087, 142221, 207164, 9921, 177507, 137879, 52011, 106362, 217812, 68231, 93453,
    93473, 203979, 201034, 168052, 4238, 16357, 186921, 44006, 11258, 209319, 217887, 54351,
    121466, 173300, 174600, 78728, 108410, 195577, 89902, 194083, 170555, 118042, 183396, 203387]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 50273, 212, 50872, 154596, 101328, 31254, 130782, 19361, 59544, 19558, 49696, 6555, 46080,
    39692, 135079, 55471, 51112, 6327, 25279, 76597, 1446, 26658, 119925, 61152, 147812, 18007,
    61092, 167903, 51129, 164694, 56105, 1679, 39936, 111679, 35726, 143638, 98704, 26793, 206521,
    127941, 64130, 141283, 41398, 73913, 186172, 82509, 168996, 214896, 218498, 57815, 88408,
    73939, 212944, 185237, 43844, 189125, 83664, 130059, 161358, 50771, 180856, 45937]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [50273, 13725, 31497, 145, 19361, 46080, 50859, 124671, 55788, 130764, 154596, 76593, 31254,
    54217, 119573, 150173, 61152, 6636, 51112, 6327, 111679, 1446, 131256, 26658, 119925, 206521,
    134289, 147812, 61094, 164694, 187401, 39936, 63340, 35726, 143638, 189758, 26793, 127943,
    141283, 41398, 73913, 166713, 168996, 40947, 214896, 181264, 57815, 212944, 185237, 172575,
    83664, 130059, 4778, 50771, 180856, 52320, 45937]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [50273, 13725, 85621, 212, 19361, 50872, 101328, 46080, 50859, 130782, 171930, 59544, 19558,
    49696, 13926, 5730, 68667, 135079, 49406, 72023, 86583, 6628, 56105, 76683, 40130, 1446,
    26658, 5790, 31593, 25917, 39455, 164694, 67794, 143638, 98704, 73355, 71853, 26793, 126081,
    206521, 189741, 127943, 41398, 98824, 47649, 73913, 166713, 82509, 146291, 218498, 57815,
    212948, 199003, 130059, 50771, 197110, 180856, 206583]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [134826, 212, 85621, 13725, 101328, 50859, 50887, 158154, 171930, 19361, 145, 19558, 31254,
    13926, 13864, 5730, 54217, 49406, 5790, 39455, 6636, 168919, 1446, 61152, 105214, 25917,
    18007, 72267, 164694, 67794, 111679, 35726, 147835, 40130, 131256, 148018, 141244, 20841,
    51821, 118251, 212407, 218498, 70024, 199003, 185237, 197110, 180856, 206583]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13530, 33676, 140030, 17083, 38717, 25144, 17409, 38738, 110158, 76417, 94624, 81620, 61859,
    31254, 121749, 13797, 46164, 145, 19614, 90633, 155344, 61152, 71961, 52818, 71924, 49318,
    149944, 186157, 127224, 31358, 120873, 61888, 53096, 131029, 105214, 46312, 1595, 62845,
    54217, 103317, 81848, 29852, 22640, 51112, 164694, 46519, 141710, 153765, 175567, 91206,
    72267, 61241, 23978, 130270, 130839, 1057, 23542, 191955, 14930, 134285, 52834, 25917, 14501,
    54625, 40088, 97933, 56397, 118850, 70871, 63365, 35248, 9274, 34736, 174759, 187401, 92797,
    111679, 189678, 111707, 47768, 162909, 131256, 21763, 153951, 35924, 189758, 68056, 90967,
    197144, 141283, 8823, 158053, 73597, 166713, 27332, 97557, 51188, 38913, 164675, 67785,
    174828, 128415, 56203, 90547, 136157, 145631, 183132, 15241, 66293, 192400, 81546, 20841,
    15804, 41818, 30202, 36540, 131765, 69261, 145635, 77439, 157475, 106018, 54987, 73038, 69322,
    47589, 137378, 51244, 68131, 205547, 32239, 194299, 158069, 134553, 32240, 109391, 162334,
    188197, 54154, 217779, 177328, 169179, 189862, 218655, 124319, 214896, 219383, 120299, 55189,
    181264, 164930, 106554, 93445, 93473, 214323, 28081, 201034, 181427, 212948, 216402, 144395,
    135990, 176994, 185237, 184690, 16357, 172575, 117151, 90349, 100159, 197110, 121466, 219398,
    180856, 52320, 154170, 70455, 205443, 108410, 89902, 194083, 122557, 171560, 201182, 21516,
    121703, 32419, 76294, 108662, 195142, 193034, 38698]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [19396, 30721, 13926, 97348, 68, 46080, 154596, 86117, 31275, 240, 135031, 31497, 67581, 153185,
    31027, 183421, 55976, 31607, 149842, 130898, 103636, 136094, 79148, 59589, 183761, 130764,
    153248, 50937, 6778, 76593, 124671, 5791, 868, 46322, 136004, 165627, 533, 140085, 183057,
    119573, 137027, 150173, 5756, 61297, 70913, 61315, 92367, 147812, 22127, 81876, 135047,
    144730, 39512, 46546, 15740, 30268, 86776, 121394, 96847, 1099, 60549, 51085, 61194, 68741,
    178540, 121648, 153935, 70973, 41793, 105697, 26793, 41274, 35614, 82316, 67318, 90718, 9407,
    153345, 69387, 137400, 120029, 41574, 53634, 168996, 169197, 123087, 142221, 70024, 4238,
    142589, 94119, 50771, 29404, 210845, 29474, 195577, 198809, 134067, 167675, 170555, 203387,
    181599]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [161529, 38735, 19396, 81664, 50349, 135031, 141651, 31497, 59589, 240, 175511, 153185, 95647,
    183057, 59615, 5791, 55746, 119472, 31810, 126888, 183761, 124671, 187357, 130766, 46322,
    50937, 21995, 149842, 81876, 76593, 13738, 153248, 22113, 136004, 46546, 121353, 33820, 61297,
    6048, 92367, 137027, 144730, 53296, 49752, 192181, 178313, 15740, 86776, 66492, 38841, 81639,
    62429, 17592, 97482, 191927, 68741, 157495, 129552, 121648, 177231, 59939, 56693, 41793,
    105697, 135731, 102271, 175568, 2807, 82316, 31128, 137400, 53634, 116182, 70024, 48264,
    219180, 78509, 174194, 127176, 142684, 107247, 217278, 50771, 218000, 29404]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [134826, 5552, 13926, 19396, 60434, 86117, 81664, 50859, 97348, 5719, 13738, 13864, 67581,
    153184, 31267, 183057, 135030, 31497, 33954, 55746, 119472, 5790, 31607, 149842, 6494, 135047,
    183761, 5730, 171930, 25816, 25982, 144730, 39512, 68, 868, 70913, 22127, 70817, 46546,
    121353, 5756, 61297, 50377, 46322, 155037, 136004, 533, 51085, 39231, 67794, 24556, 178540,
    77024, 41793, 135731, 35614, 121277, 49942, 15442, 169197, 142221, 218498, 186614, 70024,
    168052, 4238, 142684, 11084, 195577]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [134826, 5552, 19396, 86117, 81664, 50859, 50349, 5719, 101330, 13864, 135031, 183057, 67577,
    33778, 59615, 119472, 68, 33932, 149842, 6494, 183761, 13738, 5791, 5730, 55746, 155037,
    177195, 81648, 39512, 121353, 81639, 22113, 54552, 53296, 7746, 18107, 66492, 868, 6747,
    96847, 50377, 137019, 153248, 1300, 14321, 190515, 178313, 8341, 56693, 41793, 51413, 135731,
    102271, 9335, 8766, 49942, 191763, 187606, 219180, 4238, 142684, 11084, 156876, 175697,
    183306]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [134826, 17083, 17099, 85621, 17278, 19361, 46164, 17285, 32600, 60434, 17204, 33742, 212,
    50859, 67581, 121749, 5719, 13926, 145733, 155344, 101328, 13725, 31275, 68, 90633, 33954,
    50887, 71961, 86117, 71924, 76509, 22097, 39172, 68526, 108951, 62845, 19558, 13864, 135030,
    5790, 5730, 70913, 533, 868, 49318, 22724, 14098, 22743, 39618, 855, 46312, 70817, 141686,
    68655, 25816, 158154, 153184, 62629, 130804, 22127, 137058, 150334, 166511, 177201, 79148,
    14930, 46322, 17988, 50937, 72304, 126863, 97605, 25982, 6615, 135047, 39512, 39231, 61315,
    149842, 49406, 175553, 60575, 164694, 46546, 1446, 13913, 130798, 97543, 134285, 39455,
    166423, 71583, 21754, 40088, 103389, 47768, 24556, 137096, 77024, 98162, 63365, 98228, 35248,
    79439, 51918, 61297, 18828, 14372, 60678, 155037, 18007, 90565, 67794, 187401, 128415, 2399,
    111679, 81481, 56393, 7283, 7316, 129576, 130147, 31389, 118865, 171150, 15241, 15740, 9142,
    36003, 129604, 9226, 73355, 32667, 51769, 68060, 73769, 166641, 54987, 118251, 79512, 82444,
    118792, 105581, 137378, 112095, 5756, 51188, 105214, 96847, 50377, 52834, 23542, 39065, 25917,
    67633, 194311, 1679, 92552, 189678, 147835, 143638, 129929, 40130, 22357, 14774, 19007, 46968,
    68856, 153937, 15195, 148018, 125994, 109219, 2516, 121327, 3080, 20763, 23051, 52574, 124267,
    24674, 20830, 41818, 98256, 131765, 174841, 166087, 53542, 35593, 189741, 35614, 51821, 82316,
    9274, 145635, 87598, 158394, 106018, 95697, 141203, 166143, 102389, 102426, 101950, 15442,
    109391, 212407, 177328, 50008, 169197, 191353, 218309, 215640, 64498, 204247, 82881, 64587,
    71650, 218655, 146291, 137879, 42656, 197304, 137955, 218498, 186622, 194506, 146566, 129685,
    48470, 4238, 199003, 79819, 219410, 180856, 219156, 154906, 108167, 192395, 59207, 124928,
    147619, 78728, 194083, 218624, 206583, 16959]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [13530, 50273, 19396, 54252, 140030, 97348, 165634, 39242, 50872, 59544, 81620, 19614, 14497,
    197021, 118850, 38717, 130741, 17970, 49696, 6778, 135079, 31837, 1628, 63040, 31593, 29770,
    1099, 47266, 15053, 53531, 148746, 30268, 126081, 41295, 127943, 47589, 142221, 16357, 44006,
    208203, 108410, 89902]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [13530, 19396, 33676, 5552, 140030, 183761, 33932, 39242, 165634, 50872, 14497, 120873, 81620,
    81664, 54217, 38717, 19614, 130839, 17970, 6494, 31837, 72267, 168919, 61152, 1099, 1595,
    20489, 46519, 191325, 35726, 21763, 53531, 135731, 36179, 41295, 95829, 47589, 123087, 142221,
    207100, 70024, 16357, 44006, 154170, 108410, 157337]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [5501]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [5501]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [134826, 5552, 140028, 46013, 17083, 17099, 46164, 17219, 17409, 38738, 13725, 59542, 110158,
    81620, 50859, 13926, 13738, 212, 370, 5719, 130512, 71961, 33932, 145, 139287, 81664, 68,
    145733, 155344, 183761, 67577, 86117, 154951, 101330, 62845, 127224, 49406, 6747, 103313,
    13864, 5730, 130798, 126863, 52802, 137058, 39512, 72304, 166511, 6615, 5790, 22113, 31708,
    158154, 39455, 175553, 49318, 70817, 81648, 20489, 25982, 39637, 26649, 29852, 130839, 33276,
    137019, 14321, 153765, 119164, 6494, 46657, 735, 54552, 62629, 17543, 46312, 155037, 119472,
    177201, 60575, 187401, 165362, 7746, 18107, 35248, 79439, 121378, 51904, 55746, 31336, 105214,
    96847, 50377, 39065, 14373, 60678, 72267, 71583, 7165, 111679, 111707, 118865, 178468, 21763,
    63365, 183793, 27403, 9142, 3080, 66322, 36003, 129604, 24684, 68056, 9274, 72963, 95829,
    49942, 137378, 112095, 51188, 71554, 25917, 1679, 79310, 90547, 153937, 145435, 15176, 15195,
    8341, 148018, 72921, 63923, 41753, 92861, 27134, 143755, 118883, 110658, 60035, 149561,
    188119, 112283, 9226, 8585, 51769, 135731, 20345, 15296, 51821, 17890, 106018, 148077, 9335,
    8766, 99154, 109391, 212407, 191353, 211945, 3387, 204902, 218655, 137879, 198826, 137955,
    186614, 127494, 129685, 48470, 142552, 4238, 199003, 138444, 142684, 11084, 146922, 109665,
    180856, 201772, 38339, 168187, 121137, 192395, 201354, 188002, 213705, 12784, 217416, 108370,
    171491, 53000, 122557, 164638]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [13530, 33676, 46091, 60434, 17278, 121749, 31275, 68526, 71924, 19361, 25144, 19614, 153184,
    70913, 19558, 149842, 25816, 135047, 33954, 135030, 533, 46546, 158053, 31254, 67794, 54987,
    13913, 1057, 46322, 1595, 68655, 51067, 166423, 1772, 98228, 15702, 15241, 41818, 35614,
    169197, 196937, 185237, 16357, 194083, 157339]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13530, 33676, 17130, 46091, 141665, 13711, 13913, 25144, 59615, 46483, 38873, 177195, 19614,
    150025, 1057, 122151, 171675, 183057, 158053, 31254, 23957, 35369, 95577, 66492, 23542,
    153248, 1300, 61241, 190515, 40399, 15702, 15241, 119902, 41818, 30202, 51413, 197925, 124319,
    185237, 156876, 197110]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [5501]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [136480, 18692, 17130, 46091, 19361, 77925, 141665, 31275, 19558, 13711, 25144, 153184, 21603,
    33260, 46483, 94645, 154607, 108851, 38873, 31254, 59615, 150025, 1057, 39172, 171675, 183057,
    135047, 14548, 158053, 46117, 23957, 67633, 177195, 122151, 94660, 6204, 105356, 6079, 54807,
    22640, 153248, 1300, 6387, 54594, 68655, 70745, 61241, 190515, 40399, 18074, 150421, 23652,
    35369, 68575, 136496, 197925, 102426, 124319, 194500, 178754, 185237, 156876, 65252, 66915,
    209424]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [134826, 5528, 25144, 5552, 13570, 32464, 110158, 17409, 145, 61859, 33407, 101330, 46164,
    76444, 97341, 32604, 80199, 61152, 81664, 153712, 86538, 5694, 183761, 13738, 31254, 121244,
    13650, 130512, 59615, 13864, 13711, 31327, 55746, 130839, 80676, 105214, 96546, 514, 25667,
    81848, 94645, 119164, 39471, 130918, 55949, 183057, 122783, 22488, 22811, 103313, 95657,
    31350, 119472, 127216, 14183, 144832, 81228, 153765, 122151, 97439, 86510, 92326, 1057,
    153248, 56052, 31291, 66994, 22640, 118108, 55498, 49415, 87181, 14035, 14211, 39043, 6877,
    177195, 96711, 5996, 80500, 96075, 61241, 39607, 890, 59873, 176826, 72384, 92150, 188277,
    39000, 92634, 202050, 119601, 204222, 80251, 91259, 56397, 97992, 126962, 102101, 162500,
    14755, 63186, 29987, 103969, 162935, 168388, 60748, 35982, 143725, 60035, 66413, 85127,
    188119, 121353, 36540, 51413, 20345, 9274, 92762, 98309, 51870, 15524, 190515, 110628, 119727,
    54625, 49780, 35718, 22817, 154320, 129552, 141812, 207593, 90934, 150483, 121831, 20581,
    77255, 26649, 19007, 115299, 15100, 56308, 122918, 115871, 67061, 78433, 124742, 41729, 63503,
    143755, 60022, 97008, 77386, 61945, 148713, 82534, 199810, 207757, 115969, 24684, 159530,
    135731, 141179, 51821, 164893, 155882, 77097, 197925, 72963, 47909, 131473, 15337, 148077,
    66492, 96370, 14473, 155616, 60760, 68585, 14882, 105966, 46879, 81215, 40596, 119619, 98066,
    131381, 148683, 46921, 104788, 135855, 86161, 136157, 15689, 111968, 7941, 8357, 41116, 61917,
    109267, 67997, 207827, 35466, 69227, 176851, 20841, 98727, 41839, 51769, 131272, 99084,
    144504, 47564, 92946, 49926, 15916, 158053, 30380, 40516, 34885, 97748, 124617, 56493, 8415,
    63923, 51711, 95458, 66322, 96570, 54418, 101913, 41517, 15426, 123023, 191763, 162320,
    169138, 188197, 215489, 149298, 131884, 203882, 142120, 64424, 116067, 219102, 155994, 219439,
    114299, 69568, 57579, 116124, 69605, 42463, 21077, 201231, 3387, 159824, 120994, 9882, 191372,
    142218, 218655, 124319, 130433, 151133, 219201, 219445, 55168, 219381, 82930, 128580, 42706,
    106326, 219456, 163362, 178610, 102641, 156098, 54283, 64820, 120299, 70035, 209911, 173909,
    127494, 217838, 16091, 134574, 88288, 104113, 206344, 64894, 115257, 88327, 132409, 205245,
    61636, 88442, 174194, 149737, 83207, 79000, 219487, 156308, 165726, 88488, 185129, 3988,
    186851, 28184, 151631, 36950, 28213, 119090, 4102, 217654, 216239, 116744, 28290, 157792,
    151713, 135990, 189097, 178820, 126617, 88727, 188239, 127176, 219502, 139540, 162197, 123476,
    11053, 210749, 112762, 132948, 50083, 205787, 158475, 109665, 109692, 88907, 202620, 86376,
    83842, 183025, 219511, 205173, 176384, 81009, 28800, 147043, 183454, 193793, 123716, 92028,
    120462, 58644, 118515, 84063, 117244, 214337, 215712, 185629, 165033, 96217, 160724, 160746,
    5273, 192795, 48847, 219526, 24939, 44785, 33168, 156876, 89599, 107985, 217666, 219398,
    216945, 147412, 193873, 190380, 127639, 12604, 202672, 141434, 45243, 211014, 168187, 199861,
    21447, 121137, 144683, 126708, 198461, 138967, 152573, 210793, 120648, 23327, 117650, 170808,
    213705, 108259, 214955, 124928, 29232, 209616, 219539, 29385, 179259, 165967, 29452, 65610,
    12994, 164513, 195330, 214414, 152780, 143551, 29488, 171650, 152820, 133996, 53000, 122557,
    124080, 192982, 45749, 16951, 202786, 211614, 32419]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [13530, 54008, 38735, 17083, 33676, 140030, 17117, 25160, 94624, 65901, 19614, 50349, 25199,
    126897, 81620, 136955, 29810, 71989, 76417, 25445, 5791, 76480, 32515, 155344, 29852, 17219,
    135031, 55712, 31810, 6494, 72231, 24381, 39705, 120873, 97360, 38738, 557, 22585, 121738,
    34313, 71961, 17592, 6906, 149842, 91590, 131135, 14512, 101310, 13744, 78157, 97557, 59869,
    62818, 110217, 1453, 122230, 66157, 34695, 95216, 13942, 17525, 38913, 95267, 161832, 85867,
    122824, 118850, 53278, 124472, 15176, 178313, 8341, 56693, 68034, 119902, 41312, 197144,
    31128, 141283, 49942, 14930, 31336, 53096, 51188, 25917, 174828, 20089, 154660, 128506, 1632,
    63111, 111679, 111707, 161732, 22356, 177231, 35369, 139381, 30202, 52680, 36105, 68056,
    131765, 26808, 2750, 102271, 175568, 131463, 157475, 95829, 90205, 155837, 57202, 47589,
    93002, 79537, 115997, 206204, 102571, 166777, 210537, 193542, 214896, 132254, 204207, 48227,
    132320, 194521, 130452, 181264, 155117, 114920, 219180, 164930, 135429, 142493, 213581, 74556,
    177716, 185781, 127310, 190473, 216166, 206932, 164542, 157304, 21516, 121703, 178115]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [46046, 30705, 18678, 134169, 38717, 90633, 240, 59589, 124671, 130766, 6503, 17963, 22113,
    33778, 153185, 22020, 135070, 30825, 21643, 59939, 110460, 38841, 81192, 6048, 131029, 56983,
    120883, 137378, 81639, 19921, 25851, 1595, 187401, 191927, 149967, 47746, 161805, 189678,
    203502, 166535, 102178, 14774, 32781, 15740, 120080, 2674, 148509, 57235, 69452, 61629,
    205214, 48264, 36664, 58196, 202628, 219350, 171560]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [46046, 30705, 17149, 17130, 18678, 90631, 22292, 52468, 59589, 240, 21643, 124671, 135070,
    127888, 6434, 121758, 17963, 153185, 30825, 38841, 81192, 6048, 148996, 14501, 31612, 14528,
    87229, 155461, 56983, 120883, 130581, 22020, 81639, 134343, 25851, 1300, 131029, 47746,
    189678, 147903, 63308, 32072, 145435, 70815, 77341, 110844, 99045, 2674, 157566, 57235,
    205636, 202628, 219555, 219302]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [46038, 46013, 17130, 86117, 18678, 17099, 5719, 150015, 145733, 150025, 5730, 17963, 22113,
    134169, 141665, 81648, 87229, 68, 1300, 62845, 14528, 130798, 6434, 21643, 155516, 7746,
    15877, 81639, 96847, 134343, 47682, 25851, 187401, 149967, 90547, 7303, 128450, 73204, 47064,
    99045, 2674, 148509, 2794, 9335, 41541, 214600, 61629, 205214, 218142, 58196, 188423, 202628,
    219350, 52320, 175697, 193161, 195354]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [46046, 30705, 17149, 46013, 17130, 17099, 134169, 5730, 121758, 150025, 52468, 154607, 38873,
    141665, 145733, 22113, 134992, 1300, 87229, 23957, 30825, 14528, 65967, 150312, 49485, 134343,
    31612, 6434, 155461, 130581, 55018, 17239, 31905, 130798, 135070, 149967, 32072, 120883,
    145435, 70815, 18163, 2674, 148509, 92910, 63787, 42390, 205214, 58196, 188423, 219555, 65139,
    175697, 219302]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [13530, 54008, 46046, 30705, 17149, 38735, 33676, 52468, 17130, 25160, 38787, 134992, 59542,
    61032, 94624, 81620, 141525, 90631, 154607, 22292, 71985, 19614, 50349, 76417, 29810, 32515,
    155344, 121758, 14528, 22743, 38738, 31810, 97360, 70761, 135070, 87229, 71961, 31905, 557,
    6434, 91586, 72231, 141665, 35021, 66087, 31612, 30825, 31336, 127888, 65967, 34695, 95216,
    97557, 14512, 24264, 122230, 56693, 14930, 134284, 17525, 34518, 134343, 62898, 95267, 148444,
    101310, 61385, 124180, 155461, 63132, 85867, 40088, 40151, 147903, 9501, 121655, 70815,
    178313, 8341, 63389, 18163, 119902, 92910, 56503, 114254, 163091, 81192, 38913, 25917, 1300,
    15004, 145855, 141792, 21730, 111707, 1711, 14651, 195604, 97945, 118850, 1453, 149886, 25281,
    63308, 120881, 73146, 145435, 177231, 15189, 49846, 162797, 35369, 130581, 41079, 78387,
    139381, 99045, 2684, 36105, 131463, 31128, 157479, 165452, 158447, 9374, 90205, 47612, 93002,
    134808, 206204, 42390, 123071, 102571, 166777, 159864, 174660, 204132, 215653, 199212, 191151,
    194521, 70084, 53809, 155117, 114920, 142493, 201063, 116930, 213580, 188423, 138567, 219555,
    205996, 152631, 139825, 189479, 175697, 79894, 21516, 212894, 219302]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [55, 18678, 17318, 22097, 31496, 17117, 25445, 38841, 158042, 150166, 17278, 136955, 124671,
    65901, 76509, 13744, 59569, 55712, 22020, 6048, 6906, 97933, 67913, 81639, 31719, 103388,
    7863, 30202, 66496, 95829, 131628, 57235, 9914, 130452, 198260, 181264, 160210, 132925,
    216166, 121703]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [55, 134133, 18678, 5547, 31586, 17318, 31496, 110455, 145733, 150166, 71897, 136949, 38841,
    158042, 17278, 33807, 13744, 267, 124671, 59569, 6900, 108886, 7303, 8457, 55018, 57235,
    22020, 67913, 34382, 150048, 31719, 95486, 71520, 158501, 103388, 53466, 182985, 195248,
    73535, 123076, 198260, 207944]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [140030, 46013, 17099, 13693, 158132, 150025, 31586, 76480, 136955, 145733, 17117, 17219, 25445,
    150166, 6906, 38873, 55712, 18941, 22113, 103636, 195248, 131781, 55018, 13744, 23957, 127398,
    92651, 7303, 158704, 15176, 141283, 150915, 95829, 102484, 123076, 211794, 130452, 132925,
    216166]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [21, 134133, 5547, 17099, 150025, 55, 46013, 31586, 136955, 25445, 13693, 145733, 54594, 76480,
    38873, 49392, 103636, 66496, 55018, 31496, 17219, 17318, 23957, 150048, 38897, 31719, 22113,
    92651, 7303, 158704, 195248, 142704]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [54008, 46038, 17099, 46013, 140028, 17117, 17130, 46091, 134169, 59542, 150015, 50349, 81620,
    86117, 134992, 13872, 68, 25199, 76480, 46117, 33884, 17219, 5730, 77925, 154607, 38873,
    60702, 60859, 145733, 139287, 5719, 50859, 23957, 141665, 155344, 17239, 71989, 136955,
    166511, 55712, 29852, 24298, 196627, 29818, 32515, 14528, 137058, 94660, 71961, 150025, 39705,
    158154, 177201, 39512, 22113, 62845, 49392, 125299, 150312, 370, 6387, 173525, 6434, 6494,
    108851, 51188, 18941, 137019, 14512, 154951, 21643, 122824, 68769, 17527, 49485, 134343,
    26090, 59869, 46483, 1300, 72267, 165362, 158704, 27389, 55018, 78157, 31336, 96847, 6079,
    66095, 14373, 19620, 72209, 91586, 61363, 149515, 79310, 176732, 2415, 27003, 189717, 7746,
    23652, 68813, 21763, 15176, 35248, 63899, 9062, 87654, 112266, 164878, 68056, 2750, 141267,
    14818, 17970, 130798, 1164, 62629, 39065, 25917, 187401, 154660, 128506, 92651, 7303, 57308,
    7096, 145435, 8341, 183793, 35369, 15258, 146062, 155534, 22964, 95769, 18163, 47064, 119829,
    112234, 27120, 67259, 110822, 141877, 153810, 149561, 165394, 1954, 47482, 176069, 60514,
    57143, 148509, 26808, 131463, 2794, 129963, 105538, 141283, 32191, 150915, 9335, 73038, 95829,
    51904, 98391, 139435, 214600, 129625, 209060, 204902, 205214, 184955, 166777, 193540, 194521,
    209255, 197367, 43483, 43640, 142552, 4238, 199799, 116891, 138444, 187812, 213581, 11084,
    146922, 188423, 141369, 146940, 184321, 214122, 115214, 193924, 201354, 59209, 21495, 152631,
    185781, 217416, 122091, 66925, 127310, 175697, 190473, 45494, 65649, 171491]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [33676, 17083, 25436, 153141, 25160, 65901, 17963, 19614, 31810, 96614, 60575, 94624, 33932,
    97557, 39140, 155037, 118991, 87229, 38738, 17513, 21603, 46399, 131135, 90547, 56693, 67577,
    31056, 25851, 17543, 24381, 162169, 126863, 735, 177235, 167957, 122230, 63365, 139381, 87540,
    9142, 36003, 68034, 30202, 52680, 73442, 15351, 218142, 176707, 83537, 190408, 203257]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [17149, 33676, 136480, 17083, 25436, 153141, 46184, 52468, 121758, 25160, 153732, 54594, 141687,
    33961, 97557, 65967, 31810, 150166, 87229, 66157, 94624, 19419, 31905, 118991, 72248, 47381,
    122230, 42123, 14930, 17543, 131135, 155461, 98228, 162797, 56693, 139381, 119902, 30202,
    18193, 42390, 176707, 122568]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [136480, 55411, 46184, 18692, 33932, 33260, 23724, 13677, 153732, 54594, 46657, 39140, 72341,
    150166, 145917, 17513, 46399, 162169, 126863, 108961, 131135, 166422, 90547, 87354, 1948,
    52680, 67577, 31056, 1230, 34759, 35014, 70817, 25982, 735, 104566, 1386, 101726, 150421,
    47381, 122230, 15721, 150905, 2516, 95747, 118883, 36003, 68034, 144741, 18193, 15351, 112095,
    42390, 99635, 157716, 185237, 103465, 217682, 203257, 122568]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [136480, 25436, 153141, 55411, 158132, 52468, 46184, 33932, 18692, 25160, 61032, 13693, 13677,
    121758, 153732, 54594, 72341, 94624, 46399, 31810, 150166, 87229, 166422, 141525, 31905,
    35028, 65950, 2516, 42123, 131781, 163091, 67577, 1230, 1176, 34759, 70728, 65967, 108961,
    735, 150421, 86053, 14769, 162797, 150905, 163127, 145917, 119902, 144741, 52680, 30245,
    15351, 102484, 42390, 203257, 122568]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [54010, 30705, 136480, 17099, 52468, 46046, 17149, 46013, 134133, 140030, 17130, 25160, 61032,
    94624, 38787, 19419, 13693, 25436, 59542, 46091, 76480, 145733, 13872, 141525, 153732, 50349,
    154607, 17219, 158132, 25445, 77925, 46184, 23957, 61001, 29852, 158169, 108851, 29818,
    121758, 150025, 14528, 32513, 31586, 54594, 61363, 31612, 130558, 150166, 134992, 141665,
    31905, 18941, 378, 134343, 70728, 66095, 6387, 135070, 65967, 6434, 31810, 55712, 71989,
    31336, 5921, 141687, 108961, 158704, 38873, 14930, 1176, 17525, 34518, 22113, 49392, 101310,
    141792, 1359, 92651, 165362, 97945, 161732, 86053, 15211, 87803, 145917, 131538, 55018,
    163091, 102484, 62625, 49485, 137019, 1300, 72205, 72209, 125299, 65950, 149515, 40399, 94826,
    203493, 150421, 35102, 80736, 7303, 2415, 131231, 40647, 25300, 14769, 21763, 15176, 162797,
    8341, 183793, 165657, 63899, 141995, 112234, 79432, 36474, 87654, 1923, 149561, 144804,
    119684, 137517, 131781, 8081, 8748, 162578, 95829, 47612, 93002, 206204, 42390, 217465,
    123112, 166777, 204132, 211794, 194513, 142474, 219044, 43483, 95604, 36932, 142712, 58196,
    188423, 219574, 201354, 122568]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [153141, 33676, 81620, 46143, 97360, 38738, 71961, 62898, 91586, 46117, 155344, 139287, 136955,
    97557, 26090, 35021, 14512, 150441, 14898, 826, 25917, 24264, 118991, 72248, 145855, 155461,
    122230, 27389, 15933, 169124, 199212, 193924, 79894]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [21, 153141, 33676, 55, 5547, 81620, 46129, 71961, 97360, 38738, 97557, 35021, 6147, 14898,
    38897, 127398, 118991, 72248, 178459, 15449, 52105]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [153141, 18692, 39339, 49187, 155344, 173525, 91586, 198848, 46117, 70711, 33884, 26090, 6147,
    72248, 150441, 826, 25917, 14373, 14088, 118991, 39512, 79310, 153783, 51689, 27389, 141877,
    32191, 137638, 167731, 159997, 77557, 193924]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [21, 5547, 18692, 94660, 46117, 97360, 49187, 14268, 101470, 97557, 26090, 35021, 127398, 6147,
    72248, 7541, 826, 14373, 39151, 173525, 14088, 118991, 178459, 153783, 141877, 41456, 15449,
    194361, 52105, 77557, 147661]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (2, 1, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (2,1,4) (7,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (2,1,4) (5,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (2,1,4) (3,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (2,1,4) (1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (2,1,4) (-5,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (2,1,4) (-5,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (2,1,4) (-7,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (2,1,4) (-7,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (2,1,4) (-5,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (2,1,4) (-5,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (2,1,4) (-7,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (2,1,4) (-7,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (2,1,4) (-5,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (2,1,4) (-5,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (2,1,4) (-7,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (2,1,4) (-7,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (2,1,4) (-5,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (2,1,4) (-5,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (2,1,4) (-7,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (2,1,4) (-7,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (2,1,4) (-3,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (2,1,4) (-1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo1.R04.PosZ
