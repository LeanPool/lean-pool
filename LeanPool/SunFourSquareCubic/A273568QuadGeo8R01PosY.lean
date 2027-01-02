/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R01Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R01.PosY
/-- Packed bitset 0 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask0 : Nat := sunMask% [
  "f1f60141f40141fff1ffffff44f455ffffff6ff6234ff401eaffaf66ff235ff601fffffffff623c0f4016f",
  "fff34ff40151fdff44f445ffffffc2f51f46f4655ff51146f4effffffff0fff362fef345fcf369fcf355fd",
  "f7ffffff4ffcf7effcfb62fff36ffff35ffef3ffffff6ffef360fcff62fff34ffdf350fcff44fcf771fff3",
  "g12/48fcf3c6fcf7fffffff8f603cafc89e3f7ffe8f421c4f555ffffffcff583eff623e2ff2bffffffd2f6",
  "01ffffffeffeabc8fc41e6ff63cffcf9d0f4ffc4f44ff1ff11cff44fe6f667ccf401cefcedfffffff0f6f9",
  "64f4cdffffff68f4af55f5ddffffff4ff48b4ff489e2f6ab66ffab5fff8fffffffeff6ab60f499ffffff4f",
  "fca950f4ff44f4cf73fffb4ff48f66f7ff48fc8947f4eg13/44f44769f4f16cf4f544f455ffffff5ff4034",
  "fff416afe2366ff2350f615g12/40fe0562ff634ff44572f6ff55fff575ff19eafeaf44f44548f40146f4e",
  "5fffffff0f60f40f40f41ffffe8fc2f44f45g11/0f5ff40f62ff6f66ff2f50f70fffffffeff6af51f51f72",
  "ffef4ff40f50f4ff44f44f7fff1f42f40f66f66f78f40g14/4f701f5f6f1f5f6f16cfe2155f755ffffff5f",
  "f64f4ff62966f6676fff23dcfe89ffffff7ff733c6ff11ffffff5ff71154f6ff44f64fffffff46f60fc4f6",
  "c54ffe01c6f6effffffff0f72551f51141f5f9fffffff6f777ffffff5ff50b4ff501e2f72366ff2ff8ff89",
  "ffffff6ff763c8fd8973ff734fff0ff0f5ffccfdcd71ff1153f51f44f7457bf73g14/1f71171f51151f5f1",
  "79f53155f555g12/5ff5117ff73377ff33f1f711ffffff7ff7375ff51f73fff3dff51355f7ff55f555f9ff",
  "db7ff5ff55f57559f51557f5f7fffffff0ff2153f53159f4f178f4a1g12/5ff4abfff621ffffff76ff23f8",
  "feafffffff7ff62350f421g10/3150f4ffffffff73fff352f4af54f465f8f42f56f4e5fffffff6f7f740f4",
  "017ff7f368f42144f455ffffff4ff403eff40162f66f66ff23f5f755ffffff6ff62340f40f62fff35ff50f",
  "50f4ffffffff71ff11d3f51f44f4c548f40946f4edfffffffcfffdffffffddfdfff8ffafdffdddffffffdf",
  "fd8bdffd89faffabfeffabf8ff89g10/abd8fd89fafffbdffd8bfaffffddfdcdfdffdffaffffdcfdedd9fd",
  "8ffeffedfffffff4f60354f50345f4f368f42344ff57fffffffff4034fff0362f62766fff7g12/7ff73f40",
  "f50362ff63fffeab50f4ffffffff71ff1342f40f65f44748f443g13/1f6ab45f48b73f7fb69f4afcdfcdff",
  "fffff4ff48b4ff48b63feabfffffff9feabffffff6ff6ab41f6fbffffffcff48b5ff4ff45f6cf71fffb53f",
  "48f67f6efcdf4cf57f5fffffffff9ff11ddf555f9f7f1f9f5b1ddf555ffffffdff51bdff511fbffbbffff3",
  "7d9f711fffffffff773dff555fbff73ffffffd9f5ffddf7d5f9ff11dff55fdff55fd9f711dff5fffffffff",
  "8f60140f51341f4f17ff53144f45fffffff4ff4f36ffc1162f62366fff350f619ffffff7fff2344f54566f",
  "f6fcffc897ff4ffffffff71ff11fffffff4f4454cf45fcffcedfffffff8ff89c9fc89f9fcf9eafca9ddfdd",
  "dffffffcffc8bffffffeaffafefffabg16/bfc8fc8beaffebcffe89d8fffffefccdfbff99caff8fccffcdf",
  "9fd9dcefceffffffff5f611ffffff7ff7f369f5314df455ffffff5ff4f34ff41febfebff7ff3351f651fff",
  "fff6ff633ffffff63ff736fff1173f6ff5df55571ff1143f41f45f45549f41147f6f5fffffff8f62148f42",
  "1e9fcf9f8fcabccfcddffffff4ff4474ffcc56af62b6eff235df601ffffff6ff6234af411faff634ff4f17",
  "afeff4fff4779ff114ff60f4cff47f8f4034ff4e7fffffff9ff5151f59f51f7f179f5f15ff755g12/5ff51",
  "173ff3ffffff3f1f711ffffff7ff7335ff75173ff73fff55555f5fffff55771ff13dbfd9f55f7d559f5115",
  "7f5f5fffffffcfecfcafeffc9fffbffffffcffedfffffffeffeabcffe8bebfeabeeffefd8ff8bffffffeff",
  "fabfffffffbfffbcffe8bdfffffccfecff9fffbcffecfdcffcfe8fe8bg22/19fffffbffff29ffff7dfffff",
  "ffff50bfff509fff72fffff2bfff719fffffffff72bfff51fffff6ffff509fff5fffff7cdffff99fff52ff",
  "ff54dfffffffff5fdfffffff4f7c140f5416ff5f1ecfda94cf55fffffff5ff5034ff50562f73366ff2b51f",
  "7f1g10/ab40f50162fff34ff71150f5ff44f54571ff1162f76f66f54548f541g13/1f71344f44549f4f168",
  "f423g15/4fbeffeab6af623ffffff50f611fffffffff62340f40172ff73fffc8950fdff4ff545ffffff42f",
  "42f44f44d48f601c6f4e5fffffffcfe89dcfc8dddfcf9fffca9dcfcdfffffffdffc8bdffc8ffefeabfeffe",
  "fddff99fffffffffefbdcfcc9feffefdfff89dcfcffdcfcfdfdffbfdffd9fdcfdcdfffffffefcedfffffff",
  "1f6014ff60145f4f579f5314df455ffffff4ff4036ff401e3f7236fff27d9fe89ffffff6ff66341f40173f",
  "f634ff63551f5ff4ff44771ff15f3f40ff5f75dffffff47f4e5fffffff0fef1f4fcf541f4f168f6f144f4f",
  "5ffffff4ff4f34ffcf1e2f6f3ffffff50f6f1ffffff6ff6fbf0f4f1eg11/70fcffffffff71fff142f4ff4f",
  "f4f55ff4f1g13/9f75f48f40ff9f4ffffffff4df4ffffffff4ff54fcffc8feafeaf7fffff58f6ffffffff6",
  "ff62ff8f40f6aff6f4ff40ffcf4ff4ef44f7fff1f4ff40ffef64fffffffcefdeffffffff1f71951f7195ff",
  "5fbffffff77f77fffffff5ff57fdffddf73f73bf7ff3bd9ff99ffffff7ff73b51f51dffffff5ff5195ff5f",
  "f55f5fdfffffff7f55f55f55df9f519fffdfdfffffff0f6f7e2ff63cff4f1eaf425d5f755fffffffff403c",
  "ffc05e2f6a7e6ff23d9ff99ffffffeff623d1f511e2ffe3fff627f0f4ffc7f445f1fff9e2f62fc4f645c8f",
  "c89cefcedffffff"]

/-- Packed bitset 1 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask1 : Nat := sunMask% [
  "f0f60140f40141fff1ffffff44f455ffffff6ff6234ff401eafeab66ff235ff601fffffffff62340f4016f",
  "fff34ff40151f5ff44f445ffffff42f40f44f4455ff51146f4effffffff0fef362fef341fcf368fcf355fd",
  "f7ffffff4ffcf3cffcfb62fef36ffff35ffef3ffffff6ffef340fcff62fff34ffcf350fcff44fcf771fff3",
  "g12/48fcf346fcf7fffffff0f601c8fc89e3f6ffe8f421c4f455ffffffcff403eff623e2ff23ffffffd0f6",
  "01ffffffeffeabc0f401e2ff63cffcf9d0f4ffc4f44ff1ff11cff40fe6f667c8f401cefcedfffffff0f6f9",
  "44f4cdffffff68f4af55f5ddffffff4ff48b4ff48962f6ab66ffab5fff8fffffff6ff6ab40f489ffffff4f",
  "f48950f4ff44f4cd73ffbb4ff48f66f6ef48f48946f4edg12/44f44541f4f16cf4f544f455ffffff4ff403",
  "4fff0162f62366ff2350f601g12/40f40162ff634ff44572f6ff55fff571ff11eafeaf44f44548f40146f4",
  "e5fffffff0f60f40f40f41ffff68f42f44f45g11/0f4ff40f62ff2f66ff2f50f60fffffff6ff62f51f51f6",
  "2ff6f4ff40f50f4ff44f44f7fff1f42f40f66f66f48f40g14/4f601f4f6f1f5f6f16cf62155f755ffffff4",
  "ff60f4ff60166f6676fff23dcfe89ffffff7ff73344ff01ffffff5ff71154f6ff44f64fffffff46f60f44f",
  "6454ff60146f6effffffff0f70151f51141f5f1fffffff6f777ffffff4ff5034ff50162f72366ff2fd8ff8",
  "9ffffff6ff723c8fd8973ff734fff0ff0f5ffccfdcd71ff1153f51f44f5457bf73g14/1f71151f51151f5f",
  "179f53155f555g12/5ff5117ff73377ff3351f711ffffff7ff7335ff51f73ff735ff51151f5ff55f555f9f",
  "f995ff5ff55f55559f51157f5f5fffffff0ff2151f53151f4f178f421g12/5ff423fff421ffffff76ff23d",
  "8feafffffff7ff62350f421fffffffff53150f4ffffffff73fff352f42f54f465f8f42f56f4e5fffffff4f",
  "6f540f4017ff7f368f42144f455ffffff4ff4034ff40162f62f66ff23f5f755ffffff6ff62340f40f62fff",
  "34ff40f50f4ffffffff71ff1153f51f44f44548f40146f4e5fffffffcfffdffffffddfdfdf8fdafdffdddf",
  "fffffdffd8bdffd89faffabfeffabd8ff89g10/abd8fd89faffebdffd89faffffdcfdcdfdffddfaffffdcf",
  "dcdd8fd8fdefdedfffffff0f60340f40341f4f368f42344ff57fffffffff4034fff0362f62366fff3g12/7",
  "ff73f40f40362ff63effeab50f4ffffffff71ff1342f40f44f44748f403g13/1f68b41f48b73f7fb69f4ab",
  "cdfcdfffffff4ff48b4ff48b63f6abffffffd9fe8bffffff6ff6ab41f4fbffffff4ff48b5ff4ff45f4cf71",
  "fffb43f48f67f6ef4df4cf57f5fffffffff9f711ddf555d9f5f1f9f531ddf555ffffffdff513dff511fbff",
  "bbffff33d9f711fffffffff733ddf555fbff73ffffffd9f5ffddf555f9ff11dff55fddf55fd9f511dff5ff",
  "fffffff0f60140f40141f4f17ff53144f45fffffff4ff4f34ff40162f62366fff350f601ffffff6fff2344",
  "f44566ff67cffc895ff4ffffffff71ff11fffffff4f4454cf44fcefcedfffffff8fe89c8fc89f9fcf9e8fc",
  "a9ddfdddffffffcffc8bffffffeafeabeeffabg16/bbc8fc89eaffebcffc89d8fffffcfccdf9ff99caff8f",
  "ccffcdd9fd99cefcedfffffff1f611ffffff7ff7f369f43145f455ffffff4ff4f34ff41febfebbf7ff3351",
  "f611ffffff6ff633ffffff63ff734fff1173f6ff55f55571ff1143f41f45f45549f41147f4f5fffffff8f6",
  "0148f401c9fcf9e8fca9ccfcddffffff4ff4474ff4456af6236eff2358f601ffffff6ff62348f401faff63",
  "4ff4f17af6ff4fff4579ff114ff40f4cff45f8f4014ef4e5fffffff1f71151f51f51f5f179f5f15ff555g1",
  "2/5ff51173f73f77fff3f1f711ffffff7ff7335ff51173ff73fff55551f5fffff55571ff11dbfd9f55f555",
  "59f51157f5f5fffffffcfecfc8fefbc9fefbffffffcffedfffffffeffeabcffe8beafeabeeffefd8fe8bff",
  "ffffeffeabfffffffbfffbcffe8bdffeffccfecff9fffbcefecfccfecfc8fe8bg22/09fff7fbffff29ffff",
  "5dfffffffff50bfff509fff72bffff2bfff719fffffffff72bfff50fffff6bfff509fff5fffff54dffff19",
  "fff50ffff54dfffffffff5edfffffff0f70140f5014ff5f1e8fda944f55fffffff4ff5034ff50162f72366",
  "ff2350f7f1ffffffefffab40f50162fff34ff50150f5ff44f54571ff1162f72f44f54548f501g13/1f7114",
  "4f44541f4f168f421g15/4f3effeab62f623ffffff50f601fffffffff62340f40162ff63fffc8950f4ff4f",
  "f445ffffff42f40f44f44548f40146f4e5fffffffcfe89dcfc89ddfcf9fffca9dcfcddffffffdffc8bdffc",
  "8ffefeabfeffefddff99fffffffffefbdcfc89feffebdfff89dcfcffdcfcfdfdff9fdffd9fdcfccdffffff",
  "defcedfffffff1f6014ff40145f4f579f53145f455ffffff4ff4034ff40163f62367ff23d9fe89ffffff6f",
  "f62341f40163ff634ff40151f5ff4ff44571ff11f3f40ff5f445ffffff47f4e5fffffff0f6f1f4f4f541f4",
  "f168f4f144f4f5ffffff4ff4f34ff4f162f6f3ffffff50f6f1ffffff6ff6f3f0f4f16g11/50f4ffffffff7",
  "1fff142f4ff4ff4f54ff4f1g13/9f71f48f40ff9f4ffffffff4cf4ffffffff4ff40fcffc8feafeaf7fffff",
  "58f6ffffffff6ff62ff8f40f6aff6f4ff40ff8f4ff4cf44f7fff1f4ff40ffcf44fffffffcefceffffffff1",
  "f71951f5195ff5f9ffffff77f77fffffff5ff55fdffd9f73f73b77ff3bd9ff99ffffff7ff73b51f519ffff",
  "ff5ff5195ff5ff55f5fdfffffff7f55f55f55df9f519dffdfdfffffff0f6f1e2ff23cff4f1e8f421d5f555",
  "fffffffff403cff401e2f623e6ff23d9ff99ffffffeff623d1f511e2ff63eff623d0f4ffc4f445f1fff1e2",
  "f62fc4f445c8fc89cefcedffffff"]

/-- Packed bitset 2 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask2 : Nat := sunMask% [
  "g289/ef6fffffefffffffffefffff7f7g33/efeg15/dg23/6f7g27/eg16/effdg17/7g44/eg29/eg14/dg1",
  "1/dff7ff7g26/6ff7ffeff6g32/7ffeg14/efffffeg44/7ff7ff7g11/7g23/7g32/7g44/5g11/dg27/7f7f",
  "ffffefffffffffefefff7f7g87/eg19/7fffffffff5fffffdfdg15/6f7g27/6g16/efffffedffff7g41/7f",
  "f7g23/dg15/7g59/7g43/5fffff7fffffffff6g19/6g39/efeg15/7g37/dg27/6ffffedg53/5g16/eg53/e",
  "7g29/eg35/eg47/dg11/eg17/eg11/cfffffdfdg14/7cg29/eg22/efffff7g32/dffffffff7ff7g39/dg77",
  "/dg25/dg21/dfdg15/dg35/dg41/dg47/dg17/6g29/eg29/7g65/dg17/dg103/dg69/7fffff7g71/7g11/d",
  "fefffffeg11/eg39/dg10/eg62/efffffffffdfffffdg10/7ff7g39/dg16/7ffffff7g47/7f7g11/eg68/e",
  "g44/eg173/7fffdfdg14/7df7g27/7ffff7g18/dg23/5f5g44/effcffffffff7ff7g38/7ffeg38/eff5g11",
  "/effffffff7fffffeff6g15/dg17/cfeg27/eg47/cg13/dg27/7g59/dg17/5fffff7g65/dfcfffffffffef",
  "7fffefeg33/4g67/5g15/dg22/7dg34/7dg17/dffff6g20/dg26/eg12/dfffffdg16/77f7g27/7fffffdg4",
  "1/dg13/dg29/effeg11/eff6g33/eg16/eg11/eg47/eeg10/"]

/-- Packed bitset 3 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask3 : Nat := sunMask% [
  "g313/7g35/eg41/6g29/eg16/eg95/eg29/7g29/6fffffeg59/eg47/7g174/efffff7g89/eg467/dg70/eg",
  "53/eg30/eg83/dg29/eg11/dfffffdg17/cg29/eg22/eg90/dg77/dg47/dg95/dg65/7g125/dg191/7ffff",
  "f7g71/7g11/dg143/dfffffdg10/7g59/7ffffff7g47/7g305/dg16/7dg29/7ffff7g42/5g100/7g90/dg1",
  "7/eg29/eg47/cg119/7fffff7g65/dg17/eg35/6g214/eg210/eg77/eg10/"]

/-- Packed bitset 4 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask4 : Nat := sunMask% [
  "g297/eg15/7g35/efeg39/6g29/eg16/effdg92/eg26/dff7g29/6fffffeffeg104/7g116/dg57/efffff7",
  "g89/eg37/dg74/7g84/7g103/dg93/7g71/dg124/eg30/eg35/eg47/dg29/eg11/dfffffdfdg15/cg29/eg",
  "113/dg77/dg25/dg21/dfdg15/dg77/dg65/7g317/7fffff7g71/7g11/dfffffffeg11/eg113/eg26/7g66",
  "/7g47/7g127/eg320/effcg50/7ffeg38/effdg11/eg14/effeg15/dg17/efeg27/eg47/eg119/7fffff7g",
  "65/dfcg17/eg33/6g83/dg22/7g35/7g44/dg26/eg35/77g124/eg48/eg28/eg48/eg10/"]

/-- Packed bitset 5 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask5 : Nat := sunMask% [
  "g289/ef6g21/7f7g33/efeg15/dg23/6f7g27/eg16/effdg17/7g74/eg14/dg11/dfffff7g26/6ff7g107/",
  "7ff7ff7g11/7g23/7g77/5g11/dg35/efffffffffefeg93/eg37/dg74/7g188/5fffff7fffffffff7g19/e",
  "g57/7g37/dg27/6fffffdg124/e7g29/eg83/dg29/eg11/cfffffdfdg14/7cg29/eg28/7g41/7ff7g39/dg",
  "103/dg21/dfdg93/dg65/7g59/7g65/dg17/dg103/dg69/7g77/7g11/dfffffffeg11/eg113/efffffffff",
  "dg16/7ff7g63/7g47/7f7g11/eg113/eg320/effcffffffff7g41/7ffeg38/effdg11/effffffff7fffffe",
  "ffeg15/dg17/cfeg27/eg47/eg13/dg27/7g77/5fffff7g65/dfcfffffffffef7g39/6g106/7g35/7g23/6",
  "g20/dg26/eg128/dg81/eg77/eg10/"]

/-- Packed bitset 6 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask6 : Nat := sunMask% [
  "g313/7g35/eg17/dg23/6g46/eg95/eg59/6g41/7g23/eg47/7g71/7g102/eg95/eg154/7g102/7g59/7g1",
  "43/7fffffdg53/7g16/eg53/e7g29/eg83/dg11/eg17/eg11/dfffffdg16/7cg29/eg28/7g41/7g42/dg12",
  "5/dg95/dg65/7g59/7g65/dg281/dg143/dfffffdg10/7g66/7g47/7g305/dg16/7dg34/7g42/5g58/7g41",
  "/7g65/7g24/dg17/cg29/eg47/cg41/7g77/dfffff7g65/dg17/eg35/6g166/6g47/eg299/"]

/-- Packed bitset 7 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask7 : Nat := sunMask% [
  "g289/cf65ffffcfff7fffffcfffff7f75g20/6ff7ffffffffeffdg16/e5g14/efcfff4f45g14/ef6fffff5",
  "5ffffcg14/effdffffffff6ff5bffff7dg19/eg33/dfffffff6ffffffff5ffcff7dg11/bf6ff7ff5ffdff4",
  "ff5g20/7fffff6ffdffeff65g22/effffff7g22/e5fffffffcfffdffff6ffdg17/cffcff7ff73f4ff4ffff",
  "fffffef63fffffffeg11/6ef65g20/eff7fffffffdeff9g17/dg20/ef45ffffffffeffbf7g24/ef73g13/6",
  "eff7f77f7g20/eff77fffff7ffeffbg32/eg17/effbffef7ffffff3ffff7fffffffffdffffddfdffcg12/6",
  "f77g19/eff7fffffffffcffdg19/77ff7f4fff5ff4f5g20/eg30/dg17/5ff5g35/dg29/5ff5g31/55ffff5",
  "fffffffffdff3g14/dfcbg56/7f7g12/7ff7g19/effdff4ffffff3g14/effffcdg11/cff3ff5ffdg19/66f",
  "f7ffeg26/7f66ffffdffffff5g20/bfcfffffffffbf6g23/ddfffffcffffffffdg20/efffffefffffcffbg",
  "14/dffdfffffffdfffdffeffffddg16/dcfdg21/dff5fddfdff5dffff7fff3f7dff7g19/7fff7g26/dffdg",
  "37/7ff5ff7ff77g16/6bg13/edf5bffdfedg19/effebg26/df6ffffffffeffffffff5fffff6dg11/bffff6",
  "fffffddffff7g14/ddfdfffdfffffdffbffdffdg23/bffffffffdff9g17/dg16/dffddffdg13/dffdffdff",
  "ffffffdg12/7fddffffc5ffffffff7fe4ff5g19/e6ffbg29/5fefffffcfffdg26/cg23/dffbfcdfffffdff",
  "ffeffcbffdffdg19/eeffbg28/edg11/dffcfffffefeg14/ccfffffffd9fcffcg12/5g17/7ffdff5g26/7f",
  "f7ffdff5g20/7ff7ffffffff7g47/dff7ffffffffdfffffdfcg26/eg12/dff5g17/7fffffff6g26/eff6dg",
  "13/cg14/dfffffd5g34/77ff3ffffffff5ff5g17/7g16/dg18/bg13/5ffdfffffffffefeffffffffeg14/e",
  "g20/efffbg37/eg11/effeg11/efffeffffffffbg35/7g28/77fffff7g22/75fffff7g10/7ffffffdg16/7",
  "g11/5g158/cdfcffedffff7eff3g25/eefebfffffff54fe1g19/7fff7fffffdfffffffcffd5g10/ebf4cff",
  "ff7fff1fcffcg12/bfddfcffddfffffffcbffefedg22/ebffeg25/edffeffffdffffffffefffefeg12/bg2",
  "9/3ffffffff5fffffdff3g26/7ffbfffff7ffdffdg14/5ff5ff7ffffffff7ff5g20/bg32/dfcff5fffff7c",
  "f7ff77f6g21/7g10/74g17/df6g15/5g17/effff5ff6g21/dffdffffffffdg10/edfeg20/eefeffffffffd",
  "cfeg15/dfedfeeg11/cfcfffefcdg10/ebffefeffffffffcffdg20/7g11/7fff7g23/bfffff7fffffbg29/",
  "7g25/7fffffffffbg14/effffefffffcg12/5f7dg19/e6f7fffeffffddff9g14/5f7dfeeg11/4ffffc7f5f",
  "ffffffffeffbffdf7ffffffbfcffdffffffff"]

/-- Packed bitset 8 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask8 : Nat := sunMask% [
  "g291/6fffffcg17/7g107/eg14/effdg17/7g74/eg26/dff6g29/6fffffeff6g23/eg77/7ff6ff6g11/7g2",
  "3/7g77/dg65/7g23/7g83/7g17/dffeg38/7g32/7g14/5g209/eg95/eg32/eg125/eg164/dg185/eg47/dg",
  "29/dg23/dg89/dg497/eg113/eg107/dg47/effffffffeg89/eg14/eg320/effcffeg38/effffffff7ffeg",
  "20/7g17/effdg11/eg14/effeg35/eg23/eg47/eg200/7fffff7ffffffffeg32/7g107/eg74/dfffffdg26",
  "/eg23/7g11/7g125/efffffeg38/7g32/eg59/"]

/-- Packed bitset 9 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask9 : Nat := sunMask% [
  "g450/6g71/6g11/eg23/dfffff4g23/7g77/dg11/dg101/dg239/eg35/eg35/7fffffcg431/dg209/dg179",
  "/eg401/eg113/eg203/eg107/dg119/dg23/eg89/eg377/eg53/cg29/cg23/dg77/dg215/7g281/7g275/"]

/-- Packed bitset 10 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask10 : Nat := sunMask% [
  "g394/7g43/eg11/efffbg79/cfffdg11/bfffffffdfffffcg29/7g63/dg19/dg17/dfffff7fffffdg93/dg",
  "23/5g13/7g27/bg13/eg137/eg71/7g189/dg17/bg17/bg127/eg15/7g61/eg35/eg179/5fffff7g101/7f",
  "ffff7g183/bg59/dg23/dg13/dfffffdg29/cfffffffff7g59/dfeg63/bfeg11/efffbg97/eg11/eg15/dg",
  "17/7g35/7g361/5g23/eg89/eg123/dg211/eg11/7fff3g37/7g27/7g13/cfff5g11/bfcfffff7fffdfcg1",
  "5/bg17/bg59/dg65/bg17/7g35/7g59/bg275/dg11/bg37/7g45/7g167/dg35/bg25/"]

/-- Packed bitset 11 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask11 : Nat := sunMask% [
  "g289/cf6fffffefffffffffefffff7f7g33/eg35/efffff4f5g29/eg14/effdg17/7g74/eff7g23/dffeff",
  "7g26/6g107/7ff7g17/7g23/7g77/5g57/eg77/eg17/eg29/dfffffdfdg74/7g156/dg31/5fffff7g29/eg",
  "57/7g37/eg27/efffffdg11/efffffdg71/dg34/eg30/eg35/eg41/efffffdg41/dfffffdfdg14/7dg100/",
  "7ff7g32/effffffdg73/dg29/dg21/dfdg15/dg73/dfffdg47/dg17/4g125/dg17/dg71/dg31/dg39/dg29",
  "/7g89/dg19/eg113/eg69/7g37/dg47/eg98/eg14/eg320/effcffffffff7g41/7ffeg38/effdg11/effff",
  "ffff7fffffeffeg15/dg17/efeg27/eg43/efffeg119/5fffff7g11/dg53/dfcfffffffffef7g39/6g17/d",
  "g17/dg47/dg23/dg35/eg17/dffffeeg11/cfdfffefdg26/eg35/7g174/eg29/eg29/eg28/"]

/-- Packed bitset 12 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask12 : Nat := sunMask% [
  "f3f6e7fff64df9fff1fffffff7f677fffffffff663fff66ffffffff6ffe7fff7g25/3fffffff9fffff4f66",
  "5g10/5ffffeedfff7dg14/3fff36ffefb65fff3g18/effcfffffdffffffffefffff7ffef3g13/2feffe6ff",
  "f3g12/74fcff75fff3g12/79ffffe6g11/ef6e7fffcfdf7g11/5f555fffffffff5c7fff7f7g33/ec5feffe",
  "ffffffff7fffff4f47ffdff75fffc4ffff767fdffdffefcedfffffffff6fb6ff4cdffffff6ff6affff5ddf",
  "fffff6ff48bfffeefffffffefffef7g20/6bbg15/7ff6ff4ef7ffffbfffc8f6fffffffff9feff4eg13/6ff",
  "4cfffffff6cf4g17/ccfffffcg16/6g15/cfe8g14/7f7ff75fffffdff9fffffffecfccffdf59g14/7f7fff",
  "ff55f7ffffffbfdbf77f55g11/3ffff55ffffffff7ff7f77f7g21/3g11/bfdff77f77f7fff1ffbfd1f7ff7",
  "7f7bf7g15/effabfffef9fffffbeefeabfdffdg10/eefffffedffffffefffeffefefbg13/eff99g19/effe",
  "fffffffeefecffcfecdffff9feefeeffffffffefff7fff5df6g12/7f777ffffff7ff75ffff557g37/7ff7g",
  "19/77fff7fffd5fffffff7ff7g15/7f7f77ff55dfffff7ffffff75f55dg16/5dfffffff7ff77f7f7f7g31/",
  "5g11/dffdffffdff7ffdf57df7df7ff5f7fffffff6ffe7fff73bfbfff3fbfeabg16/abfff66g11/eg20/2f",
  "6f3g13/bg11/7fff3fafeaffef66ffbffbff6fee7fffffff6ffffffff0fffffff6bff3367fff7g16/45fff",
  "ffff7ff7ff7fff7g13/2ff8g14/3g10/75ff13fbff1fecffc7f9ff9g26/dfffffcffaffffddg11/abfffdc",
  "dg17/bg13/8ff8bfafffbfffffffbfffffdfdedfdffdg10/dfdfffffffeg11/ef6f37fffcf7dfff768f463",
  "7dff57fffffffffc43ffff47ffffffeefff7g19/af7c3eaffe3fffffffffdffffffff7fff73effeffedfcf",
  "f79f5dg14/bfeabfffffffbfffbfbfdaffdfcg12/abfffceg32/9fefbg15/dfffffeeffdfffbfffdaffffe",
  "effdfdg18/bbfffdddf9fffbf9fdbbfdfdddfffffffffdbbfffddg18/bg17/dfbfffbfffffffffdfffdfff",
  "dfffffffffdfffffddffdfffffffdfffffffffaffabffff1be9fff9ffff7fe5ff5fffffffeffffbffff5dg",
  "31/5ffcde6ff6g20/5ff1g11/4dfdffdg14/bffbbfffd99f9fff9fbfdbbfdfdddfffffffffd9bg37/9ff9b",
  "g13/9fffffffdfdffffbbffff9ffdfffff9fd9ffffdg11/6fbg11/bfdf5fffdf5fdfffffffff4fbfffefff",
  "ffffff7fffffffeg21/7g11/3f7fffffffffdfff9fbfffffff6fff9f5fff7fffdfffffffbfeabeff42df9f",
  "ff9fdfcabg12/6ff447fffcedg15/7f3g13/bf7b3fbff73g19/dff55effecffdff47fdf59f6ffce7ffffff",
  "fbfffbffffff7bfff3fbfdfb7ff775g15/555g13/7f7g21/3ff73fffffff7f5fffffffff7ff13fbffbffff",
  "fdd7ff5dff7f5f5g18/e9g10/efffdfffffffeffeeffffecg38/bg16/ecfeefffffffeffeffffffcff9ff9",
  "g23/99g10/ebg15/58bfff7eg11/eg22/79fffffeg10/7ffffffeffffff9fffffffff7ddfffffffff5fdg1",
  "51/3f7b36ff55de9fff978f5f3g36/76fff3g31/9ffff6ff57fffffffeffdbf6eff7f79f7dfe6f7fdfffff",
  "ffefeaffffc8ffdfffffffcaffffddg16/ddffffffffeffeg20/cfecg20/efffffdffbffffd9ffeffeg20/",
  "bf7bf6ff62b7dfff5fdf5777df5f5ffffff6ff42ffff557g10/67fffffbg13/bf6e3ffffe7fffffff9f5ff",
  "6ff4777fff95fbfc1g28/efffffcfffffffff8f6fff7g19/eg15/6f6g15/0f7g15/1fdfffffffff5fffffa",
  "fefffff4fffff5g15/bg11/9g11/dg10/effdfffffcdg14/efeg20/eeffeffffffffdfdfffefcefffffffe",
  "ffc8ffefeefffffffeefdeffffffff7ffff7fff997ffffbffffff77ff7fffffff7fff7ffffddffffffff7f",
  "f7ffffffbg13/3ffbg16/dff75fdfdfffffffffd5f7ffdfdfbffbffffdfdg16/ebfffff1fef5f7f5f7d5ff",
  "fffffff7a3fffdc5fffffffeffe7g21/7d5f2ffe7g19/5fff9faffaffcf7c5fbffbffefdefffffff"]

/-- Packed bitset 13 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask13 : Nat := sunMask% [
  "f3f6e7fff64df1fff1fffffff7f677fffffffff663fff66ffffffff6ffe7fff7g25/3fffffff9fffff4f66",
  "5g10/5ffffeedfff7dg14/3fff36ffefb65fff3g18/effcfffffdffffffffefffff7ffef3g13/2feffe6ff",
  "f3g12/74fcff75fff3g12/79ffffe6g11/ef6e7fffcfdf7g11/5f555fffffffff5c7fff7f7g33/ec5feffe",
  "ffffffff7fffff4f47ff5ff75fffc4ffff767fdffdffefcedfffffffff6fb6ff4cdffffff6ff6affff5ddf",
  "fffff6ff48bfffeefffffffefffef7g20/6bbg15/7ff6ff4ef7ffffbfffc8f6fffffffff9f6ff4eg13/6ff",
  "4cfffffff6cf4g17/ccfffffcffffffff7fffffff6g15/cfe8g14/7f7ff75fffffdff9fffffffecfccf7df",
  "59g14/7f7ff7ff55f7ffffffbfd3f77f55g11/3ffff55ffffffff7ff7f77f7g21/3g11/bfdff77f77f7fff",
  "1ffbfd1f7ff77f7bf7g15/effabfffef9fffffbeefeabfdffdg10/eefffffedffffffefffeffefefbg13/e",
  "ff99g19/effefffffffeefecffcfecdffff9feefeeffffffff6fff77ff55f6g12/7f777ffffff7ff75ffff",
  "557g37/7ff7g19/77fff7fffd5fffffff7ff7g15/7f7f77ff55dfffff7ffffff75f55dg16/5dfffffff7ff",
  "77f7f7f7g31/5g11/dffdffffdff7ff5f57df7df7ff5f7fffffff6ffe7fff73bfbfff3fbfeabg16/abfff6",
  "6g11/eg20/2f6f3g13/bg11/7fff3fafeaffef66ffbffbff6f6e7fffffff6ffffffff0fffffff6bff3367f",
  "f77g16/45fffffff7ff7ff7fff7g13/2ff8g14/3g10/75ff13fbff1f6cffc7f9ff9g26/dfffffcffaffffd",
  "dg11/abfffdcdg17/bg13/8ff8bfafffbfffffffbfffffdfdedfdffdg10/dfdfffffffeg11/ef6f37fff4f",
  "7dfff768f4637dff57fffffffff443ffff47ffffffeefff7g19/af7c3eaffe3fffffffff5ffffffff7fff7",
  "3effeffedfcff79f5dg14/bfeabfffffffbfffbfbfdaffdfcg12/abfffceg32/9fefbg15/dfffffeeffdff",
  "fbfffdaffffeeffdfdg18/bbfffdddf9fffbf9fdbbfdfdddfffffffffdbbfffddg18/bg17/dfbfffbfffff",
  "ffffdfffdfffdfffffffffdfffffddffdfffffffdfffffffffaffabffff1be9fff9ffff7fe5ff5fffffffe",
  "ffffbffff5dg31/5ffcde6ff6g20/5ff1g11/4dfdffdg14/bffbbfffd99f9fff9fbfdbbfdfdddfffffffff",
  "d9bg37/9ff9bg13/9fffffffdfdffffbbffff9ffdfffff9fd9ffffdg11/6fbg11/bfdf5fffdf5fdfffffff",
  "ff4fbfffefffffffff7fffffffeg21/7g11/3f7fffffffff5fff9fbfffffff6fff9f5fff7fffdfffffffbf",
  "eab6ff42df9fff9fdfcabg12/6ff447fffcedg12/7ff7f3g13/bf7b3fbff73g19/dff55effecffdff47fdf",
  "59f6ff4e7fffffffbfffbffffff73fff3fbfdfb7ff775g15/555g13/7f7g21/3ff73fffffff7f5ffffffff",
  "77ff13fbffbfffffdd7ff5dff7f5f5g18/e9g10/efffdfffffffeffeeffffecg38/bg16/ecfeefffffffef",
  "feffffffcff9ff9g23/99g10/ebg15/58bfff7eg11/eg22/79fffffeg10/7ffffffeffffff9fffffffff7d",
  "dfffffffff5fdg151/3f7b36ff55de9fff978f5f3g36/76f7f3g31/1ffff6ff57fffffffeffdbf6eff7f79",
  "f7dfe6f7fdfffffffefeaffffc8ffdfffffffcaffffddg16/ddffffffffeffeg20/cfecg20/efffffdffbf",
  "fffd9ffeffeg20/bf7bf6ff62b7dfff5fdf5777df5f5ffffff6ff42ffff557g10/67fffffbg13/bf6e3fff",
  "fe7fffffff9f5ff6ff4777fff95fbfc1g28/efffffcfffffffff8f6fff7g19/eg15/6f6g15/0f7g15/1fdf",
  "ffffffff5fffffafefffff4fffff5g15/bg11/9g11/dg10/effdfffffcdg14/efeg20/eeffeffffffffdfd",
  "fffefcefffffffeffc8ffefeefffffffeefdeffffffff7ffff7fff197ffffbffffff77ff7fffffff7fff7f",
  "fffddffffffff7ff7ffffffbg13/3ffbg16/dff75fdfdfffffffffd5f7ffdfdfbffbffffdfdg16/ebfffff",
  "1fef5f7f5f7d5fffffffff7a3fffdc5fffffff6ffe7g21/7d5f2ffe7g19/5fff9faffaffcf7c5fbffbffef",
  "defffffff"]

/-- Packed bitset 14 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask14 : Nat := sunMask% [
  "fffeg23/eg69/dfffffcg19/eg165/ef6fffffeg15/7f7g53/eg21/4f5g17/7fffffffffefeg14/effdfff",
  "fffff6ff7fffff7g26/efffff7g20/7g17/7ffeg14/dff6g11/eff7g26/6g62/eg17/7g20/effcfffff7g1",
  "7/7g23/7g32/7g44/7g11/dff7ff7ff7g18/efffffffefffffffffefeg32/eg24/eg35/efffffefeg29/dg",
  "17/7g89/dg81/7g41/dg31/7fffff7fffffffff7g19/eg57/7f6g35/efffff6g21/6g16/efffff77g94/eg",
  "42/eg65/eg17/dg29/eg11/efeg14/6effff7g29/eeg23/ef7g35/effedfcff7ff7g39/dfeg71/dg17/dff",
  "fffefffffdg23/dg15/dg73/dfffdg19/dg45/5g59/6g83/dg53/dg17/dfffffffdg15/dfffffffdg39/dg",
  "29/7g29/7g61/efffffeg11/eg99/dg13/eg69/7g23/7g13/dg33/7f7g125/eg107/7g17/7g23/7g11/7g1",
  "58/effdffffffff7eg40/76g40/effdg14/6effff7fffffe7g11/eg53/eg25/eg21/eg13/dg123/dg55/cf",
  "ffffffffef7g39/6g17/cf7g15/dg25/eg45/dg35/eg22/eeg11/dfdfffefdg15/eg10/eeg109/dg17/dff",
  "7ffdg45/5f7g27/eg25/7fffeg29/efffffcf7fffffffffeg10/"]

/-- Packed bitset 15 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask15 : Nat := sunMask% [
  "f7feg51/6g41/dfffff5fe7g16/effffffdg158/ef6fffffcfff7g11/5f55g74/4ff7g16/77fffffdffffd",
  "g14/effddfffffffefffbffffddg25/eg47/eg15/bg11/9feffdg14/7fffdfffffff7ffdg59/edg40/cdg2",
  "0/7f7g20/77f55g26/7ffff77g23/7g17/7f77g11/bf7ff7ff7g18/effbg13/eeffbg31/effffffeg17/eg",
  "35/efffffeffffffffbg22/ddf6g12/7ff7g56/7ff7g65/5g16/d5g32/7g35/5g31/7dffff5fffffffff7f",
  "ffffff73g10/ebg56/7f6g35/eg12/bg14/6ffffffff5g11/7ff7g29/7ff7g65/dg166/7ffffffdf7dffff",
  "7fff7f7dff7g52/7dg16/dg21/dfdff7ff7dg16/ebg16/dbffdfcg71/dfffffeg12/bffffefffffdg23/dd",
  "ffdfffffdffbffdfddg70/dfffdg19/ddg10/dfffffffffeffbfffff1ffdg10/e5ff5g50/5ffdfeg39/dg2",
  "3/bffffd9ffdfffffffdbffffddg50/dffdg14/dfffffffdg15/dfffffffd9g38/dfdg27/7g29/7g11/7g5",
  "5/dfffdfffffdfcg99/dff5fffffff6ffcg20/7ffffffffdg39/7g26/7ffffffff7fdg18/bg16/dg20/edg",
  "14/dg73/effeg11/effffffdfffff9g302/7f7bf6ff55ffdffff7ef7g38/77g40/6ffd7g11/bf6eff7f7ff",
  "7dfeff7g11/ebffffe9ffdfffffffcbfffffdg26/eg23/dffdg20/eg43/7bfffffff7dfffffdff7f7ff7g3",
  "0/7g38/dg19/ebg34/cfffffffffcf7g39/6g17/cf7g15/5g25/eg33/dg47/efeg20/eeg11/dfdfffefcg1",
  "1/ebffffeffffffffeffdg14/7fff9f7g12/7ff7g29/7g40/dff75g16/7ffdffffffbffffdg33/5f7dg26/",
  "eg26/dffeg29/effbffdf7dfffffbffffdffffffff"]

/-- Packed bitset 16 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask16 : Nat := sunMask% [
  "fffeeffffe6g29/7g17/eg46/e6g11/7ffffeeg25/7g47/efffff7g18/6fffffeg17/6g22/7g20/6effffd",
  "g15/df57g10/5g45/effeg14/6f67g16/76g28/ceg10/eaffffdg30/eg46/eeg10/ebg31/efffeffffffff",
  "efeg57/efeg41/eeg22/7fffff57ffffffffbfdbf77f57g11/3g14/7ff7f7ff7g21/7g16/77f77ffffffff",
  "bff7f7ff7ff7g21/effffeffffffffeefeag31/efffeffefeg15/eg34/eeffeffffeeg28/dg15/7ff7g11/",
  "7g44/7ff7g58/7ffffff7g16/57g26/7ff7ff7f7g65/7fffff7g12/effff7bffffffffbfeag17/bg38/7f6",
  "g33/bfeeg16/eeg17/6ffffffffbfffff7g32/7g20/6g41/dffeg166/7g14/79f5g17/dg41/7fffbg40/7f",
  "f7g17/eag14/bfdbffdfdg12/bg64/eeg11/ag29/bffffdfffffffff9ffbffdfdg12/bg82/dg44/e5ff7g5",
  "0/5fffff7ff6g35/6g182/dfdfffdfdg11/dg15/7g29/7g29/bg31/eafeff42ffffffffdfceg16/57g22/7",
  "g57/dff6ffff5ff6ffeeg28/dff7ff77g32/7f7g21/3ff7g37/7ff5g38/eg78/efeefffffffeffeffffffe",
  "g310/7bfeff77fffffff7ffdg38/77g40/6fff7fffffffefffbf7fff7f7ff7ffeff7g11/eag16/cag32/ef",
  "feg20/dg23/eg43/7bf6ff62ffffffffdf77ffff7g30/eg29/eg13/6ff67ffffffffbfeg35/cfffffffff8",
  "fefff7g35/7f6g15/4f7g33/afefffffeg59/dg21/efeg21/eg17/efeffffffffefffbffffeffffffffeg1",
  "7/7fffbg29/7g17/7g43/77g14/7f7ffdg39/efffff5g14/bg14/effeg26/2ffeg26/affbffdffeg19/"]

/-- Packed bitset 17 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask17 : Nat := sunMask% [
  "g58/eg44/eff7g11/7ffffeeffff7g20/7g29/eg17/efffff7g18/6fffff6g17/6fffffdg16/7dfffff6g1",
  "9/cg15/df57g10/5eg44/effeg14/6f77ffdfffffffe6fffffeffdg22/effcefffffffeffeaffffdffffff",
  "ffeffeag13/efffeg43/eg15/bfeg44/cg17/ceg22/eg48/bfffffffeffceffff5g23/5g12/bff7f57g11/",
  "3g19/7g24/7g16/77f77fffffbfffffbf7ff77g28/efffffffffefeaffdg13/eeg13/efffeg20/eg34/eef",
  "eeffffeefffffffeefeeg16/7g18/7g11/7g85/7ff7g20/7ff5g14/7g36/7g47/dg10/7ffdff7df7ff7g20",
  "/7bg10/eag17/ag38/6f6g41/66ffffffff6feeg17/6g11/7g35/7g20/eg29/dg11/dffeg38/dffbg17/bg",
  "68/dg40/7g12/effeg17/eg14/eg23/ef7g35/effffffff7df5g35/daffdfdg12/eg68/dffffffffaffffe",
  "eg38/dfdbffdfdg12/bg82/dfffdg40/e5ff7fffffffeg42/5fffff6ffeg20/dffbg11/6ffdg25/dg11/df",
  "ffffdg93/dg41/dfffffdg13/eg15/7fffffffeg21/7g37/efffdg25/62ffffffffdfeag13/eff66g40/7f",
  "fffff7g32/dff6ffdf7ff6ffeeg28/dfffff77g32/7g23/7ff7g40/5fff7g34/eg11/effeeg73/effeffff",
  "ffeg29/bg11/eg16/7ag17/eg29/eg34/7g170/6ff77fffffff7ffdg38/76g56/bf6fff7f7dffffe6g31/e",
  "effffdg27/effeg20/cfeg21/effffffffbfffffbg31/6ff7g17/7g11/5eg17/6g22/7ffffffeg13/6ff77",
  "g46/cfffffffffcf7g39/6feg15/4f7g33/efefffff6g59/dg23/eg20/eg29/efffbffffeffffffffeg21/",
  "bg29/7g17/7g43/7g15/7f7ffdg30/eg14/5g14/ag14/effeg26/6ffeg29/affdffeg19/"]

/-- Packed bitset 18 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask18 : Nat := sunMask% [
  "f5g52/efffff7g18/5ffffeg17/e4g11/7fffffeg10/77g11/dffff7g11/6fffff75g28/efffff7g18/4ff",
  "fff7g17/4ffff75g16/7fffffe6g11/eg23/5g35/eg17/cfffff7g17/6fffffdg35/5ffff65g17/dg28/ee",
  "ffff7g18/cg22/efffff77g10/6g41/6g35/eg23/efffffeg35/efffffefffff7g12/7fffff7g17/7g34/7",
  "g23/77g17/7ffff7fffff77ffff77g23/cfffffdg11/efffffdg28/eg23/eeg35/effffeeffffefffffeg6",
  "5/eg23/efffff7g17/efffff7fffff7fffff7fffff7g23/75g10/7g42/7g16/7ffffff7g17/dfffffdffff",
  "7fffff7fffff7fffff7g12/4fffff7g11/eg35/7fffffeg17/6g29/7g23/6g11/6fffff5g16/75g35/7g16",
  "/66g29/dfffff7ffff6fffff6fffffeg12/cg17/eg83/dfffffdfffffefffffcg11/eg11/4ffff7dg10/ee",
  "ffff7g29/e6g22/e6ffff7g23/7dffff7fffffedffff6g18/dg23/dg125/dg95/dg41/dffff75g16/75g35",
  "/eg16/7fffff77g22/75g16/7g24/dg17/dg95/dg23/7g53/7g29/7g23/5fffff7fffffdg23/cg76/eeg28",
  "/7fffff7ffffffcg10/6g12/dg16/7fffff7g36/7g22/77g23/5g11/5g11/7g34/eg29/eeg47/dfffffdg1",
  "6/eg311/7g11/7eg40/76g17/cg41/6ffff7ffffff6g35/dg29/eg47/cfffffdg11/cg23/7ffff6g47/eg2",
  "3/65ffff77g16/effffff5fffff7g35/5g11/efffffdg35/6g17/dg29/dfffff6g88/7g23/6g23/7fffff7",
  "g17/eg17/7g71/7g41/7g30/7g17/5g29/6g29/7g23/dg11/6g22/"]

/-- Packed bitset 19 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask19 : Nat := sunMask% [
  "g103/eg58/6g35/efffff7g65/7g18/eg23/7g35/eg17/efffff7g17/6g46/eg47/eeg23/eg22/eg59/6g3",
  "5/eg29/eg47/7g71/7g102/eg34/eg23/eeg35/eg82/eg47/eg23/7g102/7g59/7g77/eg65/6g59/7g16/6",
  "eg46/7g162/eg22/7g29/eeg28/7g41/7g330/7g59/7g257/7g250/7g575/7g41/7g65/7g72/eg47/eg41/",
  "7g83/7g77/eg41/6g166/6g47/eg299/"]

/-- Packed bitset 20 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask20 : Nat := sunMask% [
  "fdg101/cg94/efffff7g65/7fffffeg12/eg23/7g35/eg17/cg23/6g46/eg47/efffff7g41/eg59/6g113/",
  "7g71/7g84/cg17/efffffdg28/eg24/eg35/eg82/eg29/7g41/7g102/7g59/6g59/eg17/eg65/6g22/77g3",
  "5/7g70/eg30/eg83/dg11/eg17/eg11/cg22/7g29/eeg23/effff7g41/7g42/dg221/dg41/dg23/5g59/7g",
  "83/dg173/7g89/dg160/7g42/7g22/77g47/7g113/dg346/7g41/7g65/7g42/dg29/eg47/cg41/7g77/dff",
  "fff7g77/eg41/6g166/eg47/eg210/eg88/"]

/-- Packed bitset 21 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask21 : Nat := sunMask% [
  "g103/6g11/7g17/7g16/7g47/efffff7g18/efffff7g17/6g22/7ffffff6g35/7g35/eg41/6g46/eg47/ee",
  "g23/eg22/eg17/eg143/eg11/7g71/7g47/7g54/eg34/eg24/eg35/effffeeg10/eg95/7g17/efffff7fff",
  "ff7g11/7g23/7g78/7g28/7g11/7fffff7g90/eg53/6g34/7g53/7eg40/eg173/7g11/eeg34/e6g23/efff",
  "f7g23/7fffff7g11/7g330/7g59/7g257/7g29/7g190/eg72/7g71/7g34/eg29/eeg382/7g11/7eg40/76g",
  "59/effff7ffffff6g65/eg47/eg46/6g77/7g17/eg60/eg41/6g53/6g112/eg47/eg180/7g29/eg65/6g22",
  "/"]

/-- Packed bitset 22 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask22 : Nat := sunMask% [
  "g54/efffff7g42/eg11/7g16/77g16/7g11/efffff7g29/efffff7g18/efffff7g40/7ffffff6g35/7g35/",
  "eg23/7g17/6g46/eg47/eeg23/eg22/eg59/6g65/eg41/efffff7g71/7g53/7g48/eg34/eg23/eeg35/eg1",
  "0/eg119/eg11/7g11/7g23/7g78/7g28/7g11/7fffff7g90/eg142/6eg46/6g216/7g70/eg366/eg281/7g",
  "166/eeg262/eeg70/eg311/7g12/eg40/77g17/eg46/7g72/eg47/eg124/77g16/eg12/7g47/eg41/6g53/",
  "6g112/eg137/7g120/7g88/"]

/-- Packed bitset 23 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask23 : Nat := sunMask% [
  "557f55519f1155ffd5111f1b555f559f1f11f33f335f1f11f99f9b155f111f1fb1bbbf99191f11g12/119f",
  "11ffffff111f11ffffffbbff339f9f9d551f11999f99ffffffcaaf88c88f89cfffcccccfeec88f88cecffc",
  "d99f99efefaaf88f88cccf88dfcfb9ea8f8ac8af98fccfccccffaac8aff9ffffffcccfccg13/88ffcc88f8",
  "9g13/47f64f66ff5f77ff7fcefeef56f64f57f75f57f75ff6f65f46f6cf4ff64fcefedfffffdfc6f7cffff",
  "66f4ef76f4fff7fffffff46f66g13/46f66f46f65f46f65fffffff8af88fa8fcdfcdfdcf88f8ef8ff88fff",
  "ffff99ff9ff8f88ff8f88fc8f88f88fa9fa9f98faffbafccfccfffffff88f89fffffff88f88fffffffaffa",
  "afaafbef89f99f8ff89ffffff1f3f9f444fcf465fd4c45fc6040f84c48f80153f914f0f80f41f848c8f894",
  "40fa1fe8f88050f94ffcfcd54ffef44cfc5ffffff040f84fffffffefff2040f84766fef040f81ffffff022",
  "f00464f45fffffff20f06220f01f22f129bbf996f2f22420ff0171f11020ff18aff888a8f9af64f4413df3",
  "b229f01ffffff020f01fffffffeff66133f35420f01020f41ffffff26ff2266fff3ffffff26ff2226ff23f",
  "fffff3fff336fff2ae6ff2227ff22aeffabafffaa26ff32fefffe26ff2237ff3fffffff26ff22fffffffef",
  "f7ef6ff2676ffa326ff2fffffff44fff645ff5764ffd644ff56f6ff7ef4ff5655ff574fff5644ffdf66ff7",
  "f55fff7ceffde44ff76ffffff54ff764fff57ffffff55ff5ffffffffefff644ff5646ff5744ff57fffffff",
  "53f11f54f45g13/54f4cf10f00ffffffff0ff0f10f40f50f20f10fa1ff8f89fffffff54f44fffffff58f01",
  "fffffff11f11g14/0f05f54f45ff1f11ffffff222f2g13/aaafaf232f2fa2ff2fbbbfbf6f2f2f222f2f262",
  "f2fa2afafafffaf226f3ff67f7ff2af2f22af2fffffff2a2fafffffffbbff6f222f2f622f2fa22f6ffffff",
  "f12af08400f05ccdfcc200f12800f00f00f01115f11cf8f89ffffff250f1f0fffa1cfcfcc000f90f66f444",
  "08ff2008f81ffffff088ff0g12/800f45400f09g12/00ff0f40ff1144ffc400ff0615ff1f91ff1f33fff34",
  "fff0044ff4495ff1300fff1ceffec02ff90f4ff4420ff2a00ff81ffffff05ff00ffffffbaff230fff0544f",
  "f45f1ff0fffffff5d7ff7593ff75d5ff73bfff3195ff39d1ff3191ff35ffff3391ff31d1ff799dffbbbbff",
  "b191ff3fdffff199fff99bffbg24/191ff759fff3g12/22ffa2444fc5445fc4020f82020fc0898f8f131fb",
  "14f2f8033bfb3f40ff0ffffff8aff88001f92f44fc400ffa2008f81ffffff004f80fffffffaffa2222fe64",
  "42f85222fa3g12/401f0144ffc404fff2f00f00800f98333f3b4f8f8f000f80ffffff200fa18a8f88100f1",
  "0ff4fc4008f2200ff0fffffff000f00ffffffbaff260f0f84446fc5080f21ffffff802f20d13f11c45fc48",
  "08f42808f00880ff0b31f31cf0f00c44fc59f0f40ffffffaaafaa880f1ff54f4480cf2g15/1ff1ffffffba",
  "ffaaf01f44c00f01f8ff89ffffff113f11c10f01ccffc4008f02000f01901f08591f114fff00f00f021d1f",
  "1100ffa18f8f88110f12f44f4600cf22808f01ffffff100f04ffffffbfff22010f04488f0100ff05ffffff",
  "113f15513f15557fd5113f37557f55f13f95133f355f3f95117f15153f15ddfffdbfbf9f113f15f77f7755",
  "fff7g12/19fff5ffffffbbfff7ffffff517f15157f15ffffff002f02400ffbfc5fc6008ff2202f0a800f02",
  "511f336f4f02000ff2f73f22000fa38a8f8e465f56f77f77ffffff009f13ffffff041f02ffffffbaff2240",
  "0f06540f13000f03ffffff88fff844ff4544ffc498ff8b32ff2290ff0011ff99cfff0f80ff10ffffff01ff",
  "a18aff9f00ff30ffffff88ff2244fff5g19/aff2222ff2644ffc540ff01ffffffc8fffad8ffc9ccffcc88f",
  "f8a88ff8889ff88bbffbbefffaac8ff88ffffff88ffaf8fff8f88ff98ffffffb8ffaa88ff89ffffff8cffc",
  "8ffffffbfffaa88ff8cc8ff89aaffabg150/113f13591f11555fd515ff13111f11999fff153ff95f1f1111",
  "1f51355f115f5fff9bbfbf333f33f55f57119f3f139f11ffffff111f31ffffffbbff33131f15593f51g12/",
  "102f0144ff4554dfd4222f22000f00800f00113f114f4f40400f20153f1f000fa1aa8f88080f18ffffff04",
  "ff2f108f01ffffff001f00ffffffbfffa2020f04640f01810f0fffffff046f02c4ef83447fc6046f02177f",
  "13846f13177f13cf6f4644ef02fc6f12246fa3aeefaa146f32f5ff5f0fff2f8cef03fffffff66f02ffffff",
  "feff66f66f66446f47056f43ffffff193f13490f014d5fc45d5f5f290f00891f0fffffff4f0f00f92f000d",
  "0f00898fa98b8f880d4f10fd4f44098f22098f11ffffff2f2f32ffffffbbff326b2f26f90f0d090f21ffff",
  "ff02ffcf404fcfffffff000fcf111fdfd11fdf1f3fdf6f6feff18fcf666fef00ffef8a8fcff01fdff64fcf",
  "00ffef22afffffffff080fcfffffffbaffef002fcf400fcfcccfcffffffff8af88f88f89fcdfdcfffffff8",
  "8f88f88f88fb9ff9ff8f89faafc8fcff88f8afa9fbbfbbf88f98fccfecfccfeefaefaffffffff88f88ffff",
  "fffaffaeff8f8cf88ff9f88f8fffffff51ffb1551f957f5fd5115ff3f13f11f11f15155f115f1f15f11f11",
  "1f1f19119fbf9b9f9f911f11f77f77119f33399f11ffffff151f11ffffffbbff33111ff5511f15111f91ff",
  "fffff47f44f01f41f45fc5f44ff6f1ff11fffffffd9f99ff0f0ff04f00fc0f00f08fa1fb8f8cf8ff92f44f",
  "4ff2af2ff2af2g20/aff22f10f04fcafa9f98f89ffffff"]

/-- Packed bitset 24 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask24 : Nat := sunMask% [
  "557f55511f1155ffd5111f13555f559f1f11f33f335f1f11f99f99151f111f1fb19b9f99111f11g12/119f",
  "11ffffff111f11ffffffbbff339f9f9d511f11999f99ffffffc8af88c88f89cfdfcccccfcec88f88cccffc",
  "d99f99efafaaf88f88cc8f88cf8fa9ca8f88c88f98fccfccc8ffaac88ff9ffffffcccfccg13/88ffcc88f8",
  "9g13/46f64f46ff5f77ff7fcefeef46f64f57f75f57f75ff6f64f46f64f4ff64fcefedfffffdf46f74ffff",
  "64f4ef66f4eff5fffffff46f64g13/46f64f46f65f46f65fffffff8af88f88f89fcdfccf88f8af8ff88fff",
  "ffff99ff9ff8f88ff8f88fc8f88f88fa9fa8f88faffbafccfccfffffff88f89fffffff88f88fffffffaffa",
  "afaafaef88f89f8ff89ffffff1f3f9f444fcf445fc4444fc6040f80840f80151f914f0f80f40f808c8f880",
  "40fa1fe8f88040f90ffcfcc44ffef44cfc5ffffff040f80ffffffbefff2040f84666fe7040f81ffffff022",
  "f00464f45fffffff20f02020f00f20f009b9f996f2f22020ff0171f11020ff18aff888a8f98f64f44139f3",
  "3028f01ffffff020f00fffffffeff66131f15420f01020f01ffffff26ff2266fff3ffffff26ff2226ff22f",
  "fffff37ff336fff2226ff2226ff22aeffabaeffaa26ff32feffee26ff2237ff3fffffff26ff22fffffffef",
  "f66f6ff2666ff2326ff2fffffff44fff644ff5744ffd644ff56f6ff76f4ff5655ff574fff5644ff5f66ff7",
  "f55fff7ceffde44ff56ffffff44ff764fff57ffffff55ff5ffffffffeff7644ff5644ff5744ff57fffffff",
  "13f11f54f45g13/54f44f10f00ffffffff0ff0f10f00f50f00f10fa1fb8f88fffffff54f44fffffff18f01",
  "fffffff11f11g14/0f04f54f45ff1f11ffffff222f2g13/aaafaf222f2fa2ff2fbbbfbf6f2f2f222f2f262",
  "f2f222fafafffaf222f3ff66f6ff2af2f22af2fffffff222f2fffffffbaff2f222f2f622f2f222f2ffffff",
  "f002f00400f01ccdfcc000f02000f00f00f00111f11cf8f88ffffff040f0f0fffa1cecfcc000f10f44f440",
  "08ff2008f01ffffff000ff0g12/000f04400f01g12/00ff0f40ff0144ffc400ff0211ff1f91ff1f33fff34",
  "fff0044ff4415ff1100fff1ceffcc00ff10f4ff4400ff2200ff01ffffff00ff00ffffffbaff220fff0444f",
  "f45f0ff0fffffff5d7ff7591ff35d5ff73bfff3191ff3991ff3191ff35ffff3191ff31d1ff3999ffbbbbff",
  "b191ff3fdfff7199fff999ffbg24/191ff759fff3g12/22ffa2444fc5445fc4000f82000f80888f8f111f9",
  "14f0f80333fb3f40ff0ffffff8aff88000f90f44fc400ffa2008f81ffffff000f80ffffffbaffa2222fa64",
  "00f81222fa3g12/400f0144ffc400fff2f00f00800f00333f334f0f0f000f00ffffff000fa18a8f88000f1",
  "0ff4f44008f2200ff0fffffff000f00ffffffbaff220f0f04444f45000f01ffffff802f00d11f11c45fc48",
  "00f02800f00800ff0911f11cf0f00c44f448f0f00ffffffaaafaa800f1ff44f44808f2g15/1ff1ffffffba",
  "ffaaf00f04c00f01f8ff89ffffff113f11400f0144ffc4000f02000f00800f00111f114fff00f00f00151f",
  "1100ffa18f8f88000f10f44f44008f22008f01ffffff000f00ffffffbfff22000f04400f0100ff01ffffff",
  "113f15513f15557fd5113f17557f55f13f15113f155f3f15113f15153f15ddfffd9bbf9d113f15f77f7755",
  "ff77g12/11fff5ffffffbbfff7ffffff513f15113f15ffffff002f02400ff3f45fc6000ff2000f02800f02",
  "111f134f0f02000ff2f62f22000fa38a8f8a444f56f77f77ffffff008f03ffffff000f02ffffffbaff2200",
  "0f06400f03000f03ffffff88fff844ff4544ffc488ff8a22ff2280ff0011ff114fff0f00ff00ffffff00ff",
  "a18aff8f00ff10ffffff00ff2244fff5g18/baff2222ff2644ff4500ff01ffffff88fff8c8ff89ccffcc88",
  "ff8a88ff8888ff88bbffbbefffaa88ff88ffffff88ffaf8fff8f88ff98ffffff88ffaa88ff89ffffff88ff",
  "88ffffffbfffaa88ff8cc8ff89aaffabg150/113f11511f11555fd511ff13111f11911fff111ff15f1f111",
  "11f11151f111f1fbf9b9f99333f33f55f55119f3f119f11ffffff111f11ffffffbbff33111f15511f11g12",
  "/002f0044ff45445fc4222f22000f00800f00111f114f0f00000f00151f1f000fa18a8f88000f10ffffff0",
  "0ff2f008f01ffffff000f00ffffffbfff22000f04400f01000f0fffffff046f02446f03447fc6046f02157",
  "f13846f02157f134f6f46046f02f46f02046fa3aeefaa046f12f57f570fef2f04ef03fffffff46f02fffff",
  "ffeff66f66f66446f47046f03ffffff193f11490f014d5fc45d5f57090f00890f0fffffff4f0f00f90f000",
  "d0f00898fa98b8f88090f10fd4f44098f22098f01ffffff2b2f22ffffffbbff222b2f26f90f01090f01fff",
  "fff00ffcf400fcfffffff000fcf111fdf911fdf1f1fdf6f2feff00fcf666fef00ffef8a8fcff00fdff44fc",
  "f00ffef22afefffffff000fcfffffffbaffef000fcf400fcfcccfcffffffff8af88f88f89fcdfccfffffff",
  "88f88f88f88f99ff9ff8f88f88f88fcff88f88fa9fbbfbbf88f98fccfccfccfeefaafabfffffff88f88fff",
  "ffffaffaaff8f8cf88ff9f88f8fffffff11ff11511f115f5fd5111ff3f11f11f11f11111f115f1f11f11f1",
  "11f1f11111fbf9b9f9f111f11f77f77119f33119f11ffffff111f11ffffffbbff33111ff5511f11111f11f",
  "ffffff46f44f00f01f45fc4f44ff6f1ff11fffffff99f99ff0f0ff00f00f40f00f00fa1fa8f88f0ff10f44",
  "f4ff2af2ff2af2g20/aff22f00f04f88f89f88f89ffffff"]

/-- Packed bitset 25 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask25 : Nat := sunMask% [
  "557f55519f1155ffd5111f1b555f559f1f11f33f335f1f11f99f9b155f111f1fb1bbbf99191f11g12/119f",
  "11ffffff111f11ffffffbbff339f9f9d551f11999f99ffffffcaaf88c88f89cfffcccccfeec88f88cecffc",
  "d99f99efefaaf88f88cccf88dfcfb9ea8f8ac8af98fccfccccffaac8aff9ffffffcccfccg13/88ffcc88f8",
  "9g13/47f64f66ff5f77ff7fcefeef56f64f57f75f57f75ff6f65f46f6cf4ff64fcefedfffffdfc6f7cffff",
  "66f4ef76f4fff7fffffff46f66g13/46f66f46f65f46f65fffffff8af88fa8fcdfcdfdcf88f8ef8ff88fff",
  "ffff99ff9ff8f88ff8f88fc8f88f88fa9fa9f98faffbafccfccfffffff88f89fffffff88f88fffffffaffa",
  "afaafbef89f99f8ff89ffffff1f3f9f444fcf465fd4445fc6040f84c48f80153f914f0f80f41f848c8f894",
  "40fa1fe8f88050f94ffcfcd54ffef44cfc5ffffff040f84fffffffefff2040f84766fef040f81ffffff022",
  "f00464f45fffffff20f06220f01f22f129bbf996f2f22420ff0171f11020ff18aff888a8f9af64f4413df3",
  "b229f01ffffff020f01fffffffeff66133f35420f01020f41ffffff26ff2266fff3ffffff26ff2226ff23f",
  "fffff3fff336fff2a66ff2227ff22aeffabafffaa26ff32fefffe26ff2237ff3fffffff26ff22fffffffef",
  "f7ef6ff2676ffa326ff2fffffff44fff645ff5764ffd644ff56f6ff7ef4ff5655ff574fff5644ffdf66ff7",
  "f55fff7ceffde44ff76ffffff54ff764fff57ffffff55ff5ffffffffefff644ff5646ff5744ff57fffffff",
  "53f11f54f45g13/54f4cf10f00ffffffff0ff0f10f40f50f20f10fa1ff8f89fffffff54f44fffffff58f01",
  "fffffff11f11g14/0f05f54f45ff1f11ffffff222f2g13/aaafaf232f2fa2ff2fbbbfbf6f2f2f222f2f262",
  "f2f22afafafffaf226f3ff67f7ff2af2f22af2fffffff2a2fafffffffbbff6f222f2f622f2fa22f6ffffff",
  "f12af08400f05ccdfcc200f12000f00f00f01115f11cf8f89ffffff250f1f0fffa1cfcfcc000f90f66f444",
  "08ff2008f81ffffff088ff0g12/800f45400f09g12/00ff0f40ff1144ffc400ff0615ff1f91ff1f33fff34",
  "fff0044ff4415ff1300fff1ceffec02ff90f4ff4420ff2a00ff81ffffff05ff00ffffffbaff230fff0544f",
  "f45f1ff0fffffff5d7ff7593ff75d5ff73bfff3195ff39d1ff3191ff35ffff3391ff31d1ff799dffbbbbff",
  "b191ff3fdffff199fff99bffbg24/191ff759fff3g12/22ffa2444fc5445fc4020f82020fc0898f8f131fb",
  "14f2f8033bfb3f40ff0ffffff8aff88001f92f44fc400ffa2008f81ffffff004f80fffffffaffa2222fe64",
  "42f85222fa3g12/401f0144ffc404fff2f00f00800f98333f3b4f8f8f000f80ffffff200fa18a8f88100f1",
  "0ff4fc4008f2200ff0fffffff000f00ffffffbaff260f0f84446fc5080f21ffffff802f20d13f11c45fc48",
  "08f42808f00880ff0b31f31cf0f00c44fc59f0f40ffffffaaafaa880f1ff54f4480cf2g15/1ff1ffffffba",
  "ffaaf01f44c00f01f8ff89ffffff113f11410f014cffc4008f02000f01901f08591f114fff00f00f021d1f",
  "1100ffa18f8f88110f12f44f4600cf22808f01ffffff100f04ffffffbfff22010f04488f0100ff05ffffff",
  "113f15513f15557fd5113f37557f55f13f95133f355f3f95117f15153f15ddfffdbfbf9f113f15f77f7755",
  "fff7g12/19fff5ffffffbbfff7ffffff517f15157f15ffffff002f02400ffbfc5fc6008ff2202f0a800f02",
  "511f336f4f02000ff2f73f22000fa38a8f8e465f56f77f77ffffff009f13ffffff041f02ffffffbaff2240",
  "0f06540f13000f03ffffff88fff844ff4544ffc498ff8b32ff2290ff0011ff994fff0f00ff10ffffff01ff",
  "a18aff9f00ff30ffffff88ff2244fff5g19/aff2222ff2644ffc540ff01ffffffc8fffad8ffc9ccffcc88f",
  "f8a88ff8889ff88bbffbbefffaac8ff88ffffff88ffaf8fff8f88ff98ffffffb8ffaa88ff89ffffff8cffc",
  "8ffffffbfffaa88ff8cc8ff89aaffabg150/113f13591f11555fd515ff13111f11999fff153ff95f1f1111",
  "1f51355f115f5fff9bbfbf333f33f55f57119f3f139f11ffffff111f31ffffffbbff33131f15593f51g12/",
  "102f0144ff4554dfd4222f22000f00800f00113f114f4f40400f20153f1f000fa1aa8f88080f18ffffff04",
  "ff2f108f01ffffff001f00ffffffbfffa2020f04640f01810f0fffffff046f0244ef83447fc6046f02177f",
  "13846f13177f134f6f4644ef02fc6f12246fa3aeefaa146f32f5ff5f0fff2f8cef03fffffff66f02ffffff",
  "feff66f66f66446f47056f43ffffff193f13490f014d5fc45d5f5f290f00891f0fffffff4f0f00f92f000d",
  "0f00898fa98b8f880d4f10fd4f44098f22098f11ffffff2f2f32ffffffbbff326b2f26f90f0d090f21ffff",
  "ff02ffcf404fcfffffff000fcf111fdfd11fdf1f3fdf6f6feff18fcf666fef00ffef8a8fcff01fdff64fcf",
  "00ffef22afffffffff080fcfffffffbaffef002fcf400fcfcccfcffffffff8af88f88f89fcdfdcfffffff8",
  "8f88f88f88fb9ff9ff8f89faafc8fcff88f8afa9fbbfbbf88f98fccfecfccfeefaefaffffffff88f88ffff",
  "fffaffaeff8f8cf88ff9f88f8fffffff51ffb1551f957f5fd5115ff3f13f11f11f15155f115f1f15f11f11",
  "1f1f19119fbf9b9f9f111f11f77f77119f33399f11ffffff151f11ffffffbbff33111ff5511f15111f91ff",
  "fffff47f44f01f41f45fc5f44ff6f1ff11fffffffd9f99ff0f0ff04f00fc0f00f08fa1fb8f8cf8ff92f44f",
  "4ff2af2ff2af2g20/aff22f10f04fcafa9f98f89ffffff"]

/-- Packed bitset 26 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask26 : Nat := sunMask% [
  "ffff7fffff73g35/3fffffbffff77g34/57g10/d7g11/bffffdfffff53ffffdg155/6g17/eeg23/5ffffee",
  "ffff75ffffedg17/eg11/7g10/6g17/76ffff77ffffedg160/efffffdg17/bg17/efffffcfffffeg17/dg2",
  "3/9g17/dg11/cfffffffefffefffff67g10/66g18/7ffff2fffffe7fffd5dg21/ddffffbbffffcfffffff5",
  "fff41g10/ee5ffff55fff57g12/eg10/3ffffff6fff66g18/6ffffaefff2a6fff66ffffabg17/effffff7f",
  "ff3g11/2g12/efffff6fffff37g11/6g10/7efffdg17/7fffffffcffffe6g11/7ffff7g18/7fff7f4fff57",
  "ffffff7fff7g12/e6fff76g28/77g47/dfffff5g29/7g28/5fffff57ffffd5ffffff6fffag13/efffaffff",
  "fffefff3g19/efffeg23/7fffff3fffff3fffffff7g15/efefffffffff7g13/7fff2fffff6fefffefffff3",
  "ag10/bbg11/9ffffff6fff5g23/dcfffffbdfff9fffffffcffff8g12/cfff5ddfffdg29/dfffffeg29/eff",
  "fffdg23/dg11/8g11/ag11/ag17/dfffffff7g10/75ffff77ffff3g11/bffffff5ffffb7ffffbfffff7dff",
  "ffbg29/bg29/7fffff3g12/efffeg11/d5g12/eg11/effff1fffffbg48/efffc8g10/eafffff6ffffd7fff",
  "ff7g150/efff2fffff3beffff6efff6eg24/efffffffff66g22/7effff7g35/76ffff7fffffeg11/bfffff",
  "bbg22/bbg11/bffffbbg10/bbg40/bg24/bg29/7ffff77g34/55fffffdg23/7g46/dfffffff6fff6g11/cg",
  "25/6fffffeg11/5g21/7fffffff4g11/cfffcg11/ef4fff5f7fffffcfffefffffffefffffffffef4ffff5g",
  "16/3affffffdfffffefff3fffffffdffff1g23/3g28/eeg12/cffffdffffffeg11/efffeg13/efffbfffff",
  "ffefffffefffag49/eg15/afeg311/7fff2fffff67dffffe7fff22g10/bbffffffcffffa6fff2affffff7f",
  "ffe7g18/7fff3fffffabffffff4fff26g10/abefff767fff73cfffefffffff7fff2fffffaf5fffcf7fff2g",
  "19/dg15/df7fffbg17/5f7fff3fdg15/0g17/7g19/7fff3fffffff5ffff5ffff7g19/dffff8ffff6effff6",
  "6fffff9g16/dcg10/37g22/bffffffeffffff5fffe5g16/efffffff7fffeg19/7g11/7fffefdfffeg17/df",
  "ffffff7g27/ef5fffdfffffffdfffcg17/bffffffdg16/bag11/9ffffeafffffcffffeg18/dg22/c8g10/a",
  "effffdcg10/cg17/bf7fffdg17/3fffffff7fffffffffbbffff5f7g23/7ffffbffff1bffffff7ffffbg22/",
  "dfffffdg17/ebffffc5g35/effffceffffag17/dfffffbfffffag29/d4g10/cdffffff"]

/-- Packed bitset 27 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask27 : Nat := sunMask% [
  "g292/7g125/7g301/eg53/7fffffdg27/bg31/7g45/7g29/bfffff7fffffbg79/eg11/eg35/6g35/7fff7f",
  "4fff7g25/eg153/7g17/bg17/bg59/7g11/7g35/7g25/efffffffffbg31/eg35/dg29/cg179/dg47/dg83/",
  "eg101/eg495/7g35/7g89/7g43/eg33/7fffffff6g29/6g35/eg35/efffbg79/cg11/eg11/eg39/bg49/eg",
  "347/7fff3g25/efffbfffffff7g27/3g13/eg15/bg13/cg15/bfffffffdfffffffffbg67/dg57/bg17/7g3",
  "5/7g35/7g23/bg43/7g35/7g65/5g11/dg129/bg37/7g39/bfffff7g35/7g113/bg23/bg55/"]

/-- Packed bitset 28 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask28 : Nat := sunMask% [
  "g346/7g245/dg35/efffffcg107/77g18/7ffff6ffffff7fffd5dg22/dg23/bg12/5ffffdg29/bg10/67g2",
  "3/effffebffff6efffffbg17/eg41/efffff3g28/dg71/7fffffdg30/eg77/dfffff5g71/5g10/eg17/eg3",
  "5/eg59/eg29/eg11/effffffbg23/dg35/cfffffbdfffdg12/8g12/dffffdg34/dg41/dg35/cg23/eg37/5",
  "ffff77g23/5fffff7ffffbfffff7dffffbg65/3g29/7g29/7fffffbg53/8g10/effffffefffff7fffff7g4",
  "60/77g34/57g84/7fffeg11/cg73/dg27/ef5g40/dg24/dg17/dffffdg71/dg22/eg35/eg65/eg313/7g17",
  "/7fff7g61/7fff7g55/7fffefffffff5fffcf7fff6g19/dg17/7g23/7fff7fdg65/5ffff7ffff7g19/dfff",
  "fcg10/77fffff9g59/effffff5g29/7g23/7g11/7g65/5g11/dg197/7g10/bffff7f7g23/7g76/7g107/cg",
  "11/dffffff"]

/-- Packed bitset 29 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask29 : Nat := sunMask% [
  "g11/3g35/7fffffbffff77g34/d7g11/7g11/bg10/7bg160/eg17/eeg23/5g17/dg17/eg11/7g10/7g23/7",
  "7fffffdg160/eg47/cg23/dg61/efffefffff67g10/66g18/7ffff6ffffff7fffd5dg33/cfffffff5fff61",
  "g10/ee5ffffd5fff77g12/eg10/3ffffff6fff66g23/efffffb6fff66fffffbg17/effffff7g15/6g12/ef",
  "ffffefffff3g23/7g22/7g53/7fffffd7g23/eg34/77g47/dfffff5g71/5ffffffefffeg17/efffffffeff",
  "f7g19/efffeg43/7g15/eg11/7g17/efffff6g11/7ag23/dffffff6fff7g23/dcfffffbdfffdfffffffcff",
  "ff8g17/dg40/eg35/dg23/dg11/cg23/eg36/75ffff77g23/5fffff7g10/7dffffbg65/3g29/5g29/7ffff",
  "fbg53/8g11/bfffffefffff7fffff7g496/5g85/efffeg55/dg21/7fffffff6g11/cfffeg11/eg13/cg11/",
  "eg11/effffdg17/effffffdg76/eg17/dffffffeg11/eg17/eg11/eg59/eg15/efeg321/7fdfffff7fff7g",
  "25/7fff7g35/7g13/4fff7g41/efffffef5fffffffff6g19/dg17/7g21/5fffffffdg15/6g49/5ffff7fff",
  "f7g19/dffffcffff7fffff77fffff9g29/7g29/effffff5g21/efffffff7fffeg19/7g11/7fffeg23/dfff",
  "ffff7g29/5g11/dg46/eg11/dfffffbfffffcg46/e9g10/eefffffcg52/7fffffff7g10/bffff5f7g33/df",
  "ffffff7ffffbg47/bfffff7g107/cg18/"]

/-- Packed bitset 30 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask30 : Nat := sunMask% [
  "g11/bg41/bfffff7g34/57g10/d7g22/53g262/7g17/77ffff77fffffdg208/dg23/dg41/dg19/eg22/7g3",
  "0/7fffd5g22/ddfffffbg12/dfff55g12/7ffff77fff57g12/eg10/bffffff6fff77g28/7b6fff77fffffb",
  "g59/7fffff3g12/eg11/eg71/7fff7f4fff5g108/dfffff7g58/dfffff57fffff5g100/7g35/7g35/7bg30",
  "/6fff7g23/ddffffffdfffdg25/cfffdddfffdg95/dg11/dg61/5ffff77g29/7g10/7fffffbg59/7fffff3",
  "g12/eg52/bg48/efffdg23/dg157/eg10/beffff7ffff7g36/7g250/7g35/5dg84/eg89/6g11/efffdg17/",
  "5g19/eg11/4ffff5g34/7g12/7g23/7g42/cffffdffffffeg11/eg89/eg347/7fff73g29/bg11/7g22/7g1",
  "3/cfff7g17/7ffffffbcg23/dg69/dfffffffdg70/7ffff7g35/77fffffbg28/77g41/5g24/7g35/7g65/5",
  "g11/dg117/dg17/dg77/5g35/5g35/dg24/bfffff5g107/5g18/"]

/-- Packed bitset 31 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask31 : Nat := sunMask% [
  "ffff7ffffff3g10/7bffffffff7f77ffffffff7ff7ffdfdbffff77ffdffbffffffff7f57g16/dfffffffff",
  "5ff7g11/bffdfffffdf7bffdfdg159/7ff7g20/7ff7ffffffff7ff5g10/75fffffdfffffdff7f7ffffff7g",
  "22/77g14/7ffffffff7fffffdg164/5fdg27/5ffeff5fdfffffdg15/dfdfffdg23/5g17/5g25/afff7f67g",
  "10/26ffffffff7f76ffffff7f7ff6ff5fff3fff951f5ff1fffff9dfdfdfff7ff7ffffffbfff8fffffff3f5",
  "f21g10/ef5f7fff5fdf37ff5f55ffffffbg10/3ffffff7fff66g23/effffeb3fff26bffffbffffff7ffff7",
  "fffffeffff77bfffbfffffffbfff2ag11/eg10/a3g28/dg17/76g11/7g40/77ffffdg53/7fffff6g24/7g2",
  "2/ecfffff5fffffdg64/55ffffff3fffag17/ag11/7fffffff7f7fff7f7f7f3fff2g15/7f7fff7ffffffff",
  "fbfffafffffff3f7feg11/efffffff7fff6g17/6fff7f6fdfdfcf7f7f7effffffff7fffffffffdfdffdfff",
  "fff7fff5g12/e5f5fddff7ffc5fffffdfffcfffffff7ffffcg14/5fffdfdfeg17/eg11/dfffffag29/cfff",
  "ff9g17/dg11/bfffff8g11/bg11/eg11/eg13/7f7fffff7ff77fffff3ffff3g18/7fffff3f5ffbffffffbf",
  "fffbfffffb7f5ff7ffffff7g10/bg26/5ffffffff3g20/7ff7ff5fffff7g23/7ff7fffffbfffff4g11/8ff",
  "7ff7ff7ffffffffbg17/0g11/bff7ffffffff7ff7ff7g458/7f77ffffffff7ff7g11/7ff7f1fffff17g14/",
  "7f5g30/7g26/7fdfffffff7f7f6g11/cg25/7fffffff5fffffffff5f5fffffdfff5f5f5fff7fffffffffdg",
  "11/7f5f6g11/ef5f5fffdfffffff5fffffffffbg34/effffffdfffff9fff9fffffff9ffffdg11/dffffffd",
  "fffffdffffdg30/dfffefffffddg438/7f7f7fffff7fdfffff7f7f3fffffffff7f7fffffff7f5fff5f7f3f",
  "ffffffff5g21/1fff3g13/3g11/bfffbfff7fffffdfbfff5f7fffffff3fff2fffffab5fffcf7f7f2g19/df",
  "7ff65fff4ffffff67f7ff7fffffa5f7f7fffffff1fff3f9ffffbffffffff7f6eg11/eff7fff5fff677f7f7",
  "7g18/5fffff7fff7g19/dffffcffffff5fff75fffffdfffffddfffdg55/7fff7g25/7f7g21/7f7fffffdff",
  "f7g19/5fffffdfff5fffffbg23/bfffff5f7fffffdfffffdg13/afffffffffdg20/effffffffdffdffffeb",
  "ffff8cg11/bg11/cg20/dfe9g10/aeffdg13/dg15/7fb7g22/77ffffff7f7ff7ffff1b3fff1f3g15/57ff7",
  "ff7fffff3ffff9bffffff3f7ff3g14/7fff7fff37ffffdg15/7ff7g32/5ffffffffbffffffffdffffffffc",
  "ffffffff5g41/7g14/dffffff"]

/-- Packed bitset 32 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask32 : Nat := sunMask% [
  "g11/3g35/7fffffbffff77g34/dg24/bg11/bffffdg209/7g245/dg41/dg95/77g30/7ffff6ffffff7fffd",
  "5g34/dfffffffbffffbg12/5g34/3g35/effffeb7fff66fffffbg17/efffff7g41/3g28/dg17/7g53/7fff",
  "ffdg59/6g47/ecfffff5g70/55ffffffbfffeg29/7g13/7g45/efffffffbg15/eg29/efffffefffffeg41/",
  "dg24/cffffffdfffdg12/cg130/eg23/eg36/77g29/7fffff3ffffbg11/bg65/3g59/7fffffbg53/8g11/b",
  "g11/7fffff7g490/7fffff57g76/dfffffff7fffeg11/cg73/dg15/eg11/ef5g23/bg34/effffffdg22/dg",
  "71/dg438/7fffffffff7fdg21/7g49/3fff7g13/bg11/bg21/7fffffff3fffefffffef5fffcg25/dg41/3f",
  "ff7fdg65/5g29/dffffeg10/77fffffdg66/7fff7g49/7g11/7g59/bfffff5g209/7g10/b7g34/bg191/df",
  "fffff"]

/-- Packed bitset 33 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask33 : Nat := sunMask% [
  "g11/3g20/7f77g22/77ffdffbffffffff7ff7g26/dg14/bffdg209/7g13/7g15/7f7g225/7fdg27/5fffff",
  "7fffffffdg15/dfdg27/dg17/5g25/bfffff77g22/76ffffff7g11/7fffd7fffff1fffffddg21/9fffffff",
  "bfffbbg12/5fffffdffff7g23/3g42/7fffe6fffffbg17/efffff7g16/aag11/eg11/3g28/dg71/77ffffd",
  "g53/7fffff6g24/7g29/5g70/77ffffffbfffag29/7fffffff7fffff7f7f7fffff7g15/7f7fff7g13/ag11",
  "/eg11/eg29/efffffefffffcg25/dg15/dg12/eg11/edfffffffffcg12/cg40/eg83/bfffffag23/eg27/7",
  "ffffffff7g38/7g14/bffffffff7g20/bg26/7ffffffff3g23/7ff7g29/7g26/8ff7ff7ff7ffffffffbg29",
  "/bff7g14/7g470/7ff7g14/7f7fffff57g76/dfffffff7f7f6g11/eg45/7fffffffff7f7f7fff7g25/eg11",
  "/ef7f7g21/bg34/effffffdg22/dg11/dg17/dg480/7f7f7fffff7g21/7f7fffffffff5g17/5g39/bg11/b",
  "fffbfff7g13/7fffffff3fff2fffffag31/dg19/7fffffffff5f7fffffffffbg37/7fffffffff7fff7g49/",
  "dg11/5fff77fffffdfffffddfffdg55/7fff7g49/7f7fffffffff7g19/5fffffffff5g29/bfffff7f7ffff",
  "fdg213/7g25/7g107/5g17/dg17/7g41/7g21/"]

/-- Packed bitset 34 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask34 : Nat := sunMask% [
  "g11/bg53/bg53/bg665/9fffffddg34/bg18/dg17/bg53/3g35/bg142/7g119/5fffffdg65/7ffffffbg41",
  "/7fffff7fffffbg35/bg65/dg41/7g16/e5ffffdfffffeffffffdg11/7ffffcg335/7g47/6g11/8g17/bg2",
  "9/bg17/7g497/7g84/7g41/7g29/7g29/7g17/7g23/bg34/effffffdg22/dg11/dg12/dffffdg30/dg449/",
  "7g11/dg89/7g11/bg29/3g10/b5g29/dfffff5g10/efffff7fffffa7g17/9ffffbg23/effffffdg59/dg11",
  "/5ffff7fffffdfffffddg59/7g53/7g11/7g65/7g82/eg11/bg11/cg23/9g11/eg35/7g65/7g11/7g65/7g",
  "59/cg72/"]

/-- Packed bitset 35 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask35 : Nat := sunMask% [
  "g11/3g35/7fffffbffff77g34/dg12/7g11/bg10/7fffffdg209/7g47/7g335/77g30/7ffff6ffffff7fff",
  "d5fffff1fffffdg30/3fff73g12/5fffff5fff7g13/bg10/3g35/efffffb7fffe6fffffbg17/efffff7g16",
  "/eg12/eg40/dg17/7g53/7fffffdg59/7g54/5fffffdg64/57ffffff3fffeg29/7fffffff7fffff7ffffff",
  "fffeg35/efffffffbfffeg11/efffffff7fff7g17/efffff6fffffeg30/dffffff7fff5g12/eg11/efffff",
  "fdfffdfffffff7ffffcg191/77g29/7fffff7g16/bg89/7g35/7fffffbg17/8g17/bg17/8g11/bg17/7g49",
  "0/7fffff57g76/dfffffff7fffeg97/7fff6g11/ef7g23/bg34/effffffdg22/dg60/dg449/7fffffffff7",
  "fdg21/7g67/3g11/bg21/7fffffff3fffefffffeb5fffcg25/dffff6g11/efffff7fffffag18/dg15/6eg1",
  "1/eg36/5g29/dffffcg10/77fffffdfffffdg60/7fff7g49/7g11/7g59/bfffff5g76/bffffecg11/bg34/",
  "e9g10/eeg16/dg41/7g18/bffff5g35/dg12/bg89/bg17/dg72/"]

/-- Packed bitset 36 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask36 : Nat := sunMask% [
  "g12/ddg16/bfbg16/dbffbbfffff9fdffbffbffffdg17/bfffbffffffd9dfffffffffbffffbdfdffffffff",
  "fbdfffbg163/77ff7g13/7g12/7ff5fffffff4fff4fcfffdfffffdfe7g10/7fff7f5fff7fffffff4fff6g1",
  "3/4g15/7g163/eg30/7ffff7ffffffbg46/67g10/eg11/7g21/eg36/7f7ff65fffffdfdffd5e5ff5defffc",
  "dedfffff7ff6ffffff7ffff5ffffff5ffff5fffffffefff67f7fff7ffffffefff7ffffff7g41/7ffffff7f",
  "fff37ffffbfffffbg23/37g11/7g17/7fffff7ffffbg16/eg11/7g13/6fffeg11/7g19/efffff6g15/7fff",
  "ff7g25/6fffff7fffffeg41/3g17/7fffff7fff7f9fff5fffffdg19/5g11/1g33/7g37/2g18/3ffffebfff",
  "f2g11/efffff67g10/3g12/7g10/bg11/7fffff6g10/3fbffefffffffcdffcg13/3bfffffffffdfdffdfff",
  "fff373fff1ffff5dfdffc555ff4f67ffef3fff750bfffffffff58fff4g13/41fff7g161/7f7fffffffff5f",
  "5g27/5fffff7f5fff1f1fff9fdfffbfbg21/9fbg29/1fff7g22/effffffff5ff4g13/bg17/7bff3f41ff4f",
  "ffffffafff8fffffff67ffffbfff3f4bff1fffffff05ff8g11/3fe3ffff7fffffefff7g150/bg11/dffffc",
  "g12/bffffag12/dffffd9ffffcffffffbffffag11/cg30/bffffag181/dfffdg13/7bfffffffffdffff515",
  "7ff51ffff5ddfffdbfbfff757ff5fffffff7fff7g12/5dfff5g24/b5g10/3f3g39/7f7fffff3fffff3fff3",
  "37fffbbbfff777ffff77fffffffff33bfffffffff777fffffffffbfffff7f3fff77bg15/bffffefffffff6",
  "fff7g12/b6fffeffffffdfffffd7fff7ffffff37ffffbefffff7fff6g12/57g27/6ffffff77fffffeg15/b",
  "fffffffdg16/bbg16/ddfff9ffffffd9ffff9ffffffdg15/bb9fff9fffffffdfff9ffffffbffffbdg311/7",
  "f7fffffffff5cg17/2bfffffffff7f5fff5f3g21/5c5g16/8g10/54g10/bfffff763ffff7fffff5g10/3ff",
  "ffaffffff56fffeg13/6fffbffffffdf7ff657fff7fffffe7f7ff7befffa767ff6g12/9efff3fffffff77f",
  "f3fffffffefff6ff7fff77g16/7g11/5ffff6g24/dffffcfffff55ffff5fffffdfffffcdffffeg12/7g28/",
  "67g11/7g53/7f7ffff5bfff777g16/5fffff75ffffbg16/59g11/bffff55ffffffbg20/bfffffffcdg29/d",
  "ffffffff9fdfffdf9fffbfbfffbg19/ag11/adff9fffffffaffffffdffffbfffffeg41/3g15/7fdg11/9ff",
  "ffffbffffffff7f7fff7fffffff9bff7fffffff5fff3fffffffbfff3f5fffff3fffffffff3g11/efffffff",
  "cfff5g43/afff7fb9ffcfffffffd5fffffbffffabg22/afffffdbfffffbffffdg10/"]

/-- Packed bitset 37 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask37 : Nat := sunMask% [
  "g53/bg11/bg37/bg15/bg215/5fffffffefff4fefffdfffffdg31/eg17/eg179/eg35/7g53/7g82/7ffff6",
  "g11/dfefff5fffffdg11/7g18/5ffff5fffffffefffe7g16/7g55/7ffff77g47/7g71/6fffeg11/7g127/7",
  "g33/5fffffdg31/7g33/7g37/bg83/bg75/dg17/dfffffefffffffefffeffffffdg11/dffffcg180/7g11/",
  "5g29/5fffff7g41/dg84/bg17/7fff3f6fff4fffffffafff8fffffff6fffffbfff3g13/2fff8g11/bfeg15",
  "/7g469/7g15/5g17/dg19/7g58/7g41/7g18/7g17/7g22/77g16/7g36/6g17/6fffeffffffdfffffd7fff7",
  "fffffff7fffffeg51/eg456/7g11/deg17/2g10/7fffff5g42/eg10/5eg17/eg22/7g11/56g17/6g10/dff",
  "fff57g17/eg22/deg11/7g40/7g11/5g29/dffffcfffff7dffff7fffffdfffffdg60/7g60/7g29/7fffffb",
  "g29/bg41/eg39/bfffffdfbfffffbfffbg31/afff9fffffffag59/3g15/7g13/bg17/7fff7g19/7fff3g49",
  "/eg47/bfffffffffcg19/eg52/"]

/-- Packed bitset 38 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask38 : Nat := sunMask% [
  "g13/dg16/bg23/bg10/bfffffffdg17/bg11/9g10/bffffbg12/bffffbg205/cfff6fcfffdfffffdg19/dg",
  "11/cfffeg13/cg15/7g163/eg35/7g53/7g11/eg76/dg12/efffdfffffddg10/eg18/dffffdfffffffeg77",
  "/7ffff37g34/bg12/7g17/7g10/bg42/6fffeg53/7g31/6g197/3g83/bg41/cg28/dg11/7g10/dfffffe5d",
  "fffdfefffefffffffcg10/5ffffcg373/7fffff6fff6fffffffafffafffffffefffffbfff3g13/2g17/eg1",
  "5/7g469/7g17/7g11/dg11/5g11/7g58/7g41/7g18/7g10/77g28/77g16/7fffff7g17/bg12/6g16/b6fff",
  "effffffdg18/7fffffefffff7fff7g48/7g449/7g11/dcg17/3g10/7g48/8g10/54g10/bffffff6g22/3g1",
  "1/56g17/6fffbffffffdfffff57fffffffffefffffffefffa7g17/befffbfffffff7g15/effffff7g17/7g",
  "41/dg11/5ffff7fffffdfffffcdg46/eg12/7g53/7ffffff7ffff77g17/5g11/bg29/bffff75g35/cg41/d",
  "g11/bfffbg35/9fffffffag59/3g29/9g15/7g25/5g17/5g35/eg77/ag52/"]

/-- Packed bitset 39 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask39 : Nat := sunMask% [
  "g13/dg35/dbg14/bffbffffdg17/bg11/bdg14/bffdg10/dfffbg163/7g41/4fffffefffdfffffdg31/7ff",
  "feg13/cg179/eg30/7ffff7g53/7g11/eg89/efffffeg47/eg17/eg59/7fffff7g47/7g17/7g27/eg25/6f",
  "ffeg31/eg53/6g11/eg185/ag18/3ffffebffff2g17/eg35/bg17/eg15/eg41/dg23/efffffdfefffeffff",
  "fffeg11/efffcg194/5g35/5g17/bg53/5g70/7bffff6bffefffffffafffbfffffffefffffbfffffebffbf",
  "ffffff2g17/eg11/eg455/dg17/7g17/77g34/7g47/5g12/7g47/3fffffbg11/bg23/bg29/7g26/effffff",
  "f6g17/6g35/efffff7g45/eg13/eg599/6g17/6g12/7ffff7g17/eg23/eg11/7g18/7g68/efffffdg11/df",
  "ffffcg47/eg68/7g10/7g17/5g11/bg17/bg11/bfffff5g35/cg41/dg11/bfffbg32/dff9fffffffafffff",
  "fdg10/eg41/3g17/dg11/bg41/7g17/5g27/eg55/effffffbg10/ddfffffbffffabg28/dg11/dg10/"]

/-- Packed bitset 40 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask40 : Nat := sunMask% [
  "g49/dg15/bg37/bg15/bg13/dfffbg163/7g51/dfffffdg31/6g17/dg15/7g163/eg35/7g153/dfefffdff",
  "fffdg35/dfffffffeg17/eg59/7fffff7g47/7g17/7g27/eg11/7g13/7g57/7g229/ag23/eg23/eg35/bg1",
  "7/6g15/eg25/bg15/dg17/dfffffefffffffeg23/afffcg341/4g13/bg17/7fff7f4fff4fffffffafff8ff",
  "fffffefffffffff3g13/3g15/3g17/7g167/cg17/ag17/dfffffdg11/ag47/ag215/5fffff7g11/dg19/7f",
  "ff7g43/5g71/3fffffbg35/7g45/efffffff6fff7g13/6fffeg13/7fff7fffffff7fffffeg51/6g13/eg15",
  "/bfffffffdg17/bg17/dfffdfffffffbg45/9g11/bg325/cg17/bg71/eg53/6g17/6g17/7g17/eg35/7g87",
  "/efffff5g11/dfffffcg47/6g73/dg35/bg17/bg11/bfffff5g27/bfffffffcg39/dfdfffdfffffffbfffb",
  "g35/9fffffffag17/eg41/3g15/7fdg11/bg21/7g19/7fff3g11/7f5g15/bg11/efffffffcfff7g47/7fbf",
  "ffdg43/afffffdg11/dg10/"]

/-- Packed bitset 41 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask41 : Nat := sunMask% [
  "fffff7fdff5ff5fffdg22/73ffff75f9ffdbf7ffd5fffff3g25/5ffd5fffffff1ff75g10/73ffffddffff5",
  "fffffddg12/e8ffeffffffeg12/eefffeffffddefffeef9ffd9efffcffffffbg13/effceeeffeaecfffdg2",
  "5/cfffcffffdg14/7ffe6fefffff7fffffcffeefffffff7ff7ffffff5ffff65f7ff7dfffffffdfffdg25/d",
  "g11/4ff7g14/4ff66ffff7ffffffdg11/bffffcffffffeffffeeg17/9ffffeeg10/ccfffff9g40/eag10/e",
  "ag10/dfffffddffffff7fffff6effeffefffffeffefffffffefffff7fffff6ffffff7g32/efffffff77g28",
  "/66ffef7g17/63fff36eff4ffffffffaffc7g17/96fff6773fff177ff7566fff1g13/7ff5573ff7b66ffed",
  "ffffff66ff61fffffffeff6777fff57fffffffff55ffffff67ffe26eg10/6eff62g12/7fff736fff6ef7ff",
  "7367ff66eefffbg13/efffeffffff77g11/6ff6ffffffffefffef6ffe67fffff6fff7fffffff67fff67fff",
  "df76fff76eg11/7ff7f7fff5f6fff56f7g34/77ff7f6fffdg20/efff6g25/7fff7fdff5g20/3g20/5ff7ff",
  "75f5fff5g25/5fffdfffffff1ff7g17/75ffff5fffff55fffffff3ffeg14/bffeffffffffbg14/6ffbffff",
  "ffffeg20/7g23/bffeffffffffbffeg11/7fffff7fffffff73ffeee8ff4fffffff68ff56fffffff6ff7f7f",
  "ff55efffcdffffff67ff7f6ffff5g13/6ff6662fff675ffdfffffff6cfff4g12/e4ffc7ffffdg157/7ffff",
  "7fdffff7dfff77bfff3g11/bfffff37ffff77ffff77ffff7fffffbg13/dffff7bfffffdg28/7dfff77g17/",
  "63ffe26cffef75fff4fbffdfffffffebffff7fffff6fffcf73fff3f6fff4g19/6fffe66ffe2ecffcdfffff",
  "f60ffe8g10/e26effe6ffffdf7ffff7g150/ebfff3f9ff5ff4fff4e8fff6ffffffeafffaffff75efff66f5",
  "ffd5ffff44g19/5ff64e2g21/9fffffffaffeafcffccffff5g176/dg11/bfffffffffdfffffff9fffdffff",
  "fdfdfffdg19/7g29/bg21/dffffff63ffe2e9fffffdfffeedfffbffffffe3ff7a7ffff76fff66f1fff3fff",
  "ffff5fff3g13/7ff77ffffff67fff7ffffff65ff62g10/e6f5ff4f7fff5f6g16/effffff76fff6feg11/6f",
  "f7effffdfefff4ff7ff57fffffff7fff7g18/eeffeg26/eff66feffee7fffdffffff7ffffffebfffafbfff",
  "ffcfffeg12/ebfffafffffbefffeff9ffd9ffffffecg23/affeaecffcfffffffefffe8g10/eeefffecffff",
  "dg301/73ffffedff5f7cffff7aff7ffffffff3ff7fffffffefffdf7bff7ffffffff4g23/6ff7ff4ffdffff",
  "fff6fff7g13/6eff7fffff5fefff5fffffff77ffeffcffcf74fffffeff4ffffffff6ff7g11/5f75ff5ffef",
  "fff7dg17/5ff5ffffffffcffcffffffff6ff6g11/7ff6ff6f7fff5g13/7bg10/7dfff5fdff5ffffffffbff",
  "7fffffffefffcefdff75ffffeeedfff9g19/bffeaeg11/6fff72fffffffbff73efffeeffffff6fff7dffff",
  "fff3fffff8ffcffffffffcffcffffffffbg14/eff1ffdffffffff4g17/6ffcffeffeg26/bfffff4ffcffff",
  "fdfffffdffffffffbffeffffffffcg17/bg14/cffbg11/cg23/effeg14/8g11/effefffffeg11/dfffffff",
  "f3fff37dffdf7ffff7g13/3ff7f7fff737ffff7f9ffdbffff5f7dg17/7ff77ffffff7dfff7ffffff75fff3",
  "g10/7775fff7ffffdfffffdg12/ef8fffff4fff5fcfffeg17/9fffffff5fff5fffff6f7fff3g13/5fffff6",
  "fffff6g23/afff6f5fff4g18/"]

/-- Packed bitset 42 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask42 : Nat := sunMask% [
  "fffff7ffff7ffffffdg28/7ffffffff7fff7g43/3fff5g17/dffffdg161/e7fefffff7fffffeffeg24/7g5",
  "5/6ff7g17/77g11/dg157/effeffffffffeg62/eg38/eg22/ebfffb6fff6ffffffffbfff7g18/7fff67fff",
  "fff77ff7576g23/bfffbg12/76ff61fffffffeffef7ffff77g17/efffe3g12/6eff67g18/6fff6fffffff6",
  "fff67fefffbg13/eg23/6ff6g14/efff7g18/effff77g35/6fff57g36/77ff7g65/7g48/df7fff7g64/dff",
  "ffff5g10/eg14/bffeg23/7g11/eg20/7g23/bg11/bffeg29/effaff6ffffffffeff7g23/edfffffff7ff7",
  "g23/eff2g38/dfffffdg162/7ffffff7ffff77bg22/7ffff7g11/7g65/77g17/efffebg13/bg22/efffeg5",
  "5/efffe9g10/eg169/ebfffbfbff7ff7g65/7ffefeg36/eg225/dg25/7g58/efffefeg35/6fffe7g13/7ff",
  "f7g13/7g22/efffeg11/efffff5f7fffff6g23/77fff7g28/4g14/7g22/eeg29/effefffffff7fffdfffff",
  "f7fffffffbfffffbg34/efffeg55/eg15/eg11/dg302/bffffefff7fffffff7aff7g19/efffdg38/6ff7g1",
  "3/6fff7g13/6eff7fffffdfeg15/effeffeg11/eg23/dffffffffeg26/dg20/eg17/eg34/7ffff5ffff7g1",
  "9/efffcg11/effffffbg66/7ffffdfffffffbfffffeffeffffffffeffeg38/6g17/effcfffffeg26/bffff",
  "ffffdg20/bg44/dg14/eg23/effeg14/ag14/eg31/7g35/7g15/5g43/77fffbg22/dg20/afffff7fff5g47",
  "/bg13/7fffffeg29/afffffffff5g18/"]

/-- Packed bitset 43 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask43 : Nat := sunMask% [
  "g13/7g33/7fffffbf7fff7g31/7fff7fffffff3fff7g11/bg173/efefffff7g33/5g17/dg37/6g17/eg15/",
  "dg157/efffffeg35/7g71/eg22/eg41/7ffff7ffffff7ffff57eg40/7efff5fffffffeffff7g23/6ffffeg",
  "36/6ffffef7fffb67fff6fefffbg13/efffeffffff77g11/6g15/efeg10/eg16/eg25/7g15/7g71/eg55/3",
  "g27/dfffff5g71/5fffffffbg29/bg47/7g23/bg11/bg28/7bfffefeg39/dffffff6g28/efaffff7g11/6f",
  "fffcg180/7g11/7ffff7g17/bffffff7fffff7g10/7fffffbg83/efefffff7fff5g13/bg17/7fff3g25/6f",
  "ffff7fff7g13/2fff8g11/bfeg15/7g150/eg16/eg41/eg23/eg263/dfffffdg19/7g58/6g41/6g18/7g17",
  "/7g10/67g10/eg29/eg16/effffff76fff7g13/6fffeg13/7fff7fffffff7g23/eg29/efffeg24/ebfffff",
  "bfffffeg16/ebg10/eg18/eg23/effffeeg10/eg17/eg311/7g12/eg17/3g16/7g36/6fffffeg10/6g17/6",
  "g23/7ffffffeffff76g17/6g16/77fffffeffff7g30/eg11/7g17/eg22/7g11/7ffff7g24/effffefffff7",
  "g11/dg24/eg41/6g18/bg41/7g29/7g35/bg29/bg11/eg71/eg17/ag71/3g21/bg49/7fffbg41/efffffff",
  "6fff7g43/7g17/7fffff6fffff6g23/ag28/"]

/-- Packed bitset 44 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask44 : Nat := sunMask% [
  "g49/dfffbg49/9g15/bg181/7g33/5g55/4g17/dg15/dg163/eg107/7g22/eg41/6ffff77fffff7ffff56e",
  "fff7g36/7ffff5fffffffefff77g16/5ffffff6g41/6ffffff7ffff67fff7eefffbg13/eg23/6g11/effff",
  "f7g10/eg28/7g13/7g83/eg59/3g23/7fff5f7fff7g37/1g33/5g37/bg47/7g35/bg46/eg28/dg12/eg18/",
  "eg27/dg13/dg166/7g11/7fffff7g23/7fffff7fffff7g89/6g11/7ffff5g13/bg16/77fff3f6fff5g19/6",
  "fffffffff3g12/61fff9g11/37g11/7ffff7g150/eg16/deg11/effffbg17/dfffffdg23/dg23/dg11/bg2",
  "53/7g58/7g17/eg23/eg18/7g17/7g22/67g17/7g10/eg23/76fff7g13/6g10/effffff7fff7fffffff7g2",
  "3/eg33/7g17/7g11/bfffffffdg17/bfffbg13/dfffdg53/9g324/7g11/7cffff7g12/3g16/7g53/6g17/7",
  "g23/7g11/76g17/6g16/77g29/7g23/7g40/7g11/7dfff5g24/effffffdg69/7g12/6ffffdg55/dg29/7g3",
  "5/bfffff5g35/cg71/eg17/8g71/3g15/7fdg29/7fff7g19/5fff3g11/7f5g35/4fff5g61/7fffff6g29/a",
  "fffffdg22/"]

/-- Packed bitset 45 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask45 : Nat := sunMask% [
  "g103/bg46/eg23/eg11/eg11/eg30/eg71/7g89/6g17/dg172/6ffffffefffffeg10/efffff7fffff6g107",
  "/6g12/eg22/7g11/77ffff6eg23/7g16/66g11/effff7g41/6eg16/7fffff6g11/6fffffeeg17/eg23/6g1",
  "1/eg40/7g18/7ffff7fffffeg72/eg59/3g23/7fffff7g101/bg11/bg47/7g23/bg11/bg47/bg11/eg47/e",
  "g41/dg178/7dffff7bg22/7g11/7g24/dfffffbg34/7dg28/eg12/bg11/bg10/eg59/eg198/dffffe9g22/",
  "eg36/5fffff7g221/dg65/7g29/bg41/dfffffdg10/ebffff7fffffeg18/7g17/7g22/eg18/dg10/6g23/7",
  "6g17/6g29/7g23/eg29/eg41/cg16/ebg10/eg395/effffffcffff7ag11/3g70/6g17/7g11/eg24/eg41/e",
  "g47/eg52/7dfffffdg11/bg70/6g12/bg16/7g30/cg11/bg29/7g17/6g35/bfffffdg35/cg47/eg23/eg17",
  "/ag46/7g24/3g10/7g36/7g22/77g16/7g36/dg71/6g29/afffffdg22/"]

/-- Packed bitset 46 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask46 : Nat := sunMask% [
  "af88f8fcccfc9f88f8aaaafa88d8f8aaabffa888f9aaaafedd99fd8f8df88a88faf9d9f98888f9g12/8988",
  "f8ffffff9999f9aa88f89fb9f9ddccffffffff8888f8ffffff7f55f7b999f9373ff33111f13377f33f33ff",
  "3191f13511f57551f1bf9df33311f3f111f1319ff53355fff333f33119f5g12/3191f1f13ff1g12/3333f3",
  "ffffff6ff4f4ddfdfd54f4ff4cf4f455f5f5g12/44f4f45ff5ff54f5f546f4f444f4f444f4f5f4f4f5f6fe",
  "fe44fcf6ffffff54f6f464f4f444f4f4ddf6ffffffff45f5f4ffffffff0ff0fffffff800f0fa32f2g13/aa",
  "2f2fa88fcff91f1f885f0fa04f0f802f0fa80f1fffffffa22f2g14/88f8faa2f2ffa0f0g13/888f8ffffff",
  "2f6affaaeafff26afff67eff226aff626bff2aeaff226fff377bffaaefff66feff22fbff2feaffa26effff",
  "ffff226effffffff22eaff26eaff226afff76fffffffffaafaffffffff6f54ffcfccffffffff46c4ff4644",
  "ffffffff66cfff4644ff5f55ff57d5ff4e44ff7644ffcefcff4644fff77fff464cffffffff46f4ffe6c5ff",
  "f664fff77effffffff4644ffffffff6f44f49d99fdf448f44480f0f460f0ffffff26a2f20400f41511ff04",
  "8ff08e88f8240ff04480f98cdcfbf622f21559f1ffffff0482f02480f08cacfcf766ffffffff0480f0ffff",
  "ff2f01f08a89fc3201f10221f03263fa262bfa22f3f28ff9fcf711f12285f01391f1f221f822a3f3a2f7ff",
  "ffb3f30a29f0ffffff0281f0e6f7f60221f0f74fffffffff0221f0ffffffff11f1f99ff9fffffff111fff1",
  "71f1f33bfbf5b3f1f111f5f519f9f195f1f311f1ff11f1f191f1fffffff333f3f55dfffffffff191fff199",
  "f9f57df5f555fffffffff111f1ffffffffa6f6faaefefaaefefa26f6f377f7feeffef6aff6f226feffbfff",
  "f3b7f7f226fff236f6f2effff26ef7ff66fff33ef6fffffff2a6f6f2a6f6f266f6g13/266f6ffffffafa9f",
  "c8cacfcf8a9fcaaaafe88ecfcaaabfea8a8fc88a8fcdff9fdbbbfff8aa8fc88a8feffffffaaeffffeeefe8",
  "8a8fcffffff8aa8fea8a8feffffffddefffffffff89afffffffff2f00ffa988f89010f80080f00040f1332",
  "3ff3880f08888fc1f11f10085ff8b88f8f040f01080f10044f3f262f28848f0ffffff00a0ff2180f10820f",
  "0df44ffffffff8020f0ffffff3f00f0dc8cf8110ff01000f11042f13223fab888fc1004f45555f5ffffff9",
  "f02f032a3f2ffffff10f4f3fa22f211f8f0fffffff191ff3080f0f022f8d555g10/8ff8ffffff2ff1f1ccd",
  "cfc1019f0f000f0024fff2223ff2080f8ffffff1511f14085f0ffffff0001f000f0ff0044f1ff23f28008f",
  "0ffffff0184f022a3f60f21f0d564ffffffff0000f0ffffff2f01f48c8df819f1f10403f00441f02223fa2",
  "2a3f24445ff1511fffffffff20ff0cccdfd0081f10045fff223f20049f8ffffff44c5f422a1f44467f4f54",
  "5ffffffff0001f2ffffffafcfff89cff89bcff889cffacdcfffabeffaa9effcabeffedddffd99dffb8beff",
  "8c9cff899dffd89fff9fbffff89cff8g12/a9cfff89eff8g24/2f00ffcccfff98f8ff8af8ff0060ff2223f",
  "f2088ff00f0ff3737ff008fff9ac8ff2222ff0081ff4054fff222ff0409fffffffff8f0ff22a2ff0fa0ffd",
  "5c4ffffffff0a00ffffffff3f91f18888faf080f01000f04048f03333fb20a0f08410f53f33f30f85ff4af",
  "8f0ffffff0081f1204ff1f622f60009f0g12/2090f010a2f0g12/010ff1ffffff2f00f0ffffff19f0f8490",
  "0f0abfafa2b23fa2980f089c8fc1d11f11995f10b00f0f900f40988f10944f1fb22f20b08f2ffffff0984f",
  "0f9b0f06d64f4dd4cffffffff4f4cf4ffffff3f62f68ec8fe12c8f68ec8fe0240f62263fe32c1f70240f65",
  "755f742c5f6f348f62240f713c0f70ff4fffafaff824cf6ffffff0ac2f622e2f6f666f6f766fffffffff64",
  "0f6ffffff2f02f28888fc1000f00000f04444f4a22bfb22a2ff8080f45511f10085f08af8fc2004f08080f",
  "102f4ffffffff0118f0ffffff18f0f06280f00420f0df45ffffffff0000f8ffffffaf88f88a9ffc99fff98",
  "888f88ac8ffaaabfaa988f888c8fc9dfdfdaffffaca88fa888af88c88f988fcf9faeafaccccfcg12/a98af",
  "c8ca8f8ddccffffffff888cf8g150/7f55ffddddff1911ff1111ff1151ff3333ffb193ff315fff1ff1ff11",
  "f5ffffffff3111ff1191ffd155ffffffff1119ffffffff55d5ff3191ff1131ffdf55ffffffff1313ffffff",
  "ff3ff0ff8899ff9000ffc444ff91d1ff2223ff22a2ff111fff15f9ff0885ffffffff1008ff22afff1144ff",
  "ffffff000cffffffff2080ff22a3ff4464fff544g20/6f40f2a8ccf81040f04050f4004ff1f363fa20dff0",
  "0040f41571f100c5f0fe44fc004ff000c8f9fffffffeeefe266afaffffff00c0f0a2c8f02060f0d544ffff",
  "ffff0240f8fffffffff0f0fb99f9fffffff888fff26ff2f2a3faf082f8f222fefd31f1f085f1f300f0f000",
  "f2f4f4f5f4f4f5f2f2f2f149fffffffff991f1f395f5f820f0f544g20/afa8f88a88faf8a8f8f888fc88cf",
  "faefabfaaaa9f8a88dff9df9f988fdf98f98f8f888f8c988f988ccf9feeefe9888f8ffffff8889f8a8a8f8",
  "88aff8ddccffffffff8a88f8ffffffff91f1fd9ff9f111f1f111f1fffffff33bfbf191f1f111f5fdddfdf1",
  "95f5f311fff513f5f5f5f7f377f3f337f3f119f1fffffff1f1f1f19ff1ff31f1f575fffffffff111f1ffff",
  "ff6ff7f68ffbfcb8fbf888fbf800f3f0ffffff20f3f204f3ff15f3f100f7ff66f7f6f8f3f144fff500f7ff",
  "f6f3f2f0fbf8ffffff33f3f320f3f000f3f4d5f7ffffffff01f3f0ffffff"]

/-- Packed bitset 47 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask47 : Nat := sunMask% [
  "af88f8fcccfc9f88f8aaaafa88c8f8aaabffa888f8aaaafe9d99f98f8df88a88f8f999f98888f9g12/8888",
  "f8ffffff9999f9a888f89fb9f9ddccffffffff8888f8ffffff7f55f5b999f9333ff33111f13373f33f33fb",
  "3191f13111f53511f13f95f13311f1f111f1319ff13155fff333f33119f1g12/3191f1f13ff1g12/3333f3",
  "ffffff6ff4f4ddfdfd54f4ff44f4f455f5f5g12/44f4f45ff5ff44f5f446f4f444f4f444f4f5f4f4f5f6f6",
  "f644fcf4ffffff44f4f464f4f444f4f4d5f4ffffffff44f4f4ffffffff0ff0fffffff800f0fa22f2g13/aa",
  "2f2f888fcfd11f1f885f0fa00f0f800f0f880f1fffffffa22f2g14/88f8faa2f2ff20f0g13/888f8ffffff",
  "2f6affaaeafff26afff66eff226aff226bff22eaff226fff377bffaaefff66feff22faff2feaff226effff",
  "ffff226affffffff22eaff22eaff226afff76effffffffaaeaffffffff6f44ffceccffffffff4644ff4644",
  "ffffffff66cfff4644ff5755ff57d5ff4644ff4644ffcefcff4644fff777ff464cffffffff46f4ff66c4ff",
  "f664fff766ffffffff4644ffffffff6f44f49d99f9f400f00400f0f440f0ffffff26a2f20400f41511ff04",
  "8ff08e88f8040ff00480f18cccf9f622f21519f1ffffff0480f02480f08ca8f8f766ffffffff0400f0ffff",
  "ff2f01f08a89f81201f00201f02263f22223fa22f3f28ff9fcf711f10285f01311f1f201f022a3f322f7ff",
  "ff33f30209f0ffffff0281f066e7f60221f0d74fffffffff0201f0ffffffff11f1f99ff9fffffff111fff1",
  "51f1f333fbf191f1f111f5f511f1f195f1f311f1ff11f1f191f1fffffff333f3f55dfffffffff191fff191",
  "f1f575f5f555fffffffff111f1ffffffff26f6faaefefaaefef226f6f377f7feeffef2aff6f226f6ffbfff",
  "f3b7f7f226fff226f6f2aff7f266f7ff26fff22ef6fffffff2a6f6f2a6f6f226f6g13/226f6ffffffafa8f",
  "c88a8fcf8a8fcaaaafe88e8fcaaabfea8a8fc88a8fc9db9fdbbbfff8aa8fc88a8fcffffffaaeefffeeefe8",
  "8a8fcffffff88a8fca8a8fcffffffddefffffffff88afffffffff2f00ff8888f81000f00000f00040f0222",
  "3ff2080f08888fc1f11f10085ff8a88f8f000f00080f10044f1f222f20008f0ffffff0080ff2080f00020f",
  "0df44ffffffff0000f0ffffff3f00f09888f8100ff01000f01040f03223fab888f81000f45555f5ffffff1",
  "f00f03222f2ffffff10f4f1f222f210f8f0fffffff191ff3080f0f020f0d555g10/8ff8ffffff2ff0f0ccc",
  "cfc1000f0f000f0004fff2223ff2080f0ffffff1511f10085f0ffffff0000f000f0ff0044f1ff22f20008f",
  "0ffffff0080f022a2f20f20f0d544ffffffff0000f0ffffff2f01f08889f811f1f10001f00041f02223fa2",
  "2a3f24445ff1511fffffffff20ff0cccdfc0081f10045fff223f20009f0ffffff44c5f42081f04465f4d54",
  "5ffffffff0001f0ffffffafcfff89cff899cff889cff8cdcfffabeffaa9cff8abeffedddffd99dff98bcff",
  "889cff899dff989fff9fbefff89cff8g12/a9cfff89eff8g24/2f00ffcccfff98f8ff88f8ff0040ff2223f",
  "f2080ff00f0ff3733ff008fff8a88ff2222ff0080ff0044fff222ff0008fffffffff0f0ff22a2ff0f20ffd",
  "544ffffffff0000ffffffff3f11f18888f8f000f00000f00040f03333fb2080f00000f43733f30f85ff02f",
  "0f0ffffff0080f1004ff1f222f20008f0g12/2080f00020f0g12/000ff0ffffff2f00f0ffffff19f0f0090",
  "0f0abeafa2b23fa2980f08988fc1d11f11995f10b00f0f900f00980f10944f1fb22f20908f0ffffff0980f",
  "0f980f04d64f4dd44ffffffff4d44f4ffffff2f62f68ac8fe1240f68ac8fe0240f62263fe22c0f60240f65",
  "755f702c5f6f240f60240f602c0f70ff4fffaeafe0248f6ffffff02c0f622e2f6f666f6f766fffffffff24",
  "0f6ffffff2f00f08888f81000f00000f04444f42223fa22a2ff0000f41511f10085f08af8f80000f00080f",
  "100f4ffffffff0008f0ffffff00f0f02080f00020f0df44ffffffff0000f0ffffffaf88f8888ff898fff88",
  "888f888c8ffaaabfaa888f88888fc9d99f98ffdf88a88f88888f88888f988fcf9faaafaccccfcg12/a888f",
  "888a8f8ddccffffffff8888f8g150/7f55ffddddff1111ff1111ff1151ff3333ff3191ff111fff1ff1ff11",
  "f5ffffffff1111ff1191ff1155ffffffff1119ffffffff55d5ff3191ff1131ffdf55ffffffff1111ffffff",
  "ff2ff0ff8888ff1000ff4444ff1151ff2223ff22a2ff111fff15f1ff0085ffffffff0000ff22afff0044ff",
  "ffffff0008ffffffff0080ff22a2ff4464ffd544g20/2f40f088c8f81040f00040f0004ff0f263fa20cff0",
  "0040f41551f100c5f0f644f4004ff000c0f1fffffffeeefe226af2ffffff00c0f020c0f00060f0d544ffff",
  "ffff0040f0fffffffff0f0f999f9fffffff888fff26ff2f223faf080f0f222f6f511f1f085f0f200f0f000",
  "f0f4f4f5f4f4f5f2f2f2f008fffffffff191f1f191f1f020f0f544g20/af88f88888f8f888f8f888f888cf",
  "f8afabfaa888f88888ff9df9f988fdf88f88f8f888f88888f988ccf9feeefe8888f8ffffff8888f8a888f8",
  "88aff8ddccffffffff8888f8ffffffff11f1f99ff9f111f1f111f1fffffff333fbf191f1f111f5fdddfdf1",
  "95f1f311fff111f1f5d5f5f377f3f333f3f119f1fffffff1f1f1f19ff1ff31f1f555fffffffff111f1ffff",
  "ff6ff7f48ffbf898fbf888fbf800f3f0ffffff20f3f000f3ff15f3f100f7ff66f7f6f0f3f044f7f500f7ff",
  "f2f3f2f0fbf0ffffff33f3f320f3f000f3f0d5f7ffffffff00f3f0ffffff"]

/-- Packed bitset 48 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask48 : Nat := sunMask% [
  "af88f8fcccfc9f88f8aaaafa88d8f8aaabffa888f9aaaafedd99fd8f8df88a88faf9d9f98888f9g12/8988",
  "f8ffffff9999f9aa88f89fb9f9ddccffffffff8888f8ffffff7f55f7b999f9373ff33111f13377f33f33ff",
  "3191f13511f57551f13f9df33311f3f111f1319ff53355fff333f33119f5g12/3191f1f13ff1g12/3333f3",
  "ffffff6ff4f4ddfdfd54f4ff4cf4f455f5f5g12/44f4f45ff5ff54f5f546f4f444f4f444f4f5f4f4f5f6fe",
  "fe44fcf6ffffff54f6f464f4f444f4f4ddf6ffffffff45f5f4ffffffff0ff0fffffff800f0fa32f2g13/aa",
  "2f2fa88fcff91f1f885f0fa04f0f802f0fa80f1fffffffa22f2g14/88f8faa2f2ffa0f0g13/888f8ffffff",
  "2f6affaaeafff26afff67eff226aff626bff2aeaff226fff377bffaaefff66feff22fbff2feaff226effff",
  "ffff226effffffff22eaff26eaff226afff76fffffffffaafaffffffff6f54ffcfccffffffff46c4ff4644",
  "ffffffff66cfff4644ff5f55ff57d5ff4e44ff7644ffcefcff4644fff77fff464cffffffff46f4ffe6c5ff",
  "f664fff77effffffff4644ffffffff6f44f49d99fdf448f44480f0f460f0ffffff26a2f20400f41511ff04",
  "8ff08e88f8240ff04480f98cdcfbf622f21559f1ffffff0482f02480f08cacfcf766ffffffff0480f0ffff",
  "ff2f01f08a89fc3201f10221f03263fa262bfa22f3f28ff9fcf711f12285f01391f1f221f822a3f3a2f7ff",
  "ffb3f30a29f0ffffff0281f0e6f7f60221f0f74fffffffff0221f0ffffffff11f1f99ff9fffffff111fff1",
  "71f1f33bfbf5b3f1f111f5f519f9f195f1f311f1ff11f1f191f1fffffff333f3f55dfffffffff191fff199",
  "f9f57df5f555fffffffff111f1ffffffffa6f6faaefefaaefefa26f6f377f7feeffef6aff6f226feffbfff",
  "f3b7f7f226fff236f6f2effff26ef7ff66fff33ef6fffffff2a6f6f2a6f6f266f6g13/266f6ffffffafa9f",
  "c8cacfcf8a9fcaaaafe88ecfcaaabfea8a8fc88a8fcdff9fdbbbfff8aa8fc88a8feffffffaaeffffeeefe8",
  "8a8fcffffff8aa8fea8a8feffffffddefffffffff89afffffffff2f00ffa988f81010f80080f00040f1332",
  "3ff3880f08888fc1f11f10085ff8b88f8f040f01080f10044f3f262f28848f0ffffff00a0ff2180f10820f",
  "0df44ffffffff8020f0ffffff3f00f0dc8cf8110ff01000f11042f13223fab888fc1004f45555f5ffffff1",
  "f02f032a3f2ffffff10f4f3fa22f211f8f0fffffff191ff3080f0f022f8d555g10/8ff8ffffff2ff1f1ccd",
  "cfc1019f0f000f0024fff2223ff2080f8ffffff1511f14085f0ffffff0001f000f0ff0044f1ff23f28008f",
  "0ffffff0184f022a3f60f21f0d564ffffffff0000f0ffffff2f01f48c8df819f1f10403f00441f02223fa2",
  "2a3f24445ff1511fffffffff20ff0cccdfd0081f10045fff223f20049f8ffffff44c5f422a1f44467f4f54",
  "5ffffffff0001f2ffffffafcfff89cff89bcff889cffacdcfffabeffaa9effcabeffedddffd99dffb8beff",
  "8c9cff899dffd89fff9fbffff89cff8g12/a9cfff89eff8g24/2f00ffcccfff98f8ff8af8ff0060ff2223f",
  "f2088ff00f0ff3737ff008fff9ac8ff2222ff0081ff4054fff222ff0409fffffffff8f0ff22a2ff0fa0ffd",
  "5c4ffffffff0a00ffffffff3f91f18888faf080f01000f04048f03333fb20a0f00410f53f33f30f85ff4af",
  "8f0ffffff0081f1204ff1f622f60009f0g12/2090f010a2f0g12/010ff1ffffff2f00f0ffffff19f0f8490",
  "0f0abfafa2b23fa2980f089c8fc1d11f11995f10b00f0f900f40988f10944f1fb22f20b08f2ffffff0984f",
  "0f9b0f06d64f4dd4cffffffff4f4cf4ffffff3f62f68ec8fe12c8f68ec8fe0240f62263fe32c1f70240f65",
  "755f742c5f6f348f62240f713c0f70ff4fffafaff824cf6ffffff0ac2f622e2f6f666f6f766fffffffff64",
  "0f6ffffff2f02f28888fc1000f00000f04444f4222bfb22a2ff0080f45511f10085f08af8fc2004f00080f",
  "102f4ffffffff0118f0ffffff18f0f06280f00420f0df45ffffffff0000f8ffffffaf88f88a9ffc99fff98",
  "888f88ac8ffaaabfaa988f888c8fc9dfdfdaffffaca88fa888af88c88f988fcf9faeafaccccfcg12/a98af",
  "c8ca8f8ddccffffffff888cf8g150/7f55ffddddff1911ff1111ff1151ff3333ff3193ff315fff1ff1ff11",
  "f5ffffffff3111ff1191ffd155ffffffff1119ffffffff55d5ff3191ff1131ffdf55ffffffff1313ffffff",
  "ff3ff0ff8899ff1000ff4444ff11d1ff2223ff22a2ff111fff15f9ff0885ffffffff1008ff22afff1144ff",
  "ffffff000cffffffff2080ff22a3ff4464fff544g20/6f40f2a8ccf81040f04050f4004ff1f363fa20dff0",
  "0040f41571f100c5f0fe44fc004ff000c8f9fffffffeeefe266afaffffff00c0f0a2c8f02060f0d544ffff",
  "ffff0240f8fffffffff0f0fb99f9fffffff888fff26ff2f2a3faf082f8f222fefd31f1f085f1f300f0f000",
  "f2f4f4f5f4f4f5f2f2f2f149fffffffff991f1f395f5f820f0f544g20/afa8f88a88faf8a8f8f888fc88cf",
  "faefabfaaaa9f8a88dff9df9f988fdf98f98f8f888f8c988f988ccf9feeefe9888f8ffffff8889f8a8a8f8",
  "88aff8ddccffffffff8a88f8ffffffff91f1fd9ff9f111f1f111f1fffffff33bfbf191f1f111f5fdddfdf1",
  "95f5f311fff513f5f5f5f7f377f3f337f3f119f1fffffff1f1f1f19ff1ff31f1f575fffffffff111f1ffff",
  "ff6ff7f68ffbfcb8fbf888fbf800f3f0ffffff20f3f204f3ff15f3f100f7ff66f7f6f8f3f144fff500f7ff",
  "f6f3f2f0fbf8ffffff33f3f320f3f000f3f4d5f7ffffffff01f3f0ffffff"]

/-- Packed bitset 49 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask49 : Nat := sunMask% [
  "ffaeffffceg21/abffffbfaffffeg11/cffffeabfff9dbfffaabg28/bbfffffaffffbbffffcefffffffff8",
  "aeffffffff7f77ffffbbff777g17/7fff71f7g16/dfff7ff3fff99bff73bfff7757fff773g23/bfff33g30",
  "/6fffffffffdg11/df7g15/cf7g17/7fffdg17/eg19/efffffefffffffffdf7fffffffffdf7g21/cg23/bf",
  "afffeeg10/aaffffeaefffffafffabg29/aafffffaffffaeg15/8feffffffff6f6affeffafffefefffffff",
  "f67ffffe6efffeffbff6e6g22/effff6ffbffeefeg39/76g21/6f76ffefceg14/6746ffffffff67ffff6e4",
  "7ffffffff77dfff6e66fffeceffeeg11/77g15/6ffeffeffffff667fff77g10/6f6ffffffff6fe6ffff9g1",
  "6/5e3ffffffff67f2ff6ccfffffffff668fffeeaeffec8fff66b7ffecdefffeaag16/aaffefffffeeaffff",
  "7e6ffffffff6686ffffffff6fffffefffff7g12/7f7fff7ffff67f7ffeg24/effffeeg13/7g20/efffff66",
  "f7g28/77ffff9g17/77ffff7ffffff3ffffdg11/9fffff33g40/bbfffffbg10/57g10/57g10/a6ffffafff",
  "fefefffffffff377fffefffff7fffffe67fffffffffbbg10/ebefffbg30/bffffffefff266g15/2feg16/b",
  "ffffdg11/bg29/bbfffffbffff9bg10/eg24/bg16/dg166/7f66ffffaeff755fffffffff716ffff22ffff9",
  "faff7dcg17/22fffaabffffffff74fffffa26g23/afff333fff557g10/9g153/6ff3ffefffff7dg11/dfbf",
  "fea2fff63f7ff6c47g15/62fffeccfff73b3ff6647fff67g15/efeffffffbff6767ffff47ffffffff6017f",
  "fffffffefefffffcfffffdfffffffffedcfffebeffffbffffefeg11/dfffefefffefeffffbffffedfffffb",
  "g22/efffffebeg171/7fb3ffefaafff6feffffffff616affffffff71f2ffec77ffffffff6fafff6efeffff",
  "ffffeafbff646ffff666g23/bff72e3g14/632fffffffff7f73fffffffffdfefffffffffbfaffebaffffff",
  "fffedg10/7b9fffff77fffbaeff7ffffffd57g20/6fbeffffffff7f77fffdceffffffff6f4eg11/affffff",
  "fff6fefffffffff7f2ffe2fffff3f3ffeef7ffffffffebfffff7ffffeafafff3f3fffffffffafag20/effa",
  "fff6f6fffffefffffffff6f6ffffffff7ffbfffffffffcfeffffffffe5feffe3ffff7bfaffecg11/2g10/e",
  "dfefff2fbfff6feg20/7ffafffffaff67feg14/6ffeg296/7ff7ffffdfff7d5g16/37ffffdffff7d5fffff",
  "ffff73g11/99bff73f3fff557g29/bff7f37ffff77ffffffff7f17ffffffff7ff2fffffbfff67effffffff",
  "f7ffffe66g11/7g10/eeg10/eeaffffffff77f7g22/efffeffbfff777fff766g20/6f66ffefefff7c5efff",
  "fffff7bdffffb7fff79ffff6c47fffffffffacg10/8cfff6eeg10/eeeg14/6fffffeffafffaf2ffff67fff",
  "fffff6a46g16/9g16/37ffff2affff1ffffff7g10/ecfffff6ffffaaffff6fffff6fffffag29/a2ffff56g",
  "21/efefffefcefffcfeg14/efefffebfbfffccfffffffffebfffffffafff9dbffebeg10/eeeg17/bfffffb",
  "ffeaefffffeeffffffffeacg12/3fffffffffdg17/3g11/df7fffffffff3g11/dg11/7f7g23/bg11/7fff7",
  "f7fffffffff1g13/7fffffffffdg11/3f3fffffffff1f3fffcg11/2g11/8fbfffffffff7f7fff6f3g17/bf",
  "ffffbfff2f3fffdg22/"]

/-- Packed bitset 50 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask50 : Nat := sunMask% [
  "g133/dg10/7g11/7g23/7g23/7g18/7g77/dg11/dg59/eg35/dg11/dg23/cg41/efffffeg82/7fffffefff",
  "fffeg16/eg90/7g22/6fffffeg17/67g28/77ffff6g24/7g35/7g11/6g10/eg24/7g10/6g17/67ffffeeg1",
  "7/eg34/effffff7g10/66g10/6fffffefffff7g12/7fffff7ffff6g282/eg83/bg17/6g35/bg53/eg41/dg",
  "166/7g23/79fffffbg47/efffffag202/7g12/dg11/dg10/7g95/7g11/eg23/edffffebg28/eg18/dfffff",
  "bg28/ebg185/7g11/dg59/7g29/bg41/dg11/bffffebg70/eg18/dg10/6g42/7g29/7g71/7g23/cg10/e5f",
  "ffff3ffff7g65/7g11/eg17/6g299/7g11/7dg17/3g125/6g16/e6g23/eg23/7g41/7g22/7fffffefffff7",
  "dg11/bfffffbg23/eg29/eg16/6g12/bg16/7g42/bg47/6g35/bfffff5g22/eg12/cg22/eg48/eg28/eg17",
  "/eeg41/3g23/7g23/7g53/5g23/dg11/3g29/eg29/6g29/bfffffdg22/"]

/-- Packed bitset 51 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask51 : Nat := sunMask% [
  "g67/bdg53/dg10/9g167/dg71/eg35/dg35/cg41/eeffffeag41/ag28/8g23/eg18/eg88/7g22/6g41/6g1",
  "1/77dfff6eeffffeg17/7g16/7g12/efffff7g11/6g10/6feg39/7g11/67efffefafffeg37/afffffffffe",
  "ffffff7efffffffffefag40/7g83/eg174/ag28/eg72/bg10/bg17/2g89/eg220/7fdfffffffff7fffffff",
  "bfffffffff7g19/bfffffbg17/bg35/dg11/bg166/dg16/efafffffffff6g18/6afffeecg11/cffff6g16/",
  "efefffffffffefffffffcfffffffff689fffffffffeg23/efffffeg11/eg17/efffffeg223/bg21/7g29/7",
  "g30/7g29/bg18/bfffffffff7g29/ebafffffffffeg24/bg34/6fbg17/eg34/6g16/e6g10/eg23/eeg17/e",
  "g47/eg23/cg10/efffffe3g10/eg23/eg47/eg17/6g312/ddg16/bg12/dg22/bbg65/9fffffffff7g12/6g",
  "16/e6eg22/eg11/eeg10/7g24/eg17/eg21/7g23/7g17/eg12/eg29/eg16/7g12/eg16/6eg41/2ag46/6ff",
  "fffeg29/bfffff5g24/eg10/cg53/bg17/eeg28/affffffeg10/acg40/3g47/7g53/1g77/bg17/eg29/aff",
  "fffdg22/"]

/-- Packed bitset 52 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask52 : Nat := sunMask% [
  "ffeg28/eg29/eefffffdffffeeg47/dg10/ceg166/dg29/dg41/eg35/dg11/dg23/cg42/afffffbg41/ag4",
  "1/eg10/eg30/7g77/7g21/6f7g39/6f7g10/7dfff6e6ffffedfffeeg11/77g15/7g12/7ffffff7g10/6g10",
  "/efeg39/7g11/e7ffffefag51/effffff7g10/e7ag40/7fffff7g29/eg47/7g174/ag28/efffff7ffffff7",
  "g11/bg47/bg10/7g17/6g66/bfffffbg16/eg240/7fffffffff7g19/7g23/7g214/dg17/eaffff7ffffff7",
  "g22/ecg10/eeffff6g18/eg10/7ffffffdg10/41fffffffffeg13/dg15/efefffffffffeg13/dfffffefff",
  "eg223/bg34/7ffffed7g15/6g11/effffff5ffffff7g45/6f3fffffffff7f7g27/efefffffffffeg13/bg1",
  "1/efff7g29/6g54/6g16/e6fffff7ffffeg11/effffff7ffffeefffff7g41/7g17/eg23/cg17/7g10/eg23",
  "/effffff7fffff6g34/6g17/6g299/7g11/7dg17/7fffffdffff7dg11/7g16/77fffff7g34/7g17/7g24/6",
  "7g15/e6eg11/7g10/eg11/eeg10/7g41/77g21/6g41/6g12/eg16/6eg11/eg16/7g29/7g42/6eg11/7g10/",
  "eg17/6fffff6fffffeg35/5g35/cg54/dg64/edg40/7g11/dg35/7g53/5g47/dg29/eg17/eg35/dg22/"]

/-- Packed bitset 53 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask53 : Nat := sunMask% [
  "fffeg28/bffffffeffffeg16/eeg48/bffffbg16/cag156/eg21/df7g17/7g17/7g21/eg35/df7ffffffff",
  "fdg49/eg15/eefffffbg41/affffffbg32/6feag32/efffff7feg33/eefeg62/6ff6g20/67e6g14/7fc7ff",
  "fffffff7dfff6fe6g21/7g29/7eg16/6f6ffffffffefe6g21/defffffffff6ff6ff7ddfffffffffe6ffffe",
  "eaeg15/ddg27/efffffefeffff7f7ffffffffe686g33/7g11/7f7g47/7g27/7g174/eg22/7f7fffefffff7",
  "ffffffe7g58/bg11/eeg15/6feg70/bg16/eg239/efffffdfeff7ddg33/7ffffffef7g27/7g172/7ff7g21",
  "/dg16/7fd7g77/7ffffffff7f97ffffffffefeg21/edffffefeg11/eg17/eg45/efffffffeg173/b7g21/7",
  "fefffffffff5f6fffff7g15/efeg15/4fffffff7g23/bfffffbg26/7ff3g23/effefag23/dffffff7g38/e",
  "fbg42/bg23/7fffffffff7f7fffff7g15/7g25/bg27/7g17/7g10/7ffbg20/e5feffffffff7ffefffdg35/",
  "6feg20/7ffffffffbff67feg14/6ffeg296/7ff7g33/dfffffdg67/bg11/7ffffffff7g14/2g26/eeeg22/",
  "eg22/77g24/efffeffbfffffffff7f7g20/6fe7g32/7fffff7ff7fffffffffeeg28/eg16/6fffffeffffff",
  "ffafffff7ffffffff7ff7g39/eaffff5g18/dg22/7fffffeg30/affff5g22/eg35/eg26/ag47/bg20/eedg",
  "12/bg39/dg11/7g23/7f7g41/7fffffffff5g35/7f7fffffffff7f7fffdg11/6g25/7fff7f3g29/bfffdg2",
  "2/"]

/-- Packed bitset 54 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask54 : Nat := sunMask% [
  "g12/dffffdg12/bbg21/d9fdffbdffffffbdffdfddg16/bg10/dbdfffffffffbffffbdfdfffffffffb9fff",
  "bg163/4g41/4fffff7fffdfffffcfcg11/6fffef7g11/6fffffeg11/dg15/eg19/cg36/bffff9affffeeff",
  "ffefffffag30/eg28/8g12/eg10/67g17/eg11/7ffff7g24/efffffeg10/6g11/7fffffefffff6g28/eg41",
  "/efffffdfffffdfffffcefffffeffffceg28/dffffffefffffeg17/eg10/ef6ffeg38/7fffb73fffa7affa",
  "bfbffbafffffefag11/6ffeb7fffbfffffff7efffefffffeffffef76fffffffffafag14/eg25/7g33/dfeg",
  "41/eg11/7g11/6fffeg152/affefffffffeg17/eeffeg14/bffff3bffff22g10/aeffffeeg10/7fffeffff",
  "ffffeg10/2g17/26fffffffffbfag10/efffdg13/bbg15/dffffdbbbfff8fafff8aaffefffffffeeffffff",
  "fffeaaffeffffffdag28/abag165/df5g15/bf3fffffffffdfffffdf5fffffffff9f3fffbfbg17/3g33/df",
  "5g178/dg18/2ffaffffffff7ffff51g10/22ff8fecffdf28ffdfdcffff6fffeg13/7effffefffff7fffcff",
  "cg10/01ffaffffffag29/affffaffffffeffffedffffd9ffffb8ffff8effffa9ffffdg30/eg10/8g168/bf",
  "bffbfffffffcfffdg13/33ffbffffffcf7ffdbf3ffb8fafffcefffcffffffa0fffdfceffff67ffeaa2ffag",
  "12/effffff2fff8g12/a12fffffffffbf3g27/af6fffffffffefffffff3fffffbfffafafffffafffeg17/b",
  "f7fffffffffeg11/efffffff6g21/bf6ffefffffff6dg15/a67fffffffffcf5fffd75fffefeffeff7fffae",
  "efff97cg15/e66ffeg12/eefffffffffef76g10/ecffeffffffeffffafffffff4fffdg12/a3g10/effffeg",
  "18/affffcf1g16/a3fffafffffffafffffeffffe6fffcdg11/a2g310/ddg17/bg12/dfff9fffffb9g10/bb",
  "9fffd99fffffdg10/bg22/bfffffdfdg10/b9fffffffffbg11/d67g16/6efffffffffdf7fffd7ffffceg10",
  "/beefffaeg17/e6g10/7ffffeeg12/6g21/effffeg36/cffffcddfffdccfffefffffcfffffcccfffdfffff",
  "ffefffeeefffeg12/eefffdeffffcdg11/eefffeg37/3ag11/7ffffd3ff9f5eg16/5fffdfffffdfbfffag1",
  "3/bfffffffffdfbfffdf5g24/eg10/cg39/df9g11/bfffff9effdfffffffeefffffeg11/cffffcfffffaff",
  "fffdcg10/acg14/bg25/3fffbffffffffdffffddffff9dffffbbfffff9ffff5g29/7fffffdfffffffffbf5",
  "g11/59ffbffffffeffffeg54/eefffefafffdfffffffdfffffefffafag21/daafffffdg10/a9g10/"]

/-- Packed bitset 55 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask55 : Nat := sunMask% [
  "g56/dg10/bg35/bdg17/dg10/dg167/5g47/7g23/7g17/6g17/dg179/eg18/eg11/7g35/eg124/efffffeg",
  "47/eg17/eg60/bffff7bfffffbg40/7g17/7g12/bg40/7g35/eg251/eg18/bfffffbg47/eg10/bg17/6g12",
  "/ag53/bg11/eg10/eeg22/ag198/5g17/3g17/5g11/bfffffbg53/5g178/dg18/2g16/51g10/22ffffeeg1",
  "1/cffff7g18/eg17/cg10/cg300/bg10/dg30/7fffff7fffffbg28/7g47/53g11/7g47/3fffffbg11/ag53",
  "/6g34/6g17/6g17/7g17/eg65/eg23/dg17/3g101/7g311/dg17/bg12/dg10/dg11/bbg53/dg11/9g22/67",
  "g16/6eg11/7ffff7fffffeg11/eeg34/7g18/6g70/dfffffcg77/eg41/3eg11/7ffffdbfffffeg46/bg11/",
  "bfffff5g24/eg10/cg41/dg11/bg18/eg17/dg10/affffffeg10/ecg40/3g12/dffffddg10/bbfffffbg34",
  "/7g17/5g12/9g76/bg11/dg35/afffffdg11/dg10/"]

/-- Packed bitset 56 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask56 : Nat := sunMask% [
  "g31/bg21/dffdg10/bfffdfdg17/bg11/bdg14/bffdg10/dfffbg163/5g41/4fffff7fffdfffffcg13/7g1",
  "7/7g17/dg179/67g29/7ffff7g53/7g11/6g89/efffffeg47/eg17/eg59/7fffff7g47/7g17/7g27/eg25/",
  "7g35/eg53/7g11/eg185/eg18/bffff7bffff2g53/3g17/e7g22/eg17/bg35/efffefffffffeg23/ag521/",
  "5dg10/67ffdfefffdf7dffdfdfffff7g17/7g11/7g17/4g45/ag17/dg17/ag47/ag170/bg41/7fffff7g22",
  "/7g11/77fffffbg40/73g11/7g47/3fffffbg11/bg53/7g26/efffffff6g17/6g17/7g17/efffff7g45/eg",
  "13/eg599/6g17/6g12/7ffff7g41/eg11/7g18/7g68/efffffdg11/dfffffcfffffdg41/eg68/7ffffffff",
  "df7g17/5fffdfffffdfbfffbg13/bg11/bg41/cg41/dg11/bg47/ag17/eg41/3g17/ddg10/bg41/7g15/bf",
  "5g12/9ffbg11/eg55/eg17/dg11/ag23/afffffdg11/dg10/"]

/-- Packed bitset 57 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask57 : Nat := sunMask% [
  "g12/dg18/bg24/dfffdg12/dg17/bg10/dfdg15/dfdg10/9g167/cg107/dg179/67g65/eg34/6g88/cefff",
  "ffeffffdg29/dg12/eg17/eg60/bffff7bfffffffffbg19/7fffbg30/7g10/bfbg40/7g35/eg53/7g11/eg",
  "204/bffff3bffff36g10/bg30/eg10/3g17/37g22/eg41/bg11/eg11/eg11/ag533/55g10/66ffffeg11/d",
  "cffff7g18/eg10/7g17/4g298/bg30/3g18/7fffffbfffeg12/3g11/77fffabbg39/af3fffffffffbg41/e",
  "fffffff3fffffbfffafeg27/bg11/eg19/7g21/bg12/6dg15/a6g10/cffffff75g11/7fffaeffffd7dg15/",
  "eg17/eg13/7g10/eg10/eg12/cg16/b3g10/eg30/1g41/6ffffdg11/a2g442/bg11/d67g16/6g10/dfffff",
  "f7fffffeg35/eeg15/eg35/eg41/eg12/eg34/eeg16/efffffeg17/eeg41/7g41/5g83/cg41/9g36/eg22/",
  "ag17/ag41/3g17/ddg10/bg59/5g12/9fffffffffeg59/eefffffeg11/dg11/ag22/eafffffdg22/"]

/-- Packed bitset 58 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask58 : Nat := sunMask% [
  "g56/dg11/dg53/dg10/dg167/dg107/dg35/eg36/bfffffag47/eg28/eg12/eg10/67g189/eefffffeg65/",
  "eg10/ef6g47/bffff7afffffbg23/eg17/efffffffffeffffff77fffffffffafag40/7g35/eg65/eg156/a",
  "g47/bffff7bffff72g52/7g17/7g12/ag10/eg42/bg22/eg509/dg35/51g10/62ffffecg10/dcffff6g18/",
  "eg10/7ffffffdg10/41fffffffffag29/ag11/eg23/efffffbg217/bg47/7fffffbg15/bg12/77g45/bf3f",
  "ffffffffbf3g27/ag11/efffffffbfffffbfffbfefffffeg33/eg41/bg12/6g16/a6g10/effffff7g16/ae",
  "ffffb7g59/eg10/eg12/4g16/b7g10/eg23/affffff7g41/7g16/a7g442/bg12/67g16/6g17/7fffffeg10",
  "/beeg53/7g21/eg41/eg12/eg29/eg28/eg17/eeg41/7g18/3ffffdg17/7g72/eg10/cg41/dg29/eeg46/e",
  "cg40/7g17/ddffffdffffffbfffffdg52/5g11/59g76/eg11/dfffffeg35/dg22/"]

/-- Packed bitset 59 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask59 : Nat := sunMask% [
  "ffeffeffffffffeefeffffffffdeg10/cffffffeg10/dffbffeeffffdbfbfffbg16/eafefffffffffbfbff",
  "defbfffffbffdg11/effag150/effffefffffffffeg11/5g14/cff5g14/cff4ffeffefedff5g13/efffefe",
  "g12/eff6g11/7ffffffffcff7feg20/eg24/6fffffeffffbfffffafffff37g40/aag40/eg11/6eg17/bg41",
  "/bffffeeg64/7g21/ef66g10/cfffdg11/dfdfffcf64ffffd7ffdffdffffeeffff7fffefeg17/c5g10/7ff",
  "fffffffdf54ffffffffef6ffeffffffff6efeffffffff64g10/e6fefff5ffff9fff8f8ffacfa9fffffffad",
  "ff1g10/effebffbfbffffffffaafaafecfbaffffefff7ffffffffcf84faffffffff7ffag27/bfag27/bfff",
  "ffbfag17/bfffbfbg23/ag17/ag152/affeffffffffeffeg20/effeffffffffbfffffbfffffaeg22/effff",
  "ffefeffffffffbfffffeffffffffeg14/eeg10/eg11/effeffffffffeefeg32/e8fffff8feg21/afefffff",
  "ffffbfeg26/eg443/effeg23/efffffaffeffeffffffff1g11/2fffffdg11/dffffffffeffeffeffffffff",
  "effeffeffffffffeffdg11/0fffffffffeg23/cfcfffefffffffeffeeffffeffdfffdfdfffffffffcfdffa",
  "ffdfffeg11/efeffag14/cffffffffag51/5fffffbg11/7g17/9fffff3fffff1fffffdg11/bg17/7g11/7g",
  "11/dffffffffbfbffbg11/effffffef7efebff3fbfff6fefff6ffff7fffffffffeffaffffffffbff3ffaff",
  "fffff3ffeafbbfag12/bff7fbfffffag12/ef3fffffffffbf3g21/effeffag19/bfffffbfffafaeg26/bff",
  "bffffffffeffeg38/bf6ffeg18/eff4feaff3ffffd5ffcff4ffff5fffefeffeff6fffaff2ff9fdfff8ffcf",
  "fffffffaffefeffffffefeefeafe6fffffffeff7g11/76feffffffeffffafffffffffefeffffffeffcfebf",
  "fffffffeffeffefeg11/affffffaffcfeffffff8ffcg23/efafffdfbfffffedffdffffffffcg443/bg13/7",
  "g27/dg11/9fbfffffffff9ff9ffbfbfffbg13/bg11/bbffbff7g32/eg32/3ffffffffeff6fefffffbaffff",
  "ag11/abg16/eaffafag11/abfffffaffffafff7ffffffffeff6fag11/ag32/effeffffffff3ffffffffbff",
  "ffffffdg20/ag14/bg14/eg24/efeffeffffffffeeg22/edfeg12/cfffffcff8ffffd8ffffd9ffffcfffff",
  "effeffeag11/bffefecfffffffeg12/cfcffeffffffffbffbffffffff7g20/bfffffffff5ffffdg11/31ff",
  "ffd7g16/3g18/bg13/bff75g10/97fbffffffeffffeg18/effffeg30/eg10/bdfffffag10/bfffffag11/b",
  "fffffbaffffedg23/"]

/-- Packed bitset 60 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask60 : Nat := sunMask% [
  "ffeg35/cg23/eeffffdffffffbg29/bfffffeg10/dg11/eg153/eg14/eg26/cff7g17/7ffeffffffff7g32",
  "/effeg11/7ffffffffdff7g47/eg10/bfffffag47/eag53/eg17/bg41/bfffffeg64/7g35/cfffdg13/dff",
  "fef67ffffdg11/efffff7g35/7g12/7ffffffffef6g35/eeg10/bfffff8fffefabg44/affeffag17/cfceg",
  "359/eg71/eg70/eafffffeg35/bg472/eg35/eg11/1g17/dg11/dg23/eg17/dg11/1fffffffffeg29/efff",
  "ffffeg17/dfffffffffeg223/bg30/7fffff6fffff7ffff7fffffffffeffaffffffffbffbg10/7g45/ef3f",
  "ffffffffbf3g27/ag19/bfffffbfffffeeg38/effeg38/bf6g27/aff3ffffd7ffcff7ffff5fffffefffff7",
  "fffffffffbg49/7g11/76g23/eg14/bffffffffeffeg62/eg14/dg11/cg443/bg13/7g27/dg13/bg51/bg7",
  "7/eff7g68/effffffff7ffffffffeff6g58/bg17/dg90/eg47/affffdffffffbg58/dg59/dg11/37ffffdg",
  "36/bg16/77g10/97ffffffffeg59/eg53/afffffdg23/"]

/-- Packed bitset 61 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask61 : Nat := sunMask% [
  "g38/dg17/dg65/dg165/eg41/dg17/dfffffefffffdg121/bfffffag47/eg119/eg105/dg17/cg11/dg121",
  "/bfffff9g33/bg17/bg25/dg503/eg551/eg11/1g11/6g17/dg23/eg17/dg339/bg19/7fffffffffeg11/b",
  "g13/7fffafbg39/ef3fffffffffbg49/bfffffbfffafeg27/bg11/eg41/bg29/afffffffdfffcfffffff5f",
  "ffffefffff7fffafffff9fdg15/eg17/bg13/7g51/bg11/eg77/dg11/eg443/bg13/7g27/dg13/bg15/bfb",
  "g17/bg15/bg35/eg41/eg47/eg23/eg17/eg49/eg11/3g131/eg41/eg11/eg101/dg11/7g23/3g35/7g11/",
  "9fffffffffeg59/eg53/eg29/"]

/-- Packed bitset 62 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask62 : Nat := sunMask% [
  "g14/eefeg20/cg17/dffbffeeg28/effeg23/bffdg14/bg150/eg14/eg26/dff5g17/effeffefefff5g13/",
  "efffefeg27/7g11/7g22/eg24/6fffffeg10/ag47/eeg71/bg41/bffffeeg100/cg17/dfffef67g16/efff",
  "ff7g23/cg11/7g11/55ffffffffeg13/6eg22/eefffffdffffbfffff8fffefebg11/9g14/bg17/bfefffag",
  "17/dfddg13/ag27/bfeg27/bfffffffeg21/bfbg23/ag17/bg155/eg57/eg29/efeg62/effeg44/eafffff",
  "efeg33/bg475/eg29/effeg11/1g29/dffffffffeffeffeffffffffeg14/effdg59/effffffffeffffffff",
  "dg14/effdg20/eg14/cffffffffeg69/7g29/5fffffdg41/7g20/bg32/3fffff7fffff7ffff7g12/bg11/3",
  "ffbfffffff7g47/3fffffffffbg49/bfffffbfffafeeg26/bffbffffffffeffeg38/bg38/5ffcff4g13/eg",
  "18/dg11/affffeffffffeffeg13/eg29/afffffffffefeg21/effeffefeg11/ag45/eg13/edffdffffffff",
  "dg443/bg13/7g27/dg13/bg17/bg17/bg84/7ffffffffeff6feg11/eg29/eeffefeg18/effffefff7g11/7",
  "g13/ag53/bg29/eg29/eg84/eg28/eg198/effffeg54/eg17/ag16/ag17/beffffedg23/"]

/-- Packed bitset 63 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask63 : Nat := sunMask% [
  "ffeg35/cg23/eeffffdffffffbg29/bffffdg11/dg180/eg26/dff7g20/effffffff7g47/7ffffffffdg50",
  "/6g16/afffff37g40/aag53/eg17/bg41/bfffffeg64/7g35/cg17/dfffef66ffffd7g10/efffff7g23/cg",
  "33/ef6g35/eeg20/efabg11/bg38/ag17/dfdg42/bg29/bg287/eg142/eafffffeg35/bg472/eg65/dg35/",
  "efffffeg11/dg11/1fffffffffeg29/efffffffeg17/dfffffffffcfdg41/cg108/7g47/7g53/7fffff7ff",
  "fff7g17/bffffffffbffbg10/3g47/3fffffffffbf7g27/ag25/bfffffeeg38/effeg38/bg29/aff3fffff",
  "7ffcff7g26/bfffffcffeg77/eg14/bffffffffeffeg35/cffeg23/eg14/dg11/dg443/bg13/7g27/dg13/",
  "bg47/bg72/3ffffffffeff7g26/bg41/affffffff7g11/7g112/bg39/eg59/efffffffdg11/dg207/eg59/",
  "eg53/afffffdg23/"]

/-- Packed bitset 64 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask64 : Nat := sunMask% [
  "ffcg35/cefffffeg16/eeffffdfffffeag29/bffffcafffffbffffdg11/ebg164/7ffcffffffff7ff5g14/",
  "6ff5g14/7ff7g11/cfffffcfffffeg23/eff7ffffffff7ffffffffeg49/eeg16/afffffbg11/eg29/abfff",
  "feafffffag26/3f7g12/eg14/7ffbffffefff6g11/efefffffffff6fffff2feaffeffeg32/6f6effff7fff",
  "ffffffeffeffffffff6f5g21/6f66g10/cfff7g13/d5ff6f66ff7f54ffeffcg10/7g15/efffffffcfffff6",
  "fffff7g12/4ffffffffef4g23/66g10/e6ff7ff7ffffffffbfffffefabffff7ffffff3ffffddffffbbg20/",
  "afeaffafafffff77ffffffffaf82g23/dg17/bfffff7g17/7fffff3fffff7g17/bg17/3g11/bg17/9g154/",
  "ag23/77g17/6g10/b7ffffaeffff77ffffeg11/7g17/b7ffffeeffff6eg17/6g34/eeffffeg23/bfffffaa",
  "g16/eg24/bg40/dg11/ddg22/ddfffffdg10/ddg10/ddg40/dg24/dg32/7f76ff7f6fffffdcff7ff4g16/6",
  "6ff7g14/effff7eg17/7fffffeffff6eg170/7f8fffffffff7g19/abffffffff7ff7g22/dg35/efffffebf",
  "fff6fffff57ffffffff7f13ffffffffafdg11/dfffffffffefcfffafefffffefffeg11/bfdfffffefffefd",
  "fffffdg35/cfffffeg54/7fffffbg29/bfffff7fffff1g11/bg17/bg17/5g11/5g10/9g11/ddg10/5cff7f",
  "f7fffff6ffeff4g14/6ffaffffffffbff9ffffdfffff3bg20/bffbff3fbag14/3f1fffffffffbf1g24/eff",
  "afafffffffffeffcg10/9fffff66ffff76ffffecg10/3bg14/afa7g10/7ffffffdg20/bg23/eff4ffaff3f",
  "ffff5ffeff4ffffffffeffdfffffbffffffffbfffffeffcfffffag29/eg17/0ffffffff3f5g11/ddffffff",
  "ffef44ffbf7fffffe6ffeff4ffffffffefe7ffffffff6f54ffffd5ffeffcg20/3ff7ffefceff7f6effffd5",
  "ffffffff2f64g296/7g11/7ffdg14/7ff7ffffffff7g23/7ff5g44/7ffffffff5ffffffff7g11/bg13/5cg",
  "14/2faffffff7ff7g11/bf8fffffffff7ffcg10/cg21/3fbg17/77g20/6g32/3ffffffff6ff6ffffffffag",
  "11/7fffff2g14/eg14/3ff7ffefffff2ffafffff7ffffffff3ff3g40/a3ffffd7g17/5ffff73ffff7fffff",
  "f5fffffdfffffbg16/b3g10/2bg26/eg14/cg14/effbfffffdg14/effffffffaffffddffffd8ffefdg24/b",
  "fffffbg20/efdg11/9g11/5dg16/bffffffdg17/7ffff3fffff57g16/bg18/3g10/3bffff75g10/13fffff",
  "fffeg23/eff7g11/7g14/bff7ffeff7ffffffffeg14/bg14/bff3ffffffffaffbfffff7g20/"]

/-- Packed bitset 65 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask65 : Nat := sunMask% [
  "g38/dg23/efffffdfffffeag34/cag22/ebg227/eg35/eg88/efffffbg41/afffffeafffffbg56/7g11/7g",
  "29/2ffaffeffeg86/6feeg10/dfff7g13/dfff6feeffffdeg40/cfffffeg53/eg15/7g17/efabg16/dffff",
  "fbbg20/efeaffefeg15/bfaag71/bg23/bg29/bg274/bfffffeeffffeeg17/eg35/eg34/bag251/eff7fef",
  "ffffdfff7g19/eg267/7g25/dg42/bg20/7ffbg32/efffffafeg23/dfffffefffeg43/cfffffeg102/bg11",
  "/bg82/deg32/6ffeffffffffbffbg10/bbg20/bffbff3fbbg53/effffeg23/dfffffeeg10/eeg28/ag69/b",
  "g41/bg14/bg80/efceg28/eg11/dg12/eg20/3fffffffdffffffeg14/3ffeg326/7g11/7g89/7g41/2faff",
  "fffffff7g13/eg12/eg10/eg21/3fbg81/7g29/6g44/ag14/7ffbg40/afffffdg77/ag90/ag11/ag35/bg1",
  "49/bg17/bg32/eg35/eg41/bg11/ag29/"]

/-- Packed bitset 66 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask66 : Nat := sunMask% [
  "ffeg35/cg23/eeffffdfffffebg34/deg10/dg11/eg165/7ffeg11/7g14/7ff7g14/7ff7g47/eg11/7ffff",
  "ffffeg49/eeg16/afffffbg41/ag54/eg22/eg35/ebfffffeg40/7g23/7g21/6f66g10/cfff7g13/dfff6f",
  "66ffffdfffeg13/7g23/cfffff7fffff7g12/6ffffffffef6g23/66g10/e6ff7ff7ffffffffbfffffefabg",
  "11/3g32/afeeffafbfffff77ffffffffaf86g47/7g23/3g23/bg202/ag23/77g17/7g10/bg17/eg11/7g17",
  "/bfffffeeg23/eg71/ag514/eg29/ag35/dg35/efffffefffff7fffffdg11/1fffffffffag23/efffffafe",
  "fffffeg15/bfdfffffefffeg43/cg60/7g35/bg11/3g11/bg35/7g22/bg23/5eg11/6fffff7g14/6ffefff",
  "fffffbffbffffdfffff3bg28/bg15/3f1fffffffffbf3g24/effafeg23/9fffffeefffffeffffeg27/ag13",
  "/7g27/bg26/6ffaffffffff7fffff7ffffffffeg17/bg14/ag47/6g32/effeffbffffffffeg26/effeg11/",
  "eg50/2ffeg296/7g11/7g17/7g11/7g71/7ffffffff7ffffffff7g11/bg13/7g15/7fbfffffffff7g61/bg",
  "17/7g63/7ff7ffffffffbg17/6g14/eg14/3g20/7ffffffff3ff7g40/efffffdg77/3g27/eg14/eg38/eff",
  "ffffffaffffdffffffbg56/efdg11/bg11/7g47/3fffffdg47/3fffff77g10/97ffffffffeg23/eff7g11/",
  "7g20/eff7ffffffffeg14/bg14/bg11/ag29/"]

/-- Packed bitset 67 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask67 : Nat := sunMask% [
  "g315/7g17/7g17/7g59/7g76/afffffbg41/ag72/bg41/bfffffeg34/7g29/7g23/e6g10/dg17/dfffff76",
  "ffffd7g16/7g23/cfffff7g27/ef6g23/eeg26/bfffffefabg22/bg27/afbg17/dg42/bg29/3fffff7g281",
  "/eg106/eeg34/eag514/eg29/eg35/dg35/efffffefffff7ffffff7g10/1fffffffffag23/efffffafeg21",
  "/bfdfffffefffefdg41/cg66/bg29/bg11/3g47/7g22/bg23/dffffff7g11/7g26/bffbffffdfffff3g27/",
  "bfbg17/1fffffffffbf3g24/effafeg23/9fffffeeg38/ag13/7g27/bg23/eff6ffaff3ffffffffeff7fff",
  "fffffeg17/bfffffeffeg86/effeg14/eg35/effeg383/7g35/7g53/7g20/bg31/bg21/bfbg47/bg72/3ff",
  "ffffffeff7g26/bg41/affffffff7g52/eg71/bg11/3g27/eg53/effffffffeffffdfffffffffeg209/eg2",
  "3/eg35/eg41/bg11/ag29/"]

/-- Packed bitset 68 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask68 : Nat := sunMask% [
  "g315/dg17/dg29/eg11/eg23/eg143/eg62/7g11/7g23/6fffff2ffeffeffeg32/7g56/eg29/dfffffefff",
  "ffdg116/7g11/bfffffeg20/dg32/eg362/eg65/eg59/eg35/eg554/7g89/7g41/bg23/bg260/dff7g29/7",
  "g11/bg41/3g56/eg17/dg17/eg11/eg47/dg47/dffbg14/dg26/bg95/effcg26/eg11/7ffdg11/cg20/3g2",
  "0/dffffffff7g329/7g11/7g26/dg62/7g41/7g35/7ffdg32/3g86/eg20/7fffff6g14/eg26/6g86/dg23/",
  "dg92/eg32/efffffdfffffeg191/dg44/eg35/eg41/bg11/ag29/"]

/-- Packed bitset 69 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask69 : Nat := sunMask% [
  "2f802f6fc46fffffff22aa2fffffff288fff28802ff8806fffffffaf806f66c4ff75f5ff2f802f6fcfff30",
  "802fffc46fffffff26f72faf88af26a62f34f8afffffff22a22fa8ffbf7fdf3f2fef3fffffffaaefbf69cf",
  "3f2acf3f64cf7ff0cfffffffffafcf7f6fcfff64cfff2fcfbf64cfff60ff3f6fcf7fffffff36ef3f21cf3g",
  "13/e8cfff22ef3fa0ff3fff846fafd52g13/e1852fa98f2fac8caff084fffffffff1f57fe6c4g10/8cffff",
  "ffffa0842fefc46fffffffa6a72ff1f42fa2a62fa4f52feccfffffffffa0ff2faf88ag13/aaaaafe98cafa",
  "88fafe888aff888effffffff888efeeccffefccefbfc8afeccfffaff8afefecefffffffaeefafa9a8afaaa",
  "eafefffaff9dbffaaaaafaaffef2f80afafd0affffffff6eeefffffff289fafa888aff0a4effffffff191f",
  "f66f4ff74c4ef2ff0ffecceff3191bf6fc6eg13/edfcef22a2efacf8afe888ff33b3bff0ffaf2f946faff2",
  "6fffffffaaaaef63847ffa8f6ffa8f6ff280efffffffb3917f6fc4ff66e66faf88efffffff3688ffefccef",
  "ffffff36f76f2f807f32a36f26f06fffffff22f26fa2ff6faff02ffff0ffffffff22fa2f71f43f28ffff20",
  "f02ff0f06fffffffa0f0ef66f4ff64f6ff2ff02fe4f7ffa8f8af7ff56g13/e1f02f66f66f24f02feff8ff2",
  "2f22fa0ff2f2f82ffafc02fffffff22aa2f63af2f698f2f22e22g13/a0a86f66c4ff65c47f2fa22f64c6ff",
  "20a07g13/26a72f21802f22a22f75f57fea98ffaaafffe4ff6f2f912f2fd12fffffffaabbaf61f52ffffff",
  "f62b32ff09f6fffffffaff1ff66d5ff74d56f2f953fffffff60992f7fd56fffffff2ef72f21913f66ffef2",
  "ff12fecdfff22f32fa0ff2f7fc46f3fc1afffffff32aaaf71842f7cffef35913ff1c06fffffffb4806ffff",
  "fff74d4ff3f9f3f76c6ff31823f7fd57fffffff37b73f33802f76e66f3ff22ff888ff32f22fb0ff2f2ff82",
  "fafcf2fffffff2baa2f698cafefcfeffffffffa886fffffffa88a6ffeccff7dfd7f6f88ff6cceffffffff6",
  "fcc6fffffff2eaf6f29882f2aaa2f2cf82fe888ffabaaafecff6fffffff3fd13fffffffbbbbbf75953ff99",
  "f3f39913ff191g14/7fd5ff75f5ff3f917f75d7ff31d13ffffdffffffff37f73ff9b9bf33b3ff35f1fffd9",
  "9fff7b33fb1ffff6f883f2fcf2fffffff22fa2fef8caf288f2f20c8aff1806fffffffa0986f66cfff64c46",
  "f3f913f66f6ff22a2afefc4ffffffff3fb73f23fa2ff2a22fffffffe888ffffffffefff2fbf88afbfd8aff",
  "fffffbbaaaff98daff98fefbbaaaff988ffffffffb988efffecfffdddfffffffffdceffbfaaafffceeffff",
  "fffbfffafb988efbffaafbffaaff988ffbbabefb9ffaf2fd12f2fd12fffffff3bfb3f69f52fecdfef2ad12",
  "ff8d56ffffffff9d57fffffff6cd57f3fd12fffffff28df6f6fd56fffffffaeffaf3bf32f6ef76facf12fe",
  "8dfff2af36fafff2f2fc0ffffc02fffffff22eaff61c42f2acf2fa2c0aff2c06g13/66efff64e46fffd57f",
  "64c6ff20c0afeffceg13/21c22f6ae22f24f02fe8c8ffffffffa0ff2fbf91bfbfd1bfffffffbfbbbff1f5f",
  "fbbffbffffffff3bg10/191fff7d5fff5d5ffbfd1bff5dfffb191bfffd5fffffffff7b7ffb9f1bfb3b7bff",
  "5fffffbfbffbbb3bff5ffff7f802f2fc02fffffff22aa2f61842fefcfef20802ff6efeffffffffaaaef66c",
  "4ff64f66faff0af64cfff20f02f6fc46fffffff26b72f21902f22a32fbcf8afe888ffffffffa0ff2f6f802",
  "f2fc02fffffff2baa2fe98caf2aaf2f2f806ff8806fffffffb9917f6fe4ff7cc4ef2fac6fecc6ff28802f6",
  "fc66fffffff2ea72ffffffffabaeffcf02fe8a8ff2fe22fa8ffafbff13fbfd13fffffffb3fb3fff953fbb9",
  "f3fb3b13ff3917fffffffbb99fff7f7fff7d57fbf91fff7f7ffb3933fffdf7ffffffff7b73fffffffb3b3b",
  "fbff9bffbfdffb3bf3fb3ff3f7fd57fffdf2g13/61c42f298f2f22a22ff8c8efffffffa0886fffffff65c4",
  "6fff913fe4ceff20802fffc46fffffff36a72f21806f22b22f24f42fffffff2fa2afa0ffbf2fa0afafc0af",
  "ffffff23faaf7395bf6f8faf2082aff283efffffffa88fef66d4ff64ccef2f88ef64cfff2080afffd5g14/",
  "2182af66a2af64f6efe888ff22a2afa0ffafff90afffd0afffffffffbeffff94ffffdfffff98g16/98efff",
  "d4fffff4efff90affff6fffff8afffd4efffffffffbfafffffffffb2affff4afff99ffffb3efffffaf3fd1",
  "7f7fd57fffffff3ffb7fffffff39dfff35ff7ff3f37fffffffb1d1ff77f7ff7dd57f3fd17ffddfffffffff",
  "7fd5g14/71d17fb3f3ff3ff37ff9dfff33f37fbfffffaf88ag13/afaaefe98fafa88fefa8f9aff98afffff",
  "ffff888efffcfffecfcffffaaafecceffaf8aefefccefffffffaeafafa988afaaabefbdf9bfe8c8ffffeaa",
  "faaffaf2fa33f2fe22fffffff33bb3ff1d53f799f3f21842ff1846fffffffab806f67c4ff65d46f2f8f2ff",
  "5c6ff25882f6fc46fffffff2fe72ff1c02f23e2ff2ff06fe988ff2fe2ffe5ff7f3fa03fffc02fffffffbaa",
  "aef75a42f3f8f2f74c6fff0ef6fffffffb999ff76c4ff74e56fffe46f74c7ffb888af7fc46fffffff37b73",
  "f31913f32a26f74f46ff89fff3ea22ff0ff2fbffbbfaffeafffffffeefeefffffffafdfafa898eff898eff",
  "fffffb999fffedcffecdcefaf98afffffffa8b8afefdcefffffffffbfbff998afaabaaffefaafffffffaab",
  "fafafffaf3ff13f2ff2afffffff2bff2ffffffff9ff2f21f02ff9faefffffffa1ff6fefffff75f57f2ff02",
  "f65f6fff1f02f6ff46fffffff37f7bffffffff7f26f2ff02feff8ff27f22ff3ff2f2f8f3f2fcf2fffffff2",
  "2af2f618f6f288f2ff2af3ff08f7fffffffa08f6fffffff74cf6fffffff7ffffff08f2f6fdf6g13/af8f2f",
  "2faf2f24ff2fe88fffffffffe0ff3f"]

/-- Packed bitset 70 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask70 : Nat := sunMask% [
  "2f802f6fc46fffffff22aa2fffffff288fff20802ff0806fffffffaf806f66c4ff75d57f2f802f6fcfff20",
  "802fffc46fffffff26f72faf88af22a22f24f02fffffff22a22fa8ffaf3fdf3f2fcf3fffffffaaefbf61cf",
  "3f28cf3f64cf7ff0cf7fffffffafcf7f6fcfff64cf7f2fcf3f64cfff20ff3f6fcf7fffffff26ef3f21cf3g",
  "13/e8cfff22ef3fa0ff3fff842fafc42g13/e1842fa88f2fa88caff084ffffffffb1f57fe6c4g10/8cafff",
  "ffffa0842fefc46fffffffa6a72ff1f42fa2a62fa4f42feccfffffffffa0ff2faf88ag13/aaaaafe98cafa",
  "88fafa888aff888efffffffa888efeeccffefccefaf88afecceffaff8afefccefffffffaeafafa988afaaa",
  "aafafffaff999ffaaaaafa8ffaf2f80af2fc0affffffff6eeefffffff288fafa888aff080efffffffb191f",
  "f66f4ff64c4ef2ff0ffecceff3191bf6fc4eg13/edfcef22a2afacf8afe888ff33b3bff0ffaf2f806f2ff0",
  "6fffffffaaaaef63846ffa8f6ff28f6ff2806fffffffb3917f6fc4ff66e66faf88efffffff2280ffefccef",
  "ffffff26f76f2f806f22a26f26f06fffffff22f26fa2ff6f2ff02ffff0ffffffff22fa2f61f42f28ffff20",
  "f02ff0f06fffffffa0f06f66f4ff64f4ff2ff02f64f6ffa8f8af6ff46g13/21f02f66f66f24f02feff8ff2",
  "2f22fa0ff2f2f80ff2fc02fffffff22aa2f63af2f288f2f22a22g13/a0806f66c4ff64c46f2fa22f64c6ff",
  "20802g13/26a72f21802f22a22f75f57fe888ffaaafffe4ff6f2f912f2fd12fffffffaabbaf61f52ffffff",
  "f22b32ff09f6fffffffaff1ff66d5ff64d56f2f912fffffff20912f6fd56fffffff26b72f21912f66f76f2",
  "ff12fecddff22b32fa0ff2f7fc46f3fc02fffffff32aa2f71842f7cff6f31913ff0806fffffffb0806ffff",
  "fff74c4ff3f9f3f74c6ff30802f7fd57fffffff37b73f31802f76e66f3ff02ff888ff32f22fb0ff2f2ff82",
  "f2fcf2fffffff2aaa2f698c2fefcfeffffffff8886fffffffa8886ffeccff7ddd7f2f88ff6cceffffffff6",
  "fcc6fffffff2eaf2f29882f2aaa2f2cf82fe888ffaaaaafecff6fffffff3fd13fffffffbbbbbf71953ff99",
  "f3f31913ff1917g13/77d5ff75d57f3f913f75d7ff31913fffddffffffff37b73fb999bf33b3ff35f1fff9",
  "99fff3b33fb1ffff2f802f2fcf2fffffff22fa2fef8caf288f2f20802ff0806fffffffa0806f66cfff64c4",
  "6f3f913f66e6ff22a22f6fc4ffffffff37b73f23f22ff2a22fffffffe888ffffffffafff2fbf88afbfc8af",
  "ffffffbbaaaff98cafb98fafbbaaaff988efffffffb988efffccfffdddfffffffffdceffbbaaafffccefff",
  "ffffbfffafb988afbbfaafbffaaff988ffbbaaafb9ffaf2fd12f2fd12fffffff3bfb3f69d52fecdfef28d1",
  "2ff8d16fffffffb9d17fffffff6cd56f2fd12fffffff28df2f6fd56fffffffaeffaf2bf32f6ef76f2cf12f",
  "e8dfff2af32fafff2f2fc0ffffc02fffffff22eaff61c42f28cf2f20c02ff0c06g13/66cfff64c46f7fd57",
  "f64c6ff20c02feffceg13/21c02f22e22f24f02fe8c8ffffffffa0ff2fbf91bfbfd1bfffffffbfbbbff1f5",
  "bfbbbfbffffffff3bfffffffffb191fff7d5fff5d5ffbf91bff5d7ffb191bfffd5ffffffffb7b7bfb1f1bf",
  "b3b3bff5fffffbbbffb3b3bff5ffff2f802f2fc02fffffff22aa2f61842fefcfef20802ff2af6ffffffffa",
  "aaef66c4ff64f46f2ff02f64cfff20f02f6fc46fffffff26a72f21802f22a22facf8afe888ffffffffa0ff",
  "2f2f802f2fc02fffffff2aaa2fe98caf2aaf2f2f802ff8806fffffffb9917f6ec4ff6cc46f2f802f6cc6ff",
  "28802f6fc46fffffff2ea72ffffffffaa22ffcf02fe888ff2fa22fa8ff2fbff13fbfd13fffffffb3bb3fff",
  "953fbb9f3fb3913ff3917fffffffbb99fff7f7fff7d57fbf91fff7d7ffb3913fffdf7fffffffb7b73fffff",
  "ffb3b33fbff9bffbf9ffb3bf3fb3ff3f7fd57fffcf2g13/61842f288f2f22a22ff888efffffffa0806ffff",
  "fff64c46fff913f64c6ff20802fffc46fffffff26a72f21802f22a22f24f02fffffff2fa22fa0ff2f2f80a",
  "f2fc0afffffff22faaf7195bf2f8faf2080aff080efffffffa08fef66c4ff64c4ef2f80af64cfff2080af7",
  "fd5g14/2180af22a2af64f4efe888ff22a2afa0ffafff90afffd0afffffffffbaffff94ffffdfefff90g16",
  "/90efffd4ffffd4efff90afffd6fffff0afffd4efffffffffb7afffffffffb2affff0afff98ffffb2affff",
  "faf3fd17f7fd57fffffff3ffb7fffffff39df7f31df7ff3f37fffffffb1d17f77f7ff75d57f3fd17ffddff",
  "fffffff7fd57g13/31d17f33f37f37f37ff9dfff33f37fbfff7faf88ag13/afaaafe98fafa88fafa8f8aff",
  "888effffffff888efeecfffecfcefffaaafecceffaf88afefccefffffffaeafafa988afaaaaafbdf9bfe88",
  "8ffffaaafaaffaf2fa22f2fe22fffffff33bb3f71953f399f3f21802ff1806fffffffa1806f67c4ff65c46",
  "f2f8f2ff5c6ff21802f6fc46fffffff27a72ff1802f23a2ff2ff02fe988ff2fa2ffe5ff6f3f802fffc02ff",
  "fffffbaaaaf71842f3f8f2f74c4fff08f6fffffffb999ff76c4ff74c46f7fc46f74c6ffb888af7fc46ffff",
  "fff37b73f31913f32a22f74f46ff88fff32a22fb0ff2fbff9bfaffaafffffffeefeefffffffaf9fafa898a",
  "ff898efffffffb999ffeedcffecdcefaf98afffffffa898afefdcefffffffbfbfbff998afaabaaffefaaff",
  "fffffaabfafafffaf3ff13f2ff02fffffff23ff2ffffffff9ff2f21f02ff9f8efffffffa1ff6fefffff75f",
  "57f2ff02f65f6fff1f02f6ff46fffffff37f73ffffffff3f22f2ff02feff8ff23f22ff3ff2f2f8f2f2fcf2",
  "fffffff22af2f618f2f288f2ff2af2ff08f6fffffffa08f6fffffff64cf6fffffff6ffffff08f2f6fcf6g1",
  "3/2f8f2f2faf2f24ff2fe88fffffffffa0ff2f"]

/-- Packed bitset 71 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask71 : Nat := sunMask% [
  "g43/ag10/efffff7g17/7ffffffag16/eeg11/7fffffeg10/72g28/eaffff6g11/effffffbg10/efffff7g",
  "18/efffff2g16/76ffffeg17/eafffff2g35/7g11/efffff2g11/7fffffeg23/6g17/6g23/eg40/eg11/ea",
  "g17/eg23/effffeg17/efffffefffffefffffeffffffbfffffbg70/7g17/efffff7g23/efffffefffffeff",
  "fffefffff7g30/bfffff7g11/bfffff3g16/7g23/77g16/7fffff7fffff77fffff7g41/eg17/efffffeg10",
  "/eg23/eeg34/eeffffeeffffeffffffeg34/6g35/7g17/7fffff7g17/efffff7fffff7g48/bg16/6afffff",
  "ag10/efffff77g23/3g28/6g11/eeffff7g30/ag23/7g11/7g23/efffff3g41/bfffff6g53/eg17/eg17/e",
  "g35/bfffffefffffag35/bg17/bg77/bg46/eag16/eafffffbg11/7g22/eeffffeg23/eg17/eag53/bg95/",
  "bg29/bg23/bg118/efffff77g10/ebfffff2g16/76g16/efffff76g22/6fffff7bffffefffffebg41/7g17",
  "/3g59/7g11/3fffff7fffffbfffffbg28/eag17/afffff6g11/eg28/66g16/7fffff6fffff6ffffffeffff",
  "fbg52/6ffffffeg16/7g17/eeffff6ag35/efffffaffff7g30/bg41/7g53/3g11/bfffff3g34/e7g10/eg1",
  "7/e6g29/3g17/6ffffeffffff6g334/7g41/77g46/7g18/bfffffbg28/efffffeg18/bg11/eg22/eeg23/e",
  "g11/ag11/ag59/3g40/77g16/6g12/3ffffefffffeg36/ag17/eg23/6g17/eg35/6g11/bg52/eg47/eg29/",
  "eg83/eg23/6g23/7g17/efffffeg36/bfffff7g11/ag17/6g29/bg35/6fffffbg16/"]

/-- Packed bitset 72 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask72 : Nat := sunMask% [
  "g54/efffff7g41/eeg17/eg11/7g28/efffff7g11/eg17/efffff7g18/efffff7g17/6ffffeg120/7g94/e",
  "g42/eg22/efffffeg11/eg131/eg11/eg11/7g36/7g34/7g23/77g22/7g12/7g76/eg65/eg47/6g53/7g23",
  "/efffff7g71/7g23/77g23/7g46/7g30/eg35/7g23/eg53/6g71/eg281/7g437/eg46/7g263/67g22/6g11",
  "3/eeg41/eg10/7g72/7g71/7g35/7g10/eg17/eeg29/7g22/eg383/77g46/7g263/77g119/eg166/eg137/",
  "7g90/7g29/6g65/6g22/"]

/-- Packed bitset 73 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask73 : Nat := sunMask% [
  "g103/eg17/eg11/6g46/eg17/efffff7g18/efffff7g17/6ffffeg24/6g95/7g17/6g76/eg42/eg22/efff",
  "ffeg11/eg101/eg29/eg11/efffffefffff7g36/7g34/7g24/7g16/7g11/77fffff7g76/eg71/eg119/eg1",
  "1/7g65/7g23/77g23/7g28/7g17/7g30/eg35/7g77/6g71/eg17/eg227/eg59/eg376/77g10/eg23/76g16",
  "/effffff7g22/eg11/efffffeg179/eg65/e7g28/7g65/6g41/eg53/7g72/7g71/7g34/e7g10/eg17/e6g4",
  "7/6ffffeffffff7g334/7g41/77g137/eg47/eg142/7g60/eg41/7g53/6g250/7g23/7g66/7g29/6g65/6g",
  "22/"]

/-- Packed bitset 74 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask74 : Nat := sunMask% [
  "g43/bg89/3g64/efffff7g41/7fffffeg78/6g11/7g29/7g137/eg124/7g17/eg29/eg54/bfffff7g17/3g",
  "16/7g24/7g35/7g76/eg113/6g77/eg77/7g17/efffff7g71/7g30/eg23/7g11/7g29/3g47/6g71/eg101/",
  "bg143/ag23/bg35/eg197/bg29/bg142/eg24/3g16/77g16/effffff7g22/eg60/7g77/7g17/7g11/bg28/",
  "eeg23/6g11/eg46/7g84/eg35/efffffbg77/bg41/7g71/3g34/eg29/eg53/eg456/bg34/eg30/eg22/eeg",
  "23/eg83/bg161/7g304/7g23/7g66/7g29/6g88/"]

/-- Packed bitset 75 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask75 : Nat := sunMask% [
  "g133/7g34/6g29/efffff7g47/eg78/eg41/7g137/eg124/7g47/eg23/7g36/7g34/7g23/77g35/7g76/eg",
  "113/6g35/7g17/7g23/eg77/7g23/77g23/7g46/7g30/eg23/7g11/7g23/efffff7g47/6g71/eg245/eg59",
  "/eg370/eg24/7g16/77g16/eg29/eg222/6g11/eg28/67g22/eg78/eg35/eg125/7g71/7g34/eg29/eg53/",
  "eg491/eg629/6g23/7g66/7g29/6g88/"]

/-- Packed bitset 76 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask76 : Nat := sunMask% [
  "fff66fffc66ffffffffeee6ffffffff98fffffb26ffce76g11/eff6e7g16/cg30/befffb77ffffafffffff",
  "ff2a66ff9ffffffffbf7fff3g19/6acfff6fdf7ffccfffffffffefcf7f7g17/76cffff4ff7g13/76ffffe9",
  "g16/eacfffe2ff3g10/66fffd5g15/dd57ffdcfffffdceff6e7g17/7g21/4cf6g14/6e77ffdfdfff7f66ff",
  "5f57ffecg10/dffffffbag14/eabaafffffffffefffefbaaffeefeffffffffeefeffeeeg38/efefafebfbe",
  "fefafbfffffbffbfbfffffffffaffffffeaafeffaeffffffffeeeefffffff6ffffffffbaff7eg34/efeg26",
  "/efffeg10/abfeeeg17/b7fffff77ffffffffbfbff77d57fffdfffff9f7ff7d5fffffffff7df7f7ff7g21/",
  "799g14/77f77ffff9fff3b37f77f37ffffffff7f7g11/aaffffcffffffffeefaaffdfdbfeffffffffaaffe",
  "ffefffffffeeffeffefeg15/cg28/edffefeffeeffdf8bfeff8ffeefeeffdffbffff3fffff33g13/63ff2f",
  "ffffff6ff32g17/6g26/3f17g20/bf9af73f33ffffffffbf9ffeafffffeffeffff77f6fd12fffffffffbba",
  "f6ff56fffffff6fb32fffdf6fffffffefffff7ff7g22/dd6g13/7ff72ffff9ff6ffffffff13fefdfff6ff7",
  "2fffffefffefefffe3affffffffaaaaffffffffeffffffbf3ff7e76g32/7f7ffffa37g14/7b73ffbfbffff",
  "e6effff23ffbaefff2fe2ffeffffffff7fffdf2ffffffffbbfaffbffafffdg11/df6g11/7ffeg17/eg23/e",
  "bffff9ffafffff6ffdfffffb9g10/cffefffffffffd9bffffffffbbbbffdddbff99fffff99bffdddg39/9d",
  "9g18/bff9f9bffbfffffff9ffffddffffbfbff9ffffffbaff7fdfffffffff7afafffffeff799fffffd8fff",
  "5d5g32/76f6fffab3g21/bfbffffb2fffffffffaf8g17/bbfffddbffffffffbbbbff9ddbff9dfffffbbbff",
  "fddg10/dg22/ddfffffbg19/bffbfffffffbbfffffbffffffffbbfffffffbffff73fffd5fffffffffbff3f",
  "fdf5bffddg10/dd57g38/9df7g20/bffbffff77ffff5bffbdffffff77fffffbfffe2ffffc23fffffffebea",
  "ff61c62febefffeff3fff7cf6g13/77eg15/75c7fff5c3eg19/e9fbaf7bff3f7fff7fefceg12/bfffb3bff",
  "fd5g11/bbff3f5fffbg24/dg22/5dffff1d1g15/7g12/bfbffffffffbfbfffbb7bffdffffffa2g14/6eeff",
  "f6dccg11/0fff6g11/eeffffefeg21/4f1g21/9f9ff73e3fffdf8ffeac8fffffffffcffffffeaaf6ff42ff",
  "fffffebafaffbeeafebafff6fd46ffdfdefffffffffdfffffe6g16/e7fffdc76g32/df83fefa9ff6fee2ff",
  "9ffaffffbbg16/bbffff53ffbfffffff13ff7f57g14/7f7g21/3f37g26/7f7fffff9bffbfdfff7g34/e1cf",
  "af799fff6fbaaffccdefffffffe6cg45/76bfefe9fbef67feff7ffdbfffffff6ffeaff9g151/7efffd1ag1",
  "5/d7g10/99g23/7g17/7fffff9eg15/bfafffffffffbbefffffffff9ffffff7ffffffeffff37f7ff77ffff",
  "fff7ffbffffffff79g47/dg29/9f9fffff3ff7fff7fffffff73f77fffffffffaaag13/efaeeffddfbfedcg",
  "10/ddg10/effeg20/cceg21/eafafeffbafffbbfffdfdfffec8fffffffffeffafffb73f6fe22g14/bd53ff",
  "99fff7fb42ffdd57fffffffffcfeg20/dcefffdcdeg13/6fe73ffbf9affbe2ff7ff37ffbaag16/a3bfffc5",
  "effffffffaabeff7efafff8fffffd7g21/7e7g15/4e7ffffabeg14/7f7bffdfdfff3a3eff5f5fffa9g18/b",
  "bfeffeffffffffeefeffffffffefdfffef99fffeg12/dffffefeg21/cfdg16/bfbffdfdffefbfbffffabff",
  "fffffeabfbfffffbffffb3f7fffbffffffffbg11/9g11/dg11/7ff7g19/77f7g20/77f7bffffffff7f77f7",
  "ff13ffffffff7f73ffbffbfffff7g14/efffff1ff6g11/3fffff7ffffffff6ff6g26/0ffeg23/afffff2ff",
  "5ff7ffag11/8ffbf"]

/-- Packed bitset 77 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask77 : Nat := sunMask% [
  "fff66fffc66ffffffffeee6ffffffff98fffffb26ffce76g11/6ff6e7g16/cg30/befffb77ffffafffffff",
  "ff2a66ff9ffffffff3f7fff3g19/6acfff6fdf7ffccfffffffffefcf7f7g17/76cffff4ff7g13/76ffffe9",
  "g16/eacfff62ff3g10/66fffd5g15/5d57ffdcfffffdceff6e7g15/7f7g21/4cf6g14/6e77ffdfdfff7f66",
  "ff5f57ffecg10/dffffffbag14/eabaafffffffffefffefbaaffeefeffffffffeefeffeeeg38/efefafebf",
  "befefafbfffffbffbfbfffffffffaffffffeaafeffaeffffffffeeeefffffff6ffffffffbaff7eg34/efeg",
  "26/efffeg10/abfeeeg17/b7fffff77ffffffffbfbff77d57fffdfffff9f7ff7d5fffffffff7df7f7ff7g2",
  "1/799g14/77f77ffff9fff3b37f77f37ffffffff7f7g11/aaffffcffffffffeefaaffdfdbfeffffffffaaf",
  "feffefffffffeeffeffefeg15/cg28/edffefeffeeffdf8bfeff8ffeefeeffdffbffff3fffff33g13/63ff",
  "2fffffff6ff32g17/6g26/3f17g20/bf9af73f33ffffffffbf9ffeafffffeffeffff77f6fd12fffffffffb",
  "baf6ff56fffffff6fb32fffdf6fffffffefffff7ff7g22/dd6g13/7ff72ffff9ff6ffffffff13fefdfff6f",
  "f72fffffefffef6fffe3affffffffaaaaffffffffeffffffbf3ff7e76g32/7f7ffffa37g14/7b73ffbfbff",
  "f7e66ffff23ffbaefff2f62ffeffffffff7fffdf2ffffffffbbf2ffbffafffdg11/df6g11/7ffeg17/eg23",
  "/ebffff9ffafffff6ffdfffffb9g10/cffefffffffffd9bffffffffbbbbffdddbff99fffff99bffdddg39/",
  "9d9g18/bff9f9bffbfffffff9ffffddffffbfbff9ffffffbaff7fdfffffffff7afafffffeff799fff7fd8f",
  "ff5d5g32/76f6fff2b3g21/bfbffffb2fffffffffaf8g17/bbfffddbffffffffbbbbff9ddbff9dfffffbbb",
  "fffddg10/dg22/ddfffffbg19/bffbfffffffbbfffffbffffffffbbfffffffbffff73fffd5fffffffffbff",
  "3ffdf53ffddg10/dd57g38/9df7g20/bffbffff77ffff53ffbdffffff77fffffbfffe2ffffc23fffffff6b",
  "eaff61c62febefffeff3fff7cf6g13/77eg15/75c7fff5c3eg19/e9fbaf7bff3f7fff7fefceg12/bfffb3b",
  "fffd5g11/bbff3f5fffbg24/dg22/5dffff1d1g15/7f7g10/bfbffffffffbfbfffbb7bffdffffffa2g14/6",
  "eefff65c4g11/0fff6g11/eeffffefeg21/4f1g21/9f9ff73e3fffdf8ffeac8fffffffffcffffffeaaf6ff",
  "42fffffffebafaffbeeafebafff6fd46ffdfdefffffffffdfff7fe6g16/e7fffdc76g32/df03fefa9ff6fe",
  "62ff9ffaffffbbg14/bfbbffff53ffbfffffff13ff7f57g14/7f7g21/3f37g26/7f7fffff9bffbfdfff7g3",
  "4/61cfaf799fff6fbaaffccdefffffffe6cg45/76bfefe9fbef67feff7ffdbfffffff6ffeaff9g151/7eff",
  "fd1ag15/d7g10/99g23/7g17/7fffff9eg15/bfafffffffffbbefffffffff9ffffff7ffffffeffff37f7ff",
  "77fffffff7ffbffffffff79g47/dg29/9f9fffff3ff7fff7fffffff73f77fffffffffaaag13/efaeeffddf",
  "bfedcg10/ddg10/effeg20/cceg21/eafafeffbafffbbfffdfdfffec8fffffffffeffafffb73f6fe22g14/",
  "bd53ff99fff7fb42ffdd57fffffffffcfeg20/dc6fffdcd6g13/6fe73ffbf9affbe2ff7ff37ffbaag16/a3",
  "bfffc5effffffffaabeff7efafff8fffffd7g21/7e7g15/4e7ffffabeg14/7f7bffdfdfff3a3eff5f5fffa",
  "9g18/bbfeffeffffffffeefeffffffffefdfffef99fffeg12/dffffefeg21/cfdg16/bfbffdfdffefbfbff",
  "ffabfffffffeabfbfffffbffff33f7fffbffffffffbg11/9g11/dg11/7ff7g19/77f7g20/77f7bffffffff",
  "7f77f7ff13ffffffff7f73ffbffbfffff7g14/efffff1ff6g11/3fffff7ffffffff6ff6g26/0ff6g23/aff",
  "fff2ff5ff7ffag11/8ffbf"]

/-- Packed bitset 78 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask78 : Nat := sunMask% [
  "g63/7g48/effff77ffffefffffffff7feg14/7g29/eg17/efffff7g18/6fffff6g17/6ffffebg17/bfffff",
  "6g19/5g17/57g10/deg44/6ff6g14/6f77g10/66g43/eg17/efffag14/eg46/efffffebffefefffbffffff",
  "ffbg25/eg11/eg18/eg67/efffeg40/77ffffffffbfffff7f57g11/7g19/7ff7g21/7g16/77f77g10/77f7",
  "7f77g28/cfffffffffefeaffffdg12/ag13/eg24/eg34/effeeffffdfffffdffeefeeg16/73g17/3g29/7g",
  "53/af7ff73g10/dg20/7ff57g11/bf7ff57fffffff7ff73g19/7ff7g50/7ffffffffdffffffff7g20/7aff",
  "ffffffbfeag17/3g38/7f7g27/bfffffff7fffff67ffbfffff6feeg17/7ffffffffbfffffbg32/7ffeg17/",
  "eg29/bffffffff7g47/bfffffbg11/bg74/bg34/7g11/7afeg57/6f7fffag23/bfffffff6fffffffffbfdg",
  "23/dfffffffffbffbffbfdbg80/bffffffffbg34/7fffffffffbffbffff5bg88/77ffff5fffbg25/7g15/7",
  "f7ffffffffeg24/7g23/7ffeg19/ebffag11/7g28/dg15/bfdg99/bg43/eg11/6g23/eg21/7g29/bf7ffff",
  "fffffbg25/7ag11/eg13/6fffeg22/6g17/7ffffffeg43/6ffeeg29/bffff77g32/7f7g21/3ff7g34/dfff",
  "ffdfff7g34/efffbfffffff6ffeeg13/e6g46/76ffffebffff6ffefffffdg173/5eg16/7g11/dg23/7g17/",
  "7g36/eg31/7ff77fffffff7g98/7ff7fff7g40/eefffffbg26/eg23/efeg21/effffffffag37/7ff66g14/",
  "bf57g10/46g40/effffffeg13/6ff77ffbffeffbf6g35/5fffffffffag19/7g21/7f7g15/6f7g33/bf7fff",
  "ff5g29/eg29/dg23/eg50/efffbffffeffffffffeg21/bg47/7g19/7g23/7g15/7f7ffdg45/3ffeg11/3g1",
  "4/6ff7g26/2ffeg29/6ff7ff7g19/"]

/-- Packed bitset 79 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask79 : Nat := sunMask% [
  "fffffffffeg29/67ffff77g16/7g53/77ffffeg11/67g43/eg17/efffff7g18/7fffff6g22/eg24/6g19/d",
  "g15/df57g10/deffff7g39/eff6g16/77g14/df77g40/eag16/effffffeffffffffeffeffefeg42/efffff",
  "eg40/efffffffffefeg18/bg38/efeg86/77f57g11/7ffff7fffffffff7ff7f7ff7g21/7g31/77f77f7g29",
  "/cffffffffeefeaffdfdbg10/eafffffefffffffefffeffefeg15/eg28/efffffefffeffdfeffffffffeef",
  "eeg32/7ff7fffffff7ff7g45/7ff7g28/77g47/bffff57g10/73g22/7g59/d7g10/77g17/affffffffbfea",
  "g17/bffff76g32/7f7g35/6eg14/6fe6g17/bffffffffbffbffbffbg32/eg17/eg41/dg184/7afeg57/ef6",
  "fffag31/6g35/dfffffffffbffbff9fdg12/bffffdg72/bg34/dfffffffffbffbffdfdbg16/57g76/5g11/",
  "77g17/bg13/e9ffag17/eg32/dffffffffeg19/efffeg194/efffffdg13/6g23/eg21/6g29/bf7g48/effb",
  "feefffffff6ff46ffffdeg16/7g17/7g39/dff7fffffff6ffe6g34/53g16/57g14/7f7g21/bg47/7g34/ef",
  "ffbfffffff7ffeeffffdefffffffeeg46/7fffefefffefeffeff7ffdffffffff6ffeg314/7g98/7ff7fff7",
  "ffffffff7f77g25/effeefffffbg26/effeg20/cfeg26/efffag40/eag14/bf73fffffff7ff42ffff57g11",
  "/eg43/6ff77fffffaffbf6g35/dfffffffffafffff7g35/7f7g15/4f7g33/bf7fff5fdg29/eg26/effdg23",
  "/eg50/efffbffffeffffffffeeg20/bg44/7ff7g20/7g22/7g15/7f7ffdfffffffff7ff7g26/efffff1ff7",
  "g11/3g14/eff6g26/2ffeg29/7ff5ff7g19/"]

/-- Packed bitset 80 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask80 : Nat := sunMask% [
  "g43/eff7g14/6g49/bffffff7g14/afe7ffbg175/d7g10/ceffeg41/eff6g22/dg12/7g40/abg16/ag15/e",
  "g50/affffbeg26/ag23/efeffffffff6ffffffffbbg38/efeg86/77fdg15/7fdfffffffff7ffff7g24/7g2",
  "5/dfff7fffff7g40/eefaag20/effefffffffeefffffeg17/eg28/efffffefffeffffdfffffffffefeeg31",
  "/efffbfffffffeffbg47/b7g28/b3g46/bbf7ffdffffffff7ffbbg19/7g41/7fffbffff9g11/dffffffff7",
  "g30/afaaffffffffeffffffff3ff7ff6g59/bffffbfffffeeg14/2feg27/bffbg38/eg17/eg59/eg25/bbf",
  "fffdbffbfffffff9bffffdg39/bfbg23/9bffbg20/bffbg22/7afafffffffffbfffffff8fff7fdg32/7fff",
  "fffafbg29/bg45/bfbbffbfdfffbfffffffbbg65/bg10/bbg14/bffffffffbg20/bff3ffffdbg16/d7g65/",
  "bfffff7ffffdg12/7fffffbg19/ebfeffeffeffebfffffffbffffffeg40/beg19/effbeffbffbg23/bg164",
  "/efffffffeg11/afff6g17/efeg53/bg44/efffeffbfeffebg13/deg16/eg59/d7g14/bg25/bfffffd3ffb",
  "fffffff97ffffd7g14/7g23/bfbg45/7g34/e7ffeffbffff6ffaaffefdefffffffeeg46/7fffefeffbef67",
  "fefffffdffffffff6ffebg316/bffffffff7bg79/9fffffbffffff7fffffff7fff7g35/bfeg24/eg25/eg2",
  "4/bg16/dg15/effbg26/bff3ffbffffffffbg61/6fff3ffffffffbfag45/afbeg38/7g17/7fffffffbg18/",
  "bffffdfffbfbeff7fdg39/efeffffffffefffffeff9g23/eg42/bffffdffefffbg13/eaffffffffbg32/bg",
  "23/7ff7g19/77g22/7fffbg11/7ffffd7ffffffff7ff3ffbffbg26/3ffeg11/3g14/6g29/3ffeg29/7g20/",
  "affff"]

/-- Packed bitset 81 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask81 : Nat := sunMask% [
  "g22/7g23/7g71/7g14/3fffffbg176/7g14/eg41/eff6g29/6fffff7g80/eg44/efffffeg26/bg26/eg17/",
  "bg83/bg44/7ff7g11/7ff7g16/7g24/7g29/7ff7ff7g44/eg23/efffffffeg53/efffffefffefffffbg11/",
  "eg31/6g63/7g23/ef7fff3g23/eg23/ef6fffefffffff7fffbg13/efffff7g27/eg13/7fffefffffff6fff",
  "ffffffbfffffff7fffffffffeg20/effeg17/7ff7ff6g41/7g14/7ff7g11/eg14/2ffag26/bg41/eg17/eg",
  "83/bg65/bg26/bffbg20/bffbg23/ag59/6g83/bg20/bg77/bg14/bffffffffbg20/bff7g89/bfffff7fff",
  "ffbg17/bg19/efffff67g17/7ff7g13/77g23/7ffeg19/efffef7bff3fffff7g44/7g53/7g23/7g29/bg28",
  "/eeffff7g18/6g70/7g168/bg47/7g17/7g26/7g35/bffffffff7g34/e7g10/7fffbg13/e6g46/7effffef",
  "ffff67g16/7fffbg239/eg17/eg11/eg23/eg125/7g74/eg23/eg23/effeg35/bg29/7g11/7fffff7g59/7",
  "ffffffffbg47/affeg38/7g17/7ffffffffeg14/7g11/3ffeff7g136/efffbfffffbg17/bg20/bg35/7g22",
  "/77g22/77g11/7g17/7ffbffbffbg26/7ffeg11/3g14/6g29/3ffeg29/7g20/bffff"]

/-- Packed bitset 82 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask82 : Nat := sunMask% [
  "g313/bfd3g14/bfcg29/efffffffffeffeg22/cffbfff2fffff7g14/eg23/afag15/bg19/bg17/ag30/aff",
  "ffaag26/ag23/6feefffffff3fffffbbffbffbg11/3fbffffffff7fffef2ffaffeefeg32/7g24/2ffag19/",
  "eeffef67feg15/7fceffffffff7fdfffffeff7ffeeg35/effffcfff7ffeff7fdg15/7g22/67fa6fffffff7",
  "g12/7fc6fffffffb7f9fffffffff7feg17/bg26/effffff7fdfffffffff7fa2g25/7ffa6f6fffbfeg32/ef",
  "fffff7f3ffbg11/a7g13/2fff2feffcef3fff3g13/bfffffffff6g22/bef6ffdafffffff7fffbg25/7ffff",
  "f6g14/bg14/2fffafafffbf6fffeffffdffffffff3ffbefffffag20/efaeff3fffffeffffffff3ff3fa6ff",
  "ffffff7fbfffffffff6feg17/a7g17/3ffffaaff7ff6g14/2fa2ff7ff3g20/bfafffffeg17/afffffffffb",
  "fafffefeg15/efeg57/eg23/bfbff7ffd3ffbffff3bfffffbfdg20/77fdfffffbg11/b7g13/3fff3ffff9b",
  "f33g17/7ff7ff3g22/72fafffffeff3affffbbfffffffeg20/76fdff3ffbff7ffffffffag27/3g47/bfbff",
  "fbfdfffbffffbbffbg14/bf9g11/dg17/bg18/bfbfffffbfffbg13/bbfbffffffbg20/bfb7f7bfdag16/d6",
  "g19/7ffd7f7g12/bff6g17/effffbbfffff6ffffdg11/b6fffffag19/ebfeffeffcffabffffbbffbffbfag",
  "20/effeg15/bfbg20/effeefefffag46/bfff3ffffbbg23/3fdfff7fffff7ffffbffbfffffffffbfbg26/b",
  "3ffbg13/bbfffff7g23/afbfff3fcffffffff3bfffff7g17/7ffff66feffbfffff66fffffffeg14/6fffff",
  "fffdff3ffffffffdg15/ag29/bfcfffag13/cfffffffffbfbfffffefffefdfffffefffefffffafag35/dg1",
  "5/ag23/7fb7ffffd3fbbffffbbff3ffffdg15/7fffffffd7fbffffff7fffffffb7g34/dfffffffff7ff7ff",
  "fff7g25/e7fcff7bffff3bff3g13/a2f87fffffff77fd7ffffbffeffeg20/3fff3feff8ff23fffffffd7ff",
  "fffff3ffabg178/eg35/efffffeeg10/efffffaeg17/ag11/eg16/bffffffeg23/7fffffff7g12/7ff7g19",
  "/7ffdff7g38/dfff7ffffffff7fffffff7fff7g37/baffffbg18/afaffffffffeefcg17/eg14/afffbg16/",
  "dg18/bg26/bff3ffbg11/bfefffffffffbfaffffffff7fffff6g14/eg18/3fffffff6bffffffff7g38/afb",
  "efffffff3fffff7ffffff7g10/bbf9fff7ffff76ffefffffff77fffffafbeg13/3fffbffffdfffbffeff7f",
  "dffffffff3effaff2g22/effeffffffffeg26/dfffffefffffdfffffeg35/dffeg47/7bff7ffffffffbg11",
  "/bfbffffffffb3ff7fffffff77ff7fffffff77fffffbfb7g13/3fffbffffffff7ff7ffffd7ffffffff7fb3",
  "ff3ff3g19/eeff6fe3ffefaffffffbff3g13/e2g11/eg17/bff6g25/afff6ff7g17/affff"]

/-- Packed bitset 83 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask83 : Nat := sunMask% [
  "g316/7g56/eg38/7g125/efffffag26/bg41/bffbffbg34/eg90/7g95/7g17/7g26/eg23/eg89/ag31/6g8",
  "3/efffeg53/eg13/7fffbg61/7fffefffffbg19/7fffeg26/effeff7g14/7ff3ff6ffffffff7g50/7g26/2",
  "ffaff7g23/bg41/eg101/bg17/bg74/bg26/bg23/2g17/bg125/bg17/bffbg92/bffffffffbg20/bffff7g",
  "87/bg29/bg19/ebg17/bffbffbg64/efffeg56/7g35/7g71/bfffff7g23/bfffff7g11/bfffff7g58/7g36",
  "/bg83/efffffag53/bg23/7ff7g14/bg23/7g71/7ffffffff7g25/eg11/7fff3g13/efff7g43/7fff7feg1",
  "5/7fffffff7fffbg341/7g77/7fffffff7g66/eg86/bg29/7g14/bg62/7g98/7g17/7g41/7g40/eg144/bg",
  "23/bg11/7g22/77fffffbg16/7g30/7ffbff3ffbg26/7ffeffffffffbff3g14/6g29/bg53/bffff"]

/-- Packed bitset 84 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask84 : Nat := sunMask% [
  "g315/dg17/dg209/bg62/7g47/eg89/7g20/dg185/bg26/eg20/ag32/eg62/bg14/bfffffefffffbg17/bg",
  "35/7ffdffffffff7g65/3fffffbg14/dffffffff3ffbg143/eg35/eg17/bg17/eg104/7ffdffffffff7fff",
  "fffffdg56/7g11/7g56/eff3g47/7ffffffffbg83/dg59/bg20/bfffffbg20/bg176/efffffag77/efffff",
  "eg200/effffffff7g41/7g35/7g56/eg17/dg17/eg59/dg47/dg17/dg41/bg80/effcffffffff7g17/eg26",
  "/eg20/3fffffeffbff3ffffffffdffffffff3ffag239/bg86/7g101/7g113/ag272/bg35/dg50/eg32/eg2",
  "03/dg11/bg152/"]

/-- Packed bitset 85 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask85 : Nat := sunMask% [
  "g606/7g35/7fffff3fffffeg263/bg119/eg41/bg59/bg35/6g47/6g29/2fffffbg23/7g323/7g77/7g395",
  "/7g107/bg329/bg245/bg41/bg137/7g35/3g29/3g329/7g101/7g41/bg71/bg107/7g251/eg281/eg119/"]

/-- Packed bitset 86 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask86 : Nat := sunMask% [
  "g316/7g95/7g193/7fffffffffbg29/efffffffeg63/ag23/eg47/eg35/eg59/eg23/eg89/bg25/7fff6f6",
  "g45/7g31/6fff6fffffeg53/eg13/7fffbg61/6fffffffffbg19/7g33/eg17/3fffff6g59/7g509/bg101/",
  "bg71/7g41/bg29/bg41/bg283/7g65/7g207/7g47/7g71/7g31/7fffff7fff3g13/efff7g11/7fffffffeg",
  "23/7fff7g17/7fffffff7fffbg325/7g15/7g77/7fffffff7g153/bg29/7g77/7g67/7fffff7g33/efffff",
  "ff7g83/eg11/eg131/7g83/7g33/bfffffbg23/7fefffffeg23/eg89/"]

/-- Packed bitset 87 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask87 : Nat := sunMask% [
  "g316/6g14/6g11/7ff7g26/eg38/bg38/eg20/bg38/eg26/efffffag50/6ffeg14/bffbffag17/6g16/eff",
  "fff7bffff7g17/efffeg50/effeff7ff7g11/7ffeffeg59/eg14/7g44/eg23/efffffffeg69/bg11/ag25/",
  "7fff6f6fffeg25/efff7g19/7fffff7g17/efffefffffeg53/eg13/7fffbg49/7g11/efffefffffbg11/bf",
  "ffffff7g30/effeff7g14/7ff7ff6ffffffff7ff7g26/bg17/7g29/6ffeg62/efffffeg41/eg59/bg17/bg",
  "74/bg50/6g17/bg23/7g17/eg83/bg17/bffbg14/bg77/bg29/bg92/bg20/bg28/e3g17/bffbff3g17/7g1",
  "6/efffff7g23/efffeg11/bg44/7g35/7g41/7g17/7g11/bg46/7bfffff6g11/ag28/7g17/7eg83/eg11/b",
  "g23/efffffag77/3ff7g14/bg23/7g62/bffffffff3g34/efffefffffff7fff3g13/efff7g43/7fff6feg1",
  "5/7fffffff7fffag25/ebffeg14/bffbfffffefffffffeffffffeg23/bg47/affag197/7g43/7g33/7g43/",
  "efffeffffffffbfffffbg11/bg23/effffeg18/effeg65/7g11/7ffbff7ffffffffbg34/7g15/7g61/7fff",
  "6fffffff7fffffffff7g14/7g16/7g11/7g11/77g58/eeffeg14/bfffffbg11/bfffffeg62/bffffffffbg",
  "28/ebg23/bg10/ebg22/6ffffffbg16/7g33/bg26/7ff7ff7ffeffffffffbff3g14/2g56/ag31/"]

/-- Packed bitset 88 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask88 : Nat := sunMask% [
  "g331/eg179/eg172/eg60/7g95/7g76/eg113/6g29/eg23/7g23/eg77/7g95/7g30/eg35/7g29/bg47/6g1",
  "91/bg125/eg59/eg101/bg95/bg29/bg142/e3g17/bfffffbg17/7g16/eg29/eg60/7g77/7g17/7g11/bg4",
  "7/bfffffeg11/eg28/7g17/7eg83/eg35/efffffbg77/3g17/bg23/7g71/3g34/eg29/eg53/eg53/ebg17/",
  "bg16/eg78/ag322/eg12/bfffffbg35/eg23/eg83/bg466/6g23/7g60/7g17/bg17/6g88/"]

/-- Packed bitset 89 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask89 : Nat := sunMask% [
  "g316/7g14/eg41/eg38/bg125/efffffag71/bg37/eg90/7ff7g11/7g80/7g44/eg23/eg77/bg11/ag31/6",
  "fffeg73/efffefffffeg53/eg13/7fffbg65/efffffbg11/bfffffff7g30/effeg20/7ff6ffffffff7ff7g",
  "26/bg17/7g29/6ffeg68/eg41/eg59/bg17/bg74/bg50/eg59/eg101/bffbg92/bg29/bg92/bg49/e3g17/",
  "bffbff3g17/7g16/eg29/efffeg56/7g77/7g29/bg47/bfffff6g58/7eg83/eg35/efffffag77/3ff7g14/",
  "bg23/7g62/bffffffff7g34/eg11/7fff3g13/efff7g43/7fff7feg15/7fffffff7fffbg341/7g77/7g43/",
  "efffeg14/bg35/eg23/effeg65/7g11/7ffbg62/7g98/7g41/7g164/bg37/eg35/eg23/6g23/7g33/bg32/",
  "7ffeffffffffbff3g14/6g88/"]

/-- Packed bitset 90 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask90 : Nat := sunMask% [
  "g373/eg77/eg92/bg71/bg37/eg84/efffff7g95/7g158/bg25/7fff7f6g77/eg77/7fffbg61/effffffff",
  "fbg19/7g30/eg20/7g14/7ff7g44/7g29/6g65/efffffeg41/eg203/eg143/bg17/bffbg92/bg29/bg92/b",
  "g20/bg29/3g17/bffbffbg17/7g107/7g35/7g41/7g29/bg47/bg64/7g120/efffffeg77/7ff7g14/bg23/",
  "7g71/7g46/7fff3g13/efff7g43/7fff7g17/7fffffff7fffbg419/7g43/eg54/eg23/eg68/7g11/7ffbg6",
  "2/7g73/7g24/7g16/7g24/7g58/eeg142/eg24/bg10/eg47/7g33/bg29/7g14/bff3g14/6g88/"]

/-- Packed bitset 91 in the quad geo8r01pos y certificate. -/
noncomputable def certificateQuadGeo8R01PosYMask91 : Nat := sunMask% [
  "g739/efffff7g95/7g184/7fffff6g53/7g23/eg77/7g65/eg29/7g30/eg35/7g47/7g29/6g65/efffffeg",
  "41/eg77/bg125/eg161/bg95/bg29/bg113/bg29/3g17/bfffffbg17/7g22/7g84/7g77/7g29/bg47/bg46",
  "/7g17/7g120/efffffeg77/7g17/bg23/7g71/3g64/eg107/ebg17/bg16/effffffeg71/ag322/eg12/bff",
  "fffbg35/effffeg18/eg83/bg161/7g41/7g286/7g60/7g17/bg17/6g88/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R01PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R01PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo8R01PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo8R01PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo8R01PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo8R01PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo8R01PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo8R01PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo8R01PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo8R01PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo8R01PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo8R01PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo8R01PosYMask12
private noncomputable def m12c0 : Nat := certificateQuadGeo8R01PosYMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R01PosYMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R01PosYMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R01PosYMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R01PosYMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R01PosYMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R01PosYMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R01PosYMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R01PosYMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R01PosYMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R01PosYMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R01PosYMask24
private noncomputable def m22c450 : Nat := certificateQuadGeo8R01PosYMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R01PosYMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R01PosYMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R01PosYMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R01PosYMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R01PosYMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R01PosYMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R01PosYMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R01PosYMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R01PosYMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R01PosYMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R01PosYMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R01PosYMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R01PosYMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R01PosYMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R01PosYMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R01PosYMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R01PosYMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R01PosYMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R01PosYMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R01PosYMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R01PosYMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R01PosYMask47
private noncomputable def m43c450 : Nat := certificateQuadGeo8R01PosYMask48
private noncomputable def m44 : Nat := certificateQuadGeo8R01PosYMask49
private noncomputable def m45 : Nat := certificateQuadGeo8R01PosYMask50
private noncomputable def m46 : Nat := certificateQuadGeo8R01PosYMask51
private noncomputable def m47 : Nat := certificateQuadGeo8R01PosYMask52
private noncomputable def m48 : Nat := certificateQuadGeo8R01PosYMask53
private noncomputable def m49 : Nat := certificateQuadGeo8R01PosYMask54
private noncomputable def m50 : Nat := certificateQuadGeo8R01PosYMask55
private noncomputable def m51 : Nat := certificateQuadGeo8R01PosYMask56
private noncomputable def m52 : Nat := certificateQuadGeo8R01PosYMask57
private noncomputable def m53 : Nat := certificateQuadGeo8R01PosYMask58
private noncomputable def m54 : Nat := certificateQuadGeo8R01PosYMask59
private noncomputable def m55 : Nat := certificateQuadGeo8R01PosYMask60
private noncomputable def m56 : Nat := certificateQuadGeo8R01PosYMask61
private noncomputable def m57 : Nat := certificateQuadGeo8R01PosYMask62
private noncomputable def m58 : Nat := certificateQuadGeo8R01PosYMask63
private noncomputable def m59 : Nat := certificateQuadGeo8R01PosYMask64
private noncomputable def m60 : Nat := certificateQuadGeo8R01PosYMask65
private noncomputable def m61 : Nat := certificateQuadGeo8R01PosYMask66
private noncomputable def m62 : Nat := certificateQuadGeo8R01PosYMask67
private noncomputable def m63 : Nat := certificateQuadGeo8R01PosYMask68
private noncomputable def m64 : Nat := certificateQuadGeo8R01PosYMask69
private noncomputable def m64c0 : Nat := certificateQuadGeo8R01PosYMask70
private noncomputable def m65 : Nat := certificateQuadGeo8R01PosYMask71
private noncomputable def m66 : Nat := certificateQuadGeo8R01PosYMask72
private noncomputable def m67 : Nat := certificateQuadGeo8R01PosYMask73
private noncomputable def m68 : Nat := certificateQuadGeo8R01PosYMask74
private noncomputable def m69 : Nat := certificateQuadGeo8R01PosYMask75
private noncomputable def m70 : Nat := certificateQuadGeo8R01PosYMask76
private noncomputable def m70c0 : Nat := certificateQuadGeo8R01PosYMask77
private noncomputable def m71 : Nat := certificateQuadGeo8R01PosYMask78
private noncomputable def m72 : Nat := certificateQuadGeo8R01PosYMask79
private noncomputable def m73 : Nat := certificateQuadGeo8R01PosYMask80
private noncomputable def m74 : Nat := certificateQuadGeo8R01PosYMask81
private noncomputable def m75 : Nat := certificateQuadGeo8R01PosYMask82
private noncomputable def m76 : Nat := certificateQuadGeo8R01PosYMask83
private noncomputable def m77 : Nat := certificateQuadGeo8R01PosYMask84
private noncomputable def m78 : Nat := certificateQuadGeo8R01PosYMask85
private noncomputable def m79 : Nat := certificateQuadGeo8R01PosYMask86
private noncomputable def m80 : Nat := certificateQuadGeo8R01PosYMask87
private noncomputable def m81 : Nat := certificateQuadGeo8R01PosYMask88
private noncomputable def m82 : Nat := certificateQuadGeo8R01PosYMask89
private noncomputable def m83 : Nat := certificateQuadGeo8R01PosYMask90
private noncomputable def m84 : Nat := certificateQuadGeo8R01PosYMask91

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [69611, 103001, 43543, 63941, 9964, 38757, 195215, 208511, 199393, 94248, 94304, 10020, 45212,
    42584, 208649, 26973, 107884, 37635, 94028, 103048, 44574, 10034, 69668, 233537, 266322,
    106993, 303687, 208664, 10409, 64461, 34642, 315, 266365, 107095, 78995, 49318, 267997, 70211,
    38906, 310422, 27285, 111319, 267951, 125598, 322426, 11235, 303055, 161289, 94777, 198491,
    79382, 70034, 103220, 260151, 10662, 35815, 322440, 53570, 193418, 240706, 70232, 63195,
    303065, 107077, 187735, 289936, 42806, 140058, 11112, 266513, 293935, 39179, 125158, 279842,
    46255, 11079, 35281, 177871, 271402, 269619, 140108, 235129, 228059, 11604, 64106, 208746,
    97312, 287238, 28325, 28580, 64699, 322449, 260977, 279282, 189524, 166965, 44024, 95477,
    101211, 115834, 49979, 28440, 139360, 95670, 179245, 290857, 163742, 1478, 169595, 1690,
    28605, 222541, 104421, 28487, 30689, 28068, 12198, 68372, 45238, 68502, 107974, 11090, 49862,
    240979, 53833, 158388, 95342, 101563, 30728, 48901, 95010, 70989, 71004, 266550, 268219,
    254338, 124604, 35232, 70544, 53897, 35969, 53908, 35220, 95250, 44079, 54052, 150833, 71537,
    81150, 71560, 103628, 49753, 46164, 272202, 101427, 284720, 111426, 13307, 250415, 151565,
    71458, 272052, 322470, 2382, 149121, 266693, 95697, 322484, 284808, 128651, 12827, 206429,
    250258, 39722, 271560, 71743, 162065, 97611, 322502, 168530, 169788, 267041, 147327, 168558,
    80834, 211553, 130499, 123361, 167367, 206596, 14308, 40876, 223361, 131935, 268360, 127479,
    102171, 287224, 16803, 212528, 51109, 255997, 64252, 132563, 30742, 130095, 14709, 223117,
    13533, 271525, 12654, 29409, 299342, 188308, 322512, 130367, 81713, 209024, 247109, 270868,
    169872, 196510, 13542, 61856, 322543, 136655, 2558, 138781, 250618, 198186, 310215, 277912,
    123323, 300388, 322549, 179320, 206330, 39950, 44134, 28891, 96376, 54364, 151327, 196450,
    67397, 186701, 180374, 112472, 164121, 44213, 322568, 178006, 226828, 82281, 136677, 73008,
    170207, 151480, 217682, 272867, 13324, 181299, 72127, 322588, 116442, 201247, 290184, 153124,
    322600, 127074, 168595, 322622, 17932, 279361, 291370, 65088, 125294, 50800, 281034, 82663,
    212067, 117758, 31293, 166354, 15474, 211115, 316937, 270950, 83641, 273195, 55336, 322633,
    190511, 322652, 126308, 294926, 55375, 252918, 177442, 209356, 45578, 171053, 54691, 261447,
    322664, 17512, 267731, 85849, 209406, 63659, 181619, 201454, 143679, 5075, 67337, 63256,
    322676, 316721, 164809, 74208, 322693, 130334, 242397, 199795, 66414, 46768, 62175, 95724,
    168904, 163866, 3988, 67163, 261175, 322715, 151150, 266981, 180617, 293252, 229457, 84386,
    82233, 29722, 30959, 194111, 169934, 164145, 266750, 268573, 322721, 300627, 17826, 15004,
    131629, 195682, 105377, 163432, 322744, 74358, 233866, 83101, 160962, 72333, 212219, 153163,
    292486, 83111, 322764, 143917, 196600, 50673, 180896, 290904, 151675, 261985, 212493, 152333,
    273674, 127460, 302164, 195420, 105446, 131843, 188342, 139451, 97876, 176147, 130775, 15229,
    55023, 16769, 193771, 162264, 322780, 305035, 286253, 66817, 15344, 147483, 322790, 112825,
    83598, 248033, 200494, 68735, 170938, 152535, 159448, 152572, 73919, 65685, 181146, 267136,
    190487, 188372, 131223, 102242, 199927, 152849, 176962, 47133, 85307, 267165, 237208, 97107,
    250745, 322801, 30407, 117889, 124768, 98341, 228319, 194322, 62010, 294392, 218171, 56496,
    85470, 3617, 30539, 295005, 132764, 285441, 3645, 72732, 241443, 5137, 322825, 199992, 209428,
    12660]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [242023, 36281, 176038, 71343, 54412, 48297, 303244, 167419, 181349, 299252, 170285, 124711,
    290067, 104978, 143272, 226899, 97833, 175922, 44283, 237135, 126257, 267058, 268410, 126289,
    109894, 261783, 18109, 178399, 56152, 158835, 123455, 46681, 322847, 322849, 17730, 131507,
    262287, 141153, 197788, 197819, 285532, 322868, 290325, 237331, 322882, 322910, 322927,
    322936, 315804, 295411, 227001, 171674, 133272, 254352, 230391, 69096, 5915, 322944, 249019,
    18944, 218767, 322963, 209762, 138910, 322990, 323000, 188652, 201872, 182242, 267277, 323017,
    323036, 323050, 323071, 267283, 323078, 254744, 237527, 323092, 247389, 323111, 323129,
    309463, 323150, 19754, 323163, 213668, 323176, 213702, 254073, 267755, 323184, 300004, 263222,
    218976, 323206, 323222, 323237, 323263, 32392, 323270, 323281, 323299, 124124, 271088, 148308,
    6727, 57670, 148341, 323326, 220605, 323329, 182796, 323356, 323366, 195622, 323390, 207276,
    323402, 74627, 323414, 167678, 274813, 323426, 323440, 323456, 182849, 287081, 20700, 323473,
    323489, 285090, 224379, 281133, 323514, 248413, 153864, 293161, 323531, 197971, 74982, 323546,
    323560, 323581, 323588, 323604, 323626, 323647, 323649, 323664, 253207, 306278, 58034, 323689,
    245343, 163501, 323707, 167812, 20995, 88298, 256783, 58175, 286092, 323725, 323733, 323744,
    285793, 119493, 186476, 183172, 323771, 323787, 67805, 323792, 323818, 263791, 323834, 7370,
    165000, 191982, 323842, 323857, 191984, 115293, 271340, 58272, 256881, 323882, 119731, 323891,
    323917, 323927, 245624, 267776, 166581, 323937, 323960, 267516, 89161, 323982, 89268, 125380,
    323988, 264183, 324006, 260140, 214892, 194840, 177716, 159910, 203276, 324019, 324041,
    162627, 324054, 186822, 324079, 285568, 324087, 22472, 285595, 8133, 188188, 173360, 186845,
    324098, 178541, 89653, 324117, 108167, 316816, 324141, 324150, 324170, 324188, 324195, 324216,
    155299, 242215, 283851, 155315, 324236, 76262, 324243, 225254, 324259, 324282, 324292, 324312,
    228768, 120664, 324324, 215404, 316066, 324337, 324356, 59520, 297182, 238209, 109150, 324370,
    297201, 276050, 292367, 242268, 99537, 264430, 245936, 23226, 90548, 173892, 307098, 324390,
    287398, 297447, 297482, 324401, 62754, 324425, 207784, 156447, 324435, 156474, 324456, 324479,
    324487, 216110, 77548, 324510, 324516, 300199, 324539, 279688, 324557, 146341, 185098, 91920,
    324566, 149695, 47880, 238603, 259145, 324583, 324593, 301723, 229242, 227572, 219770, 324612,
    134574, 297989, 277113, 278817, 324632, 324648, 92377, 252357, 25184, 92457, 299938, 319922,
    232836, 324670, 232861, 253864, 324680, 134875, 324702, 269469, 324704, 324729, 60943, 317253,
    265657, 324747, 285948, 78432, 52199, 238966, 324757, 324780, 324788, 324815, 122556, 324829,
    267813, 324840, 93408, 93485, 122705, 217250, 48790, 324854, 324874, 319286, 217286, 324890,
    176913, 324898, 127217, 324918, 247717, 208016, 68180, 324936, 260545, 66293, 324951, 100527,
    324975, 141998, 78600, 122948, 324988, 26420, 210695, 252716, 175653, 324999]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26584, 26, 66868, 66310, 63069, 52557, 160686, 34324, 45167, 34393, 69638, 260651, 34501,
    69793, 27062, 69627, 266340, 37563, 260657, 49504, 10131, 10321, 34551, 217456, 48895, 43647,
    288, 34769, 423, 247944, 129726, 129677, 38881, 108278, 69850, 10462, 61677, 104365, 101526,
    147128, 79247, 115408, 45901, 103162, 63600, 104126, 205605, 103027, 383, 70015, 254643,
    180190, 139296, 79873, 70248, 260710, 136220, 260924, 12039, 247811, 229026, 39482, 39380,
    150746, 80514, 198630, 63213, 266602, 94391, 266861, 195828, 101007, 39527, 53804, 37973,
    205873, 161369, 95430, 53707, 64027, 115841, 266668, 27553, 101497, 149342, 69825, 69872,
    70667, 80538, 266579, 1284, 43694, 53874, 70705, 158110, 39549, 266645, 260881, 147431,
    158155, 27955, 266502, 82812, 267691, 80926, 96173, 229404, 325022, 266902, 266730, 252857,
    201227, 200332, 266770, 143132, 72202, 187174, 252877, 137309, 36548, 198377, 273471, 228301,
    17394, 30348, 55415, 117865, 261817, 212117, 159564, 61754, 35853, 2276, 79707, 112284, 48601,
    44660, 128727, 266638, 1773, 195357, 39392, 28243, 35132, 80370, 80437, 3737, 12081, 260903,
    221442, 266868, 266883, 54097, 266712, 270775, 111571, 80717, 29457, 267705, 13569, 266927,
    271489, 71182, 266931, 261146, 151404, 128771, 81271, 97535, 151092, 201619, 179426, 325026,
    16387, 197277, 187088, 269673, 248014, 49795, 163371, 14217, 243805, 66521, 254932, 261395,
    81467, 206571, 266753, 163410, 97627, 236625, 81505, 269691, 67029, 153286, 206014, 4369,
    158751, 248969, 72563, 261641, 325045, 241137, 5534, 15547, 200519, 132370, 41204, 83852,
    109921, 290847, 325068, 262199, 200631, 253559, 201438, 187835, 4947, 267192, 41305, 206837,
    72764, 267210, 74233, 267239, 267253, 182180, 262878, 244766, 244780, 57253, 207033, 325080,
    148290, 189392, 219086, 172104, 267767, 258779, 191932, 263766, 7570, 325093, 325107, 207484,
    203208, 154942, 185355, 141685, 277504, 277598, 26211, 314772, 325128, 122892, 266263]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [93897, 34487, 79038, 67, 66348, 63977, 45716, 37570, 64077, 26782, 267641, 94036, 63164, 34925,
    10559, 1602, 1454, 29266, 1153, 101100, 267671, 103380, 39622, 49654, 95213, 163552, 101911,
    267717, 56135, 47105, 209697, 206102, 206819, 138850, 5290, 126726, 264123, 266025, 266171]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [266310, 48216, 63977, 34487, 79038, 150388, 67, 27006, 64077, 45716, 252731, 103098, 26782,
    94036, 63164, 10559, 1602, 1153, 101100, 1461, 136340, 64169, 11989, 70876, 39622, 150624,
    49654, 80782, 261555, 160818, 151864, 267717, 56135, 123825, 206819, 244165, 325138, 325153,
    32414, 325181, 126726, 266171]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [48216, 34487, 79038, 71, 64530, 27006, 66348, 37570, 34925, 39562, 27751, 64169, 150730, 1153,
    1461, 104492, 101911, 70876, 108867, 71086, 28711, 129914, 61639, 94815, 209088, 12492,
    271416, 105674, 151864, 44904, 167208, 267717, 325187, 47105, 209697, 304638, 181646, 5290,
    247320, 325138, 245400, 325181, 266025, 298742, 266171]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [93897, 34487, 79038, 199439, 66348, 71, 63977, 34925, 267641, 94883, 94036, 64530, 217476,
    35402, 261054, 1518, 29266, 96140, 71013, 267671, 103380, 39560, 28711, 116127, 208860,
    209088, 163552, 325187, 47105, 209701, 138850, 5290, 325153, 296059, 264123, 298742]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [26, 298903, 66310, 34393, 45167, 260651, 48216, 71, 69627, 34501, 27062, 266340, 165, 244,
    27006, 79081, 37563, 100800, 515, 175724, 10321, 38885, 34769, 26829, 252731, 115408, 61677,
    260710, 129726, 108278, 423, 260801, 94391, 64655, 205406, 125474, 369, 100710, 139296, 37813,
    136220, 34551, 260794, 37702, 64077, 147128, 43647, 45901, 79247, 103162, 101526, 104365,
    136340, 247811, 150587, 260969, 63600, 53804, 61639, 115845, 150421, 27751, 104233, 94815,
    39482, 197, 266861, 195828, 150746, 80518, 1461, 797, 208715, 79873, 35176, 157782, 66350,
    260924, 39527, 95186, 70705, 104111, 63213, 260881, 95430, 177933, 70277, 236086, 94903,
    64169, 35853, 260878, 108867, 80370, 198630, 3737, 205873, 12081, 52828, 129772, 80085,
    150730, 35889, 1284, 48601, 44660, 45281, 70876, 70814, 101582, 29290, 35132, 1153, 35260,
    266645, 260911, 11728, 193900, 285498, 266927, 266931, 261146, 13608, 66550, 137347, 70661,
    44601, 3707, 189298, 261012, 28221, 158233, 95133, 44058, 158046, 1523, 111844, 101634,
    185747, 27955, 127019, 81736, 29474, 266902, 71182, 266959, 72838, 250049, 200955, 35337,
    151092, 243642, 249715, 243743, 13848, 252857, 325026, 16387, 325202, 160818, 62296, 226584,
    201180, 272657, 181278, 248917, 140153, 66521, 254928, 261395, 243673, 206571, 97627, 236625,
    81505, 101884, 72103, 12527, 97647, 271416, 161832, 270924, 43159, 325220, 188366, 252877,
    284870, 260291, 229719, 15547, 31670, 17367, 56135, 17394, 30348, 200608, 171247, 164767,
    325244, 131340, 325251, 4947, 51169, 158861, 267192, 262239, 256026, 181646, 200764, 74143,
    52814, 112518, 266579, 270045, 11989, 124913, 205701, 105257, 52896, 44111, 82812, 269980,
    200839, 116106, 239605, 54097, 255691, 270775, 139395, 12395, 3877, 124637, 178769, 200922,
    280888, 179303, 254691, 113004, 109507, 116221, 200134, 97535, 254962, 270887, 187088, 50474,
    55675, 242415, 325264, 284705, 267009, 54423, 3007, 168507, 272625, 208941, 269673, 181263,
    72061, 49795, 201227, 48356, 266753, 108988, 72171, 269691, 116448, 325280, 180971, 46462,
    84626, 273089, 170064, 128693, 241265, 153277, 16798, 255926, 218334, 113225, 4369, 294820,
    170427, 179540, 72563, 206650, 17010, 55169, 84927, 5534, 151864, 5553, 73875, 167208, 250506,
    200519, 259410, 153438, 29117, 117855, 267717, 109921, 325187, 278209, 41221, 261794, 262199,
    262386, 152898, 261809, 262220, 325301, 244165, 261871, 62493, 248029, 38514, 294369, 144495,
    96091, 17643, 105244, 261491, 85581, 267210, 117336, 325316, 74233, 206869, 6005, 271018,
    247320, 6088, 262826, 262878, 274317, 267297, 244780, 213408, 65843, 87213, 110591, 325138,
    325339, 57488, 148290, 325349, 66642, 172104, 202733, 274970, 102625, 275039, 245265, 197991,
    191879, 325361, 286099, 191932, 263766, 178467, 278359, 325381, 325399, 187265, 99074, 325181,
    319775, 124195, 207484, 126726, 203208, 183720, 264223, 257195, 285108, 8287, 285170, 99517,
    90353, 325409, 238353, 264493, 325428, 325449, 325471, 285327, 284356, 325480, 325497, 285340,
    325511, 308123, 293420, 188072, 269788, 162869, 325526, 238979, 185355, 325545, 325559,
    325579, 248547, 168295, 163021, 157490, 285421, 325586, 266171, 266228, 325611, 325621,
    266263, 284567, 226437]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26584, 47, 66868, 63069, 63591, 34367, 217456, 69638, 260657, 254643, 48895, 69850, 26782,
    53707, 10131, 316917, 94036, 69825, 63138, 70015, 10559, 37973, 63164, 80538, 34863, 115868,
    35073, 143132, 62331, 103098, 260675, 1602, 43694, 71086, 39622, 187048, 255586, 266868,
    269637, 3894, 266730, 266770, 270211, 261641, 31466, 194220, 270991, 72764, 50409, 244766,
    256323, 32414, 325642]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26584, 47, 93902, 63069, 43625, 34343, 37570, 208112, 94036, 26782, 63164, 26744, 70015, 10559,
    37933, 66923, 10146, 260675, 63691, 64931, 180162, 103098, 180190, 43893, 1410, 266468,
    268472, 39622, 271391, 269637, 325651, 14777, 81306, 54897, 81579, 262267, 152044, 270847,
    285460, 273636, 148844, 325677, 205212]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [47, 93902, 34324, 34343, 69638, 279567, 107769, 37570, 94692, 52799, 10500, 239562, 103027,
    103098, 298924, 53441, 208112, 197551, 69827, 64530, 26744, 37933, 282357, 34487, 43893,
    169513, 11933, 223471, 10131, 193319, 260745, 11146, 163792, 290028, 195357, 80356, 104473,
    325687, 269637, 178932, 285515, 68442, 101784, 16402, 54897, 303198, 138753, 128896, 147728,
    123411, 152511, 50939, 152044, 315068, 325677, 296886, 285133, 61453, 128438, 325706]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26584, 63069, 66868, 34324, 160686, 260657, 217456, 69793, 34487, 69638, 10131, 48895, 10797,
    64530, 69850, 254643, 63164, 247944, 37570, 136940, 53707, 103027, 39380, 71086, 39562, 37973,
    69825, 80538, 209420, 115868, 43694, 229026, 267691, 54897, 266770, 143132, 273143, 228301,
    304638, 193319, 70015, 35103, 128727, 266638, 195357, 39549, 12039, 272688, 266868, 5316,
    80717, 29457, 3894, 13569, 13703, 197277, 248014, 315009, 105674, 261641, 31466, 325068,
    117865, 205785, 200631, 201438, 149342, 187835, 72764, 5290, 244766, 256323, 325724, 7570,
    325107, 26211, 298742]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12c0 : List Nat :=
  [66868, 34324, 69638, 48216, 71, 279559, 43789, 78849, 37563, 244, 64530, 10048, 293749, 34487,
    10131, 136220, 100710, 48895, 79096, 38885, 220080, 69850, 125484, 27006, 115408, 34769,
    282290, 44589, 35176, 104084, 193319, 34608, 157782, 37813, 61677, 70030, 103027, 45958,
    178766, 10500, 37685, 37702, 175724, 239562, 123101, 52799, 10862, 10615, 279262, 101526,
    70705, 158900, 39349, 160693, 369, 115507, 150707, 37570, 61754, 39562, 104111, 104387,
    104500, 70277, 142091, 150421, 69872, 12119, 150746, 79652, 28711, 1325, 61639, 220359, 39482,
    79873, 107195, 163792, 260881, 11851, 150587, 39570, 260942, 43893, 189298, 39380, 80518,
    128727, 43694, 198630, 63213, 115841, 320056, 115674, 53920, 285997, 217742, 35853, 48603,
    209420, 70876, 1518, 1523, 101057, 35260, 142811, 70748, 129914, 124506, 169513, 39314, 70661,
    1284, 44660, 136940, 11982, 205701, 286031, 287976, 127514, 158599, 267655, 52814, 11989,
    101582, 53804, 124913, 129901, 95266, 52896, 1031, 80717, 81066, 143042, 266927, 271491,
    200922, 13608, 280892, 185806, 128771, 54259, 2698, 284690, 43975, 196175, 128797, 16402,
    115996, 236595, 83028, 163173, 243805, 206571, 236625, 108988, 269691, 116908, 105674, 325244,
    84081, 131340, 35103, 158046, 35132, 1153, 44087, 239760, 81085, 54193, 29457, 206261, 266902,
    286930, 286817, 81845, 116205, 250049, 200134, 13739, 180607, 193693, 55625, 96363, 325732,
    82016, 61880, 211837, 221159, 317595, 30942, 107942, 314995, 299467, 201180, 136718, 125808,
    71452, 12492, 130238, 38395, 271416, 72171, 13404, 97695, 294758, 29929, 273037, 163184,
    284863, 117655, 160991, 170036, 243840, 315079, 178295, 50764, 128692, 4278, 153251, 153277,
    294600, 285743, 316709, 126233, 161581, 153298, 15323, 273143, 229570, 14518, 67282, 315742,
    36586, 56126, 15861, 325744, 117855, 83852, 267717, 83860, 41221, 290253, 228301, 152898,
    237195, 325297, 141005, 149343, 223471, 50409, 5290, 28243, 111844, 105257, 208844, 27955,
    127705, 112600, 270775, 45453, 97412, 142136, 325760, 72821, 71582, 179345, 179303, 12808,
    261330, 72881, 97535, 177272, 30877, 178932, 209472, 209109, 68442, 261346, 68682, 186925,
    290150, 54442, 82260, 40087, 62296, 248014, 256063, 81471, 143118, 292467, 130204, 67446,
    140292, 116448, 143165, 40158, 143772, 162100, 84478, 325776, 284841, 229685, 123378, 45334,
    316172, 262034, 72426, 40971, 73724, 50939, 294786, 252877, 85693, 284870, 310240, 294828,
    151725, 14479, 179540, 267881, 113290, 4636, 261641, 250506, 132370, 299569, 153438, 15877,
    325793, 46631, 325187, 117865, 205785, 62493, 132718, 294369, 55522, 325816, 267192, 171121,
    181646, 267210, 31968, 117338, 103875, 284976, 182000, 325829, 190968, 262640, 56714, 251046,
    218747, 325841, 305368, 325867, 213363, 255091, 317951, 325876, 267297, 64430, 256483, 207033,
    219011, 325080, 66656, 325891, 267767, 202733, 325909, 325928, 325949, 41602, 234286, 325954,
    292979, 269102, 224543, 74911, 292221, 75028, 119104, 191679, 313586, 164945, 119304, 325975,
    183070, 316370, 106270, 119438, 249821, 325989, 127166, 326000, 286099, 245400, 75412, 37027,
    75547, 254191, 326016, 326040, 22012, 325181, 326049, 319775, 325107, 326076, 58835, 126726,
    326089, 173107, 173484, 227401, 326103, 326114, 90110, 326139, 22911, 309944, 66731, 326158,
    59504, 326164, 238367, 276092, 307078, 326177, 234541, 121234, 165457, 297620, 91340, 289692,
    326194, 326214, 287177, 300153, 121947, 326225, 326249, 78042, 216582, 235874, 325428, 325471,
    232770]
private theorem eq12c0 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 4, 1) (1, 0, 1)
  c12c0 = m12c0 := by decide +kernel
private noncomputable def c12c450 : List Nat :=
  [325511, 308123, 326259, 52083, 285348, 326276, 156937, 210524, 326295, 326313, 135149, 135638,
    175429, 242725, 292174, 326333, 298686, 326348, 52505, 298742, 325128, 168295, 146982, 325586,
    128460, 208099, 326367]
private theorem eq12c450 : m12c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 4, 1) (1, 0, 1)
  c12c450 = m12 := by decide +kernel
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 4, 1) (1, 0, 1) (c12c0
  ++ c12c450) = m12 := (fastChain eq12c0 eq12c450)
private noncomputable def c13 : List Nat :=
  [26584, 26, 66310, 45167, 34501, 34393, 69627, 160686, 260659, 27062, 129718, 34551, 217456,
    43647, 38804, 10321, 247811, 66348, 10462, 79247, 104365, 10797, 63600, 27581, 254643, 94815,
    27751, 139296, 124470, 79038, 108278, 266861, 205873, 53707, 82812, 260710, 150730, 266579,
    195357, 39539, 266645, 1461, 95430, 229026, 293982, 236086, 272688, 266883, 272923, 36548,
    55169, 273471, 31670, 109921, 262199, 17394, 30348, 304638, 4947, 95316, 44601, 2276, 79707,
    39527, 260878, 70814, 108867, 71019, 3737, 189566, 12081, 254467, 266868, 304146, 29474,
    69422, 3894, 71182, 266931, 261146, 200955, 35337, 151092, 252857, 43090, 49795, 243673,
    97627, 143132, 107490, 260291, 137309, 170421, 72563, 325045, 15547, 151864, 5553, 73875,
    200519, 18087, 259410, 144386, 326368, 72764, 3677, 74233, 182180, 247320, 262878, 244766,
    244780, 237736, 189392, 172104, 325361, 326395, 258779, 7570, 325093, 203208, 326414, 238979,
    185355, 325579, 326424]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 298903, 66310, 45167, 34393, 69627, 34501, 165, 48165, 26829, 298924, 34551, 34409, 64655,
    10321, 205406, 266340, 104365, 247811, 260710, 261012, 54046, 136340, 27581, 64156, 139296,
    79247, 242277, 197, 266861, 299058, 3737, 11933, 70470, 124470, 266645, 95525, 1461, 189566,
    94815, 37933, 236086, 70461, 144063, 39247, 64169, 290028, 63293, 95430, 272690, 188288,
    71182, 261146, 151092, 243642, 254962, 243743, 81505, 151864, 50192, 31670, 109921, 56135,
    30348, 304638, 44601, 80085, 150730, 35889, 11146, 3707, 266579, 39527, 38110, 260878, 35073,
    270045, 70814, 108867, 267671, 271391, 185747, 260911, 104233, 254467, 82812, 266874, 304146,
    61846, 266959, 200955, 13703, 28905, 63355, 285515, 235473, 130458, 49795, 201227, 143132,
    302645, 73667, 84761, 107490, 260291, 137309, 170427, 180677, 72563, 55169, 84927, 5553,
    167208, 62394, 259410, 123839, 261871, 262239, 226721, 74233, 112888, 267259, 247320, 262878,
    244780, 65843, 87213, 274517, 148290, 172104, 325677, 106234, 102625, 245265, 326432, 325361,
    278359, 326462, 326469, 325387, 325724, 264117, 285170, 264493, 174949, 325449, 284356,
    326414, 326484, 157033, 325526, 277301, 325559, 325579]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 9974, 34393, 69627, 52559, 160686, 94236, 94156, 34551, 205406, 63124, 26829, 48165, 78819,
    298924, 34409, 165, 64655, 217456, 268012, 101049, 310143, 242277, 46043, 42758, 142065,
    27577, 10290, 64156, 139296, 11420, 189476, 299058, 1724, 70461, 70470, 124470, 94191, 53441,
    222518, 43918, 266579, 71019, 95525, 82812, 266874, 299596, 260710, 42858, 160795, 35402,
    28500, 39527, 95109, 270045, 290028, 94815, 11933, 188288, 82041, 55759, 140785, 83555,
    272923, 151864, 144386, 304638, 326504, 35015, 129958, 44601, 150730, 1296, 80356, 63293,
    108867, 101101, 267671, 28275, 104491, 30762, 304146, 61846, 210970, 269637, 142875, 103578,
    229436, 13703, 81961, 13829, 285515, 82102, 82316, 201227, 302534, 326517, 259184, 222927,
    96006, 181433, 302645, 144018, 107490, 294803, 260291, 180661, 50192, 5553, 200519, 180035,
    123839, 326368, 63664, 295022, 112888, 326543, 218669, 182180, 19160, 274517, 320895, 189392,
    326432, 325361, 32855, 326460, 326469, 325387, 326549, 196992, 285170, 103966, 99590, 326569,
    66087, 174949, 326581, 326606, 326414, 326484, 33898, 326612, 176763, 277555, 204949, 326633,
    168331, 169159]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [26, 9974, 66310, 34393, 38776, 52557, 160686, 103018, 78819, 46043, 298924, 165, 217456,
    268012, 10321, 568, 254643, 310143, 104365, 37593, 42758, 205873, 10290, 34925, 64156, 11312,
    261007, 27577, 66348, 70073, 222518, 115925, 151039, 95525, 158935, 1724, 189566, 189476,
    66792, 125679, 43964, 64718, 11933, 149889, 35402, 28500, 259234, 221442, 266874, 96173,
    209597, 79024, 35015, 195829, 39539, 1634, 71019, 293982, 53808, 266883, 160883, 229436,
    151092, 29788, 326517, 326640, 140785, 272923, 140848, 325045, 55169, 144386, 304638, 299596,
    326504, 95316, 128629, 43918, 39527, 95109, 1773, 195359, 80356, 63293, 1779, 30762, 304146,
    210970, 142850, 103578, 266959, 326661, 81170, 81961, 13829, 294226, 116283, 82041, 2793,
    294305, 272816, 143132, 55759, 142361, 302645, 67029, 180661, 326681, 132010, 140456, 83617,
    197705, 84927, 326696, 117145, 31689, 180035, 244140, 326368, 124897, 16173, 63664, 55549,
    30631, 295022, 72764, 3677, 97222, 74233, 218669, 326712, 19160, 262878, 326727, 242046,
    189392, 68854, 67741, 325361, 183301, 326549, 326743, 326766, 326783, 325093, 264117, 326793,
    326806, 326816, 326837, 325449, 126789, 326853, 326606, 277168, 326612, 238979, 176763,
    326633]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [26584, 93897, 26, 66868, 66310, 52557, 34324, 160686, 34393, 34551, 69638, 71, 45167, 34935,
    10321, 79038, 770, 34487, 260659, 10131, 61677, 48895, 69850, 101526, 64530, 66348, 45901,
    103027, 205605, 79247, 63600, 34925, 369, 37570, 115507, 129677, 69872, 267641, 229026,
    150591, 189552, 61752, 39527, 43694, 103380, 12052, 37973, 129914, 266602, 15861, 31670,
    326877, 144323, 17394, 149342, 128727, 101057, 205700, 129901, 267671, 198630, 39560, 63213,
    205873, 161369, 12081, 282380, 80717, 143071, 158597, 163173, 147389, 303172, 261279, 153414,
    56126, 175973, 326696, 117855, 83852, 228301, 262199, 153470, 144386, 326368, 153548, 187835,
    223471, 55549, 159564, 117324, 295022, 208315, 74233, 5290, 35015, 95316, 35402, 35948, 39380,
    48601, 1518, 1773, 111844, 39539, 44087, 1634, 71019, 80437, 28711, 267691, 221442, 196147,
    325687, 96173, 180404, 266883, 112402, 29472, 103578, 69422, 325760, 81131, 127514, 185806,
    266730, 288107, 151092, 196175, 16387, 197277, 178101, 326890, 248014, 72017, 201180, 29788,
    272653, 67198, 136718, 235731, 14217, 81471, 12492, 206571, 243302, 143132, 209597, 209224,
    222678, 132370, 41204, 31689, 175839, 325187, 85267, 117865, 180035, 244140, 209701, 65738,
    18115, 73989, 16173, 55522, 18136, 117297, 267184, 63664, 195453, 103859, 181646, 72764,
    267210, 31968, 3677, 84314, 57253, 64430, 326727, 87268, 207033, 242046, 20114, 326904,
    326922, 189392, 267767, 98892, 326933, 326766, 325093, 325107, 124195, 326955, 290514, 154884,
    326975, 183741, 154942, 298543, 249448, 125457, 326983, 175431, 325573, 327004, 204949,
    111232, 122749, 246946, 211393, 26211, 298742, 122827, 325128, 165955, 128438, 327016, 122903,
    129095, 325586, 300070, 208099]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [126919, 63069, 27062, 69627, 266340, 293634, 38804, 247944, 108278, 37563, 37593, 10462,
    139296, 217476, 79873, 79132, 34608, 298924, 12039, 115841, 39482, 116127, 111571, 18087,
    4947, 199439, 101007, 266638, 29266, 53804, 266645, 70748, 147431, 82812, 54097, 208860,
    205741, 13569, 49795, 163552, 163371, 201227, 243673, 236625, 266770, 101497, 237006, 124897,
    41305, 138850, 206837, 325080, 296059, 172104, 292170]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [63069, 69627, 43789, 266340, 27006, 293634, 27062, 247944, 38804, 34769, 37563, 10462, 108278,
    217476, 139296, 34608, 79873, 125484, 12039, 1325, 27955, 115841, 39482, 111571, 18087,
    200631, 4947, 150746, 80514, 266638, 70876, 53874, 53804, 266645, 70748, 320056, 266668,
    82812, 272688, 81066, 97535, 43975, 187088, 62296, 49795, 163371, 243805, 243673, 236625,
    30348, 109051, 62493, 325080, 172104, 203208, 292174]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [126919, 38776, 43789, 49238, 193380, 217476, 10574, 79873, 37563, 10462, 34608, 37593, 125484,
    180190, 298924, 149889, 53808, 70748, 1325, 115841, 53920, 326504, 43893, 28500, 70876, 70705,
    101568, 63293, 53804, 1153, 30762, 81066, 62296, 83028, 272816, 49795, 243805, 201227, 243673,
    236625, 326517, 164255, 15877, 294934, 124897, 17643, 97178, 153039, 97222, 325080, 325891,
    327035, 327041, 292170, 327067]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [126919, 63069, 69627, 38776, 43789, 217476, 64049, 79873, 210723, 260969, 37593, 125484, 79132,
    149889, 53808, 180190, 298924, 290023, 12039, 116127, 294174, 46592, 18087, 83892, 327073,
    199439, 101568, 29266, 63293, 1153, 198159, 80454, 272163, 81688, 312853, 49795, 261261,
    54558, 163552, 163371, 243673, 266770, 82487, 38546, 153039, 262299, 97222, 322084, 325080,
    103892, 325891, 172104, 327041, 93331, 327095, 185721]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [93902, 9966, 69627, 52559, 34409, 94236, 165, 205406, 269596, 279232, 26973, 64451, 290,
    124470, 26829, 34750, 193319, 260710, 125484, 94028, 298924, 94374, 35176, 157782, 282290,
    61612, 79043, 37570, 139296, 111540, 27006, 49275, 53441, 34700, 68252, 208112, 142065, 383,
    48230, 34820, 94777, 285676, 10862, 125609, 327116, 298987, 279262, 217525, 123156, 284616,
    208675, 271374, 701, 70150, 220330, 43736, 27499, 79302, 268033, 107195, 168415, 148659,
    10631, 64908, 311439, 79247, 43893, 11711, 260903, 1029, 64699, 64124, 249953, 882, 208797,
    327131, 49905, 115698, 150514, 179235, 286031, 197551, 150587, 107055, 220133, 123126, 39179,
    260942, 53920, 39482, 270045, 53804, 35134, 290849, 163742, 287976, 39381, 1284, 44754,
    222292, 28487, 11836, 79873, 70515, 11420, 104111, 129958, 35071, 95133, 11989, 150781, 70705,
    71004, 36029, 271391, 124913, 1690, 266495, 30689, 287238, 35969, 284670, 64931, 43918, 1518,
    101634, 158900, 79707, 1523, 44111, 254348, 68502, 199735, 266579, 193900, 316110, 239605,
    199823, 101648, 236734, 62146, 45453, 3877, 81106, 124637, 261146, 200922, 284808, 327151,
    327152, 261539, 81953, 44134, 151331, 279322, 103649, 194080, 16402, 236611, 63246, 163173,
    82434, 71458, 136508, 112518, 188288, 54097, 36125, 189991, 286898, 142926, 81766, 55590,
    247105, 327181, 180558, 61856, 12395, 286930, 222770, 282490, 81146, 12827, 223163, 12833,
    128771, 35516, 327185, 285692, 67391, 13805, 14847, 168906, 193693, 72912, 243642, 187088,
    82016, 61880, 101784, 239576, 322715, 151150, 68674, 317595, 160838, 217800, 186925, 284705,
    2979, 175817, 97596, 30942, 112474, 38305, 164121, 14104, 82260, 14112, 270755, 208941,
    136677, 162065, 151480, 12492, 303198, 292504, 29865, 130074, 108988, 271416, 161824, 229113,
    116448, 167435, 284841, 123725, 129198, 241233, 82550, 97764, 327201, 286980, 241265, 82629,
    223014, 109016, 73587, 98016, 73667, 82680, 152684, 209307, 36647, 44320, 327220, 162345,
    109894, 325744, 31729, 123455, 96073, 144495, 143689, 287248, 40524, 62016, 63496, 285460,
    261491, 5270, 271438, 81664, 116624, 13533, 327236, 127735, 200134, 189284, 13747, 327251,
    261330, 300580, 49753, 243743, 261569, 325732, 13916, 63355, 285515, 68442, 223257, 322568,
    54496, 254928, 81471, 284720, 49820, 250415, 206571, 152237, 40144, 190020, 73266, 278066,
    327277, 181349, 180873, 96750, 235011, 186406, 268341, 44710, 83198, 83201, 45334, 273086,
    53058, 170036, 16651, 42919, 83383, 65070, 65083, 97872, 40912, 190141, 300507, 40971, 73565,
    287226, 55059, 55081, 142404, 247205, 31504, 17161, 170488, 3384, 270588, 3421, 282576, 85791,
    151943, 179596, 152772, 152013, 313135, 115154, 31641, 62380, 241408, 132370, 62394, 153438,
    109946, 144344, 181580, 18109, 152898, 55415, 64252, 132561, 200608, 205804, 62465, 250557,
    51173, 327289, 181619, 294369, 284919, 5110, 84218, 223099, 31955, 152104, 226721, 117336,
    243338, 271551, 13608, 206338, 67099, 38224, 71743, 101763, 71346, 199251, 327296, 147327,
    109749, 72224, 17826, 270143, 261933, 143190, 284759, 136797, 143826, 153141, 83111, 166842,
    72384, 102126, 83368, 223365, 223420, 236696, 153251, 44292, 181433, 164606, 285743, 218334,
    286850, 41169, 152660, 30231, 85021, 98124, 190446, 189930, 15744, 31605, 43280, 55276, 15877,
    117855, 261781, 325793, 327322, 140972, 132558, 17424, 123839, 322664, 327331, 327346, 73980,
    299310, 62044, 282478, 194343, 286992, 36859, 112848, 322825, 316672, 123709]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [178974, 143813, 327374, 83253, 96006, 109841, 123411, 268360, 50215, 152640, 102242, 132530,
    255971, 200605, 15975, 29184, 270961, 16177, 327380, 190617, 327403, 327423, 284940, 198795,
    190694, 327433, 18336, 144689, 250905, 32091, 327443, 288443, 327466, 302696, 195498, 262605,
    147952, 327479, 18527, 194453, 213031, 182004, 177545, 325829, 285532, 56636, 327500, 327512,
    322910, 327534, 327537, 327552, 56699, 235755, 285563, 5799, 18726, 268887, 251046, 18803,
    285007, 285021, 5842, 244585, 309477, 111734, 201997, 292610, 32200, 251253, 108536, 274379,
    327568, 145560, 258672, 133561, 114110, 327585, 202201, 285061, 267371, 248334, 295869, 6669,
    274467, 87179, 237736, 327610, 87213, 87218, 327622, 267755, 256483, 327642, 327651, 182586,
    182607, 299618, 260322, 327671, 148249, 111751, 327684, 327710, 325339, 323222, 20165, 327723,
    133885, 327740, 32461, 138134, 146148, 327757, 138160, 182705, 41538, 327769, 327784, 313490,
    302738, 245104, 20443, 68868, 325677, 98892, 138199, 271142, 327794, 283374, 327822, 327824,
    224371, 230928, 214230, 74762, 245169, 286721, 327841, 195925, 224425, 162468, 162492, 287295,
    227265, 219218, 327870, 164878, 198401, 327884, 302772, 153955, 7070, 327888, 256697, 172409,
    224714, 258722, 258748, 327910, 327933, 327936, 88253, 114314, 191857, 293337, 291418, 191879,
    159796, 327966, 287709, 269190, 287116, 287133, 256944, 67934, 32960, 327978, 327997, 275313,
    69128, 315387, 328008, 328020, 252113, 210174, 328041, 328048, 187649, 202881, 328074, 328082,
    328109, 235828, 328113, 202904, 264015, 328141, 323891, 325181, 154697, 257124, 326076,
    154715, 186803, 328145, 58966, 328162, 328180, 328201, 37167, 328214, 126726, 328229, 326089,
    203246, 126750, 323988, 328252, 264181, 275652, 264223, 259672, 234391, 328261, 199052,
    328284, 37168, 328296, 275811, 285108, 279455, 177731, 225103, 283725, 328312, 225130, 328322,
    328337, 103937, 328354, 173358, 285133, 328376, 328394, 328406, 328421, 220695, 328447,
    188920, 328457, 328479, 89857, 328480, 328501, 248755, 328526, 227425, 328532, 328553, 168028,
    287299, 328571, 248777, 22911, 179008, 319819, 301124, 328589, 328606, 324326, 257337, 8546,
    328622, 285170, 259460, 328631, 325409, 328653, 245926, 173860, 328666, 276092, 90548, 279965,
    328684, 328690, 44499, 328709, 264632, 328723, 99711, 232158, 328736, 328753, 161128, 220994,
    328770, 177781, 234476, 328791, 276445, 328804, 328826, 328847, 207600, 207616, 259494,
    328858, 328865, 264760, 328885, 328903, 328926, 328937, 326177, 257577, 328944, 328962,
    328980, 53252, 328995, 184679, 62745, 121234, 184741, 297573, 60442, 33718, 247539, 329019,
    207784, 329028, 121463, 329052, 329069, 62788, 156482, 156574, 91548, 204289, 329077, 271443,
    329101, 329110, 174649, 329120, 216254, 220736, 315436, 100058, 189437, 24594, 324510, 329149,
    329163, 219633, 240200, 121839, 284267, 297912, 124276, 324566, 149695, 301704, 278777,
    238603, 329178, 240544, 302247, 121945, 315484, 329188, 121980, 326225, 92198, 329210, 42171,
    238662, 329216, 78042, 299898, 285286, 329235, 265428, 242670, 146454, 228882, 325497, 265461,
    285330, 329254, 122085, 246681, 329277, 319906, 326267, 146527, 228914, 135247, 162924, 48007,
    185485, 329290, 329311, 265842, 316977, 269520, 329321, 168278, 34081, 329342, 265915, 163341,
    301560, 329353, 25891, 165791, 188096, 329361, 329379, 277478, 308626, 122556, 329400, 329415,
    227653, 176781, 325559, 239278, 277570, 175442, 204842, 329431, 292174, 175470, 329453,
    329464, 329480, 126906, 141871, 329490, 210643, 329518, 176927, 138664, 168295, 329521,
    136024, 157490]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [329537, 329560, 329583, 329598, 325611, 26469, 129654, 325621, 205313, 136177, 329611, 136192]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0,
  1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [47, 69611, 63941, 34343, 71, 38753, 45167, 157772, 48220, 34501, 103074, 69653, 94089, 107769,
    301593, 94304, 103048, 180162, 94333, 44611, 44589, 78849, 26744, 44638, 48894, 123101,
    103098, 37563, 100710, 10034, 260657, 43625, 285989, 266340, 66923, 61677, 34608, 10607,
    69668, 94692, 211452, 240706, 107079, 266365, 208511, 94391, 293199, 35815, 127389, 280766,
    70292, 94903, 66360, 150331, 1410, 797, 95045, 35281, 44700, 39324, 70277, 49862, 108867,
    80474, 198434, 259165, 282357, 197, 261020, 150746, 284640, 46058, 28068, 150730, 35889,
    158233, 163817, 35232, 49977, 54046, 115674, 177933, 70661, 12198, 266861, 158007, 95477,
    1478, 1823, 272336, 12174, 52828, 11728, 84626, 64169, 44603, 101582, 48901, 44079, 35260,
    280386, 53897, 95541, 269637, 46768, 158994, 206391, 271560, 299467, 169788, 175901, 74358,
    15086, 117589, 105446, 223051, 54052, 260924, 269619, 3707, 44660, 97316, 45281, 279570,
    158046, 35220, 70814, 1153, 205701, 79954, 48615, 103324, 1461, 266550, 28580, 11079, 260881,
    185747, 266603, 27955, 30742, 82812, 205912, 199795, 48323, 282384, 247846, 97412, 71182,
    72838, 2589, 39722, 3988, 96441, 164066, 273305, 188142, 168507, 329618, 269673, 62296,
    104930, 82403, 163371, 236625, 81505, 152198, 81544, 130507, 13352, 72171, 270924, 71503,
    36419, 131629, 248258, 233866, 153124, 185937, 101961, 179478, 273037, 322622, 261978, 104988,
    83322, 16696, 262357, 40876, 56337, 170048, 170064, 15229, 212002, 83527, 105536, 152511,
    282594, 47148, 171121, 262412, 200764, 241443, 74143, 44024, 35853, 72778, 1297, 46255, 11090,
    147431, 95430, 28440, 149121, 95697, 130367, 270775, 130429, 38194, 266902, 127515, 54839,
    39950, 71276, 28905, 12963, 95788, 266981, 329634, 116366, 267009, 3007, 73008, 170207, 40719,
    248917, 201227, 61916, 261395, 270815, 266761, 130017, 101884, 151565, 261307, 206596, 158699,
    14308, 84478, 261605, 101451, 152333, 212511, 17932, 325280, 55729, 73444, 44283, 65088,
    189839, 212019, 329662, 222411, 162264, 229708, 16803, 98341, 38514, 129506, 40467, 96091,
    3617, 218485, 131507, 329669, 48701, 144665, 329690, 18400, 18464, 194432, 98528, 284976,
    234006, 56671, 171607, 285539, 329707, 144999, 18819, 285084, 329714, 329736, 302727, 329752,
    182796, 202733, 329765, 285090, 283378, 6946, 274970, 183092, 275824, 33347, 285568, 75930,
    285595, 286054, 329779, 228705, 120354, 283777, 247916, 324150, 155315, 283860, 283885,
    329805, 329819, 329833, 329849, 8610, 165914, 99517, 76534, 90353, 329856, 289324, 264493,
    241688, 329876, 138942, 285255, 276992, 329899, 146398, 174949, 47926, 329916, 284356, 243097,
    238785, 319922, 285348, 240274, 284493, 128438, 329930, 66299, 285421, 325706, 329947, 266171,
    136109, 266228, 93830, 165830]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26, 298903, 9969, 34393, 195215, 26625, 124429, 37635, 515, 70015, 260801, 94522, 233539,
    100800, 208715, 260651, 63164, 108278, 271402, 26782, 169451, 10559, 261005, 260675, 195828,
    124604, 12081, 72103, 42728, 48601, 28325, 95342, 44058, 150833, 266468, 70544, 97446, 128651,
    67163, 54412, 164145, 236182, 226584, 211553, 13307, 180646, 273674, 188366, 73512, 4947,
    286282, 84108, 152044, 285441, 261888, 270847, 87715, 8287, 283772, 269423, 308123]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [114812, 285609, 78770, 26625, 260651, 128509, 34718, 100800, 124429, 515, 79157, 46044, 268011,
    195215, 286012, 11855, 10351, 228018, 285628, 106993, 107094, 272240, 52799, 27062, 260675,
    79382, 70030, 104453, 63124, 63164, 70015, 285634, 169451, 252731, 27606, 287204, 10559,
    208482, 270373, 279567, 195828, 290028, 268106, 136622, 268157, 259568, 62135, 28890, 212450,
    284776, 261888, 42728, 268228, 260951, 39527, 95186, 136405, 266476, 286837, 95564, 282400,
    170700, 2718, 13307, 180646, 130638, 40821, 123735, 128896, 262065, 262375, 255926, 66565,
    16143, 132718, 4947, 43315, 282615, 56255, 180757, 123962, 329952, 274028, 286043, 51280,
    20925, 263660, 8287, 283772, 185109, 24952, 269423]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [114812, 26625, 310113, 128509, 100800, 10351, 42584, 10048, 79382, 287204, 279567, 70030,
    272240, 52799, 94522, 260675, 94946, 39012, 11855, 63124, 286012, 27048, 366, 39349, 94459,
    290028, 70544, 223471, 208480, 268228, 150833, 35103, 268157, 259568, 62135, 13718, 169912,
    236182, 212450, 284776, 16143, 132718, 40482, 282615, 56255, 31928, 42728, 299058, 150707,
    80518, 124604, 136405, 163792, 266476, 286837, 95564, 52896, 129914, 272690, 151438, 176028,
    2718, 325264, 13152, 13191, 13307, 143165, 15018, 128910, 128692, 262065, 98008, 110164,
    286282, 152044, 43315, 97215, 287026, 262443, 123962, 286043, 190968, 20925, 74881, 263660,
    283772, 284205, 257759, 269423, 325586, 93848]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [298903, 114812, 103001, 34393, 195215, 27062, 37635, 34487, 79382, 42584, 310113, 27285, 52799,
    94522, 63600, 63124, 233537, 108278, 150707, 271402, 208715, 39349, 289936, 208480, 106993,
    286012, 10500, 28325, 70544, 236182, 107095, 44058, 150833, 290028, 260977, 259568, 128651,
    235473, 13307, 72103, 284776, 223471, 80085, 80518, 39527, 95342, 95186, 124604, 52896,
    322484, 176028, 325264, 268573, 211553, 130515, 143165, 294758, 322600, 96713, 131851, 188342,
    110157, 262064, 125294, 4947, 85849, 286282, 152044, 43315, 323299, 263660, 323588, 329970,
    214892, 8287, 120525, 300199, 257759, 229242, 326249, 232770, 325480, 308123, 324898, 325586,
    210695]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [47, 34343, 48130, 285609, 93909, 63124, 45167, 157772, 48220, 26625, 10014, 34501, 69653,
    103074, 107769, 100800, 301597, 94089, 48466, 129687, 34718, 128509, 44611, 10034, 27048,
    94333, 26744, 46044, 260657, 48501, 157940, 286012, 61677, 34608, 157821, 366, 10351, 44638,
    279567, 26931, 94459, 78849, 260675, 27196, 45791, 161234, 266340, 180162, 52590, 107094,
    285628, 193, 94946, 52632, 211452, 272381, 100831, 287204, 70030, 127389, 44575, 79487, 94848,
    43625, 285634, 66360, 150542, 259165, 49115, 38796, 11855, 44700, 39324, 46058, 49373, 27514,
    228026, 272319, 136405, 1052, 46022, 48901, 80474, 268157, 169445, 150746, 266550, 259568,
    1478, 261020, 1096, 163817, 11079, 115674, 12119, 44603, 268228, 290028, 101568, 266476,
    108867, 286837, 268106, 79954, 1461, 95541, 49977, 95564, 63209, 54046, 147431, 198434, 11728,
    158994, 46329, 3990, 82135, 168507, 73008, 170207, 227810, 17805, 71503, 101961, 261978,
    17904, 104988, 84626, 262065, 212019, 223051, 43315, 44024, 269619, 150730, 158007, 45281,
    1410, 124604, 70814, 46255, 62101, 101101, 205701, 48615, 286175, 185747, 266603, 62135,
    127515, 13718, 14796, 1991, 101186, 82085, 127795, 103350, 116366, 268549, 136977, 13152,
    236182, 13191, 62296, 104930, 110065, 169648, 81505, 261307, 81544, 284749, 180644, 52759,
    212450, 185937, 282550, 179476, 196555, 128910, 105446, 40847, 170048, 105536, 279934, 268698,
    56056, 14575, 14583, 38460, 97144, 131404, 262412, 149096, 200764, 112284, 189298, 279570,
    28367, 54066, 1148, 1153, 35260, 108381, 129914, 11090, 205878, 28440, 149121, 95697, 30773,
    80685, 282384, 268118, 97412, 130429, 38220, 72814, 13703, 14803, 71276, 71665, 2718, 250275,
    39722, 313161, 95788, 13045, 54449, 107942, 82281, 299467, 279894, 286216, 13307, 63747,
    206598, 81579, 72171, 287388, 128677, 239654, 269691, 35383, 36419, 103788, 153124, 40821,
    168617, 176098, 151636, 190351, 329988, 137197, 131838, 127296, 84596, 194161, 40876, 223401,
    5419, 83527, 329662, 222411, 229708, 110164, 218346, 102211, 143534, 187631, 113393, 273518,
    17246, 17248, 50271, 18059, 4908, 69087, 153379, 178159, 181600, 282594, 38514, 129506,
    286282, 47148, 40482, 153555, 96091, 152051, 18167, 31928, 97215, 330010, 329669, 287022,
    287026, 262443, 295220, 18414, 123962, 330031, 18461, 111956, 286043, 86353, 285090, 172255,
    330037, 99023, 231056, 161098, 183092, 183151, 32929, 37093, 287088, 283516, 330051, 220939,
    283521, 287146, 330070, 313835, 275824, 75930, 176908, 283772, 286054, 329779, 247916, 22794,
    330091, 228744, 285853, 329819, 283944, 90443, 330104, 91477, 184971, 284187, 77501, 284205,
    156700, 252248, 146319, 285255, 281305, 235869, 330126, 284356, 269423, 238785, 240274,
    330138, 287198, 138970, 93009, 271257, 284493, 34287, 227730]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69611, 114812, 71, 100628, 78770, 124429, 38753, 108722, 268011, 123101, 94304, 79157, 208480,
    193355, 280766, 52799, 208511, 104453, 107079, 100710, 63164, 10559, 49862, 39527, 44079,
    1823, 112021, 117589, 70176, 70661, 195828, 260951, 158233, 136622, 12174, 206391, 271560,
    236625, 44589, 150331, 12198, 266861, 42728, 199236, 35220, 103324, 260881, 27955, 330156,
    205912, 170700, 71182, 130204, 13352, 158699, 40201, 84478, 273037, 261605, 83322, 16696,
    74420, 4202, 141063, 282615, 56255, 241443, 180757, 86427, 51280, 285595, 155315, 66299,
    285421, 136109, 330165]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [100628, 78770, 124429, 94304, 128486, 268011, 198428, 94832, 193355, 63164, 108722, 123101,
    100710, 79157, 52616, 26812, 26794, 100675, 43665, 107079, 34588, 109243, 128727, 104453,
    287320, 287358, 10559, 136622, 112021, 310113, 49862, 28107, 94825, 287362, 330182, 39206,
    108759, 150821, 44079, 12020, 1823, 44787, 330156, 242133, 206530, 143090, 72120, 261605,
    150331, 12198, 129524, 35831, 42728, 260951, 199236, 52889, 70618, 208829, 177933, 280989,
    39922, 81242, 211769, 288106, 2633, 223171, 158699, 193716, 83322, 16680, 83409, 279638,
    96905, 241255, 101462, 209679, 85441, 97198, 141063, 282615, 56255, 86427, 51280, 330200,
    286338, 285816, 287338, 330220, 198038, 330235, 286565, 330251, 277134, 78318, 234732, 234758,
    265870, 285957, 330263, 330165]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (7, 8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [26591, 69611, 100628, 128486, 94413, 27785, 94191, 108722, 79157, 128538, 199409, 43665, 38815,
    100675, 287358, 198428, 293745, 287320, 94571, 280766, 330182, 287362, 42775, 128607, 10559,
    70661, 80390, 49545, 149391, 153598, 42728, 199236, 95342, 35994, 12020, 28557, 12174, 288106,
    330282, 143090, 130017, 236625, 193644, 85441, 282615, 330302, 51280, 285595, 198038, 126773,
    330165]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69611, 114812, 71, 100628, 94191, 108722, 79157, 94304, 293745, 48165, 208480, 199409, 280766,
    52799, 37567, 104453, 107079, 198428, 287320, 310113, 100710, 266365, 70661, 49862, 12198,
    44079, 242133, 101049, 158233, 163792, 1823, 12174, 206391, 271560, 325264, 236625, 74358,
    44589, 150331, 42728, 44660, 150833, 35103, 128727, 52889, 12020, 28557, 103324, 205912,
    38162, 178068, 288106, 269671, 130017, 101884, 130204, 13352, 158699, 84478, 273037, 116877,
    261605, 83322, 198719, 4202, 152511, 171121, 149391, 141063, 282615, 56255, 180757, 191058,
    51280, 161081, 231042, 285595, 198038, 138942, 330311, 136109]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (5, 8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [26591, 34343, 108718, 100628, 285609, 93909, 45167, 63124, 157772, 48216, 48165, 34501, 69653,
    94156, 100769, 48466, 301597, 101049, 157821, 293763, 48501, 128509, 94191, 94333, 38815,
    52616, 142050, 45791, 68283, 199409, 27785, 78849, 44589, 198428, 366, 310113, 10351, 27196,
    69886, 208511, 293745, 10048, 124481, 37567, 148643, 44638, 100869, 128538, 205604, 52632,
    161481, 260969, 287320, 175752, 44002, 280766, 272150, 63680, 211516, 115845, 272381, 317001,
    286837, 115734, 115674, 10316, 27514, 94571, 44700, 53676, 53767, 27244, 317039, 272319,
    35994, 48901, 80474, 317529, 259568, 211501, 330333, 94848, 266476, 320048, 70371, 12107,
    104506, 49373, 70661, 95342, 150833, 101568, 54066, 1148, 235284, 115645, 299058, 49581,
    163792, 28367, 112528, 169223, 293878, 48615, 147431, 101026, 287388, 266365, 294013, 35889,
    112284, 261020, 124604, 290028, 101101, 272336, 28557, 108381, 13703, 46329, 2003, 71276,
    71665, 329628, 103696, 255324, 273336, 190471, 117235, 56496, 12119, 44603, 261036, 97316,
    279570, 63293, 35260, 299082, 160813, 12174, 266603, 28440, 330349, 127515, 158994, 114976,
    13718, 176028, 125803, 250274, 12963, 313161, 127805, 82162, 325264, 268549, 136977, 13152,
    227810, 73062, 143090, 286216, 13307, 130017, 236625, 63747, 101884, 81544, 138753, 71503,
    237108, 153124, 16508, 101961, 95975, 151636, 126126, 329988, 261978, 164557, 304873, 131068,
    279934, 85763, 301982, 67296, 313031, 144218, 14575, 153379, 178380, 55334, 259413, 46631,
    153446, 171076, 47088, 330356, 325301, 47148, 18167, 149096, 104420, 267663, 128635, 268228,
    108759, 80518, 163817, 128727, 70876, 95564, 185747, 80993, 29365, 3799, 266693, 130363,
    62135, 81066, 270077, 128651, 288106, 330282, 272733, 37943, 169912, 151323, 189740, 13045,
    55675, 103350, 67418, 82316, 304259, 169789, 299236, 175905, 269691, 143165, 212450, 310751,
    36419, 117540, 131707, 116877, 112750, 107393, 228382, 131035, 15582, 189895, 193794, 164347,
    209679, 98180, 17248, 50271, 14583, 69087, 61971, 330377, 56126, 31660, 249780, 190487, 83860,
    132446, 325067, 262199, 131281, 205760, 291631, 190530, 16143, 3552, 181600, 97144, 41278,
    38514, 40482, 193644, 171121, 118161, 136921, 312943, 16235, 330388, 159588, 153605, 287026,
    212921, 123962, 194432, 98528, 223931, 330413, 330421, 188754, 330444, 288812, 330457, 224020,
    172255, 330477, 74881, 263660, 182975, 283516, 330481, 287146, 21776, 313835, 88875, 330499,
    267776, 224948, 306635, 227362, 183780, 260347, 124267, 306780, 176908, 283772, 330516,
    330538, 330549, 247916, 330562, 22794, 330091, 225319, 90713, 198124, 156111, 330588, 9424,
    9454, 330603, 330614, 246309, 330626, 62826, 276765, 246400, 138940, 330641, 134206, 330668,
    330674, 330691, 234758, 330138, 330705, 241917, 330725, 330740, 42480, 330756, 204901, 330778,
    26087, 324841, 252656, 100382, 319245, 48790, 246995, 302966, 284567]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [69611, 126912, 63941, 71, 34718, 58, 10014, 26625, 123101, 157940, 63159, 208480, 64655,
    108722, 94089, 61677, 103027, 37700, 266340, 27765, 94815, 161234, 205438, 34608, 79487,
    10034, 193, 52590, 158007, 44660, 1410, 1153, 80685, 3990, 81505, 151565, 233866, 35697,
    262412, 200764, 150707, 189298, 1478, 45281, 158233, 70814, 52896, 149121, 205912, 95697,
    30773, 73008, 170207, 299467, 330789, 72171, 185937, 84478, 179476, 97021, 293695, 85307,
    286282, 31928, 329669, 295220, 330800, 57300, 330823, 330837, 32684, 75930, 285595, 47846,
    146319, 330858, 330868, 330886, 136109, 165830]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69611, 10014, 26625, 34718, 108722, 100, 157940, 128486, 64655, 43665, 34551, 61677, 100675,
    100831, 94413, 94089, 161806, 193, 161234, 217477, 27765, 266340, 52590, 287358, 128607,
    149898, 260819, 1478, 94815, 259216, 268157, 330907, 287362, 46058, 42775, 158007, 45281,
    1410, 1153, 80390, 54022, 80685, 14796, 330182, 212234, 180013, 97021, 140496, 62416, 149391,
    35930, 70814, 80237, 48953, 30773, 312947, 1991, 39722, 3990, 315725, 73008, 62296, 299467,
    17805, 110065, 72171, 35383, 103788, 73238, 185939, 40821, 168617, 176098, 179476, 35697,
    175839, 97038, 293695, 286282, 281089, 31928, 330010, 287022, 330800, 57300, 244951, 330823,
    330919, 75930, 165251, 275947, 126773, 146319, 330928]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26612, 315672, 66868, 63941, 78799, 10014, 58, 34588, 26625, 100, 123101, 161806, 111319,
    100831, 79021, 63159, 100765, 94840, 186657, 34718, 157940, 235403, 330956, 69668, 161234,
    27720, 94602, 10647, 217477, 35155, 287358, 310716, 287362, 111507, 161221, 112116, 27793,
    48193, 158007, 45281, 12328, 115773, 44780, 95076, 330182, 212234, 180013, 279869, 312151,
    294029, 35930, 70814, 288035, 123190, 125773, 61719, 80390, 151010, 48953, 208822, 52896,
    268129, 268094, 149120, 310203, 315725, 17780, 292467, 330789, 131682, 179476, 127569, 229902,
    190354, 84545, 233757, 177978, 153338, 4851, 229771, 123803, 140496, 97038, 293695, 62416,
    320686, 295240, 57300, 230625, 330837, 292979, 330965, 58925, 275947, 321810, 217104, 330983,
    175483]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [69611, 315672, 69638, 66868, 63941, 71, 123101, 100, 58, 186657, 63159, 94413, 70544, 310143,
    27720, 217477, 302152, 63168, 310716, 52896, 1153, 330182, 79286, 44660, 70814, 54022, 130368,
    310203, 39722, 3990, 233866, 35697, 190354, 180013, 28068, 150707, 189298, 1296, 95417, 39137,
    208822, 35155, 14709, 149120, 30773, 80685, 239760, 112429, 81252, 158549, 315725, 73008,
    130458, 302534, 330789, 152325, 233757, 29164, 62416, 244146, 236972, 295203, 331003, 331008,
    330823, 330919, 330837, 32684, 292979, 20925, 331029, 183627, 243002, 330983, 330886, 175483]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [69611, 114812, 66868, 34343, 63941, 71, 63124, 48165, 157772, 38753, 48216, 34551, 64655,
    310113, 301597, 78849, 293749, 100692, 107884, 128509, 44589, 123101, 286012, 37563, 208480,
    42584, 27285, 34769, 103027, 101049, 69886, 210942, 331055, 287204, 208511, 69668, 279567,
    104084, 53570, 70030, 10048, 109367, 45958, 39349, 10034, 100710, 61677, 52799, 66360, 280766,
    39012, 34608, 195230, 266365, 150707, 35232, 11855, 115841, 94815, 35281, 80474, 53897,
    259568, 158233, 290028, 70544, 54046, 129914, 70371, 136439, 150833, 101568, 12174, 317529,
    115645, 28068, 70814, 205701, 35260, 266550, 1325, 28580, 63209, 302152, 235284, 115674, 1478,
    124604, 70876, 80356, 63293, 101101, 48901, 52896, 320048, 269637, 83028, 294926, 70661,
    150730, 299058, 44660, 80518, 1106, 35103, 163792, 268472, 142811, 149121, 205912, 46720,
    81066, 325764, 158994, 13703, 299467, 235473, 331063, 116000, 13307, 302534, 101884, 81544,
    74358, 102005, 102028, 302645, 85307, 267663, 12119, 269619, 45281, 95342, 103324, 11079,
    272690, 14709, 12654, 95697, 12339, 247846, 130368, 266902, 151438, 288106, 2003, 206391,
    206444, 284690, 39722, 319431, 3990, 209115, 55675, 273297, 325264, 83022, 73008, 170207,
    269671, 62296, 130458, 268573, 175905, 236625, 130499, 299495, 330789, 206596, 138753, 269691,
    73210, 237108, 233866, 153124, 229685, 126126, 261978, 104978, 164536, 117655, 83322, 196555,
    160991, 110157, 15229, 262065, 55029, 193771, 98042, 56118, 46631, 109921, 330352, 62493,
    132718, 181600, 223471, 171121, 152044, 43315, 54052, 11146, 189298, 46255, 1153, 95266,
    30742, 199795, 3799, 266693, 130367, 142832, 270775, 239760, 54193, 97412, 136647, 72823,
    176028, 72881, 30877, 71746, 29722, 54449, 107942, 40087, 158621, 13263, 299236, 151565,
    242319, 123678, 331084, 239662, 143165, 43127, 229668, 84478, 322622, 152333, 105446, 96828,
    56337, 65088, 128692, 4202, 5419, 236843, 127479, 50887, 329662, 65476, 83555, 50939, 212067,
    83860, 209361, 47088, 30407, 50319, 41278, 18115, 56496, 131507, 149096, 74087, 279427, 55577,
    74119, 326504, 112888, 112896, 329669, 110374, 250894, 331098, 98528, 273977, 133055, 295335,
    190968, 330823, 145932, 224020, 118683, 331107, 288874, 312374, 57670, 325891, 202733, 57812,
    325949, 323473, 286295, 219165, 331124, 283378, 292979, 182975, 87971, 331141, 256654, 323573,
    161081, 331162, 253231, 161098, 275043, 164945, 119304, 106270, 253260, 331174, 58835, 306635,
    234383, 331188, 210218, 316797, 331213, 247916, 225273, 324282, 326114, 331222, 91136, 331239,
    246309, 174362, 23990, 178724, 165457, 324456, 321587, 138942, 330641, 257759, 252265, 331251,
    134272, 324583, 331272, 329899, 229242, 227574, 174949, 216582, 219770, 232770, 25184, 308123,
    285348, 327035, 330740, 331285, 204901, 330778, 330886, 324840, 100382, 48790, 217286, 324918,
    329930, 329947, 325586, 331300, 93830, 93848, 168331, 331319]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [126912, 103001, 34324, 69638, 195215, 45167, 69850, 34501, 69653, 37635, 64156, 266340, 10607,
    64077, 107769, 260151, 37702, 66923, 44638, 79382, 239562, 94522, 34487, 197, 70034, 240706,
    228059, 107077, 104500, 46058, 285989, 10500, 261020, 106993, 35815, 101057, 82403, 10316,
    95477, 150746, 1297, 35220, 272336, 49977, 163371, 81505, 270924, 56135, 49862, 28325, 163817,
    129901, 260881, 185747, 169513, 322484, 285498, 71276, 80834, 248258, 117589, 273037, 163184,
    284776, 4278, 30348, 47087, 322693, 150331, 217742, 12198, 35889, 261028, 97316, 111844,
    140108, 286837, 44079, 1461, 95430, 13420, 82812, 268522, 130414, 143042, 128651, 250258,
    28891, 13045, 3007, 168507, 169934, 164145, 49795, 201227, 211553, 130515, 72171, 13404,
    71503, 36419, 29929, 325280, 131843, 73444, 16698, 162264, 152511, 322633, 31670, 267136,
    325187, 209356, 176962, 250745, 331332, 261879, 38514, 63659, 47148, 262412, 262287, 198854,
    56714, 331348, 64430, 331365, 331381, 323237, 323299, 325349, 329714, 302727, 182796, 119102,
    323588, 331398, 99830, 208416, 326249, 47926, 92377, 325579, 326348, 324898, 61453, 285421]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [26591, 126912, 100628, 45167, 34501, 48501, 94333, 366, 142050, 285989, 64077, 69653, 43625,
    100869, 161481, 37702, 266340, 157821, 10351, 44638, 293763, 260969, 58, 94304, 94191, 199409,
    44700, 35815, 44079, 211516, 107077, 104506, 149898, 66923, 312151, 261020, 46058, 193,
    330333, 280386, 49862, 95477, 150746, 1410, 108867, 286837, 272336, 48615, 101026, 82403,
    81505, 63747, 270924, 117589, 273037, 47087, 123872, 150331, 35889, 97316, 279570, 266476,
    169223, 108381, 185747, 266603, 40609, 62135, 197557, 46768, 13718, 268174, 38286, 13045,
    268549, 329618, 71955, 13152, 169789, 175901, 201227, 72171, 71503, 212450, 36419, 273336,
    16508, 185937, 101961, 273041, 329988, 294644, 267150, 97021, 178210, 185873, 325067, 262199,
    30348, 171247, 331417, 97057, 273602, 325301, 331332, 261879, 16143, 63659, 47148, 40482,
    262412, 200764, 287026, 123962, 194432, 330800, 331365, 331381, 331429, 330457, 323237,
    329714, 207152, 302727, 329752, 182796, 20925, 263660, 330091, 331447, 146319, 330674, 331460,
    285255, 26087, 252656]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (3, 8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26591, 103001, 69638, 108718, 45167, 38942, 94156, 34487, 63159, 34501, 142050, 48501, 94333,
    100869, 161481, 124481, 310143, 38815, 94191, 128538, 58, 157821, 10351, 260969, 69653,
    293767, 66940, 44638, 199409, 44700, 198428, 148643, 42858, 115939, 39659, 261020, 48615,
    211516, 53676, 128727, 1296, 101057, 63680, 169223, 293878, 101026, 80993, 310203, 80834,
    29964, 17870, 97021, 29164, 117235, 325301, 236132, 266476, 199748, 80237, 286837, 272336,
    28557, 108381, 208822, 95564, 37917, 185747, 38145, 80717, 197557, 270077, 12777, 158549,
    315725, 82162, 82316, 71955, 13152, 304259, 292467, 13347, 71503, 36419, 273336, 273037,
    35697, 164557, 233757, 267136, 153446, 325067, 62416, 291631, 171247, 16143, 47148, 19838,
    331429, 331008, 256578, 329752, 331483, 331495, 183627, 331508, 89937, 331531, 330674, 307962,
    93183, 330983, 175483, 252656, 93408]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26, 26591, 69638, 34324, 43789, 94156, 10409, 64156, 69850, 34487, 310143, 37702, 78819, 58,
    94191, 37635, 42858, 104491, 63159, 228059, 49979, 293767, 150746, 128727, 1296, 43694, 63680,
    111844, 280386, 1461, 28711, 37917, 53676, 82413, 228301, 325297, 322693, 49879, 240989,
    95477, 28325, 101057, 28243, 199748, 124520, 39137, 208822, 35277, 13420, 82812, 81085,
    197557, 130414, 177272, 28891, 221159, 266981, 13152, 201180, 211553, 292467, 13347, 31077,
    130255, 130515, 72171, 140292, 299569, 267136, 325187, 209356, 325067, 176962, 144384, 331417,
    331538, 250745, 262287, 305730, 320895, 263279, 219011, 331564, 189406, 302727, 182796,
    331483, 176763, 331574, 208099]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (1, 8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [26591, 9966, 58, 52559, 48216, 310113, 208511, 301597, 69668, 27069, 94156, 64461, 26765,
    266365, 27223, 293767, 157782, 125474, 69827, 66940, 63159, 38815, 193319, 101049, 123101,
    10354, 312787, 103027, 142065, 48501, 94191, 115408, 112122, 44589, 128509, 199409, 69886,
    139296, 111319, 27720, 100869, 64616, 331597, 315709, 79535, 310143, 266394, 61685, 314921,
    233556, 303055, 679, 70108, 228018, 42858, 195230, 52681, 235403, 94602, 10647, 300224, 79286,
    142098, 125773, 280766, 10574, 44660, 35134, 293878, 331610, 259568, 70371, 217612, 70468,
    64106, 125229, 112528, 61639, 104218, 293935, 115841, 104491, 235284, 42670, 161822, 166947,
    53731, 150482, 268094, 163738, 290028, 11711, 115773, 320048, 317529, 150591, 104420, 70661,
    64931, 222245, 1494, 80237, 11312, 1106, 38990, 35277, 43918, 136439, 1296, 80356, 158908,
    28108, 284670, 101644, 1757, 63680, 299022, 71019, 267655, 97312, 101568, 44754, 271391,
    35071, 35103, 36019, 150773, 11146, 70866, 12174, 240989, 128727, 208822, 299058, 180404,
    124559, 13523, 1891, 136669, 158994, 38224, 310203, 250274, 84355, 159041, 331630, 209115,
    261177, 294251, 63372, 331633, 294466, 14096, 40087, 286191, 158621, 254932, 36339, 222654,
    36353, 250415, 73092, 13347, 108988, 49879, 189625, 149044, 189312, 271551, 80717, 54193,
    211064, 45453, 180561, 267705, 96248, 142875, 321433, 254905, 36217, 13617, 123321, 128771,
    288106, 193559, 330282, 163919, 314976, 176028, 220777, 261330, 206444, 168904, 81961, 54129,
    13829, 97535, 49755, 103632, 177272, 30877, 71746, 285515, 13019, 200179, 101357, 68674,
    81344, 201066, 14906, 315725, 127790, 325264, 177393, 255675, 4033, 164123, 163628, 82316,
    83022, 116000, 175905, 280083, 101884, 152198, 292467, 80874, 123361, 331084, 259184, 161567,
    130255, 14279, 117463, 14345, 170253, 228250, 35697, 14438, 181368, 327205, 316709, 241360,
    14484, 4546, 4642, 31457, 45545, 200519, 153338, 262152, 327216, 14583, 31605, 62380, 69087,
    241408, 325793, 46631, 47088, 132718, 29192, 62014, 131384, 123457, 124793, 315573, 294402,
    285441, 105245, 303087, 74119, 116049, 12654, 239601, 314945, 112429, 210970, 236734, 282490,
    128651, 326661, 81853, 124650, 294416, 201000, 331657, 221159, 158549, 329634, 82162, 255726,
    112472, 270755, 268549, 54897, 14129, 82444, 67446, 330789, 97681, 140645, 237108, 180873,
    72297, 302333, 72332, 84520, 186406, 312961, 17870, 123725, 241233, 97736, 53043, 189772,
    282654, 152325, 164557, 15270, 107222, 180661, 84810, 115107, 31329, 125983, 125994, 50977,
    117048, 117058, 316939, 4636, 105674, 268410, 152572, 161996, 105121, 170488, 4851, 331676,
    309139, 152660, 152693, 108327, 151943, 300548, 220178, 30255, 304607, 108855, 15743, 15744,
    46619, 123803, 190511, 144323, 29164, 190275, 171053, 132457, 200605, 209361, 117190, 47133,
    144384, 236972, 123872, 171106, 261472, 325816, 113524, 315126, 200698, 16235, 74087, 55577,
    206192, 98386, 164809, 331681, 140126, 46292, 36226, 2003, 160818, 82041, 199859, 67418,
    103649, 2974, 254507, 303198, 268595, 16508, 181349, 96726, 105392, 153167, 31213, 116877,
    97764, 83201, 107393, 151675, 36511, 15289, 201284, 201309, 250393, 211119, 315742, 194271,
    152546, 15541, 151864, 3329, 85763, 131127, 315030, 136876, 301982, 294876, 164347, 15638,
    151956, 132275, 3489, 294644, 56126, 325744, 83860, 325067, 62430, 147853, 131311, 85313,
    331699, 331417, 331538, 266847, 4989, 123485, 312943, 326504, 316721, 102362, 50401, 167638,
    286817, 162145]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [112726, 29031, 61954, 46464, 300537, 62348, 132148, 187631, 331727, 15700, 36755, 244146,
    144435, 84006, 205804, 96065, 302672, 84112, 196685, 144622, 110374, 295203, 287264, 300737,
    331739, 171404, 331758, 177521, 86114, 196766, 331768, 295306, 268793, 198396, 331791, 194423,
    98528, 331800, 267259, 5915, 325841, 331819, 106026, 251095, 18935, 243391, 209747, 133335,
    295557, 331826, 315191, 295588, 331848, 315203, 209779, 323050, 133422, 290419, 331868,
    256328, 56996, 323127, 331882, 86883, 331903, 331916, 313386, 263001, 57086, 202128, 255113,
    331927, 62565, 331936, 57165, 331957, 270486, 285069, 57192, 253073, 331979, 309544, 269737,
    243242, 138014, 274467, 331993, 57261, 332006, 332018, 305671, 331008, 251359, 305683, 182563,
    223931, 332038, 332054, 206996, 188764, 320895, 182607, 332076, 332095, 332099, 228450, 65947,
    133838, 332121, 332137, 194598, 189406, 149641, 332144, 191347, 332160, 146185, 332191,
    332202, 332222, 332233, 332250, 146241, 134000, 224272, 332260, 69511, 57812, 332276, 41602,
    332291, 332305, 327808, 32654, 325954, 214223, 296233, 306060, 330837, 187220, 219165, 331126,
    153801, 235043, 332323, 332340, 296345, 332352, 249799, 332379, 323531, 227265, 327870,
    227281, 249813, 315347, 332399, 75363, 245400, 332407, 269157, 332431, 332444, 332448, 332476,
    256823, 332486, 21349, 275212, 332509, 306397, 325387, 183333, 176361, 332520, 235574, 332542,
    332555, 332567, 332580, 332601, 332622, 332639, 260562, 21776, 328020, 332641, 260584, 154545,
    88894, 290474, 154589, 332666, 316946, 332680, 330965, 207408, 330499, 115301, 331029, 332690,
    326783, 326016, 326040, 245608, 332705, 332726, 172980, 124184, 58835, 173030, 332749, 58966,
    208393, 328229, 323978, 259890, 119963, 264164, 99207, 188851, 124229, 332764, 192447, 328284,
    303090, 332772, 183848, 332791, 22413, 225104, 33387, 176908, 235169, 285133, 332801, 231855,
    316797, 316812, 199077, 332831, 301095, 317324, 332843, 99313, 245809, 128207, 332857, 328501,
    285162, 129289, 324236, 306928, 225273, 332864, 221781, 332883, 332908, 332923, 228751,
    332929, 332952, 225296, 179024, 238080, 173938, 271189, 332973, 173967, 163296, 246056,
    332977, 184280, 76863, 332999, 249197, 203531, 247507, 320523, 155878, 155920, 322136, 333020,
    51739, 23596, 333025, 314207, 333043, 215751, 257488, 9211, 316656, 333057, 203698, 215761,
    328767, 174245, 156141, 203752, 333072, 168788, 328847, 234483, 207600, 316974, 333100,
    333106, 333132, 297486, 193066, 177218, 246309, 333149, 166696, 330624, 333165, 297556,
    307541, 333173, 66079, 225503, 333192, 66087, 329028, 324439, 121463, 333203, 48414, 324456,
    331445, 297678, 333220, 160157, 248489, 219574, 314364, 166722, 204286, 286773, 310414,
    329101, 102881, 333241, 307810, 156607, 315436, 333251, 333264, 333283, 38704, 204395, 333305,
    321587, 225724, 48743, 278740, 307930, 330641, 134217, 45081, 100121, 238580, 51887, 146328,
    249345, 265260, 77788, 299834, 259135, 315476, 331264, 225816, 326276, 175061, 188072, 232870,
    25358, 165620, 333327, 333337, 333357, 122317, 315661, 278922, 122346, 221914, 333361, 333391,
    333392, 258104, 92722, 315518, 78467, 315532, 238951, 78502, 92823, 301478, 269821, 333422,
    157144, 333429, 333450, 160442, 92977, 333464, 157255, 333478, 141761, 298428, 333499, 169371,
    271257, 333506, 319114, 135520, 239192, 100330, 300058, 330983, 25964, 25971, 308626, 252633,
    26010, 333531, 333547, 333554, 246914, 139800, 267603, 248547, 331574, 175470, 175483, 333575,
    93444, 333594, 333615, 48790, 333621, 61404, 333642, 333661, 147004, 175552, 324936, 106899,
    136053, 149873]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43c450 := by decide +kernel
private noncomputable def c43c900 : List Nat :=
  [333676, 136071, 284547, 333689, 136134, 302967, 34301, 333708, 129125, 93850, 271299, 258369]
private theorem eq43c900 : m43c450 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1,
  0, 1) c43c900 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0, 1)
  ((c43c0 ++ c43c450) ++ c43c900) = m43 := (fastChain (fastChain eq43c0 eq43c450) eq43c900)
private noncomputable def c44 : List Nat :=
  [26, 52541, 63941, 100630, 66868, 69638, 48165, 63124, 157757, 34320, 34409, 49238, 26894,
    279232, 269596, 10048, 260692, 34453, 43789, 68252, 34700, 315981, 61612, 199393, 103018,
    107033, 94436, 66320, 37570, 35176, 383, 210879, 333726, 316917, 165, 205406, 310430, 38885,
    115507, 607, 78849, 109367, 45958, 104372, 78819, 34487, 64156, 114958, 104117, 311439, 48185,
    34609, 168415, 298924, 189298, 101057, 12107, 80302, 53920, 27774, 53808, 115832, 249953,
    270045, 196088, 1153, 142811, 115919, 882, 129958, 35969, 163792, 44111, 53676, 287976, 95109,
    1455, 199748, 101101, 124520, 267671, 70748, 95525, 53723, 220133, 270393, 35015, 124604,
    11989, 1533, 63293, 111844, 35260, 39137, 290849, 14709, 301620, 262191, 43893, 12119, 266579,
    150955, 1284, 150833, 1518, 70515, 300569, 129914, 266874, 220400, 54097, 333734, 36125,
    270775, 81066, 12777, 82102, 151331, 136976, 206537, 110065, 13307, 322725, 270948, 5575,
    36717, 36724, 17450, 268242, 287246, 80518, 28367, 108800, 79654, 37917, 143003, 268486,
    123545, 3777, 180782, 188288, 292460, 239760, 268522, 130368, 206261, 327236, 266902, 143042,
    72823, 200922, 117402, 304672, 327185, 14847, 317595, 164447, 199910, 71346, 290150, 104715,
    208941, 314995, 304259, 83028, 29008, 81471, 80834, 299495, 244295, 138753, 153326, 164282,
    15323, 46972, 83612, 270400, 167178, 31499, 117076, 218347, 247205, 4779, 190421, 65663,
    212388, 56054, 40387, 152025, 262171, 46592, 109894, 117847, 123868, 325297, 181600, 201454,
    144495, 171121, 164429, 107554, 150707, 79707, 115925, 43694, 70544, 28275, 80910, 193900,
    266693, 189660, 254927, 327181, 253886, 62175, 44134, 116256, 43975, 96363, 3990, 186925,
    2979, 97596, 4080, 40695, 299236, 73062, 217682, 302534, 130017, 143118, 236625, 130230,
    31077, 116448, 41031, 125921, 68453, 30125, 118080, 55146, 73803, 126277, 15474, 229570,
    113290, 333759, 113318, 67046, 250506, 131068, 107526, 17215, 212373, 152780, 333775, 15877,
    31729, 200608, 112846, 97062, 85858, 105823, 118161, 136921, 5110, 138850, 50353, 50393, 5270,
    322825, 117336, 310306, 230391, 218747, 211211, 182180, 206871, 213363, 315253, 274298, 86769,
    150191, 292610, 145489, 327568, 333778, 237672, 244878, 327593, 333802, 333814, 333834,
    333845, 333860, 333881, 32303, 330823, 224020, 333899, 213799, 111751, 333911, 333931, 325891,
    333946, 194714, 323366, 20441, 20455, 325909, 259213, 287116, 333964, 333971, 202904, 333995,
    21969, 334006, 334023, 183627, 257124, 89111, 328201, 196992, 173141, 246047, 334036, 334052,
    334075, 169032, 155739, 307170, 241774, 241821, 334087, 41983, 184384, 59993, 334096, 334124,
    316518, 314275, 234476, 328789, 174286, 23810, 321810, 121234, 276618, 219550, 334133, 210459,
    265542, 156937, 334148, 48007, 308488, 146798, 34081, 334171, 239183, 204901, 135789, 61290,
    330886, 282071, 319259, 334178, 122903, 325586, 26469, 226428]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [69611, 93902, 71, 38757, 107884, 26973, 79096, 61677, 315, 100710, 279262, 103127, 10034,
    69627, 27006, 34642, 107195, 39482, 124470, 208746, 39562, 260710, 160795, 70705, 68502,
    46255, 48901, 124913, 103324, 70852, 95670, 311091, 115645, 13420, 209356, 330352, 322676,
    95316, 28500, 112518, 254348, 35232, 95250, 205701, 11420, 52896, 199735, 63209, 223117,
    80993, 209024, 143026, 142926, 2506, 140069, 97412, 286930, 81106, 200134, 299364, 44202,
    175817, 82413, 14957, 143151, 161956, 13404, 334194, 299569, 267136, 228301, 327322, 180035,
    132561, 237208, 322664, 327331, 295022, 188714, 327671, 207266, 277555, 292174, 334221,
    217250, 298686, 176927, 334234, 271318, 165837]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [93902, 37512, 71, 45167, 108718, 38927, 26973, 100710, 124470, 34500, 148643, 111540, 27196,
    34820, 199224, 63168, 279262, 34750, 27006, 68283, 69627, 198428, 44638, 293960, 100, 26829,
    260710, 10351, 208112, 108317, 157821, 142050, 107195, 54066, 49946, 294013, 54022, 115645,
    211501, 35232, 70705, 68502, 150886, 124913, 260903, 35155, 12339, 279322, 13152, 65645,
    85791, 30316, 18109, 55426, 330356, 221957, 266468, 286845, 11836, 205701, 151010, 28557,
    103324, 44780, 95564, 199735, 268129, 272690, 2402, 80993, 1918, 286930, 81106, 189284, 13747,
    285692, 13805, 103696, 12492, 81544, 287388, 161956, 304873, 102210, 44320, 304556, 218124,
    179596, 190471, 299569, 327322, 181726, 320686, 123825, 110349, 67614, 334250, 274395, 334259,
    19838, 327622, 182586, 237777, 19953, 334277, 21664, 334294, 174362, 334308, 329361, 93183,
    246995, 334234, 334329]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [93902, 66305, 34341, 108718, 34500, 111540, 27196, 69871, 148643, 260724, 125196, 100, 107784,
    34820, 199224, 103127, 285429, 198428, 10351, 44638, 260706, 293960, 69627, 27153, 27006,
    208112, 108317, 101526, 43934, 42740, 39451, 139371, 211501, 45194, 281606, 294013, 109467,
    69728, 330956, 311091, 160795, 28500, 39527, 70835, 266468, 45378, 54022, 268129, 35155,
    13410, 124946, 12688, 268125, 56020, 304556, 110334, 62465, 169466, 30693, 35904, 288035,
    150886, 286845, 299082, 151010, 44780, 2402, 330339, 80993, 223146, 170668, 188316, 1918,
    2506, 300335, 81252, 103615, 300580, 82135, 30992, 123638, 44849, 161956, 304873, 200547,
    102210, 36616, 161008, 85021, 304528, 334341, 30316, 299583, 261781, 294934, 35773, 327322,
    166432, 179939, 181726, 294710, 334357, 330356, 322664, 30400, 304963, 29210, 105187, 110349,
    67614, 206173, 295085, 334373, 133550, 334259, 315302, 237777, 87334, 334394, 328182, 90908,
    297389, 316899, 160497, 62939, 334308, 334404, 334420, 327041, 334440, 334452, 324899, 205249,
    271318, 334329, 165837]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [66305, 37512, 38757, 71, 160686, 108718, 315, 34500, 100, 34642, 61677, 285429, 37694, 125196,
    43592, 103127, 247670, 45194, 10351, 236395, 27339, 10711, 100710, 69732, 254643, 611, 42740,
    109467, 39445, 208746, 260724, 79189, 294013, 42544, 101526, 35232, 13410, 79021, 160795,
    28500, 70704, 1429, 39560, 268129, 180522, 12688, 268125, 65238, 95316, 39527, 150856, 140108,
    151010, 293888, 180248, 12339, 2269, 326517, 315611, 73911, 260307, 56020, 304556, 315049,
    178145, 35773, 110334, 322676, 169466, 30693, 294021, 35904, 80551, 233647, 266468, 43934,
    48901, 129901, 28407, 70852, 223146, 112402, 209024, 81085, 1918, 143026, 2506, 81252, 151280,
    180607, 71726, 151450, 68442, 44202, 236595, 82413, 14957, 130499, 143151, 269691, 4341,
    144018, 84779, 334465, 190190, 197705, 102210, 96968, 334194, 299569, 326696, 29127, 228301,
    180035, 294710, 334357, 237208, 29210, 110349, 103843, 295085, 295022, 110439, 326712, 19192,
    334490, 334509, 118796, 329715, 315324, 208369, 33159, 334517, 59743, 334535, 160359, 122443,
    334549, 334404, 334420, 125471, 334452, 324899, 334562, 334580, 271318, 165837]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [93902, 100630, 45167, 34341, 315672, 26612, 108718, 48165, 157757, 34409, 63124, 34500, 100,
    26973, 34624, 111507, 269596, 198428, 35176, 260706, 111540, 68252, 27006, 27196, 34750,
    114841, 148643, 109198, 128538, 208112, 94840, 10048, 34700, 157821, 69871, 279232, 44638,
    94333, 383, 205406, 260688, 78849, 63168, 103022, 142050, 10351, 34820, 68283, 114857, 217477,
    199224, 293960, 282311, 311439, 11235, 186665, 317001, 124913, 303868, 211501, 53924, 287320,
    266468, 53723, 53767, 79021, 27514, 94571, 115734, 108317, 115645, 94413, 287358, 303806,
    101563, 111844, 211516, 249953, 12107, 287976, 27793, 330956, 286845, 39451, 80474, 882,
    290849, 112156, 1284, 35969, 163792, 28367, 115939, 70573, 53676, 220133, 112284, 266579,
    95342, 49905, 150833, 150886, 140326, 54022, 260903, 35155, 270077, 298924, 294013, 49581,
    35904, 261020, 270045, 63293, 35260, 44780, 95564, 268129, 330349, 38145, 240493, 109704,
    82102, 2880, 2269, 71346, 304873, 153446, 55426, 118161, 30693, 294029, 64794, 80518, 124604,
    288035, 101101, 299082, 95417, 150924, 44111, 266603, 80993, 149120, 208211, 288057, 130339,
    3799, 36125, 124946, 142832, 239760, 81066, 1918, 130368, 12777, 81170, 282728, 13747, 327185,
    67372, 300580, 67162, 82135, 151331, 52993, 186925, 65018, 236611, 329628, 143165, 310751,
    17826, 273336, 270143, 131707, 282550, 127569, 190354, 82542, 247205, 189893, 29078, 36616,
    190421, 85021, 334341, 65663, 179596, 262171, 190471, 109894, 249780, 117143, 180013, 152885,
    31729, 330356, 325301, 110349, 3606, 136921, 12119, 68378, 300357, 45238, 39381, 287246,
    68502, 150856, 1533, 151010, 28557, 272690, 266693, 188288, 170668, 268522, 151405, 185802,
    81252, 117402, 67099, 37943, 13805, 68442, 322715, 304236, 317595, 180617, 103350, 13152,
    299236, 17780, 73062, 123638, 13307, 143114, 287388, 143178, 83087, 151638, 159219, 166842,
    129198, 123378, 82550, 112750, 84545, 31221, 228382, 131068, 279934, 200547, 102210, 55925,
    144218, 209679, 50271, 43280, 55276, 153414, 259413, 15877, 98237, 117855, 334600, 140496,
    294934, 144367, 327322, 153507, 320686, 226529, 181600, 158861, 105187, 30489, 105823, 103843,
    72673, 67614, 171121, 56496, 84218, 149096, 282478, 159588, 153605, 334613, 334635, 218583,
    334640, 150189, 334669, 145551, 327568, 334259, 334674, 333845, 334692, 237756, 106177,
    330421, 237777, 333880, 288812, 32303, 224020, 333899, 87334, 111751, 256578, 313542, 271143,
    20616, 164830, 159693, 330477, 74881, 74911, 259213, 334708, 334723, 334394, 88875, 202870,
    334746, 257124, 334759, 328147, 124267, 306780, 257201, 334768, 313949, 275947, 89857, 283818,
    22794, 184430, 330588, 9424, 174286, 297389, 300033, 328962, 204037, 276618, 207715, 174501,
    62826, 276765, 248506, 314397, 334795, 334805, 189437, 316899, 233112, 160497, 34081, 62939,
    176771, 334829, 330756, 334844, 204842, 204901, 334440, 319245]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [26, 285609, 71, 63941, 66868, 69638, 61612, 69653, 69627, 175744, 124470, 27244, 1153, 205604,
    94777, 279262, 270393, 124481, 279869, 39137, 70544, 334855, 10631, 43893, 1455, 48615, 72823,
    279322, 104715, 138753, 218347, 44320, 153379, 178380, 150707, 189298, 95109, 70705, 52896,
    199735, 28440, 101026, 143003, 3777, 270775, 327236, 189284, 285692, 13045, 136977, 83028,
    49820, 236625, 12540, 97636, 218124, 152772, 18109, 255971, 123825, 250557, 327622, 182586,
    330823, 254843, 99725, 328804, 90908, 321810, 328980, 174362, 265842, 329361, 334874, 330886,
    334886]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [93909, 285609, 63941, 66868, 10014, 78799, 69627, 100765, 80, 69653, 61612, 196415, 48230,
    34718, 10316, 124470, 27785, 34588, 175744, 100831, 161221, 220330, 330333, 165, 157843,
    27499, 79302, 205604, 94777, 101026, 279869, 317039, 317043, 48466, 157940, 49269, 111296,
    94848, 196006, 10937, 108800, 53804, 108381, 27973, 334855, 229771, 178380, 281606, 310716,
    39131, 261036, 279570, 1455, 123190, 12007, 61719, 64908, 272336, 39137, 44808, 199735,
    185747, 286031, 29365, 327236, 286930, 285692, 279322, 136977, 73266, 178139, 167435, 212234,
    144163, 212607, 179573, 67296, 218124, 17248, 153379, 62394, 131281, 30367, 123825, 291631,
    322382, 327622, 230625, 182586, 292979, 287146, 328532, 328804, 321810, 121292, 265881,
    217104, 122501]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26, 78799, 80, 100831, 45171, 69653, 161221, 68231, 26894, 107808, 49238, 64156, 34434, 34718,
    27244, 26856, 69728, 196415, 157843, 205604, 94804, 285429, 63599, 68350, 317039, 139371,
    293858, 35015, 27774, 249489, 109467, 317043, 300300, 334906, 107110, 196006, 108800, 70835,
    12007, 70544, 48615, 82957, 12540, 334855, 229771, 178380, 30316, 131281, 123825, 137678,
    39131, 1455, 11836, 44808, 266874, 123545, 3777, 85596, 46720, 101142, 2506, 72823, 285692,
    282498, 71366, 104715, 97636, 4743, 38413, 169288, 188531, 105732, 161010, 44320, 179573,
    179406, 30367, 322382, 311664, 316187, 334923, 98425, 65876, 133550, 334929, 287146, 9771,
    166738, 316895, 258230, 122501, 327041, 330886, 334886]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [26, 66305, 66868, 69638, 100831, 69627, 78799, 80, 61612, 161221, 124470, 199393, 26894, 45171,
    26856, 64156, 37570, 103125, 285429, 94804, 27774, 157843, 205599, 34609, 10926, 78819, 69728,
    63599, 43893, 196006, 70835, 70544, 189660, 12688, 72823, 12540, 218347, 44320, 206173,
    295085, 35015, 150707, 189298, 1455, 108800, 196088, 39137, 266874, 3777, 180782, 2506,
    327236, 136976, 29008, 206537, 97636, 17215, 161008, 179573, 30316, 17450, 322382, 316187,
    98425, 110503, 133550, 334955, 334965, 330823, 146220, 182791, 99725, 328804, 9771, 315642,
    334148, 265861, 122501, 327041, 330886]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 100630, 111283, 315672, 26612, 48165, 108718, 157757, 34413, 80, 78799, 34500, 100, 37619,
    43592, 34673, 269596, 26856, 111507, 139062, 100831, 68252, 466, 78819, 34521, 27196, 94009,
    38909, 266320, 111540, 161221, 315981, 64156, 34609, 198428, 69871, 10351, 44638, 94114,
    310430, 27306, 10048, 293730, 94333, 109198, 157843, 285429, 160723, 63599, 42759, 69728,
    270381, 114857, 27875, 229277, 303868, 34718, 66972, 607, 316917, 48894, 27793, 10926, 107784,
    48185, 286883, 150511, 247836, 112058, 104061, 109467, 104397, 108317, 80302, 208683, 303806,
    112156, 94571, 129988, 109415, 70461, 111844, 12107, 300300, 179220, 160795, 267671, 249953,
    35015, 294013, 150856, 70505, 79654, 53723, 64794, 300357, 80518, 270045, 35969, 300283,
    266468, 286845, 45378, 140326, 124520, 115919, 28557, 70852, 28564, 39560, 11523, 80145,
    157923, 3777, 180782, 85596, 208211, 1918, 72823, 13718, 151450, 109704, 151331, 16947,
    229554, 270400, 200506, 36616, 30273, 40397, 262171, 107554, 196006, 53833, 268242, 150955,
    43694, 1455, 63293, 108800, 70835, 199748, 35260, 123524, 299082, 151010, 272430, 54022,
    39891, 80966, 222039, 123545, 80993, 149120, 46720, 294138, 12688, 180337, 169861, 114934,
    314972, 12777, 35315, 13684, 37943, 54303, 67362, 300580, 67162, 82957, 82135, 71366, 123638,
    310751, 300635, 82542, 82550, 50717, 117657, 41031, 105566, 68719, 164282, 180705, 41089,
    200547, 161008, 179573, 313031, 30489, 143677, 136921, 206173, 295085, 150707, 49581, 95342,
    288035, 101101, 70544, 115939, 70573, 95417, 142811, 1779, 199767, 44780, 266874, 288057,
    293223, 124946, 81066, 268522, 101142, 254919, 68420, 2506, 270077, 206263, 12762, 282728,
    81252, 28829, 13784, 116256, 43975, 55645, 4031, 82962, 82102, 2880, 2269, 104715, 71951,
    236610, 136976, 29008, 291569, 12540, 97636, 31077, 142156, 270919, 36418, 233867, 178974,
    130639, 50656, 129198, 190354, 163198, 73325, 112750, 84545, 85642, 84575, 304751, 167488,
    16885, 66817, 144063, 201256, 105613, 55146, 46981, 212349, 15526, 212362, 333759, 38413,
    102210, 169288, 188531, 189893, 105732, 190421, 334341, 153358, 137516, 161618, 69427, 316187,
    105187, 110349, 313043, 103843, 171121, 3606, 158866, 29242, 334923, 30686, 98425, 334635,
    316751, 149995, 302696, 18464, 334991, 221644, 311736, 300878, 313333, 255091, 251216, 191101,
    237577, 313372, 133550, 315302, 98846, 313452, 207171, 335002, 313657, 315884, 21178, 259213,
    315991, 335010, 334394, 88875, 210169, 22372, 335033, 8124, 313930, 173322, 313949, 316817,
    102692, 99296, 275947, 324178, 314032, 235066, 283818, 335047, 33486, 155739, 215633, 155893,
    161726, 184430, 315411, 335060, 9771, 307761, 314397, 189437, 316010, 49061, 25488, 298298,
    316895, 334148, 316899, 265861, 93068, 335086, 93135, 62939]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 52541, 69638, 34341, 27006, 45171, 10468, 27153, 260688, 63124, 199393, 208112, 114958,
    311439, 103022, 42742, 39428, 157821, 317001, 34487, 279232, 298924, 80551, 1284, 39527,
    43934, 253604, 35176, 150833, 196088, 71102, 44111, 239760, 327185, 199910, 303161, 5575,
    34700, 169466, 43893, 107065, 163792, 68502, 1518, 80373, 68520, 95564, 37917, 268486, 36125,
    142832, 193530, 142941, 81113, 178949, 317595, 206537, 103715, 15323, 159374, 73803, 190190,
    17215, 304556, 261732, 55276, 181600, 131446, 137678, 153060, 62094, 278262, 150191, 335094,
    146220, 162583, 169032, 215619, 114593, 315642, 157091]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [93902, 26, 34341, 68231, 27244, 94840, 27006, 45171, 10468, 68283, 208112, 107808, 34750,
    34434, 317039, 157821, 260688, 311439, 27514, 317001, 334855, 317043, 68350, 79262, 107110,
    1284, 12007, 40568, 137678, 152079, 161493, 107065, 101563, 28367, 80373, 95564, 44111,
    130339, 142832, 239760, 322715, 317595, 17552, 158861, 278262, 65876, 335108, 162583, 114593,
    315642, 335135]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [34341, 9987, 63100, 27153, 68231, 267994, 157821, 27777, 157866, 124477, 45171, 61612, 34487,
    10468, 114841, 94061, 64043, 34434, 107808, 42742, 100765, 45818, 68502, 39428, 79262, 317001,
    317039, 147423, 49124, 279232, 39527, 95130, 317043, 27736, 334855, 104295, 45238, 71102,
    43934, 80373, 189540, 28690, 253604, 335149, 205907, 130339, 2553, 261732, 169466, 293942,
    161493, 69445, 80551, 107065, 12294, 68520, 199740, 1243, 188156, 193530, 104883, 272476,
    201042, 220168, 13035, 317595, 14888, 228382, 84761, 15323, 310487, 30056, 15408, 252790,
    35735, 167237, 17552, 131446, 30575, 62094, 278262, 218557, 218583, 295231, 315748, 305359,
    335162, 6127, 316276, 335174, 335108, 323834, 162583, 316467, 335193, 114593, 315929, 335213,
    317019, 25562]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [26, 52541, 69638, 34341, 9987, 63100, 34320, 45171, 267994, 61612, 27153, 10468, 199393,
    157866, 114958, 311439, 205406, 42742, 39428, 34487, 124477, 79262, 49862, 39527, 71102,
    43934, 49124, 56020, 753, 293942, 158389, 1284, 196088, 147423, 44111, 239760, 199910, 303161,
    34700, 169466, 161493, 299324, 80551, 107065, 1429, 95010, 293888, 37917, 335149, 193530,
    142941, 81113, 2095, 206537, 181293, 84777, 15323, 5461, 73803, 105112, 17215, 304556, 261732,
    131446, 153060, 62094, 278262, 237026, 126602, 315324, 146220, 335108, 192098, 114593, 315642,
    25562]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 26, 66868, 100630, 69638, 34320, 108718, 157757, 34413, 34500, 37619, 100, 26856, 43592,
    269592, 27153, 37593, 160723, 27196, 466, 34700, 10048, 94009, 10351, 44575, 61612, 37659,
    34487, 103018, 78819, 266320, 107784, 260724, 285429, 45194, 64156, 34609, 37694, 165, 27653,
    254643, 229277, 42742, 298924, 205406, 27254, 66972, 311439, 272286, 101526, 853, 27830,
    48185, 169466, 70835, 836, 104397, 108317, 70236, 53808, 28020, 39527, 45378, 312836, 157923,
    12107, 247836, 69732, 294013, 160795, 109467, 314929, 35904, 150955, 95109, 150856, 101057,
    196088, 115919, 39560, 188156, 53723, 35015, 196006, 28500, 299324, 80551, 1284, 71102, 44111,
    268129, 80145, 42605, 16947, 64872, 64794, 35983, 111844, 43934, 101101, 28564, 115832,
    311091, 266874, 170669, 188316, 151331, 199910, 303161, 44849, 301620, 41031, 200506, 5575,
    83743, 56020, 30693, 43893, 72778, 268242, 115925, 293917, 1429, 195359, 1455, 108800, 288035,
    199748, 70544, 299082, 151010, 95010, 293888, 79654, 267671, 70852, 95525, 54022, 11523,
    37917, 13410, 39891, 268488, 123545, 330339, 180522, 189991, 12688, 239760, 1918, 2506,
    268125, 143050, 12777, 81113, 72821, 29576, 304680, 180355, 177967, 151450, 71804, 4007, 2095,
    104715, 40695, 14957, 206537, 217682, 291569, 111426, 31077, 244295, 84777, 15323, 180705,
    180721, 105613, 291668, 118080, 229539, 83612, 190190, 41089, 15526, 218347, 260307, 144124,
    102210, 36616, 190421, 161008, 179575, 304556, 40397, 333775, 262171, 181600, 110349, 313043,
    206173, 295085, 5262, 237026, 3707, 53833, 40540, 43694, 70704, 140326, 95417, 28407, 1779,
    35470, 3777, 180782, 223146, 123277, 292418, 248868, 36125, 189660, 294138, 299176, 142832,
    302510, 193530, 81749, 206261, 81170, 299364, 28829, 299392, 54303, 327251, 71726, 67162,
    116710, 104911, 2269, 95848, 136976, 29008, 302534, 143118, 103731, 299495, 142156, 4341,
    117760, 334465, 125921, 151742, 108042, 229554, 67266, 212349, 197705, 212362, 333759, 17215,
    201374, 68765, 35754, 152780, 261732, 69427, 105202, 103843, 31876, 29242, 233972, 44336,
    138850, 110439, 182180, 335229, 313333, 255091, 290387, 315253, 254744, 251216, 150191,
    133631, 333802, 305553, 315302, 67719, 313452, 126602, 335243, 315324, 333931, 296101, 146220,
    333946, 296138, 182791, 20455, 335002, 335256, 335276, 335288, 154347, 75507, 21264, 7463,
    32796, 335301, 253337, 318317, 296604, 335313, 313776, 259213, 58355, 210080, 315991, 335010,
    335335, 192098, 283605, 313804, 307131, 76787, 155893, 315411, 314275, 9771, 99970, 307761,
    315617, 315642, 219927, 315489, 335354, 135014, 285362, 185286, 122382, 92738, 111804, 334148,
    135352, 335371, 93009, 160497, 34081, 93121, 324899, 266125, 335385, 335396, 226428, 271318,
    334329, 165837]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [266310, 52541, 37512, 38776, 160686, 94231, 34642, 100710, 10711, 107033, 279232, 94436,
    114958, 27339, 64049, 48165, 217456, 44551, 189298, 266529, 104372, 228042, 303067, 199393,
    42544, 315981, 79189, 95316, 1153, 222039, 42758, 270045, 163792, 107963, 249953, 293984,
    220400, 2438, 81066, 68442, 315049, 201454, 49862, 12119, 11684, 63293, 28367, 28179, 39137,
    292460, 209024, 143026, 327185, 186925, 326517, 144026, 175943, 46972, 270401, 64207, 262135,
    131068, 30216, 335417, 316187, 18136, 63794, 164429, 107554, 211211, 326712, 335433, 213363,
    274298, 267974, 244878, 329715, 210038, 325891, 58540, 334517, 335443, 297389, 216173, 77358,
    334562]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [52541, 80, 279232, 68252, 34673, 44638, 107033, 78849, 10711, 316917, 310430, 114958, 303777,
    27339, 607, 293730, 104117, 27875, 80302, 48165, 315981, 34521, 69871, 104372, 27306, 270045,
    1153, 201454, 199393, 300357, 163792, 1518, 249953, 300300, 222039, 82135, 180617, 123638,
    200547, 315049, 105187, 144495, 67614, 62094, 278262, 98425, 12119, 189298, 266579, 107065,
    150833, 129988, 63293, 266468, 286845, 142811, 28557, 39137, 80966, 80993, 81066, 327185,
    164447, 186925, 71951, 304259, 68719, 68453, 270400, 46981, 31481, 83675, 131068, 316187,
    164429, 107554, 30686, 300878, 313372, 244878, 325891, 20441, 9424, 90908, 297389, 314397,
    316010, 156937, 298298, 316899, 62939]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [52541, 315672, 9987, 80, 260650, 68252, 100831, 34673, 63100, 26898, 10468, 38909, 267994,
    160686, 315981, 80302, 44638, 208675, 270381, 42544, 42759, 114958, 303777, 94231, 293730,
    607, 10711, 39428, 48165, 124477, 558, 179226, 286883, 239546, 79262, 316917, 94711, 199395,
    285620, 310430, 158389, 270045, 147423, 300283, 249953, 300300, 44203, 123638, 200547, 315049,
    294737, 293942, 49862, 107065, 300357, 129988, 28179, 266468, 286845, 28557, 81066, 169863,
    71951, 312881, 181293, 68705, 270401, 295030, 127124, 244103, 143535, 105732, 62358, 63794,
    144495, 67614, 107554, 153060, 62094, 278262, 300878, 171812, 87097, 114593, 90908, 297389,
    314397, 77358, 335457, 316010, 308189, 62939]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69611, 266310, 43536, 38776, 160686, 80, 63100, 34642, 26898, 558, 293792, 27339, 217458,
    34673, 228042, 260650, 124477, 44551, 303067, 94047, 79262, 179226, 293980, 293730, 158389,
    63293, 80400, 2438, 61752, 95316, 107065, 163792, 28367, 107963, 1153, 286837, 205897, 222039,
    209024, 81066, 169863, 127514, 116221, 151280, 68442, 31031, 305035, 4489, 175967, 16173,
    316187, 63794, 164429, 302574, 294737, 287248, 300878, 274298, 314397, 77358, 26450]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [26, 9974, 66868, 37512, 52557, 34324, 160686, 208480, 205406, 27153, 27081, 78869, 108749,
    107033, 208664, 43789, 94156, 26765, 34642, 48895, 37593, 217456, 165, 78819, 260659, 272134,
    42544, 208649, 79096, 125484, 37635, 69850, 298924, 42758, 10290, 34935, 268012, 770, 46043,
    279559, 94436, 48230, 300190, 64607, 27720, 44002, 335483, 271374, 193400, 37813, 10711, 611,
    157994, 335497, 115507, 247670, 79335, 101526, 254643, 160779, 793, 124506, 271400, 42740,
    177302, 266529, 107127, 310691, 104218, 64007, 79673, 142091, 284624, 260942, 43694, 79654,
    53808, 188174, 303067, 268242, 129901, 79989, 64699, 228059, 221064, 208746, 95316, 267655,
    30689, 95525, 150597, 193476, 335504, 293984, 310163, 64106, 35402, 28500, 53833, 95417,
    39562, 53899, 149889, 28711, 320056, 150591, 150492, 35015, 180330, 95516, 71019, 199628,
    128629, 108759, 80551, 39380, 1494, 97312, 95109, 128727, 44087, 1779, 44024, 195829, 254338,
    39527, 97337, 28367, 35994, 111844, 267671, 1724, 1757, 27955, 240979, 282186, 101057, 63293,
    1153, 115832, 101568, 115813, 1429, 28243, 43934, 115925, 163792, 267691, 35474, 189660, 1891,
    314945, 236734, 81066, 48323, 2793, 13023, 2800, 109525, 38301, 112472, 196147, 30762, 325687,
    189312, 195375, 170669, 140126, 299328, 209024, 12339, 81749, 206261, 170150, 61856, 143042,
    261177, 68442, 14906, 303161, 104715, 2974, 226828, 236595, 136976, 72031, 303637, 335527,
    299236, 29008, 326517, 105613, 201280, 132046, 300537, 67266, 212737, 316937, 67046, 36586,
    113444, 244140, 47133, 144386, 189625, 3777, 149044, 180782, 199795, 81037, 170674, 304162,
    209454, 54219, 335549, 2558, 160883, 185806, 116205, 175868, 127748, 169607, 206429, 13784,
    168904, 107988, 187079, 331657, 49753, 268293, 185785, 335556, 226779, 61882, 237051, 163595,
    279334, 308969, 104911, 29737, 44202, 40087, 83028, 201180, 136718, 40695, 267055, 96544,
    175893, 303172, 81471, 82444, 211553, 335569, 143118, 14240, 72127, 149948, 130238, 335598,
    123361, 259188, 302613, 164255, 180625, 82487, 97820, 55759, 185971, 15240, 304490, 302647,
    287224, 83555, 218330, 272923, 310240, 125921, 4497, 64207, 229570, 14518, 311643, 319497,
    66595, 195714, 190421, 335417, 68765, 333775, 117118, 240503, 178355, 262191, 65685, 326877,
    153438, 326696, 117145, 181580, 116546, 228301, 109051, 299986, 331417, 294358, 85353, 223471,
    228319, 29210, 171106, 18136, 50322, 131406, 5137, 322676, 286992, 152104, 127688, 124569,
    322693, 299167, 292460, 325760, 72821, 127514, 284806, 299364, 330282, 163919, 211792, 272117,
    169912, 151280, 180607, 97518, 163934, 13864, 96363, 16387, 28957, 151227, 164121, 253980,
    143071, 217682, 123678, 44849, 29887, 83297, 127296, 316172, 273674, 15215, 50168, 140410,
    335607, 128942, 222943, 244320, 4286, 198729, 190141, 159302, 162235, 41031, 144018, 175943,
    67029, 270421, 161581, 305035, 139478, 132010, 31333, 151762, 83612, 117022, 335629, 167178,
    197705, 84896, 218347, 5575, 335641, 189369, 164323, 144124, 41152, 268690, 85763, 83693,
    218394, 151891, 3420, 15612, 335661, 132204, 15638, 321415, 190442, 152780, 294896, 221436,
    320121, 189930, 162353, 164713, 113424, 164368, 222678, 36755, 143590, 299569, 153414, 175973,
    126308, 170539, 17450, 180035, 64252, 56160, 97062, 237208, 326368, 250745, 299596, 30386,
    261465, 233818, 158835, 123451, 209406, 63473, 31876, 262268, 144557, 97178, 17679, 118161,
    44336, 3645, 287248, 72732, 212713, 326504, 74208, 237026, 188423, 1950]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [101736, 116221, 12872, 217957, 81493, 253542, 65424, 299539, 65456, 300507, 187795, 31272,
    108042, 250686, 167530, 271613, 266805, 152660, 166060, 63446, 206690, 131177, 40387, 319394,
    294646, 46631, 29164, 186046, 117865, 335678, 109976, 194322, 62014, 138850, 335680, 85555,
    295022, 239945, 144794, 335705, 335727, 213068, 335743, 118430, 335752, 335761, 300828,
    287492, 295384, 335781, 335806, 335821, 335828, 251031, 315821, 335850, 5857, 113862, 145151,
    262772, 335861, 218747, 269722, 211211, 206869, 335881, 305368, 309376, 335897, 213381,
    290387, 19160, 267283, 86769, 237540, 19192, 335914, 310649, 267974, 335925, 331903, 6349,
    335948, 19393, 331927, 171803, 133572, 335952, 110521, 243242, 333814, 249672, 138014, 57261,
    335980, 333881, 19953, 300004, 288839, 213799, 335995, 111751, 336011, 336023, 57472, 20124,
    219011, 210817, 127941, 260180, 333911, 189392, 329715, 66656, 148335, 336046, 323318, 32478,
    126596, 327769, 248720, 336061, 87589, 237853, 210038, 57717, 6777, 336070, 172148, 325989,
    326000, 286099, 332405, 231181, 45663, 336083, 263808, 263855, 119537, 251760, 321326, 253661,
    306339, 275179, 286327, 336103, 21349, 183301, 256881, 88651, 32896, 296687, 287089, 336116,
    44454, 336137, 330061, 336146, 336171, 336188, 335335, 192098, 327997, 336194, 7751, 253686,
    281178, 183474, 210145, 58649, 336217, 336229, 333995, 202935, 336242, 336256, 264011, 264038,
    124195, 336280, 336302, 214735, 336310, 328201, 192267, 192286, 328210, 208393, 336330,
    155437, 336346, 173701, 59380, 336364, 316061, 336369, 336388, 315904, 245902, 120718, 23003,
    59442, 330235, 76491, 159993, 336401, 128284, 336427, 297246, 245936, 336443, 303037, 120849,
    155569, 53244, 336451, 326816, 155615, 336478, 336491, 336501, 336521, 334060, 334517, 336528,
    336545, 241782, 165340, 336570, 195013, 238494, 336584, 121091, 276279, 90621, 316840, 174128,
    334096, 336593, 336609, 336627, 307308, 9138, 336647, 195103, 203706, 336656, 315411, 328826,
    162754, 9367, 336683, 193049, 321896, 260412, 336699, 311948, 300033, 257561, 166644, 336710,
    60210, 333106, 336732, 336736, 326569, 299789, 297558, 24069, 333173, 64293, 24184, 329023,
    216125, 336754, 199159, 165929, 156517, 248157, 216173, 336775, 197442, 336791, 336808,
    178743, 315617, 336830, 24468, 187404, 179905, 177005, 177852, 336835, 336854, 315642, 91705,
    77508, 336866, 216542, 92209, 258954, 78042, 129305, 216582, 336881, 243073, 325449, 325471,
    228867, 150223, 174995, 299916, 336904, 336925, 176637, 225969, 329256, 336934, 278870,
    336959, 259980, 326853, 243097, 243414, 325511, 299938, 326267, 326606, 161162, 160301,
    142576, 336963, 252450, 336990, 333327, 319940, 336997, 315661, 207832, 337017, 285933,
    265618, 135145, 185355, 242712, 300058, 233191, 337033, 93259, 337050, 233285, 298583, 267813,
    337057, 100409, 333575, 334452, 337086, 327095, 217265, 63053, 334562, 337095, 337104, 235628,
    337120, 141956, 122903, 324959, 302929, 78566, 141973, 337147, 337165, 331319, 208109, 326367,
    169159, 165837]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [93897, 26584, 69611, 63941, 126919, 9964, 38757, 195215, 38776, 49238, 69638, 71, 108718,
    49318, 79024, 10335, 70211, 100710, 266322, 64530, 64156, 315, 44574, 35815, 10131, 34925,
    109308, 37570, 64049, 217476, 10574, 66348, 69872, 103027, 53570, 136220, 369, 299960, 210723,
    163742, 151025, 49862, 48601, 46255, 299083, 142811, 80437, 103380, 37973, 132370, 29127,
    83844, 322652, 85267, 137551, 35232, 68502, 199749, 140108, 80400, 158280, 124524, 199760,
    266550, 158935, 49977, 140204, 169812, 180404, 130334, 271525, 294174, 312861, 12492, 322633,
    56126, 15869, 117855, 190487, 188372, 209356, 294934, 164415, 132563, 177482, 190557, 322801,
    201454, 195453, 55549, 117324, 5160, 74107, 262287, 206218, 104421, 61752, 45229, 1478, 28325,
    101211, 35103, 71068, 107974, 39539, 48901, 1634, 95670, 1690, 12052, 221442, 127503, 303980,
    130095, 2368, 96173, 223117, 260095, 337179, 12654, 81688, 243623, 80717, 210970, 228169,
    206284, 130397, 299211, 151327, 13002, 67163, 317594, 84386, 166332, 169732, 167285, 168526,
    29788, 163173, 322502, 168530, 235731, 272202, 49795, 299474, 129503, 322721, 38395, 96641,
    334194, 179406, 98216, 199927, 105781, 144323, 17394, 255997, 56152, 176962, 126347, 228404,
    267169, 124897, 55488, 85849, 84108, 117267, 85858, 4996, 38546, 159564, 153039, 16331, 45601,
    72764, 262299, 3677, 337190, 182486, 64416, 258697, 263166, 334484, 337213, 224004, 202432,
    256515, 47329, 57516, 67719, 57610, 337225, 194642, 87522, 263431, 57670, 68854, 337241,
    325891, 207266, 267767, 337263, 337268, 337282, 337300, 62754, 174444, 337326, 193135, 319843,
    337338, 193141, 337350, 125471, 122548, 26053, 210856, 337369, 239359, 93475, 176913, 327067,
    34301, 300070]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [66310, 48124, 58, 34393, 107884, 205605, 63600, 229026, 11312, 293960, 64461, 103048, 10445,
    139360, 35281, 169439, 266365, 270038, 80454, 54558, 261279, 15829, 109921, 85814, 337376,
    208478, 124604, 96115, 35969, 158110, 70544, 303698, 12039, 282372, 112402, 116127, 294124,
    180522, 196481, 236744, 13542, 299187, 14217, 103859, 181646, 30631, 267210, 330800, 19986,
    323206, 172104, 293445, 326633, 38725, 325586, 185721]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [66310, 34393, 107884, 34551, 160693, 205605, 79247, 11312, 103018, 79151, 34609, 64461, 103048,
    169439, 266365, 139360, 35281, 70748, 1325, 115841, 53920, 322825, 95477, 44660, 1296, 124604,
    35969, 1533, 115773, 70544, 304113, 14709, 123545, 223146, 112402, 255692, 239760, 236744,
    196510, 322484, 97611, 13307, 83860, 262199, 63664, 30539, 85498, 181646, 30631, 330800,
    333834, 320891, 326922, 326633, 325586]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [58, 48124, 107884, 285429, 94191, 293635, 94231, 243497, 34741, 66320, 103018, 79151, 44551,
    205605, 142065, 34609, 11312, 64461, 95010, 80454, 70748, 104491, 53920, 48530, 85814, 206102,
    63794, 12115, 160795, 34883, 299119, 1533, 115773, 299124, 1325, 290857, 299149, 123545,
    112402, 255692, 180522, 239760, 236744, 177393, 30942, 107942, 304257, 14957, 13307, 35773,
    45578, 123868, 320895, 208601, 326633, 185721]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [66310, 48124, 94231, 58, 285429, 293635, 34741, 243497, 44551, 103018, 103048, 79151, 142065,
    205605, 11312, 10445, 34609, 266365, 80454, 104491, 53920, 54558, 48530, 85814, 63794, 208478,
    35054, 96115, 299119, 115773, 140326, 299124, 1325, 223146, 112402, 180522, 196481, 239760,
    236744, 299187, 14957, 116000, 228109, 82448, 206588, 35784, 250575, 63664, 105832, 131507,
    206852, 320891, 326633, 266154, 185721]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70c0 : List Nat :=
  [63941, 38757, 71, 34409, 69638, 310422, 107884, 10048, 103018, 69765, 10131, 78849, 260692,
    100710, 129677, 64530, 34487, 44574, 10409, 104084, 235249, 315, 64461, 94191, 53441, 66320,
    312787, 34700, 101049, 38885, 157782, 34609, 193319, 103220, 64156, 607, 37570, 109367, 10596,
    79189, 103127, 187423, 169421, 236395, 61612, 114958, 79318, 310143, 35815, 79535, 1296,
    150773, 104372, 193380, 69872, 53570, 189298, 103027, 48603, 38990, 49979, 189476, 836,
    140058, 39445, 39314, 369, 160795, 80518, 95670, 70748, 11077, 104491, 11312, 123126, 235430,
    42858, 150833, 293888, 293935, 104563, 163738, 80298, 104421, 12119, 150707, 44660, 68502,
    46255, 124524, 158935, 115841, 53723, 290857, 53920, 260732, 199725, 61754, 40540, 233647,
    35103, 35232, 70866, 1533, 101101, 142811, 1325, 129914, 104387, 180248, 63195, 136333, 80351,
    70661, 43893, 1284, 199748, 317529, 268094, 169814, 67163, 35887, 287238, 35983, 80356, 63680,
    140108, 115773, 39137, 28275, 70470, 14709, 180404, 255692, 239760, 210970, 268522, 45453,
    68588, 54125, 250258, 84355, 151327, 82041, 209115, 311501, 261346, 299422, 68674, 116322,
    107942, 168526, 71931, 314995, 12492, 13307, 130499, 40971, 55117, 139149, 337405, 16016,
    1518, 195359, 107974, 11709, 70544, 1869, 64961, 130095, 266874, 223117, 80717, 81085, 2506,
    267705, 136655, 103578, 229436, 326661, 13617, 123321, 200134, 288106, 284690, 97535, 43975,
    249728, 54364, 13908, 316672, 221159, 82122, 29722, 117448, 169934, 163628, 236625, 292467,
    299495, 96624, 206596, 116448, 13404, 304422, 83322, 190387, 195420, 286980, 65416, 102171,
    82663, 127651, 285743, 212067, 187174, 113213, 284870, 180661, 255777, 153326, 68453, 315742,
    261641, 167516, 152546, 73911, 262135, 31518, 96968, 304556, 56054, 315118, 178145, 319532,
    105764, 56126, 299972, 15869, 15877, 117855, 325793, 83844, 209356, 190275, 250714, 137550,
    147868, 330352, 201454, 74107, 112856, 95250, 48901, 95010, 208765, 40552, 244206, 123545,
    260095, 12654, 130367, 54193, 140069, 286930, 142941, 127735, 271491, 200916, 128651, 128779,
    176028, 13829, 44134, 319431, 116283, 185766, 81337, 185856, 2783, 3988, 187605, 208913,
    175817, 97596, 30942, 4080, 270755, 67432, 302534, 50153, 322721, 31077, 142297, 108988,
    82590, 170821, 262029, 189804, 315079, 279361, 241340, 17948, 262051, 300136, 236843, 73565,
    294600, 50939, 294803, 286253, 3227, 4541, 113290, 105674, 160997, 131068, 105135, 132125,
    17215, 262152, 212388, 337409, 108855, 61971, 334194, 109894, 325744, 267136, 190511, 83860,
    144323, 56152, 226520, 123868, 267177, 181600, 327289, 117267, 261472, 144495, 153039, 55579,
    38562, 45601, 262299, 337430, 218669, 325829, 190968, 337448, 133276, 221603, 230391, 5915,
    326712, 325861, 322990, 213363, 323042, 113986, 315253, 274298, 323078, 337463, 337475,
    331936, 57194, 267928, 316760, 254036, 145751, 182484, 320895, 337500, 114216, 263279, 334509,
    133863, 194598, 337225, 263431, 325891, 67741, 323390, 207266, 337519, 127178, 119553, 275223,
    251870, 306397, 326549, 154429, 207352, 278425, 337530, 88894, 21839, 333971, 337542, 219276,
    326016, 58835, 22189, 318413, 196992, 264117, 102722, 8453, 257337, 316066, 324337, 66751,
    324356, 259468, 242638, 8778, 155646, 284051, 59697, 8869, 59855, 337558, 174079, 41983,
    286483, 184384, 59993, 219487, 44499, 334124, 337577, 328723, 9454, 321260, 203870, 321810,
    301231, 337584, 290542, 333100, 328937, 326177, 91101, 333149, 337282, 121234, 333192, 184834]
private theorem eq70c0 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 4, 1) (1, 0, 1)
  c70c0 = m70c0 := by decide +kernel
private noncomputable def c70c450 : List Nat :=
  [66087, 329216, 219770, 277113, 325434, 232770, 299920, 326581, 240274, 289790, 326276, 156937,
    175057, 315489, 298193, 238951, 122443, 125471, 246914, 210856, 217250, 326633, 127217,
    325586, 331300, 226428, 300070]
private theorem eq70c450 : m70c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 4, 1) (1, 0,
  1) c70c450 = m70 := by decide +kernel
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 4, 1) (1, 0, 1)
  (c70c0 ++ c70c450) = m70 := (fastChain eq70c0 eq70c450)
private noncomputable def c71 : List Nat :=
  [69611, 43543, 126919, 38776, 34393, 9964, 195215, 37563, 10034, 38906, 266365, 69668, 233537,
    267997, 79024, 240706, 70073, 39292, 279262, 103048, 107095, 199760, 78995, 66348, 61677,
    94664, 293982, 79873, 34925, 568, 199575, 54052, 70989, 151039, 198630, 28580, 189566, 139360,
    125679, 43964, 64718, 11933, 127273, 150421, 95477, 101211, 247811, 206284, 299467, 29788,
    235731, 10321, 158388, 1478, 39539, 1634, 1690, 35281, 261007, 96173, 322484, 211837, 196450,
    167285, 299474, 291370, 116944, 337604, 140785, 337617, 140848, 132563, 267165, 273263,
    322825, 28068, 49862, 35071, 68372, 28325, 158046, 71068, 124604, 11989, 11090, 304113,
    130397, 261312, 13608, 71560, 325732, 12963, 299438, 54442, 261203, 14104, 82260, 97611,
    272851, 206571, 130051, 38395, 337640, 170036, 127460, 139451, 142361, 16798, 162264, 15248,
    117758, 140456, 270948, 55336, 98216, 322633, 255997, 176962, 322801, 124897, 84108, 63664,
    117324, 30631, 5160, 72764, 262287, 3677, 97222, 337653, 251010, 337668, 323000, 305393,
    323071, 65844, 323092, 188714, 325080, 323857, 326743, 337680, 326164, 326806, 173892, 328926,
    337263, 337300, 337704, 297620, 326249, 298127, 92457, 210524, 337350, 239359, 176913, 129095,
    128460]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [69611, 43543, 38776, 58, 9966, 195215, 27069, 26973, 49238, 208511, 48165, 66940, 63124, 10034,
    266365, 48216, 69668, 26894, 233537, 267997, 35176, 279262, 236308, 38906, 107095, 139296,
    94664, 78995, 61677, 142065, 35277, 150421, 266579, 70989, 1031, 1052, 63159, 27006, 115408,
    199575, 35071, 299058, 1690, 28580, 299467, 14957, 267165, 293767, 107195, 28068, 49862,
    95477, 101211, 150746, 270045, 290028, 43964, 27774, 13608, 175905, 291370, 181433, 117758,
    15474, 140848, 132563, 273263, 322825, 64792, 150955, 1478, 136439, 124604, 11989, 70705,
    45378, 35260, 95266, 266550, 39482, 223146, 270775, 247105, 322484, 282490, 13703, 13805,
    211837, 82102, 14104, 82260, 97611, 272851, 206571, 123351, 130074, 38395, 301620, 170036,
    262034, 248274, 43171, 131843, 50816, 223014, 112801, 29031, 200414, 270948, 151864, 62430,
    176962, 322801, 124897, 50393, 262287, 337717, 326543, 98635, 337653, 182180, 323071, 325876,
    188714, 305730, 224004, 325080, 194714, 195622, 38655, 315347, 32855, 323960, 126726, 337680,
    337729, 326164, 337748, 328666, 337773, 99590, 165457, 174949, 92457, 326414, 210524, 308580,
    292174, 176913]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [69611, 266310, 126919, 108718, 38776, 58, 34500, 69668, 63124, 66940, 266365, 49238, 48216,
    26894, 79024, 285429, 208511, 39292, 259234, 293767, 294005, 115919, 94668, 136421, 61677,
    142065, 10574, 236308, 69732, 266579, 299324, 28264, 1031, 43964, 63159, 151039, 70852,
    299124, 28580, 222007, 1052, 27774, 103340, 131838, 104270, 64872, 270045, 124604, 28407,
    12688, 2095, 294251, 255675, 255726, 239811, 167285, 304259, 175905, 112801, 181433, 46592,
    29127, 35773, 65238, 273263, 103503, 100976, 272047, 49862, 72778, 299058, 35904, 79707,
    11684, 64792, 150955, 290028, 1455, 45378, 151010, 293886, 284670, 266550, 39160, 143003,
    220400, 223146, 112402, 130397, 282490, 124650, 211690, 299438, 82102, 95848, 299467, 14957,
    241122, 272851, 123351, 180938, 169988, 149180, 248274, 43171, 16680, 3138, 50816, 169273,
    116944, 16798, 4546, 270948, 123803, 249779, 62430, 294702, 294990, 5160, 50393, 206192,
    337717, 326543, 190984, 274116, 337783, 182180, 323000, 313333, 334490, 332054, 315347,
    296604, 309958, 337680, 337729, 337805, 337748, 328666, 337775, 37200, 257440, 297620, 299898,
    259961, 126786, 298127, 257949, 308580, 25964, 141827, 333708, 42507, 185721]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [93897, 69611, 126919, 108718, 34500, 38776, 58, 195215, 266322, 94231, 129735, 49238, 233537,
    10686, 34741, 79024, 259234, 34925, 79151, 39292, 79356, 64049, 10574, 94668, 240706, 94790,
    27774, 142065, 63159, 10335, 44551, 299324, 199760, 115690, 14957, 293767, 299058, 150955,
    158044, 1634, 28407, 70852, 299124, 222007, 261007, 210723, 304257, 299474, 102085, 291370,
    304798, 116944, 46592, 29127, 294934, 35773, 85267, 273263, 63794, 272047, 49862, 71509,
    11146, 64792, 28325, 1455, 45378, 80400, 28264, 151039, 1690, 107267, 112402, 30794, 236744,
    130397, 211690, 101176, 2095, 299442, 294251, 239800, 167285, 299461, 241122, 272851, 73079,
    129503, 96643, 180932, 149180, 248274, 43171, 3138, 50816, 4226, 223014, 44298, 181433,
    337604, 249779, 85814, 132563, 322801, 5160, 72764, 3677, 326543, 171674, 251010, 334490,
    337817, 337834, 249146, 337680, 76675, 337300, 208601, 174949, 259961, 298127, 257935, 257949,
    252633, 176913, 185721]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [69611, 266310, 126919, 38776, 108718, 260650, 34409, 69638, 58, 34500, 94231, 285429, 69668,
    69765, 94191, 10392, 103018, 34673, 26898, 169421, 79024, 104084, 66320, 239546, 66940, 53441,
    64156, 293767, 129743, 44551, 69958, 293792, 27254, 26894, 208511, 64451, 69872, 34487,
    142065, 103220, 129677, 49238, 103127, 293819, 125196, 10686, 139865, 109308, 10574, 37771,
    35815, 39292, 293960, 163738, 259234, 136421, 64049, 115773, 189476, 39160, 94790, 123126,
    53924, 104491, 27774, 69732, 12119, 160795, 299324, 158389, 70852, 11312, 228042, 70236,
    193319, 101049, 34927, 49862, 293917, 1296, 28179, 28407, 124524, 293888, 38990, 222007, 836,
    27830, 188156, 272047, 64872, 40540, 45378, 12019, 80400, 199760, 28264, 158935, 142749,
    42605, 61752, 70661, 43893, 35904, 11684, 150955, 35983, 1455, 1533, 108800, 101101, 96139,
    11709, 70544, 293886, 299124, 80145, 82041, 299422, 299442, 294251, 158621, 315611, 137218,
    127111, 294005, 72778, 150707, 64792, 1284, 70866, 195359, 196088, 95244, 28108, 107963,
    48901, 151010, 95010, 36019, 170655, 303952, 223117, 205897, 123545, 127032, 292418, 239601,
    248868, 147304, 36125, 2438, 30782, 80702, 30794, 12688, 239760, 210970, 236744, 268125,
    180569, 267705, 211690, 249728, 101176, 4007, 2095, 299438, 199251, 337843, 84386, 239800,
    337859, 82249, 243746, 255675, 255726, 167285, 66490, 14233, 299495, 96643, 212326, 315079,
    248274, 241340, 44298, 107510, 337877, 175967, 85142, 29127, 35773, 85267, 65238, 196654,
    181726, 209361, 139149, 337890, 337405, 267177, 294990, 193644, 63794, 113520, 244187, 206173,
    153039, 5262, 35887, 49879, 299058, 290028, 80356, 199748, 63680, 39137, 12174, 40552, 170638,
    2316, 268488, 223146, 111397, 112402, 299168, 268522, 54193, 2506, 45453, 117402, 253966,
    314976, 327185, 116230, 299392, 206444, 303984, 71726, 151450, 185766, 240738, 209115, 311497,
    187424, 63372, 221159, 54412, 50509, 46178, 177393, 113083, 302598, 239811, 30942, 301821,
    209526, 14957, 116000, 243802, 54571, 254932, 302534, 73092, 80874, 139426, 180938, 170821,
    262021, 50744, 73408, 226939, 84675, 3138, 50816, 169273, 4226, 223014, 236843, 74495, 181433,
    116944, 16798, 170394, 109871, 334465, 68452, 180721, 16947, 304496, 241360, 211119, 244103,
    167516, 84927, 309216, 105764, 46592, 334194, 56126, 299972, 249779, 96044, 190511, 294934,
    261795, 190275, 262387, 294957, 294672, 294702, 123868, 256004, 330356, 132718, 261472,
    103843, 260108, 85498, 29242, 294402, 40525, 5160, 55577, 337909, 17756, 262299, 177545,
    322045, 301693, 196804, 171674, 251010, 337783, 325861, 322990, 323000, 335433, 331848,
    315213, 313333, 315230, 274298, 323078, 334490, 332054, 337928, 260322, 194598, 197900,
    191347, 315324, 296101, 332202, 325891, 296138, 313542, 202708, 332260, 296182, 315347,
    332448, 21264, 32796, 251856, 296604, 155453, 162658, 297095, 309958, 337680, 316066, 328660,
    337942, 307131, 37200, 307198, 155878, 162710, 257440, 290542, 333100, 178672, 33619, 62754,
    227533, 174425, 66087, 208601, 297678, 246426, 286773, 77358, 77940, 302859, 227572, 298043,
    78169, 259961, 126786, 298127, 308108, 299920, 232801, 257949, 25964, 48078, 141827, 122721,
    337955, 333594, 127203, 334580, 226428, 185721]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [93897, 48124, 63941, 38757, 195215, 266320, 233537, 208, 100710, 71, 64530, 44574, 79356,
    10131, 315, 240706, 124477, 243497, 103027, 136333, 115690, 37570, 104421, 103380, 49979,
    1807, 288, 199725, 53981, 12235, 46255, 210723, 116624, 130397, 299187, 272202, 304422,
    209356, 273263, 157782, 558, 158044, 68502, 1518, 299119, 1644, 80454, 284672, 260095, 82102,
    166332, 74325, 304257, 299461, 12492, 73079, 82448, 96624, 40971, 294600, 98027, 327325,
    56152, 226520, 137551, 177482, 211183, 206102, 74107, 3677, 87522, 263431, 337805, 76675,
    337282, 246674, 257935]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [46, 26591, 38757, 100630, 71, 310430, 43592, 103027, 114958, 27653, 79189, 236395, 37570,
    266365, 37659, 115408, 199409, 161822, 290, 10131, 94009, 312836, 103340, 100710, 44660,
    43964, 180248, 201454, 157782, 64530, 293784, 79707, 150833, 270045, 158044, 11989, 39416,
    116624, 271551, 130368, 282490, 36217, 128651, 84355, 187605, 322502, 301620, 140801, 68705,
    61954, 190190, 113290, 164429, 284797, 118796, 67719, 335243, 264999, 315436, 333708]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [93897, 46, 26591, 48124, 107784, 100630, 103027, 199409, 94047, 26773, 124477, 94009, 558,
    79262, 103340, 293730, 78899, 45194, 124922, 44754, 160723, 169439, 37659, 44660, 70835,
    300569, 286837, 284670, 104615, 116624, 12762, 82904, 337970, 13147, 301620, 164429, 295002,
    302574, 305013, 315573, 224237, 142685, 333708]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [93897, 46, 63941, 48124, 52582, 100654, 233537, 71, 266320, 240706, 94047, 315, 44574, 115690,
    64530, 287204, 288, 26773, 124451, 558, 79262, 103380, 124477, 100976, 53981, 100910, 12235,
    130397, 123770, 293730, 37659, 70963, 46255, 161529, 104615, 1807, 243539, 299187, 299211,
    299461, 73079, 301620, 301890, 159293, 294600, 98027, 302670, 112856, 3677, 337995, 246674,
    257935, 100511]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [93897, 69611, 63941, 126919, 48124, 9964, 195215, 38757, 108718, 38776, 71, 260650, 34500, 208,
    94231, 58, 285429, 103018, 266320, 112225, 64530, 79024, 49238, 233537, 44574, 10686, 69825,
    66320, 69958, 243497, 129743, 136220, 104080, 44551, 315, 79151, 64156, 39292, 35815, 139865,
    10574, 53441, 64049, 109308, 37771, 39023, 217476, 37570, 69886, 558, 240706, 169439, 142065,
    809, 11312, 129677, 293767, 293917, 80454, 104491, 259234, 210723, 104421, 12115, 160795,
    299083, 124524, 158935, 27254, 49862, 35054, 299324, 158389, 115773, 158280, 28407, 199760,
    103380, 94640, 299149, 115690, 125178, 53920, 137551, 35784, 288, 369, 70661, 299058, 12235,
    1290, 34883, 1296, 46255, 1644, 198159, 95010, 193466, 140326, 293888, 299124, 299031, 223146,
    205933, 2475, 130397, 299187, 299211, 239800, 13215, 29788, 272202, 14957, 299495, 211901,
    338015, 149180, 102085, 178295, 241340, 304798, 163224, 209356, 35773, 85267, 117190, 56152,
    294680, 220852, 195453, 61752, 43893, 71509, 49581, 11146, 40540, 48603, 104433, 158044,
    71068, 68502, 299119, 95250, 11709, 12019, 80400, 293878, 28264, 12052, 268488, 260095,
    127032, 12650, 292418, 239605, 112402, 255692, 81688, 180522, 299168, 30794, 198291, 12688,
    239760, 210970, 268522, 189741, 261344, 299422, 2095, 299442, 294251, 68674, 13110, 84386,
    177393, 166332, 337859, 30942, 167285, 200258, 185907, 299461, 235731, 116000, 299474, 48530,
    12492, 302534, 290169, 82448, 96624, 271416, 258520, 226639, 190375, 73408, 198606, 127460,
    3138, 223014, 74495, 44298, 254704, 294600, 337604, 46592, 15869, 105781, 144323, 294934,
    293534, 327325, 177482, 211183, 239910, 206102, 267177, 63794, 105832, 5160, 206852, 262299,
    3677, 171674, 133236, 305633, 305775, 283173, 337225, 87522, 57693, 296182, 155453, 297095,
    249146, 76675, 337282, 337300, 227533, 193135, 208601, 174949, 299878, 299892, 298127, 257935,
    257949, 122548, 210856, 141827, 326633, 176913, 234991, 185721, 300070]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-3, 4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [26584, 100710, 10335, 208478, 34925, 69638, 64504, 66348, 27810, 299960, 10131, 26773, 205605,
    101211, 35103, 294047, 96115, 29293, 95670, 266550, 1684, 49977, 37973, 196481, 228193, 54558,
    228109, 334194, 110304, 228404, 131507, 74107, 263431, 297626, 338016, 266154]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [34409, 100710, 10335, 69638, 10131, 94191, 34925, 103027, 66348, 49979, 94790, 64872, 150955,
    70544, 70852, 39485, 36134, 1533, 45378, 142811, 95670, 1807, 123126, 27774, 80717, 267705,
    228193, 169273, 108425, 181433, 40971, 334194, 299972, 110304, 228400, 273263, 153039, 74107,
    295960, 263431, 296138, 257337, 333100, 259961, 337955]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-5, 8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [298903, 34409, 100710, 64504, 10335, 150309, 69634, 94191, 125196, 109173, 94047, 239546,
    37659, 124477, 26773, 79262, 70963, 35261, 70544, 70852, 136421, 64872, 1533, 80356, 112327,
    104615, 158913, 199251, 294482, 12559, 181433, 299972, 65238, 62416, 256004, 206786, 296138,
    333100, 66087, 338016, 337955, 100511]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [26584, 100710, 10335, 69634, 34925, 109173, 64504, 103027, 125196, 94047, 299960, 124477,
    26773, 66348, 79262, 70963, 96115, 70815, 35261, 70544, 112327, 104615, 266550, 37973, 28204,
    196481, 36134, 299972, 65238, 110304, 200631, 206786, 228400, 131507, 74107, 295960, 296138,
    66087, 297626]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-7, 8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,4,4) (7,8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,4,4) (5,8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,4,4) (3,8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,4,4) (1,2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (0,4,4) (-5,8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (0,4,4) (-7,8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (0,4,4) (-3,4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,4,4) (0,1,0) (1,0,1) R01.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (0,4,4) (0,1,0) (1,0,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo8.R01.PosY
