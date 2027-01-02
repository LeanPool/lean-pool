/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R01Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R01.PosY
/-- Packed bitset 0 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask0 : Nat := sunMask% [
  "f6f623f8f605f0f68ffffffff8fe89fcf623f8f659fffffffffeabf0f601fffffff1f6f3f0f62ff4f601f5",
  "f74df2f663fcffcff4fe456ff62340f405c8fccf60f409cafc8ffdf401f0f60fffffffeffefb44f401g13/",
  "0f72f40f40ffffffff2f67344f44f51f42167f6f341f4f563fefff1f4f3c9fcf97bf6f3f5fff9ffffffeff",
  "efb41f4f1ffffff61f6f3fbf6ffd9fcf9e7f7f3fbfefbfdf5ff71f4f56fff2369f4e5e8f42f68fc21f8fca",
  "9e8f521f9f4f9ffffffeffeab6ff5a1g18/68f421eff521faff636cf46ffaf42166f77744f4556cf55ffcf",
  "455fcfefdfcf655f4f45dg12/44f455g13/6f6ff44f5f5c5fd57f6f77744f45f74f455g108/6ff62b4ff40",
  "74ff40ffff513cfffcf4ff403fff40bffffffeffeab4ff403fffffffff4f7fff6ff4ff407fff5f3fff6677",
  "fff7f5ff6036ff623fffffffff44f6ff401cffcc94ff40bfff409g12/6ff623ffffff6ff4fbfff66f4ff48",
  "1cff701fff663fff44f5ff641e6f62362f62773f73fe6f667ffffffeafeabf2f6ffffffffeffefb62f623f",
  "fffff63f6f3f2f66fe2f663e7f7f7f2f66366f66f72f62376ff2be6ff2766ff2f6fff23effffb7fff33fff",
  "f2bg10/ab77ff37ffffff6ffff7ffffff66fff3e7ff23f6ff6366ff6f76ff637ef633ffffffd0ff0f70f60",
  "3d8fe895ff755f0f61g10/eabg13/1f7f3f0f6affffffff1f701f2f663d4f65f50f601g108/6fff2f6ff62",
  "76ff62f7ff733fffeab6ff62ffff62bffffffeffeab6ff623ffffff6ff6f3fff6afeffeafeff723fff6f36",
  "ffe6f7ff6236ef6a350f40542f40f63f401c8fc9948f481f4f509ffffffeffeab4ff401ffffff61fff3f2f",
  "62f51f511d1ff41f2fe6b4ff44fd8fcf976ff6362ff677fff6f62fff3eaffeb6aff67faffebg12/76fff7f",
  "fffff67fffff2ff7f62ff63e3ff63f2fff366fffff6ff7f7ff733cffc8dfffffffff401dffd994ff441fff",
  "62bffffffeffeab4ff421ffffff6ff6f3fff62ffffc01cff501fff6634ff64f5ff53176feff50f6ff50f4f",
  "f70f4fff8fcff58f4fff1f4g11/eff50f4ffffffff7ff5fff2f6ff50ffffd1f5fffbf7ff54f4ff50fcffee",
  "feef54f44d44f44f64f445ccfccdccfccdf4f46dfffffffffeef44f447ffffff6ff4fff4f66ffcfccdc5f5",
  "45f6f667ffffff54f445f7ff3377ffff71ff1f71ff19f9ff99f9ff11ffff19g10/bff1ff1ffffffff1fff3",
  "f9ffbffbff99f1ff11f3ff73f5ff5f71ff1166f6af62f40fcffe8f62f40fcafc8f4bf40ff3f51fffffffef",
  "feef62f62ffffffff7f4fff6f66f4ff40fc3f50ff2f66f46f44f52ff0fffffff44f44d44f4cf66f66fccfc",
  "cdfcfccdf4f44dffffffeffeef6ff4c5g13/4f66f44f445d5f5d5f6f66f44f44f54f447eefe2348ffa549f",
  "40f68f681c8fcc948ff81fcff19ffffffeffeff48f401g13/eff6f4df445c9f501faff6b4cff4f59f51166",
  "f6e746f4e546f4ef76f4e7cefcedg18/effeefcefcfdg18/46fceffffffff7f7ff46f4ef56f4e5g108/"]

/-- Packed bitset 1 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask1 : Nat := sunMask% [
  "f6f6fffff6g21/efffffcg13/eg21/5f6g15/7f7fffefffff6feffeffeffeffdg27/dg13/eg41/effedfef",
  "ffffeg110/7fffffeg11/eg29/eg48/ef6g14/66f6g75/dg10/ecg443/7g83/7fffff7g11/6ffff7efeg17",
  "/eg15/cg35/4feg15/7fffffdffff76feg110/eg65/eg47/7g11/eg18/dg10/eg17/6ffffff7g11/5fffff",
  "7ffff6g17/67g10/eg47/6g18/7g10/67fffff7g221/efffff7f7g11/dfffffffffefffffcg47/df5fffff",
  "7g123/efefffefdg11/cg47/eg29/efffeg118/7g89/7g11/66f7g93/7f6fffefeg110/"]

/-- Packed bitset 2 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask2 : Nat := sunMask% [
  "g108/efffffeg30/dg58/edg118/7g17/eg29/eg65/66g77/dg10/eeg443/7g83/7fffff7g11/6ffff7eg3",
  "5/eg35/6g17/7g10/76g226/7g66/7g17/7ffff6g17/e7g10/eg47/7g18/7g10/67g227/efffff7g23/eff",
  "fffdg47/dg131/efffffeg95/eg220/77g95/7fffffeg112/"]

/-- Packed bitset 3 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask3 : Nat := sunMask% [
  "g73/dg34/efffffeffdg27/dg13/eg44/edfeg116/7g47/eg48/efeg14/e6feg86/ecg443/7g89/7g17/ef",
  "eg33/eg35/efeg339/7g22/67g10/eg77/77g233/7g23/eg55/dg135/eg61/eg29/eg224/66g95/7feg116",
  "/"]

/-- Packed bitset 4 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask4 : Nat := sunMask% [
  "fffffffff6g21/efffffcg37/6g15/7f7fffefffff6feffeffeffeg30/dg13/eg41/effedfeg116/7g17/e",
  "g29/eg50/6g14/66f6g75/dg11/cg443/7g89/7g17/efeg17/eg15/eg64/76g257/dg53/7g22/67g10/eg4",
  "7/7g18/7g10/67g227/efffff7f7g21/efffffdg47/df5fffff7g129/efdg11/cg47/eg29/eg224/77g95/",
  "7f6fffefeg110/"]

/-- Packed bitset 5 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask5 : Nat := sunMask% [
  "g37/dg53/7g11/7ffffefffffeg30/dg58/edg118/7fffffeg11/eg29/eg65/77g77/dg11/cg443/7g83/7",
  "g22/7eg35/eg53/7g11/6g226/7g89/eg17/e7g10/eg47/6g18/7g10/6g228/efffff7g23/efffffcg47/d",
  "g137/eg95/eg208/7g11/77g101/eg112/"]

/-- Packed bitset 6 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask6 : Nat := sunMask% [
  "fef63ffff6dffcfe9g14/cfffffcfeg11/ebfffff9g14/cf63ffff79g10/7fffeffdffefe7feffeffcdfcf",
  "ffdfcg15/dfffffdfeffffffffeffeg21/dfffffdfdg14/cdfcfffffeff67g35/dg10/efffff4g12/7g10/",
  "ddg22/7fffff6fffbf7dfdfffdf5ffedg19/cffffffffeffebffff7bg19/7ff53g13/6cf47g13/eef67fff",
  "ffdffffeg17/edg13/6fffdg19/75f7g14/e4ff5ff6ff7g325/eefebf7ff67fffffffeefeg15/eg10/efff",
  "ff6ff7bfffffff67f6fffff77ff7ff7ffffffff7f7ff77f7fffefebff6ff7g74/7g11/7g11/6fffffefeff",
  "fffffffcff9ffefebfffffffdfffdffcfedg11/bg20/dffbg19/d5ff5f76ff3g226/65ffff6dffffefffff",
  "ffffdffdffdffdg10/efffff6fffffffff5fffffff67ff5f75ffffffff7fffffff75ffffeff76ff7f7g11/",
  "eeg10/eefffffeg16/7g12/7fffffeg17/7ffff66fffff7ff7f7fff7fdfffdg19/efffdg19/4g11/6fffff",
  "ffff7fffff5g13/6fff5f7fff7ff7fffffcf7fff4f4fffffcfffffffffdfffffdfcg17/cg15/ef6g11/dff",
  "fff7fff4fffff6g10/ddf55ff5f5dffcfcdg14/dfdg11/efffff4dg16/effffffffdffdfff7f7fffffffff",
  "6fe7g116/efefffffefffefeg47/efffefeffffffbg16/effffffbfffffffccf4fffff4fffefeg15/efeg1",
  "7/4g15/ef6g17/7ff4cf4g12/3f5ffffffffd9fffffdfffffffdfffdfffffdg13/dff5dg17/7f5ff55ffff",
  "dg14/7fffbf6fffff6ff7fffff4g32/effefffffcg20/dg17/effefffffeg110/"]

/-- Packed bitset 7 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask7 : Nat := sunMask% [
  "fff6fffff6g41/eg29/7g11/7g11/effefffffeffcg38/effeg44/effcfffffeg50/eg53/7fffff7fffff7",
  "g41/eg29/7g20/6g14/effeg86/eg338/efffff7g11/eg77/7g119/eg17/eg80/7g335/7g11/eg77/7g128",
  "/7g11/cg17/dg47/dfffff7g35/dg35/dg29/dg149/eg47/eg29/eg197/5fffffdg20/6g56/eg41/efffff",
  "eg110/"]

/-- Packed bitset 8 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask8 : Nat := sunMask% [
  "g270/cg23/dg23/7g11/7g41/eg29/7g17/6g461/eg29/efffff6g257/dg341/7g47/7g41/7g17/dg23/eg",
  "23/eg41/6fffff7g551/dg23/dg23/dg23/dg35/7g41/eg29/dg17/eg119/"]

/-- Packed bitset 9 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask9 : Nat := sunMask% [
  "g58/9g23/9g17/dg55/eg107/efffffdg23/dg23/7g11/7g11/eg29/efffbfffffbg19/7fff3g775/7g231",
  "/dfffffdg17/dfffffdg41/dg17/dg13/7g11/eg11/eg23/7g279/5fffffdg41/dg239/bg139/5ffffffff",
  "fdg13/dfffdfffffdg13/dfffdg19/5g23/7g11/7g41/eg29/dg137/"]

/-- Packed bitset 10 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask10 : Nat := sunMask% [
  "fffffffff6fffcg17/cfffffcg13/eg23/6g17/7fffefffffefeffffffffeffdfffffeg15/dg19/eg44/ed",
  "feg122/7g11/eg29/eg48/ef6g14/eef6g11/eg609/7g37/eg15/eg64/7eg251/dfffffdg53/7g22/7g11/",
  "eg12/efffffeg58/66g125/ef7fffcfcfffffcg15/dfdg35/6g11/dfffff7fffdfffffeg13/7fffdfdffff",
  "fdg15/dfdg47/dfffff7g129/eg13/eg47/eg29/eg131/dg71/dg14/7g11/6ff7fffffeg83/efffffeg110",
  "/"]

/-- Packed bitset 11 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask11 : Nat := sunMask% [
  "f6f6e7fef6e7f2f6ag14/ef6e7fbf6fbfffffffffebbf2f6a7fffffffff6f3fff6affffffff7f7fff3f7f3",
  "feffeffefeef6ff66f6ffc4ffffecf6ffc09fffffffff44dfffecfffffffeffefb7fff0dg15/72g16/6fff",
  "ff66fffffa967ffff65fff5f3fffff1fff3ffffff7ffffff5fff9ffffffeffffb71g10/6ffff3g13/7fff3",
  "fbfffbfffffffbfffd6ffff77df5f7f9f5bfe8fcabfffffffcf5e7f9f4fbffffffeffebbfff5a3g27/53ff",
  "ffffffcf4effffebbffffff67f677fff5dffdfcf5g10/77f5f45dg12/edfcddg15/6fffffffff7fd57g15/",
  "dddg108/6ff66f6ff45ffff4ffffff13ffffff7ff447fff40bg10/bb7ff753fffffffff4f7fff7g11/5fff",
  "ff6e7ffff7ffffecffff667fffffffff4cffffd55g10/4ffff44dg15/667fffffffff5ffffff6g10/777ff",
  "f6e7fffffffffeeg110/7ff6ffffff7ffffffefff6g11/77ffff6g25/eg18/7ff7ff7ffe7g10/effefefff",
  "ffffff7fffff6fef3ffffff7ff7f7fffeg11/efbg21/7g11/7f3fffffff6f6fffefffbg217/ef6eff4ffc5",
  "ffff8ff3fef1fffffffcffc7f5f799fffffffffebbfff6f1g11/3g13/3ffd5f7ffebffffcff8fef9f6ff6f",
  "e6fff7ffffffe6fff3ffffffeeffeffbfffbg13/6fff7g25/3ff73fffff7f6fffffeg113/7fffffff7fff1",
  "fffff1fdg11/7fff1f5g15/1f5g27/3f5fffbf7fff5f5fff9ffffeeffef74f67ff5f5ff64fc65g13/5f66d",
  "fffffffffefff4f467ffffffeffcfffff67ffffffff7f777fff6e7g13/7ff7ffffffff7fffff5ff19fffff",
  "ffdffd5ffff39g13/dff9g12/3g16/9ff7fff3f5fffffdff99fffffffefc6fffff8ffafcg11/cdffbfd3g1",
  "3/eeff2g10/cg15/bfd1ffbfeeffffc4ffaff8ffffffffcf44dfcf4fffeff6ffffffffcfccdfdf55ffffff",
  "fefffff7ff5ddg15/6eg16/6effcf44ffcfccg14/9f59ff9ff9fffffff7fffdffdff9g14/df7dg26/bf5df",
  "fbfffffdfffff9fd9f66ffe766f5f5f6f4effeffe7g24/effeffeefcfdg31/7f7fffffeeffefcedg108/"]

/-- Packed bitset 12 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask12 : Nat := sunMask% [
  "fffffffff6fff6g17/efffffff6g15/6g19/6g15/7f7fffefffffefeffeffeffeffffffffeg23/eg11/eg4",
  "1/efffffeg116/7g14/7g32/eg48/ef7g14/e7f6g29/eg14/eg486/7g64/eg42/efeg35/eg63/eg221/eg2",
  "9/cfffff5f7g11/eg39/7g11/efefff6fffff7g23/eg23/7g41/eg127/7g11/dg15/dfdg15/dg31/dfffff",
  "7fffdf7fffffffffefffff7f7fff5f5g21/7f7g15/cg19/7g17/7g129/efdg11/dg33/eg13/eg17/dfffff",
  "efffffeg15/ef4g27/df5g35/6g17/6g29/dg71/dg20/77ffffeefffff6f6g38/eeg35/7f7fffffefffefe",
  "g110/"]

/-- Packed bitset 13 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask13 : Nat := sunMask% [
  "g13/7g17/efffffffeg18/bg16/6g15/7f7fffefffffefeffffffff7ffddfffffdfefffbg11/dfffffdfff",
  "ffffeg26/7g17/6fffffe7fffffbg49/eg65/7df5fffdf5ffeefcfffffffffcfffffdfcffffffffeffffff",
  "ff7bg29/bffffffffcf6g17/77fffffdffffcg17/cdg13/edfcdg28/ddg517/eg24/7g29/7fffffefeg17/",
  "eg57/efefffeg230/dfffffdg14/cffdffdffdg16/6g30/dff7ffffffffdffefeg20/eeg10/eeg23/eg41/",
  "6fffffeg125/dfffffdfdg15/dfdg15/dfdg39/5g17/df77ff5f5fffcfcg15/dfeg15/cf4g17/6g17/6g14",
  "1/efeg71/eg21/df55ffcf4fffeg17/dfddg16/5dg34/6fffcf4g23/d9fffffdg11/dfffff9g16/7dg28/d",
  "dg17/bfffffff7ff5g38/eg50/eg116/"]

/-- Packed bitset 14 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask14 : Nat := sunMask% [
  "fff6eg29/effff6g18/ag17/bg10/7g12/effffeef6ff66g10/eg18/7fffffeg10/eff7fff6g16/72g16/6",
  "fffff76fffffeg109/6g12/9f5fffffdfffffffffcfffffdf4ffffffffeffebfffffag28/5bffffffffcf7",
  "effffebg16/5fffdfdg12/7ff5g17/dg31/dg131/77g10/5g23/dbg17/7g10/5g17/5fffff7ffffff7g224",
  "/7ff6g29/7fffffeg25/eg24/7ffeg11/effefeg35/eg11/eg23/7g11/7fffffffff6f7fffeg221/ef6fff",
  "dg23/dfffff5f7g11/eg33/7fffff7g11/efefff6ff6g26/effeffbg47/3g11/6fffffeg220/eeffeg46/e",
  "fff7ff7g26/7f7fffff7g159/bffbg13/efff6g34/eefffff6g14/dfffffdf4g15/dffeffdfdg14/7g21/e",
  "g16/6effdf7eg22/5g71/5g35/eg32/effeg48/efffffeg109/"]

/-- Packed bitset 15 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask15 : Nat := sunMask% [
  "g108/6ff7ef6fff7ffffeg17/ceffffeeg10/effffff3g17/6g16/efffff76g115/7g12/df5fffffdfffff",
  "ffffcffeg13/efffbfffffbg29/7g10/7eg13/7ff77ffffdfffffdg17/47g47/7g127/eff7efeffefffff4",
  "g17/eeffff62g11/bfffff7g10/6g23/6efffff7g224/7ffeg35/eg25/eg18/7ffffffffeg14/eg37/eg63",
  "/eg221/ef7fff6g29/5f7g51/7g11/efefff6ffefe6g23/effeg20/6g29/7ff7ffffffffeg226/eeffff77",
  "f77ff7g23/7f7g15/6ff7g29/7ffff7g45/dffffffffbg14/dg41/dg17/eff6g22/effffff3g13/eeff3g1",
  "0/eg30/6g16/6effdf4g15/dfceffdfd7g13/7g21/eg16/6eg26/df5g39/dg41/dg10/77ffffeefffffefe",
  "g38/eeg44/effefeg110/"]

/-- Packed bitset 16 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask16 : Nat := sunMask% [
  "g13/cg17/efffffcg17/4g29/5fffff7fffffcfffff6ffff6fffff67ffffedffff7g18/5g16/eg36/7ffff",
  "6dfffff7g112/7fffffeg41/efffff7g59/77ffffeg41/eg30/5g11/dg443/7g64/eg18/7g22/7eg35/6g5",
  "3/7g11/6g226/76ffffeeffff7g18/7g10/eg17/6g24/7ffffeffffffeg10/67g10/7g35/77g29/7g10/6g",
  "228/efffff7ffffedg17/efffff4g16/e4g29/dg35/dffff7g36/dg29/dfffff7fffffdg10/77fffff6g10",
  "/7g18/7g16/76g29/7g10/7ffffff6g11/6ffffecffff7g12/efffffcg16/7g30/7fffff7g11/7g16/eg35",
  "/efffffeg41/6g11/77ffffeeffffeeg40/eg48/eg112/"]

/-- Packed bitset 17 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask17 : Nat := sunMask% [
  "g31/efffffeg47/7g17/6ffffefffffeg89/eg119/7fffffeg41/eg65/77g533/7g83/7g22/7eg35/eg65/",
  "6g226/7ffffffeg34/eg54/eg10/e7g77/7g10/6g228/efffff7g23/efffffeg185/eg95/eg208/7g11/77",
  "g214/"]

/-- Packed bitset 18 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask18 : Nat := sunMask% [
  "g13/cg17/efffffdg53/7fffffefffffeffffefffffeg89/eg119/7g47/eg65/77g77/dg455/7g64/eg18/",
  "7g22/7eg101/eg323/eg10/67g77/7g10/6g228/efffff7fffffdg23/5g47/dg137/eg95/eg208/7g11/77",
  "g101/eg112/"]

/-- Packed bitset 19 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask19 : Nat := sunMask% [
  "g108/6fffff6fffffeg203/7fffffeg41/efffff7g59/7fffffeg528/7g83/7g22/7eg101/eg226/7effff",
  "feg89/eg10/e7g46/77g29/7g239/efffff7ffffeg42/7g160/77fffff6g29/7g16/77g47/eg11/6ffffee",
  "g17/eg185/7ffffeeffffeeg202/"]

/-- Packed bitset 20 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask20 : Nat := sunMask% [
  "g108/6fffff7g89/eg119/7fffffeg41/eg65/7g534/7g83/7g22/7eg35/7g65/6g226/7eg40/eg54/eg10",
  "/e7g10/7g66/7g10/eg228/efffff7g208/77fffff6g10/7g84/eg160/eg47/eg12/7fffffeg208/"]

/-- Packed bitset 21 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask21 : Nat := sunMask% [
  "766f66fffffff13fffc8ff89003f2f082f2088bf88622ff388afca012f80ffffff082f01c82f1f513f9100",
  "2fc0773f33f8efc8bcff88666f6758ff05f02f01401f0142ff2f482f51cedfcd410ff1591ff3ffffff444f",
  "45ffffff400f01511ff1ffffff662f23f05f4f540f05645fd4fc5fcff4ffc7ffffff667fef4cdfdfeeffee",
  "445fd56e7feec55fe4dcdfcc447fc5445fc4555fd544ffe4eeffeef45fc45f5ffc444fc6181f02f02f13c8",
  "9f8af00f0ff80ff2889fcaf08f5301ff02f12f824c4ff6888f8a000f4a531f9300ff92e62f62f04f42140f",
  "02444f442a3f22f02f01011f00g12/889f88180f11200f12010f84445fc44c4f44002f80511f13564fc666",
  "2f22ff4f40f40f10c44fcf881f00f4ef4fd51f15f00f0f8f0f008a9f8f800f93911f17810f80c44f45a22f",
  "22800f00d11f118f1f80e62f22f05f4f940f02555f5f1d1f15f13f19131f11f91fff191ff1999f99111f11",
  "999f9f333fb35f5f55111f11ffffffd11f15f11f95777f77f1ff591f1f114f4f44ff1f0fff2f015f1f004f",
  "0f4f4f0f0fdf9f99ff0f1f4f0f1affffff4fff444f0f00ff2f22ffffff4f0f886f6f22ffffff7fff63444f",
  "442a3f22ffffff445f45040fcfffffff889f88002f11000f32010f8044ff44000f00000f08511f1100ff94",
  "662f32f04f40148f00f44f440c3ff0ffffff041f00240f0f3eff3a8c9f88151ff1444f460f0f80445f4404",
  "0f400f0f00551f1f1d3f91762f22f44f4f140f00fccfed481ff1f13fb1201fa3008faf0f0fa18a9fa9000f",
  "b1000fa301ffafc4ffe5f10fb33f1fa9ffffff050fa1f62fa3f4ffe1140fb1cecfcc9f9f88fbbf998a9fc8",
  "8aaf8f8b8ff8bf9ff9ff8f998a8f8a8f8fe8cfcfcc8b8fa8aa8f88db9f99bb9f99eeafaefacfe89e8f88ff",
  "ffff081f10f02ff1655f54f00f1f1c0f10bbbfbb004f11800f52010f90f44f54800f10g12/000f906e2f33",
  "f44f54140f90f44fc4fcdf44fc6f45f6ff66f4ff5ffc4f44fcffccf64fdff44ff6f54fc4f64f64ff4f4cff",
  "4f54fdffddf44fc4f6ff6ff46f44f44f4444ef6f599ff3f8af2f049f22008f2f888faa88dfab108f33ffff",
  "ff118fa25fdf77ffffff889faedddfff408ff266efe6f0ff6294aff255df5f1f9f41f9bf31f89f45008f0f",
  "c88f89ffffff008f93008f0323ffa34fcf4500ff29008f29d19f11ffffff66af23f8cf4f15bf15g115/85f",
  "00f02f01005f00000f0f08ff00989f8848ff11400f06fd8f88557f55ffffff001f00511f13222fa2f62fa2",
  "f04f40363f22g114/baff23ffffabbafff2bbff2ffaffaabaffaabaffbbfefff6ffffe6feff66bafff2fef",
  "f67fbff37baffafffff2ffbff62ffffff44ff4f081f04f82f85ffffff888f8f082f84889fcc400f15000f1",
  "6110f84f57f55112f04444fc5511f15911fff66ff26f44f44ffffff446f57c83f01f06f01623fa3420f0f4",
  "80f81cf9f8940ff11514f0fcf0f83644f4550ff01400f0151ff11f20f81662f23ffffff550f11f6ff67081",
  "f21ffffff001f01000f0ffffffff9bf8f000f11800f03ffffff444fc5223f2bffffff511f11000f81eeafa",
  "bfafffb144f05g108/"]

/-- Packed bitset 22 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask22 : Nat := sunMask% [
  "766f66fffffff13fff88ff89003f2f082f2088bf88222ff388af8a012f80ffffff002f01002f1f513f1100",
  "2f80773f33f8efc89cbf88666f6758ff01f02f01401f0142ff2f482f11cedfcd410ff1511ff3ffffff444f",
  "45ffffff400f01511ff1ffffff662f23f05f4f540f01445fd4fc5fcff4ffc7ffffff667fef4c5fdfeeffee",
  "445fd5667fe6455fe4dcdfcc447fc5445fc4555fd544ffe4eeffeef45fc45f5ff4444f46181f02f02f1388",
  "9f8af00f0ff80ff2889f8af00f1301ff02f12f82444ff6888f8a000f02531f1300ff92662f22f04f42140f",
  "02444f442a3f22f02f01011f00g12/889f88100f11000f12010f80445f44444f44002f00511f13564fc666",
  "2f22ff4f40f40f10c44f4f881f00f46f4f911f11f00f0f8f0f008a9f8f800f13911f13810f80c44f45a22f",
  "22800f00d11f118f1f80e62f22f05f4f940f02555f5f191f11f13f11131f11f11fff191ff1999f99111f11",
  "999f9f333fb35f5f55111f11ffffff511f11f11f91777f77f1ff511f1f114f4f44ff1f0fff2f015f1f004f",
  "0f0f4f0f0fdf9f99ff0f1f4f0f12ffffff4fff444f0f00ff2f22ffffff4f0f806f2f22ffffff7fff23444f",
  "442a3f22ffffff445f45000f0fffffff889f88002f11000f32010f8044ff44000f00000f00511f1100ff90",
  "662f32f04f40140f00f44f440c3ff0ffffff041f00040f0f3eff328c9f88151ff1444f46070f80445f4404",
  "0f000f0f00551f1f153f91762f22f44f4f140f00fccfed081ff1f13fb1001fa3000faf0f0fa18a9fa9000f",
  "b1000fa301ffaf44ffe5f10fb31f1fa1ffffff010fa1f62fa3f0ffe1140fb1cecfcc9f9f88fbbf998a9f88",
  "8aaf8f8b8ff89f9ff9ff8f998a8f8a8f8fa8cfcfcc8b8fa88a8f88db9f999b9f99eeafaafacfe89e8f88ff",
  "ffff081f10f02ff1455f54f00f1f180f10bbbfbb000f11000f12010f90f44f54000f10g12/000f90662f33",
  "f44f54140f10f44f44fc5f44f46f45f67f66f4ff5ffc4f44fcffccf64f5ff44ff6f54fc4f64f64ff4f44ff",
  "4f54fdffddf44fc4f67f6ff46f44f44f4444ef6f199ff3f0af2f009f22008f2f888faa889fab108f33ffff",
  "ff118fa25fdf77ffffff889faadddfff008ff266ef66f0ff6214aff255df5f1f9f01f1bf31f09f01008f0f",
  "888f89ffffff008f13008f0323ffa34fcf4500ff21008f21519f11ffffff66af23f0cf4f15bf11g115/81f",
  "00f02f01001f00000f0f08ff00989f8800ff11000f02f98f88557f55ffffff001f00511f13222fa2f62f22",
  "f04f40363f22g114/baff23ffffabbafff2bbff2ffaffaabaffaabaffbbfefff6ffffe6feff66bafff2fef",
  "f67fbff33baffafffff2ffbff62ffffff44ff4f081f04f02f05ffffff888f8f082f04889f8c000f15000f1",
  "6110f84f57f55112f04444f45511f15111fff66ff26f04f44ffffff446f57483f01f02f01623f23420f0f4",
  "80f01cf9f8940ff11510f0f4f0f83444f4550ff01400f0151ff11f20f81662f23ffffff550f11f6ff67081",
  "f21ffffff001f01000f0ffffffff9bf8f000f11000f03ffffff444f45223f23ffffff511f11000f81eeafa",
  "bfafffb140f01g108/"]

/-- Packed bitset 23 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask23 : Nat := sunMask% [
  "g22/bfffffffefffeg13/efffff7fffbg13/efffff7fffbg11/bfffffefffffag11/e7ffff23ffff2bg16/",
  "eg12/3g40/abffff6fffffa7g16/cg13/dfffdfefffeefffff7effffecffff4g18/dfffddg10/eeffffff5",
  "ffffcffffff7ffff3ffffbbg17/eeffffaffffff6fff32g18/7fffff7fffb3g16/6fffff22g114/efff7ag",
  "10/3fffffffeffffeg16/bfeffffeg22/bbffffbbffffbag10/bg126/dfffffbffffffcfffffdffffbffff",
  "ff4g35/dffffdfffffag11/3g10/eaffffffefff6g23/7b6ffffa6fffaag22/bbg10/bag10/bbg18/efffc",
  "eg12/cffffeg10/56cfffcdg12/efffff5fffffdfffddffffe6ffff4f5ffffdg16/b17fffa3ffffffdffff",
  "ddfffabffffb17fffbg19/7g15/b9g10/efffffbg227/5cffff5dfffffeg10/deffffdfffffdg11/dcg22/",
  "ddffffddg16/ddffffff7ffff3ffff7f7ffff3g16/bbffff77ffffff7ffff7g29/bfffff7g11/bffffff5f",
  "ff41ffff31ffff4fffffffcfffcdg10/935fff776fffa3g12/6fffffdfff91g10/a3ffff4f7fff35g118/5",
  "2ffff117fff46g22/114fff56ffff89g28/bffffff7ffffff7ffff2g118/ebffffabfffffag11/effffbaf",
  "fffbbfffffefffffeg22/bfffffbfffffafffffeg13/cfff5fffffddg18/cfffdeffff55ffff57ffffd6g1",
  "2/6g22/6ffffdg13/dfff53ffff53g12/dfffdfdfffdbfffff37fff5fdfffd7g18/5fffd3ffffdbfffffbf",
  "fffff5fffdfffffff4ffff5ffffff6fffe7g16/dg37/5ffff5ffffddg12/dfffcdg108/"]

/-- Packed bitset 24 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask24 : Nat := sunMask% [
  "g30/eg27/bg47/bg163/cg23/dg23/5g11/7g41/efffbg25/7g21/7g457/eg29/efffff6fffbg23/bg23/b",
  "g55/eg23/7g21/7f7g27/bfffffffdg21/bg53/bg227/7g103/7g47/7g59/5fff7g19/cg23/eg23/dg21/7",
  "f7fff7g157/eg281/dg107/dg47/dg23/dg23/dg11/5g11/eg59/5g23/dg113/"]

/-- Packed bitset 25 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask25 : Nat := sunMask% [
  "g34/eg43/7g21/efffffeg149/eeg17/eg18/dfffddg10/efffffff5ffffcffffff7ffff3g29/bg10/77g2",
  "4/7ffff3g16/eg348/dg12/dfffffdg47/dffffdg17/7g47/bg10/eg24/bg23/bg36/dffffeg11/effffcd",
  "g18/5fffffdffffdffffefffff4f5g35/dffffddffffbg47/dg269/eg23/cg23/dfffffdg17/dffffff7ff",
  "ff3g77/bg24/dfffdg19/dfffcdg10/dg31/dffffdg10/efffffdffffffdg119/bg35/9g11/dg47/ag202/",
  "efffffeg13/dg52/eg54/dffff3g24/dffffbfffff3g30/dg23/dg11/5g71/5ffff5fffffdg12/dffffdg1",
  "08/"]

/-- Packed bitset 26 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask26 : Nat := sunMask% [
  "g30/efffeg13/eg51/efffffeg12/7ffff7ffffffbg16/eg12/7g40/efffff6ffffff7g30/dfffffeffffe",
  "ffffffeg10/4g18/dffffdg18/5ffffcffffff7ffff3g29/ag10/76g24/7ffff3g16/efffff62g138/efff",
  "feg210/dg17/6g35/dffffdg17/7g11/bg36/7g34/bg23/bg22/cg13/effffeg10/d7ffffcdg18/5fffffd",
  "fffddffffefffff4f5ffffdg23/bffffffdffffdg12/7g40/9g250/5ffffffeg10/dg11/dg11/dcg22/ddf",
  "fffddg16/ddffffff7ffff3ffff7g24/bffff77g41/bg24/5fffdg11/cfffffffcfffcdg10/d77ffff7g24",
  "/dffff5g10/efffffdf7ffff5g118/73g10/eeg22/734fff7fffffedg42/7ffff2g119/bffffeffffffeg1",
  "1/efffffag17/eg34/efffffeg13/dg40/dg11/eg54/dfff73g18/dg10/bfffff3ffff7ffffff7g18/5fff",
  "f3g18/5g11/5g11/eg59/5ffff5g18/dffffdg108/"]

/-- Packed bitset 27 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask27 : Nat := sunMask% [
  "g30/eg17/eg82/bg132/efffffcffff5g18/dffffdg18/5ffffdffffff7ffff3g29/bffffffeg29/7ffff7",
  "g510/7g28/bg23/bg22/dg31/dfffddg18/5fffffdfffddg12/5ffffdg23/bg65/bg244/ddffffdg17/dff",
  "fffdg18/dg22/ddffffddg16/ddffffff7ffff3ffff7ffffffbg17/bg12/7g34/bg24/5fff5dg18/cfffdd",
  "g18/6ffff7g18/dffff5g16/5f7fff75g118/5fffff5g31/efffffffffddg270/dfffdg47/d7g54/dffff3",
  "ffff5g13/dfffdfffffdbg12/dfffd7g18/5fffdfffffdbg12/5fffdfffffff5ffff5g66/5ffffdg18/dff",
  "ffdg108/"]

/-- Packed bitset 28 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask28 : Nat := sunMask% [
  "g26/7fff7f7f6g17/eg17/3fff7fff7f7fbfbfffff7f7fffffffefffffeg11/b7ffffffff7fffffff2fff7",
  "f77ffffefffffffff7ff7ffffffff7f77g14/7ffbg10/afff7f6ffffff7g30/5fffffffffefffffff7f7ff",
  "fffdfffffdfff5fffefffffffdfffdg11/efffffff5g11/3fffb3fffffbffffffff7f2fffffffbfffeafff",
  "f7fffff66ffffff7f7ff7bfffaf3fffff7f7ff3fffffbffffffff7fe63fff62g116/7ff7ffffffff7fffff",
  "7f7fff7f76g14/7f77ffffffff7f77ff7f7fff7fffff7ff7g14/7ffffffff6g116/7ffffffffddfffff7f7",
  "fffdg13/dfff7g17/5g17/dffffd7g16/7g10/bbffffff7fffffff7feg17/df5f5fffffdfcf7fff4ffffff",
  "fffdfff5f7f9bffffff7g11/9fffdbffffff3ffff7g12/3fff2f7fff7e9ffffeg10/e7ffff8d7fff45dfff",
  "ff3fffff5fff9f9fff9d7fffafffff6f9ffffcffffffff7ff3ff7ff13fdfff3fffff5ffff5dfffffffdfff",
  "7fdg14/5ffffff7g11/bffff9g11/1g14/dffbfffff9g17/cg14/dffeffdffcfffffcffdg14/bfffff9fff",
  "fffffdffafffffcffffff7f7f77ffffff7f5fffffffffdf7f55ffffffffdf5fff7f77ffdffdffffffdfdg1",
  "5/dfffddff7fffff5f75dfffddffffffffdfffff7ff5g14/7ff6ffffffffdg11/dffcfffffcff5fffff7ff",
  "ffffffdg23/dffffff5fdff3ffffffffdfff3fff3fffffff9fffbfffdf3fffffffffdfbf7fdf77ffffffbf",
  "dfffdfffffdffffb7fffffffff73g12/9fffdbfffff9ffffffbfffbfdfffddg16/eg12/d9fffafffffffdf",
  "ffb9g10/afffffffbfffddg116/5f33ffffffff5fffffffff7fff75bfffeaffff3fffff6fffdfadg42/3ff",
  "ff2g114/bfffbbfffffbg17/effffeag24/bg27/afffffeag12/dfdfffff7g33/5fffffffdfffff7fff7f7",
  "g15/dfffff7fffffff5g15/dfff33fffff37fffffffff2f5fffefdfffabffffffffdf6fffdfff7fdf7f5ff",
  "f3fffdfff5fffb3ffffff7g11/5fff7fffffff7f5f7g35/5g15/dfdf7f7f7fffffff7f7fd5fffffdg16/dd",
  "g108/"]

/-- Packed bitset 29 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask29 : Nat := sunMask% [
  "g34/eg43/7g11/7fffffffffefffffeg12/7g28/eg12/7g40/efffff6g37/dg47/dfffdg11/efffffffdg2",
  "73/7g17/7g36/eg138/dg53/dfffff7g28/bg46/eg24/bffffff7g11/bffffbg35/edffffeg16/cdg18/5f",
  "ffdfdfffdd7fffefffff6fdffffcg35/dg53/dg251/dg17/eg23/cg23/dg23/dffffff7ffff3g24/bg52/b",
  "7fffffffff7g13/dfffdffffffdg12/dfffddg42/dffffdg22/ddg119/bg47/dg167/bfffffbg17/efffff",
  "ag52/efffffeg13/dg83/7g23/dffff3g24/dffffbg36/dg23/dg11/7g71/7ffff5fffffdg16/ddg108/"]

/-- Packed bitset 30 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask30 : Nat := sunMask% [
  "g26/7fff7fff6g43/7f7fffbg15/eg35/2fffff77ffffeg12/7g46/6g101/eg249/7g47/7f7fffffffff7f",
  "f7g14/7g135/dfffff7f7fffdg35/5g23/7g35/7g31/7g27/7f7fbg49/7fff7f7ffffedffffeg10/efffff",
  "cfffffffdg11/7fffffdfffdf7fffefffff6g51/dfffffdg38/dg11/1g14/dffbfffffdg17/cg14/dg17/d",
  "g14/bg14/dg27/7f5fffffffffdffff5ffffffffdf5fffffffffdfffffffffdg25/7fffff5f75g14/dffff",
  "f7ffdg17/eg20/dffcffffffff5g45/dffffbffffffffdfff3fffbfffffff9fffbfffdg11/dfbg15/dffff",
  "fffffdffffb7fffffffff73g16/dbfffffdg17/dg16/eg171/dffbg23/dg20/dfbdg162/bffffbg23/efff",
  "feag24/bg27/afffffeag12/dfdfffff7g41/dfffffffff7f7g15/dfffff7g23/dffffbg24/dg29/dfffff",
  "ffdffffffff3g90/7fff7g145/"]

/-- Packed bitset 31 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask31 : Nat := sunMask% [
  "g30/7g47/7fffffbg58/7g17/7g11/7g17/bg54/5g35/5g497/7fffffdg35/5g17/dfffff7g35/7g41/7g1",
  "7/7g35/bg17/3g10/e9g23/7fffffdg11/7fffff9fffff7g82/5g23/dg11/1g23/dg17/cg29/cg17/bg42/",
  "7g11/dffff5g30/dg58/5g17/7g23/cfffffeg53/bg77/bg11/3g12/9ffffbfffffdffffffbfffffdffffd",
  "g29/dg161/bg29/ag17/dg162/bffffbg23/efffffag59/bg72/7g23/7g23/dg29/dg137/7g149/"]

/-- Packed bitset 32 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask32 : Nat := sunMask% [
  "g30/7fffeg43/7fffffbg15/eg35/6fffff77ffffeg12/7g40/efffff6ffffff7g30/5fffffffffeg25/7g",
  "11/dfffdg11/efffffff5g273/7g17/7g162/dffffff7fffffdg35/5g17/dffffd7g16/7g11/bffffff7g6",
  "4/bffffff7g41/7fff7f7fff7edffffeg16/cdffffffdg11/5fffdfdfffdd7fffefffff6fdffffcg35/5g5",
  "3/9g11/5g23/9g17/cg47/bg23/cg125/dg41/cg23/dg23/dg11/bg16/7g17/7g42/bg11/7g12/dfffdfff",
  "fffdg12/dffffdg30/dg39/ddg119/bg34/7fffff7fffffedg42/3ffff6g119/bfffffbg17/efffffag52/",
  "efffffeeg12/dg59/7g23/7g23/dg11/7fffffffff7f5fffffdg29/5fff7fffffff5g23/5fff7g79/7fffd",
  "7g22/dg109/"]

/-- Packed bitset 33 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask33 : Nat := sunMask% [
  "g26/3fff7f7fffbffffa7g10/eff3g21/7f3ffb3ffffeg12/bg130/7g12/5edffffffffeffffff7e7ffff5",
  "fff4dddffd5f7fff545ff6ddfffd5ffff7fefffff45ff45fdg226/bfffbfffffff7g16/bffffff3fffff7g",
  "11/7ffffb2ffffb7bffaffbffbbffffbfebffff3ffffb6g126/7ff57f7ff77f7fffdf5g15/5g11/dffffc5",
  "g17/5ffffcg26/bffbffffff77fff7ff3g15/55ffff555ffff55ff555fff5fffffffd1fff5f3ff137ffff7",
  "7g10/df9fffffffff9dbg10/ebffe37fffffeffff9dfffdd5ffff555fffff5ff4545fff9fdfffff3ff657f",
  "fff1ffff5763fffff5fff9f9fffffffffd9dffff97ff33ffff3baffff1fdfffffffffd8ffff745ffff5fff",
  "fd4fff5ff5fff7f5fffffffff1ffff1fffffff4fff1g14/dffffbbff9babffababfffdfdg16/eg10/dfdff",
  "cdfffffbebffadbbff9bffff9ffbffffadfffdfdfffffffffdfdfffffffff777ff6f6ffffdfdfffffffff5",
  "5fffff67ffef55ffcfffffffeg16/56fff47efffff67ff6g13/ddfffff7ff5f6fff6f6fffffddg16/6fffe",
  "f5fff4ffffffff5g10/dfffdf6fffff6fffff6fff6f45g10/bbffbfbbffff7bff7g13/bfffbf7g12/bg17/",
  "bg10/3fff3f7fffff3fffbf7g10/9fbffbf9bff1fefff732ffffd8g10/50ffff7cg17/bffff55g16/76fff",
  "ff9ffff35bg118/9dffbg11/ag13/9fff858fffff6g22/545ff6d57ff372fff6feg10/76g118/bbfffbfff",
  "ffbbffff2bbfffffeffffbbfffafeg15/6fefff6fffffffefff7fbg17/bfffbg12/dd9ffffe7g10/ebfff5",
  "c3fffffffffdcffff5ffffff53ffff57fff777fffffffff7f3fffffffff77ffffffdg16/bbffffbffff7fb",
  "fff73bfff7bbg27/77fffff3ffffffbfff7bfffff3fffff7bg10/7bg10/dfffbg12/bg12/dg23/4fff736g",
  "15/377fffffefffffffffb74g112/"]

/-- Packed bitset 34 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask34 : Nat := sunMask% [
  "g30/7g47/7fffff7g161/5eg16/7g17/7g11/dg23/5g228/bfffbfffffff7g53/7fffffffffbfffffbffff",
  "fff7g135/57ffff77fffffdg17/5g17/5g17/dffffdg29/bffffff77fff7g24/5g29/5ffffbfffffff7g10",
  "/dg11/dg16/e77g10/dffffff7g15/dffffffdg11/57ffff5ffff5f6g10/dg12/bfffffffff3fffff3g19/",
  "ag45/1fffffff6fff5g19/bfff9g55/efffffffffbfffff9fffffffeg135/5f6fff6f7g33/cg23/df7ffff",
  "f6g23/bfffbfbfffff7fff7g13/bfffbf7g41/3fff3f7fffff7g16/dg10/dfeg10/dg192/bfffbg11/ag13",
  "/bfffefag58/7g120/bfffbg11/efffffffefffffbfffafeg15/eg13/efffffbg34/dffffffeg34/5g17/7",
  "g232/7g132/"]

/-- Packed bitset 35 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask35 : Nat := sunMask% [
  "g30/7g47/7fffffbg161/5eg28/ddffff5g264/bfffbfffffff7g16/bg29/bfffffb7fffffffffbbffffbf",
  "ffffff3g136/7fffff7fffffdg35/5g17/dg41/77g40/57g16/7g12/7g22/bdg11/effff37fffffeffff9d",
  "fffff7g16/54g15/677g11/eg23/bfffffffff7fffffffeg35/4fff7g23/9fffffff5fff1g31/eg39/cfff",
  "ffffefffafbfffbfffff9fffffffag40/dg12/7g71/dfffffffff5fefffffefffffdg27/eg31/eg23/bfff",
  "bfffffff7g17/bfffff7g41/bfffbf7fffff3fffbg12/bffffbfffffdffffffbffffffcg11/eg29/dg23/9",
  "g125/9fffbg25/9fffafeg28/74fffeg144/bbfffbg19/effffbbfffeg17/eg13/efffffbg17/bg41/eg34",
  "/7g24/7g34/7g11/7g29/7g17/7g40/bg12/bg41/3g34/bg114/"]

/-- Packed bitset 36 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask36 : Nat := sunMask% [
  "g53/eg212/7g10/ddfffff7g22/eg239/bg11/7g47/3fffffffffefffffbfffffbfefffff7g132/7fffff7",
  "g11/dg94/7g23/5ffffff5g10/5g29/7g23/dbg10/efffff7g17/5ffffffdg10/eg15/ef7g11/ebg22/bg1",
  "5/bfag17/eg17/eg27/9fffffff7fffdg25/afffafag47/efffafbfffffffff9fffffffeg18/dg10/7ffff",
  "f7g17/5g71/ddffffffffdfffffffefffffddg20/efffffeg25/efffffeg23/bfffbfffffff7g17/bfffbf",
  "7g12/bg28/bfffbf7fffff7g18/bffbg13/ag17/eg23/bg155/bdffbg31/eg29/6fffef7fffbfffffffeg1",
  "31/bfffbg11/afbg15/eg17/eg13/efffffbg36/dffffe7g17/7g10/cg17/57ffff77g22/7g131/dfffbg2",
  "5/dg23/efffff6g148/"]

/-- Packed bitset 37 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask37 : Nat := sunMask% [
  "g41/ag11/eg203/efffffffefffffdfff5fdfffdg23/7feg239/bfffbfffffff7g29/7g11/7g21/bfffffb",
  "fffffff7fffffeg129/5fffff7g41/cg61/7fff7g19/dfffff5fffffdfffdf7fff5g25/7g23/dg11/eg21/",
  "dfdfffff5fffffffffcf6g17/7g11/6g23/bfffffffff3fffff3fbg17/afffff6g11/6g27/1fffffff6fff",
  "5g19/bfff9fafffafbg23/eg15/cg23/9fffffffeg125/dfffffffff5g13/dg23/dfff5g31/eg11/cg11/b",
  "fffbfbfffffffff7g13/bfffbg43/3fff3f7fffff7g233/bfffbg31/ag35/7fff3f3fff7g13/eg119/bfff",
  "bg11/2g13/bfffeg17/6g19/bg59/dg11/dg17/5g29/7g131/dfffbg49/eg21/3fffffffeg11/cg112/"]

/-- Packed bitset 38 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask38 : Nat := sunMask% [
  "77ffe6g12/ebffefffffff6fffe6ebffea73fff3effffe73ffe6g12/efffff7ffff377g14/efffffee6eff",
  "6ffbffdff8ffcf69ff4fffffff7dff7fefffcf79ffff7dg22/6fffff7g12/efffffcff4ffcffef76fff6fd",
  "fffff6g16/7efffffffffeffffff7efffff5fff4ffffff7fffff7fffff7dfff5f7fff7fffffeg11/c6ffff",
  "7fbffdbf8ff5feaffcafffffffcfff6f9fffaffffff6dff56f9ffc6ffffffefffcf6fffff7bffdf7bffdff",
  "ffffffcffc6ffffceg108/e6fffffbfffbfffffff7ff7fffffffeffffeeffffff3fffbffff7ff7fffeffff",
  "ffefff7ffffffff7ff7bfffffbf6fffaf7ff7ffeffff7fff7fffffdfffffff7fff51ffffff7ffff7ffffdd",
  "g10/df7ffff7ffffff7fff5g11/5fffffddg10/7fffffdd6fff66g10/4f7fff55ffffff7fff6fffffddfff",
  "fff6fff5g13/7fff5g17/ddffffe6g10/ef77ff77fffffbffffff75ff55g13/9fffd71fff17dfff771ffd5",
  "ffffff7fff5f7fffffffff73fffffff7fff3fdfff5ffffddf6ff7efffffdffffffefffcdffffff7fff7fef",
  "ffeef7fff5ffff57ffffcdffffffefffcfffffff77ffff7fffd5f6ffeg11/cdfefffffdfff9f5ffff6efff",
  "3ffffff7ffff5efffff75fff16cfff7g18/7g11/7ffff1fffffff4fff5feg221/effe6fdffddffff4ff6ff",
  "f6fffffffdff77fdffccg11/effffc4g10/5ffffffffdffddf7ffd5f6ffeff6ff66fcffcc66ff6ffbfffbf",
  "fff6f66ff63ffffffeeffeeebfffbf3fff3ffffff77ffeeg12/eg11/73fff3f6fff6f6ffeffeg14/ddfdff",
  "fffcffc5ffffffecffedffffff75fff76efff777ffe7ffffff7fffffeffffff5fff5fffffff6ffe7fdffcf",
  "fffffdg115/9fffbfffffffcff60g13/9ffec79fff36cff7ffdffecg19/9fffb73fff7g13/effeeg115/bf",
  "ffbffffeffafff2fffffffefffefbfffafbfffbg10/e6g19/bff7g11/efffff66g13/dffddfeffeg13/7df",
  "ff5fdffdf7dfff5ecff5675ffddg10/4fffffff75ff55fffffff6ffe6f4ff4cffffff7fff7fffffdfffffd",
  "f7g11/7fffffffffdfffffff7fff5fffffdg13/7fffff7fff5fffffdg17/dfffff77fffffdffffff6fff77",
  "g23/dffff57g24/7fff5dg22/ddg108/"]

/-- Packed bitset 39 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask39 : Nat := sunMask% [
  "g30/efffefebg10/effffffbfff7g23/3g16/efffffeg14/affefefffeg11/7fefffeg50/efffffeff6fff",
  "ffeg31/7g76/dfffffffbfffbffffffeafffbfffffffefffffbg10/efffffffffe7g18/7bfffffbg11/eff",
  "efffffeg341/cfffffdfffffff7fff6fffffdg25/7g21/ddffffeg11/eg127/efffcfffffff7fff7g23/dd",
  "ffffffeg11/77ffffffffddf6ffeg11/cdg13/7fffffefffbffffff7ffff7g53/bfffffff6g236/ddffffc",
  "ffeg20/dg18/dg22/ddffffddf6ffeg11/cdfffffffbfffbffff6feefffbffffffeeffefebg16/7g30/bff",
  "fbf6fff7f6ffeg230/bg14/eg14/bffefffffffefffffffffedg25/bg137/bffffffffeffag38/eg20/bg1",
  "4/efffffeg17/dffeg26/dg17/dg32/efffffeffdg23/dg13/7fffffffffdg17/dg19/7fffdfffffdg17/d",
  "g12/dg66/7ffffdg23/dg108/"]

/-- Packed bitset 40 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask40 : Nat := sunMask% [
  "g18/ebg10/6fffffebfffffbffffeffffe7bg16/efffff7fffff7g22/eg13/bg29/bg47/efffffeg23/eg1",
  "6/7eg27/4ffffff7g16/dfffff7g17/cg223/bfffbfffffff7g10/effffefffffffbfffbg18/eg12/7fffb",
  "fffffbfffffff7g136/7ffff5g24/eg17/7g22/dg29/bffffff77fff7g19/7fff7ffffff7ffff7g23/3fff",
  "ffff7g27/dg11/dffffff7fffffeffffff7fff5g11/dg18/77ffff7ffff5f6g15/dg18/7ffff3ffffff7ff",
  "ff5g36/7g11/7ffff1fffffff6fff5g233/dfffffff6fffeg29/efffffcg23/df7fffff6g15/dfffffffbf",
  "ffbfffffff6fff7g13/bfffff3fff3g37/3fff3f6fffff7g21/dfffffffefff5ffffffeffffdg11/7g18/7",
  "fffffeg10/5fffffffeg15/dg115/bfffbg11/4g13/bfffffbfff3eg35/73fff7g17/eg115/bfffbffffff",
  "fbfffafffffffefffefbfffffbfffbg11/eg19/bg21/eg19/eg77/eg135/dffffff6g59/7ffffdg23/dg10",
  "8/"]

/-- Packed bitset 41 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask41 : Nat := sunMask% [
  "g18/eg29/eg23/efffff7fffff7g138/dg22/7g18/efffffdfff5ffffff7fffff7ffffffdfffdfffff7g17",
  "/dg18/effffbg42/efffff6fffff7g144/bfffbfffffff7g16/eg29/eg12/7fffbfffffbfffffff7fffffe",
  "g130/7ffff7g24/7g17/7g52/bffffff77fff7g24/7dfffffdfffdffffff7fffff7g10/3fffffff7fffffd",
  "fffdfffffdg11/dffffffeg11/7fffffeg22/dffffffeg11/77ffff7ffff5f6g15/dg18/6efff3ffffff7g",
  "17/6eg22/7g11/7ffff3fffffff6fff7g229/dfffdg19/dfff7g23/5g19/dfffdf7fffff6fffff6fff7fcf",
  "ffdfffffffbfffbfffffff6fff7g13/bg47/3fff3f6fffff6fffffeg227/9fffbg11/3g24/6g30/dfffb73",
  "fff7g133/bfffbfffffffafff3g13/bg21/7g19/bg21/7g13/dg22/7dg46/7g12/7g142/6g59/7ffffdg13",
  "2/"]

/-- Packed bitset 42 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask42 : Nat := sunMask% [
  "g108/6g17/7g11/7fffffeg71/76fffffdfffff6g16/7g41/7g12/7g22/6g12/9ffffeag11/dg16/eg23/7",
  "g12/bg11/cg118/e6fffffbg11/7g16/eg18/7g10/eg36/effff7g29/7g95/7g11/7g186/7g16/eg11/7ff",
  "fffeg29/eg24/6g17/eg11/7fffffeg10/7fffffeg11/eg23/7g24/6fffffeg221/efffffdg23/dg53/7ff",
  "fff6g11/cfffff6fffffbg11/6g17/bg17/7g29/3fffff6fffff6fffffeg227/bg11/eg28/eg36/3g137/b",
  "g11/ag17/bg77/dg22/7dg22/7g42/dg136/6g197/"]

/-- Packed bitset 43 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask43 : Nat := sunMask% [
  "2f22f2fff0f8ffffff2f58f0fff8f0bf99f92ff0f02ff2f0af00f8ff80f4ffffffff44f42f00f02f22ffef",
  "c6ffffffff6f44f62f11f0aafafa8ba8f8cccdfc99f9f98888f89999f9898ff8f9fff88c88f8f898fcb8a8",
  "f8ffffff8888f8afaafa8f88f8f89affeeeefef8a9f832f3f21100f81801f098e8f810c9f015f1f91f00f0",
  "f0f0f0baa8f8f2f2f7b888f81000f05444f432a2f29240f0f0f2fa7644f41f01f82222f24544fc0821f040",
  "48f08188f01111f9g12/0800f8f080f4a8c8f80001f42322f22223faf208f0ff02f26644f4a663f22263f2",
  "8140f8f841f40840fff0caf11153f9f14ff0f0f0f03151f9f0c8f4acc9f80052f01151f1236ff28240f0f0",
  "42f27646f40049ff622bfaf3f3fa3a27fa6777fe22abfa7777ff23fbfb66f7fefffffff2e3ffaaabfa2223",
  "fa22a3feb333fbaf3ffaf223fa7777ff2227ff66e6f6a1a0ffffffffa9cff8288ff037b3fb218af424f4ff",
  "2080f8f080f4a88ff82080f0ffffff22a2f2a2a0f0f0f2fa66c4f4ffffffe666f6ffffff0801f41153f564",
  "cff41111fd0104f400f4fc3191fff8fffca889fc31f8f40180f4ffffffd311fff113f7eeccfc0003f43733",
  "f39f11f91f17f11551f1ff99f1df9ff91d1ff115f1f51513f9fd99fdbd99f95511f11d15f13f33f39711f1",
  "f517f37775f5dd99f9f3b7f3218ff808f5ff00c5f0008df01595f90f85f000f5f140c5f8f88dfcffffffcf",
  "95f8f8cdf032a7ff828df0f287fff6c5f40a85f0f222f2030ffc0f01f02262f28a8ff81311f9c75cff42f0",
  "f00200f8ffffffaaf8f80f00f00202f02222fa8200f0f2f2f2e644f48b89fc2222f24544fc0801f0004cf0",
  "0088f41111f9ffffff02f3f022a2faffffffa888f80010f00000f02222ff8200f1f002f2664cf40029ffaa",
  "fafb8f82f94cc5ff00c0f100c9f1ffffff3191f100f0f1f1a2f9f98cfdb888f90094f10094ff2fa2f38aa8",
  "fdf1f2f366c4f5ffffff22f6f7a9cff98845f1ffffff80ccf111d5fb1155f100f4f10244f9f1f4f5bbfffb",
  "1175f9ffffffafeefb924ff5f046ff6667f7204ff1f223f2f322fbfa23f2f26ff2f6fbf2f333fff322f2f2",
  "fafff666fff3a2f6fbbbffff2af2ff32f2f626f2f222f2f222f6f6f6fff223f2ffffff0108f80809f0104a",
  "f00088f2ddddfd8308f0f0f8f06a2afaf08ff4g12/1008f0f22af28209f0f22af267ccf40009f0g109/6e6",
  "ff0184f8ffffff10c0f00088f0f9f1fdffffff00f0f00080f8ffffffa888f8ffffff44d4fc22a3f282a0f2",
  "f5dfff77d5f50081f022eaf63180fc3fc1f0a8f0f22088ff3f91f92181f024f0f064c5fcf080f6a888ff20",
  "80f0a080ff62a2f2aa88f0ffffff66c4f4f481f022f2ff0120f88821f00068f020a8f01133f90121f411f1",
  "f1fffffff1a1f4a8a8f822a3f28820f4faaafefffffff222f26664ff98fff8ffffffd5c4ffff67fff76fff",
  "d5ddffd555fff555ffddf4ffd54fffffd5fffdecfff7e6ffd54ffff766fffffffffd46fffff4ffd5f5g117",
  "/100fafb11f12060f02188ff9111f90100ff00f0f00000faf080f4a8c8f80000f8ffffffaaaafec644fcf0",
  "02f2f645f44445f4g108/"]

/-- Packed bitset 44 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask44 : Nat := sunMask% [
  "2f22f2fff0f8ffffff2f50f0fff8f0bf99f92ff0f02ff2f02f00f8ff80f4ffffffff44f42f00f02f22ffef",
  "46ffffffff6f44f62f11f0aafafa8ba8f8cccdfc99f9f98888f89999f9898ff8f9fff88888f8f898fcb8a8",
  "f8ffffff8888f8afaafa8f88f8f89affeeeefef8a9f832f3f21100f81801f098e8f81089f011f1f91f00f0",
  "f0f0f0baa8f8f2f2f7b888f81000f05444f43222f29200f0f0f2f27644f41f01f02222f24544fc0821f000",
  "40f00188f01111f9g12/0000f8f080f4a888f80001f02322f22223f2f200f0ff02f26644f42223f22263f2",
  "0140f8f841f00040fff0caf11153f9f14ff0f0f0f03151f9f0c0f4a8c9f80052f01151f1236ff28240f0f0",
  "42f27646f40041ff2223faf3f3fa3a23fa6777fe22abfa7777ff23f3fb66f7fefffffff2a3ffaaabfa2223",
  "fa2223fa3333fbaf3ffaf223fa7777ff2223ff66e6f621a0ffffffffa9cff8208ff033b3fb2182f020f0ff",
  "2080f8f080f4a88ff82080f0ffffff22a2f2a2a0f0f0f2f266c4f4ffffff6666f6ffffff0801f41153f564",
  "cff41111fd0100f400f0f43111fff8fffca889fc31f0f40100f4ffffff9311f7f113f7eeccfc0003f43733",
  "f31f11f91f13f11551f1ff99f19f9ff9151ff115f1f11513f9fd99fdbd99f91511f11511f13f33f39711f1",
  "f513f37775f59d99f9f3b7f3218ff808f5ff00c5f0008df01195f90f85f000f5f10085f8f88dfcffffff0f",
  "95f0f085f032a7ff8285f0f287fff6c5f40285f0f222f2030ff80b01f02262f28a8ff81311f94754ff02f0",
  "f00200f8ffffffaaf8f80f00f00202f02222f28200f0f2f2f26644f48b89fc2222f24544fc0801f00040f0",
  "0088f01111f9ffffff02f3f02222faffffffa888f80010f00000f02222ff8200f1f002f26644f40021ffaa",
  "fafb0f82f94cc5ff00c0f10089f1ffffff3191f100f0f1f1a2f9f988fdb888f90090f10090ff2fa2f38aa8",
  "f9f1f2f366c4f5ffffff22f6f3a9cff90845f1ffffff00ccf11155fb1155f100f4f10244f9f1f4f5bbfffb",
  "1175f1ffffffafeefb924ff1f046ff6667f7204ff1f223f2f322fbfa23f2f26ff2f2fbf2f333fbf322f2f2",
  "f2fff666fff3a2f6fbbbffff22f2ff32f2f222f2f222f2f222f2f6f6f7f223f2ffffff0108f80809f0104a",
  "f00088f2ddddfd0308f0f0f8f0222afaf08ff4g12/1008f0f22af28209f0f22af2674cf40009f0g109/6e6",
  "ff0180f8ffffff10c0f00088f0f1f1f9ffffff00f0f00080f8ffffffa888f8ffffff44d4f422a3f282a0f2",
  "f5d7ff77d5f50081f022a2f23180f83f81f020f0f22088ff3f91f92181f020f0f064c5fcf080f6a888ff20",
  "80f02080ff22a2f2a280f0ffffff66c4f4f081f022f2ff0120f80821f00060f020a8f01133f90121f011f1",
  "f1fffffff1a1f4a8a8f82223f20020f0faaafafffffff222f26664ff98fff8ffffffd544ffff67fff76fff",
  "d5ddffd555fff555ffd5f4ffd54fffffd5fffdecfff766ffd54ffff766fffffffff546fff7f4ffd5f5g117",
  "/100fafb11f12060f02188ff1111f90100ff00f0f00000faf080f4a888f80000f0ffffffaaaafac644f4f0",
  "02f2f645f44445f4g108/"]

/-- Packed bitset 45 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask45 : Nat := sunMask% [
  "6f66g14/6ffag10/bbffeff6ffffffffefaafffff2g14/effag11/7g10/67ffffbbffeffefffffbffefeff",
  "ffffbg10/bbffefefffffffffef8ag11/affffffffeffag10/bbfffffeg10/bbff76fffffddffffe7fffff",
  "fefffcdfff7fffff7f7g10/efefffffffffedeffffffff7ffefffffffff7fffffefefff65fffffdg111/6f",
  "effffddbfff963ff6b6afffffffff95ffff36fffffffff7553fff1faffedfbff6fffff7ff3g10/73fff363",
  "ffffffffedfbffe66ffffbfffffa2fffe7g12/7fffe7g17/6ffffebafffefffffeg13/3g11/7ffffeefff6",
  "7f6fffdfbffffffffebffffe9ffff7ff3ffebfeffffffff69f2fff1f3ffefffff6g18/3f7fff3f2fff7g10",
  "/ee67ffffffffec67ff7f7fffeccfff7d57ff6f67ffffffff7df7ffffffffefcfff7g19/77fffff7ffffff",
  "ffeeg113/7fffffb9fffffffff63efffea8fff7fffffefafffffffff67cffffag10/eg18/7fffff2afffff",
  "ffffef8ffff67effffbfffffb3ffffeafffeafff7f77ffeffeffffffff7fb3ffffffffeeg10/7ff3g10/b3",
  "fffffffff6f7ffefabffeeeeffffdfffe8abffebefffe88ffff9bg15/eaaag10/ceffefffffeffag10/bbf",
  "ffbaffffecg17/bbffeee7ff67efffeaefffffffff73b7fffffffff3a3fffbfffffaafff7fffffeg13/bff",
  "ffbf3fff6e7ffffffff66f6fffddfffee77fffffffffccfff7ddfff7777ffffffff66c6fffff6ffffffff7",
  "g18/7fffff6f7fff66fffeccffff767fffbbbffff23ffff7g10/b33fffbeefffffffff66ffffff2fffbbbg",
  "11/afffffffff333fff666fff6f7fffeabg220/eeffffbg11/eaffffbg21/6feeffffffffefbag22/bbg20",
  "/effefffffbfffffbffeffag11/bffeg11/effffffffbffeffaffeg20/bg17/bfffffffffbbbffeabbff73",
  "6affebaffffbfbffebag16/7f7ffeaaag11/2g15/232fff667g15/ddfffff67fffffffffddffffd5ffff77",
  "g10/54ffffff7fffdfeg28/66fffff7g123/9dffffb37ff63feffe9cffff937g15/306fffffffff9dg22/7",
  "77g14/eceg111/"]

/-- Packed bitset 46 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask46 : Nat := sunMask% [
  "g36/eg11/eg59/eg35/eg71/76fffffdfffffeg16/7g18/eg22/7g12/7g130/6g17/7g18/bg10/75fffff9",
  "g10/eg24/3g11/dffffe6fffffbg28/eg18/6g10/eg36/effff6g29/7fffffeg11/eg276/7g16/7g11/7ff",
  "fffeg12/7fffffeg10/eg18/7fffff6g17/eg28/7fffffeg11/7g23/7g24/6g227/6fffffdfffffeg17/dg",
  "17/6g35/7fffff6fffff6fffffcfffff7fffffbg29/bg47/3g11/6fffffeg268/6g174/bffffeg23/ebg53",
  "/bg23/dg23/dg17/5g173/dg10/7g30/7g53/cg112/"]

/-- Packed bitset 47 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask47 : Nat := sunMask% [
  "g18/eg29/efeg21/eg150/ddg21/7g18/eg11/edfffffffff7g12/7fffffeg12/dg159/7fdfffffffffeff",
  "fff6fffff7g42/bfffffbaffff7g16/eg24/bbfffefffffeg13/bg17/eg129/7g29/7g11/efffff7g35/eg",
  "131/67g16/eg11/67cg15/eg24/6efffffffffefcg11/bfffffbg15/7fffffeg11/7g11/eeg10/7g13/bg1",
  "0/6ffffefag11/dffffbbfffebg28/eeeg11/cfffefffffeg13/bffffbbffffeg125/ddg22/dg17/6eg34/",
  "7fffff6fffff6fffffccg10/bbfffffag22/beg22/bbg22/3bffff6effff6fffffeg268/6g11/efbg160/b",
  "g28/ebg22/eg36/eg17/ddfffffeg16/dg17/5cg10/dg30/eg130/9dfffffffff6g31/cg10/bdg39/eceg1",
  "11/"]

/-- Packed bitset 48 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask48 : Nat := sunMask% [
  "g18/7g29/efag21/eg31/bg118/ddg16/ddfffffffff7f7g10/eg11/edfffffffff7g18/eg12/dg233/2g2",
  "1/e7g17/7ffffffbfffffffffeg13/3g17/eg28/dg29/dg35/7fffff7g22/edffff7f7ffffdffff7dffff6",
  "g11/7dg10/efffff7g19/7g15/eg149/efafffffffffefcg15/eg24/6afffffffffef8g11/bfffffbg10/e",
  "afff7fffffeg13/bfffffffffeeg24/bg10/6ffffefag11/dfffefeg10/eeg21/eeeg11/cg34/eg18/bg17",
  "/efffffffff7fbg10/7ag11/afff7fffffeg13/bg10/7g17/ddg16/ccffffdg17/6eg40/efffff6fffffcc",
  "g11/bfffff3fffff7g28/67g11/bg23/bg10/6fffffeg228/bg39/6g11/efbg23/bg184/7g41/7g17/ddff",
  "fff7g10/ddffffdfffff77g10/d5g10/dg30/7g130/ddfffffffff7ffffffdcffffdg18/2g35/7g15/eceg",
  "111/"]

/-- Packed bitset 49 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask49 : Nat := sunMask% [
  "g33/bffeff6g11/bfffff3g14/eg14/7g11/7ffffbbg333/ddfffffe7ff7g12/dfffff7g10/75dffffffff",
  "fedg25/7fff7f7fffffffffdg40/eg49/bg51/7ff7fffffeffffffff7ff7fff5f7g29/7fff7f6fff7g23/d",
  "efff7g11/7dffff7ff7g22/cg24/7fffff7g158/efeg10/7dffffeg35/6g12/dg17/bbg20/effeffffffff",
  "7ff3ffffffffeeg10/7g13/b3fffffffff6f7ffffbbg225/ddfffeg17/7dffff77f7ffffffff77dffffff6",
  "g33/6f7fff6effffddg11/bbffffbg18/bg15/7fffffff3ffffbbg22/b3fffffffff6f7ffffbbg226/bg51",
  "/efbg23/bg36/bg17/bffeg20/bffeffbg23/bg17/bg11/bfffffbg17/bg21/7g35/7fbfff7g17/dffffff",
  "f7g33/5fffffff7fffdg31/7fffff7g123/dffffffb7ff7g12/df7g17/7g51/dg112/"]

/-- Packed bitset 50 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask50 : Nat := sunMask% [
  "g18/ag17/bffffaeffffeefeffeffaffeg12/afffffbf3g21/af3g118/ddg10/efffffcffffdg18/eg12/d",
  "ffdde5ffdd4fffffeffffd6fffffcfffff7fffddfdg232/a2fffe7fffeffffffff7fffa7fffbg14/efffbb",
  "bfffa26ffaaffffebbbffbaffffbf22ffaf7ffffafeg128/cff7fffefffffdf5fffeffffefffffcg12/efd",
  "ffcg18/dg17/cf7g14/bfffffff7g16/bffffbd5fffdd55ffdfd9ffdbd9ffdd75ffdbfffffbf3ffbbffffb",
  "f5fffbfffffddf9fffffffffb9fffbfaffffe2fffab1g10/8ffffbd5ffffcfcffff9cffeffffffeffffaff",
  "fffab2ag10/28fffffffff8f8fffffffff9bfffdff2ffaaafffabaffff9bbffff7ffffcefffff77ffdffff",
  "ffaeffffff6ffc9ffffba2fffa9ffff9fffffae6fffc8fag11/dffdfaaffaaafffaaag21/ceeefffffffff",
  "af8ffcfbfff8ffffffaaafffbffff9ffffffeeffffceg10/9fdffdffffffe3ffffa0g10/b1ffffc4fffff7",
  "effff98ffdffffffaafffffdg10/cafffdf9ffffe6g17/ddffdfffffdfffffffefffffddg16/eeffdfdfff",
  "dg11/dg13/efffffcdffffefffffccg10/bfffbfa2ffff67g16/bfffbf6fffff66fffffaffefbbg14/afff",
  "ffff2fffaf66ffff6fffff6g10/bffffbfa3ffaf67ffeaag10/bffffbf6ffffee6ffeg19/7g17/66ffee7f",
  "fffa62g118/bdg22/bg10/dg19/cfffffffffc6fffff2efffe2ffffffdffff7ffffeeg11/dfffdg24/edff",
  "fdecfffdeffffdfdffffedfffffffffdfcffffeefffffefffdfffffffefffdfcg10/bbfff9fafffcafffff",
  "b3g10/a3fffcf7fffdfffffff7fffeeffffcffffffeefffefafffeg11/beeg16/dddfffff6g10/7ffffdd5",
  "ffff7ffffddffffdf4fffffdffffdfffff7eg10/76g10/ddg130/9dffbfffffff6ffffa1fffff91g17/5ff",
  "fffffffbacffea26ffag12/e6g11/7ffffe46g111/"]

/-- Packed bitset 51 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask51 : Nat := sunMask% [
  "g50/efffffag23/3g142/ddg10/eg29/eg12/dg16/efffff7fffffeg12/dg232/baffff7g12/7g46/bbg16",
  "/7ffffffeg131/7g11/5g94/7g23/dfffff55ffffd9g23/3g10/7g12/9g10/dg11/6fffff5g17/dffffffc",
  "fffffcg22/6g11/6ag11/8g10/bffffff3ffffafffffbffffffbg16/7g11/eg17/6g17/6g23/bbffffafff",
  "ffbg23/eeg28/eag16/eg125/ddg22/ddg17/effffdg35/efffffefffffccg10/bfffffbag22/bg18/ag28",
  "/3g11/7g233/bdg53/cg16/7fffff3g11/7g143/bg11/bg41/ag17/eg17/ddfffff6g16/d7g17/4g10/dg1",
  "61/ddg16/5g35/ecg22/7g17/ceg111/"]

/-- Packed bitset 52 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask52 : Nat := sunMask% [
  "g41/bg11/efffffeg163/dg41/eg12/dfffff7ffffcg17/efffff7ffffffdg242/eg53/efbfffbg13/7g13",
  "8/7g130/5fffff55g10/dfffff75g22/7g12/9g10/dg17/7g17/5ffffffdg28/7g11/ebg11/9g10/bfffdg",
  "11/bfag17/efffff7g11/effffff7g10/7g17/7fffdg29/afag23/eg29/ag17/eg18/dffdg13/7g17/5g29",
  "/dg41/ddffffffffdfffffffefffffddg16/eg41/efffffefffffddg10/bfffbff7fffff7g16/bfffbf7g1",
  "2/bg40/7fffff7g15/bg13/ag17/efffffeg173/bdg22/bg41/6fffff7g147/bg13/3g15/eg13/7fffeg13",
  "/efffefafffeg13/eg17/ddfffff7g17/7g10/dffffff5g10/dfffff7g155/ddffbg13/7g35/edffff67g2",
  "8/7g118/"]

/-- Packed bitset 53 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask53 : Nat := sunMask% [
  "g36/bfffffefffffeg23/ag29/bg120/ddg21/dg18/eg12/dfffdeffffdg18/cg10/dfdg255/a7g34/afff",
  "ffbbg172/eg23/eg41/dg48/7g17/ddffff75g11/3g10/5g12/9g10/dg35/7g12/eg22/2eg10/a8g11/9ff",
  "fffffffdbg17/effff9bfffff7ffffcefffff7g10/eeffffff6fffffffffa2g17/7g58/eeg10/eg17/aeg1",
  "7/eg16/dfdg16/7g11/3ffffdg13/bg10/bg23/9g23/ddg16/efffffdg17/eg41/cdffffefffffddg10/bf",
  "fffff7g22/bfffff7fffff7ffffffag40/7g35/eg10/bg187/dg33/dg29/cg19/dg51/eg11/eg11/eg17/e",
  "g66/7g34/eg24/eg16/dddfffff7g15/dd7ffff7g23/dfffff7g23/dg131/9dg16/7fffff95g33/e27g147",
  "/"]

/-- Packed bitset 54 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask54 : Nat := sunMask% [
  "g18/ag17/bfffffefffffefefffffag15/ag29/bfbg118/ddg40/eg12/dffffeg23/eg12/dg237/eg17/a7",
  "g22/bg11/eg11/ag167/eg23/eg41/eg60/d9fffffdffff7g23/7g12/9g10/dg17/5g24/cfffffcg34/6ag",
  "11/8fffffffffbfffffffbg10/effffbg11/eeffffff7fffffffffaeg10/bg11/bg12/6ffffafag11/dfff",
  "ffffffag29/eeefffffffffafdg21/bg12/eg16/bg29/bg12/7ffffffbg58/ddg16/efffffddg16/eeffff",
  "dg35/efffffefffffccg17/3g28/efffff66fffffafffffbg34/6fffffeg282/eg159/bg11/ag36/7g16/e",
  "g42/ddfffff7g10/7fffffd5ffff7g12/7g10/dfffff7g155/ddg16/5fffffd7g17/5g33/eg131/"]

/-- Packed bitset 55 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask55 : Nat := sunMask% [
  "g11/effffffeg10/bffffffbfffffeffffebfffffffbg15/ag13/efffffffffefffffbfbg119/effefffff",
  "fffeefeg14/6efefffefefffffeffffffffeffefffffefffefeffeefeff6ffffffffeg126/cfcdg10/66ff",
  "fffeffdf57g11/4feffffffffdfffefcffecfffffdff5ffefeffecf46ffff67feffffffffdg20/beffffef",
  "ffffffff7ffag23/bffbffffffffaff7fffffffbag14/7g16/edg10/effefffffffff7ffffeefefff4ffff",
  "fffeffffffffdffeg14/eefeffeffffff6fefff5g29/7g14/eff6fefffffeg12/effdfefffffefffcg11/7",
  "fffff7ffeffffedg13/dffbff3ffbff7ffbg14/3g17/9fffffdg14/bff3fffff3fffff5ffbffffffff9g11",
  "/cffeffffffeffffbfffffbbfffffafafffcfffffcffffbff8ffeffffffeg13/ag11/8fffffffffdf9ffff",
  "fffffcfefffffb1ffffe7ffffffff9f7fffef7effcff4g14/aff9ffcfffffbfffffefa2ff9f3ffffff6ffe",
  "ff5ff9fb9g10/ddfffff3fbaffffafffbg17/7feeg11/afd9fefffffbffffffeff2ff9fdbffffffffeg17/",
  "9fdbg11/7g14/bfbbffdffdg10/9fffbf9dffffffff9ff5ffffbfffdfbbg11/5g14/afcffbfffdfbffffff",
  "fffcfb9ffdffffffffcffcfffffffbffffffbfffffdffffbffffffefeefbffffffffceffefffffbfdg14/b",
  "ff3ffbg11/bffffffff6ffeg14/affeffbffffffffefffffaff3fffffbg27/efeefeffbffbffeefefffafb",
  "ffffffbfaafeffffffeffffag18/bffffbffffffbfbbffffaefafffffebfbbg116/effefag15/ag32/efab",
  "feffffffeffefefffbfbffbbg16/bfffffffffbfccfffffffbfff6fbffffffbfd5ffaff7fffff4ffefffff",
  "ffcfffafcdfffffffbaffcffeffefbaffeffffffffeg17/bffffbfffffbag40/eg12/effffefffffeg11/a",
  "efffffbg11/dfddg22/57ffff7g17/dg15/dg19/57fffff5g124/ccfaffb5fbfff6fffffcffdf57ffefaeg",
  "13/ag30/cf4g129/"]

/-- Packed bitset 56 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask56 : Nat := sunMask% [
  "g36/bfffffeg13/bg15/ag13/efffffffffefffffbfbg132/eg53/eg281/7ffag23/bffbffffffffeg11/a",
  "g14/7g28/eg12/7ffffeefffff6g40/effffff6fffff7g44/eff7g20/eg32/7ffffffffdg43/3g17/9ffff",
  "fdg23/3g59/ag53/ag11/9g17/b3g14/bf7fffef7effeffeg14/affbffffffffbg11/bf3ffffff6ffeff7f",
  "fbfbbg10/dg39/eg13/dg33/eg17/bffbg26/bfbg17/bg15/bg13/bbg28/dg18/eg17/eg46/eg11/dg17/3",
  "g41/bfffffbg23/bg297/efebg23/bg26/bg23/bfffffaffffffffeffeg11/ag11/affeffffffffaffeg26",
  "/bg65/eg23/eg19/dg23/5fffff7g17/dg35/77fffff7g124/dfffffb7fffffefffffeg56/cf6g129/"]

/-- Packed bitset 57 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask57 : Nat := sunMask% [
  "g36/bfffffeg29/ag23/efffffbg473/ag35/ag55/eg17/eg23/dg17/eg63/eg23/eg41/dg43/3g17/bfff",
  "ffdg17/3g107/ag11/8g11/bfffffffffdg23/9fffffff7fffcg17/eg11/bfffffeg17/efffff9g53/eg11",
  "/eg17/eg35/9fdg27/bfbfffdg13/bg23/bg35/dg83/cg11/dg17/3g23/eg17/ag23/7g63/bfafffffffff",
  "eg23/bg215/eg41/bg23/bg149/eg23/eg17/dfdg23/5fffff7g53/dg131/dfffffbg17/5g183/"]

/-- Packed bitset 58 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask58 : Nat := sunMask% [
  "g36/bfffffeffffebg23/ag23/eg172/effffffffeffefffffffffefeg17/eg327/7g28/eg12/7ffffeeff",
  "fff4g47/6g50/eff6fffffffeg12/effffeg27/7ffffffffdg13/dffbg11/bg14/3g17/bfffffdg14/bg17",
  "/bg35/bfffffbg62/8g11/bg18/3fffff7ffffffffbf7fffef7fffeffeg14/eg11/bg20/6ffeff7ffbffbg",
  "25/eg24/eg11/effdfeg50/dbg11/7g16/bg17/bg57/bfdffffffdfbg11/b9ffdffffffffcffdfffffffbg",
  "17/bg20/ceffefffffbfdg14/bff3ffbg20/7g17/bffeg17/ag47/bfffffffffafbffffffbfafffffffffe",
  "ffffag18/bg19/aefafffffeg186/effeg38/bfdg21/bg31/cffffffffbbg41/bffffbfffffbg41/eg12/e",
  "ffffeg18/efffffbg11/dfdg23/57ffff7g33/dg19/57fffff5g124/dffbffbdfbg20/bg177/"]

/-- Packed bitset 59 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask59 : Nat := sunMask% [
  "g36/bg59/efffffbg134/eg53/eg10/7g273/bg23/bffbg20/bg14/7g16/eg11/eg12/7g59/6fffff7g47/",
  "7g20/eg26/7fffff7ffeg157/bg65/bg17/b3g14/bf7fffff7g21/affbg20/bf3ffffff6ffeff7ffbfbbg1",
  "0/dffffff7g46/dg21/dfdfffffffffeg17/bffbg26/bfbbg16/bfffbfbg23/bbg26/efcg21/dg62/effef",
  "ffffffdg17/3g23/7g17/bfffffbg23/bg243/eg53/efag23/bbg16/bfffffffffbfcg21/bfdg27/bg23/b",
  "g29/bg89/eg19/dg23/5fffff7g17/dg36/7fffff7g124/dfffffbg201/"]

/-- Packed bitset 60 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask60 : Nat := sunMask% [
  "g18/2g11/bfdfff3g13/dfffffbg29/cg11/5fffbfbg117/7f5eff7f7ffffffdg14/7f7g12/cg10/ddg23/",
  "dg10/5dffffddg116/efcfffffffff6f4cffffffff7f5fffff7g17/ddffefcdffeg19/44fffff6g26/3f2f",
  "ff7f7fffffefff7f77ffbffbg17/3ffbfbbg20/af3g11/77g16/e7g10/cg12/7g16/d4ffffc4g28/e5ffff",
  "f6ffffd5g20/effdff7g17/7ff7g11/dffffffffeffdff7g20/5fffff7fffffdg134/effdffff8dffbfd5f",
  "fbfbfffffffffefc5ffff8dffffffffeg20/dfffff7g10/9dg14/3fb3ffff6affffffff3f7g15/7f73ffff",
  "ffffafffff7g17/afbffffff2ffff67ffbfbbg10/57ff6f55ff6f5fffffdeg20/7ff6g10/ddg22/ddg10/5",
  "dg14/af82ff6fc5ffafeeffffc9ffffffff3fb3g11/2ffff8cffbf89ff6g17/efacfffff2ffffc5g14/efc",
  "fffefeg11/eeffffddg14/efcffffffeg28/dg11/efffffdg11/3affff3bg11/bfffffbffff7bg10/7ffff",
  "fbaffffbbg22/bbg16/bbg224/2fag24/bg14/6fe7ffffffffafag21/bfb3g16/bbffffffffbfcaffbfebf",
  "feffaffffcfffbfdbffbffbg16/caffafcbg20/affbg10/dfffffdbffffffff3ffaffff6bffffeaffffaaf",
  "f3f7bg22/bbffffffff6g26/bffff6g17/d7ffff7fffff7fffffddffff5dffff7g11/5fffffd5fffffdg29",
  "/7fffff5fffffdg118/4affff91ff2f6affff88g20/ef62ffff88g26/ef4g11/effffffdg110/"]

/-- Packed bitset 61 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask61 : Nat := sunMask% [
  "g438/efcfffffffff7g13/dg27/efeg57/3fafff7g41/bfbg21/afbg71/dg75/7g17/7g229/dg53/dg15/b",
  "fbbg35/bffffffffag23/afbg15/bfbbg14/eg49/dg23/dg27/afbaff6feg21/3fbbg20/bfag21/efaefff",
  "ffag20/efcfffeg19/dg17/dffffffeg46/dg11/bbffffbg18/bfffffbg17/bffffbbg22/bbg16/bbg224/",
  "afag51/afbg21/bfbg27/bfcfffbfebg16/dbffbffbg17/affaffbg20/affbg16/dbffffffffbffbffffeb",
  "g317/affffbbff7g38/ag158/"]

/-- Packed bitset 62 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask62 : Nat := sunMask% [
  "g18/6g17/bg49/eg15/bfbg147/7f7g183/efcg11/6eg10/5g27/efcg23/46fffff7g28/2fff7g11/7f7ff",
  "fbg23/bfbg21/af3g29/eg11/eg12/7g16/dffffffeg28/effffff6fffff7g26/7g17/7ff7g47/7fffff7g",
  "140/eg17/bfbg11/dg53/9g17/b3ffffebffffffff7f7g18/3ffffffffag23/afbffffff2fffff7ffbfbbg",
  "10/dfffffffffeg43/dg23/dg27/affbffffffffefefffffebffffffff3fb3g11/3ffffffffbfag21/efaf",
  "fffffbfffff7g14/efcg17/eeffffdg24/eg46/dg17/3bg11/bg11/bg10/7ffffffaffffbbg22/bbg16/bb",
  "g224/ag41/7g11/afag21/bfbg27/bfceffffeffffffeffffcfffffdfffbg23/afcg21/ag29/bfffffff7g",
  "11/bg89/dfffff7g17/5fffff7g11/7ffffff7g35/7fffff7g124/ceffffb7ff2ffeffffceg22/77g32/ef",
  "4g129/"]

/-- Packed bitset 63 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask63 : Nat := sunMask% [
  "g30/bfffffbg19/bg29/eg15/bfbg333/efcg11/eeg10/dg27/efcg30/7g28/7g17/77g26/bfbbg20/af3g",
  "12/7g155/7g20/eg26/7fffff7g152/bfdfffbfbg65/bg17/b3ffff7fffffffffbf7g27/ag23/affffffff",
  "2fffff7ffbfbg18/7g10/dg35/dg23/dg27/bffbg17/bffffffffbfb3g20/bfbg23/bffffffbfffff7g14/",
  "efcg95/dg17/3g23/7g23/bg23/bg17/bg225/ag53/afag21/bfbg17/bfffffffffbfcg17/cfffbfdg27/b",
  "g23/bg29/bfffffff7g186/7fffff7g124/dfffffbg11/9g59/5g129/"]

/-- Packed bitset 64 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask64 : Nat := sunMask% [
  "g438/eg11/7ffdg38/eg32/eg26/3g47/bg23/ag146/dg20/7g50/dg149/dg14/bg14/dg35/dg32/7g47/e",
  "g23/effffffffeg26/6ffdff7g29/7g14/dg23/dg26/affeff7g23/3g23/bg23/effefffffeg20/efffffe",
  "g104/eg320/ag41/7g11/ag23/bg29/bfffffbg47/bg23/bg29/bg335/7g197/"]

/-- Packed bitset 65 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask65 : Nat := sunMask% [
  "6fc46fffffff6fc46g15/902f2fd02f3f933f6f802ffff22f2f812ffff66f6fdf2fffffffaf826ffff22ff",
  "fc66f3f80ef6fd46f2fe02f2fc02f7fd57fffffffffd02f2fc02f3ff3ffffc8af2ff02f2fe02fffff6fffe",
  "f2fffffffafc06feffeffffe66fffcfag109/66eeef22aa2f22aa2g14/2ba2ff3aa6ff3bf7ff3aa2f63faa",
  "f22afaff6ff6g13/e2aa2f22fa2ff6eeef3aeabf6fc4ff69a72f6f85af7fd57ffffffff99f2f7184aff195",
  "3f61843f71f42f61842g20/5842f63f62ff5c6ff7f84af6ecf6f28af2f288f2f7fdf7ffffffffa9fffedcf",
  "6f399f3ff8cf2f6cff7fb99f3ffdff6f68cf6fffffffe8af2ffbffaffddf7f7ecfef6fc46f20a02f22802f",
  "7fdf7ffffffff0f06ffb802f35f13f60902f31f33f20f02ff0f4eg13/a8842f22f22ff4ce6ffffffff6c46",
  "ff1a06ff0806fffd57ffffffff19a6ff3c46ff1917ffffffff0f16ff2806ff0f46ff8cf6ffffffff2a27ff",
  "3f3fff4c66ffab2eg109/e7cc6g15/d57ffffffff0f86fafaaefb1917fe0c06fb0f0fffffffff0f56ff8cf",
  "efffffffa0806fb2fa6ff4c66ff880efe6d4ff76e4ffeeecffffd5g10/d4ffefccff7fdfff6fc4ff66f4ff",
  "66cfffffffff6fefffffffffe6c6ff66f6fff6c6ff7ec4ff76c46f64e46f64c46f7fdf7ffffffff4ff6f75",
  "d57fffffff76e66fecfcef74c66ff4f66f6ccf6fffffffe4c46f66f66ff4c66f7eefefefccef3fb13f2f84",
  "2f7fd57fffffffffd46f2f822fbf99bfff802fffffffff803ffff46f6fcf6fffffffaf8caf2ff26fffc66f",
  "3f80afe6c6ff64e6ffe6eg16/5d7ff65e6ff75d7ff64cfffeff6ff64c6fff4feff6eg11/6feff66fffff4c",
  "fff7cc6ff67c56fa0a02f2f802f7fd57ffffffff290af21812f31993f6c802f24f02fa888aff4f46f68cff",
  "fffffffb19f3f2ff22ff4d67fb882ff6ff4ff6fe46f6fc46f7fd57fffffffffd46f6ff46fffd57fefccef6",
  "ff46f7ff57ffff56f6fcf6fffffffefc46f6ff67fffcf6f7fc4eg109/66e76f26a72f37bf3f7ff77g19/37",
  "b73fe6e72f26f72f26f73g19/a6a72f26f72ffeffefffffff77c47f21a5ff21802f7fff7ffffffff398ff2",
  "181ff31933f61816f29f02f2ba22ff7f6g14/a988af23f2fff5d6ff3980afffffff22b22f6fa32f7ff77ff",
  "ffffff2b22ff3b33f33b33f66f66f22f32f22a22ff2f66g13/a2e22f22f22ff6f66fbaabaf66f56f64f02f",
  "64f46f7ff77ffffffffcf8af2df02f35f13f64f02f3ff17f2ff02ff6f66ffeff2fffffffa4f0ff26f22ff4",
  "f66f3cf0affeccffeefffff8f8fffffdg10/98fff988fff999ffe898ffe8f8fffd99fff9fdfff8cfffffff",
  "ffe888fffafafffccefff888ff77f77fa2b22f22e22ffff77ffffffff2b62f33b33f33b33f62a22f22f22f",
  "f3b33ff2f66f6fff2fffffffa2a22ffffffff6e66f3aa2afe6ff7fa0ff6fa0ff2fffff7ffffffff8ff2fa1",
  "ff2ff1ff3fe0ff2fa0ff2fa0fffff4ff6fefffafffffffa0ff3fa2ff2ffdffefb8ffaf"]

/-- Packed bitset 66 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask66 : Nat := sunMask% [
  "g330/eeffff7g41/7g36/bg11/affffefffff7fffffefffff7g197/6fffff6effff7g18/ag16/efffff7bg",
  "29/effff6bfffffeg23/2g17/3fffff7g17/3g29/6fffff3fffffefffffag112/e7g29/6g53/6g11/eg11/",
  "eg70/7g30/eg226/6effffeeg34/eg41/6g12/eg10/e6g10/7g12/eg16/efffff77g16/6g12/7ffff7ffff",
  "ffeg226/eeffff77ffff7g41/77g29/7g34/7fffff7g35/7g35/6g24/6ffffeg18/3fffff7g10/efffff73",
  "g29/eg11/efffffeffffeefffff6ffffe6g17/eg16/eg36/6ffffeg12/eg17/bg34/effffffbg35/bfffff",
  "efffffbfffff7fffffeffff72g17/2fffff7g16/7bg47/bg112/"]

/-- Packed bitset 67 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask67 : Nat := sunMask% [
  "g330/eg101/efffff7g11/7g197/6fffffeg83/7g233/e7g29/eg53/6g23/eg101/eg226/7eg40/eg41/7g",
  "12/eg10/e7g10/7g66/7g239/efffff7g118/7g71/7g125/eefffff6g40/eg36/7g131/7fffffeg208/"]

/-- Packed bitset 68 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask68 : Nat := sunMask% [
  "g330/eg47/7g53/efffff7fffffefffff7g197/6fffff6g47/7g269/e7g83/7g23/eg101/eg226/7effffe",
  "eg89/eg10/e7g47/7g29/7g239/effff77g46/77g167/6g29/7g16/77g52/eefffff6ffffeeg17/eg53/7g",
  "131/7fffffefffffeg40/7g161/"]

/-- Packed bitset 69 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask69 : Nat := sunMask% [
  "g330/eeg95/bffffeg17/7g197/7fffff7g83/7g48/bfffff7g17/3g29/7fffff7fffffeg118/e7g83/7g2",
  "3/eg70/7g30/eg226/6eg82/6g12/eg89/7g238/eeg83/7g112/eg132/7g77/7g131/7fffffeg23/ag23/b",
  "g47/bg112/"]

/-- Packed bitset 70 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask70 : Nat := sunMask% [
  "g330/eeg100/efffff7g11/7g197/7fffff7g83/7g48/7fffff7g47/6g17/eg112/e7g29/7g53/6g23/eg1",
  "01/eg226/7eg82/6g12/eg10/eg11/7g36/7g29/7g238/eeg196/eg132/7g77/7g131/7fffffeg23/7ffff",
  "f7g178/"]

/-- Packed bitset 71 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask71 : Nat := sunMask% [
  "ffe66fffffffffe66g15/b22ffff2g10/aabffff32g10/6ffffffag10/77fffffffffe76fffeeef6ff66f6",
  "ffa2fefcaefffddg10/d02fefe22fffffffffc8ffffff2g11/efffef2g10/37ffffeffffe76fffffag115/",
  "6eee6f7bbb3g14/aba2fffeefffffffffbaf3ffffbag11/6g15/bbbg14/eeabf6fefffebefafffc5af7fdd",
  "7ffffffff9df2ff3e7afffffff71d53ff9fdag27/dd7ff3f72g10/caf6effff6aafffe8ffff7fdg10/a9ff",
  "feg12/8cffffcg16/6fcg10/dbg10/ddffffecfff6ff66f6ff23fefb0ff7fdf7g10/37fffb22fffffff6f9",
  "03ffff37g10/4eg15/95fffff66fffff6ffffffff6e76ff7e76ff4e56fffdd7ffffffffddf6ff7e76g14/4",
  "f56g10/56fffcf6ffffffff7f77ff7f7fffccfeffeffeg110/7ff7g15/df7g11/7fefefeffffffff6cf7ff",
  "eg14/eg14/7dffff6ff6fffffffffcfeffef6ffffeg24/6ffffeeffffffff7ff6g20/7g14/7fffffffffee",
  "7fffefeg219/6f6ff76effff6eg16/ddfff77f7ffffffff76cg34/7fffff6ffffffeffffccefff7f76ff2a",
  "3ffff8f6fffdd7ffffffffa99eff3e3fffffffffc8f7ffff1g16/cg10/19f7ffff3fffed7fffcabg218/66",
  "e7ff66afaf77bf3f7fff7g26/7e7fff6f72g26/7b73ffff77ffeffeg20/bfbeg14/bf9ffeffbfffffffff9",
  "f9fff9f9ag26/9f9bffbfffffdfffffdfbaffffffff3b22fefbbaf7g12/bfaaff3b33ffffffff7f6fff3ff",
  "2g10/76g14/3f33ff3f22ffff76g14/7f63f77f4g15/dfcbffffb3ffffffff5ff3ffff1g18/3ffffffff5f",
  "1fffff23ffdf77ffdf8bffefefffffffffbf9g16/9cfffbabfffffffffa98fffeg18/cg10/b99fffafffff",
  "ecffffff9ff77f7ffe2fe6ff2e62fffff7ffffffffab66g13/62a63ffaffag10/e6f7fff3g21/e76ffeeee",
  "ffeffffffffeff8ffag14/8ffafffffeffffffff8ffbff8g29/9fffffaffaffdffeffcffaf"]

/-- Packed bitset 72 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask72 : Nat := sunMask% [
  "g108/7ff7ef7fff7ffffefffffdg11/46ffff77g17/2g17/6g16/efffff76g121/effeeg22/e2g17/bffff",
  "fbg46/effeg14/dff7ffdg15/3f7g12/bffbffag34/7eg10/eg110/6ff7ef6ffefffffcffffff7g10/77ff",
  "ff73g17/7g10/6g23/6efffff7g224/7g32/7g50/7g23/ef7g29/7g38/7g26/7fffeg221/6f7ff76fffff6",
  "g23/7f7g51/7g11/efefff7ffeff6g23/affeg50/7ff7ffffffffeg226/eeffff77ffff77g41/7ff7g26/7",
  "ff7ffff7g27/bg41/bffag32/bg25/76feg18/bfebffbf73g14/bff2g10/7g29/76g14/7f6ff77fcg17/cf",
  "fffff7g35/7g16/6g27/bg19/dfffbg53/bg16/77ffffeefeeff6feg15/effeg20/eg44/effffeg110/"]

/-- Packed bitset 73 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask73 : Nat := sunMask% [
  "g111/eeg10/eg17/dbg23/ag17/ag16/effffffefffffag122/bg17/afffffffefffffffffbffbfffffag4",
  "7/bf6g14/5ff7ffd7ffffffffbff2ff3g14/bff9ffag28/d7ff3f7eg10/dag109/6ff66fffffffeff6ffff",
  "ff7g10/7fffffeg18/7g10/4eg16/7fffff6efffff6g10/76g10/5g18/6ffff7g29/dg17/77ffff7g12/eg",
  "110/7ff7g17/7g11/7g35/eg14/7fffff6ffeg11/effef6g29/7fffffeg32/7g14/7fffffffffef7g225/6",
  "f6g27/dfffff7f7g45/7fffff6g11/cfffff7ff6ffbg14/7ffffffffaffeffbg47/7ff7ffffffffefffffe",
  "g238/7fff7g35/7g28/7fffff7g72/ag47/affffffffbffffeg18/bffbffbf7g15/bff2g10/7g21/bf7eff",
  "ff76g19/7ff6g15/dfdg59/6fffff77g115/77f7fffffffffefeffffff7g77/effeffeg109/"]

/-- Packed bitset 74 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask74 : Nat := sunMask% [
  "g333/eef7bfb3g16/b3g17/3ffffbg47/bbfffffffebffaffffdef7g12/bff3ff3g10/77ff3ffbffag32/3",
  "ff6g10/dg20/7g95/effbbfffffff7g14/bfffffbffffffff7ffdfffffbg12/eg16/dfffffe7fffff6g22/",
  "dg18/7ff7g17/eg14/6g14/7ff7ff7fffffeffeg149/7g14/7ff7ffeg29/7fffff7ff7g85/7g24/eg239/7",
  "g22/77g10/77g35/7fffff6g25/bffffff6g14/bfbfff3fbg17/bg27/7ff7ffffbfffefffffffbg224/eff",
  "fafffffff7g75/7g28/beg16/9fffffbg11/bfffff9bg28/dg17/bbffffffffbfaaffffbag14/bfbbg14/7",
  "fffff3ff2g32/3ff2fffff6g56/7ff7g47/7g122/bfeeff3ff2g14/bff7g14/3ff3ffaffag11/6g29/6g20",
  "/bffbg14/bffbg14/bffbffbg35/ag16/"]

/-- Packed bitset 75 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask75 : Nat := sunMask% [
  "g330/7eff6f7g21/7g73/eg17/7g39/eg32/7ffeg121/7fff7f7g15/7g11/7g23/7g35/7fffff7g17/6ff6",
  "g20/6ff7g17/6g14/6g14/7ff7ff7fffffeffeg116/7ff7g29/7g50/7g23/eg70/7g252/6fffffefffffeg",
  "23/7g53/7g17/7g20/7ffffffffaffeff3g47/7ff7ffffffffeg226/eeffff77ffff77g41/6ff6g26/7ff7",
  "fffff7ffeffeg65/bg47/bffffffff7ff2g20/bffag35/6g29/6g14/7ffbff7g38/bg23/7g17/7fffff7ff",
  "fffbg110/7fffffeffeff3g17/effeg20/affag11/eg29/eg17/effbg17/bffbg17/bg38/bffefffffefff",
  "ffbf"]

/-- Packed bitset 76 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask76 : Nat := sunMask% [
  "g330/77fe6f6ffbg17/b7g17/7ffffbffeaffeg20/6feff72fag14/6ffdffebffbffffdef7ffd7g11/3g13",
  "/7bfffffbffafeffcag25/63fe2g13/6eg10/2fffff7g12/bg28/bbg11/eg10/eg23/7fff7f3bff3ffffff",
  "f7fff7ffffffffbff7ffbg17/bff3ffbffbffbg20/7f3bff3g14/7fc6ffffb6ffff9fffffd7ffffffff3ff",
  "7ff3g17/3f97ffff9eff3fc6g14/7fe7ff7fbffffffeg116/7ff7g16/dfffffffff3fb7fbffbfffffffff7",
  "fd7ff3f9fffffffffbfdg14/e6fcffbafag15/6feg57/eg23/6g11/eg10/77fd7feffe6f6ffdef7g12/7g1",
  "6/77ff7ffffffffefefffffeef6eff6ffffffff7fd7feeffeffeffefffffffeffeffbffbff2g23/7ffbg23",
  "/afffffeff6g11/effeff6ffag14/e6feffefffffeg18/7ffff77g10/77g17/7fffffeg11/efeff66fffff",
  "eg19/a6fffff6fffff7ffffffffbfbfffbfbg12/7ffffb6ffafaeffffe6ffag14/7ffffaeffeg226/6ffff",
  "f6fffefffff3f7fff7g35/2fbg27/7f7fff7g16/cffafffffbffbag16/bffbffbg11/bfffff9bfaffaafff",
  "feg14/effdg18/bfffffff33ff2fffff2g14/7ff7g14/7ff7fffff2ffffffff7ff6g19/23ff2fffffeg14/",
  "7ff7g38/7ff7fffff7ffffdfff7ff7fffff7g10/dffffff7g127/bbfaaffffb2fffff7ffffffffbffbg14/",
  "3fb3ffafbag11/7g14/6fe7ffffffffeffefbfffbffefffff3ffefffff3g14/bff3ffbg14/3ff2ff2fffff",
  "fff7ff6g14/6fffff2ffffffffefffffbf"]

/-- Packed bitset 77 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask77 : Nat := sunMask% [
  "g330/77ff6g41/7g61/eg11/7g29/7g42/7ff6g127/7fffbg11/7g14/bg20/7g31/7bff7g23/6g11/7ffff",
  "ffff3fffff3g17/3g14/6g14/7ff7ff7ffffffffeg146/7g20/7g31/e7g119/eg232/eg24/7fffff7g10/7",
  "g41/66g47/bfffffbg59/eg232/6fffeg47/7g29/7fffff7g71/bg25/eg21/bg116/7g44/7g23/7g17/7g1",
  "31/eg20/bffbg17/bffbffbg41/efffffbffffffff7ffeg20/bffbg17/3ff3ff3g11/6g14/7fffffbfffff",
  "fffefffffbf"]

/-- Packed bitset 78 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask78 : Nat := sunMask% [
  "g438/effffffffdff7ffdg26/7g11/effcg56/bfffff7g41/bg23/eg41/7g104/9g47/9g29/bg206/eg353",
  "/efffffeg23/7g11/7g68/bg23/bfffffbg17/bfffffbg29/bg236/eg11/7g41/bg53/afffffbffbg17/bf",
  "fbffbg17/bffag23/eg194/dg161/afffffbg41/bg158/"]

/-- Packed bitset 79 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask79 : Nat := sunMask% [
  "g438/eg11/7g41/eg29/6g29/3g47/bg23/eg437/bg137/6fffff7g29/7g65/bfffff7g23/7g47/efffff6",
  "g23/efffffeg77/eg347/eg11/7g41/bg29/7g23/bfffffbg23/bg23/bg587/"]

/-- Packed bitset 80 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask80 : Nat := sunMask% [
  "g330/7fff7g79/7g17/efffffeg11/7g41/eg33/6g31/7g65/eg23/7fffff7fff3fffffff7fff7g65/7f7f",
  "ff3g17/6fffff6g11/7g41/eg23/7g11/eg119/7g47/7g31/eg135/7fffffeg41/7g41/eg127/eg41/7g41",
  "/eg341/6g15/7g71/7fffff7g77/ag41/bg161/7g23/7g17/7g137/bg35/bg53/bg11/eg23/bg17/3g47/e",
  "fffffbf"]

/-- Packed bitset 81 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask81 : Nat := sunMask% [
  "g330/66ff6g79/73g11/bffffefffff7g11/7g29/7g42/7ff6g121/7fff7f7fffbg11/7ffffffffbg56/7f",
  "7bff7fffff7ffffffff6ff6fffff6g11/7ffffffff3fffff7g29/aff6g14/6ff7ff7fffffeffeg115/e7ff",
  "7g26/3g20/7g14/2ff7g13/e6ff7ffbfffffeg11/eg83/6g11/efffffeg226/6eg40/7g23/6g12/effff6e",
  "g11/eg10/eg11/7g12/bg16/7g18/effff6g17/6ffffffefffffaffff7g71/7g143/66ffeg80/7ff7ffeff",
  "6g19/eg83/eg126/7ff7ff7ffbg41/3g23/7ffffffff7ffffffff7g122/7fffffeffeg20/3fffff7g14/bg",
  "47/effbffag109/"]

/-- Packed bitset 82 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask82 : Nat := sunMask% [
  "g330/eeg83/3g11/bffffefffff7g11/7g29/7g167/7fffff7g24/bg58/7bg47/bg53/eg11/eg118/e7g29",
  "/7g53/6g11/eg11/eg101/eg226/7eg40/7g23/6g17/6g12/eg10/eg83/7g233/eeg83/7g112/eg132/7g7",
  "7/7g131/7fffffeg23/3fffff7g65/bg112/"]

/-- Packed bitset 83 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask83 : Nat := sunMask% [
  "g330/66ff6g80/3g11/bffffeg17/7g29/7g45/6g121/7fff7f7g15/7ffffffffbg58/7bff7fffff7g17/6",
  "g20/3fffff7g32/6g14/6ff7ff7fffffeffeg116/7ff7g26/7g20/7g31/e6g23/eg95/eg232/6eg40/7g23",
  "/eg17/6eg11/eg35/bg65/eg226/eeg83/7ff7ffeff6g236/7ffbg41/3g23/7g17/7g122/7fffffeffeg20",
  "/bfffff7g62/effbffag109/"]

/-- Packed bitset 84 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask84 : Nat := sunMask% [
  "g330/76ff7g79/73g16/eg17/7g72/7ff7g121/7fffff7fffbg11/7ffffffffbg58/7bff7g80/bg149/7ff",
  "7g26/7g35/7ff7g38/eg95/eg232/6eg40/7g41/eeg113/eg226/66g89/eff7g236/7g68/7g17/7g128/eg",
  "29/7g68/bg109/"]

/-- Packed bitset 85 in the quad geo2r01pos y certificate. -/
noncomputable def certificateQuadGeo2R01PosYMask85 : Nat := sunMask% [
  "g330/66g82/77g11/bffffeg17/7g29/7g167/7fffff7g24/bg58/7bg232/e7g29/7g35/6g16/e6g11/eg1",
  "1/eg83/6g11/efffffeg226/7eg40/7g23/eg17/6eg11/eg10/eg60/eg22/6ffffffeg226/eeg83/7fffff",
  "eg233/7fffff7g77/7g131/7fffffeg23/bfffff7g65/bg112/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R01PosYMask0
private noncomputable def m2 : Nat := certificateQuadGeo2R01PosYMask1
private noncomputable def m3 : Nat := certificateQuadGeo2R01PosYMask2
private noncomputable def m4 : Nat := certificateQuadGeo2R01PosYMask3
private noncomputable def m5 : Nat := certificateQuadGeo2R01PosYMask4
private noncomputable def m6 : Nat := certificateQuadGeo2R01PosYMask5
private noncomputable def m7 : Nat := certificateQuadGeo2R01PosYMask6
private noncomputable def m8 : Nat := certificateQuadGeo2R01PosYMask7
private noncomputable def m9 : Nat := certificateQuadGeo2R01PosYMask8
private noncomputable def m10 : Nat := certificateQuadGeo2R01PosYMask9
private noncomputable def m11 : Nat := certificateQuadGeo2R01PosYMask10
private noncomputable def m12 : Nat := certificateQuadGeo2R01PosYMask11
private noncomputable def m13 : Nat := certificateQuadGeo2R01PosYMask12
private noncomputable def m14 : Nat := certificateQuadGeo2R01PosYMask13
private noncomputable def m15 : Nat := certificateQuadGeo2R01PosYMask14
private noncomputable def m16 : Nat := certificateQuadGeo2R01PosYMask15
private noncomputable def m17 : Nat := certificateQuadGeo2R01PosYMask16
private noncomputable def m18 : Nat := certificateQuadGeo2R01PosYMask17
private noncomputable def m19 : Nat := certificateQuadGeo2R01PosYMask18
private noncomputable def m20 : Nat := certificateQuadGeo2R01PosYMask19
private noncomputable def m21 : Nat := certificateQuadGeo2R01PosYMask20
private noncomputable def m22 : Nat := certificateQuadGeo2R01PosYMask21
private noncomputable def m22c0 : Nat := certificateQuadGeo2R01PosYMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R01PosYMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R01PosYMask24
private noncomputable def m25 : Nat := certificateQuadGeo2R01PosYMask25
private noncomputable def m26 : Nat := certificateQuadGeo2R01PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo2R01PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo2R01PosYMask28
private noncomputable def m29 : Nat := certificateQuadGeo2R01PosYMask29
private noncomputable def m30 : Nat := certificateQuadGeo2R01PosYMask30
private noncomputable def m31 : Nat := certificateQuadGeo2R01PosYMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R01PosYMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R01PosYMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R01PosYMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R01PosYMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R01PosYMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R01PosYMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R01PosYMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R01PosYMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R01PosYMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R01PosYMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R01PosYMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R01PosYMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R01PosYMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R01PosYMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R01PosYMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R01PosYMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R01PosYMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R01PosYMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R01PosYMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R01PosYMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R01PosYMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R01PosYMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R01PosYMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R01PosYMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R01PosYMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R01PosYMask57
private noncomputable def m57 : Nat := certificateQuadGeo2R01PosYMask58
private noncomputable def m58 : Nat := certificateQuadGeo2R01PosYMask59
private noncomputable def m59 : Nat := certificateQuadGeo2R01PosYMask60
private noncomputable def m60 : Nat := certificateQuadGeo2R01PosYMask61
private noncomputable def m61 : Nat := certificateQuadGeo2R01PosYMask62
private noncomputable def m62 : Nat := certificateQuadGeo2R01PosYMask63
private noncomputable def m63 : Nat := certificateQuadGeo2R01PosYMask64
private noncomputable def m64 : Nat := certificateQuadGeo2R01PosYMask65
private noncomputable def m65 : Nat := certificateQuadGeo2R01PosYMask66
private noncomputable def m66 : Nat := certificateQuadGeo2R01PosYMask67
private noncomputable def m67 : Nat := certificateQuadGeo2R01PosYMask68
private noncomputable def m68 : Nat := certificateQuadGeo2R01PosYMask69
private noncomputable def m69 : Nat := certificateQuadGeo2R01PosYMask70
private noncomputable def m70 : Nat := certificateQuadGeo2R01PosYMask71
private noncomputable def m71 : Nat := certificateQuadGeo2R01PosYMask72
private noncomputable def m72 : Nat := certificateQuadGeo2R01PosYMask73
private noncomputable def m73 : Nat := certificateQuadGeo2R01PosYMask74
private noncomputable def m74 : Nat := certificateQuadGeo2R01PosYMask75
private noncomputable def m75 : Nat := certificateQuadGeo2R01PosYMask76
private noncomputable def m76 : Nat := certificateQuadGeo2R01PosYMask77
private noncomputable def m77 : Nat := certificateQuadGeo2R01PosYMask78
private noncomputable def m78 : Nat := certificateQuadGeo2R01PosYMask79
private noncomputable def m79 : Nat := certificateQuadGeo2R01PosYMask80
private noncomputable def m80 : Nat := certificateQuadGeo2R01PosYMask81
private noncomputable def m81 : Nat := certificateQuadGeo2R01PosYMask82
private noncomputable def m82 : Nat := certificateQuadGeo2R01PosYMask83
private noncomputable def m83 : Nat := certificateQuadGeo2R01PosYMask84
private noncomputable def m84 : Nat := certificateQuadGeo2R01PosYMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [44107, 22281, 25008, 64937, 28375, 40405, 6844, 25029, 118223, 127367, 22494, 167135, 44182,
    64970, 27951, 127135, 120529, 59384, 59488, 120484, 6916, 59169, 89668, 167136, 167184,
    127417, 17341, 70716, 29148, 28040, 127336, 7010, 44196, 145441, 167170, 59148, 76849, 7113,
    67985, 189639, 25194, 193206, 78207, 167789, 68445, 28652, 91581, 40939, 44827, 164201, 81440,
    151106, 201943, 29405, 78588, 119811, 7423, 44514, 91549, 34269, 117562, 68086, 50894, 25226,
    59913, 61292, 70727, 8163, 65092, 201960, 34402, 38717, 141205, 100724, 8006, 201978, 149970,
    44882, 78910, 86204, 7240, 51414, 7172, 1185, 51000, 22983, 119803, 167759, 189151, 97865,
    66009, 1096, 1307, 45017, 167314, 81461, 44842, 68431, 31511, 7647, 66383, 45496, 32253,
    86284, 127789, 91954, 156722, 130167, 187699, 164486, 174455, 81610, 91450, 201988, 98951,
    155851, 189999, 9811, 25794, 61728, 127721, 17991, 60341, 1822, 149264, 51937, 202005, 179052,
    167374, 180127, 60393, 149873, 8714, 91936, 138312, 8822, 3707, 164442, 174310, 99460, 45419,
    45879, 168988, 105942, 86523, 178440, 154711, 3742, 102790, 81235, 202017, 130021, 150944,
    19319, 92415, 9457, 121969, 130294, 74300, 202036, 159025, 100531, 73643, 78867, 40794,
    202055, 185064, 121622, 82557, 3567, 163125, 60721, 169105, 164683, 135955, 79870, 9022, 1902,
    136853, 66766, 46515, 189585, 129459, 142147, 29800, 53620, 20082, 46156, 96541, 65482, 81824,
    134543, 117848, 152016, 101190, 136886, 96316, 80059, 26708, 92713, 178368, 108974, 46233,
    34849, 113409, 145670, 176746, 113877, 121041, 32333, 115786, 11637, 78507, 128881, 32342,
    43560, 129762, 122382, 81289, 138519, 146449, 46380, 47686, 77151, 134444, 125471, 61418,
    18514, 25772, 26009, 45768, 113382, 31701, 182374, 167762, 45445, 106624, 115474, 9376, 33778,
    106746, 70907, 9561, 93403, 159497, 41565, 82092, 40597, 145730, 157395, 93078, 26344, 46353,
    141131, 202077, 134979, 197634, 202094, 202108, 35923, 202114, 74688, 12487, 202128, 36044,
    202150, 4421, 202162, 171011, 202186, 136402, 202198, 109939, 181209, 88557, 135103, 185672,
    55470, 202208, 202224, 162455, 167475, 74835, 79209, 202246, 202256, 202280, 202296, 202318,
    86912, 202335, 169171, 139004, 86985, 202346, 167508, 13566, 13568, 62586, 100563, 182578,
    202366, 131156, 47901, 202383, 202396, 5108, 190932, 202400, 202419, 197056, 97001, 103862,
    155754, 21031, 110697, 143566, 167524, 197087, 197103, 143665, 163162, 202437, 202463, 202477,
    14287, 202492, 69953, 201448, 106946, 202506, 99978, 48559, 202514, 97721, 107482, 202540,
    48759, 161431, 151714, 202549, 202569, 177749, 113143, 202583, 202593, 150776, 194455, 37413,
    14956, 63092, 80588, 202618, 202635, 202646, 57335, 155135, 202662, 202686, 113820, 202695,
    126509, 166459, 177931, 202719, 148804, 95136, 202732, 166554, 49569, 105140, 154306, 140905,
    156539, 85967, 83705, 137313, 135653, 49693, 196567, 80628, 57914, 202748, 144921, 146222,
    178076, 148885, 89041, 137361, 15998, 135723, 133470, 178968, 202752, 202782, 202787, 97373,
    101561, 202815, 126546, 163074, 202819, 202837, 68560, 202851, 161893, 16240, 112003, 202869,
    202893, 16561, 202901, 187180, 149128, 202924, 202933, 162143, 156343, 202959, 38367, 172660,
    196793, 202970, 95781, 124795, 67936, 202982, 192205, 50253, 202999, 187284, 124822]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [16808, 26, 6802, 50275, 25000, 41974, 23969, 33549, 39789, 22324, 97486, 42308, 44134, 22393,
    29135, 163968, 167204, 44353, 24091, 17062, 44123, 260, 40286, 136246, 31888, 167161, 50626,
    31198, 163985, 159571, 65886, 25086, 91668, 203008, 124997, 65917, 91564, 120634, 89704,
    18410, 162914, 51167, 28703, 167249, 45104, 28618, 29645, 65194, 64166, 22535, 51343, 8445,
    65042, 28476, 70760, 98266, 18219, 24126, 64272, 84625, 29919, 40288, 23253, 96276, 42241,
    151743, 19885, 101220, 79066, 11995, 126912, 157363, 167348, 20413, 134846, 10661, 134048,
    101940, 45232, 91842, 164212, 60311, 119837, 86506, 87732, 164341, 66163, 164359, 200167,
    60483, 39904, 20248, 47089, 66954, 167384, 195548, 117900, 93341, 102562, 66593, 53331, 3549,
    136368, 4400, 109916, 167421, 169164, 163482, 177172, 167438, 67175, 203030, 165432, 152710,
    27249, 149493, 143210, 157119, 165752, 110971, 203053, 49831, 203069, 203079, 166905]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [59097, 40777, 40557, 22679, 67, 29380, 80741, 71244, 79612, 71046, 164132, 86347, 169044,
    64192, 121161, 151591, 9115, 137862, 200226, 69380, 140137, 167701]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22228, 167110, 40777, 17086, 40418, 149829, 22679, 7290, 40444, 67, 19590, 7849, 40557, 8255,
    39839, 29380, 164132, 68004, 91620, 169044, 151591, 60837, 45594, 147811, 69770, 165543,
    203090, 151089]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [17086, 65791, 60069, 71, 22679, 7849, 71244, 187397, 79612, 38597, 23185, 86347, 81745, 169044,
    121161, 151591, 137862, 45594, 20175, 101828, 10286, 54082, 200226, 169436, 71830, 152724,
    203114, 140137, 58633]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [59097, 65791, 40777, 71, 22679, 80741, 7379, 134116, 147582, 71244, 187397, 86347, 60069,
    203121, 64192, 198559, 64452, 200226, 69380, 152724, 203114, 75319, 140141, 84084, 167701]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [26, 187303, 41974, 23969, 29135, 22393, 71, 44123, 163968, 136246, 167204, 17062, 72637,
    149829, 137416, 31198, 260, 155305, 39839, 388, 24091, 50489, 17086, 165, 451, 38484, 25165,
    64016, 40991, 105820, 124862, 141680, 28413, 87638, 40444, 203146, 164161, 63990, 22535,
    44621, 28703, 7290, 89704, 51167, 24165, 50963, 18410, 29645, 65917, 40557, 64166, 95836,
    51343, 28618, 87668, 164154, 97501, 79612, 41332, 141757, 65042, 84474, 24198, 100996, 79718,
    86041, 91842, 164212, 7996, 84625, 7849, 72673, 40288, 121713, 60837, 35024, 109131, 18219,
    18900, 25382, 1318, 178344, 65194, 65388, 23253, 81745, 121759, 1469, 121161, 164406, 85690,
    136773, 164341, 119990, 151591, 168024, 179426, 175908, 176793, 9179, 122275, 70760, 69270,
    77078, 60503, 45594, 101220, 11276, 66963, 3316, 79066, 128810, 117900, 10286, 10299, 73663,
    203163, 20413, 151269, 137949, 26922, 203174, 53331, 203196, 66614, 3636, 165080, 23157,
    38597, 95895, 66028, 120887, 169044, 169416, 34952, 70848, 134481, 107235, 69433, 169067,
    120410, 113890, 38799, 34672, 91908, 41397, 42241, 167333, 39904, 9312, 173779, 165012, 11088,
    47488, 170522, 64250, 187453, 47550, 73896, 163406, 106416, 66954, 42503, 146572, 164803,
    52858, 168079, 141978, 54082, 11530, 53142, 74040, 121071, 203204, 66593, 71655, 3549, 29735,
    169436, 203226, 169345, 109916, 167421, 169164, 165309, 165319, 13036, 203239, 181365, 90447,
    122842, 149493, 128682, 146492, 48302, 110975, 203260, 128205, 123337, 203275, 203289, 203307,
    203322, 133476, 166669, 16043, 203053, 172404, 203333, 39586, 145064, 158291, 166777, 203344,
    203090, 50146, 151493, 151089]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [47, 16808, 39789, 50275, 42308, 22351, 44134, 40231, 59191, 67973, 162914, 163985, 159571,
    91668, 8255, 2682, 120792, 64272, 198197, 125623, 10661, 47699, 134048, 167161, 19590, 60311,
    68004, 168965, 86409, 81720, 164359, 19885, 3775, 41298, 3777, 167384, 134846, 163482, 69770,
    165543, 171303, 186175, 165752, 111985]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [59102, 47, 16808, 169383, 39789, 22375, 28553, 167690, 108754, 8255, 95981, 25566, 1237, 68004,
    100385, 66307, 64586, 142343, 169194, 172673, 89638, 105789]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [59102, 47, 44134, 169383, 22324, 22375, 16893, 173951, 70600, 7924, 59716, 136898, 141116,
    22679, 68329, 60741, 25528, 7206, 127156, 149242, 33727, 86409, 19016, 73424, 142339, 169188,
    177390, 203360, 203391, 178875, 203395, 89638]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [16808, 39789, 22324, 6802, 25000, 169383, 44353, 42308, 163985, 65791, 44134, 22784, 162914,
    203409, 40286, 97486, 189727, 159571, 22679, 25086, 120634, 64272, 10661, 134048, 167161,
    25528, 24126, 86347, 28468, 8349, 20175, 167384, 74322, 187397, 126912, 102562, 134846,
    130776, 163482, 167438, 13053, 148276, 27249, 200831, 165752, 203428, 107156, 165997, 203059,
    203079]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [25000, 23969, 22324, 44134, 71, 28892, 42308, 65791, 24091, 173943, 95836, 31469, 388, 137416,
    187326, 50417, 16893, 135856, 184565, 28413, 25086, 97501, 141680, 63990, 17086, 25575, 7024,
    50472, 50626, 87638, 24341, 22679, 29190, 72947, 87668, 24165, 173710, 25528, 189727, 18900,
    7886, 7924, 33727, 105820, 34119, 38597, 18410, 159073, 7290, 107598, 149242, 24198, 97525,
    7849, 44878, 29702, 7831, 64166, 137572, 41332, 170062, 31491, 68059, 122275, 64250, 24122,
    25382, 178344, 170270, 52418, 85690, 136773, 2798, 151591, 159784, 46632, 18596, 203446,
    46095, 45594, 61624, 35767, 70405, 141359, 127662, 190107, 203204, 86347, 86490, 87732, 71390,
    121784, 180472, 91925, 19016, 184891, 77054, 68477, 38799, 77078, 155236, 38672, 187423,
    179509, 172820, 113632, 26113, 102415, 187449, 136669, 163406, 189251, 20175, 96697, 79053,
    3316, 203465, 130052, 31378, 146999, 154783, 10286, 159600, 102562, 91312, 3636, 165080,
    141143, 141116, 23157, 50533, 70738, 18062, 81745, 184859, 203487, 86409, 179426, 169067,
    99409, 175586, 39904, 84848, 138393, 26103, 82208, 61635, 188849, 9448, 134729, 164933, 53688,
    187804, 193239, 203496, 82345, 81886, 106418, 146572, 23119, 99070, 9509, 187397, 126912,
    167356, 164649, 203174, 126982, 109550, 46338, 134851, 147842, 126931, 156451, 27078, 119426,
    203507, 179386, 142560, 169436, 203528, 147040, 109916, 169164, 130776, 165309, 88567, 203030,
    13036, 148276, 152710, 156396, 116391, 145890, 203536, 178677, 106135, 203563, 203574, 195958,
    27373, 93743, 186175, 42925, 193928, 107987, 200831, 165752, 129097, 107156, 203588, 62820,
    14634, 154865, 139477, 37384, 183198, 132192, 166222, 189381, 203603, 29095, 173469, 147256,
    15844, 203395, 57887, 83796, 189037, 124228, 133585, 203079, 203624, 187677, 50146, 114158,
    187264]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16808, 26, 41974, 29135, 40278, 192212, 97486, 22393, 149829, 260, 103, 163987, 136246, 17062,
    44123, 159571, 96197, 128624, 8349, 22535, 60069, 28703, 167161, 120634, 184788, 134048,
    45104, 28618, 64272, 91715, 1318, 23185, 28468, 7379, 65917, 65388, 23253, 119990, 71244,
    151743, 79066, 74322, 101828, 10299, 20413, 66593, 51343, 45232, 164212, 73112, 119837, 51167,
    40288, 120887, 121138, 1469, 164341, 164359, 141918, 66737, 64452, 9312, 170392, 167384,
    54082, 53331, 66614, 203643, 167421, 71830, 163482, 27249, 143210, 139338, 203658, 203679,
    145064, 203689, 151089]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 187303, 29135, 169383, 41974, 22393, 44123, 149829, 25105, 31198, 260, 136246, 163968, 165,
    44432, 40991, 38484, 22535, 34246, 203146, 70600, 141757, 25647, 40761, 167204, 28622, 129339,
    1318, 129362, 124862, 7739, 60741, 51343, 38885, 84474, 65917, 169416, 84665, 66737, 3057,
    113430, 66963, 79066, 141978, 203196, 50954, 45232, 66028, 127156, 44621, 51167, 121799,
    203706, 114460, 155337, 34672, 91908, 42241, 47550, 73896, 136898, 125687, 109131, 66954,
    10224, 66193, 39080, 20413, 137949, 66593, 66612, 127466, 142339, 71815, 12686, 145818,
    203714, 149493, 27383, 48302, 14357, 140116, 100134, 39586, 145064, 158291, 203059, 84056,
    159739, 151089]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 6854, 33551, 22393, 65808, 103, 25105, 97486, 44123, 192212, 260, 59468, 59260, 163968,
    22535, 172725, 50387, 28431, 40991, 136246, 165, 29579, 128737, 182966, 156367, 7307, 167153,
    60741, 19597, 621, 193071, 149427, 124862, 167836, 7739, 50954, 167251, 28622, 120714, 1151,
    28476, 137798, 38743, 155456, 71244, 79066, 203733, 134048, 77004, 72758, 86189, 45104,
    129339, 24148, 34189, 28026, 203746, 66737, 108550, 155337, 115243, 149337, 203774, 163761,
    9312, 52737, 152034, 113430, 10224, 151569, 99087, 138678, 178552, 71815, 12686, 71830,
    203714, 171308, 27249, 14357, 177765, 178875, 199838, 203778, 197385, 58633]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [26, 6854, 25048, 33549, 22393, 97486, 103, 41974, 192212, 163968, 38484, 44291, 101932, 242,
    67982, 29579, 136246, 50387, 96197, 65002, 172725, 28431, 165, 128737, 159571, 40278, 91715,
    50682, 39863, 77926, 193071, 666, 712, 44761, 137798, 71244, 101940, 64272, 7379, 147582,
    184788, 151743, 200226, 20413, 102957, 134048, 167161, 167836, 60741, 28071, 51343, 77004,
    50954, 167251, 28476, 119837, 65917, 65388, 120887, 23253, 164341, 164359, 194483, 66737,
    46489, 64452, 45999, 137862, 197453, 163761, 9312, 170392, 150056, 93237, 196881, 167388,
    101828, 151569, 127466, 12535, 167421, 163482, 13418, 171308, 27249, 153150, 203794, 139338,
    176345, 189181, 149756, 155083, 203778, 203811, 58182, 166907, 203833, 203854]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [16808, 59097, 26, 41974, 42308, 25000, 33549, 22324, 23969, 97486, 40286, 65791, 167161, 22784,
    71, 22535, 203121, 50626, 44134, 103, 25086, 29135, 7379, 22393, 136246, 91564, 72947, 203008,
    120634, 124997, 51167, 29645, 64166, 22679, 96197, 40288, 163987, 84625, 29919, 18410, 25528,
    41332, 70738, 60063, 178344, 86347, 86490, 69406, 60069, 136773, 71244, 137572, 184788,
    187397, 53257, 20413, 134846, 10661, 141116, 51343, 77004, 101940, 18219, 28618, 64272, 18011,
    65388, 23253, 170270, 164377, 192293, 164341, 147582, 198559, 164359, 203866, 70760, 201895,
    98266, 64452, 18596, 137862, 46095, 151743, 126912, 93341, 200226, 102562, 167348, 102957,
    62028, 203174, 53331, 127466, 134851, 147842, 126941, 32753, 203030, 203886, 203893, 148276,
    152710, 152724, 27249, 143210, 203114, 139338, 75319, 140137, 203079, 166907, 203905, 158325,
    187650, 84084, 50146, 203854, 114158]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [79447, 6802, 39789, 167204, 17062, 78180, 150991, 31198, 163968, 167681, 24091, 91668, 66601,
    108903, 203929, 175996, 54235, 185754, 176384, 167701]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [6802, 39789, 167204, 17062, 17086, 44123, 78180, 31469, 159075, 134116, 28892, 24091, 8445,
    91668, 163968, 189727, 38597, 87668, 151591, 60483, 203929, 203204, 66601, 110975, 16635]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [79447, 25048, 16893, 33953, 163968, 28892, 167681, 31469, 159075, 134116, 24091, 117652, 31910,
    38597, 18900, 87668, 8126, 24653, 8945, 187423, 112536, 151569, 185754, 203833, 167701,
    134027]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [79447, 6802, 50275, 39789, 25048, 31469, 203940, 167681, 150991, 23989, 134116, 44123, 8270,
    45232, 87668, 60006, 65042, 40609, 81741, 52143, 24653, 8945, 54235, 185754, 203833, 167701,
    134027]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [59102, 6846, 44123, 33551, 72637, 127365, 63787, 187326, 31198, 59260, 165, 173664, 22695,
    16893, 137416, 124862, 168364, 17341, 70628, 17086, 7739, 95895, 68086, 68431, 172801, 28622,
    70738, 86204, 129339, 141757, 17991, 61292, 44916, 91842, 59832, 127156, 81364, 7501, 134209,
    688, 34065, 179093, 40923, 511, 91584, 7680, 167797, 28652, 107925, 34189, 182966, 44623,
    203146, 126802, 50587, 203964, 22996, 7665, 151104, 90723, 86189, 84596, 45054, 18393, 86160,
    7886, 78681, 76932, 178392, 7943, 173710, 68059, 101631, 79612, 68834, 84615, 129362, 178344,
    7996, 51126, 134165, 194047, 51167, 179132, 127443, 66028, 28664, 187355, 59913, 44827, 18091,
    169406, 84501, 136058, 167857, 813, 34119, 44726, 60741, 7849, 87732, 9022, 117725, 176771,
    170251, 168436, 90921, 31686, 112477, 19016, 162343, 119887, 66307, 113830, 113338, 114460,
    151913, 45347, 2951, 122275, 73506, 45727, 99430, 203981, 71250, 168988, 164475, 42241,
    203985, 154641, 176665, 46095, 40678, 117807, 162330, 127770, 119990, 8712, 91925, 179426,
    121832, 98204, 129882, 51562, 113890, 204012, 24384, 151866, 66766, 155337, 167762, 195480,
    175586, 163719, 77078, 105938, 86521, 173745, 84680, 39904, 80895, 170474, 26601, 45594,
    61086, 118470, 73566, 106782, 53667, 152034, 136898, 81886, 34890, 2470, 68662, 61882, 173128,
    11961, 180013, 82026, 122047, 125801, 54155, 52360, 40597, 165080, 122230, 46338, 46353,
    141129, 146453, 142339, 135955, 204028, 120923, 1489, 102685, 180260, 204039, 42601, 45768,
    137898, 172820, 134512, 176841, 178428, 134716, 29820, 66863, 71486, 84907, 82208, 11038,
    52677, 79735, 92636, 73424, 89904, 106695, 157310, 96617, 26708, 179749, 134743, 187964,
    52737, 69321, 64250, 92746, 107313, 179985, 179762, 180136, 3480, 69357, 101846, 61858, 61947,
    10397, 52345, 204059, 11530, 64551, 26905, 136337, 60615, 53217, 24798, 93403, 69684, 53325,
    3549, 29735, 32342, 155429, 3636, 74156, 121686, 194275, 82612, 71710, 91370, 32393, 90747,
    84665, 9748, 32154, 138393, 189999, 99566, 46754, 33778, 54343, 87823, 84917, 86551, 32294,
    53680, 78987, 73842, 61122, 61149, 98335, 112510, 119562, 163406, 204074, 109151, 115431,
    20302, 130235, 130094, 11508, 65557, 93352, 53269, 78507, 32694, 145727, 122353, 82584, 61255,
    99087, 84794, 46816, 82406, 192609, 97690, 146934, 175962, 115663, 73679, 109550, 117956,
    204080, 178492, 180022, 204111, 204124, 204129, 204153, 204163, 204190, 197759, 185507,
    178516, 204207, 109668, 145753, 202108, 116045, 138657, 138678, 116086, 35966, 135030, 64660,
    28785, 180052, 204208, 178552, 36044, 27115, 28814, 204236, 4601, 204255, 88622, 169588,
    157687, 122531, 204270, 23624, 55319, 160588, 204275, 116240, 180578, 142954, 13036, 183865,
    122615, 55475, 204301, 36397, 152587, 157769, 86911, 13202, 36474, 143019, 152634, 204310,
    74894, 204328, 88800, 85802, 27224, 204341, 55604, 202335, 165585, 74938, 122796, 36663,
    204359, 69873, 204382, 128682, 110312, 148400, 177390, 204395, 80120, 100563, 204408, 165617,
    173242, 152897, 116529, 165638, 202383, 178705, 47918, 204430, 47992, 139214, 204440, 204462,
    204475, 204480, 153063, 204500, 197070, 204523, 93657, 131436, 159651, 204534, 21173, 204549,
    162502, 204561, 204585, 204599, 173798, 118124, 158961, 165824, 204616, 204634, 122980,
    128147, 204642, 165867, 204661, 168755, 94016, 204679, 204689, 204718, 204720, 204737, 24886,
    37241, 204754, 203428, 204773, 202494, 72621]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [104146, 204798, 177578, 123373, 204800, 194414, 173819, 123496, 56616, 204831, 99126, 204842,
    204862, 131845, 150655, 204864, 14634, 178823, 48759, 178839, 148511, 48779, 204889, 198154,
    204903, 56825, 178853, 113143, 204926, 94423, 204943, 156954, 204955, 153536, 178875, 178880,
    14940, 178910, 156511, 104543, 63092, 14966, 204960, 204989, 205002, 119329, 205015, 205025,
    99164, 197236, 192987, 33090, 106270, 205055, 205071, 205075, 205101, 106272, 205115, 29095,
    94939, 153957, 118201, 205120, 144757, 76058, 15548, 180435, 163276, 205139, 175453, 37851,
    106403, 205160, 139986, 205178, 205198, 154253, 87046, 205205, 154256, 205231, 146896, 64873,
    205238, 177953, 186846, 154332, 205261, 105187, 205275, 178021, 203322, 57887, 202748, 205293,
    205299, 205313, 205328, 149736, 148885, 205355, 180539, 137361, 15998, 202782, 76329, 166669,
    205371, 166800, 205378, 89313, 205397, 39693, 205408, 16504, 205436, 205445, 58633, 87309,
    205465, 205475, 124492, 158325, 23912, 16600, 76589, 127302, 90590, 205488, 205507, 205523,
    173924, 16654, 202945, 162183, 205548, 68592, 112267, 97453, 158385, 22114, 50146, 89638,
    159968, 158414, 134007]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [47, 44107, 40405, 22375, 22283, 23969, 71, 169383, 25025, 29135, 70600, 27951, 59169, 30923,
    44423, 76849, 64978, 59337, 188249, 28413, 167690, 38484, 59488, 68329, 149829, 95836, 59148,
    163985, 108754, 50417, 7010, 63990, 24091, 141680, 59716, 28553, 127135, 72730, 184239, 29190,
    42088, 129388, 79757, 175022, 44196, 167204, 19590, 8143, 79718, 81440, 84625, 50789, 50602,
    91771, 50963, 164201, 38636, 64283, 45157, 1318, 68004, 146666, 173967, 38597, 170062, 50722,
    7423, 22983, 38713, 50864, 164132, 7206, 149970, 78353, 142090, 45559, 53583, 109253, 11052,
    165012, 127466, 157395, 18205, 95981, 23157, 66281, 24330, 119683, 84474, 168965, 38745,
    169416, 108920, 151591, 91954, 121845, 174001, 46515, 39001, 45908, 70760, 100996, 81610,
    203448, 61056, 156620, 92355, 9837, 61547, 178440, 167991, 102741, 176725, 29824, 80059,
    32539, 147778, 178368, 64586, 39952, 4051, 66612, 18900, 1788, 77124, 149264, 8686, 1469,
    108870, 179052, 167374, 180472, 85690, 169067, 147886, 38799, 170234, 45445, 66383, 45988,
    38841, 145565, 127611, 174258, 173779, 26113, 77271, 205555, 117870, 102790, 47488, 89933,
    102836, 70405, 82345, 159497, 10685, 119947, 205570, 205593, 181048, 205609, 157538, 109738,
    177052, 179386, 150184, 177349, 169171, 149493, 171373, 178677, 205622, 5108, 5164, 55899,
    178782, 177552, 166057, 178784, 178806, 72142, 205645, 56945, 5920, 111366, 205657, 15626,
    68946, 202719, 15644, 154306, 205678, 203307, 205689, 205702, 199838, 137313, 133304, 156238,
    178968, 140116, 205721, 172660, 124795, 151493]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [26, 6849, 187303, 44182, 50275, 118223, 167184, 25008, 163968, 167136, 22393, 34269, 59384,
    25165, 451, 72673, 164161, 25105, 22494, 77949, 51343, 8255, 59770, 145443, 64016, 25566,
    50894, 130167, 109270, 178463, 136628, 10121, 97959, 26985, 48586, 172673]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [72364, 179081, 22478, 50381, 77949, 417, 64000, 172722, 167835, 64016, 29580, 25105, 67985,
    59191, 118223, 137402, 17062, 51343, 168928, 127106, 451, 44878, 40761, 163968, 167136,
    135881, 71019, 17830, 51414, 52627, 173951, 25911, 44639, 179218, 141266, 170160, 8255,
    130167, 159005, 23438, 98778, 25165, 95883, 34582, 25566, 112336, 7240, 180100, 102203,
    155463, 121784, 175908, 156792, 19253, 175943, 138424, 130007, 138455, 12428, 205734, 113996,
    179403, 165693, 205749, 119098, 205774, 205787, 75437, 48586, 154859, 177631, 56805, 203393]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [72364, 89668, 50381, 163968, 135881, 25105, 64016, 60226, 167136, 193025, 28040, 44878, 34090,
    25348, 127104, 40761, 7024, 17288, 173951, 71019, 51414, 170160, 52627, 34582, 44639, 180100,
    121784, 175943, 2637, 95883, 66009, 136266, 17785, 112336, 164212, 120714, 129276, 59770,
    203746, 149296, 162292, 42475, 150552, 168945, 19253, 96471, 134554, 118517, 65593, 18864,
    26985, 205796, 205817, 205836, 12428, 140608, 205848, 119098, 72000, 205787, 75437, 154859,
    205859, 205880, 205900, 205911, 205935, 203393, 205936, 205966]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [72364, 187303, 64937, 25008, 44182, 89668, 163968, 22393, 50383, 167136, 167184, 118223, 22494,
    17062, 40761, 193025, 22679, 145441, 127104, 67985, 28040, 51343, 51414, 25105, 25528, 41332,
    7924, 59770, 10121, 66009, 7240, 44639, 51937, 175908, 130167, 120410, 156792, 45419, 179245,
    142147, 20082, 3057, 35767, 26985, 139004, 119098, 203391, 148476, 56805, 205975, 205992,
    205900, 156539, 205935, 203395]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [47, 30866, 59109, 179081, 22375, 29135, 169383, 70600, 188253, 417, 30923, 64000, 59169, 44461,
    172722, 50381, 141093, 149829, 64016, 44423, 95836, 64978, 59191, 163985, 68329, 40761, 29580,
    50417, 81319, 22478, 17315, 17288, 31202, 31269, 7010, 28413, 25105, 168882, 33614, 173951,
    135881, 95940, 59337, 167204, 40488, 60226, 108754, 28553, 150461, 38713, 95981, 79718, 2680,
    45157, 71019, 106531, 112835, 42088, 33672, 50789, 44639, 179108, 141688, 99005, 91504, 65318,
    64283, 146666, 44878, 28569, 7474, 91532, 180100, 129388, 63887, 1788, 70333, 72730, 18138,
    170127, 79757, 95883, 18205, 23157, 167249, 86068, 18334, 120714, 179218, 51311, 102197,
    59872, 141274, 40333, 50963, 59633, 66281, 38636, 164132, 1318, 164212, 65180, 18368, 33767,
    84466, 34239, 158486, 9700, 32404, 70760, 121332, 134679, 170369, 92355, 147778, 52773,
    100203, 26985, 170062, 25382, 7801, 34582, 50863, 112336, 59651, 78353, 45368, 113614, 98249,
    150556, 26025, 52155, 100996, 81610, 61049, 84848, 183542, 89790, 61056, 174258, 156620,
    179245, 9837, 175943, 11017, 11052, 165012, 134554, 80965, 26185, 80043, 174574, 194246,
    154720, 66242, 35087, 43737, 142206, 71589, 4051, 86125, 65593, 157395, 35741, 130149, 206005,
    38597, 1027, 136266, 17785, 899, 981, 115176, 1137, 129276, 168965, 38745, 19652, 125447,
    117790, 78407, 119213, 180127, 91954, 146837, 140348, 26447, 121241, 53491, 174001, 52051,
    206031, 66775, 120968, 136085, 42475, 168945, 66383, 39023, 45988, 38841, 19253, 96471, 66420,
    9894, 176853, 167991, 138424, 77271, 102778, 117870, 178463, 183276, 47488, 89933, 80059,
    102836, 154761, 118517, 107816, 172988, 135927, 3924, 42767, 11424, 165048, 145737, 2637,
    102975, 44067, 109195, 119947, 205570, 109626, 170828, 181048, 205609, 205796, 12428, 163804,
    136976, 206045, 180234, 206057, 178677, 206071, 119098, 206091, 55899, 205774, 37012, 206096,
    206113, 110945, 206132, 178782, 177552, 205787, 178784, 75437, 206158, 131865, 154859, 37379,
    117178, 111366, 179896, 111389, 113784, 206171, 57703, 177969, 205911, 205689, 133304, 203393,
    205936, 178968, 140116, 21846, 168296, 206176, 178172, 206204, 206214, 206229, 40741, 206249,
    179021, 205721, 84125, 50195, 206264]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [44107, 63828, 72364, 22283, 71, 23969, 38484, 25025, 167690, 28891, 59488, 76849, 68818,
    167835, 127104, 63990, 16907, 127135, 77949, 19590, 29190, 25523, 25911, 175022, 8255, 50722,
    81440, 84625, 179137, 44800, 98778, 130007, 18900, 8445, 167314, 7423, 96018, 80722, 91771,
    33727, 137958, 155463, 77155, 142090, 159005, 23438, 178440, 82345, 126931, 109738, 179281,
    5164, 48586, 177631, 172660, 124795]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [63828, 22228, 22283, 65808, 22298, 167835, 63990, 68818, 59488, 77949, 17100, 137402, 167733,
    16905, 8255, 17050, 19590, 50602, 69131, 33640, 51113, 91648, 25911, 86002, 113374, 175567,
    137482, 126884, 193025, 63859, 80694, 72760, 118265, 44946, 50722, 98129, 179137, 44531,
    180206, 91771, 175056, 19926, 154695, 157455, 136735, 60257, 25566, 45184, 25448, 81440,
    40909, 96018, 80722, 180168, 25606, 137958, 155463, 206283, 179473, 38967, 179161, 159005,
    23438, 29795, 178440, 130007, 136628, 53773, 154749, 172993, 53106, 135943, 190230, 78438,
    179281, 137058, 177516, 206296, 131511, 122940, 99993, 48586, 177631, 117133, 206308, 206321,
    145098]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [16815, 44107, 22228, 63828, 65808, 59279, 68818, 22298, 16907, 184561, 8255, 137402, 175022,
    87668, 180206, 63859, 80694, 134424, 118265, 51113, 25911, 28183, 113374, 19926, 154695,
    78372, 64603, 22312, 72760, 24503, 17568, 180168, 60139, 203746, 77155, 1617, 170273, 179161,
    175567, 159005, 29795, 64473, 190230, 115677, 206348, 78438, 206359, 161330, 48586, 177631,
    180183, 206372, 27759]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [44107, 63828, 72364, 22283, 71, 65808, 68818, 59279, 59488, 127104, 63990, 184561, 16907,
    29190, 120486, 19590, 87668, 175022, 24095, 25911, 180168, 193025, 118265, 24503, 167314,
    51113, 50722, 179137, 50650, 91771, 33727, 72760, 18900, 17568, 98129, 81440, 164043, 44531,
    7423, 137958, 203746, 77155, 206283, 134481, 145565, 97941, 159005, 61547, 19926, 178440,
    12050, 126931, 78438, 109738, 180183, 206399, 137313, 133404, 172660]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [16815, 63828, 22375, 59109, 179081, 29135, 68782, 169383, 188253, 158460, 59468, 30923, 63969,
    40761, 98113, 127135, 44461, 22312, 65808, 31202, 22438, 50381, 150461, 141093, 135881,
    193025, 31269, 33640, 25105, 91504, 184561, 59279, 50417, 7024, 169974, 124996, 24095, 38713,
    50929, 28722, 33672, 28569, 24503, 2680, 120714, 105832, 95981, 65318, 159073, 129288, 71019,
    7290, 44625, 198287, 118294, 59633, 70333, 81433, 7474, 201862, 95915, 18138, 45157, 87668,
    18368, 33767, 91532, 184439, 99005, 170127, 175022, 141811, 112336, 125049, 151792, 206413,
    59872, 60139, 29219, 51113, 50723, 98129, 65180, 124963, 198265, 64149, 81610, 45559, 38597,
    72760, 50954, 1027, 17568, 44946, 136266, 64283, 50863, 91833, 981, 180168, 97929, 77190,
    9700, 206031, 150556, 46561, 46598, 121332, 84848, 19926, 66420, 64472, 147972, 157362, 23136,
    65289, 77415, 78372, 4051, 64603, 18900, 34582, 136735, 17785, 115176, 1137, 79912, 10882,
    206429, 206446, 2049, 188813, 121241, 2965, 53491, 92076, 66773, 127206, 106045, 138058,
    23349, 101004, 38841, 182261, 61049, 77100, 99260, 206458, 147597, 170369, 206477, 192389,
    61767, 52312, 35087, 90996, 85046, 43737, 142206, 71589, 10402, 187405, 11598, 99495, 194795,
    30216, 170700, 34917, 107612, 73444, 114226, 23569, 203206, 107087, 145737, 115677, 35741,
    130149, 141205, 89880, 206491, 176641, 18968, 40026, 169416, 137972, 203746, 206283, 180464,
    140348, 26447, 156792, 60921, 155814, 150543, 38799, 136081, 42475, 96157, 206506, 39023,
    189978, 203774, 150367, 46806, 173056, 175943, 102741, 20090, 32500, 183333, 26245, 82012,
    107816, 134785, 172988, 3495, 11469, 9537, 11974, 52332, 53106, 167356, 109461, 9561, 203735,
    10564, 12050, 190230, 41602, 102975, 10807, 93068, 206005, 130242, 96394, 119947, 71372,
    206348, 206514, 103130, 85147, 12284, 78438, 205796, 205817, 206359, 12997, 203030, 206532,
    138863, 65645, 206552, 181330, 114726, 206569, 36508, 152644, 168148, 206582, 37012, 206602,
    110857, 206613, 37148, 116901, 153331, 169812, 206630, 178782, 205787, 178784, 178806, 206646,
    205880, 206372, 188165, 6317, 206663, 206676, 206692, 206711, 206724, 94862, 206736, 206756,
    189413, 161698, 206399, 197281, 148790, 33240, 205900, 206783, 67771, 206787, 145098, 206808,
    206214, 206229, 40741, 203079, 206820, 200003, 206836, 206852, 162091, 147394, 205721, 180148,
    84149, 133996, 198540, 76820]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [44107, 79440, 22283, 40405, 71, 58, 22478, 78199, 95940, 120484, 59191, 59169, 158466, 44423,
    68818, 127104, 25086, 40333, 59337, 64086, 33614, 18205, 79718, 167249, 66283, 59148, 1318,
    7864, 28413, 7010, 40991, 23157, 1788, 146666, 51311, 206867, 90133, 206895, 157395, 167204,
    66009, 50963, 167314, 18334, 1132, 50789, 24196, 137958, 167374, 91954, 146837, 134481,
    168945, 70760, 125146, 19249, 107833, 11637, 205609, 206906, 157755, 165471, 36456, 206913,
    94376, 206931, 206944, 206966, 206990]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [44107, 22228, 149829, 64000, 78199, 68818, 22298, 135851, 59191, 44423, 22535, 16907, 63887,
    95940, 137402, 22478, 40991, 33614, 51022, 80694, 25086, 63859, 59337, 66283, 126884, 59148,
    18205, 7864, 28413, 23157, 31336, 79718, 7801, 162928, 134117, 134424, 175276, 146666, 156705,
    164115, 28183, 113374, 29795, 35162, 206895, 95836, 167204, 120841, 40333, 50963, 18334, 1132,
    29524, 164132, 69061, 59651, 50789, 80831, 23252, 8686, 180127, 194478, 180558, 91954, 26452,
    32091, 34963, 146816, 32404, 113614, 120968, 26025, 168945, 64453, 134675, 19253, 201988,
    92566, 179875, 138424, 107833, 53212, 170625, 90133, 112563, 44056, 205609, 206906, 157755,
    112595, 206158, 206998, 139493]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [197480, 42308, 16836, 40405, 22228, 58, 78199, 135851, 42010, 137402, 59191, 63887, 120484,
    295, 44262, 22298, 6988, 444, 149829, 70579, 95940, 19597, 137707, 17912, 126884, 22478,
    17889, 134117, 44196, 23157, 40333, 66283, 197492, 174253, 113041, 30945, 8071, 18205, 23194,
    60006, 180206, 193436, 194727, 207020, 60170, 107200, 73522, 97829, 134424, 77000, 120841,
    108812, 25399, 29524, 24333, 90718, 69061, 23252, 184842, 86305, 194478, 113374, 127559,
    26452, 34963, 146816, 106667, 64453, 134675, 137887, 89776, 45520, 102512, 29795, 93175,
    185307, 165002, 82426, 190285, 102932, 115786, 112563, 205609, 205837, 55490, 96960, 197142,
    94079, 206998, 201459, 57284, 168652, 128560]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [44107, 197480, 42308, 44134, 40405, 71, 58, 59169, 65791, 120484, 134117, 22298, 17912, 25086,
    23157, 28413, 19597, 28892, 137707, 64086, 22887, 51062, 7801, 18205, 31336, 60257, 23194,
    60006, 193071, 113041, 193436, 134679, 198357, 40794, 64260, 66009, 164201, 29524, 81461,
    120811, 38743, 107200, 8571, 26025, 203446, 73361, 93175, 19939, 61635, 100888, 115786,
    119065, 112563, 207025, 96960, 112595, 94079, 207042, 139493, 94376, 206931, 206944, 206966,
    154280, 58644, 162053]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [44107, 72364, 42308, 22375, 23969, 22283, 71, 40405, 25025, 28892, 193025, 30923, 65791, 25086,
    59169, 65808, 28413, 25105, 70600, 22535, 188253, 40991, 70716, 89668, 50417, 167135, 184565,
    24051, 59210, 59148, 63812, 120484, 95836, 40761, 24091, 28040, 141680, 159073, 127135,
    127104, 87668, 50650, 38713, 207064, 42088, 69175, 173951, 44639, 175022, 34402, 44196, 1788,
    120714, 180100, 118254, 25348, 128782, 7010, 63990, 23157, 51000, 44531, 207087, 44878, 29702,
    41332, 170062, 112336, 29190, 120559, 7290, 7024, 38597, 66009, 44946, 50864, 207088, 45496,
    45559, 72758, 167314, 7172, 164193, 17785, 77124, 38743, 121784, 203746, 79912, 175049,
    138414, 59633, 167251, 31511, 1151, 89681, 33727, 40026, 203487, 170270, 167374, 180472,
    108027, 91936, 32195, 2102, 169067, 156792, 99460, 84848, 203446, 84870, 88055, 179360, 26113,
    9360, 207106, 175943, 20090, 11088, 102790, 130021, 70405, 141359, 159600, 194795, 115769,
    74040, 127719, 100888, 121622, 203204, 157395, 206005, 18900, 50954, 81461, 141205, 89882,
    8686, 119368, 179052, 91954, 194483, 176793, 3707, 46515, 47290, 125146, 9811, 61551, 192389,
    102512, 102741, 32500, 9448, 117848, 80059, 203496, 202017, 189251, 102913, 187405, 167356,
    34917, 11637, 71655, 38689, 195597, 185271, 18864, 88332, 205593, 182481, 205609, 205796,
    205817, 182953, 205836, 12388, 202094, 65630, 109738, 203507, 138813, 206532, 157747, 114726,
    74835, 207124, 202296, 140608, 77666, 205848, 203536, 178677, 205620, 5108, 190932, 119098,
    206615, 169812, 14357, 207145, 161204, 178806, 206913, 202549, 132002, 206736, 189413, 207157,
    105111, 148790, 189445, 173469, 205975, 67724, 147256, 205900, 207178, 85967, 137313, 203393,
    133404, 205966, 58557, 203079, 207193, 133866, 58783, 106375, 162143, 206990, 172660, 64902,
    135827, 198522, 31174]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [79440, 169383, 64937, 25008, 44134, 22324, 163968, 29135, 44182, 118223, 149829, 27951, 167136,
    44882, 176244, 76849, 50963, 22494, 68329, 158466, 78207, 18205, 34246, 22679, 167204, 1318,
    50894, 173967, 8143, 22983, 59770, 67985, 79718, 38885, 70727, 51414, 91771, 7924, 24198,
    81610, 35767, 25528, 1185, 7647, 45232, 86347, 81440, 84625, 149970, 149242, 51937, 169416,
    136773, 45908, 91908, 125339, 174258, 156620, 115474, 74200, 164734, 109253, 188849, 136886,
    147778, 170514, 178368, 47550, 202055, 65289, 31101, 138606, 203196, 66612, 127466, 169105,
    119426, 167475, 13476, 139004, 171373, 153978, 15644, 199838, 159739]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [16815, 79440, 169383, 63828, 44182, 176244, 31269, 29135, 50381, 28553, 59279, 34246, 158466,
    44423, 59488, 78207, 91771, 58, 97929, 167204, 18205, 22983, 64149, 24198, 52627, 79718,
    141811, 34582, 115176, 81440, 124963, 194727, 40557, 81610, 95981, 50963, 66283, 2680, 136266,
    50722, 119683, 1318, 206413, 169416, 162292, 45908, 39023, 206458, 207205, 66420, 164734,
    129983, 147972, 11598, 109476, 65289, 77415, 31101, 4051, 66612, 26985, 205570, 207216,
    206906, 36456, 152615, 88832, 30304, 177349, 205859, 205880, 153978, 63612, 172529, 76822]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [16815, 25008, 64937, 169383, 44134, 68782, 25374, 29135, 31269, 102061, 22679, 59279, 22312,
    58, 70575, 50381, 59468, 50929, 176244, 193071, 135881, 60006, 207236, 97929, 64260, 141811,
    124963, 64149, 81610, 198357, 66420, 147972, 109461, 40794, 2637, 25528, 19597, 28026, 78407,
    184891, 138546, 127611, 45520, 188571, 129983, 203735, 114222, 23136, 65289, 107087, 29756,
    93068, 13016, 207257, 36677, 114751, 116901, 207264, 205880, 206372, 94862, 207286, 89006,
    207304, 162053, 76820]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [26, 16815, 25008, 25000, 22324, 44134, 31469, 59279, 7113, 78207, 44182, 59468, 70575, 58,
    102061, 68445, 50387, 22679, 22782, 193071, 24198, 64260, 38885, 60006, 64047, 100531, 202055,
    147842, 96949, 25528, 1185, 65855, 7647, 19597, 28026, 149296, 136773, 1547, 149337, 138546,
    101086, 40794, 149074, 207324]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [16815, 6846, 58, 33551, 70575, 22298, 167135, 120484, 33980, 193025, 44196, 17069, 22438,
    59148, 135881, 127135, 188253, 59468, 31269, 59279, 118294, 28071, 50954, 68431, 31491, 86189,
    28622, 192256, 17785, 19597, 981, 91715, 60006, 120714, 129260, 141205, 44625, 125072, 50764,
    87605, 78602, 44494, 112833, 197492, 72704, 200663, 638, 207339, 112948, 22524, 50929, 187716,
    68445, 7290, 124963, 207357, 64149, 50864, 159073, 87426, 84501, 86204, 1151, 60328, 89681,
    51062, 38645, 196905, 193071, 28026, 118254, 41064, 51055, 42237, 29219, 141811, 51117,
    164201, 90710, 141266, 197533, 175022, 145460, 8071, 8126, 25549, 167226, 17912, 40473, 890,
    189151, 60170, 84596, 44684, 146795, 187760, 72758, 791, 18900, 51000, 79616, 184842, 207360,
    78407, 1902, 180472, 149296, 91879, 207388, 32195, 188813, 60921, 92076, 155814, 96270, 1714,
    150552, 106667, 106045, 26034, 106679, 46598, 138546, 34995, 2334, 52143, 195506, 101004,
    81589, 167333, 189978, 84680, 70887, 89880, 38743, 114339, 43598, 77953, 90921, 193072, 66696,
    190027, 1547, 26447, 156779, 1617, 155382, 194483, 187699, 176793, 156792, 174003, 99460,
    138345, 92099, 8571, 142139, 96157, 207405, 127611, 155851, 101086, 96471, 51881, 73387,
    46103, 28967, 138414, 87819, 175612, 54360, 192585, 20155, 136131, 149427, 87935, 19407,
    99655, 35087, 113471, 11474, 11530, 122072, 9561, 78372, 136372, 2640, 127000, 2659, 138519,
    185417, 130242, 192293, 120923, 79912, 1929, 146690, 109228, 203446, 198357, 137898, 45520,
    206477, 179875, 179360, 102512, 93175, 29820, 19939, 46793, 198233, 52620, 20090, 9448,
    207418, 34849, 147807, 113430, 86561, 115579, 23115, 29864, 168077, 10224, 197988, 145670,
    120104, 9509, 127901, 196973, 134785, 195560, 69357, 54015, 88129, 82426, 32655, 26878, 10436,
    42390, 100317, 54155, 18694, 130096, 23542, 30216, 115786, 30229, 65583, 10576, 10636, 69238,
    71335, 29756, 163124, 32751, 86805, 175346, 35741, 130151, 47253, 71368, 85883, 84794, 170270,
    121784, 71131, 52437, 81624, 61551, 99566, 92390, 142298, 142175, 19315, 19340, 35491, 96811,
    92863, 99070, 154783, 207435, 3427, 109151, 90996, 85046, 82030, 11974, 72547, 11489, 71319,
    41530, 54165, 24740, 115769, 40794, 10564, 71655, 134846, 122160, 19542, 86121, 108222, 90747,
    88055, 173056, 136791, 102747, 3521, 194795, 35198, 93022, 102975, 182481, 207450, 207025,
    77500, 207460, 82704, 207475, 54793, 109826, 203226, 207500, 207516, 207522, 12686, 207549,
    207563, 195732, 55103, 130720, 198602, 207578, 157652, 207585, 207600, 159881, 207631, 185676,
    36184, 204255, 207643, 122531, 204270, 23624, 136145, 160604, 207652, 90327, 160609, 160653,
    165391, 195840, 207671, 13016, 206532, 207693, 126109, 207698, 207720, 87516, 203714, 55535,
    193157, 207730, 207745, 86911, 36508, 141223, 55561, 64697, 148276, 207773, 152726, 202304,
    20819, 148368, 120188, 28817, 103674, 149489, 148399, 4995, 83559, 143190, 207782, 207803,
    96960, 71987, 173258, 178677, 103789, 207808, 114751, 103862, 207839, 93766, 163147, 207854,
    56103, 207857, 110734, 21093, 153150, 56141, 197087, 197089, 160977, 197114, 207882, 207900,
    207905, 56219, 158798, 207931, 207951, 143780, 197142, 173798, 5446, 180075, 207958, 5498,
    207976, 157166, 197156, 14232, 207986, 208014, 208030, 68742, 116938, 208042, 113089, 208060,
    161204, 97064, 208065, 75434, 194412, 208082, 156925, 56605, 37355, 198402, 131796, 113266,
    206153, 156039]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [203588, 62820, 208103, 101373, 178823, 208120, 206998, 208128, 205859, 139493, 132002, 208153,
    202571, 186433, 151056, 186458, 206372, 188610, 113281, 6089, 208175, 208186, 208201, 208223,
    123679, 123709, 117288, 208234, 178943, 208245, 208257, 156070, 151666, 119138, 43257, 192955,
    208281, 186496, 197216, 208302, 94800, 186583, 161632, 6463, 208310, 208320, 208337, 208367,
    33900, 208372, 208399, 75960, 208405, 208419, 65703, 206944, 206399, 111619, 208433, 139804,
    196411, 15529, 208462, 139865, 193194, 175455, 95063, 139986, 148790, 189445, 83631, 33240,
    205198, 208466, 95169, 154237, 205231, 64873, 15686, 198611, 208493, 95276, 135736, 105381,
    166706, 166741, 208510, 95383, 124256, 124279, 67802, 76397, 198181, 197385, 208513, 76463,
    146247, 68560, 23877, 68591, 208541, 208545, 101589, 208560, 208589, 208606, 178983, 197421,
    208610, 208639, 206808, 179422, 140150, 201544, 58605, 133739, 16546, 76556, 206844, 162091,
    208647, 133866, 76619, 58739, 90590, 154490, 149128, 208665, 38367, 208676, 67897, 91483,
    84177, 208703, 208710, 30816, 76806, 38459, 140237, 187264, 16789, 208734, 124811, 105785,
    196863, 151089, 208746]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [26, 33533, 40405, 63830, 25008, 25002, 44134, 42308, 22320, 28413, 173664, 42010, 65791, 25086,
    16960, 25105, 28892, 65808, 31225, 31910, 168364, 17198, 31469, 86133, 7024, 187326, 164004,
    64962, 17003, 16893, 22357, 127365, 102061, 22312, 65002, 68073, 128737, 151104, 124862,
    120529, 81461, 7339, 77000, 208761, 29702, 30905, 193214, 702, 194047, 72947, 165, 45613,
    129339, 65877, 128799, 198197, 101631, 50387, 22679, 64260, 7849, 562, 69175, 943, 208782,
    189727, 38597, 98129, 50587, 25575, 124910, 50417, 25528, 41332, 1027, 7665, 1433, 1478,
    208785, 34119, 50533, 167251, 38885, 59832, 178336, 42601, 194072, 77078, 208803, 138393,
    122047, 167314, 17568, 25382, 45054, 86160, 72478, 81745, 84647, 204039, 91925, 99409, 112362,
    155337, 170234, 45879, 71250, 78043, 203774, 176665, 187423, 189999, 41457, 109335, 127662,
    31012, 130052, 66528, 82406, 179985, 208819, 28145, 61947, 194774, 151569, 175962, 35593,
    93352, 203733, 127719, 119065, 121622, 208836, 147842, 7739, 60741, 87668, 127156, 126907,
    52418, 2898, 3707, 115219, 47290, 195480, 175586, 86523, 51855, 197453, 98281, 96697, 203465,
    208848, 42698, 169522, 107313, 172980, 20302, 71589, 97684, 52345, 187405, 109440, 167356,
    19476, 73444, 32694, 76976, 60721, 176924, 164902, 147040, 202160, 208879, 142637, 192764,
    169588, 110006, 157687, 27197, 208886, 208907, 137033, 208925, 91406, 203030, 13084, 206552,
    13198, 114726, 143019, 152702, 208943, 23671, 190805, 180331, 70503, 145890, 197127, 208944,
    208964, 128147, 208977, 208996, 169812, 49029, 171893, 97163, 197236, 209009, 209033, 209045,
    206726, 57412, 189413, 153957, 209064, 202815, 24959, 203778, 105451, 124396, 166800, 83933,
    209080, 200648, 206205, 206229, 209096, 209112, 58501, 149074, 205445, 209125, 38258, 106375,
    209145, 39763, 126769]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [44107, 59102, 23969, 22281, 25029, 71, 70716, 17086, 50472, 40286, 103, 17341, 31198, 44123,
    95836, 28652, 7010, 63990, 64047, 65079, 173710, 23157, 17991, 77124, 22782, 102562, 203174,
    157395, 93140, 66009, 45104, 61292, 50894, 25214, 68059, 117807, 159784, 122275, 137572,
    154641, 45594, 78507, 157747, 209165]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [59102, 23969, 23960, 169382, 71, 29135, 25263, 68782, 70628, 95836, 63990, 17086, 40761, 44123,
    31198, 6988, 17341, 7680, 167733, 173710, 137416, 17991, 120344, 209173, 23157, 129362,
    126802, 22996, 87755, 180260, 26245, 157477, 102932, 78507, 46380, 66009, 61292, 68059, 1489,
    127770, 122275, 164442, 40678, 168730, 142206, 114222, 24456, 23569, 203206, 107087, 3549,
    115677, 209191, 83103, 209209, 152644, 36677, 209217, 209241, 204661, 94079, 106270, 94900,
    58633, 203624, 76820]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [59102, 41969, 169382, 22373, 103, 167733, 70628, 68782, 6988, 68376, 17086, 72807, 149843, 406,
    17409, 40286, 102138, 44123, 120344, 179029, 60204, 65079, 22996, 64166, 10402, 42375, 91833,
    129362, 33767, 84625, 126802, 78348, 175830, 87755, 108812, 46393, 25898, 7794, 45239, 98978,
    7475, 120811, 207020, 77150, 206283, 209252, 2037, 155797, 174265, 26245, 142206, 185199,
    54127, 157477, 24456, 39222, 70460, 99717, 18834, 29032, 26357, 20685, 190672, 36679, 209241,
    204642, 161195, 209267, 202875, 209281, 162070, 76601, 84161, 70257, 196820]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [41969, 169382, 23960, 23969, 71, 25029, 184545, 68782, 103, 97486, 158436, 67982, 167681, 947,
    167733, 38496, 7794, 28431, 28504, 149843, 40286, 60204, 72807, 179029, 63990, 7647, 45239,
    193230, 17659, 24350, 64166, 27952, 42375, 77124, 51077, 102138, 65079, 8375, 31478, 87755,
    74310, 66009, 45104, 1313, 50894, 86490, 81440, 84625, 147563, 159571, 151149, 169411, 125210,
    115189, 2037, 137572, 9312, 174265, 196881, 3839, 157331, 190099, 146999, 92883, 35849,
    185199, 169024, 102900, 24456, 70460, 203174, 209309, 122399, 188880, 141291, 26357, 181135,
    55277, 151626, 161195, 191484, 97395, 187650, 124717, 58965]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [59102, 22373, 63830, 16836, 197480, 68782, 29135, 169382, 168364, 150461, 17341, 42010, 22640,
    22312, 91504, 124862, 444, 25105, 40761, 70579, 22695, 6988, 158460, 126884, 137416, 173664,
    70628, 72409, 65808, 98113, 164000, 17086, 50417, 7024, 176631, 134117, 65006, 77000, 7680,
    72425, 8163, 31336, 46393, 65318, 129339, 113049, 108812, 24503, 688, 125049, 31930, 50587,
    151104, 180206, 95895, 30940, 86040, 17568, 50723, 184439, 118698, 60139, 34582, 60257, 81461,
    1220, 112333, 201862, 194047, 189790, 100972, 98129, 129362, 129288, 156705, 17889, 18138,
    207020, 68834, 24333, 112336, 7474, 7992, 126802, 180168, 22996, 87755, 1478, 7739, 41332,
    34121, 59633, 1027, 44946, 115176, 44916, 7662, 23194, 120811, 120344, 198265, 125429, 81745,
    206446, 2848, 151917, 2951, 38967, 23349, 26245, 61767, 23529, 157477, 147811, 24456, 39222,
    23569, 23610, 18834, 40597, 60741, 45040, 91833, 59832, 129326, 33767, 117725, 38765, 18968,
    77016, 169044, 164384, 204028, 157228, 119213, 206283, 112477, 10882, 127559, 26452, 9700,
    121243, 114460, 53491, 42601, 206031, 209324, 138056, 45920, 168988, 46612, 19926, 73566,
    9417, 52627, 129983, 80952, 32500, 84917, 86551, 172980, 54127, 167356, 26905, 190285, 118806,
    175962, 203735, 114222, 23136, 107107, 34917, 113677, 73444, 74156, 121684, 93068, 134856,
    127156, 77150, 206491, 203487, 170251, 19016, 162343, 156750, 98204, 79770, 77054, 146816,
    66766, 125277, 155337, 206506, 195344, 86521, 78043, 61049, 176657, 206458, 208803, 121413,
    174265, 107225, 134512, 192397, 87805, 200932, 66420, 46806, 9907, 9437, 54343, 52208, 53660,
    158574, 192609, 3495, 71589, 61947, 194774, 97684, 187405, 52360, 102932, 53269, 203206,
    41555, 2579, 170647, 208836, 53462, 109550, 115677, 142339, 96394, 119947, 32397, 130347,
    206514, 78436, 205796, 204153, 206359, 4601, 157687, 27210, 209342, 208925, 203030, 209349,
    204293, 209365, 181330, 152634, 198245, 137651, 209384, 143133, 88852, 36677, 180349, 47756,
    168148, 209397, 209413, 206582, 209430, 197127, 209447, 209241, 204661, 206613, 94079, 208977,
    153331, 169812, 209461, 204798, 178784, 75461, 209483, 94376, 188165, 206663, 206724, 75885,
    189413, 161698, 94900, 209495, 197279, 209514, 197281, 112059, 206787, 209533, 58333, 85514,
    206214, 206229, 40743, 209096, 124414, 203079, 205445, 58644, 200003, 207193, 24972, 162053,
    76589, 209544, 106375]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [26, 179081, 40405, 71, 42308, 44134, 44123, 16960, 25086, 127365, 124996, 63787, 59913, 65791,
    64260, 28892, 61292, 28413, 64086, 22887, 120602, 7943, 50968, 28569, 60204, 64283, 17991,
    18368, 174253, 105824, 173710, 145622, 180260, 78507, 25528, 23157, 136266, 87668, 69061,
    178344, 34688, 204039, 66328, 51562, 98177, 77078, 101846, 61858, 20338, 100888, 93403,
    119065, 108146, 160569, 209559, 12997, 152644, 110857, 122980, 207042, 204737, 119329, 94706,
    94862, 206931, 205408]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [179081, 40405, 59109, 42308, 63733, 44123, 40278, 137402, 30923, 16982, 135851, 22478, 127365,
    44262, 295, 63787, 50381, 44461, 158436, 31202, 97829, 61292, 120602, 59913, 141093, 63887,
    124996, 59872, 165, 78220, 64260, 25898, 179093, 51126, 70336, 193436, 105824, 60204, 64283,
    17991, 18091, 206413, 174253, 175830, 198287, 34963, 98177, 95940, 38713, 134424, 95981,
    120841, 65926, 29524, 84623, 69061, 65180, 23252, 145618, 120910, 1489, 86305, 113338, 107279,
    66773, 127206, 136081, 73522, 164475, 64453, 175567, 89776, 84907, 185307, 107313, 69330,
    101846, 165002, 109461, 170700, 93403, 108146, 141457, 13861, 188413, 204599, 183922, 178839,
    119329, 94862, 206204, 209112, 16563]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [26, 63733, 158436, 22705, 40278, 29203, 63787, 16982, 137402, 406, 31910, 59162, 22478, 97829,
    135851, 63887, 17198, 40239, 7871, 43431, 65791, 22450, 17144, 25898, 141093, 16893, 60204,
    51017, 28892, 28569, 64260, 50968, 42375, 124996, 156433, 120841, 173997, 135915, 151792,
    184626, 68134, 107279, 69330, 73643, 209582, 102061, 179029, 78220, 134424, 7794, 29524,
    17586, 184645, 69061, 45069, 60287, 7588, 43582, 23252, 145618, 115463, 202005, 60820, 134297,
    188784, 66328, 115219, 71194, 66773, 136081, 73522, 71445, 107759, 64453, 51855, 174479,
    175567, 198222, 179762, 122025, 99688, 10461, 190208, 85748, 108146, 81273, 204599, 122980,
    94706, 205167, 209112, 149082, 202875]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [26, 41969, 25002, 42308, 44134, 44123, 63887, 40278, 97829, 16982, 127365, 16960, 149843, 406,
    29203, 120529, 65791, 78220, 17144, 22887, 40239, 60204, 167312, 25898, 42375, 16893, 45239,
    51017, 28892, 50387, 17198, 45613, 64260, 135915, 8206, 209586, 209582, 85748, 147842, 179029,
    25528, 167251, 7794, 45069, 60287, 7588, 65077, 126907, 31545, 60816, 188784, 115219, 137552,
    136100, 121351, 187423, 99688, 19476, 209559, 208943, 110857, 208944, 207042, 204737, 209112,
    149082, 202875, 76601, 187214]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [46, 70291, 16836, 197480, 63830, 68782, 169382, 31225, 168364, 44432, 42010, 22705, 16960, 444,
    192211, 6988, 126884, 158436, 22721, 406, 102061, 24067, 16982, 28504, 167168, 22312, 25197,
    7024, 85830, 63887, 59442, 22409, 70579, 70628, 50387, 28892, 65808, 188723, 40239, 193214,
    137416, 97829, 17144, 179029, 78297, 18291, 97619, 68376, 158460, 77000, 108812, 46393, 42375,
    1220, 107170, 31930, 91586, 72425, 30905, 128745, 197509, 702, 7588, 100972, 98113, 24503,
    23194, 135915, 943, 31336, 50723, 112333, 141837, 198197, 22478, 45613, 30940, 34043, 42428,
    189790, 60139, 60204, 64260, 96042, 86053, 167312, 129339, 60287, 17889, 127451, 8206, 108852,
    179955, 78220, 17568, 25896, 7794, 34582, 60257, 24333, 45239, 175845, 184645, 76925, 81491,
    72830, 150471, 31545, 125429, 145622, 164384, 102690, 23349, 71445, 10196, 157331, 96922,
    29032, 189727, 50968, 31511, 17586, 7662, 98129, 33767, 9034, 117717, 201127, 18968, 81745,
    87755, 151149, 169411, 18977, 86319, 179980, 117624, 66328, 151917, 1737, 107759, 40560,
    73566, 25843, 129983, 80952, 32500, 43668, 53805, 185381, 145579, 66488, 42682, 163409,
    175327, 175335, 53020, 54024, 194774, 82588, 18834, 208836, 74156, 121684, 24824, 147842,
    41332, 44946, 45040, 91833, 44916, 44834, 59832, 120811, 141773, 1813, 77150, 25966, 77016,
    60820, 119990, 179424, 9090, 10882, 134297, 206446, 26454, 188784, 79770, 146820, 115219,
    66766, 125277, 136100, 138056, 77080, 188820, 101071, 125622, 8597, 99260, 198222, 40678,
    107225, 192397, 80014, 53585, 47333, 146534, 185369, 101231, 98347, 200925, 196958, 109365,
    162360, 42698, 3873, 86588, 96836, 26245, 195572, 53031, 39158, 122025, 187878, 81282, 109550,
    134856, 46380, 96394, 102666, 62119, 195613, 187993, 209601, 209624, 78436, 205796, 206359,
    205837, 197020, 202160, 142585, 209640, 209649, 122501, 197033, 12870, 195824, 209670, 88764,
    209384, 209689, 4962, 75186, 93803, 103916, 198089, 103959, 163546, 143752, 202506, 99993,
    75461, 209696, 104352, 209713, 209733, 209750, 97163, 15194, 209775, 209786, 209800, 197236,
    196353, 197279, 209514, 197281, 37852, 205167, 58093, 147265, 155677, 198299, 209820, 209267,
    105547, 206229, 166857, 192045, 209112]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26, 22373, 33533, 25002, 44134, 25105, 29203, 17086, 120529, 17409, 22679, 164000, 59162,
    25575, 127367, 81461, 61287, 194047, 65006, 40310, 198265, 173664, 95960, 167251, 65318, 7475,
    7992, 7339, 197536, 72478, 102138, 60741, 34121, 59633, 112336, 84625, 562, 28094, 172746,
    134444, 120372, 149292, 137552, 121351, 206458, 208803, 39026, 61767, 20298, 196985, 41555,
    141106, 147040, 142637, 190805, 165878, 204798, 105451, 40743]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [59102, 26, 63733, 22373, 25105, 17086, 29203, 63787, 59162, 164000, 51278, 135851, 194047,
    81461, 198287, 22450, 43431, 95960, 120841, 40310, 7992, 68134, 107279, 61767, 163382, 23610,
    40597, 40761, 34121, 59633, 65318, 18138, 198265, 197560, 194478, 149292, 24384, 189952,
    208803, 39026, 23529, 69330, 170647, 93068, 67214, 196078, 204661, 165878, 154067, 6667,
    209533, 206214, 40743]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [22373, 63733, 25002, 25105, 63787, 167786, 22679, 29203, 39900, 17409, 59293, 135851, 176244,
    59160, 51278, 42043, 61287, 7307, 29626, 72409, 40310, 113169, 7992, 81347, 194478, 147451,
    107279, 141093, 173664, 22450, 43431, 95960, 34121, 1027, 112336, 7475, 562, 197536, 102138,
    198287, 194049, 147950, 61767, 163382, 22953, 18368, 129326, 1265, 1295, 84625, 43459, 78588,
    119811, 66071, 198265, 197560, 64367, 149292, 77190, 197792, 121351, 206458, 163766, 9907,
    192400, 146678, 127621, 11324, 162988, 69330, 196985, 142182, 170647, 130347, 209824, 209845,
    196078, 93948, 196253, 209865, 139549, 144294, 147203, 113784, 6667, 197696, 40743]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [26, 22373, 33533, 25002, 44134, 25008, 23989, 22320, 167147, 28410, 17409, 38496, 29203,
    167786, 120529, 22679, 59162, 39900, 124862, 61287, 25575, 66002, 40310, 194047, 51278, 7475,
    81440, 84625, 197536, 865, 109035, 142182, 60741, 51484, 167251, 43459, 119811, 28094, 72478,
    102138, 64367, 149292, 129899, 121351, 39026, 163766, 88120, 196985, 141106, 190805, 128138,
    196078, 49085, 6667, 105451, 197696]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [46, 26, 42308, 63830, 25002, 25008, 44134, 169382, 22320, 68782, 31225, 67982, 16960, 42010,
    406, 38496, 24067, 17144, 168360, 28892, 167147, 23989, 17409, 28504, 158436, 102061, 16893,
    167168, 50387, 7024, 97619, 22679, 65002, 128737, 17685, 68376, 124862, 34043, 170206, 25575,
    42428, 194047, 141837, 30905, 179029, 165, 61287, 24350, 42375, 81440, 84625, 7307, 7588,
    102138, 7794, 27973, 45239, 1220, 23194, 178344, 76925, 193230, 135915, 41332, 189727, 7475,
    28094, 64166, 77000, 17735, 184645, 7665, 159571, 1478, 129899, 40560, 53805, 185381, 11358,
    102900, 141291, 147842, 60204, 108812, 64260, 25896, 98978, 65179, 81499, 31545, 117717,
    87755, 151149, 18977, 204041, 102690, 179424, 2037, 77224, 2898, 115219, 138356, 77080,
    188820, 102313, 174265, 151750, 196881, 157331, 71546, 42698, 53020, 20298, 196985, 195428,
    69361, 187878, 97684, 23595, 3617, 18834, 26357, 60741, 45613, 38885, 1813, 25966, 77016,
    134444, 178306, 169411, 127770, 157423, 1652, 169067, 77054, 170234, 150033, 51855, 91451,
    176665, 187423, 197453, 98951, 45548, 101231, 109335, 31012, 109365, 3873, 86588, 88120,
    66528, 209874, 39158, 53356, 151544, 96394, 181135, 147040, 142585, 209898, 209911, 209640,
    155183, 122501, 197033, 209934, 55277, 55291, 29283, 209951, 160659, 209384, 190805, 128138,
    159220, 209960, 103959, 48305, 14032, 197127, 209980, 32895, 49029, 49085, 15194, 197236,
    191484, 209047, 196353, 197279, 186792, 197281, 105451, 196701, 197739, 209267, 209080,
    149011, 166857, 209112, 159561, 159972, 189058, 196820]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [33533, 167110, 23960, 23969, 103, 86133, 184545, 25048, 6990, 167681, 167153, 97486, 28431,
    59255, 22312, 134048, 120529, 63990, 173664, 68073, 27952, 8270, 8375, 65808, 38597, 66009,
    51077, 17659, 52936, 25528, 50553, 702, 179980, 1610, 155337, 98011, 142278, 194757, 9312,
    47072, 74310, 130066, 61939, 29032, 202162, 209993, 208886, 208925, 156378, 210014, 158125,
    14212, 97163, 210030, 124717]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [33533, 86133, 6988, 184545, 137416, 65808, 22721, 18291, 167681, 173664, 68073, 943, 34203,
    65877, 120529, 22312, 22409, 50417, 193214, 31930, 189825, 8375, 10402, 33767, 702, 198197,
    138393, 194774, 46380, 25528, 96042, 129339, 175845, 98129, 59832, 120811, 141773, 17659,
    60820, 119990, 188784, 151913, 79770, 155797, 154641, 208803, 145579, 96836, 29032, 60721,
    24824, 202160, 208879, 209649, 208925, 209670, 210014, 163546, 209241, 204642, 97163, 33073,
    209033, 209514, 37852, 58093, 206205, 206229, 209096, 126769]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [33533, 197480, 63887, 6988, 39900, 44432, 192211, 22705, 167786, 22721, 25197, 65808, 27952,
    16982, 97486, 135851, 59255, 8270, 188769, 120531, 17170, 943, 184545, 22312, 167681, 137416,
    31930, 8375, 59959, 10402, 193214, 40310, 702, 189825, 51278, 127443, 179955, 64367, 149292,
    142278, 109035, 65836, 96042, 50553, 98129, 1295, 33767, 108858, 198197, 60820, 155337,
    194757, 138393, 163766, 142182, 122025, 194774, 122054, 202160, 163546, 196078, 14212, 97163,
    209775, 210039, 186524, 210052, 197722, 107021, 6667, 209514, 37852, 58093]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [44107, 28368, 167110, 103, 6802, 97486, 167153, 23969, 184545, 167681, 25048, 28476, 17225,
    65836, 17170, 34016, 184656, 28431, 65808, 39900, 8270, 51278, 17659, 134050, 22721, 7647,
    1295, 142278, 96759, 127621, 196958, 52936, 29032, 99766, 190832, 6667]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [26, 25000, 23969, 6854, 42308, 23960, 33549, 22324, 97486, 24059, 103, 120486, 28431, 187326,
    67982, 127104, 124862, 17409, 17225, 127365, 50357, 16960, 86133, 167681, 167153, 127336,
    31469, 59468, 68797, 68073, 127417, 134048, 165, 50387, 163987, 16893, 38496, 50472, 169958,
    27952, 29579, 173943, 40286, 167836, 28652, 115132, 68445, 25290, 890, 178344, 84625, 159075,
    40909, 96018, 28094, 203414, 40444, 28476, 115116, 595, 97515, 28071, 7647, 65867, 17912,
    19597, 210073, 72947, 24165, 28722, 31478, 77004, 127156, 113733, 159571, 210091, 51223,
    41375, 947, 86189, 50553, 8375, 50533, 45104, 7849, 187694, 95930, 169406, 117608, 64166,
    25528, 24122, 1096, 45017, 167251, 907, 87668, 28622, 25382, 50894, 25966, 1433, 71244,
    184871, 193606, 87755, 170270, 52418, 108870, 202005, 162330, 85691, 66163, 115219, 167762,
    142278, 163107, 89773, 141388, 20161, 121624, 60006, 89882, 114343, 193463, 91925, 184891,
    1610, 188813, 2102, 99409, 47290, 51767, 121897, 150033, 45999, 18596, 18616, 158544, 198222,
    187423, 197453, 201988, 9312, 51883, 115406, 61126, 138464, 52240, 210101, 130039, 35805,
    150944, 47599, 44018, 109335, 208848, 130052, 159025, 196985, 163430, 102562, 41314, 35162,
    127719, 164649, 78507, 203174, 47230, 88284, 155428, 185082, 188880, 18864, 141842, 26447,
    129844, 169888, 2898, 52143, 42623, 146690, 46095, 73424, 102415, 2344, 106704, 134743,
    195419, 105956, 160433, 96697, 109351, 196881, 112520, 119917, 42698, 9509, 146999, 130066,
    11381, 69337, 24731, 120124, 61939, 2525, 87969, 145614, 126912, 26892, 40794, 19476, 93403,
    127920, 71335, 128643, 122207, 80809, 136368, 4087, 2637, 122230, 44072, 1929, 70852, 200167,
    107239, 1652, 187699, 108593, 66360, 140430, 19691, 8861, 38771, 39022, 145565, 31738, 92883,
    28993, 93307, 72547, 52360, 115786, 88013, 12060, 151544, 78372, 66633, 2640, 127002, 93047,
    134851, 147842, 156451, 134979, 117976, 202094, 210114, 118588, 210130, 210148, 210162,
    152324, 28785, 103490, 55009, 128004, 4364, 147040, 42789, 12715, 207549, 177110, 55103,
    125962, 130720, 157652, 82960, 195789, 130776, 135103, 142655, 197033, 210177, 207631, 106865,
    209934, 165354, 157669, 210205, 110037, 4720, 160659, 185723, 156378, 126040, 91406, 88680,
    210220, 206900, 55488, 210237, 157769, 210244, 165501, 210260, 152702, 152710, 74894, 202318,
    177320, 190805, 210279, 171308, 128138, 27249, 103716, 210299, 5052, 165605, 210310, 139031,
    210326, 195988, 93766, 158761, 210336, 42925, 56125, 21093, 75220, 175398, 210363, 93899,
    153206, 210381, 5446, 204632, 208964, 159459, 210391, 203114, 163646, 14310, 186266, 140812,
    210415, 106205, 210422, 210439, 104472, 62982, 163947, 94423, 132159, 156971, 132192, 178894,
    178910, 187573, 210452, 49029, 171893, 178929, 210466, 210481, 119320, 119138, 21579, 6348,
    208302, 210509, 144469, 210527, 200515, 210542, 57358, 210556, 184009, 30608, 208397, 113763,
    100683, 206171, 210563, 6734, 118664, 203395, 49620, 135667, 210587, 191826, 83756, 146222,
    199880, 105266, 210599, 166665, 208493, 202815, 126546, 179347, 210620, 76370, 76397, 37969,
    58134, 210625, 203811, 210647, 16527, 210657, 203905, 210679, 41928, 187650, 38258, 210689,
    156294, 203833, 209145, 202959, 90609, 90632, 124717, 189058, 208734, 210715, 167701, 59071,
    59073]
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 2, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [59097, 16808, 44107, 79447, 40405, 22281, 6844, 25029, 25008, 118223, 78207, 25086, 167192,
    33953, 44134, 31910, 203008, 7379, 71, 44182, 65791, 68782, 50626, 25048, 126871, 113165,
    34402, 137739, 203121, 134116, 8126, 22983, 69148, 63990, 101940, 40609, 167170, 81440, 69406,
    42075, 38597, 66009, 31491, 164201, 18062, 86347, 86490, 29919, 18068, 136773, 164341, 137572,
    32253, 167348, 62028, 10600, 145727, 53380, 126941, 96197, 38717, 24298, 8270, 68427, 23185,
    60026, 60341, 120887, 23253, 119355, 184454, 31545, 1902, 147582, 210731, 64452, 24653,
    172820, 189999, 170392, 184788, 151743, 180494, 184822, 187397, 100531, 112540, 182451,
    121041, 202055, 109500, 20413, 10642, 145730, 157395, 141291, 141116, 71712, 185754, 203030,
    122600, 167475, 202256, 148276, 88773, 106895, 4995, 210751, 202635, 37734, 124059, 203079,
    210756, 158325, 210783, 156343, 162181, 67936, 134027]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [41974, 50275, 6802, 30860, 22393, 70716, 210789, 167136, 158910, 38484, 124997, 58, 51343,
    17991, 24147, 81461, 1313, 40288, 65388, 9022, 51648, 84588, 11706, 202280, 167508, 143210,
    166907]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [41974, 22393, 59148, 22784, 184545, 28413, 167136, 70716, 151106, 124997, 65002, 97525, 22535,
    60741, 41332, 81461, 51167, 65388, 51648, 167374, 159600, 93337, 202280, 167508, 143210,
    166907]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [50275, 30860, 179029, 59255, 59279, 58, 40261, 70716, 151106, 124997, 28413, 65002, 51484,
    91685, 184545, 41332, 170062, 81461, 18418, 151750, 210808, 203733, 26312, 55546, 104878]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [41974, 50275, 30860, 179029, 59255, 40261, 158910, 184545, 70575, 167136, 65002, 91685, 26312,
    102294, 210808, 194813, 11706, 195089, 167508, 166907]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [22281, 25008, 25029, 71, 44134, 28413, 40405, 25086, 65002, 193206, 102061, 70716, 44389,
    135881, 167135, 7024, 59148, 146625, 164004, 28892, 65791, 101932, 128737, 22679, 59279,
    29190, 50417, 7113, 81399, 7379, 8132, 63990, 25575, 34402, 81461, 193071, 65092, 60741,
    170062, 66009, 51077, 72478, 51055, 102093, 41332, 72758, 42075, 50587, 151104, 147563, 65079,
    117652, 113599, 51000, 50982, 22983, 69175, 943, 136773, 189727, 38597, 70738, 28026, 138546,
    23115, 31511, 1307, 164201, 60341, 2697, 1902, 204039, 1547, 149337, 91451, 137572, 189999,
    9811, 46735, 151750, 170522, 141359, 127662, 31012, 74310, 20377, 203733, 86347, 86490, 38743,
    162965, 192293, 167374, 180788, 76945, 28764, 77054, 60921, 164442, 99460, 38799, 81589,
    176665, 138393, 32479, 117848, 61742, 46901, 41452, 3203, 136886, 203496, 130021, 163406,
    52815, 108974, 146572, 167384, 154783, 169522, 107793, 66528, 100531, 151569, 86017, 126982,
    47253, 185417, 126941, 64260, 31491, 7172, 60063, 81745, 77953, 121784, 91936, 194483, 174003,
    170234, 203774, 84848, 164506, 89864, 113907, 98335, 26708, 64254, 136669, 174054, 203465,
    88120, 87935, 66518, 20338, 88129, 169024, 127688, 52345, 185348, 167901, 11497, 187405,
    167348, 121041, 202055, 185064, 145730, 157395, 102975, 2659, 141143, 141106, 138693, 142560,
    202162, 12686, 88517, 169148, 192764, 137033, 55445, 203030, 207257, 167500, 165585, 106895,
    4995, 75193, 186175, 143665, 200831, 21173, 56219, 204549, 123028, 163568, 169748, 68742,
    210818, 117166, 67548, 183198, 104482, 174841, 166222, 80588, 186489, 114854, 210839, 210858,
    177879, 197236, 209009, 132712, 114181, 137313, 189181, 210873, 144921, 189021, 105293,
    186972, 83814, 163074, 67783, 203778, 97395, 197739, 133585, 58605, 203079, 158325, 156343,
    135827, 95734, 162893]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [44107, 28375, 22393, 6844, 25048, 118223, 44182, 79447, 172725, 184545, 23989, 242, 97501,
    44291, 27951, 25194, 126871, 7010, 101940, 24091, 192212, 22494, 44196, 141680, 149970, 78199,
    91842, 39863, 77926, 7435, 173710, 44571, 712, 120743, 44761, 32253, 96197, 23185, 50626,
    164341, 147582, 151743, 182451, 109500, 62028, 145441, 167192, 167789, 7739, 38717, 18900,
    8270, 68086, 167314, 34269, 96076, 25308, 120887, 23253, 1822, 155456, 51937, 164377, 179052,
    2824, 26528, 175586, 64452, 24653, 137862, 184788, 184822, 178368, 187453, 93237, 160105,
    101828, 159600, 141291, 202114, 203507, 12535, 169436, 159869, 163482, 185754, 202280, 210751,
    210883, 156511, 181896, 124059, 178124, 155083, 58182, 58875, 67936, 192205]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [44107, 28375, 6846, 25048, 25105, 44182, 65808, 118223, 58, 172725, 44309, 17341, 17069,
    184545, 31910, 192212, 7010, 22494, 17198, 126871, 44196, 25194, 200663, 162750, 141680,
    50602, 167184, 18900, 61292, 44604, 173710, 152034, 127135, 167789, 7739, 50954, 68431,
    167314, 129339, 45054, 34269, 120743, 77078, 163761, 32253, 41419, 203204, 145441, 38717,
    34119, 1185, 86204, 65045, 120714, 22524, 68059, 203487, 155456, 51937, 159784, 156792, 92026,
    26528, 108103, 208803, 106695, 52737, 149427, 10224, 159600, 108222, 203507, 178552, 181135,
    13016, 196004, 197114, 57412, 33334, 57887, 33367, 124279, 197385, 205507, 67936, 192205]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [44107, 167110, 68782, 169382, 79447, 25048, 58, 158436, 65808, 70575, 44309, 184545, 126871,
    44196, 417, 17198, 23989, 31910, 72807, 207339, 31225, 129260, 66046, 22312, 179029, 68431,
    141811, 45239, 120714, 127135, 18900, 50954, 8270, 77124, 81499, 25308, 26528, 81624, 174265,
    41419, 106695, 26690, 129659, 47072, 209309, 7739, 25549, 1313, 141205, 636, 8126, 79616,
    115189, 73169, 156792, 210907, 106045, 121942, 26667, 102538, 140502, 77369, 25856, 52737,
    35513, 136131, 3839, 121084, 62028, 26304, 141291, 26357, 130242, 118855, 130569, 148050,
    77603, 122501, 210914, 88713, 151626, 148400, 67526, 5983, 57412, 33334, 57887, 135707,
    205507, 159972]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [59097, 44107, 79447, 68782, 78199, 172725, 118223, 25048, 158436, 44309, 44182, 167170, 126871,
    59255, 58, 149970, 101940, 120849, 51356, 31910, 18068, 8286, 167192, 137739, 164341, 145441,
    68427, 1185, 64272, 45239, 91842, 23185, 50626, 34261, 25308, 147582, 64452, 24653, 96471,
    32253, 41419, 35779, 93237, 11242, 62028, 26304, 8270, 34537, 175845, 1313, 96076, 40609,
    8126, 23253, 51937, 164377, 26528, 129599, 137862, 45548, 128947, 184788, 184822, 187449,
    11555, 10642, 26359, 130569, 210939, 210958, 210968, 148400, 124059, 210986, 178124, 33367,
    155083, 67936, 134027]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [44107, 167110, 79447, 25008, 68782, 25048, 44134, 58, 184545, 126871, 179029, 59255, 33980,
    158436, 135881, 70575, 44309, 163656, 77918, 44389, 65002, 7128, 59279, 44196, 17170, 23989,
    65836, 22721, 17198, 102093, 127135, 128737, 28892, 81399, 29405, 207339, 184656, 22679,
    31910, 636, 8286, 50587, 65092, 86217, 8126, 7794, 42075, 25308, 78348, 22983, 69148, 102061,
    8270, 68427, 81461, 184683, 101932, 42237, 38597, 24147, 129260, 81499, 65079, 117717, 42375,
    81432, 51117, 175845, 91715, 81440, 51000, 34016, 40609, 73473, 138368, 19268, 102538, 60741,
    24298, 31511, 164201, 45239, 24363, 38743, 29783, 31545, 18486, 1547, 174003, 195480, 194757,
    52122, 138546, 64452, 24653, 121390, 84848, 91451, 137572, 174679, 138120, 45548, 184788,
    96471, 151750, 187929, 53725, 117861, 46901, 41419, 26690, 96333, 134763, 52815, 11242,
    211002, 35150, 67051, 202055, 159156, 121084, 62028, 10642, 209309, 47253, 26359, 185417,
    118294, 41332, 64260, 25549, 79616, 77953, 168436, 51937, 178306, 115189, 73169, 77054, 78916,
    113378, 137552, 31697, 170234, 92099, 98011, 29992, 137862, 182261, 73545, 174265, 26667,
    113905, 79830, 129659, 187966, 185138, 10107, 136669, 41457, 185381, 35513, 23115, 3839,
    167388, 190107, 3873, 154783, 11555, 54155, 121582, 35593, 10519, 203733, 26304, 32694, 69238,
    29756, 211020, 54842, 190437, 130569, 148050, 211028, 77603, 185576, 209898, 207563, 142661,
    185676, 211041, 211059, 4995, 159220, 148400, 5983, 104878, 211085, 136508, 139816, 211096,
    211114, 205275, 189181, 189021, 105293, 178124, 189120, 186950, 186972, 58605, 200052, 211126,
    159972, 124699, 87342, 124811, 136541]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [59097, 30860, 25029, 50275, 22281, 169382, 320, 40405, 167168, 25086, 71, 33953, 201936,
    154579, 78207, 118223, 170062, 149970, 63990, 65791, 137739, 23185, 53380, 145441, 167192,
    66009, 1311, 86490, 34261, 51356, 61742, 35779, 187449, 100531, 167348, 121041, 145727,
    203030, 210914, 183198, 186489, 186668, 114181, 208405, 144921, 155083, 187631, 58588, 158325,
    67936]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [16815, 46, 71, 169382, 25029, 63830, 59148, 193214, 31225, 51077, 17685, 136131, 126941, 63990,
    28504, 66009, 18900, 17735, 141205, 147563, 72478, 60921, 89864, 34849, 130242, 202162, 83559,
    197114, 211137, 210030, 189077, 196863]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [16815, 46, 59097, 169382, 30860, 63830, 68376, 167147, 97619, 51278, 108812, 27973, 45140,
    1295, 102112, 26034, 23595, 130246, 190832, 83559, 110316, 189083]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [46, 59097, 30860, 6802, 40405, 63806, 71, 33606, 16982, 27940, 154579, 167168, 149970, 91685,
    51278, 46395, 23185, 137833, 180100, 125446, 53380, 4130, 145441, 167192, 27973, 18358, 61287,
    61388, 188820, 89864, 86537, 184822, 47454, 47472, 3187, 187449, 145727, 103472, 166222,
    186489, 155083, 30731, 187222, 192198]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [59097, 44107, 50275, 6802, 22281, 79447, 25008, 6844, 30860, 25029, 118223, 40405, 71, 68782,
    25048, 184545, 179029, 320, 59255, 65002, 58, 44309, 78207, 126871, 70993, 167192, 7379,
    70575, 167168, 149970, 25359, 65791, 91685, 203121, 25308, 134116, 113165, 137739, 86217,
    42075, 154579, 8286, 8126, 68427, 167312, 1185, 22983, 69148, 24363, 31910, 51484, 8270,
    24147, 34269, 119355, 31545, 24298, 1311, 23185, 81440, 69406, 40609, 79616, 118453, 147582,
    61388, 64452, 117861, 41419, 187397, 147810, 54522, 121041, 62028, 145727, 53380, 145441,
    96197, 18358, 175845, 91715, 1313, 96076, 18418, 77953, 182374, 81589, 84843, 184788, 25794,
    184822, 3040, 26667, 61705, 96333, 176877, 187449, 100531, 112540, 26304, 10642, 29756,
    146449, 4150, 211020, 185752, 203030, 210924, 163326, 186489, 104874, 49633, 189021, 105293,
    178124, 155083, 187631, 196645, 27766, 203079, 187129, 156343, 159972, 67936, 134027]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [16808, 25086, 40856, 44134, 63990, 43476, 50626, 124997, 151743, 32253, 167348, 86490, 18068,
    203008, 23253, 23073, 180494, 182451, 29893, 122604, 88773, 167508, 202635, 37734, 162181]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [59279, 25086, 18068, 44134, 63990, 51000, 32253, 167348, 41332, 42237, 64272, 86490, 120887,
    1547, 182261, 84848, 138120, 151750, 61742, 93237, 52815, 182451, 11555, 13016, 122600,
    202635, 189181, 33367, 162181]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [63733, 187303, 40856, 59279, 78275, 158436, 63990, 29405, 50587, 44130, 61287, 51000, 78348,
    51278, 77918, 68981, 27973, 184645, 91749, 1547, 182261, 151750, 19268, 157362, 211059,
    148400, 30731, 187222]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [16808, 40856, 78348, 63990, 44130, 68981, 43476, 32253, 42237, 31991, 184645, 86490, 120887,
    52042, 182261, 138120, 23073, 151750, 182451, 29893, 122600, 167508]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,8,5) (1,0,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,8,7) (1,0,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,8,1) (1,0,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,8,3) (1,0,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,8,1) (1,0,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,8,3) (1,0,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,4,1) (1,0,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,8,5) (1,0,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,8,7) (1,0,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,4,3) (1,0,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,8,-3) (1,0,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,8,-1) (1,0,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,4,4) (7,8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,8,-7) (1,0,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,4,4) (5,8,-5) (1,0,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,8,-7) (1,0,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,8,-5) (1,0,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,4,-3) (1,0,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,4,4) (3,8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,8,-3) (1,0,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,8,-1) (1,0,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,4,-1) (1,0,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,4,4) (1,2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,8,-3) (1,0,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,8,-1) (1,0,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,8,-7) (1,0,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,8,-5) (1,0,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,8,-7) (1,0,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,8,-5) (1,0,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,4,-3) (1,0,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,8,-3) (1,0,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,8,-1) (1,0,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,4,-1) (1,0,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,2,-1) (1,0,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,8,5) (1,0,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,8,7) (1,0,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,8,1) (1,0,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,8,3) (1,0,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,8,1) (1,0,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,8,3) (1,0,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,4,1) (1,0,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (0,4,4) (-5,8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,8,5) (1,0,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (0,4,4) (-7,8,7) (1,0,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (0,4,4) (-3,4,3) (1,0,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,2,1) (1,0,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,4,4) (0,1,0) (1,0,1) R01.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (0,4,4) (0,1,0) (1,0,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo2.R01.PosY
