/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R05Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R05Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R05.PosY
/-- Packed bitset 0 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask0 : Nat := sunMask% [
  "4fc444fff77f6fe6feffffff4fec444fc444ffeeeeffffff4fc4446ff556ffc4544ff44c4fd444g14/cff5",
  "6fe66f4fcffcg108/47d45477f7ff47c55fffffff6ee4d5ffffff46c454c7c4f646dc5456e45466e77646e",
  "45cg12/66f456fffcf4f7d55f46c4f4f4c444f7f77ffdfcecffffffffe666f4c4c4f6f666f6c4f6fcccfcf",
  "4c44ff4c444f5d55dffd444fffffff5f5fff4fcf6fcccfcf5d5f5f4cf4477ff7f45cf4cffffffdfffdd44c",
  "ff466ef66ffffffcdcfec44cfcf44cf4455cffc6fcf44ffffff66ef67f4cff444ff4444cff4c4c454f7f77",
  "g13/ece456c4c654c7f454c6c4f6ccd454f4c47cccfcdcc4c65ccfdc54ffffffd4c454f6fff6c4d4d4c4c5",
  "f4g115/7f77fc5e64cffffffcce744c4ee66c6e764c4e6ffc4eecdd4ff54f4ef4fc4e64ccfe666ffffffc4",
  "e644f4fef4ece644d5f7f764e444fffffff7c44cg12/cccccc46c4fec4ccf4f4f44444c444ffffff44e45c",
  "4fc444ffffff44cf45f4ccf454c44446c4f456d44cf7f77f47df4cffffff4ef44e46c64cc6c44dc6c4ff46",
  "c44c46cd6cc7c4fd4fc44e4fe44cffffff76c44cf6ecfc66e66f46c4fd64ef4f77f77fe5c44effffff6ce5",
  "477fc46f76c446feccfe64c44664e446f4c44664f74e6fc4f6ffffff64c446f6ccf666c44664c4f6g108/5",
  "4e445fffffff7e44cffffff6eee6755f55546e444ffffff6ee66f44e44f4fe44544e65d4fe4f6ffffffc6e",
  "444f4eff444e4444fe4f64fe4cf7ff77f4fe64cffffffcfedcc4fe4454fef44cfe4ffffe544cfe4446ff45",
  "44fe44c4fee44ffffff4ff444ffecf44fe454ffeff544d444ffffffcddcccffffff4ff54566f66666ff66c",
  "6d4f4c5f44444d44444d454f5f55d4fd444ffffff44d544fcdefcffffff44d4fc66e66f77f7ff77ef6efff",
  "fff6fe666ffffff66ee66f6effef7f777ffffff66e666eeeeee6fe666g13/6efff66f6f666f6f64fc4fc7f",
  "f7ff45c4fcffffff4ce4fc44c4fcf6ecfcc5d4fc67e6fe44c4fc44c4fc44effc4ff4fcffffff44ccfef4fc",
  "fc44f4fc44ffff44f46577f7ff45c46dffffff4ce46546cc655fd5f5c4f4f544c46d44c56744c465f4cc6d",
  "4fc4f5ffffff64d465ffffff45c46744e4f544f4ff77f77f55f75g13/44f44fc6f44fc6f4ff55f75f44f66",
  "f54f44f44f54g13/44f44ffffcff44f44fccfcff6ee6667ff77f6fe66effffff7ff77ffff77f6ee666efe6",
  "ffefe6666ee6667ff7f76fe66e6fe666ffffff6ee666feeef66ee6666fe6f6fcc46477f77f45c44cffffff",
  "cceccc44cc4446cc45d7d5f544c44444c4c4cccccc4ccc4c4fd444ffffff44c54cf4ccf4ccccec44cff54f",
  "c454ffffffcfc45cffffff4fe454fff4544fc4f4cfc4fc4ff4544fc4544fcf545fc45ccfcfdcffffff4fc6",
  "5fffccf44fc4544fc4f4f6e666f7f77ff7f77ffffffffee6f6f6ef66f6ef66fff6f6f6f666f6ee66fefeee",
  "f7f77g14/eeefef6eef6f7e66ff6e6f644c44ff7ff7f45c4cdffffff4ce4456ce44fffffffe6e6f7ccccff",
  "54c44f44c64544c44dffe465fffffff6ef67f4ccf5dcdcdd44c4f5"]

/-- Packed bitset 1 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask1 : Nat := sunMask% [
  "4fc4447ff77f6fe6feffffff4fe4444fc444ffeeeeffffff4fc4446ff556ffc4544ff44c4fd444g14/cff5",
  "6fe66f4fcffcg108/47d45477f7ff47c55fffffff6ee455ffffff46c454c7c4f646d45456e45466e77646e",
  "45cg12/66f456fffcf4f7d55f46c4f4f4c444f7f77ffdfcecffffffffe666f4c444f6f666f6c4f6fcccfcf",
  "4c44ff4c444f5d55dffd444fffffff5f5fff4fcf6fcccfcf5d5f5f4cf4477ff7f45cf4cffffffdfffdd44c",
  "ff466ef66ffffffcdcfec44cf4f44cf4455cffc6fcf44ffffff66ef67f4cff444ff4444cff4c4c454f7f77",
  "g13/ece456c4c654c7f454c6c4f6c4d454f4c47cccfcdcc4c65ccfd454ffffffd4c454f6fff6c4d454c4c5",
  "f4g115/7f77fc5e64cffffffcce744c4e666c6e764c4e6ffc4e64dd4ff54f4ef4fc4e64ccfe666ffffffc4",
  "e644f4fef4e4e644d5f7f764e444fffffff7c44cg12/cccccc46c4fec4c4f4f4f44444c444ffffff44e45c",
  "4fc444ffffff44cf45f4ccf454c44446c4f456d44cf7f77f47df4cffffff4ef44e46c64c46c44dc6c4ff46",
  "c44c46c56c47c4fd4fc44e4fe44cffffff76c44cf6ecfc66e66f46c4fd64ef4f77f77f65c44effffff6ce5",
  "477fc46776c446feccfe64c44664e446f4c44664f74e6fc4f6ffffff64c446f6ccf666c44664c4f6g108/5",
  "4e445fffffff7e44cffffff6ee66755f55546e444ffffff66e66f44e44f4fe44544e65d4fe4f6ffffff46e",
  "444f4eff444e4444fe4f64fe44f7ff77f4fe64cffffffcfedcc4fe4454fef44cfe4ffffe5444fe4446ff45",
  "44fe44c4fe644ffffff4ff444ffecf44fe454ffeff544d444ffffffcddcccffffff4ff54566f66666ff66c",
  "6d4f445f44444d44444d454f5f55d4fd444ffffff44d544f4defcffffff44d4fc66e66f77f77f77ef6efff",
  "fff6fe666ffffff66e666f6effe77f777ffffff66e666eeeeee6fe666g13/6efff66f6f666f6f64fc4fc77",
  "f7ff45c4fcffffff4ce4fc44c4fcf6e4fcc5d4fc67e6fe44c4fc44c4fc44effc4ff4fcffffff44c4fef4fc",
  "fc44f4fc44ffff44f46577f7ff45c46dffffff4ce46546c46557d575c4f4f544c46d44c56744c465f4c46d",
  "4fc4f5ffffff64d465ffffff45c46744e4f544f4ff77f77f55f75g13/44f44f46f44fc6f4ff55f75f44f66",
  "f54f44f44f54g13/44f44ffffcff44f44fccfcff6ee6667ff77f6fe66effffff7ff777fff77f6ee666efe6",
  "ff6fe6666ee6667ff7f76fe66e6fe666ffffff6ee666feeef66ee6666fe6f6f4c46477f77f45c44cffffff",
  "cceccc44c44446c445d7d5f544c44444c444cccccc44c44c4fd444ffffff44c54cf4ccf4ccccec44cff54f",
  "c454ffffff4fc45cffffff4fe454fff4544fc4f4cfc4fc4ff4544fc4544fcf545fc45ccfcfdcffffff4fc6",
  "5fffccf44fc4544fc4f4f6e666f7f77ff7f77ffffffffee6f6f6ef66f6ef66fff6f6f6f666f6e666fefeee",
  "f7f77g14/eeefef6eef6f7e66ff6e6f644c44f77f77f45c44dffffff4ce44564e44fffffffe6e6f7ccccff",
  "54c44f44c64544c44dffe465fffffff6ef67f4ccf5dcdcdd44c4f5"]

/-- Packed bitset 2 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask2 : Nat := sunMask% [
  "fffffeg18/effffecffdf6fffffeg12/7ffff7fffdf54ffffcdffffdg17/5g120/effffeffffffdfdg11/e",
  "fffffffffdfdffdg13/eeffeffffffcfeg15/eefffefffffdg13/7fe76f7f7fffffdg10/eefff6fcf6fff6",
  "f6g13/6f66ff7f55ff7dd5fffdcceg15/dffffddfdffddfdf6ff6ff7fffff5ff5g13/c4fff6g24/d5ff5fd",
  "5fffdffffddfffffff7fff7f7fff7d5ff75d5dffdf6fef6fff7g20/edfefee7f4f6g13/6e6fefdfdffefcf",
  "feffdcfefffffff6eef6fffff7f7dff7g127/5f75ffffffffeefeef4fe6ff6f764g13/7ff77f5ff5ff5ef4",
  "cfffeeefffffff6e6e6f5fff5fdf775f5f7f76fff6efffffffff7g14/cffceeg18/eff666ffffffcffdfcd",
  "ffdfdg15/df5ffd577ffffff7ffffeffffff7g11/effffeeffffeg18/6ffffeffffff6ffffefffffeg11/e",
  "g18/6fffff7ff7ffffd5g11/7ff7fffff7fdff6g12/7ff7f7fff7f7fffffeffdcfeffffffeff6f6ffddfff",
  "fffff7fd5f7g216/7g11/5g17/dffddf5fff7g18/7ffffff5fff5fdfffdg12/7fffdg13/777fff7ffffffd",
  "ddg12/77f77fff7g18/77f77755f775ffffffdfdffdg13/ddffdffffff55dffd66ff6g19/efe66effffff6",
  "6ee66g24/efefeefffefeg19/7fff777f7ff6ffefe7ff7ff55d5ffffffffeef7fe54fcfffefffdg12/76f6",
  "fe55f5fdffffffdffffdffffffeffefef5fdfdf5f7ff55fffffeg10/dfddg14/cefcffdfddfdg12/eeefff",
  "dffdfdfddffdg12/eefeffffffffddddffddfdfdeffefffffffffdg23/efdg14/eefeefddfdffcdfdeg13/",
  "eefeeffffdfffffffffdfdff6eff667ff7g17/77ffffffffee666g12/6ee6667ff7f76fe77effeeeefffff",
  "ffef6e6fffffffff777fff7f7feff6677ffff55df5fffffffefefee4cff5646cf47g12/66ffffddffdf4dc",
  "ffcdfdffcffffffe6ffeeffffffdddffd5ddff56ffe7effffffffdfdg10/6feffffff7fd4f4g15/777ffff",
  "5d7fe55cffcfdcffffffffe6ffffdff5ffd5757fdff5g108/eefefff7ffffdddfffffffffeee67fecffcg2",
  "5/5dff5565e54fffeeeffffffff6ffeff5fdf5ddfdfd7ff7f7"]

/-- Packed bitset 3 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask3 : Nat := sunMask% [
  "g29/eg41/efffffdg17/dg125/eg20/eg11/dg73/77fffffffffdg15/7fdf7g32/dfdffffddg16/dg18/ef",
  "fffffff5ffdg13/ddfff6g40/dffffffff7fff7g12/d5dffdfffffffff7g23/efffffdg28/effffffcffff",
  "fffff7g11/7g131/7g11/efffeg37/dfffcfffefefffffff7fffffdfffdfffffff5fff76fff6g10/7g53/d",
  "fdfffdg17/dffffd57g12/eg23/efffffeg41/eg30/6g13/dg15/7fffffffdg32/eg282/dfffdg35/dffff",
  "fdg30/77g11/dfdg12/7ff77g60/dfffffffff57dfffffff6g21/e6feffffffffeeg28/effefffeg29/7ff",
  "7ffffffff7ff75d5g14/d4fcg57/dfdfff5ffff55g18/ddg14/dffdffffddg27/ddffdg30/ddfdg69/dg35",
  "/dffffffffeefff7g17/7g10/eeg28/effefffefefffffffff7f7g15/7f7fffff6f7ffff77g12/effefdff",
  "dfffeg32/dg13/7g11/ddffdfdfff5g27/6fefffffffffcg29/dfcfffffeg21/dfd7g113/effeg23/effff",
  "ffcg33/efdg22/dfddffdfdffffff"]

/-- Packed bitset 4 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask4 : Nat := sunMask% [
  "g30/dg23/7g173/dfdg21/dfdg45/eeg77/7ff7fffffffffdfdfffdfdg27/dg16/7ffdg13/d7g44/dfffff",
  "fff7g14/7fd7dg58/7g10/efeg16/6eg10/7g131/5ffdffffffffeffeffffffffeg17/7g11/defdg15/efe",
  "ffdg11/5ffff6g29/dfffeg31/eg31/df7g19/7g41/7g53/6g29/7fffffffdg45/eg17/7fdg355/7g25/7f",
  "ff7g43/5g31/eg11/efeg27/eg363/eg27/7ffffffffeefeg13/7fff7fffffffefffffffffeg11/eg26/7f",
  "ffff5dfdfffffffffefeffeff5g20/7g29/6ffeg14/ddfff6g13/dg23/dg29/efffffcg11/eg11/dfff7g1",
  "25/dfdfffffffffefffffffffeg31/efefdg25/dg11/"]

/-- Packed bitset 5 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask5 : Nat := sunMask% [
  "g24/efffffcg35/6g163/dg23/dg29/eg16/eg23/7g65/7df5fffdfcg27/dg33/dg71/dfdffff6g28/efff",
  "ffeg29/efeg16/6eg142/7ff7ffffffffeefeff6ff6ffeff6g26/7ef6fffffefffffffffefeg11/7ffffff",
  "f6g65/efffffdg25/df7g19/7g11/eg41/eg41/6fffff7fffffffdg15/7fffff7fdg35/dfffffffffeg251",
  "/7g23/7fff7g25/7fff7g65/7f7g71/5fffff66g22/efef6fffffff66ef6g25/efefeg31/7g329/eeffff7",
  "g21/7ffffffffeefeg25/6fef7fffeg10/effeg33/df5fffffffffefeg11/7g27/dfffffdg13/eg15/dfff",
  "6g75/dfffffffffeg11/dfff7fdg135/efefffffffeg31/6fef4g17/efffffffdfffff7fffff"]

/-- Packed bitset 6 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask6 : Nat := sunMask% [
  "g29/eg41/efffffdg17/dg134/dg11/eg11/dffdg26/eg16/efffeg33/dg10/eeg40/dfdffffccg16/dfff",
  "ffffdfffdfdg30/deg70/dffffdg324/6fff6g10/7g55/cdffdfdg15/dffffdf7g19/7g16/eeg40/efffff",
  "eg11/eg18/6fffff7fffffffddg14/7fffffffdff7g29/eg33/dg258/7g79/dfdg12/7ff7ffff7g56/dg19",
  "/6g21/effeg38/efeefffeg170/ceffffffdffdg25/ddffdg12/eeg10/dddfffddfffdg112/6ffff7g17/7",
  "g10/eeg28/effffffeg11/eeg23/6f7fffff5fdf7fffffffffeffeceffffffcf67g29/cdfdfffffffffeef",
  "feeffffffdfdffddffffdg14/dfdg10/6feg44/dfdcfffffffffefffffffdffdffdfffffdg108/effeg21/",
  "ef6ffeeffeg32/defcfffeeeg14/dfdffddfffdffffff"]

/-- Packed bitset 7 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask7 : Nat := sunMask% [
  "ffffeg24/cg10/eg29/eeffffccg17/dg11/eg108/effeffffffffdffddg21/dddg28/cdeg15/dg14/dfdd",
  "fdffff7ff7f7fffdfdg15/7f7f7g31/ddfddfffdddfffffffffdfff5fdfffdddfdffddfdffefefffffffff",
  "dfdg12/defeffeg38/dfdg25/dfcffcefeefff7f7g15/ee7fff7e6fffff5g28/cg16/5d5ffffffffe4d6ff",
  "edg137/ceffee6fef6ffeg28/dfffcdffefefffffff7fffff5fffdeceefcddffff6fff6g10/7g53/cfcdfd",
  "ceeffffff5ffff5fffdff5fdf6efffffffffe6ffff7ffffdfdg12/efff66effdc4g27/dceefffcccffffff",
  "ffd5ddfffffdfff66fffddfd6g26/dff7fffffffcg32/eg14/dfffffffff6fcdfeffcg221/efeffff7ffff",
  "f7dfffffffffedfeffef67ffff6g27/edcfffefcefffffffff7f7ffffffffe55effefffffffefffffffffd",
  "fdg10/7fff6ff6g50/7dfdfffdg11/dfffffee6g21/e6feg38/eeeeffeeg15/7g15/e7ffffffff7ffffd5g",
  "14/efe6ffffecg32/dg20/dff4fffffcfffff7ffffff7f7fffff5ffffffff7fffff77fff7ffd5g27/ddffd",
  "dffdffffffff75d5f5ffffff55d57fddfdg15/dffdg22/ecg26/dffeg13/ddffdg14/dg114/ee6ff7ffffd",
  "5d5dffffffffcedfceefeeeffcccg28/cccdfdecfffffffdfddddffffffccccecefeg17/dfdfffffff7g10",
  "/eg34/dcffdfdcffffff7fdfdfffffffefffdcefdffcffffeg26/effefffffeg58/eefffffff6fee7ff7g1",
  "6/7cf4fd6eef6g33/eeefffecedg13/5ddfddcfcfdffffff"]

/-- Packed bitset 8 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask8 : Nat := sunMask% [
  "g29/eg40/eeffffeeg29/eg177/eg45/7g83/7g120/effefffffff7g18/eg372/eeeg59/eg39/efefffefe",
  "g422/efefffefeg27/eg137/eeg40/eeeefffeg31/e7g101/efffff7g83/7g93/eg324/efffffeg138/7ff",
  "ffff7g16/7efeg46/efeg14/7g16/"]

/-- Packed bitset 9 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask9 : Nat := sunMask% [
  "ffffeg24/cg40/eefffffdg17/dg11/eg220/7g26/7f7f7g32/dfdfffffdg14/7g18/efeg11/dg57/dfdg2",
  "5/dfcffcefeefff7f7g15/ee7fff7f7g34/cg16/5dg10/7dg142/dg41/dfffcfffefefffffff7fffff5fff",
  "dfdfffffdffff6fff6g10/7g53/cfdffdceeg15/dffdfdf7g10/efffff7g19/efff7g41/efefffffffff7g",
  "11/7g35/dff7g40/eg14/dg11/ddg226/eg26/effff77g32/efdfffefdeg21/dffffeg17/dg12/7fff7g60",
  "/dg11/dfffffee6g21/e6feg38/eeeefffeg31/e7ffffffff7ffffd5g17/7g59/dffffffffdfffff7fffff",
  "f7f7fffff5g14/77fff7g31/ddffdg12/7fd5f7g12/ddfdg15/dg53/dffeg13/ddg17/dg119/7fffff7g15",
  "/dg40/ddg12/dfdfddffffffdddg25/dfffffff7g45/dcffffdcffffff7g17/effffcg108/6fee7g19/7ff",
  "4fd7fff7g39/efedg15/dfddffdffffffff"]

/-- Packed bitset 10 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask10 : Nat := sunMask% [
  "ffffeg24/cg10/eg29/eeffffccg17/dg243/dg52/dfdffffdddg15/dfffffffdfffdfdg29/dg44/dg27/d",
  "ffffdffeg82/dddg10/dg225/6fff6g64/cfcffdceeg15/dffffdg38/eg41/efffffeg57/dff7fffffffcg",
  "47/dg264/dg12/7g29/dfffffdg45/dfdg75/dg17/efeg21/effeg38/eeeefffeg46/ddg23/cg53/dfffff",
  "fffdg43/dg28/ddffdg13/ddg11/dfffddg222/ef6fffffffdfdg10/eeffcffffffffcfeg29/ecg12/dfdf",
  "fdffffffdfdffdg22/dfffffff7g45/ddffffdcffffff7fffdg12/dfffffdg108/6fef7g19/7cfcff7fff7",
  "g33/eeefffecedg13/dffffdffffdffffff"]

/-- Packed bitset 11 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask11 : Nat := sunMask% [
  "g29/cg10/eg29/eefffffeg17/dg11/eg123/ddg52/cdeg15/dg90/dg36/dg29/dg77/eg26/eg70/eg295/",
  "cfdfffcfeg15/dg43/eg41/efffffeg11/dfffffdg11/dg38/eg374/7g106/dg45/effeg38/efeeffeg32/",
  "eg15/dg23/cg53/dg85/dg17/dg358/dg53/ddfffffeg22/dg47/eg59/eg34/eg46/eeeg31/"]

/-- Packed bitset 12 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask12 : Nat := sunMask% [
  "fb3fff5f1fff4a0fffffffffeaafffcc1g15/580fff6a2fff5f3fff480fff591ffff80fffffffff59ffffc",
  "87ffff99fff663fff551fff448fffffffffe6afffc41fff460fff440fffdd9fff6e2ffff53fff4c0fff440",
  "ffff54fff662ffffd1fffc45fff771fffeabfffffffffc88fffffffffeaffafcc9f8fdfdf9fcf8fafdf9fc",
  "ffaafafd9bffff8af8fff9f8ffa8f8feeefefdddfdfc8ff8ff99fff677fff511f3f482f1fffffffe22f2ff",
  "fffffcf0f0f400f3fffffff6aff3f51bf1f540f8f400f0ff00f0f66ff2f591f1fe45fff739fff623fffd3f",
  "f1fcb8f9fffffffe22f2f579fffffffff6f2f2ff22f6fffffffd33f1f424f0f420f0ff24f0f662f2f5b3f1",
  "fc25f0f731g10/93f1ff0ff3fffffffef2f2feebf8fe22f0fe46f6ff0ff4fea6f2ff13f1fe02f8fe82f8ff",
  "fff0ff62f2fffffffe07f0ff13fff6fffff5fff1f4fff5fffffffefff2f4fff0f4fff0f4fff2f5fff4f6ff",
  "f3fffffff5fff1f4fff0fffff2f7fff3f5fff1fcfff0f7ffffffb3ffff93f1fe82f1fffffffea2f2fec3f0",
  "ffaffffff2f3ff83f4ffb3f3fffffffec6f0fe8af2fffff0fefafaff93f1fe87f0ff93fff627fffd99f9f7",
  "33f3fffffffe22f2f44df4f620f0ff00f2f500f4feabfafffffff400f0f62af3ff00f0f773f3f59ff1ff25",
  "f0f711fffeabfffd17fff500fffffffffe22fff451fffffffff580fff5f0fff6affff513fff4f0fff44fff",
  "ff00ffff66fffd91fffc0g10/663ffff51f3g13/e77f2f5c1f0f46df8fc49f2fd51f4f6e3f2f753f1f441f",
  "0fff1f0ff45f4f66ff2f5f1f3fffffff755ffffabfff711f1fd00f1fffffffe62fff773f3f422f0f6a3f2f",
  "508fff7b3f3f513f1f622fff402f0ff11f1fffaf2f7bbf3fc0df0ff11fff6f3fff731f3f43ff1fffffffe7",
  "6f6f4f1f4f430f0ffffffff3ff6f6f2f2f533f1f430f0f630f0ff3ff0f672f2ffb3f3fe75f1f731fffffff",
  "ff715f1f622g15/4c1f1f421f1f400f3f580f5f6a2fffffffff400f1f404f1ff01fff662f3f591ffffffff",
  "f711fff6fffff5fff1fcfff9fffffffefff2f4fffff4fff5f4fff2f5fff4f6fff2f5fff1f4fff1fcfffcff",
  "fff0fffffffdfffffffff0f7fffff6a3ffff11fff500f1fffffffe22f2f443f0f422f0fc88faf500f4f6a2",
  "ffffbbfbfc00f2f444f4fffffff773f3fffffffc45f4f711fff623fff551f7f400f3fffffffe22f2f551ff",
  "fdf1f3f600f2f722fff6a2faf593f7fffffff444f6ff82f2f672f2f591f3fe25f2g223/667fff73bf3f6a2",
  "f3fffffffe62f3f673f2f622f2fe22f2fffffff6a2f2ffbffbf666f6f666f6ff66f6f663f2g13/733fff62",
  "3fffffffff511f1fffffffe2af2f461f1ff33f3f4f0f3f508fcfeaafaf513f1ff99fff400ffff00f0f662f",
  "2fd91f1fc05f0f791fff623fff511fffc00f9fffffffe22fafffffff420f0f400f2f500f4f6eaf2f71ff1f",
  "442f0f400f4ff00f8f772f2f591f1fc0ff0f711fff733fff531fff773g10/33fff575fff539fff533fff53",
  "ffff7b3fff533fff533fff575ffff35ffff73fff7b3fffdfdffffb9g15/4f0fffffffffefafff7f3f2ffff",
  "fff6fff2f5f0f4fffffff5f3f1f4f4f2f5f1f5fffcf0f6f2f2f5f1f1fdf7f1f7f3fff"]

/-- Packed bitset 13 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask13 : Nat := sunMask% [
  "ffffffff5g41/efffff7fffdg11/df5fffff6fffffffffdfffffdf7fffffdg123/dg11/efffeg13/dfdfef",
  "dfdfffffffffddg12/dfeffeefffffeffffdffffdg12/7ffffdddfffdfffdfffffffe6ffeg13/ef5g39/e7",
  "ffefddffdfef5ffff7ffffefffffdg18/66fefdg19/efefffffffdf7fffffffffdf6feff66fffe67g16/75",
  "g34/eg41/eg11/eeg27/dfffffdfffdfffffffefffefdfffefffffffcfffefdfffeg19/dfffcg17/dfdg19",
  "/7g15/eeeg57/efefefffffffff7g125/7fffd5g10/e6ffffd7g11/cffffdfcfffffffffdg18/77ffff76f",
  "ffffffffcg11/efffffff5g33/dfffffff5fcg21/7fcg13/df5g11/5g11/7ffffdg11/66ffff7g12/7ffff",
  "fcfffff7ffffdg11/ceffff77fffffeg11/dffff75g11/5fffdg12/77fffdg25/7fffdf7g11/dg10/7ffff",
  "ff7fffffdg16/d5ffff7g16/dg11/dddfffdf5fffff7g15/d57ffff7fffff77fffddg11/57g123/d5g16/d",
  "7g10/dddfffdf5fdfff7g15/dddfdffffffff77fffffffffdf5ffffddg47/7fffff7g11/7g11/7g11/7fff",
  "ff7g231/e6g22/e6g17/6g41/eg17/7ffffeg11/dfffdfffffffefefffdg17/dfcg11/7fdg21/6fefdf5fd",
  "fffffffff7g10/ddg16/eg17/cdfefffcg10/dffdffffffffdffdffeefffffefeffdffdffffffffddg145/",
  "eg11/efffdfcg11/dg27/dg15/"]

/-- Packed bitset 14 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask14 : Nat := sunMask% [
  "ffffffff7g41/efffff7fffdg11/df5g21/dfffffffdg135/efffeg13/dfdfffffdfffffffffdg13/dffff",
  "feg33/ddg77/7ffefffffffff5fffffffffeg24/67fefdg21/efffffffff7fffffffffdf7ffffe7g23/5g3",
  "4/eg41/eg11/eg28/dfffffdfffdfffffffefffefdfffefffffffdg73/7g16/eeg57/eg13/7g125/7fffd7",
  "g10/eeffffd7g47/77fffff7fffffffffdg11/efffffff7g41/5feg39/7g11/5g16/dg11/eeffff7g12/7g",
  "11/7ffffdg11/eeffff7g24/5g11/7fffdg13/7g29/7fffdf7g11/dg23/dg237/ddg28/dddg51/dfdfffff",
  "dg327/eg23/eg83/eg11/dg11/efefffdg19/dg11/7g25/eg15/7g10/dg17/eg17/dffffffcg22/dfffffe",
  "efffffffeg161/eg15/dfcg55/"]

/-- Packed bitset 15 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask15 : Nat := sunMask% [
  "ffffffff7g41/efffffffffdg11/df5g21/dg131/dg11/efffeg13/dfffffffdfffffffffddg14/effffff",
  "fffeffffdg106/dfffdg43/dg19/efefffffffdf7fffffffffdf6fffffffffe67g17/7g76/eg11/eeg27/d",
  "fffffdfffdg13/dg45/dg19/dg19/7g17/eg59/eg137/7ffff5g10/efffffd7g28/dg25/7fffffffffcg19",
  "/5g41/5fcg21/7fcg13/df5g11/7g16/dg12/6ffff7g24/7ffffdg11/ceg11/eg17/7g11/5fffdg13/7fff",
  "dg25/7fffdf7g11/dg10/7g12/dg237/d5g16/dg19/5fdg32/77g16/dg329/eg22/eg60/eg48/eg23/dg11",
  "/7fdg21/efefffffdfffffffff7g11/dg41/cg13/dg11/dfffffffffefefffffdg155/eg29/dg43/"]

/-- Packed bitset 16 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask16 : Nat := sunMask% [
  "g12/7g11/eeefffccg22/7g11/6ccfff5ddg16/dffffdffffffddfff6fffff7g17/eg11/6fffff6g23/6g1",
  "7/eg17/7g17/dfdg15/cdffffdfdfffcg17/ddfffffeeg15/eeeffffddg16/7g14/dg23/4ff6g14/7ff7ff",
  "5ff7dfdff6df4g17/5fffffffffdfffe6ffffd7g22/d7g28/d7ff5fe6ff4fd6ef4fffffffe6ff7g14/7dg1",
  "6/5g10/efeffffeffffefffffe4g17/dffffefeffffcg11/6eg142/dff5ffffffffeefeffcff6ffeg20/7f",
  "fffffffcef4fffff7fffffffffefeffdff5fffff7ffdffff67g10/77ff7g13/ccffef77df7ff4g22/75dff",
  "f76ff7ffffffff7ff7ffdff7fffdf7f75ffffeeffffd7ffff55g10/eeg16/5cg10/7fffffddffffefffff7",
  "6g17/dffffdg11/6g23/efffef5fff7f4fdfcfdg11/7fff7fffff7fffff4fffff6fffffffefff6fffdf7ff",
  "fffff7fdffffefffff7fffffddg10/eeffff7fffff6eg22/5ffffffeffffceg11/eg11/dffff7dfff7ffff",
  "ff7ffffd7ff5fffffffefff6f4fff4f47df4g13/7fff7f5fff5ff7df4f7fff4fffffffe7ff6fffff7fffdf",
  "ff77g16/7g23/7fff7g13/7g11/7fff7f7fff7g11/7g13/7g11/5fffffffffdg11/7f5fffff5fff5f5g11/",
  "7fff7f5fff5fffffffdfffdg25/7fffff6efffff7ffff55ff5fffffffeeefff66ff7f46ef4g25/e6ef6fdc",
  "efcg19/dffffffdg328/eeffff7g17/eeef7fffffffeeefeffeg10/7fff7fffffff6eef6f7fef6ffffffff",
  "eff6g33/df5fffffffffef6fffff5fffff7g27/dfffffcg11/ef6g15/dfff6fffff5g35/4g21/df6fefdfd",
  "fffdfffffffffefffffdfdfdfffff7g127/dg11/efffffffeg29/5fffcf6fffff7fffffffffef6fffff5g1",
  "3/"]

/-- Packed bitset 17 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask17 : Nat := sunMask% [
  "g31/eg64/dffffffdg124/dfdg15/dg11/dg17/ddg22/eeeffffdg59/7g17/7ffdg29/dg19/d7g22/dg29/",
  "d7g10/deefefffffffe6g95/eg11/eeg155/effffeg54/efeg134/7ffffd5g10/eg17/dcg16/ddg34/dg87",
  "/eg15/dg22/7fffffddg11/effff7g29/5g11/ceg11/eg28/7ffffdg17/dg29/dg24/7g12/dg237/d5g58/",
  "ddg29/dg329/eg22/eg18/eg41/eg36/dfdfffffffffeg59/efeg83/dg11/dfffffffffefffffffdg135/d",
  "g19/eg29/dg23/efffffdg13/"]

/-- Packed bitset 18 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask18 : Nat := sunMask% [
  "g24/eeffffceg22/7g11/6cg64/eg59/eg35/dfdg15/cg36/eeg15/eeg89/7dfdffedfcg32/6fffff7g22/",
  "d7g35/7ffffd6efefffffffe6g88/efeffffeg11/6eg154/eefeffeg35/eeg17/efeg128/efffff7ffff77",
  "g10/eeg28/7g17/76g34/7g23/efffef7g53/efffeg26/7fffffdg17/7g41/cg34/7ffffff7fffff7ffdg1",
  "3/5g23/7g12/7ffdf7fffdffffffff7g16/7g17/7g41/7g17/7g29/7g21/dg13/5g23/7g17/dfffdg25/7f",
  "ffff7eg22/efefff6g35/eeeffffeffeg356/effff7g59/6fefff7feg10/effeg33/dfdfffffffffefeg39",
  "/dfffffdg13/eg85/efefdfffffdfffffffffefffffdg149/efffffffeg33/cg19/eg19/"]

/-- Packed bitset 19 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask19 : Nat := sunMask% [
  "4f020ff902ff11731ff0060f00023f42422fffffff1f171fffaa8f577f5f444f4fa0820f500a0fffffff44",
  "466f0f025f0f0a2f0903ff20ff010ff2f151f311f0f20100f22f42f221ffffff11ff11fff39113fb1144f6",
  "45f4f645d8fa99ffffff01f22100f6192fff2309f381f117f51106f511571700068521f66f420625ffffff",
  "111f15ff4f05133f154446cf222efd509e85ffffff4446750006350ffe25098785fffffff3c6f5ff7733f0",
  "4705fffffff26623ffffffffd71fff4603f77f11fff645f85601f85e0ffffffff15731f04611ff4e65f9df",
  "8f0052619173f1ffffff01526100522f525221g15/a23537bb146d677205221505a21ffffff00523122f27",
  "1ffffff0f53e12af6fb2fa6f3ffffff62a6f333bffffbeefbffffff33f7f3ffaef773fff367e6f72fa6fbf",
  "aaeffffffff22aff3ffffff2fbef32bf7f3fbdb990302f11f53110a020102022f464fe5ffffff931711ff4",
  "f05333b11ffffff220201522a0fffffff06122fffffff1f0f212b078bf262333373f3337f33eaeefb226b2",
  "f626ff3g14/7263337f3bffffffaaeeab726a23ffffff2262a322ff332f6e233b73b303f209831af113731",
  "10212f113173f421a21ffffff1b3719ff1201133b91c656452612f1733b11ffffff131221023213ff3a230",
  "b13818012f1f11af1115351ffffff82126f53f3f1ffffff191751ff124f1bfb51445645a89ac9723a67fff",
  "fff6f5665c456550f9a6ffdf7c52f42030f06f31fd31fffffff2f0f2f5f533bffffff9fff9bff02031f3bf",
  "36f6667ffffff5f0a03ffffff0f02272f223f6f6ef70f038b644f55654ff5755f55654f5ff44fff776f75f",
  "fffff777f77ffdf557f7f5feccfdd644f57744ff5fffffff4cf75666f556f6f7fff4ffd501285ffffff115",
  "391101f815656ef5212b1g18/333b915457cf309281589b81ffffff10b2a115f391bf9ab93b33a38f1205f",
  "f43f51f53950f02051f222f4f0f65ffffff9f9f9fff02051f3b154f46452f02055f0a0fffffff0f02f58f8",
  "afd4f0a670f038df513f1b99bf91153111113111f133f531331fffffff7575dff3373f33b1555575d71131",
  "3511b11ffffff3b333f1133119f9bb9591391400201ffffff555f55888e8900022f464e65ffffff111719f",
  "f0201133b11ffffff20020f544f65ffffff13533fc8aa990f0a21090383g216/44466fc546ff77777f5d57",
  "7f6466eg13/575f7fff577f777f7f55d77f65c66f54ff7g13/555f7fcf4e6fcd47ef66f66763f2ff73f333",
  "73ff336ff22f62f223ffffff73f733fff223ffffffeeffef62f62f76ff67fffffff2f2237ff333ffffff6b",
  "f3bf8f0201ffffff9f531f8f0a418f032g13/dff711ff02f1bf3b33cf6645af0221df0b09ffffff9f8f23f",
  "fff11ffffff8f03a1af8a99cf8af9bffbbb8f8a99cf8afffffab9ffffff9f9f99ff8ab99fbbb9effeddefc",
  "edddffa99ffffffffcefd9ffa998ffab99f9fd9f00611f10ff1f1f73ff88e9bf4f63ff2f633fffffff557d",
  "5ff0615ff7f19f456d5f00611f05e13fffffff88ebff21613ff0e31f90fd1ff0201ff8af9ffff55ff0a89f",
  "f06ffff8fa9ffffffff1711ff4645ff7ff5ff4645ff4647fffa2bfffffffffea9ff0211ff8aa9ff0381"]

/-- Packed bitset 20 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask20 : Nat := sunMask% [
  "f020ff102ff11731ff0020f00023f42022fffffff1f171fffaa8f577f5f444f4f20020f500a0fffffff444",
  "66f0f021f0f0a2f0903ff00ff010ff2f111f311f0f20100f22f42f221ffffff11f711fff31113fb1144f64",
  "5f4f645d8fa99ffffff01f22100f2112fff2309f381f117f51106f511571700060521f62f420625ffffff1",
  "11f15ff0f05133f1544464f2226f5501e05ffffff4446750006350ffe25090785fffffff346f1ff7733f04",
  "701fffffff26623ffffffff571fff4603f37f11fff645f05601f05e0ffffffff15731f04611ff4e65f9df8",
  "f0052211173f1ffffff01522100522f525221g14/7223137b31465677205221505a21ffffff00523122f23",
  "1ffffff0b53a122f6f32fa6f3ffffff22a6f333bffffbaefbffffff33f7f3ffa6f333bff367e6f72fa6f3f",
  "aaefbffffff22aff3ffffff2fbef32bf7f3fb9b990302f11f531102020102022f464f65ffffff131711ff0",
  "f01333b11ffffff220201522a0fffffff02122fffffff1f0f212b0383f262333373f3337f33aaeafb22632",
  "f626ff3g14/7223337f33ffffffaaeaab726a23ffffff22622322ff332f6a233b73b303f2010312f113731",
  "10212f113133f421221ffffff133711ff1201133b114656452212f1733b11ffffff131221023213ff3a230",
  "b13810012f1f112f1115351ffffff02126f53f371ffffff111751ff124f13fb51445645a89ac9723a63fff",
  "fff6f56654456550f1a6ffdf7c50f02030f02f31f531fffffff2f0f2f5f1333ffffff9fff9bff02031f3bf",
  "36f6667ffffff5f0a03ffffff0f02232f223f6f6ef70f0383644f55654ff5755f55654f57f44fff776f75f",
  "fffff777f77ff5f55777f5feccfdd644f57744ff5fffffff44f75666f556f6f7fff4ff5101281ffffff115",
  "391101f815656ef5212b1g18/333b915457cf301281501b81ffffff1032a111f391bf9ab93b33a30f1205f",
  "f03f51f53150f02051f222f4f0f25ffffff9f9f9fff02051f3b154f46452f02055f0a0fffffff0f02f58f8",
  "afd0f0a270f0385f113f1b99bf91153111113111f133f531331fffffff75755ff3333f33b1155575531131",
  "3511b11ffffff33333f1133119f9bb9191391000201ffffff555f55888a8900022f464665ffffff111711f",
  "f0201133b11ffffff20020f544f65ffffff13133f88aa990f0a21090383g216/44466f4546ff77777f5557",
  "7f64666g13/57577fff577f777f7f55577f65466f54ff7g13/555f7f4f4e6f4d47ef66f66763f2ff73f333",
  "73ff336ff22f62f223ffffff73f733fff223ffffffeeffef62f22f76ff67fffffff2f2237ff333ffffff6b",
  "f3bf8f0201ffffff9f531f8f02018f032g13/9ff711ff02f1bf3b33cf6645af0221df0b01ffffff9f0f23f",
  "fff11ffffff8f03a18f8a998f8af9bffbbb8f8a998f8abffffab9ffffff9f9f99ff8ab99fbbb9effeddefc",
  "edddffa99ffffffffcefd9ffa998ffab99f9f99f00611f10ff1f1f73ff88e9bf0f63ff2f633fffffff5575",
  "5ff0611ff3f11f45655f00611f01e13fffffff88ebff21613ff0e31f90791ff0201ff8af9fff755ff0201f",
  "f02ffff8fa9ffffffff1711ff4645ff7ff5ff4645ff4647fffa23fffffffffaa9ff0211ff8aa9ff0381"]

/-- Packed bitset 21 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask21 : Nat := sunMask% [
  "fff7fffd56ff7777ffffffffeefeffc6ffeg19/5fffdfffffffe4dfcg19/5f57df4f7effddg118/ddceffd",
  "fdg12/eefcfffeg19/dg12/eefffdcdeefffffffeefeffdddfffeffeg15/7e6g21/6ffeg21/7g10/edfcff",
  "e5ecg15/57dffffefffffffff6f7ffd5f7g17/7efd7g34/e4ffefd47fefffffffee77fffff7ffffffffdff",
  "ffffef6ff7ff6g44/7g11/6feffffefeffffffffeeefffffffff6g17/5f46ff5f57dfffffffff66ff4fffe",
  "g19/7f7fdfffffffffcfef5f6eg11/6efffffff5f4feffff7fff6eg22/eefeff6g24/7g10/eefeff77eeff",
  "fffffffeeefffffffff6eeffff7fff7f6ffd77eff777g10/777ff46ffeg19/dg11/77dfff77g12/7fef5ff",
  "7ffff7eef5ffffffefffff55ffff55fffffffffe67fff57g22/5g11/ecdfff76g10/ef7fffdd5fff4fdg12",
  "/6ff5ff6ffdfdfdfffffff6f7fef5g23/5f7g15/5f5ecfffffffef76ef7f77g15/6efff776fff7d5fdffff",
  "ffff66fff77g22/7f7fdfffffff6feffffecg10/eefffffffdf6feg10/7feffffffff5577dfffffff76fee",
  "f5g23/7f7fdfffffff74dfcf7cdfcffffffffef6ffddf7ffffdeff7ff7g10/77ff7f77ffffffff7ff7g26/",
  "7f7fffffffff7fffff7f7g11/77ffffffff7f7fff7ff7fff7f7fffddfffffdfdfffffff7f77ff57g24/7fd",
  "fffffff75dfdfdddfdg13/ddffdfffffff5dfffffee7ffffffff575fdfffffff66efef4g23/5f7ffffffff",
  "fe6efffdccfefffffffff7g346/6f6ff7ff6ff77f7ffffffff6ff7eg37/66ffef7fffeffffffffef6ef7g1",
  "1/7fffffffefffffffffdf5fdfffffffef6feg39/cfffdf4fcg25/dfffffffeeffffceg17/eg38/efefdff",
  "fffdfffffffffeeffffffdfeffefffffffffefeffffeg16/efefffeg26/dffffffffecfdffeffdffffffff",
  "eeeffffdfdfffceg34/e6ffffffeg33/cffffffeeg11/efffffdfffeeeffff7ff"]

/-- Packed bitset 22 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask22 : Nat := sunMask% [
  "fff7fffff6ff77f7ffffffffeefeffc6g22/7g11/e4g28/eg133/dg52/eeg16/eg29/7e7g58/dfdffedfcg",
  "61/dg39/efdeffeg32/ef6g62/efeffffefefffffffffeefffffffffeg144/eeffff6g35/eefeg15/eeeg1",
  "1/effffffff7fffffffefff7g54/dfff7g17/dfffffffffeffffffffefffff7fffff5g10/e6ffffd7g22/7",
  "g11/edffff7eg22/eg17/7ff6g14/6fffeg25/7g19/deffffffffeff6ef7g24/7effffddg10/6effff7g36",
  "/effffeg12/eg22/7g11/7f7dfffffff77ffff5g23/7g12/7dfdf7fffdg10/7g10/dg21/7g41/7g17/7g38",
  "/7g12/dfffffff7ff7ff5g41/dfffdg13/dg18/ef7g20/66efef4g35/e6efffdcefeg356/ef7ff7ff6g56/",
  "6fffef7g12/ef6ef7g29/dfdfffffffffefefeg39/cfffdfcg36/effffeeg17/eg48/dfffffffffeefffff",
  "fffeg145/e6ffffffeg33/cg19/eg19/"]

/-- Packed bitset 23 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask23 : Nat := sunMask% [
  "ffffffff7g16/efffff6g35/4g22/dfffffdf7ffffdg124/dg15/efdg43/dfefffffffeffffffdg23/7g60",
  "/dfdg21/dfdg19/d7g22/dg36/6ffffdf7fefffffffee7g22/eg66/effffeg11/eefffffffffeg17/dffff",
  "fdfffdg13/cfffeg61/dfffeffffffffeg23/eeffffeg24/7g10/eeg17/eg11/7feg37/ceg58/dg18/efff",
  "ff75ffff5g10/e6ffffd7g35/ddg17/7fffffffffcg35/ef7feg27/7g17/5fcfffffffefffeg20/eg23/66",
  "ffff7g24/7g11/effffeeg11/eg33/dg12/7ffffdg25/7g10/7dfffffdg23/dg226/eg10/d7ffdfffffffe",
  "6efefcg36/6eg364/eg22/eg42/eg17/eg34/dfffdfffffffefefeg39/dfffff4g41/dg59/efdfffffdfff",
  "ffffffefffffffdg155/eg33/cg25/dg13/"]

/-- Packed bitset 24 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask24 : Nat := sunMask% [
  "ffffffff7g15/efffffcg23/dg35/dfffffcf7g144/eefffffeg41/eg10/eg11/eg17/7g58/dg24/7g20/d",
  "g21/efdg45/eg34/6g64/effffffeg20/eg17/dfdfffdg13/7effcg25/7g11/dffffffeg11/effffffffdf",
  "dg35/eg29/7g11/eg17/eeg10/7feg10/eg26/cg23/dg35/dg25/5g17/7fffdg23/dg13/dg27/cfdg33/ef",
  "ffeg25/dg21/eg57/eg29/7g11/efffffeg11/efffffffdg25/dff7g40/7g11/dg21/dff7ffffdg24/7g40",
  "/7g17/7g12/7g10/7g120/7ffffffffdfffdfffffffefefeg406/7fffff7fffff7ffffffffeff7g59/6g44",
  "/efefeg39/efffff6g36/effffdg18/eg59/effffffdffffeg76/dg29/dg36/7g40/dg30/effffffff"]

/-- Packed bitset 25 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask25 : Nat := sunMask% [
  "fff7g11/7ffffffffeffeffcg39/eg19/dfffffcg128/eg17/eeg87/eeg24/eg33/dg69/dg45/eg25/dfff",
  "fffffeg62/efeffffffeg10/efffffffffeg145/efeg27/7g11/efefff7eefffffffffefefffffffff6feg",
  "10/7ffff7eg16/77g40/dfff7g15/efdg11/dg31/7fffdg23/7g11/efdfff7g23/4fdg33/eg109/7g29/7g",
  "75/7g29/7f7fffffffff7fdg21/dfffffffdg21/7g11/7g31/7fffffffff7fffff7f7g21/7f7g119/e7g20",
  "/6fefef4g404/7ff7ff6fffff7g50/6fffef7g15/eg21/eg21/ef6feg39/efffff6g36/efffffeg17/eg68",
  "/eg145/eg41/cffffffeg22/efffffffff"]

/-- Packed bitset 26 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask26 : Nat := sunMask% [
  "ff7ffffdfffff7g10/dcefffd6ffefffffffdfdfffffefefdf7fdfdf4ffffccfffd55fdffffffff66fefdf",
  "ffdfdffffffdg124/dg11/edfeeg13/ddg10/dfffffdffeg20/effefffdffffeffeg15/7f7f7fff7g15/ef",
  "feg10/7dfff77efff7fd7fff7c7fc5ff7g13/7f7fffc57d7fffff7ffffffef76g20/d476efdg20/eefffff",
  "ffc6d6fffcfff7dd7efffffffff777ffeef6ffffffffef77f7g43/7f7ffffeeffffffffe7f6ffffeffffef",
  "effffffffeeefffffffffeffeffeff7ffffffffdfffffdfffdfffffffcf7eefcfffe7ffffffdf5fdfff5fe",
  "fff7fd7ffffffff5ffffffedfffffffeffeefffffffdf5ff7effffffee6f7fff7f7g12/eeeg23/76efff7g",
  "10/eeg15/efeeffeefff7ef7ef7ffffffeffeg20/dfffffceg22/dfffffeefeg26/cefeffffffffefffffe",
  "ffffff5fffff5g10/c6ffffd7g22/dffffff4dffffcdfffff7fffffffffef7fffffffffcffffffdffffef6",
  "7f7fff7f7g12/ef6feg21/46cfdf7ff7efeeefffffffdffedg25/ef67fff76g22/ceffff7g12/7fffffdff",
  "fff7fdffffffffc4ff7f44g11/efffffffffefffffff7ffffff6f7ffffffdff7fffffffff776ffd7fff7g2",
  "0/7ff7df57ffffdff7dfdg10/7ffffdff7ffffdeg225/e67ffffffffd5ffdfffffffc4efeg13/d557dfff5",
  "7dfff7g10/c4g16/77fffeeeeffffffffedeg327/e6f7f7f7f7fff7g10/eff6g23/6ffffffffeefffffeg1",
  "7/ef6g14/efffffef66ffffffffdfffdfffffffcfe7g17/7dfff57ffffffffcf67cffffff7ff6g11/efeff",
  "fffd7ffffffef6ff7ffeeg22/eeg16/dfdfffcg12/edfffefffffffdfffffffffeeffffffdg14/7fff7g19",
  "/7f7fff7fff7fffffff757ffff57ffff7ffff75g10/75g17/77ffffdfffff7g29/77ffffffefffffffff77",
  "ffffdecfff7fffff57d7ff5ff7fffeg16/56dg10/7f7"]

/-- Packed bitset 27 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask27 : Nat := sunMask% [
  "g25/eeffffeg18/efffff7fffdffffffceg21/dfffffdffffffdg124/dg11/efffeg31/dg30/dg72/7g35/",
  "dfdg39/7fffdg21/efffffffc6g10/df7g11/7g82/7ffffffeffffeg11/eeg27/dfffffdfffdfffffffeff",
  "fefcfffeg17/eg23/dg19/dg12/eg22/eeeg23/7feg14/eeg15/efefffffffffef7g130/5g10/e6ffffd7g",
  "29/cfffffcg18/7fffffffffcg35/ef7feg21/5fcfffffffefffeg11/dg32/7g23/eeffff7g18/dfffff7g",
  "10/eeffffceg11/efffffffffeg23/dg12/77fffdg25/7fffdf7g11/dg23/dg237/d7g36/5fdfff7g46/dg",
  "329/eg22/eg36/efffffeg17/eg34/dg11/efeg23/5fffffffffcf6fcfffffffff6g19/dg63/cg13/dfffe",
  "fffffffdfffffffffefffffffdg87/dg23/dg43/eg29/dg29/dg13/"]

/-- Packed bitset 28 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask28 : Nat := sunMask% [
  "ff7g47/efffff7fffdg29/dfffffdg143/edffeg13/dg17/dg30/dffffeg67/7g28/7fffffd5g15/ef7g21",
  "/d67fefdg21/effffffff7g10/df7g29/7g53/eg10/7g11/eg11/eg28/dfffffdfffdfffffffcfffefcfff",
  "eg11/dg49/dg12/eg22/eeg24/7feg31/eg13/7g130/5g10/ceffffd7g29/5dg23/7fffffffffcg11/ef7g",
  "21/ef7feg21/5fcfffffffeg43/7fffff6g23/eg17/7g11/7g17/eg29/7g15/dg13/7g29/7fffdfdffffff",
  "fffdfdg10/7ffffdfffffffdg237/ddg10/ddg16/dddfdg39/7g345/e6g22/eg60/eg22/ef6fffffffffdg",
  "11/cfeg23/5fffffffffcf6g25/efffffdfffffffff7fffffeg23/eg19/dfffcg43/dg14/7g23/7fffff7g",
  "11/77g29/dg23/dfffff7g53/dfcfffffffff5g29/5g15/"]

/-- Packed bitset 29 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask29 : Nat := sunMask% [
  "ff7g31/eg15/efffff7g28/effeg151/efffeg31/dg35/eg42/eg35/dg23/eg18/7g23/7fefdg30/eg10/d",
  "f7g15/eg11/eg55/eg22/eg10/eeg16/eg17/dfffdfffffffefffefcfffeg49/efffefffffffdg12/eg22/",
  "eeg58/efffffefffffeg132/dg16/dg30/cdffffdffffff7fffffffffeg11/cg35/efffeg21/dfdfffffff",
  "efffefffffffdg37/eg23/eg29/7g11/7fffff6g45/dg13/7g29/7fffdfdg27/dfffffffdg241/dg33/5fd",
  "g380/eg22/eg36/eg23/eg16/eg17/dg11/eg35/cf6fcfffffffff6g19/dfffffffeg99/dg63/dg47/dg35",
  "/7g23/dfdfffffffff7fffff7g39/"]

/-- Packed bitset 30 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask30 : Nat := sunMask% [
  "ff7g27/dg23/df7g10/ccg16/eefffdfffffdffffffdg124/dg11/effeeg25/dg29/effeffffffffeffeg2",
  "3/7g34/7g16/d5g24/7g16/76g22/76efdg36/cffffdf7eg11/7fffff7ffffffffeff7g70/effffefeffff",
  "fffffeg10/effeffeff7g14/dfffdfffffffeffeefcfffeg15/5fffff7fdfffffffff5ffffffeffffffffe",
  "ffeefffffffdfdg10/eg22/eeg41/eg16/eg11/eg14/eg26/ceg22/dg35/dg11/eg18/dg11/7ffffd7g22/",
  "dg12/cdg15/eg11/cffffffdg28/efffeg21/dfdfdg17/dfffdg33/eg23/eg23/dfffff7g11/6fffffeg11",
  "/eg33/dff7g11/7g28/7g11/dg21/dff7ffffdg226/eg10/dfffdfffffffe6efeg21/5fdg14/eeg364/6f7",
  "g20/eff7g39/eg17/ef6g14/efffffff66ffffffffdg11/eff7g46/6g19/dfffffffeffffffffeg23/eg22",
  "/dg25/dg10/effffffdg111/dg36/7g40/dg36/7ff"]

/-- Packed bitset 31 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask31 : Nat := sunMask% [
  "ff6feg15/4fffff7fffefffeg21/7fdfef6fdfffdg15/efefefefffdfef7fffeg125/dfffffcff6fdeff6e",
  "fcfffeg19/dffffddff6fffffffdg21/6ffeffeg23/7ffff57fdg26/dffffffffdffffffff5ffdg15/7fff",
  "ff7g16/76eg13/cf56edff76efdfffedg35/dff7eg11/7ffeff6ffffffffcfffeg19/efe7g41/7g10/eeg2",
  "0/effeffeg17/dffffdcf4fedef6eefcfffedg14/dfffff7fddffffffff4ffdff6effffffffeffeeffffff",
  "fdfdffdg24/efffffeg59/efffffefffffeg14/effffffffdffffdcffefdffffffcg23/dffffdcffefdfff",
  "ffdg18/effeffffffffcffffffffeg11/7g10/7fffdg23/dfffffff76cfffffffff7effffffffeffeeffff",
  "fffcfdeffffffcfffffefffffffdfffdfffffffefffeg21/dfdfffffffeffeeg31/effeg10/6g15/ef4fff",
  "ffeffffffffdg14/dfdfff7g11/4fffff6g11/eg11/7g12/7ffffffffdff7fdffffffff77fffffffdg20/7",
  "ffddfffffffdffdg18/dff7ffffdffdg21/7fdffc7eg11/eg29/edffcffdffeg11/e7g10/dfffffffeg112",
  "/6eg11/ddcfcfedef6feg21/dfdg37/cffedg232/6eg10/7ffdff7g38/dff7g26/dfffffdffeffcfffefff",
  "f7eg10/7ffffffffeff6efefffeg29/eg22/6eg13/efffffff77ffffffffdff7dfdf5fdfef7feg31/cf66f",
  "dfffffdff6g27/cfffeffffeg16/dedg27/dg17/dg18/efffffedffffeffffffdffffeg16/cefffffeg22/",
  "dg14/dffdffdfffeg10/eeg10/defdfffffffffeg16/dfdfff77fffffffdg14/dfdfffffffff7effff5g24",
  "/eg12/df"]

/-- Packed bitset 32 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask32 : Nat := sunMask% [
  "ff7g55/dg27/efffffffdfff7g129/dg11/effeeg25/dg38/effeffeg23/7g52/5g18/7fffff7g41/eefdg",
  "44/eg14/effeffffffffdg80/eg20/effeg20/dg17/dg25/7g11/5fffff7g21/dfdg99/efffffeg14/eg26",
  "/cg23/dg35/effeffffffffdg31/7fffdg23/dg41/cfdg21/dfffdfffffffefffeg81/eg23/eg29/7g11/6",
  "fffff6g11/eg33/dff7g11/7g28/7g11/dg21/dff7ffffdg228/7g12/dfffffffefefeg61/effeg341/7g1",
  "1/7ffffffffeff6eg58/6g22/77g20/ef7g47/6g36/eg83/efffffedffffeg11/eg23/eg47/eg10/eeg10/",
  "deg34/77g40/5g24/eg14/"]

/-- Packed bitset 33 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask33 : Nat := sunMask% [
  "ff7g17/cg13/eg21/7fdfff6fffffdg19/efffffdg142/eg32/dfffffdffeg32/effeg23/7ffffdg66/7ff",
  "fff7g16/76g14/cfdeefffffffdg43/7eg11/7ffeff6ffffffffcg23/efeg42/7g11/eg23/effeg17/dfff",
  "ffdg11/dg25/7fdfffffffff7fffff7g21/dg29/eg71/efffffeg14/eg14/effeffffffffcg23/dfffffdf",
  "feg26/effeffffffffcg35/dg23/dfffffffffcfffffffff7g13/efffffffcfdg59/dfdfffffffeffeeg45",
  "/eg15/efeg35/7g11/7fffff6g36/7ffffffffdff7g40/7fffdfffffffdg21/dff7ffffdg29/dg47/dg150",
  "/7g12/dfdfdg29/dfdg382/7g26/eg56/6g14/eg17/dfffffdfdfdg37/cf66g10/6g27/effffffffeg83/e",
  "ffffffdffffeg11/eg16/cg29/dg24/eg11/eg10/deg30/dg27/dfdg15/5g24/eg14/"]

/-- Packed bitset 34 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask34 : Nat := sunMask% [
  "ff6g17/dg37/dfffffffffdg21/efffdfeg142/dg30/dffffdg11/dg21/7fffffeg23/7ffffdffdg63/7ff",
  "fff7g32/dfdfffffffffdg44/eg14/effeffffffffdg79/eg45/dfffffdg49/7fffff7g21/dg122/eg13/d",
  "g12/cg23/dffffdg11/dg18/effeffffffffdffffffffeg11/7g14/dg23/dg20/eg11/effffffffcffefff",
  "fffdg13/dfffdg79/effeg10/6g32/dg20/7g11/5fffff7g45/dff7fdg17/dg20/7ffdffffffffdffdg18/",
  "dff7ffffdffdg23/dffdg47/dfffffeg23/dg120/6g13/ddffffdg69/eg233/6g11/7ffdg71/dfffffdffe",
  "g11/7g11/7g14/efffeg52/6g35/7g58/6g55/dg64/efffffedffffeffffffdffffeg16/dg50/dfffeg11/",
  "eg10/dffdg41/dg32/5g37/df"]

/-- Packed bitset 35 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask35 : Nat := sunMask% [
  "ffefeg81/efffefffffeg137/dffffdffffffdg23/dg16/dg51/7ffff77fdg44/5ffdg21/7g32/dg11/dff",
  "feg40/eg14/effeffffffffdg79/eg45/dfffffdg11/dg37/5fffff7g21/dfdg99/efffffeg14/eg13/ddf",
  "fffdffffffcg23/dffffdg11/dg18/effeg44/dg23/dg41/cfdfffffffdfffffefffffffdfffdg93/eg17/",
  "7g35/7g11/6fffff7g11/eg33/dff7g40/7ffdffffffffdffdg18/dff7ffffdffdg21/7fffff7g46/effff",
  "feg144/7g13/ddffffdg66/dffeg342/eg25/efffeg88/7ffff7g53/6g55/dg45/dg25/dg11/dffffeg64/",
  "dffdfffeg22/dffdg74/5g37/df"]

/-- Packed bitset 36 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask36 : Nat := sunMask% [
  "ffefefff7fffbfffffff3fdg35/dfffffffffefeg13/cfcfefcfffdf8f2fffbg124/dffff5ffff7ffffff7",
  "ffff77g24/dg11/dg16/7dfff77ffffffdg15/effffffbg16/eag33/dffdg21/ebfffffedffff9fffffffd",
  "ffffdffffffdffffdeffeefdfdeedg18/dffffdg15/eeg12/deffeffffffffdffffdfffefb2ffffbffffff",
  "7fbffbffffffffeefbg18/7g11/6fefffffeeffffffffbfafffffffff2fbffbbffffbffffff7f57fddff7f",
  "f5f7fffff66ffff4ffdg20/7ffdffffffff6fff7f6eg20/5fcffdffffffffe2fbg18/7f6feg25/3f7f3bff",
  "ffffefefef7f6a2fffffffafefffffff3fef6f6g10/2af8f5ffffffb1f9ff7ff7f777f4ffag20/9ffb9fff",
  "ffff6fdfff7f7f3fffffff9fffafeffedfffffff9ffb9fffbffbfffff9g14/7f7f5ffffdg18/1fff7fffff",
  "ffeffffd7fffefffffffefdf6dffffff0f9g12/bafdfffffdffb9fffffffefffefdfdbbg21/bg19/afffff",
  "ffff9fag21/eg15/7f7fdfff6fff7fff7dg18/7f7fffffffff6f6f7f7feg11/cfffffffdf6fef7ffffffdg",
  "12/5ff7ff5ffffd7ff7g26/7f7ffdffffff7fdffdg18/dff7ffffdffdfffffffff7ffffffff3ff7ff7ff77",
  "f7ff7ffffbg23/bb3fffffff7fff7f7fbb3fffffffbg11/7fffffbfffbg111/a3afffffff5fffdfffffff6",
  "f6f6f4f6e6dg52/bfcffe9g340/eef6ffafffffb7f7fff7g43/6fff6f7fffeg11/6g22/7bbfffffffff77f",
  "ff7f7fef6f6g25/bfffbbffffffff6fffff6f6g25/bfffbbffffffffdg13/dg71/dg11/dffffefffffff9f",
  "fffffffbf9g10/ebbg22/99ffffffffdffdfffebfffffffff9fbfffffdfffcfb9ffffddfff6ffff9afdg10",
  "/9bfff6ffffbfbbg32/dffffffa3g16/ebfff9fb9fffb9b"]

/-- Packed bitset 37 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask37 : Nat := sunMask% [
  "ffffeg17/dg35/dg11/eg17/eg198/dg29/dg15/eg23/eeg33/dg24/effffffedffffdg29/efffffeg41/e",
  "g147/77g16/66fffffffdg23/dffffffff7fffff6eg22/cffdg32/eg47/7eeg21/6feg10/6efff7g17/77f",
  "ffffeg34/dfffff7g13/effffeg40/7ffffffffdg40/eg11/efffffffffdg185/7g38/dg23/dfff7g31/df",
  "fffffffdffdg21/7ffffdffdg33/7g190/e7eg11/dfffffffff6fefffffedg399/eeffffeg60/eg17/eg45",
  "/6feg39/6fffff6feg53/dg83/dffffeg18/dg35/ddffffffffdffdg26/cffdffffddfff6fffffeg58/dff",
  "ffffeg17/efffffffdffffff"]

/-- Packed bitset 38 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask38 : Nat := sunMask% [
  "g58/dfffffffffeg15/efefffcfffdfcf7g293/dg24/eg41/eefdg23/dg20/eeg13/effeffffffffdg80/e",
  "g20/eg23/dg13/6eg28/7g11/6fffff6eg20/dfdg11/e6g22/eg29/7g11/efffff7eefffffffefefffffff",
  "ffef7feg10/6g23/7ffcg23/dg35/effeffffffffdg31/7fffdg23/dg21/efffffffeg11/cfdg13/efffff",
  "ffdfffdfffffffefffefdg45/eg33/eg23/eg29/7g11/6fffffeg11/eg33/dff7g11/7g28/7g11/dg21/df",
  "f7ffffdg24/7g202/e7efffffffdfffdfffffffefefeg61/effeg342/eg71/eg34/7g11/7ffffffffef7g4",
  "7/6feg125/dg11/dffffeg64/dffffffeg22/dg36/7g40/dg24/effffdfffffffdf"]

/-- Packed bitset 39 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask39 : Nat := sunMask% [
  "ffffeg85/efffffeg190/dg29/dg74/dffdg21/eg32/dg11/dfffeg19/dg20/eg14/effeffffffffdg79/e",
  "g45/dfffffdf7g47/7fffff7g21/dfdg105/efffeg10/6g12/dfdff7ffffffffcg23/dfffdfffffffffdff",
  "fff7g15/effeg12/dg31/dg23/dg41/cfdg13/efffffffdfffdg13/dg79/eg17/7g35/7g11/6g17/eg33/d",
  "g43/7ffdffffffffdffdg18/dff7ffffdffdg27/7g197/7eg11/dg73/cffedg341/eg123/7g53/6g55/dg7",
  "1/dg11/dffffeg55/dffffffffdffdfffeg22/dffdfffffffff7g64/dg29/dffdffffff"]

/-- Packed bitset 40 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask40 : Nat := sunMask% [
  "g232/dg54/dg17/dg11/dg15/effffffbg16/eg34/dffdg21/eg12/9g33/dg191/7g11/7g11/cffdg23/df",
  "fffffff7fffff6g23/cffdffffffffeffbg52/bbg14/6eg18/bfff6g12/6ffff7fffffffbg16/eg34/dfff",
  "ff7g18/eg12/bfffbffbg29/dg35/dg14/dffdffffffff9g13/bg11/9g15/dg53/bg23/eg17/7fdg12/dg3",
  "2/7g17/dg20/dg23/dg35/dffffffffdffdg21/7ffffdffdg27/7g36/bg47/bg111/bg13/dg15/7ffdg399",
  "/efffffeg102/bbg14/7g37/bbffffffff6fffff6g31/bbg22/dg83/dg23/dg12/bg22/d9ffffffffdffdf",
  "ffeg10/9g11/dff9fffffdfff7g31/bg58/bfffffbdfffffb"]

/-- Packed bitset 41 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask41 : Nat := sunMask% [
  "42f54276ffee75f5ff58f540ccffec40f5f0dbfdd941f548ffffff42f540ffffff63f766cffdc8fff77f50",
  "f540c0f56040fff8ebffeag110/44f6feeeeef7555ffeeccff64c64f644fff75555f7f444fffffffeccdcf",
  "ffffff74444fe44f4f6777ff64444f64464f64fc4ffffcdfacc8afaeeaaffddbffeeccffeccfcfafc8efbd",
  "df9fbfc88fffffffaeeaffffffffbdddffacc88g13/afca8faff88fffd99dbbffffbbfbbdd9ffff8afaccf",
  "dfecd88fa8db9fb9cfffafffffffce8fa8g12/c88faffaafbfd99fbdfaffeaffffffc9fff856041276f6ba",
  "fffffff6a73276667655041057f75155f450ffffff564454ffffff754f54dc8c99f6373f540490ffffff54",
  "0f10ffffff6e44f67f66fe5555ff546ffff444f44444f4f755f567f6f6ffffffc644f4ffffff6767f64c44",
  "f4f667fff666f6ffffff54cff4fdfcfcg13/7373ffeeeeef66766f22e22fb3733f3f733fffffff33733fff",
  "ffff32666fa2622ffffffff262af62622f6ef66ffffff4f142affbefaff373f5f34f2ff546g13/5ff5b1ff",
  "ffff4f1420ffffffef9cfc4f1420ffb73f4f5f20cffcaa4f1f60dffca94f4ff67f6fee5f5fdf5f6f4f6f6f",
  "664fff445f5f5f4fff45ffffff4fff64ffffff6fcf444fff44ff6f7f4f4f44cf4f64cf4f45ffffff4ff402",
  "7ff6aadf9d9fffffff4f446f4f04005f1fd1cff418ffffff4f84f1ffffff6f8f444f0402ff6fff4f0404ef",
  "2622ffffffcffcf84f1c0e763eae551d1f553c84645d64449c0c579d5f47fc0fffffff4e1c04ffffff6f3e",
  "664c9c04f63f3f441e04e63f27451f04cffc9c53fd1bfffffff5555f55351955557d531519fffffffff539",
  "ffffff731519ffffff7f155d591519f3373ff11519d11539511f39d9fd99ff15137f3ffb7f555f5f351f5f",
  "d57d5fbf115f15315ff51fffffff5f3719ffffff7f1f555f151fff37ff7ff733df9fb95f1f11dfff99c664",
  "46ffffffd5159f5024204f446540440453ff114bf420ffffff62262fffffff711555480400f2273ff0040f",
  "d00430cf8f8cc9fc886624027666ee77351fffffff646f64643f00f7351f67f600ffffff673400ffffff65",
  "64646cac00f6677f74a409ecfcbaffffffedfc88cf8f9fffaeafdf9d9fdfac9fcfceefff8c8fdfdddfcfff",
  "9fffffffff8c8fffffffefcccfcf8f8fffefffefaeafcf8cbfcf8f8fcffccff24692726eba55f75fffffff",
  "44cf7440471053571145f654ffffff464654fffffff547d4484692f2ef3f405610c046fff44f10c9ff98g1",
  "08/4204027a26aff7151f5a2404fffffff2040ff3551147f444ffffff4f0f20ffffff6304644e44f4f2273",
  "f421400d204f0520f20dbfd99520f02722faa571f1ff33f11464f64ffffff531f114fff04ffffff420f80f",
  "ffffff30f444f0f4ff36f3f531f11ffffff420f04cbfff842040ff226aadf9f9f5225405644f4g12/c3f42",
  "0ffffff531511g12/4a4404f2273f4f0400c22420434f00dbff99c21403ff26abd7f51fd22481ffffffc24",
  "523f33733eff505ffffffc24411ffffffe34f45eaf66ff22f3fc20f11c20421c20f81fbfc8d4744467326a",
  "affffff7124024544f66b2f22d315f167f6a2ffffff4305ffffffff65444fc90400f3273fc98c8cc1043fc",
  "12f08c9fcc8"]

/-- Packed bitset 42 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask42 : Nat := sunMask% [
  "42f54276ffee75f5ff50f540ccffec40f5f0dbfdd941f540ffffff42f540ffffff63f766cffdc8fff77f50",
  "f540c0f56040fff0ebffeag110/44f6feeeeef7555ffeeccff64464f644fff75555f7f444fffffffeccdcf",
  "ffffff74444fe44f4f6777ff64444f64464f64f44ffffcdfacc8afaeeaaffddbffeeccffeccfcfafc8afbd",
  "df9fbfc88fffffffaeeaffffffffbdddffacc88g13/afca8faff88fffd99dbbfbffbbfbbdd9fbff8afa8cf",
  "dfecd88fa8db9fb9cfffafffffffca8fa8g12/c88faffaafbfd99fb9faffaaffffffc9fff856041276f6ba",
  "fffffff6273276667655041057f71155f410ffffff564454ffffff750f54dc8c99f6373f540410ffffff54",
  "0f10ffffff6644f67f66fe5555ff546ffff444f44444f4f755f567f6f6ffffff4644f4ffffff6767f64c44",
  "f4f667fff666f6ffffff544ff4fdfcfcg13/7373ffeeeeef66766f22622f33733f3f733fffffff33733fff",
  "ffff32666fa2622ffffffff2622f22622f66f66ffffff4f1422ffbefaff373f5f34f2ff546g13/5ff531ff",
  "ffff4f1420ffffffef9cfc4f1420ff373f4f1f20cffcaa4f1f20dffca94f4ff67f6fee5f5f5f5f6f4f6f6f",
  "664fff445f5f5f4fff45ffffff4fff64ffffff6f4f444fff44ff6f7f4f4f44cf4f644f4f45ffffff4ff402",
  "7ff6aadf9d9fffffff4f446f4f04005f1f114ff410ffffff4f04f1ffffff6f0f444f0402ff6f7f4f0400ef",
  "2622ffffffcffcf84f1c06763eae551d1f553c04645d64441c04571d1f47fc0fffffff461c04ffffff6f3e",
  "664c1c04f63f3f441e04e63f27451f04cffc9c53f51bfffffff5555f51351955557d531519fffffffff539",
  "ffffff731519ffffff7f155d591519f3373ff11519d11539511f39d9fd99ff15137f3ffb7f555f5f351f5f",
  "55755f3f115f15315ff51fffffff5f3711ffffff7f1f555f151fff37ff7ff733df9fb95f1f11dfff994664",
  "46ffffff55151f5024204f446540040053ff1143f420ffffff62262fffffff711555480400f2273ff0040f",
  "d00430cf8f88c9fc886624027666ee77351fffffff646f64643f00f7351f67f600ffffff673400ffffff65",
  "24646c2400f6273f742401ecfcbaffffffedfc88cf8f9fffaeafdf9d9fdfac9fcfceefff8c8fdfdddfcfff",
  "9fffffffff8c8fffffffefcccfcf8f8fffefffefaeafcf8cbfcf8f8fcffc8ff246127266ba55f71fffffff",
  "444f7440471053571145f654ffffff464654fffffff14754484612f2673f405610c046fff04f10c9ff98g1",
  "08/4204027226aff7151f522400fffffff2040ff3151147f444ffffff4f0f20ffffff6304644e44f4f2273",
  "f421400d204f0520f20dbfd99520f02722faa571f1ff33f11464f64ffffff531f114fff00ffffff420f00f",
  "ffffff30f444f0f0ff32f3f531f11ffffff420f04cbfff842040ff226aadf9f9f5225005644f4g12/43f42",
  "0ffffff531511g12/4a0400f2273f4f0400c22420430f00dbff99c21403ff26abd7f51fd22401ffffffc20",
  "523f33733eff501ffffffc20411ffffffe30f45eaf62ff2273fc20f11c20421c20f01fbfc8d4744467326a",
  "affffff7124024544f6632f225315f163f622ffffff4305ffffffff65444f490400f3273fc98c88c1043f4",
  "12f00c9fc88"]

/-- Packed bitset 43 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask43 : Nat := sunMask% [
  "ffffeffffffefff7g13/cg11/bg28/eefffffafff7ffffffd9fffdf9g10/eag110/e7fffffefefff55ffff",
  "ddg16/777g26/ccdeffeefeg11/7g16/ddffefeffffefbffdfbfffffdfffeefdfffecg33/dfdffffeabg16",
  "/bfffff89ffff99g14/dffffffffdfffffdffeg43/efffefffffdffdg17/eg110/e7fffff6ffffd5g10/e6",
  "f4ffffffffd5f5g32/effeg11/7ffffffffdffffffdfcg111/77fffbefffff7bg10/cg40/bcffffbeffffb",
  "7ffffffbffffdbfffdg20/effdfdfffff5ffffff6ffff47ffdf5g27/dffefffffeffffffffdfd5ffff7dff",
  "ffeg16/6faff9dg11/7fffff5f7ff9ff3g32/aefaffefffffdff7fffffbfffffffffdg17/ddg12/efffeef",
  "fffddg28/eeg17/ddg10/ccfffdfcg111/7g11/7fffff7g12/33fff773g34/bffff7ffffffb3ffffbbffff",
  "bbfffffffff7efffffffffbffffff77ffff6ffffff2g46/7ffffbfdfffffbg11/cfffeg23/effdg38/edff",
  "ffafffffefffffbffdg17/dfffffffffeffffddfffffdg10/bffffffdg46/bffffffdg11/dffffeffffffe",
  "feffffdfffffffffeffcffef9bffdff9g26/cfdcffeffaffefffffffd9ffffffffdf98ffff98g218/ef6ff",
  "fbffaffff3fffff33ffeff6g10/73g28/eeffffffffefffffffb3g10/aefffffbffff6fffbffaffdf9ffff",
  "f55g52/eeffffffff9fdfffff39ffff88g14/befbffffbfffffbbffffffffefebffbffbg26/eg11/afffff",
  "fffbffffbbffffefffffffffe76fffbefag15/6f6ffff63fffffbg26/eeefffaeeaffa7g12/3fffffbafff",
  "fff"]

/-- Packed bitset 44 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask44 : Nat := sunMask% [
  "g29/dg40/eefffffag28/eag124/7g23/7g27/ecdeg17/7g34/bg12/dg40/dffffeabg16/bffffff9ffff9",
  "9g29/dg77/eg393/cfffffeg17/dg43/7g58/d5ffff7dg92/eg14/bg316/b7ffffbbg100/dg87/efffffaf",
  "ffffefffffbg158/dg38/effcfffffbg11/dg10/bbffffb9g232/7g53/efffffffffeg19/eg23/bg59/eef",
  "fffffffbfdfffffbbffffceg22/bg77/bbffffeg36/7g38/eeefffaeebg16/7fffffbbffffff"]

/-- Packed bitset 45 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask45 : Nat := sunMask% [
  "ffffeg24/eg11/bg28/eefffffag17/9g11/bg110/eg65/eg55/bg17/dg35/dffffeabg16/bffffff9ffff",
  "f9g436/7g64/cg23/dg30/dg12/effff5fffff5g30/efffffeg10/ddffff7dffffeg21/bg18/dfffffff7g",
  "63/dg252/bbfffff3g46/b3ffffbbfffffbg10/efffffffffbg12/eg66/bg15/eg23/eg41/efffffag11/b",
  "g36/dfffffdg83/dg28/effeffffbbfffff9g26/effcffeffag11/9g10/bafffff9g218/ef6g11/7ffffff",
  "3ffeffeg10/73g28/eeg17/bg17/bg16/9ffffff5g53/effffffffbfdfffffb9ffff98g116/ef7fffbffbg",
  "15/effffff7ffffffbg26/eeefffaeebg16/7fffffbbffffff"]

/-- Packed bitset 46 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask46 : Nat := sunMask% [
  "g41/bg46/d9fffdf9g11/bg129/ddg16/77g27/cffffffeg30/ddffeffffffeg12/dg10/edg33/dfdffffe",
  "bg17/bfffff99ffff99g23/dg65/dg345/77fffbeg17/dg41/cffffbfffffb7g11/dg48/5fffdg29/dg17/",
  "dfddffff7dg21/effffbg12/7fffff5g40/aeffffefffffdg18/dg35/effffffdg28/eg18/ddg10/dfffff",
  "fdg142/bbfffffbg34/bg11/bbffffbbg34/7ffffeg82/eg23/eg41/efffffafffffefffffbffdg128/eg2",
  "3/eg11/dff9g26/cfddffeg14/bffffffffdf99ffff99g218/eg19/3bffeg14/bg38/efffffffbbg10/bff",
  "ffffbffffffffbg13/dg63/dfdfffffbbffffdbg14/befbg10/bbg11/bffbffbg26/eg11/ag13/bbg14/e7",
  "7g29/7bfffffbg26/eeffffeefffff7g12/bfffffbbffffff"]

/-- Packed bitset 47 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask47 : Nat := sunMask% [
  "g41/bg46/ddfffdfbg11/bg117/eg12/dg17/7g27/efdfffeeg13/7g16/ddffeffffffefbg10/dg47/dfff",
  "febbg16/bfffff99ffff99g80/effffffffdg135/eg29/df5g63/dfdg116/beg59/cffffbeg17/dg36/dg6",
  "5/ddffff7dg23/bg29/7g38/effffffff7fffffbfffffffffdg259/3g46/b7ffffbbg34/7g87/eg65/edff",
  "ffafffffefffffbffdg128/eg38/9g26/efddfffffbg22/99ffff99g218/eg19/3g57/efffffffbg11/bg1",
  "5/bffbg10/dg63/bfdfffffbbffffdg18/bg29/bg52/bbg14/eg38/bg26/eeffffaefbg16/7fffffbbffff",
  "ff"]

/-- Packed bitset 48 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask48 : Nat := sunMask% [
  "f2f77b77ffff77f7ffffffddeeffffc2f7f9fbffd9g25/3ff7g20/5ff7962fffbfbfffbg110/eeffffeeff",
  "ffdffffffecfffeeeffffeffffdfdg27/cffdfedefdfffffffeffefffdffdfeffcdfffffffbeeebfbeefff",
  "fdfbffeeeeffffffffafeaffbfff9g25/bdfdffade89g13/bffbffeff89ffff99g13/dfffffeefefffffff",
  "deffeg37/cccfeg25/ddfffdg231/73ffeeeeff6ef6ff2fe2bfbf77bg25/3ef6ffef62fffffffffefabf7f",
  "f3bf6ef6fffffffffb76fffbefffff73ffffeffffffeg37/efbffd5fb73dffffff6fffafdfffbf4fdf6dg1",
  "8/5fdfdfffffffefff6fcfff4d5fdf5g25/6fdfef4fff4dffffff6fffefdfdf7defff6g10/6ff7ff6ffffd",
  "fffffffff6ff6ff7ff7ff7f9g29/bfff6f96ffffffff7fbfffffbg19/ef77ffff5dffdffdffffffffef6ff",
  "fef57ffdg25/6fffefcefffdfffffff6ffeff7fffff7ffeffffffdf7ff7ffffffff5d75ffdffdf77ff7f5f",
  "f75dg32/df5d7dd75ffffffff7ffffd5dffdfddffdg10/7ffffffbg22/bbffbf7g27/bf7fffbf3g11/bbff",
  "bffbfffffbfffffff7f7ffffffffd7df9ff9ffb97ff77f73f7g56/d99fbfffffffd9ff99f6a76bg18/66ef",
  "6f6fff4df7bf5g25/67ef6f7fae0dffffff7feffbfdffbffffffffdff99g109/2effbf7efffffff7ffffff",
  "fffef7ff2ff99f3dff9g25/5cfddf8cffbfffffff2fffbfffffff5cf19f9ff99g109/ab66ffba6ffffffdf",
  "faeecg14/bffdg27/ef6fffe6fffffffffabfeffbbffffeef6ffbffdffeaf6bffffff57df7ffffff96fef6",
  "fffffffdf9ffbg26/8ffd4f8f6fffffff77fffbffffff57df7ddffff9ffa67fffe6ffffff9fffefdd7ff6g",
  "44/6ff65dffffff6fafffffbf396fcf19ffffd9g110/e67fffaefbg11/b6fe6ffffff2bdfdff9g24/6fcf4",
  "fefa66bg10/afdfbf3fdfef89dfffd9"]

/-- Packed bitset 49 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask49 : Nat := sunMask% [
  "g70/7g24/dg122/eg11/dg53/eg41/eg30/eg34/dfdffffeg25/dfffffdg102/dffffdg327/77g79/eg11/",
  "dfdg33/eg89/7ff7ffffdg12/7fffff7ff7fdg36/eg288/7g29/7g40/7ffffffffdfdfffffffff7ff77g73",
  "/dfffffffeg21/6feg41/efffffeg157/7g11/7fffffffffdffdg26/dffdffeg23/dffffffffdg112/7fff",
  "f7ffffffdg51/ef7fffeeg34/ef7fffffffffdf7fffffff6fef7fffffffdfdg32/dg24/dfdffddffffdfff",
  "77g11/dg10/6g47/eg19/dfffffdfffffdg110/e77g19/6ff6ffffff7fdffffdg26/ef5fffeeg18/7fdfff",
  "fdffffff"]

/-- Packed bitset 50 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask50 : Nat := sunMask% [
  "g12/77f7ffffffffeeffffc6f7g33/7g150/efffffefffffdg23/dg29/effffeg11/effffffdffdg20/eeg",
  "58/dfdffefeeg24/dfffffdg30/dg42/eefeg25/dffffdg231/7fffffffffeefeff6fffffff7g27/7efeff",
  "ff6efffffffffefeg22/7fffffefffff7g55/d7ff7g12/efdfffffffdg21/5fffdfffffffefffefdfffdd5",
  "fffdg25/efffef7fffeg11/efdffffdg18/7ff6ffffdfffffffff6fffff7ff7ff7fdg33/7ff6g39/7fffff",
  "dg23/7g35/eg33/df7g11/5d7dfffffff7fffff5ff7ddg32/dfdd7ff7fffffffff7ffffdddffdffdffdg11",
  "5/7f7g10/dfdfffffff7ff7ff77f7g56/ddg10/ddfffdf6e7g20/6eefeffffffff7ffdg25/e7efffffefeg",
  "356/ef7ffffe6g58/efefffeg10/effeg21/efffffffff5fdfffffffff6fefeg39/cffd7g29/dffffdffee",
  "ffffeeg17/eg47/eg10/effffffffdffdffdfffffdg116/eeg14/6fe6ffffffefdg29/6fefcfffe6eg11/e",
  "fdfffffdffffdffffff"]

/-- Packed bitset 51 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask51 : Nat := sunMask% [
  "fff7g29/7g190/eeg17/efffffeg37/dfffeg25/dg14/eeffffdg18/eg34/dffffffeg25/dffffddg350/e",
  "g12/7g35/eg10/eg11/eg12/7fffffeg132/ddffdfdg27/dg48/7ffffdg12/efffff7ffffdg36/eg72/dg6",
  "6/dg14/dg53/dffdg26/dffdg117/7g10/dffffffffdfff7fffff7g72/ddffeg23/efffffffddg32/effff",
  "feg11/eg353/eeg58/efffffeg35/eg23/eg41/efffffeg42/eg12/ddfffeg47/eg25/dffffddg110/e7ff",
  "ffeeg16/eg11/dg29/cfffffeeg22/effdffffff"]

/-- Packed bitset 52 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask52 : Nat := sunMask% [
  "g35/bg71/bg117/effffdfffffffdg45/cffdfffeg41/effffdfbg16/eg34/dfdffffebg17/bfffff99fff",
  "f99g434/b77fffbeffffffbg57/b77g11/bfffffffffdg37/7fffff5fffdf5g27/dfffffff7g17/7g22/6f",
  "fffdg12/efffff7g40/b6g72/dg66/dg112/7ffffffbg22/bbffff7g29/7fffff3g34/7g23/77ffff7g60/",
  "bg11/dfffag23/eg41/efffffag11/eg131/eg13/7fffffffffef7fffff9bffdg29/dfddffeg23/cf99fff",
  "f99g110/bf7ffffeffffffdfffffdg17/dg27/ef7fffeg23/efffffffdfffeg13/7ffffffbffef7g39/eg3",
  "8/bg16/9fffffddg70/bfffffd9fffffdg110/e77fffbefbg14/efffffff7bg32/cf5fffe67g17/bfffef9",
  "9ffffff"]

/-- Packed bitset 53 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask53 : Nat := sunMask% [
  "fff7fbg15/7fbg65/dg11/9fffffbg124/5g11/7fff77ffff777g27/7ffdff77g13/dg11/dffffddffffff",
  "fffebfffdfbg16/ebfffdg29/dfffffeebg16/ebfffff99ffff99g32/dfffffdg185/77ffff5fffff7ffff",
  "f66g31/dffffffff7fffff66g10/7g11/cffdg20/7f3fffffffff6f7fffff3bff7f7g17/3bg14/663fffff",
  "ffff7f3ffffebfffef7g10/77fffbfffffff3ffff7fffff77g39/dfffff3f3fffffffffdfbffffeg12/bg2",
  "7/7f7fffffddff5f5g17/7fffffffffdffdffff7fffffffffdffdffff7fffdg23/df9g10/effff9fbg39/b",
  "fbfffffffff9fbffffebg17/3fff3fbfff7fffff7f9fffff7fffbf1dffbf5g17/5dffffffff7f7fffbg11/",
  "bf3dffffbfffff5ffffffdg14/dffffffffdfff7g31/dffffffff5ffdg14/dffffff7ffffdffdfffffffff",
  "77g11/7ffff77ffff77g10/73g17/3g11/7ffff73g23/7g21/dg17/dffdffff9g17/bfffffffffdffdg34/",
  "99ffaf7g21/6f7fff7f5dg22/59g14/ag11/af7dg128/efbbg10/7fffffffffef7fff4f1fff5f1g27/5ffd",
  "ffffbfffffffff7f3fffffffff4f19ffff99g110/af7fff3effff7f7fff7f7g17/7g27/6f7fff6eg10/3f7",
  "ffffeffff2f7fffffffffbffbffffffff7f3fff7f3bff6f7g11/bg27/6g38/bffbfbfffbfbfffdf9fffffd",
  "dg35/9g26/dfffffffbfffff99ffffddffffbbffbebbffff9fffff9bg11/bffbfbg17/99ffffffffcffdff",
  "feg10/9fbfffffffffcfd9ffffddffe77fffbefbfffffffff7ffffefffffaf7bffb7g28/cf7fffee3g16/e",
  "bfffaf19fffffb"]

/-- Packed bitset 54 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask54 : Nat := sunMask% [
  "g89/dg11/bfffffbg147/77g30/dfff7g13/dg16/ddfffffffffeffffdg18/ebg33/dfffffffbg16/effff",
  "ff99ffff99g32/dg197/dg11/e6g46/eg23/cg120/7ffffbg18/7g46/bf3fffffffffdg49/7fffffddffdg",
  "29/dfffffff7fffffffffdffdffff7g27/dg12/effffdg41/bg11/9ffffffeg49/dffffdg48/dg17/dg111",
  "/77g34/73g29/7ffff73g141/eg23/eg47/ag11/ag131/eg23/ef7fffffffffdg29/dffdg16/7fffffffff",
  "df99ffff99g112/7fffbeg30/7g27/ef7fffeg13/7fffffffffag32/bffef7g11/bg27/eg38/bffffffffb",
  "fffffdfffffffdg63/dfffffffbfffffdbffffdfffffffffbefbg10/bbg11/bffbfbg27/cffdg14/9g11/c",
  "ff9fffffdffeg23/efffffbf7bffbg29/ef7ffffe7g16/ebfffafbbfffffb"]

/-- Packed bitset 55 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask55 : Nat := sunMask% [
  "fff7g283/dg29/dffffddfffffffffebfffffbg16/ebfffdg29/dffffffeg17/ebffffffdffff9g33/dg19",
  "2/7g16/e6g31/dg14/eeg22/cg35/effffffffbffff7g17/3bg15/e3g11/bfffffbfffef7g10/7ffffbfff",
  "ffff3g10/77g45/bf3g11/bffffeg12/bg29/7ffffffdffdf5g17/7fffffffffdg29/dg36/effffdg41/bg",
  "11/bffffffeg48/7dffff5g17/5g11/7g29/7ffffffdg27/7g65/7g17/7g36/7g17/3g11/7fffff3g63/dg",
  "25/bg47/9dffag23/ef7fffff7dg22/59g28/7g351/beffffff7g51/ef7fffeg11/bf7g24/bg10/7ffffff",
  "bffef7g39/eg38/bffbfffffbfbfffff9fffffddg35/9g34/bffffff9ffffddffffffffbfbbg10/9bg11/b",
  "ffbg19/99ffffffffdffdg14/bfbfffffffffcff9ffffddffe7ffffbeg16/efffffbf7bffbg29/cf7ffffe",
  "7g16/ebfffafb9fffffb"]

/-- Packed bitset 56 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask56 : Nat := sunMask% [
  "fffffbg17/bg77/bfffffbg124/5g16/7fffff77g30/dg17/dg11/dffffddfffffffffebfffffbg16/efff",
  "fdg29/dg24/effffffddffff9g33/dg191/7g50/dg14/6g23/effdg44/7f7g17/3bg14/eebg17/bfffeg12",
  "/7g12/bg51/dfffff7f3g11/bffffeg12/bg36/dff5g19/7g12/dg14/dffdffffffffdg25/9g15/dg43/bf",
  "ffffffff9fbg23/7fff7g26/dg32/7f7g18/dg17/dg23/dg35/dffffffffdffdg21/7ffffdffdg10/7g11/",
  "7g22/7g18/3g17/3g23/7g117/af7g27/7ffdg22/59g14/eg13/7g345/efffff3effffff7g23/7g27/6f7f",
  "ff6g11/bf7ffffeffff2g14/bg10/7g23/bg27/6g38/bg16/dg69/dg13/dfffffdfffffffffbg14/bg11/b",
  "g22/d9ffffffffdffdfffeg10/9g11/cfd9ffffddg35/bfff7g30/7fffff3g17/bfffffbdfffffb"]

/-- Packed bitset 57 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask57 : Nat := sunMask% [
  "g101/bfffffbg136/7fffffffff777g30/dg17/dg16/ddfffffffffeg23/effffdg29/dg24/effffff99ff",
  "ff99g32/dg191/7g11/7fffffe7g46/67g22/eg120/7g23/7g46/7f3g59/7ffffffdff5g29/dffdffff7ff",
  "fffffffdffdffff7fffdg36/effffdg41/bg11/9fbffffebg48/dffffdg17/dg29/bdffffbfffffdffffff",
  "dg23/dg44/dffdg14/dg11/dffdg10/7g16/77g16/7g18/3g16/73g23/7g65/bg12/dg38/eg23/eg47/ag1",
  "43/eg23/ef7fffffffff5f1g27/5ffdffffbg11/3fffffffff7f19ffff99g116/3effff7g25/7g27/6f7ff",
  "f6eg12/7fffffffffag23/7fffff7f7bffef7g11/bg27/6g38/bffffffffbg77/dfffffffbfffffdbffffd",
  "fffffffffbffbg11/bg11/bg32/dffdg14/9g11/cff9fffffdg35/bg34/7fffff3g17/bfffff3ffffffb"]

/-- Packed bitset 58 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask58 : Nat := sunMask% [
  "g39/dfbg46/ddfffffbfffffbfffffbg130/dg15/777g27/5ffdff77ffff77fffffffdg16/ddffeffffffe",
  "g12/dfffdg41/dfffffffbg16/efdffff99ffff99ffffffffbfffffbffffffffdffdg47/bfbg11/bdg153/",
  "4g11/5fdg33/6g29/dfdg111/7ffffbeg17/4g41/cffff363fffb7ffffdffffffdg34/7f5fffff7fffffff",
  "ff5g29/dffdffff7fffffffffdfddffff7dg21/efbffbg11/e6g46/afffffefffff9ffdfff6fbfffffffff",
  "dg42/dg28/efffffebg11/9dffffbfffffddffff9dg14/7g53/7g17/7g25/7g16/77g16/7fbg28/7ffff73",
  "g11/3fffffbbg14/ef7fffffffff7fffff7f7dfffe7g39/7f7dffffffff2fffff2fffffff7dg14/efffff7",
  "g17/eg41/65fdffafffff6fffffaffffffdg124/eg23/cg11/dff9g26/dffdffffffffefffffffbfffffff",
  "ffdf99ffff99g112/7fff3eg10/3f5g16/d5g27/7d7fff6effff6fffffff7ffffdffffafffffffdg15/3ff",
  "fff3f3fffef7g11/bg27/6f7fffffffffefffff7f3fffffffffbfbg15/bffbffbfffffbfdfffdg53/bffff",
  "fdfdfffffbbffffdbffff9fffffffffbefbfffffffffdbbg14/bfbg27/cffdffffffffafffff8ffffffdb9",
  "ffcff9fffffdg20/77g16/bffbg26/777ffff73ffff7g12/bfffffbbfffffb"]

/-- Packed bitset 59 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask59 : Nat := sunMask% [
  "g41/bg46/ddfffffbg11/bg130/dg16/77g30/dg17/dg16/ddffeffffffeg12/dg53/bg23/99ffff99g74/",
  "bfbg11/bdg153/7g11/5fdg63/dfdg111/7fffffeg59/cffffbeffffb7g11/dg36/dg65/ddffff7dg39/7g",
  "52/eg14/bg52/dg47/dg11/dfffffdg130/7g17/7fbg34/bg11/bfffffbbg34/7g87/eg65/edffffafffff",
  "efffffbg131/eg38/9g29/dg28/99ffff99g238/3g57/efffffffbfffffffffbfbg29/dg65/dfffffbbfff",
  "fdg47/bg30/dg22/bdg33/7g19/bg39/7g12/bfffffbbffffff"]

/-- Packed bitset 60 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask60 : Nat := sunMask% [
  "g88/ddfffffbfffffbfffffbg147/77g30/dfff7g13/dg16/ddfffffffffeg12/dg45/dfffffffbg23/99f",
  "fff99g243/7g11/7g179/7g70/bf7fffffffffdg59/dg29/dfffffff7fffffffffdfddffff7dg21/eg76/d",
  "ffdg58/dg47/ddg10/dfffffddg112/7g16/7g17/7g35/73g11/bfffffbbg122/eg71/ag11/bg131/eg35/",
  "dg29/dffdg26/df99ffff99g238/3g17/bg27/eg19/bg11/bg15/bg13/dg63/dfdfffffbbffffdbg14/bef",
  "bg10/bbg14/bfbg27/cffdg14/dfffffffb9ffdffdg27/7g53/77g17/bfffffbbffffff"]

/-- Packed bitset 61 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask61 : Nat := sunMask% [
  "g88/ddfffffbfffffbfffffbg146/777g30/dff77g13/dg16/ddfffffffffeg58/dfffffffbg16/efdffff",
  "99ffff99g74/bfbg11/bg154/6g11/7g179/7g23/6g46/3e3fffffffffdg49/7fffffffff5g29/dffdffff",
  "7fffffffffdfddffff7dg26/bg12/eg46/bg11/bffffffeg54/dg35/bg11/9dg10/dfffff9dg68/7g43/7g",
  "16/77g16/7g30/7ffff73g18/bg14/eg24/eg43/dg38/efffff7g17/eg47/ag143/eg23/eg11/dg29/dffd",
  "g16/bg11/99ffff99g116/7g11/7f7g17/5g27/7f7fff6g13/7fffffffffafffffffdg15/3fffff7f3fffe",
  "f7g11/bg27/6g17/7f3g33/bg71/dfdfffffbbffffdfffffdg24/bg44/dffdg14/9g11/cff9fffffdg20/7",
  "7g46/7f7fffff3g17/bfffffbbfffffb"]

/-- Packed bitset 62 in the quad geo2r05pos y certificate. -/
noncomputable def certificateQuadGeo2R05PosYMask62 : Nat := sunMask% [
  "g88/ddfffffbfffffbfffffbg146/77g28/dffdff77g13/dg16/ddfffffffffeg12/dg45/dfffffffbg16/",
  "efdffff99ffff99g74/bfbg11/bg154/7g11/7g179/7g65/effff3effffbg47/7fdg15/7g29/dffdg16/dd",
  "fffffdg21/eg64/eg18/efbg52/dg47/dg11/dfffffdg130/7g17/7g35/7bg11/bfffffbbg122/efffff7g",
  "65/ag11/bg131/eg65/dffdg16/bfffffffffdf99ffff99g230/7fffff3fbg45/eg17/7fbg11/bg29/dg65",
  "/dfffffbbffffdfffffdg69/dffdffffffffbfffffbg11/dg29/77g54/bg17/bfffffbbffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R05PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R05PosYMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R05PosYMask2
private noncomputable def m5 : Nat := certificateQuadGeo2R05PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo2R05PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo2R05PosYMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R05PosYMask6
private noncomputable def m9 : Nat := certificateQuadGeo2R05PosYMask7
private noncomputable def m10 : Nat := certificateQuadGeo2R05PosYMask8
private noncomputable def m11 : Nat := certificateQuadGeo2R05PosYMask9
private noncomputable def m12 : Nat := certificateQuadGeo2R05PosYMask10
private noncomputable def m13 : Nat := certificateQuadGeo2R05PosYMask11
private noncomputable def m14 : Nat := certificateQuadGeo2R05PosYMask12
private noncomputable def m15 : Nat := (sunMask% ["g2592/"])
private noncomputable def m16 : Nat := (sunMask% ["g2592/"])
private noncomputable def m17 : Nat := certificateQuadGeo2R05PosYMask13
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := (sunMask% ["g2592/"])
private noncomputable def m20 : Nat := certificateQuadGeo2R05PosYMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R05PosYMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R05PosYMask16
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := (sunMask% ["g2592/"])
private noncomputable def m25 : Nat := certificateQuadGeo2R05PosYMask17
private noncomputable def m26 : Nat := certificateQuadGeo2R05PosYMask18
private noncomputable def m27 : Nat := certificateQuadGeo2R05PosYMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo2R05PosYMask20
private noncomputable def m28 : Nat := certificateQuadGeo2R05PosYMask21
private noncomputable def m29 : Nat := certificateQuadGeo2R05PosYMask22
private noncomputable def m30 : Nat := certificateQuadGeo2R05PosYMask23
private noncomputable def m31 : Nat := certificateQuadGeo2R05PosYMask24
private noncomputable def m32 : Nat := certificateQuadGeo2R05PosYMask25
private noncomputable def m33 : Nat := certificateQuadGeo2R05PosYMask26
private noncomputable def m34 : Nat := certificateQuadGeo2R05PosYMask27
private noncomputable def m35 : Nat := certificateQuadGeo2R05PosYMask28
private noncomputable def m36 : Nat := certificateQuadGeo2R05PosYMask29
private noncomputable def m37 : Nat := certificateQuadGeo2R05PosYMask30
private noncomputable def m38 : Nat := certificateQuadGeo2R05PosYMask31
private noncomputable def m39 : Nat := certificateQuadGeo2R05PosYMask32
private noncomputable def m40 : Nat := certificateQuadGeo2R05PosYMask33
private noncomputable def m41 : Nat := certificateQuadGeo2R05PosYMask34
private noncomputable def m42 : Nat := certificateQuadGeo2R05PosYMask35
private noncomputable def m43 : Nat := certificateQuadGeo2R05PosYMask36
private noncomputable def m44 : Nat := certificateQuadGeo2R05PosYMask37
private noncomputable def m45 : Nat := certificateQuadGeo2R05PosYMask38
private noncomputable def m46 : Nat := certificateQuadGeo2R05PosYMask39
private noncomputable def m47 : Nat := certificateQuadGeo2R05PosYMask40
private noncomputable def m48 : Nat := certificateQuadGeo2R05PosYMask41
private noncomputable def m48c0 : Nat := certificateQuadGeo2R05PosYMask42
private noncomputable def m49 : Nat := certificateQuadGeo2R05PosYMask43
private noncomputable def m50 : Nat := certificateQuadGeo2R05PosYMask44
private noncomputable def m51 : Nat := certificateQuadGeo2R05PosYMask45
private noncomputable def m52 : Nat := certificateQuadGeo2R05PosYMask46
private noncomputable def m53 : Nat := certificateQuadGeo2R05PosYMask47
private noncomputable def m54 : Nat := certificateQuadGeo2R05PosYMask48
private noncomputable def m55 : Nat := certificateQuadGeo2R05PosYMask49
private noncomputable def m56 : Nat := certificateQuadGeo2R05PosYMask50
private noncomputable def m57 : Nat := certificateQuadGeo2R05PosYMask51
private noncomputable def m58 : Nat := certificateQuadGeo2R05PosYMask52
private noncomputable def m59 : Nat := certificateQuadGeo2R05PosYMask53
private noncomputable def m60 : Nat := certificateQuadGeo2R05PosYMask54
private noncomputable def m61 : Nat := certificateQuadGeo2R05PosYMask55
private noncomputable def m62 : Nat := certificateQuadGeo2R05PosYMask56
private noncomputable def m63 : Nat := certificateQuadGeo2R05PosYMask57
private noncomputable def m64 : Nat := certificateQuadGeo2R05PosYMask58
private noncomputable def m65 : Nat := certificateQuadGeo2R05PosYMask59
private noncomputable def m66 : Nat := certificateQuadGeo2R05PosYMask60
private noncomputable def m67 : Nat := certificateQuadGeo2R05PosYMask61
private noncomputable def m68 : Nat := certificateQuadGeo2R05PosYMask62

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [70283, 25006, 77899, 23952, 25039, 29121, 68776, 25113, 101928, 134062, 167, 70582, 44293,
    7138, 59208, 65777, 59150, 167813, 72661, 22541, 78334, 59464, 22615, 29144, 164012, 63854,
    134193, 156589, 187718, 7365, 218958, 72809, 141075, 183036, 7972, 34566, 98981, 18066, 98930,
    44840, 77122, 17812, 66644, 8437, 66273, 113307, 86236, 102134, 188300, 91808, 65896, 174275,
    173706, 175826, 69181, 25623, 91783, 251619, 101617, 87408, 85664, 44872, 236642, 34586,
    189732, 7650, 42094, 149934, 118419, 59866, 60187, 50541, 68425, 9030, 121763, 34950, 2740,
    81582, 119215, 1938, 179740, 121117, 77137, 180782, 18485, 169042, 31561, 218598, 121167,
    190008, 107098, 217098, 198796, 2840, 128900, 9708, 121202, 19078, 2126, 71180, 140357, 42609,
    60470, 32034, 129481, 128929, 155855, 45273, 96225, 18416, 78395, 190026, 168450, 127810,
    141362, 193660, 97575, 170338, 38837, 52496, 134677, 9287, 109072, 68489, 40069, 26603, 96433,
    42646, 92359, 180848, 201889, 206452, 125647, 156608, 96191, 66827, 61598, 138153, 198884,
    129940, 54341, 71472, 187800, 72505, 217454, 26161, 187940, 202023, 175880, 183019, 97648,
    106424, 19332, 47071, 92427, 3314, 214744, 141965, 29278, 211222, 126970, 250927, 170549,
    93395, 82539, 11667, 42059, 115455, 35227, 96925, 125401, 142054, 54330, 157513, 237059,
    26995, 10826, 9843, 107223, 61560, 192399, 99538, 26123, 61605, 101113, 232263, 176727, 74216,
    11007, 226601, 32300, 164760, 32518, 46850, 117871, 3163, 80984, 192605, 10080, 64497, 136910,
    71517, 214596, 66939, 113417, 127628, 136137, 136928, 11304, 20257, 35825, 172964, 128986,
    43718, 54504, 125725, 101233, 99657, 20288, 187870, 225453, 3927, 35851, 164992, 11455,
    209589, 180015, 88143, 87962, 180985, 82048, 185237, 9563, 230859, 73452, 3553, 35211, 147996,
    212931, 32727, 127514, 61082, 172936, 98786, 107966, 10141, 147690, 11294, 102870, 118726,
    172976, 20287, 130076, 2478, 42761, 137640, 156815, 10404, 54084, 18766, 142029, 134632,
    99730, 2642, 92521, 109540, 102660, 54585, 205572, 205595, 237290, 221454, 170790, 134939,
    190368, 109630, 62190, 178510, 206365, 259331, 235845, 258325, 225739, 82729, 115987, 251134,
    192684, 79125, 252286, 91078, 262958, 220672, 237600, 148054, 180291, 12575, 229884, 251144,
    248676, 255483, 219421, 194847, 90234, 262961, 125990, 229514, 36131, 207591, 248767, 165253,
    228282, 177167, 251163, 88614, 185692, 68691, 165372, 137006, 210203, 27183, 152511, 27200,
    157709, 110059, 4743, 146600, 159919, 90394, 181301, 203038, 215116, 184091, 181312, 241066,
    220900, 162423, 138875, 262544, 255890, 74793, 183886, 36581, 262988, 130954, 67271, 253197,
    85800, 27241, 180313, 233299, 232407, 247090, 222842, 263004, 152817, 87539, 229961, 13582,
    251211, 106111, 98387, 262505, 230484, 168152, 152884, 20901, 236369, 182576, 140715, 165642,
    131129, 116556, 116561, 202364, 13831, 185972, 93571, 5188, 137088, 79303, 260245, 181494,
    228369, 251277, 236062, 241458, 93703, 75175, 224154, 157115, 5303, 158744, 263008, 175783,
    236232, 79339, 101322, 158043, 110760, 230806, 251814, 158065, 253471, 56273, 206592, 224586,
    239951, 43063, 204605, 67412, 251304, 129087, 237254, 161026, 228478, 206617, 37098, 169990,
    176550, 247960, 227138, 144049, 251541, 144071, 23717, 106183, 14397, 126261, 223116, 5598,
    48437, 237888, 238774, 123395, 123454, 263039, 97097, 242681, 48686, 15618, 95072, 213908,
    213921, 172223, 111753, 205244, 33264, 249273, 111766, 97305]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [89000, 253113, 133300, 144923, 160050, 233016, 149752, 189035, 133424, 250183, 256729, 202768,
    154424, 16131, 160306, 237397, 23858, 148955, 236332, 249993, 199927, 126616, 203784, 203656,
    182868, 105441, 182068, 210633, 232182, 97785, 168681, 250016, 245544, 244012, 158342, 231773,
    251389, 210695, 151072, 133876, 140213, 124681, 90636, 124701, 260064, 253702, 41960, 162196,
    239180, 202990, 244789, 167098]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6796]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6796]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [39800, 77, 25022, 31257, 63906, 135845, 167127, 16978, 158432, 100716, 50305, 141089, 39827,
    44165, 77948, 33620, 65004, 183, 59390, 108752, 173939, 167729, 24100, 44468, 38553, 84411,
    78656, 193212, 65009, 44397, 64045, 394, 29493, 89676, 50464, 127382, 137693, 184175, 72838,
    203937, 68443, 28630, 45156, 175841, 81376, 50830, 182970, 25586, 66259, 34531, 78801, 29403,
    34227, 44333, 95963, 70742, 81437, 71070, 51455, 151812, 167263, 91801, 98139, 710, 51292,
    233199, 31526, 98757, 43428, 59983, 45090, 157203, 115140, 25949, 31880, 60404, 86430, 61278,
    1786, 45257, 24562, 184243, 189849, 8018, 117687, 121755, 129501, 73320, 84649, 180765, 17724,
    7242, 96062, 78687, 34382, 207365, 229710, 26420, 118711, 97554, 91356, 80910, 89830, 189991,
    187928, 200195, 162985, 24317, 141215, 18101, 189900, 169420, 157415, 128834, 192330, 220605,
    34824, 34835, 179451, 134347, 9807, 121437, 192516, 100454, 71459, 106778, 77344, 69549,
    130031, 152044, 137424, 212523, 217017, 73949, 81973, 230396, 142330, 136361, 18798, 40607,
    44076, 11777, 18894, 120840, 98155, 1857, 179046, 71431, 164479, 167942, 151877, 178420,
    212324, 11811, 167953, 26137, 77273, 35761, 210109, 129682, 26723, 28232, 46989, 79016,
    184298, 160439, 96689, 108979, 24692, 121983, 29855, 66984, 47131, 86758, 61769, 53004, 96356,
    3941, 194121, 185187, 85118, 142239, 69678, 60699, 106020, 100830, 79497, 69232, 190150,
    54234, 29743, 3609, 54316, 85122, 175366, 164906, 47667, 185423, 246350, 93131, 108212, 4135,
    93150, 180641, 181035, 136952, 176969, 194820, 241992, 165165, 54859, 261653, 142539, 256361,
    103488, 232071, 157654, 254892, 182545, 88569, 109984, 213592, 171112, 20565, 36233, 177203,
    247811, 247074, 215159, 13253, 202302, 260742, 244303, 259823, 140664, 235680, 176522, 64741,
    203542, 226656, 13889, 158705, 236451, 256617, 163840, 217145, 143734, 175162, 137128, 204571,
    237826, 237141, 123113, 176590, 194619, 251678, 81126, 263055, 135597, 148812, 140010, 99194,
    147260, 15821, 253275, 238169, 148935, 124277, 235425, 231003, 247244, 133720, 58677, 247256,
    140198, 84211, 84254, 247315, 97470]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [6812, 22279, 28405, 31190, 167695, 33559, 176241, 6998, 28437, 64983, 86149, 17259, 187736,
    189697, 167190, 217310, 167140, 189719, 159085, 222459, 84324, 17153, 28574, 44922, 60022,
    134148, 25060, 189645, 38715, 7788, 184652, 98170, 17695, 28187, 65907, 184733, 17095, 45077,
    59639, 179145, 150984, 60231, 51178, 51375, 156562, 42198, 91873, 43638, 156797, 42659, 28455,
    17045, 17960, 34125, 45019, 137829, 100412, 18001, 175866, 64190, 207096, 168028, 60876,
    175912, 19789, 201986, 9831, 190245, 59369, 164181, 7962, 43474, 34328, 87644, 163689, 86292,
    79571, 71157, 107237, 61463, 77048, 125538, 97593, 173763, 241011, 220548, 19892, 129637,
    19966, 80020, 10015, 65510, 102827, 174039, 109127, 41294, 35053, 46247, 203467, 26227,
    182300, 135926, 190326, 35072, 169012, 32715, 165100, 82150, 12227, 109734, 263059, 181293,
    252474, 236786, 237362, 232449, 251773, 227361, 226373, 32886, 163191, 262237, 253958, 205194,
    220580, 156300, 58836, 242715]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22, 59098, 22279, 33543, 33966, 17204, 95795, 33559, 31190, 31244, 86149, 44127, 6998, 29386,
    40525, 17095, 189697, 184652, 192253, 28049, 119821, 28437, 167140, 179145, 87644, 60231,
    51178, 121788, 25060, 96196, 34125, 150984, 238966, 149246, 175866, 42198, 175912, 35809,
    190326, 71635, 45077, 17960, 24297, 164181, 41128, 59639, 7788, 18230, 164214, 25919, 100412,
    41015, 29904, 24247, 147532, 81681, 86292, 220849, 60876, 121868, 198365, 173763, 42659,
    220548, 92702, 182300, 195177, 169012, 117909, 156637, 32715, 203184, 40806, 190245, 87493,
    47698, 181285, 252474, 36717, 183399, 163191, 62694, 210426, 245991, 123561, 151779, 112315]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22, 59098, 6812, 22279, 33543, 17204, 95795, 86149, 120505, 6930, 44127, 31244, 29386, 50401,
    40525, 17045, 192253, 188245, 28049, 7182, 44922, 119821, 31426, 28572, 41242, 164214, 137829,
    203412, 51429, 42198, 121788, 220849, 175912, 77037, 35467, 11361, 71635, 96196, 17960,
    189719, 43474, 71052, 160025, 100412, 41015, 29904, 150984, 149246, 64190, 167372, 149320,
    60876, 121868, 84854, 208795, 173763, 42659, 220548, 65510, 43975, 117909, 129789, 87493,
    225065, 123561, 187158, 150432]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [6812, 22397, 22279, 33543, 118213, 63753, 167695, 28882, 44127, 22591, 167190, 33559, 29386,
    50503, 6930, 67989, 41242, 84614, 217310, 168885, 6998, 44922, 6956, 7182, 98170, 222459,
    8158, 192255, 7788, 164214, 60022, 84324, 744, 65907, 31231, 59369, 17045, 43474, 137829,
    17517, 182930, 134148, 129403, 51375, 125430, 201994, 76879, 17095, 17087, 189719, 41128,
    172751, 69041, 179134, 51429, 60876, 121868, 208795, 176412, 90022, 190326, 7107, 17960, 7962,
    45019, 91721, 17832, 149320, 164365, 107237, 19789, 97593, 80927, 129637, 19966, 80020, 65510,
    43975, 182300, 135926, 187891, 156637, 26951, 90749, 109734, 251524, 227541, 181293, 155273,
    225065, 216556, 253958, 87384]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [6812, 39800, 22279, 25022, 77, 30858, 167127, 28401, 16978, 64951, 28882, 33559, 39827, 44165,
    176241, 217310, 167190, 28455, 33622, 65004, 167695, 76879, 6930, 28437, 25136, 22806, 6998,
    22591, 173939, 87398, 17258, 17087, 64983, 24074, 29200, 24100, 59274, 7107, 17153, 38553,
    89676, 127382, 189645, 44397, 65009, 17095, 43428, 45077, 84324, 25248, 95963, 137829, 64041,
    222459, 50830, 182970, 200671, 247331, 29403, 118697, 134148, 87644, 69041, 51292, 65907,
    44333, 189719, 43581, 25949, 18101, 17695, 8018, 184733, 25433, 59983, 7788, 29472, 65175,
    193581, 189849, 51375, 51455, 136600, 25060, 1162, 43474, 71108, 45019, 84614, 45156, 78801,
    44922, 98170, 117679, 117619, 201986, 23159, 188666, 34336, 60022, 124897, 34500, 233199,
    51636, 207365, 168028, 26420, 184895, 32211, 109127, 40084, 183313, 164181, 7962, 41128,
    45257, 175841, 91721, 96062, 18001, 136050, 60876, 118711, 1963, 107237, 115214, 2923, 192330,
    19789, 97593, 46003, 102714, 176412, 20108, 11118, 73939, 230396, 54478, 176891, 3445, 190326,
    106020, 69232, 64264, 28630, 70742, 41242, 7242, 141215, 86292, 179046, 159766, 157415,
    121437, 19888, 129637, 19966, 80020, 185360, 3117, 47044, 11934, 24692, 145584, 66988, 46247,
    162985, 203471, 92492, 10283, 93289, 92877, 61769, 34892, 71285, 135926, 35072, 169012,
    243627, 53090, 224397, 159602, 236668, 64577, 164906, 27013, 88342, 165165, 103502, 142631,
    126002, 194092, 213592, 36233, 83084, 160684, 181293, 215159, 127036, 138981, 235680, 258341,
    232449, 27332, 165664, 5124, 143386, 253350, 226656, 259038, 195977, 251773, 195990, 233451,
    217145, 237141, 245963, 32884, 131591, 108425, 163191, 153305, 81126, 216556, 262237, 202522,
    205194, 144941, 161828, 27760, 238169, 166732, 76414, 237473, 242719]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30841, 6826, 31257, 115035, 167118, 22217, 39779, 77904, 22397, 77924, 188720, 149840, 212454,
    41139, 29465, 84411, 17193, 42040, 28574, 120840, 1786, 25376, 17751, 78880, 92338, 9836,
    192516, 119738, 169514, 190262, 96356, 11421, 10396, 12227, 190757]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22217, 70565, 31257, 59390, 179024, 38715, 84411, 44468, 394, 86149, 28716, 76855, 167140,
    187736, 1786, 71070, 31526, 156797, 17051, 17724, 41139, 203937, 184229, 8498, 28574, 66259,
    180765, 184652, 17751, 34227, 184243, 34382, 1857, 163689, 91873, 70856, 151731, 35503,
    169514, 142007, 100716, 108752, 50464, 120840, 167263, 78687, 136070, 156562, 73251, 43638,
    220605, 26137, 192516, 129682, 137424, 217017, 121983, 96356, 142239, 60699, 190150, 12227,
    55366, 207793, 176522, 147437, 241948, 193938, 175162, 123113, 253958, 255860]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [70565, 31257, 167118, 22397, 63753, 59390, 158432, 44127, 183, 44468, 77904, 84411, 394, 77948,
    168885, 744, 22522, 129403, 50503, 167140, 193212, 1786, 187736, 17045, 39859, 34382, 71070,
    100716, 6956, 17724, 59638, 98139, 17751, 34227, 51429, 8158, 149320, 80910, 11421, 108752,
    17128, 42040, 66259, 180765, 61270, 24317, 25376, 24562, 19003, 114451, 145653, 80927, 26137,
    192516, 129682, 137424, 42258, 121983, 90022, 43975, 96356, 142239, 200747, 207793, 145917,
    143639, 175162, 223094, 194619, 253958]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [167720, 39779, 6826, 59123, 167118, 79455, 115035, 22397, 63753, 183, 84411, 50503, 193212,
    70690, 44127, 29386, 76855, 744, 28716, 129291, 91543, 77924, 77904, 41139, 146919, 168885,
    180765, 59810, 51348, 114451, 9836, 77950, 61270, 25376, 51429, 7925, 10889, 70876, 98027,
    26137, 105916, 35503, 11421, 200747, 12227, 138677, 142779, 190757, 55701, 241948, 143639]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22, 59098, 40413, 77899, 44127, 95795, 158432, 39827, 63906, 25113, 50319, 135845, 141089,
    167125, 33620, 44293, 31244, 22605, 28049, 22359, 86149, 40525, 70706, 7158, 84409, 463,
    78656, 167, 39891, 107030, 64137, 203937, 25586, 107933, 90678, 115134, 29493, 184175, 22865,
    106616, 149220, 113307, 28483, 150984, 34254, 140298, 28628, 29710, 41181, 208776, 40551,
    87422, 175841, 251619, 101617, 18359, 91801, 164214, 25919, 18199, 24497, 180751, 175826,
    51178, 201980, 192253, 61278, 34566, 7251, 78699, 216247, 233199, 120840, 81437, 7972, 45090,
    118419, 45151, 97539, 158912, 17791, 164130, 184229, 115140, 17960, 34531, 120824, 78741,
    18894, 64268, 86070, 84472, 29904, 101943, 8439, 34328, 17724, 64122, 41015, 9030, 60783,
    64190, 200885, 189900, 121788, 73297, 73320, 102362, 127567, 159008, 184968, 2896, 192330,
    46650, 126951, 86430, 201310, 170390, 92359, 46850, 69549, 92702, 129686, 175880, 98802,
    64527, 209872, 193724, 93325, 100874, 9563, 39226, 35170, 147622, 42198, 1857, 184473, 201318,
    180556, 127777, 157427, 9123, 128900, 100802, 225203, 175912, 121868, 80852, 3000, 66760,
    128922, 206017, 31709, 8565, 176465, 70752, 127590, 198365, 158556, 34835, 23453, 220554,
    117842, 61713, 86699, 200952, 147772, 52723, 82335, 33833, 46989, 10115, 248445, 61769,
    114604, 2478, 10329, 24714, 159150, 194121, 53050, 35559, 185187, 20369, 26297, 108672, 52358,
    127698, 228200, 88215, 99697, 19503, 18798, 61236, 2611, 74162, 244150, 109050, 19632, 117803,
    220849, 137988, 71157, 71419, 9708, 125473, 170318, 147860, 195387, 98181, 138044, 65108,
    195499, 9785, 164479, 77076, 39918, 42646, 200195, 80039, 35761, 190201, 46956, 137424,
    138222, 92879, 217117, 53981, 90037, 117909, 180836, 102579, 35636, 53343, 93031, 4026, 4036,
    226451, 211296, 23589, 53403, 203184, 26335, 9604, 109193, 60404, 121212, 53509, 101644,
    134249, 194211, 180940, 121315, 160379, 173763, 215967, 92912, 71635, 152087, 30227, 107606,
    81267, 38699, 136382, 3653, 121682, 102969, 88317, 93150, 190405, 251873, 54904, 262015,
    249881, 224183, 117994, 177016, 119412, 142539, 116152, 20565, 67200, 90301, 195813, 36291,
    110059, 116294, 83084, 251912, 247074, 244440, 36436, 167483, 55542, 217672, 241899, 202302,
    23657, 253187, 185903, 247098, 23692, 110295, 244878, 152825, 87539, 88881, 90830, 83563,
    253060, 258108, 137088, 139227, 204446, 188096, 261482, 259660, 106603, 217145, 100604,
    143756, 233477, 21234, 211509, 237141, 204605, 251029, 143866, 224093, 159327, 157152, 204669,
    202459, 62667, 252036, 21365, 169990, 252056, 62694, 210426, 212586, 123289, 30467, 233543,
    253153, 204808, 171704, 139420, 227231, 113272, 252104, 227968, 254426, 111318, 80527, 177819,
    263073, 94658, 37568, 63163, 114090, 250170, 163960, 169228, 243831, 183493, 123792, 197230,
    262421, 235483, 108506, 230577, 252203, 94841, 258165, 153807, 106508, 41764, 153910, 252841,
    212365, 244109, 181904, 191564, 239672, 83725, 15864, 186876, 156212, 186886, 240917, 155291,
    251484, 133422, 205964, 191965, 233881, 89246, 41864, 33460, 91240, 168298, 208587, 227923,
    239599, 161966, 208618, 178195, 31679, 238238, 262393, 172512, 173912, 252269, 206241, 256137,
    247244, 223455, 41890, 63678, 146410, 30787, 84039, 222031, 89453, 244019, 105721, 250408,
    58813, 218516, 222071, 84115, 240856, 42164, 145407, 89572, 237411, 22133, 76782, 251735,
    163094, 178269, 97470, 239180, 22197, 50247, 151103]
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private noncomputable def c15 : List Nat := [6796]
private theorem eq15 : m14 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 4, -1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [6796]
private theorem eq16 : m14 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 4, -3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [70283, 197484, 33949, 67959, 22210, 68780, 22321, 33966, 16978, 100716, 22288, 31426, 78203,
    63794, 135862, 170018, 71000, 167729, 50365, 25101, 120505, 79682, 24100, 183, 44397, 70636,
    212449, 50401, 164070, 1099, 7126, 102091, 33600, 189697, 31800, 203138, 169970, 7575, 64045,
    81317, 87398, 59464, 129408, 188245, 44541, 78565, 51429, 96196, 189719, 19577, 7619, 59639,
    1126, 98990, 65064, 66056, 90702, 31477, 118296, 91640, 149926, 1357, 96058, 91561, 193563,
    69085, 34382, 87683, 81681, 26899, 128877, 180765, 50973, 45006, 98131, 1370, 72897, 125437,
    66687, 34690, 137970, 78018, 128834, 157294, 77037, 159112, 176716, 53553, 109578, 78039,
    34798, 81557, 19865, 96311, 47505, 66116, 101233, 121520, 10404, 173194, 121064, 138245,
    44333, 41126, 164197, 45048, 45229, 98155, 29479, 76921, 238966, 179042, 164365, 117618,
    137851, 71431, 102222, 140357, 45974, 121355, 92260, 84494, 158999, 102319, 176659, 147610,
    179451, 86442, 176283, 26727, 115538, 52973, 172976, 66550, 85011, 192623, 11361, 11429,
    18685, 61924, 85118, 11596, 185252, 53265, 176296, 10623, 239726, 82551, 88257, 118341,
    127965, 93433, 61251, 29028, 112582, 91033, 85875, 90749, 29770, 248264, 242835, 206043,
    243667, 245233, 165372, 126091, 13119, 229927, 13253, 231850, 110236, 36603, 138937, 165558,
    13346, 55662, 222441, 244308, 93592, 131438, 103986, 211429, 263099, 37010, 153205, 204571,
    199363, 37292, 80244, 256052, 219720, 251599, 101574, 228760, 95595, 263114, 105568, 179013,
    251713, 87571, 16550]
private theorem eq17 : m14 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 4, -3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [6796]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 8, -5) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [6796]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 8, -7) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [127364, 29386, 97629, 24061, 70602, 120516, 39994, 33543, 158470, 16910, 65858, 8265, 160025,
    209183, 90721, 28392, 963, 175866, 31257, 127343, 173987, 22955, 183254, 225637, 39143, 7193,
    189731, 120809, 84461, 91697, 42077, 70720, 155117, 203956, 38767, 23282, 8795, 105944,
    146709, 3103, 107798, 179774, 134789, 66247, 11955, 39209, 226487, 10743, 77428, 79082,
    101865, 242668, 147074, 239335, 175189, 241680, 75269, 208983, 141564, 177530, 111161, 95527,
    112107, 205380, 76504, 222043]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 8, -7) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [25006, 29386, 22511, 97629, 24061, 22436, 22541, 17204, 183702, 33543, 59250, 16910, 963,
    203412, 25433, 24317, 42407, 100412, 70970, 50464, 17597, 160025, 25949, 173706, 190008,
    183254, 43975, 179774, 39143, 34125, 84461, 91697, 42073, 155117, 105871, 71070, 23282, 8795,
    23311, 105944, 137888, 125647, 3103, 2353, 134789, 20335, 165000, 39209, 10743, 112446, 9589,
    147078, 215157, 55839, 239335, 175162, 93985, 177530, 37296, 95527, 256310]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 8, -5) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [70283, 23952, 39800, 25006, 33543, 29121, 33966, 16978, 100716, 31257, 31463, 22541, 29386,
    22615, 59208, 22436, 44397, 120505, 24100, 17204, 81317, 102091, 33600, 68335, 31426, 183,
    59150, 44333, 64045, 34227, 173706, 119821, 68443, 108752, 167729, 78326, 41242, 65865,
    120626, 141075, 149246, 71070, 151812, 59414, 44840, 59866, 193563, 34382, 98999, 50464,
    24317, 17597, 98155, 160025, 85664, 189849, 19629, 42551, 190008, 59983, 70742, 76921, 25949,
    105871, 81681, 31561, 92231, 77037, 109578, 155855, 136361, 66259, 180765, 96196, 128834,
    134295, 137851, 151919, 140357, 53553, 32034, 137882, 208795, 80910, 189991, 33819, 35809,
    11375, 142330, 156811, 39209, 216285, 122103, 40607, 35227, 85875, 183036, 66273, 34586,
    149926, 100412, 18101, 179042, 167372, 25985, 118711, 121834, 26001, 71431, 2949, 42609,
    121355, 38837, 34798, 61535, 84854, 9287, 81557, 34824, 179451, 125647, 156608, 42659, 32518,
    102544, 52277, 54504, 101233, 225453, 88143, 85118, 159602, 170549, 53265, 93411, 42112, 3553,
    3609, 212931, 54316, 102653, 169111, 175366, 47667, 93131, 52391, 87493, 47698, 248264,
    180228, 245233, 165372, 137006, 229927, 160245, 13253, 36575, 23673, 194356, 222842, 229961,
    236062, 241458, 183399, 5393, 175162, 137594, 204571, 199363, 248608, 37292, 245991, 123561,
    166586, 210978, 256083, 89389, 145284, 140198, 158391, 84211, 203846, 247315, 192177, 167074]
private theorem eq22 : m14 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 4, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [6796]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 8, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [6796]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (3, 8, -3) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [33949, 197484, 67959, 22210, 22321, 71000, 63794, 7126, 50401, 212449, 183702, 22511, 1099,
    70970, 188245, 68780, 71052, 189697, 203412, 31477, 70636, 59639, 1357, 98139, 91561, 65064,
    90702, 51429, 174275, 125437, 137970, 26899, 138245, 25433, 19577, 96062, 42073, 44541,
    164247, 238966, 2766, 23282, 102222, 183254, 176716, 147610, 130283, 115538, 52973, 53004,
    165056, 90791, 176296, 239726, 243667, 245895, 215157, 110236, 55662, 139204, 131438, 263099,
    187109]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [33949, 22210, 25022, 22279, 76887, 63885, 70582, 50401, 70970, 22459, 179145, 59390, 43428,
    44922, 50365, 183702, 59752, 101928, 7138, 71052, 203412, 164113, 119207, 188245, 492, 98139,
    7242, 44541, 91561, 51429, 65896, 51455, 90791, 28572, 25376, 18230, 120855, 164197, 137829,
    77122, 96062, 45273, 42073, 236652, 174275, 121755, 157415, 217098, 60876, 183254, 52496,
    65510, 217454, 130283, 99657, 53004, 20288, 96356, 165056, 142029, 89941, 100545, 53436,
    157515, 246350, 171112, 68691, 184091, 181312, 215159, 27241, 200021, 38425]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (1, 8, -1) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [25006, 22210, 95795, 33543, 64943, 33535, 63785, 33966, 24061, 16978, 50365, 22644, 17419,
    44333, 31426, 78203, 16910, 167, 50401, 188245, 108756, 22691, 59414, 102091, 63850, 22615,
    86149, 120505, 78334, 24100, 59340, 70636, 44397, 22541, 167813, 72647, 80711, 65340, 200671,
    39881, 25288, 84343, 197538, 159747, 90864, 34227, 108789, 44541, 34174, 25376, 25451, 96062,
    96225, 42073, 64045, 239194, 17549, 1317, 96022, 203412, 96196, 189719, 29223, 64122, 87408,
    149934, 76921, 247331, 34197, 169970, 119821, 120783, 160025, 7251, 207343, 194694, 91561,
    189797, 200850, 8051, 929, 72993, 73043, 98917, 107672, 18101, 66644, 187680, 64268, 78801,
    25949, 209183, 164113, 8390, 51053, 18174, 68140, 136741, 8124, 86072, 180108, 85664, 34469,
    193563, 184243, 45229, 90702, 78766, 17962, 51429, 120855, 77122, 84845, 84854, 46040, 52550,
    61063, 51892, 9032, 61345, 120378, 227411, 8722, 25985, 137851, 53533, 1709, 179865, 18559,
    112356, 99468, 206017, 60958, 24409, 125303, 38999, 106659, 46576, 176465, 189958, 127487,
    170338, 126951, 175770, 81557, 206452, 9311, 32055, 61328, 180780, 179042, 167372, 182364,
    2781, 9679, 45311, 225203, 77037, 183254, 195387, 66760, 140422, 120992, 170322, 184905,
    195499, 109567, 34780, 61535, 34824, 34845, 102544, 10023, 47505, 73872, 92912, 179774,
    183573, 53073, 170761, 117909, 165056, 87482, 4036, 127985, 211331, 93131, 102656, 85875,
    121117, 18435, 121755, 78395, 51702, 60876, 71431, 64216, 178409, 77048, 149345, 97554, 42609,
    121355, 39924, 176659, 86463, 61080, 220621, 30027, 196938, 130177, 19994, 20022, 30032,
    74226, 26156, 96554, 183161, 68875, 130283, 82335, 11244, 213055, 47022, 20220, 53787, 99587,
    3353, 203467, 190103, 197996, 227267, 32306, 92879, 52973, 134789, 53004, 11361, 136834,
    44007, 10356, 87962, 61937, 115754, 39209, 136363, 130126, 128877, 18773, 73681, 73452, 26934,
    88001, 99753, 170662, 87493, 96957, 47698, 60343, 189212, 117803, 147576, 23282, 198076,
    99386, 1921, 128832, 100802, 60886, 101644, 152129, 119218, 212324, 200930, 155359, 179467,
    60572, 117808, 65459, 134388, 149409, 228016, 54393, 61713, 170681, 3209, 242770, 147946,
    96344, 35501, 82378, 9489, 230396, 170540, 3864, 175343, 52916, 218632, 3445, 172976, 66550,
    90037, 159146, 61924, 229281, 28578, 114206, 157475, 114447, 10606, 10619, 100830, 81267,
    29743, 3609, 211310, 53436, 195587, 54330, 35725, 29770, 190056, 98228, 19934, 54341, 115378,
    33833, 212521, 174062, 182426, 96718, 96724, 53863, 136137, 118539, 90989, 172964, 3515,
    116003, 190407, 248264, 242835, 74652, 199010, 213373, 200271, 237207, 4322, 188058, 222702,
    224034, 126006, 228282, 152457, 251427, 119455, 88614, 72568, 24846, 258214, 137006, 90301,
    201375, 27183, 180567, 36291, 231906, 251020, 128106, 184107, 206546, 36476, 215157, 13253,
    129070, 204316, 36575, 36601, 69859, 122767, 116352, 141484, 138978, 155273, 62563, 83587,
    116441, 116478, 93474, 74969, 47787, 152875, 261252, 195231, 155735, 146879, 243501, 110460,
    47897, 242460, 178717, 116597, 158678, 139204, 214681, 36770, 99280, 93667, 163168, 99924,
    21189, 225075, 207947, 137128, 196115, 204605, 173806, 222196, 165838, 208974, 261321, 232513,
    158837, 14180, 263126, 199363, 228490, 237859, 200400, 211576, 100621, 248608, 128164, 227138,
    144049, 32927, 252658, 207139, 48394, 30477, 80244, 48433, 131776, 204808, 111138, 56585,
    119290, 48630, 242685, 240665]
private theorem eq27c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [252680, 161411, 252699, 177620, 153445, 206994, 199466, 249166, 14705, 204891, 217918, 257293,
    117145, 229636, 111299, 114833, 220463, 67532, 240162, 226018, 56972, 235043, 14957, 177825,
    230097, 194563, 6054, 181717, 199547, 227791, 48994, 135495, 228654, 132500, 252754, 94615,
    254032, 174187, 219915, 236342, 211879, 186520, 197230, 201272, 37612, 254448, 123844, 174352,
    252203, 230196, 230610, 108516, 132681, 21612, 252829, 186677, 100104, 104987, 259423, 144719,
    70134, 37800, 57566, 154139, 76056, 27673, 230229, 205147, 15578, 57604, 15615, 29330, 119128,
    243100, 57662, 218050, 57669, 76073, 133029, 221890, 87058, 186819, 27753, 155090, 176097,
    249273, 15737, 232629, 89000, 252877, 252882, 253267, 199814, 83721, 133359, 205283, 135681,
    133386, 160050, 154378, 175487, 220975, 188628, 175494, 238157, 49795, 214099, 97358, 252898,
    136521, 159363, 259433, 252920, 83899, 252935, 124376, 68556, 16233, 247660, 58161, 105517,
    206789, 235236, 95527, 101574, 41864, 67885, 38070, 31659, 243138, 169301, 233143, 98741,
    208618, 263114, 205380, 209106, 179019, 124457, 89389, 200021, 63656, 176205, 158335, 222031,
    16610, 154488, 249859, 202931, 76710, 27866, 30812, 240856, 146769, 85645, 31182, 220313,
    252994, 105777, 151103, 59063, 246316]
private theorem eq27c450 : m27c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0,
  1) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 2, -1) (1, 0, 1)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [70283, 33949, 16840, 70295, 77899, 22277, 39792, 25022, 68776, 44127, 167127, 39827, 168885,
    33620, 167729, 50305, 31231, 141089, 183, 44293, 25140, 24037, 268, 29386, 50464, 193212,
    70706, 31800, 71052, 68443, 158432, 50717, 237582, 31244, 84409, 34254, 25433, 150984, 8437,
    245555, 151812, 115140, 51455, 44468, 98155, 164247, 201980, 7748, 61278, 189823, 189849,
    71070, 215967, 42646, 28572, 120840, 120824, 141215, 41015, 34382, 129408, 26001, 159008,
    140357, 160377, 109578, 39918, 34798, 43975, 66259, 180765, 183036, 18898, 17724, 24317,
    45090, 98139, 34347, 19629, 220849, 159112, 164479, 125138, 198365, 179451, 9316, 156608,
    81233, 35384, 92427, 90022, 71571, 71307, 216285, 90791, 107606, 134624, 122370, 82622, 9589,
    18894, 59983, 137829, 29904, 87683, 71159, 61432, 108552, 73217, 127590, 80910, 220554, 84956,
    152024, 200195, 184298, 217017, 66939, 200970, 150010, 61769, 29007, 64527, 142330, 164992,
    85118, 10391, 10442, 26297, 71635, 125829, 47633, 32348, 38699, 203184, 175366, 35739, 47667,
    130509, 193805, 232298, 103370, 180228, 245219, 12652, 234948, 109984, 230438, 36233, 165372,
    20641, 229927, 207708, 160245, 219549, 222441, 120209, 202410, 217145, 100606, 175162, 204571,
    237141, 253076, 155545, 165874, 241680, 191188, 79392, 37292, 177528, 253153, 123561, 128286,
    253130, 223366, 95272, 174918, 232182, 235804, 233883, 89246, 261007, 168298, 249846, 230634,
    263136, 16550, 145284, 158365, 218516, 84115, 145407, 97470]
private theorem eq28 : m27 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 4, -1) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [23952, 29121, 100716, 101928, 63885, 135845, 6930, 28882, 33600, 50503, 40525, 17045, 44922,
    198059, 7242, 29493, 64137, 7365, 394, 45067, 203937, 105871, 78699, 31526, 78656, 28049,
    7182, 164214, 25919, 90678, 40434, 59866, 173706, 101617, 43428, 19577, 70742, 44840, 18066,
    229783, 129401, 192253, 236652, 174275, 117687, 42198, 81681, 31561, 91356, 189991, 217454,
    151187, 211222, 100545, 88280, 157515, 81317, 34586, 97539, 84472, 98999, 244150, 60783,
    190008, 149320, 157415, 107098, 217098, 157427, 179152, 102261, 92359, 69549, 65510, 101233,
    99657, 20335, 180836, 127698, 23589, 2611, 237059, 243667, 182545, 213592, 244557, 184091,
    160148, 181312, 253197, 27241, 137594, 21234, 253970, 38425, 158391, 247315]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 8, -1) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [59098, 197484, 63794, 100716, 170018, 22359, 76887, 135845, 167684, 179143, 963, 97629, 7126,
    1097, 29493, 25113, 19577, 120626, 64137, 180751, 78699, 174275, 33996, 78656, 164214, 90678,
    68337, 65064, 70720, 238966, 173706, 208776, 81317, 84461, 84472, 192253, 51501, 69549, 26899,
    138245, 492, 212449, 33600, 41126, 137814, 25919, 244150, 109050, 42198, 81681, 64190, 31561,
    2766, 190008, 157427, 102222, 2949, 32034, 147610, 23453, 3103, 217117, 114604, 53981, 169023,
    194121, 10404, 180836, 127696, 176296, 175987, 93031, 3553, 23589, 128652, 53403, 243667,
    20744, 160148, 253187, 263099, 21234, 43073, 93985, 224762, 212850, 208587, 256310, 173912,
    187109]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 8, -3) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38, 197484, 114160, 170018, 25113, 63794, 27944, 78309, 38510, 167684, 17045, 39891, 76887,
    6930, 63885, 24077, 28882, 41110, 29493, 148, 90678, 66044, 29584, 33996, 34010, 78656, 40459,
    64137, 227376, 65064, 50980, 7158, 7126, 352, 963, 1097, 34580, 189731, 25919, 66056, 69041,
    81681, 492, 19577, 192264, 90706, 97539, 137814, 84461, 229783, 64302, 197562, 121720, 117687,
    42200, 2766, 206281, 107237, 2949, 146692, 184759, 225637, 84587, 3103, 69549, 159587, 200915,
    109305, 154769, 151187, 39939, 87984, 91033, 109193, 243667, 4394, 182559, 252481, 122535,
    67271, 253197, 244308, 93985, 250729, 208587, 173912]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 8, -3) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [38, 29121, 63794, 114164, 78309, 100716, 170018, 252, 135845, 101928, 28882, 50503, 33600,
    38510, 42420, 6934, 17045, 63885, 198059, 148, 6956, 173939, 44922, 45067, 158481, 227376,
    66044, 69041, 101617, 59771, 43428, 7242, 7365, 31526, 352, 95974, 963, 1097, 192264, 45019,
    34580, 90706, 39840, 174275, 35071, 151187, 118544, 157515, 7126, 81317, 7182, 84461, 18066,
    125430, 117687, 31561, 206281, 190008, 125242, 157415, 45284, 78039, 91356, 23100, 69549,
    65510, 26675, 154762, 102860, 200915, 109305, 157351, 211222, 87984, 218384, 23589, 86123,
    113953, 26367, 237059, 182545, 213592, 253197, 247315]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [70283, 33949, 197484, 70295, 77899, 68780, 44127, 63794, 76887, 33620, 167125, 183, 97629,
    50305, 312, 29386, 31231, 167729, 39891, 44293, 27944, 193212, 24077, 170018, 25113, 268,
    167684, 33996, 70706, 150481, 183702, 212449, 98930, 50933, 84409, 352, 91783, 7126, 101961,
    208774, 89676, 25433, 963, 66056, 238966, 201980, 31244, 108802, 19577, 64137, 50815, 176606,
    31839, 180751, 25101, 7158, 40459, 1097, 100147, 189731, 90678, 34254, 70720, 34382, 29584,
    17259, 38601, 98155, 91697, 50980, 78699, 61278, 41015, 34328, 150984, 65064, 229783, 492,
    118296, 51480, 45090, 184653, 98990, 137814, 25919, 84461, 117687, 81681, 34950, 52435, 70856,
    8795, 140357, 53553, 26576, 114604, 66247, 190327, 102579, 180765, 41224, 101943, 41126,
    22955, 129368, 84472, 28010, 1857, 121122, 220849, 91985, 121212, 77076, 125138, 29653,
    127590, 128928, 147614, 125337, 225637, 215967, 184789, 220554, 92680, 81922, 90022, 43975,
    142330, 180836, 26899, 138245, 118341, 77428, 98139, 121720, 183760, 60783, 87683, 19629,
    8488, 2766, 71159, 71419, 91970, 157294, 71180, 192330, 2949, 164479, 8912, 149257, 179451,
    84587, 80927, 87791, 101652, 81191, 9902, 100452, 61605, 115694, 174022, 79729, 32296, 77344,
    3103, 80039, 52723, 46989, 97648, 92411, 200970, 109305, 53898, 92827, 146854, 151187, 66223,
    217117, 2478, 39939, 10404, 130082, 71317, 71635, 127696, 53265, 176296, 93031, 239726, 53403,
    148011, 176764, 112442, 74162, 91033, 9589, 109193, 216858, 88317, 206043, 54948, 243667,
    142587, 130687, 12738, 182559, 109984, 252481, 55245, 204241, 165372, 171138, 147074, 229927,
    20744, 110236, 204347, 222441, 202410, 93592, 119513, 181515, 100606, 204571, 211509, 237141,
    175189, 202458, 208983, 37292, 177530, 212850, 166527, 67750, 100290, 146206, 253128, 58106,
    253635, 39647, 21835, 233881, 218480, 261007, 208581, 95595, 235441, 173912, 249846, 145231,
    251713, 16550, 187109, 133787, 76563, 218516]
private theorem eq33 : m27 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [59098, 22, 25022, 71000, 22321, 141089, 25140, 158432, 135845, 22359, 29454, 71052, 184175,
    31800, 39827, 8437, 29493, 70970, 129408, 168885, 237582, 78656, 42407, 50717, 203138, 115140,
    18898, 91640, 18359, 164214, 120626, 192253, 71070, 173706, 40551, 109050, 190008, 34798,
    18685, 18894, 164197, 45048, 68337, 31565, 87753, 157427, 26001, 159008, 102222, 32032,
    137882, 19865, 64527, 53050, 35559, 85118, 107606, 134624, 23589, 93433, 2611, 181314, 138937,
    165554, 253187, 249495, 239335, 131438, 175162, 21234, 191188, 253153]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [59098, 67959, 22, 22321, 71000, 59464, 158432, 135845, 22359, 28392, 76905, 39994, 39827,
    78656, 34010, 115140, 175866, 70602, 71053, 42377, 173987, 141777, 203138, 18685, 158470,
    8267, 59639, 118419, 1368, 120342, 192253, 109050, 24667, 53050, 79082, 8437, 34580, 164197,
    45048, 18359, 1126, 24329, 164214, 174434, 120809, 197562, 87757, 102222, 176716, 34798,
    51577, 52523, 201310, 173763, 145650, 64527, 39118, 39143, 193724, 11955, 19503, 107606,
    99714, 82551, 102012, 23589, 93433, 2611, 109527, 90749, 242668, 210930, 253187, 249495,
    244308, 239335, 131438, 21234, 158124, 251037, 111161, 218222, 222043]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [59098, 63753, 22, 25022, 93, 22321, 141089, 70998, 135845, 22359, 168885, 29184, 29454, 17148,
    25140, 24037, 71053, 39994, 78309, 38510, 34010, 76905, 227376, 115140, 44678, 16816, 70602,
    157027, 69041, 18685, 72435, 51001, 120615, 192253, 78771, 206281, 23272, 121193, 2018, 7748,
    28572, 18894, 18898, 25875, 34580, 120809, 66044, 8365, 197562, 87757, 26001, 52507, 51577,
    52523, 184759, 68494, 114418, 42742, 115631, 39143, 145610, 182454, 182350, 125829, 102012,
    79082, 249469, 13092, 236803, 249495, 244308, 241779, 239335, 191188, 253153, 111161, 219736,
    91271]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [22277, 25022, 16840, 184555, 39827, 141089, 25140, 16816, 78309, 76905, 17148, 168885, 24037,
    71052, 41049, 237582, 38510, 78656, 164056, 227376, 124967, 69041, 63885, 34010, 157027,
    129408, 7748, 18898, 42407, 72435, 120615, 115140, 206281, 23272, 26001, 145610, 182350,
    134632, 28572, 24317, 34580, 164214, 66044, 197562, 42200, 31565, 159008, 73217, 34798, 52507,
    184759, 81233, 159587, 200915, 61793, 64527, 53050, 107606, 99715, 125829, 234944, 249469,
    253197, 244308, 239335, 253098, 191188, 253153, 111161, 161910, 235804, 250729, 230634,
    258262, 91271]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [70283, 38, 33949, 16840, 197484, 16816, 25022, 68780, 63792, 167125, 114160, 184555, 168885,
    50305, 31231, 167729, 38510, 44179, 27944, 141089, 170018, 268, 17076, 28882, 76885, 70594,
    167684, 164012, 24077, 17148, 352, 78309, 24037, 33986, 25140, 50380, 7126, 34010, 28902,
    95862, 25101, 212449, 90678, 184173, 207010, 193581, 41049, 44678, 184569, 7158, 25433,
    227376, 66044, 69085, 34382, 19577, 66056, 69041, 115140, 180198, 63885, 7748, 28572, 100147,
    34580, 189731, 7650, 175272, 229783, 29584, 71141, 492, 180765, 41224, 40459, 25875, 192264,
    97539, 87757, 206281, 1532, 190327, 108802, 38601, 18898, 963, 71052, 91640, 34531, 22955,
    137829, 137814, 29904, 34328, 117687, 23272, 121193, 51577, 220554, 109106, 33819, 136651,
    196954, 90022, 43975, 142330, 145610, 118341, 77428, 79082, 59983, 101943, 41126, 1097, 72435,
    184653, 72897, 28010, 197562, 121720, 60783, 42200, 87683, 19648, 2766, 69434, 157294, 73217,
    32032, 146692, 127590, 184759, 225637, 46071, 198884, 69518, 151180, 137629, 129999, 3103,
    80039, 159587, 10103, 134591, 2409, 141347, 136910, 20196, 200915, 109305, 47150, 214744,
    109317, 183313, 170604, 19374, 150575, 61793, 42759, 67039, 11468, 88173, 130082, 71317,
    125829, 40807, 80077, 9589, 237611, 243667, 55189, 160547, 155165, 182559, 252481, 160589,
    178611, 249469, 103604, 253197, 249495, 204347, 222441, 110357, 226356, 171359, 178691, 55763,
    244308, 241779, 260245, 93592, 217864, 48095, 100606, 162524, 177528, 48415, 230004, 153379,
    219736, 166751, 184406, 101917, 199947, 250729]
private theorem eq38 : m27 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 4, -3) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [77899, 22277, 70295, 39800, 158432, 59257, 44127, 6930, 31244, 193212, 183, 238966, 148, 44293,
    25166, 98990, 29386, 97629, 33620, 61278, 98155, 203019, 52435, 41110, 98170, 41015, 8365,
    220849, 149320, 71159, 159008, 107237, 215967, 64527, 164992, 54948, 109984, 165372, 116408,
    211509, 128286, 253635, 235804, 233883, 249846, 230634, 258262, 91271]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 8, -5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [70295, 23972, 44127, 163977, 59257, 183, 70998, 193212, 44293, 238966, 31244, 24135, 98990,
    39994, 65064, 8365, 97629, 33622, 61278, 184586, 25919, 51001, 203019, 52435, 42742, 47690,
    93, 18199, 120809, 41015, 183760, 220849, 71159, 117618, 45349, 2157, 45370, 192330, 92680,
    52723, 11342, 47614, 146852, 39143, 102012, 142587, 165372, 83499, 239335, 211509, 143806,
    256912, 135368, 253635, 233881, 218480, 95595, 91271]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 8, -7) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22277, 23972, 101, 39800, 158432, 163977, 59257, 148, 31244, 17241, 6934, 39994, 25166, 50475,
    98990, 60080, 24135, 59306, 97629, 146640, 68072, 17316, 98170, 1263, 51001, 7552, 203019,
    8365, 200735, 45370, 41110, 120809, 17865, 118242, 98999, 61297, 220849, 149320, 52435, 61432,
    2157, 155807, 81231, 42742, 164992, 69232, 69701, 142587, 55216, 244557, 130975, 211509,
    161365, 222236, 128286, 235804, 233881, 218480]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 8, -7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [22277, 23972, 101, 39800, 44127, 167849, 158432, 252, 59257, 148, 6934, 17241, 17112, 29386,
    196877, 193212, 50416, 25166, 146640, 22806, 68072, 203019, 60080, 59306, 43921, 33620, 61278,
    98170, 51001, 24342, 149320, 41110, 90706, 1263, 17865, 61297, 41385, 61432, 121868, 142300,
    64527, 43757, 216320, 69701, 109984, 4683, 244557, 130975, 113999, 128286, 14528, 235804,
    233883, 263165, 91271]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 8, -5) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [38, 16840, 39800, 22277, 25022, 63792, 68776, 44127, 107142, 168885, 101, 167125, 131, 31203,
    114164, 168384, 6934, 28502, 17045, 78309, 252, 29386, 38510, 31231, 167180, 183, 24037,
    24077, 352, 6956, 141089, 28882, 158432, 25140, 41110, 50380, 193212, 170018, 50503, 148,
    25433, 89666, 34580, 167847, 33719, 7126, 207010, 17112, 98155, 167793, 68443, 193434, 168352,
    184569, 192264, 98170, 77923, 31792, 18898, 90706, 125062, 158481, 51300, 42354, 22806, 7748,
    28572, 71052, 141215, 72816, 227376, 39840, 66044, 51455, 189762, 963, 184653, 178342, 84461,
    201257, 68995, 507, 66056, 115140, 34555, 24342, 51480, 95974, 45019, 34347, 69041, 64302,
    113194, 168405, 119849, 8422, 129408, 59771, 196922, 45966, 38601, 24317, 1097, 119215, 1532,
    45389, 66806, 80869, 240357, 218384, 162370, 63885, 18894, 180765, 59983, 41126, 137829,
    44579, 98999, 206281, 23272, 125242, 115278, 149320, 45284, 198780, 2830, 61432, 121868,
    140357, 108552, 73217, 179152, 127590, 198365, 80910, 217357, 232245, 61707, 3103, 200195,
    159587, 89921, 2384, 200915, 90022, 154769, 52952, 151187, 43975, 64527, 108118, 91022,
    169029, 71307, 40169, 82090, 122370, 113953, 61278, 7182, 34531, 188666, 98139, 72897, 8667,
    117687, 31565, 157415, 216111, 159008, 107237, 61488, 137562, 47288, 121016, 147715, 100797,
    185092, 32032, 188816, 78039, 215967, 51617, 23100, 129940, 129979, 137629, 47401, 149398,
    73836, 32296, 35357, 84956, 52701, 35384, 183275, 134591, 150074, 137432, 134772, 19313,
    19332, 20196, 183301, 9517, 150567, 34891, 98214, 66247, 164992, 2530, 113925, 41515, 10446,
    130082, 47633, 121670, 32348, 38699, 86123, 40807, 185084, 141145, 79848, 26367, 77997,
    193805, 109984, 252481, 4683, 160589, 4850, 253197, 116408, 91188, 211350, 185958, 221633,
    178691, 55763, 244308, 260245, 114801, 100606, 143766, 162524, 93985, 48415, 249574, 128286,
    188993, 204844, 258203, 139560, 56788, 217942, 225092, 194433, 161484, 80561, 132430, 94632,
    57030, 68932, 238807, 72225, 257412, 168265, 249314, 49681, 133328, 220148, 49746, 191869,
    106328, 174900, 101917, 27811, 209814, 259455, 235804, 233883, 250729, 58380, 235823, 230634,
    158382, 41947, 162243, 124784, 224006, 162891]
private theorem eq43 : m27 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 4, -1) (1, 0, 1) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [167720, 70283, 33949, 101928, 50305, 167729, 163976, 118213, 43428, 198059, 42420, 173939,
    86129, 17279, 72661, 7439, 189849, 33620, 31999, 146919, 35071, 71571, 44468, 29904, 34382,
    184834, 60405, 179451, 26137, 174022, 65510, 86733, 185140, 10103, 159829, 12652, 159863,
    36233, 83048, 72579, 236369, 113999, 217145]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 8, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [70283, 197484, 70295, 33949, 16816, 77899, 167729, 50305, 268, 167684, 33986, 90678, 25166,
    27944, 7158, 34010, 492, 189731, 41015, 29584, 71159, 52435, 190327, 33620, 108802, 97539,
    29904, 34328, 34382, 197562, 42200, 220849, 2766, 225637, 179451, 54948, 243667, 182559,
    122535, 36233, 165372, 178611, 249469, 222441, 249846]
private theorem eq45 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 8, -3) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [70283, 197484, 23972, 33949, 16816, 50305, 167729, 17148, 268, 70594, 167684, 43428, 50416,
    25166, 59257, 43921, 17279, 189731, 7439, 51423, 59306, 27944, 17241, 34010, 41049, 203019,
    33620, 68072, 175272, 180198, 197562, 190327, 44468, 1263, 29904, 95862, 59810, 17865, 34382,
    61297, 60405, 102782, 145610, 216320, 182559, 122535, 244557, 178611, 110357, 113999, 219736,
    263165]
private theorem eq46 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [167720, 33949, 187297, 23972, 28369, 118213, 101928, 43428, 6907, 86129, 198059, 17279, 44702,
    59306, 7439, 25166, 228, 72661, 1263, 189849, 112940, 50416, 44287, 146919, 34305, 164170,
    164957, 71571, 44468, 59358, 31999, 120760, 168820, 197494, 169342, 235457, 61297, 197562,
    184834, 71242, 10862, 52034, 102273, 86522, 70885, 87827, 53935, 10290, 159863, 248419,
    244557, 207660, 83048, 247825, 110092, 110353, 113999, 216576, 161917, 182138]
private theorem eq47 : m43 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 8, -1) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [22279, 39800, 44127, 68776, 28369, 40413, 23991, 16978, 22292, 101928, 28882, 17128, 6930,
    6956, 131, 22436, 183, 63885, 50401, 168885, 89666, 30881, 50503, 41110, 24100, 65009, 38553,
    168352, 43428, 78326, 87398, 17045, 63992, 28500, 44468, 193212, 189645, 22605, 50464, 22615,
    72661, 64268, 7182, 91801, 23195, 125062, 17491, 34174, 25433, 59983, 1317, 164070, 187718,
    44922, 25449, 198059, 119821, 40901, 84359, 188666, 45067, 43415, 245555, 167847, 163289,
    41242, 170077, 247331, 126858, 194696, 113729, 61270, 80711, 29403, 175803, 40434, 189719,
    24317, 18066, 188783, 113311, 39840, 168405, 184628, 17761, 45156, 45273, 248503, 137829,
    77122, 141215, 136050, 710, 42094, 157203, 42420, 744, 248493, 198258, 18174, 41084, 97883,
    18101, 51348, 51429, 236652, 162929, 140304, 66259, 189849, 98999, 201976, 8173, 71070, 84499,
    45019, 17865, 113591, 8144, 96225, 18894, 129501, 121868, 34780, 9010, 117687, 169042, 189900,
    149320, 157415, 102362, 1963, 198780, 219123, 159008, 155474, 121202, 8800, 115206, 65421,
    109567, 84841, 39924, 91356, 46056, 40069, 215967, 61063, 70885, 9807, 7629, 60343, 25744,
    31561, 227395, 71141, 147576, 60876, 118711, 203698, 2830, 107237, 61432, 23311, 45389, 66762,
    147715, 45966, 92205, 127487, 179152, 203766, 9316, 80927, 88061, 155359, 176412, 61601,
    184506, 3209, 68875, 224397, 18416, 214448, 163361, 192330, 213222, 189941, 47288, 42464,
    1750, 100797, 71444, 92359, 51617, 179467, 80020, 167953, 175146, 54341, 192415, 192529,
    113218, 82218, 138160, 61106, 129995, 61643, 47401, 235550, 3054, 136870, 11118, 46879, 65510,
    26675, 138510, 154762, 102860, 73872, 213055, 47022, 53804, 92427, 19348, 29855, 66984,
    146568, 87911, 90022, 9517, 29007, 64527, 159146, 30148, 88135, 61937, 28582, 71307, 10442,
    71317, 100863, 198918, 71635, 74046, 53190, 87446, 67053, 129736, 73442, 106808, 77116, 54246,
    109540, 35739, 82622, 108212, 138025, 98181, 140422, 127835, 163755, 26044, 185092, 134367,
    129940, 84889, 73419, 149398, 73836, 228024, 26661, 35745, 86699, 130031, 82333, 26723,
    136910, 11230, 93266, 73949, 121983, 85856, 20271, 162985, 230396, 203471, 176891, 147704,
    43975, 99641, 61769, 66550, 101233, 130076, 2530, 187891, 217468, 230859, 35170, 99697,
    134632, 67061, 100545, 42112, 155876, 125829, 121670, 32348, 38699, 115455, 138300, 20456,
    44076, 188894, 39272, 141145, 26367, 157515, 82152, 134265, 26137, 77344, 102544, 28232,
    211286, 212523, 119757, 19332, 168055, 154769, 118544, 159602, 216285, 42773, 212801, 46378,
    237059, 32374, 79095, 117954, 114608, 30249, 134900, 103113, 195605, 88356, 207470, 258325,
    103304, 263175, 180039, 74627, 117968, 88402, 211012, 202118, 4258, 260172, 4282, 140580,
    181108, 221500, 255370, 157645, 242865, 190538, 252424, 159863, 227541, 83006, 228282, 185659,
    155165, 20567, 185682, 85307, 110026, 90343, 247825, 244258, 20641, 152543, 20689, 255881,
    194910, 215159, 129070, 122736, 217710, 36603, 137049, 88779, 221130, 232085, 209380, 155273,
    27270, 13546, 119083, 47787, 258341, 179820, 103774, 262668, 145917, 55763, 201180, 181436,
    213636, 152993, 204446, 241072, 260245, 218829, 36805, 212178, 226656, 171439, 213697, 93703,
    251773, 160907, 209966, 168171, 143639, 186227, 13992, 163840, 217145, 225065, 191083, 228434,
    94030, 236406, 199363, 213742, 144049, 208044, 140825, 191188, 111138, 244382, 246020, 67517,
    94212, 212635, 226396, 204844, 201197]
private theorem eq48c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [48688, 225956, 177620, 211688, 149569, 231494, 14734, 202561, 258203, 139560, 248004, 113121,
    231107, 149632, 67532, 94443, 5819, 194433, 101398, 173337, 148622, 114977, 98067, 174858,
    5969, 6054, 161586, 94677, 249740, 118407, 132573, 254698, 161619, 249188, 186520, 249204,
    108506, 238785, 253252, 104864, 161686, 139692, 240280, 27616, 233771, 218469, 27716, 205194,
    144800, 77758, 234733, 135622, 76137, 146202, 253275, 228735, 261769, 230242, 105247, 246904,
    57955, 144923, 259641, 85977, 251484, 215609, 106328, 133452, 105323, 27760, 202821, 111872,
    257649, 210633, 27811, 105494, 235804, 256581, 250729, 261092, 146320, 145113, 133656, 58380,
    223758, 253677, 221993, 16450, 206806, 263190, 145178, 95618, 209098, 176205, 241404, 187158,
    210697, 222328, 146416, 158365, 182914, 166994, 145355, 89521, 41947, 198512, 76782, 248122,
    154562, 87384]
private theorem eq48c450 : m48c0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1)
  c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 2, 1) (1, 0, 1) (c48c0
  ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [38, 167720, 6812, 23952, 25022, 30858, 118213, 77, 22397, 114164, 28401, 39827, 167127, 101,
    22591, 44165, 33559, 146640, 29386, 17419, 29144, 173939, 134062, 17153, 70690, 167180, 25136,
    150, 77950, 63858, 41999, 217310, 44333, 22806, 187322, 77904, 252, 38510, 39859, 167793,
    98930, 173676, 182930, 90673, 200671, 59358, 137693, 106529, 182970, 28716, 50888, 197494,
    8018, 65175, 107933, 24562, 23159, 7962, 43474, 25376, 38897, 72681, 18092, 25339, 22459,
    98981, 98170, 84324, 7365, 17832, 59810, 69041, 102134, 25949, 183209, 114451, 45077, 59638,
    28630, 84614, 91713, 60303, 7242, 146919, 66644, 85843, 107098, 2126, 46071, 192399, 66827,
    20108, 54372, 78213, 95963, 41128, 68425, 70742, 59988, 45257, 175841, 189732, 168820, 59866,
    179046, 159766, 184968, 34722, 64232, 1688, 45883, 129441, 180827, 121437, 53574, 79996,
    11811, 183269, 70409, 105916, 121989, 54478, 190326, 125763, 65933, 96062, 41359, 17751,
    190008, 71242, 19003, 179740, 70876, 140357, 45758, 136855, 34684, 45930, 28536, 52118,
    160377, 121370, 19845, 101066, 96433, 121399, 145653, 9836, 52571, 146685, 9452, 114509,
    115378, 114425, 98786, 3117, 3163, 147658, 74244, 175880, 137424, 164791, 11294, 52824, 26227,
    53943, 92877, 34892, 20288, 84741, 187870, 135926, 3993, 129700, 54589, 188912, 192684, 62296,
    138677, 12669, 214979, 246257, 181293, 55701, 168152, 116514, 236383, 27332, 163520, 207935,
    43063, 129087, 32884, 198024, 189627, 37388, 252135, 106221, 254426, 150780, 153578, 174845,
    246729, 107003, 259577, 210044, 99146, 15324, 33098, 206690, 227171, 199798, 196628, 238169,
    202768, 135781, 168681]
private theorem eq49 : m48 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 4, 3) (1, 0, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [6826, 167118, 59123, 29121, 25039, 25113, 117520, 115035, 176241, 97493, 419, 31268, 44145,
    212, 33543, 7780, 70582, 33639, 201257, 77924, 44872, 40501, 66273, 129387, 91747, 46850,
    95876, 180765, 8437, 60223, 86228, 198284, 69163, 38933, 61488, 147785, 44840, 18371, 173959,
    117564, 65098, 79618, 198796, 32446, 29986, 99448, 97593, 40667, 11865, 214596, 52907, 32631,
    70785, 36221, 98387, 218786, 259038, 263214, 56838, 75601, 144941]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 8, 7) (1, 0, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [167118, 59123, 100716, 25039, 29121, 25113, 419, 25006, 44293, 70565, 212, 394, 7780, 17520,
    44872, 33622, 158432, 70582, 8437, 50830, 86228, 85664, 113194, 91747, 46850, 17724, 66273,
    44840, 7251, 91783, 9002, 164303, 164365, 26555, 80910, 74216, 129682, 167729, 180765, 1162,
    60022, 121755, 207365, 227337, 198796, 184986, 2923, 99450, 97593, 192516, 35357, 10023,
    11865, 138222, 214596, 81973, 82048, 103488, 98387, 257293, 56838, 75601, 262418, 213921,
    89000]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 8, 5) (1, 0, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [64943, 187297, 29121, 16840, 44145, 33543, 172721, 22691, 68995, 31526, 87666, 170200, 50365,
    120831, 7439, 129387, 113194, 17724, 65332, 7251, 72897, 115134, 164303, 19008, 61488, 147785,
    129682, 9479, 35071, 52292, 107142, 50517, 95876, 169334, 209183, 121755, 26001, 125512,
    42604, 18559, 29986, 73217, 46719, 80910, 102734, 19934, 200940, 102782, 10023, 11865, 28254,
    99619, 234663, 39093, 98214, 223901, 261926, 36221, 90293, 5287, 248324, 257293, 191315,
    48869, 72207, 262418]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 8, 5) (1, 0, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [64943, 6826, 167118, 187297, 59123, 172721, 25039, 117520, 22691, 31268, 33543, 33639, 7780,
    201257, 77924, 44145, 120831, 129387, 29350, 22358, 18204, 18371, 198284, 19008, 38933, 40667,
    147785, 9479, 107142, 50517, 95876, 118285, 60223, 79727, 71052, 44840, 7251, 72897, 34500,
    69163, 180250, 42604, 32446, 29986, 99448, 109069, 46719, 45558, 102734, 185110, 102782,
    61137, 96560, 11865, 52907, 218786, 140748, 154883, 56838, 75601]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 8, 7) (1, 0, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [6812, 25022, 23952, 100716, 64943, 33535, 118213, 16840, 25006, 33543, 29121, 50305, 39827,
    141089, 167127, 163976, 108752, 31203, 167180, 29386, 173939, 33620, 167729, 86149, 17419,
    24037, 252, 158432, 22541, 22425, 44333, 31231, 67989, 59369, 182970, 43474, 50517, 70742,
    45257, 98155, 89734, 29424, 207343, 7705, 17545, 7365, 193435, 28730, 59153, 197494, 25949,
    113194, 173706, 183036, 8437, 71052, 7242, 91561, 72681, 129401, 167224, 72647, 7251, 96062,
    107933, 85664, 51455, 174275, 34555, 98917, 31526, 23282, 60187, 17724, 164238, 115140, 66644,
    91747, 9006, 25985, 107098, 128834, 22459, 95963, 175841, 160025, 121755, 217098, 179740,
    184968, 121355, 46719, 185140, 127139, 180765, 65332, 179046, 190008, 26001, 184986, 175930,
    1688, 31709, 106659, 26555, 52118, 80869, 160377, 208795, 121399, 189991, 86463, 87793, 11811,
    35357, 241799, 3163, 170681, 200195, 10023, 74244, 129682, 10103, 92912, 53004, 11361, 121555,
    90770, 90791, 74080, 60699, 236670, 89943, 90164, 211310, 40607, 86123, 129789, 35725, 125430,
    175290, 60886, 140357, 34684, 196922, 117645, 42609, 34798, 80910, 96433, 99538, 66827, 77273,
    185110, 115378, 61713, 152024, 137424, 138222, 11244, 3369, 92857, 20288, 156815, 85118,
    64530, 142239, 107606, 106020, 11651, 81267, 88280, 35211, 92521, 185423, 102660, 103488,
    223901, 165278, 109984, 213592, 36233, 137006, 90301, 118044, 55412, 215116, 229935, 160245,
    13253, 244458, 202302, 262988, 148382, 152886, 236369, 203542, 189648, 173271, 242460, 253346,
    114801, 175162, 137128, 43063, 263228, 241680, 79392, 30477, 253153, 209867, 80376, 257293,
    111299, 37388, 252135, 254426, 111318, 259577, 236342, 186570, 252203, 215433, 216239, 126431,
    195299, 162720, 161828, 182868, 232182, 135781, 244012, 145284, 133876, 158391, 247315, 97470,
    220313]
private theorem eq54 : m48 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 4, 1) (1, 0, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [70283, 38, 187297, 77, 114164, 44165, 77899, 22397, 25039, 25113, 59390, 77904, 31257, 167157,
    146640, 167695, 44293, 39859, 64045, 68443, 34227, 84411, 394, 137693, 7315, 124897, 63858,
    45077, 7962, 7439, 69041, 44872, 159766, 114451, 2126, 121437, 190326, 70582, 23159, 65175,
    17751, 146919, 179134, 9030, 207365, 84649, 99450, 96191, 192516, 114425, 105916, 54478,
    115597, 92877, 3993, 180985, 82048, 29743, 175366, 164906, 79848, 85875, 68691, 177203,
    181293, 67271, 217756, 98387, 143308, 203567, 99924, 237826, 204605, 196628, 202768, 262840,
    161917, 162196]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 8, 3) (1, 0, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [70283, 33949, 95795, 77899, 114164, 31257, 33600, 50365, 81317, 44293, 64045, 31244, 31426,
    394, 189732, 68443, 96196, 34227, 150984, 105871, 176246, 120505, 164214, 41015, 141075, 167,
    59340, 7748, 42073, 203937, 59866, 167372, 220849, 60404, 175912, 121437, 182426, 211222,
    180836, 78656, 120840, 44840, 76921, 34382, 9030, 19629, 71159, 77037, 109578, 84854, 42646,
    61560, 192516, 69549, 130283, 96724, 190103, 3993, 117909, 180985, 165056, 4036, 29743, 23589,
    85875, 103370, 165253, 182545, 68691, 207708, 116352, 235680, 99924, 237826, 204605, 228490,
    123561, 258190, 202931, 145407]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-1, 8, 1) (1, 0, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [70283, 167720, 38, 33949, 187297, 95795, 114164, 101, 148, 197538, 39859, 50380, 167, 38510,
    7126, 34227, 7439, 69041, 50365, 176246, 25615, 63858, 59340, 7748, 90706, 178342, 158481,
    34382, 24342, 60405, 35071, 17279, 17962, 95974, 31999, 84614, 42073, 146919, 209183, 125242,
    8722, 42587, 77037, 105916, 2384, 182426, 190103, 211222, 92877, 117909, 91104, 93622, 258190,
    161917]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 8, 1) (1, 0, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [38, 167720, 187297, 22397, 114164, 120537, 146640, 176246, 38510, 101, 148, 50365, 50380, 7126,
    39859, 167793, 77904, 22591, 107142, 137693, 201257, 135897, 45077, 59638, 68995, 84821,
    69041, 33719, 24342, 63858, 59358, 23159, 65175, 50888, 178342, 7439, 179134, 114451, 45758,
    45930, 102734, 105916, 35071, 41128, 84614, 17751, 42073, 72897, 146919, 209183, 183209,
    26414, 125512, 64232, 61488, 18559, 129441, 73217, 145653, 121437, 192399, 114509, 102782,
    183161, 2384, 28254, 53924, 115597, 92877, 26267, 3993, 201919, 102896, 185346, 234940, 55701,
    93622, 191315, 150780, 153578, 246729, 210044, 72207, 262418, 215414, 196628, 258190]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 8, 3) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [38, 167720, 64943, 33535, 187297, 16840, 25022, 118213, 25006, 33543, 86129, 114164, 38510,
    44231, 7126, 141089, 167125, 25140, 176246, 50380, 50365, 252, 101, 192214, 59358, 167180,
    148, 167, 78309, 31231, 17112, 31203, 63858, 108752, 29386, 39859, 108789, 167793, 7439,
    31800, 34555, 201257, 17545, 164170, 50517, 158481, 68995, 197494, 129408, 158432, 107142,
    24342, 38897, 25615, 200850, 33719, 40501, 17279, 183036, 41128, 84614, 98155, 69041, 115140,
    66644, 174242, 113194, 67989, 22806, 95974, 18898, 59638, 192264, 90706, 7251, 98917, 72647,
    7748, 17724, 31999, 141821, 43493, 98170, 65340, 7242, 178342, 96062, 42073, 185140, 2384,
    196967, 43474, 160025, 146919, 209183, 78018, 60405, 19008, 125512, 42587, 60451, 18559,
    193485, 106659, 45930, 52118, 73217, 102296, 86522, 109065, 98027, 78039, 46719, 85714,
    192568, 115378, 3070, 61707, 183161, 170681, 174565, 129682, 61748, 105916, 28254, 35071,
    71294, 53073, 25376, 120855, 17751, 72897, 184834, 121755, 26414, 179046, 125242, 115278,
    1532, 227411, 25985, 114451, 60886, 175930, 61488, 42604, 136090, 107737, 129441, 196922,
    80869, 121355, 146692, 109582, 198365, 86463, 51892, 19934, 61080, 200930, 66827, 232245,
    53650, 206864, 32296, 3738, 84956, 61713, 102782, 200195, 183269, 10023, 89921, 176867,
    134587, 102446, 200915, 92857, 227267, 52952, 92877, 92912, 98214, 201919, 53091, 159829,
    172998, 113925, 41515, 129700, 142239, 122052, 218384, 130082, 19440, 115754, 4443, 223903,
    4683, 24846, 83048, 116478, 185954, 113999, 47897, 240499, 93622, 236058, 114801, 131548,
    111209, 150724, 248324, 257283, 229636, 111299, 189627, 217942, 111318, 204956, 161484,
    153578, 6028, 198441, 57030, 72207, 262418, 249314, 57868, 220975, 137379, 37905, 37930,
    233839, 161917, 233883, 235236, 41864, 38048, 112192, 230634, 255266, 187045, 90562]
private theorem eq59 : m48 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 4, 1) (1, 0, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [23952, 6812, 22397, 172721, 187322, 17419, 163976, 120537, 89730, 146640, 87666, 77904, 173939,
    95876, 70690, 44333, 120831, 129387, 51412, 183209, 74244, 135897, 45257, 18476, 96433,
    187923, 147785, 52824, 196877, 95963, 23159, 70742, 175841, 65175, 60303, 50888, 115134,
    169342, 79618, 18435, 79876, 23282, 107098, 217098, 92231, 179740, 52034, 45883, 180827,
    79996, 220620, 98786, 3163, 53924, 26267, 183573, 156815, 12652, 234940, 55412, 236383,
    143452, 43063, 191315, 252135, 48869, 254426, 230097, 180543, 220539]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 8, 3) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [23952, 95795, 50305, 17419, 163976, 120537, 33620, 173939, 77923, 59340, 34227, 699, 72681,
    17962, 44541, 197538, 963, 70742, 34347, 101644, 66802, 96433, 119218, 130283, 150074, 167396,
    45257, 175841, 115134, 119849, 18435, 45814, 195499, 42609, 188816, 208795, 79996, 134388,
    35357, 52701, 33833, 86733, 10103, 137432, 138222, 142316, 53787, 182426, 3367, 141965, 52916,
    183573, 12652, 36233, 137006, 160589, 55412, 236369, 249505, 43063, 80307, 56788, 191315,
    254426, 230097, 80561, 254448, 83721, 220148]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 8, 1) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [95795, 23972, 63792, 163976, 17419, 228, 170016, 168384, 59306, 44702, 184569, 352, 197538,
    112940, 1097, 72462, 227376, 50416, 44287, 38601, 34347, 42354, 101644, 8598, 187923, 119218,
    47442, 3103, 159587, 11869, 147785, 167396, 196877, 59988, 81456, 184653, 169342, 235457,
    34353, 34305, 24128, 119849, 24223, 127810, 52034, 206017, 66802, 195499, 42609, 81587,
    188816, 183232, 220621, 134388, 137629, 52701, 150074, 81253, 53787, 182426, 52916, 10290,
    34891, 66247, 160589, 207947, 162524, 216576, 230097, 80561, 254448, 135633, 220148, 77836,
    199868, 220539, 243146]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 8, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [22397, 172721, 187322, 59306, 189690, 7165, 22459, 38481, 89730, 146640, 699, 95876, 87666,
    87609, 112940, 70690, 44333, 227376, 129387, 50416, 196877, 135897, 45259, 60303, 34489,
    235457, 183209, 42354, 18476, 45883, 213244, 96433, 45546, 187923, 11869, 147785, 167396,
    95963, 59988, 81456, 175841, 1263, 168820, 120831, 72462, 169342, 24128, 79618, 18435, 79876,
    92231, 52034, 45814, 203447, 180827, 79996, 61567, 220620, 32498, 217454, 154748, 81253,
    10290, 26267, 34891, 160589, 55412, 249505, 143452, 158086, 43063, 216576, 191315, 48869,
    248448, 246729, 230097, 135633, 77836, 180543, 220539, 238643, 243146, 178175, 182147]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [38, 167720, 6812, 6826, 25022, 64943, 187297, 16840, 118213, 114164, 33543, 22397, 167125,
    44145, 38510, 187322, 252, 41999, 77904, 22358, 25136, 22459, 120537, 70690, 50365, 172721,
    59358, 31203, 101, 148, 59306, 77950, 146640, 17112, 29386, 173939, 67989, 196877, 63858,
    39859, 22691, 44333, 87601, 24342, 43474, 167793, 31800, 158432, 7126, 22806, 135897, 201257,
    89730, 170200, 40501, 183038, 158481, 68995, 69041, 28716, 107142, 95876, 45259, 175841, 7439,
    129387, 172770, 34555, 31268, 59638, 84614, 60303, 168820, 50888, 120831, 146919, 51412, 8018,
    167224, 30950, 50517, 23159, 7956, 25376, 91721, 169342, 118434, 183209, 64326, 107098, 19008,
    114451, 129441, 45930, 61137, 95963, 41128, 65175, 7242, 7251, 209183, 25339, 18476, 115299,
    164303, 1597, 125512, 70876, 1688, 61488, 42604, 52034, 18559, 99362, 73217, 109069, 98027,
    45475, 180827, 46719, 96433, 187923, 53574, 74244, 11865, 147785, 200915, 39093, 26267, 98214,
    52292, 183573, 129700, 68845, 68425, 59988, 17751, 72897, 9002, 79618, 18435, 223876, 79876,
    125430, 26414, 115278, 1532, 217098, 60451, 2998, 136855, 196922, 29986, 122312, 101066,
    189991, 241011, 145653, 51892, 9836, 102734, 79996, 200930, 220620, 87821, 188861, 146685,
    102782, 98786, 3117, 3163, 183269, 10023, 185140, 28254, 3242, 19313, 164791, 3289, 9479,
    35071, 3864, 53943, 10290, 92877, 20288, 52315, 71294, 172998, 113925, 146941, 218384, 4443,
    217627, 55412, 55701, 216381, 47897, 47983, 93622, 43063, 154883, 150724, 257283, 229636,
    189627, 191315, 48869, 57010, 57030, 259577, 114090, 15324, 262418, 57268, 191478, 180543,
    220539, 202839, 67884, 112192]
private theorem eq64 : m48 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-3, 4, 3) (1, 0, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [23952, 30858, 59123, 44165, 117520, 33639, 97495, 33559, 17419, 217296, 17153, 33588, 18371,
    102134, 198284, 39827, 38543, 44840, 197494, 182970, 77924, 187383, 114509, 45077, 78213,
    28572, 79727, 76920, 7365, 34489, 34500, 112940, 9030, 81744, 10862, 2126, 38933, 32446,
    160377, 45558, 107223, 192399, 11811, 102827, 70409, 20196, 11294, 53846, 52824, 84741,
    190326, 116514, 236383, 140748, 163520, 252135, 254426, 150780, 99146, 33098, 206690]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 8, 7) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 24 m65 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [23952, 30858, 25006, 33535, 117520, 33559, 176246, 167180, 17419, 44231, 98930, 17153, 198284,
    39827, 78309, 217296, 31231, 17279, 17724, 192264, 65332, 197494, 182970, 113194, 114509,
    52824, 72647, 45077, 78213, 42073, 90673, 107933, 102134, 115140, 25615, 112940, 9030, 121755,
    151213, 121399, 19934, 11811, 70409, 134587, 52952, 4683, 116478, 236383, 198024, 248324,
    252135, 254426, 150780, 107003, 33098, 206690, 37930]
private theorem eq66 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-5, 8, 5) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [25006, 33535, 44231, 97495, 176246, 72462, 141089, 31231, 7165, 192264, 197494, 78309, 17279,
    17724, 65340, 156605, 115140, 10862, 87791, 183161, 52824, 167396, 72647, 81456, 76920, 42073,
    34489, 25615, 113194, 112940, 125242, 38933, 146692, 19934, 87793, 53650, 3070, 61713, 200195,
    81253, 52952, 196967, 4683, 160589, 116478, 158086, 111299, 63004, 37905, 37930, 178175,
    187045]
private theorem eq67 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R05.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [33946, 30858, 33535, 117520, 33559, 97495, 176246, 71033, 7330, 17419, 44231, 98930, 17153,
    33588, 7165, 68024, 187383, 198284, 38543, 78309, 17279, 192264, 673, 17558, 102134, 52824,
    31250, 45077, 78213, 81456, 76920, 42073, 34493, 112940, 9030, 10862, 64232, 38933, 32446,
    24393, 34684, 146692, 121399, 107223, 87791, 102827, 134587, 52952, 196967, 180129, 4683,
    160589, 116478, 150780, 33098, 206690, 37905, 37930, 187045]
private theorem eq68 : m64 ||| fastAccum 5865 maskTab 15 pool (2, 5, 5) (-7, 8, 7) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R05.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,4,3) (1,0,1) R05.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,4,1) (1,0,1) R05.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,8,1) (1,0,1) R05.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,8,3) (1,0,1) R05.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,4,1) (1,0,1) R05.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,8,5) (1,0,1) R05.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,8,7) (1,0,1) R05.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,4,3) (1,0,1) R05.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,4,-1) (1,0,1) R05.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,4,-3) (1,0,1) R05.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,8,-7) (1,0,1) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,8,-5) (1,0,1) R05.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,4,-3) (1,0,1) R05.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,5,5) (3,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,8,-3) (1,0,1) R05.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,8,-1) (1,0,1) R05.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,4,-1) (1,0,1) R05.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,5,5) (1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,8,-3) (1,0,1) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,8,-1) (1,0,1) R05.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,8,-7) (1,0,1) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,8,-5) (1,0,1) R05.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,8,-7) (1,0,1) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,8,-5) (1,0,1) R05.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,4,-3) (1,0,1) R05.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,8,-3) (1,0,1) R05.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,8,-1) (1,0,1) R05.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,4,-1) (1,0,1) R05.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,2,-1) (1,0,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,8,5) (1,0,1) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,8,7) (1,0,1) R05.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,8,1) (1,0,1) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,8,3) (1,0,1) R05.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,8,1) (1,0,1) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,8,3) (1,0,1) R05.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,4,1) (1,0,1) R05.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 23 dirs17 dirs23 (2,5,5) (-5,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,8,5) (1,0,1) R05.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (2,5,5) (-7,8,7) (1,0,1) R05.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R05.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 23 dirs17 dirs23 (2,5,5) (-3,4,3) (1,0,1) R05.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,5,5) (-1,2,1) (1,0,1) R05.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 23 dirs17 dirs23 (2,5,5) (0,1,0) (1,0,1) R05.union 0 :=
  done0

end Sun273568.Quad.Geo2.R05.PosY
