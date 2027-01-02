/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R00Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R00.PosY
/-- Packed bitset 0 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask0 : Nat := sunMask% [
  "66fff666fff67766f7ffffffefeefe6666f66666f6666ff7ffffff6f67f677fff76667f76766f677f7f7f6",
  "66f677f7f76f6ff6ffffff666f6e77ff7g14/eeeee66f66f66666e66676fffffff6e67eee6f67e66676f67",
  "666e67fe6e66666e77f77fff77ffffffff666fe676ff66e66f67ffffffeeefeeeeffef676f66e66f67ffff",
  "ff6f6f6666ff76777f7767ff76efefeeefefee77ff7f6f6f66ffffffeeeffeeefffeeeeefeffffffeeeefe",
  "effefeeeeeffeeeg16/efefeeeefffffeefeffeefeeeeefeffffffefeefeg115/eeffeffffff7666f6ffff",
  "ffeeeefe6666f66666f7f6f7f7ffffffeeeffeffffff66f7f76f66f66766f67777f777f7f7efeefeffffff",
  "676f7f66ff67666767fffffffffeef66666766676fe66f67ffffffee6f6766f67fee776767e6776f666766",
  "6667ffffff7f7777ffffff6f6f6766ff67666667ffffffeeeeef66e667676677eeefefffffffeeefff67f6",
  "77666767f77777676667e666e77ffff7ffeeeffffffffeffee77ff7f66766effffffeffeee66767e77777f",
  "66776fffffffee776e76f67e66776fefffee67766fffffff77f77f6ffe6fffffff676f666ffff6e7e766ff",
  "ffffffefee67676667776e776767ffffffef67e667f776e76767ffffff6f6766f7e7667ff77g13/66ffe6f",
  "fffff66ff66ffffffeeffef66ff6666ff6666ff67ffffff6efff666fff6fffffff7ff77f7ff66f6fff6fff",
  "fff6fff66ffffffeffffe67fff66776f6g11/e6776f66776f66f77f7ffffff6ffff667f6f667f7f767f6f6",
  "6776f667f6f677f7f77f76f6ffffff66ff6666ff6666f666ffffffeefeee77f77767f6f6f6f7e7ffffff6e",
  "f766ffffff66f76767f66677f77766ff66fff7777ff667fffffff66f6666fff6766666ffffffeeeeeeeeee",
  "ee667666feffefffffff6e7766ffffff666f67e7666667666666e66677f777effe66ffffff666f6666ff6f",
  "666f66g12/66666e67f766666767g18/666f67f7f77767666f67666677ff77ff666fffffff66ff6766ff77",
  "67f667g12/66fe6766f7e7f6f767ffffff6ef76766fef777f767f7f66777ff67f7f777f7f7776ff667ffff",
  "ffefeffff6ff767f7777ffffffeefeff66667e666f7666677fffffff6e677666f676766777efeefe677676",
  "66667e77f7776f6677ffffff6fff766fff766f667fffffffffeefe6ff6766f66766f6777ffffff6f677e6f",
  "ff766f6f776f66f6ef76766f6f767ff7776ff67fffffff666f766eff7f666e76ffffffeefefe6666f6666e",
  "7f6667f7fffffffee77666f776eeefff6766f667667666667677f7776f6676g222/666f6666ff6f777777f",
  "fffffefeeef66667fffffff6e6767ffffff6e6766e6f676667f67ffffff776766ffffff77f7776f6666fff",
  "fff777fff77fff7777f77g12/777777fffffff7f777ffffff7ff77777f777ffffff7f7777ffffff777777f",
  "fffff7ff777g12/66ff76767666ffffffeeeefe667666777f77eeefeg13/66f67f666767676666776766ff",
  "ffff77ff776f6666ffffff"]

/-- Packed bitset 1 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask1 : Nat := sunMask% [
  "6ffff67ffff7g12/efeg15/7ffff7ffffff7ff7f7ffffffefefff7fffff7g14/7g14/eeffff77g17/eeefe",
  "g14/777fffffff7f77fffff77e6f6f7f7f77ff67fe7g26/66ff6fffffffeeg10/eefeg14/7fff7g10/77f6",
  "ff76ff7f77ffff7fffefeg11/7ffffff7g223/eeffeg19/eeefefffffff777fff7f7g28/66fef77eg32/ee",
  "fffffeg13/effffffff77fffff77ff7g12/66feffefffff6ffef7ff7g27/7f6ffffeffffffeg10/eefffff",
  "ffff777ff7g23/77ffff7ff7ff7g45/eeg10/eefffffff7fff7fff7f7fffffffff7f7ffffe7e7fffffffff",
  "ee7f7eg12/7f7g11/77fff7g31/7ffff77g16/77g50/e7g10/eeffffffefffefffffff7ffff77ffff7ffff",
  "ff7ffff76ffff6g11/7ffffeg13/7ffff7ffffffeffffefffffffffefeg11/effffff777fff7ff7f7fffff",
  "f7ffff76ff6f6fffff76fffffe77eg14/7g121/efe6fffff6g14/eeeeffffffff7777g14/77f7ffffffffe",
  "f67ff6667ffeeeg11/7fffff77ffffff6f6fe76fffefffefeg22/7777f7777g18/6fef67ffff776ffe6g11",
  "/7fffff7ffffffff6ffefe6fffffffeeg26/7f7g11/7fffffeffffffeffff7g32/effffff6fff6g30/7777",
  "7g13/eefeff7f7f77fffffff7feg14/7ffff7ffffffeffff6effff6fffeg40/77ffffffffef7f77ff76f6f",
  "f7e7g10/77g19/7g31/7ffffff7f7g15/7f7ffffff7f77ff7f7g12/7fffffff7g228/eg17/efffeg37/eff",
  "fefffffffffefeg25/7f7fff7g47/7fff7fffff7fffffff7f7g40/6fffeg12/eefefeffffff777f7g19/ef",
  "f67fffffff6fe66e777f7g11/7g13/"]

/-- Packed bitset 2 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask2 : Nat := sunMask% [
  "6g23/efeg15/7ffff7g18/efeg65/eeg16/777fffffffff77ffffffff6f6f7f7ff7ffeffeg27/66g23/eg1",
  "6/7fff7g13/6ff7fff7f77ffff7fffeg13/7ffffff7g247/efefffffffff777fff7f7g29/efffffeg39/eg",
  "22/77fffff7fff7g12/66ffffefffff6ffeg32/7g24/eg10/77fff7g23/77ffff7g51/eeg10/effffffff7",
  "fff7fffff7fffffffff7f7fffff7f7fffffffffeffffeg12/7f7g135/efffffffefffeg115/777fff7ff7g",
  "50/7g336/eg13/eeg53/eg37/eg59/eeg19/eg26/eg55/77g10/7f77fff6f7fffeg11/77g58/7g26/7ff7g",
  "17/7g310/eg27/7f7g55/7fffff7g67/eefeffffffff77ff7g23/7fffffff6ff66g17/7g13/"]

/-- Packed bitset 3 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask3 : Nat := sunMask% [
  "6ffff7g18/efeg15/7ffff7g11/7g12/7g41/77g17/eeg19/7g19/6fef7f7fffffeg30/66ff7g19/effeg1",
  "4/7fff7g16/7fff7f7g255/eg22/eeefffffffff777fff7f7g29/efffffeg32/eefffffeg13/effffffff7",
  "7fffff7fff7g12/7fffffefffff6ffef7g30/7f6g11/eg11/efffffffff777ff7g23/77g57/eg11/efffff",
  "ff7fff7fff7g11/7f7fffff7g43/77g35/7ffff77g80/efffffffefffeg94/eg20/777fff7ff7g14/7g20/",
  "eg465/6g34/777f7g19/7fff7g10/eg26/efffffeffffffffeg59/efffffeg32/7g58/7ffffff7ff7g254/",
  "eg59/efffefffffffffeg27/7f7fff7g51/7fffff7fffffff7g42/6g16/eefeffffffff777f7g23/7fffff",
  "ff6ffeg32/"]

/-- Packed bitset 4 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask4 : Nat := sunMask% [
  "6ffff67g35/7ffff7ffffff7ffff7ffffffffeg45/77g17/eeefeg15/77fffffff7ff7ffffffff6fef7f7f",
  "f7ff6ffeg27/6fff6g19/eeg16/7fff7g10/77f6ff7fff7f77ffffffffeg13/7g234/eg19/eeefefffffff",
  "777fff7f7g28/eefefffeg32/eeg19/effffffff77fffff7fff7g12/66ffffefffff6ffef7g30/7ffffffe",
  "g17/eg10/77fff7g29/7fffff7g46/eg19/7fff7fff7g11/7f7fffff7f7g11/7f7g13/7g13/77g35/7ffff",
  "77g17/7g62/efffffffefffeg94/efeg11/effffff777fff7ff7ffffffff7fffff6g17/ef7eg139/6g20/e",
  "eeeffffffff7777g14/77f7ffffffffefffffe6f7g16/7g18/7ffffffffefeg23/77ff7777g20/ef67g22/",
  "7g14/6ffffe6fffffffeeg26/7f7g11/7g12/eg44/6g52/eeffffff7f77fffffffffeg26/effffeeffffff",
  "ffeg50/eg14/eg32/7g38/7f7g17/7ffffff7ff7g17/7g236/eg17/efffeg37/efffefffffffffeg27/7ff",
  "fff7g47/7fff7fffff7fffffff7g59/eefefeffffff77ff7g23/7fffffff6feefe7f7g13/7g13/"]

/-- Packed bitset 5 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask5 : Nat := sunMask% [
  "66fff666fff677fff7g18/77f7f766fff7ffffff6ff7f677fff7effffffff6f6g30/6eff6f77ff7g14/eee",
  "eeffffff66e66effefefffffff6effeeeff6ffffffff77f77f67fe6effffff7ff77g13/76fff6ffffffe66",
  "f77ffffffefefffffffff676ffee6g10/7fff7766ff7f7f7f7767ff76ffffeeg12/efeffeg223/efffefff",
  "fff766fffffffffeeeefeffffff7777fff6fff7fffffffeg10/6effff6fe6f667fef6ffffff7fffffefeef",
  "effffff67ffffeeffff6677f7g24/e67ff7ffffffeffff766ffffff7ff7ffffff7ffef7g24/7fff6776ff7",
  "776ff67fffffffeg10/77ff77g13/effffffff7ffeff67ffff77ffffeg26/efffeffffff6677feffffffef",
  "fffeffffff7777ffff77fffffffffef7ff76f7ff6e7fffeffffe67g13/7ffeg119/6fffeeffffff6fffe6f",
  "fffffefffefffffff6fffe67ffff7ffffff7ffff66ffff7g16/e6g12/efffeeg42/777fff7f7fffffffff7",
  "g17/77ffff77g10/7g23/66ffe666f66effffffeefeeffffffff7f7f6f6f7f7ffffff6ef766fffffffeff6",
  "7fffeee77ff77fffffffff777g13/6ff66e6fff6g12/eeeeeeffffff667666g12/6ef7f6fffffffe6f67e7",
  "e66e77g10/7ff777effefeffffffeeff676eff6f7e6f66g18/6fff666e67e7g18/6e6f67ffffff6ffe6fff",
  "ffff7fff77ffeeefffffff76ffe766fff7e7f6e7g18/66f7eff6f7e7ffffff7ff7f7eefeffffffeg25/eff",
  "eeg14/6fff6g48/e6f6f7fe6f77efeefe67fe76ffffff7ff777efeeffffffff6fff7e6fff7eef677g19/ef",
  "eefeff67ffffffff6ff7feffffff6f6f7f7fe6fefffe7effffff7ff77feg11/77ff77ffffff777f77g18/7",
  "77f7f77f7f7g24/77f7ff77ff7g241/eeffeeg18/efefeg13/eeefefffffffeeffefeeffffeeffeg11/eeg",
  "12/efefeeffffff7fffff7ffff77f7ff7g36/7ff777fff77fffffff7ff7f7g42/7f7f67ffffffefeefffff",
  "fff7fff77efefeg13/6ffe7f7f7f77ffee677fff67ffffff7fff77effeefffffff"]

/-- Packed bitset 6 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask6 : Nat := sunMask% [
  "6fffff6eg28/7fffff7ffff7ffffff7ffff7g48/6effff77g17/eeefeffffff77f77g13/7g23/67fe6g26/",
  "6g24/eg16/7g14/77f6ff7fff7f77g10/eg242/eg23/eeefefffffff777fff7g30/eefef7feg26/67ffffe",
  "effffeg30/77ff7g12/66g19/eg26/7ffffffeg17/eg10/77ff7g29/6g54/eg11/eg31/efffffeg160/eff",
  "feeffffffefffefffffff7ffff7fffff7g11/77ffff7g16/eg61/777fff7f7fffffffff7g17/77fffff7g1",
  "0/7g23/66ffffefffeffffffffeffeg10/7f7g12/7ff777g10/67ffffff7fff7g10/77g39/eeeeffffffff",
  "7777g15/7f7g15/7g18/7g19/6fffffffefeg23/777f77f7g18/7fef67g18/7fff7g14/6ffffe6fffffffe",
  "eg26/7f7g11/7g128/6ffeg26/efffffefffffefeg51/efeg12/eg64/7fff7ff7f7g24/7ff7ff7g269/eff",
  "feg37/efffeg11/eg25/7fffff7g47/7fff7fffff7fffffff7g71/7fff7g19/6fff7fffffffffeeff7fff7",
  "fffffff7fff7g13/"]

/-- Packed bitset 7 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask7 : Nat := sunMask% [
  "6fe6f666e6ff77fff7ffffff77f7f76eee6666e66777f777ffffff66e6666ee666feeeee66e6e66eee6g10",
  "/777efefff76e7666efef666e6ff77e6f6ffffff76e6f666f6e666e666fff77fffffff66e6e66fe6666eee",
  "6777e6ee66fe6fffffffefeeeeffffff66e666f77ff7ffffff777ff7fffffff6efef66ef66666f66777f77",
  "ffffffe66f666e6f666f6f6666efeg13/7f7f77eeefefeeefeeg108/777ff7777g15/77fff777ff777f7f7",
  "f777f77ffffff777f77ff7f77ff7f7777fff7f77f7fffffff7f7f77ffffff777f776667f6e666ff6f66f6f",
  "fffff76e6f66e66f677f7ff7777f7ffffff76e6f67f77f76e6effeeeefe666effffffff6f66f6eefeff7f7",
  "7f76676f6eefeff6777e6ffffff66f6e666766666f66ff77777g12/6e767f6e766666f6e6767e6g11/eeee",
  "feef667666666fff666fff6f6fe6ffffff66eff6666f66666f667f7f77ffffffeeef66eeefef6e6f6666ef",
  "e6eeefffffffff6f6ff6eeefeff66f667f7fff6e6fff6f6fffffffff6fefee6e6f6e6e6f6eff7fffffffff",
  "6e6f6e6e6f6e6e6f6f6eefef6e6f6fffffffef6f6eeeefef6e6f6f6667ffffffff676fffffffff66e6ff66",
  "66ff6666ff77f7ffffffff6666fffe66fffeeeffffffff666fffffffff6f66fffffffff66fff6e66f66f6f",
  "ff7f67e6ffffffeee6e66e76ee6e66e6ff77f7ffffff7e66e76f66e6ffffff7ee6e66e6eeg13/effeeffe6",
  "6e7f777ffeefeff7776eeffffff66f6eeeefeee667e6e7f777fffffff66766e6ef66e7f77ff66f6eee67e6",
  "fffffff6ff67feefeefffffff66e6ff66eeff67e6effffffff6e6ef66e7ef66e67g13/6ee66feee6fffee6",
  "6feee6ef66ef7fffffff6fe66ffeeeeffeeeef6666f666f6g14/66e6e66e66ef667666g12/6666f66ef666",
  "feeeef66e6f6g15/666eeeeff6e6666f666f6666fff6766eefffffff7f7ff66666e777777777777ffffffe",
  "666666e66667e666666e6f6g12/7f667feeeeef6666676666ff6666ff6766effffffff6e7ef6e6f6feeeee",
  "f77777fffffff66666feeeeef6e666f66e6eg13/efe66fffeeef6666ffffffff666eg14/77f7f7eeeefe66",
  "666e777f77ffffffe6666eee66e66e666666e6e666fe6fffffff6f6666eeeeffffffffeefffeeeefffefee",
  "effffffffeeeefffffffeeeeeeg12/eeeefeffffffefeeeeffffffeeeeefffffffefeeefffffffeeeeee66",
  "66f666f6ff6766e6ffffff67e6e6ffffff66fe667ff777ffffffeeeeeeee66e6ffffff66e6fe766e6fffff",
  "ff6f6666eeeeeg223/666ef667fefff76ee7ffffff66efe666fe76666f66777f7fffffff666e766e6e666e",
  "6f6677fff7666eefffffff6f6e66eeeeef666e666f6eff6f6eff6f7ee6ffffff6feee66f6e666f6e6fff7f",
  "77ffffff6ffe667f6e6e6f6f666feef66f6effffffff6ffe6fefeeef6f6ef67ffff7f66eff676ee6ffffff",
  "66fee6666ef6667e6677ff7fffffffefeeee6e6e6e7f7f77e6eee6666e6fffffff6fee66eeeeef667e66"]

/-- Packed bitset 8 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask8 : Nat := sunMask% [
  "efe6ffe6eefff7g16/eeeefffffffff7g10/e6e6fffff7ffffeefff7e6fffffeg26/6effff77ffff7fefff",
  "ffffff76effeg24/66efeeefef7fffffffffeffe66g29/77g10/7g11/6efffeeffeeffffff777f77ffffff",
  "e6fff66e6f7f6f6f6767g16/7f7f77eg227/e66fffffffffefeeffffffff76ffff6e7ff6ffffff7ffff7ff",
  "ffff76eef6ff77ff6e6effefeefe66feffffffff7f7ff7g12/67f6ffeefeff6777g11/7f7667667fffffff",
  "77777g12/6e767feefeefffffff7fff6g13/effeefffffff666fff666fff6f6fefffffff66efffeeefeg19",
  "/eeeg11/6f6f7fffffeeeg39/eg11/effffeeefffeg24/eeffffeeg28/eg11/6f77ffffffffef6ffffffff",
  "fefefff6f67ffffffff7ff7ffffffff6f67ffff67g14/6fefffffffff7f77g123/77g10/7ffeg11/eeeeff",
  "eeffffff7f7fffffffff667fee6effff7f7fff67fffee6ffefffffff7fffffffffefffffffe6e7ff66efff",
  "efefeffffffff6e7ef66f7eg19/7ee76g16/7ff77ff7fffffff7ff77g13/77e6ff67f6g14/67e7e66f66g2",
  "0/e766f66ff67fffffff67e6f6g15/777efeefffffffff666ff766fff676feg13/66666effffff777777g1",
  "2/eeffff7e7667f7e6f6g12/7f7f7fefeeeg13/6667ff6766effffffff6efeffe6fefffffff77f77ffffff",
  "f66766feeeeffff777ff7e6g22/eeeg31/7ff7f7efeeffffffff7fff77ffffffefe6feefe6ffffe677efee",
  "fe6ffe7fffffff7ff77fefeeffffffffefffffefefffefeeeg37/efeffeffffffefefeg10/eeg25/7777ff",
  "ffffff77f7ffffffff77f7f7g12/7ff7f7g14/77ffffffff77f7ff77g10/7f77f7g228/eeeeg20/eeefefe",
  "efefeg18/eeeefeeefeffeeffeg37/6f7eff6f7eff6f7feg11/e67f7f77g18/7ffee6ff7e7fef7f676ffef",
  "6g12/7fffffeffeeg14/66g51/6e6e7f7f7f77f7eef676ef6fffffff7fff77efeeefffffff"]

/-- Packed bitset 9 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask9 : Nat := sunMask% [
  "effffff7g22/eefefffffffff7g31/6g32/6effff77g17/eeffeg24/7fffffffff7g13/66g29/7g23/efff",
  "ffeffeefffffff77f77g13/eff7fff7f77g253/6g12/eefffffffffeg21/7g15/7g10/eefef6feg26/67ff",
  "ffeeffffeg17/eefeeffffffff77f77g12/6ef67g43/6fffff67ffffefefffffffffefefffeg89/eg11/ef",
  "fffeeefffeg25/effffeeg28/eg25/eg11/efffefefffffffff7ff7ffffffff7f77fffff7g14/efeg179/7",
  "g11/7g16/7fffff7g29/6ffff76ffffffffeffffffffeffeg28/77g55/6g17/efefeeffeeg23/7f7g12/ef",
  "e6f7g18/effeg22/efeg15/eeeeffffffff7777g22/eg28/eg14/66ffffefeeeg15/efeffffffff7f7ffff",
  "ffff7ff7ffeffeg10/e6g23/eeg37/effeg26/effeffffff77ffffff6ffeg14/effeffffffffefffffefff",
  "ffeffeg50/eg14/eg68/7ff7g17/7ffffffff7ff7g272/efefeffffffeg24/efffffefffeg37/7fffff7g4",
  "7/7ffff7ffff7fffffff7ffff7g90/6fff7g43/"]

/-- Packed bitset 10 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask10 : Nat := sunMask% [
  "effff6f7g22/eeeffefffffff7fff7g11/7ffffffffeffeefefffffeg33/77g17/eeffeeeg14/7ffffffff",
  "7fffffffffe6fef7f7fffff66ff7g26/77ff7g19/effeffeffeefffffff77f77g13/eff7eff7f66g253/66",
  "ff6ffffffffeefffffffffeeg16/7f7f7fffffff7fff7fff7f7fffeffffeefef66eg10/effffffefffffff",
  "f77ffffeeffffefffeefffffffffeeeg13/77f77g12/6efe7fefffee6ffef6ff7eeg25/6f6fffefefffefe",
  "fefffffffefeg15/7ffff7g12/efffffefffff7ffff7g22/efffffff7f7fffffffffefefffffffffefefef",
  "eefffeffffffff7g11/7f7f7eff7e6fffffffefff6f6f6fffffffeg19/e7ffffffffefefffffffffefefff",
  "efefffffffff7ff7g10/77fffff7ffffefffffffff6f6fffffffffefeg15/eeeg21/eefffffeg46/eeg43/",
  "efefffffffffefeeffeg11/77g10/77fefff7eff77ffefffffff7e7fffffffeffffffffefffffffff6f7ff",
  "76ffffffffeffffffffeffeg28/77g11/effff7ffffff7g25/6fe7f66ff7g14/efeeeeffeeeg22/7f76ff6",
  "7fffeeff6fe6f7g15/efffffeg10/67f7ff6fffffefeeg14/eeeeffffffff7777g15/777ffe666ffe6f7g1",
  "4/eefffffeg123/67g21/eefefeffffff777f7g13/eefefe6f7667ffffff7ffe6g16/effffffffeffffeef",
  "ffffeffeg50/effffefffffffffeg32/7g35/7ff7g17/7f7ffffff7ff7g254/eg19/efeffffffeg24/efff",
  "feefffeeffffffffefefffffffffefffffffefffffff7f6fff7f6fffffffeeg40/7ffffe7eff6f6e7feefe",
  "g21/eefffffff7ffffff66g15/eefeeeg31/eff7fffffffefeefe77ff7fffffffefeg15/"]

/-- Packed bitset 11 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask11 : Nat := sunMask% [
  "effffff7g22/eeeg10/7g24/efffffeg39/77g17/eefffeeg14/7g19/6fef7f7fffff66g30/7g22/effeff",
  "effeefffffff77f77g16/7fff7f77g253/66g11/eefffffffffeeg16/7fff7g17/7ffffffffeefef6feg17",
  "/eg14/eeffffefffeg10/eeg14/77f77g12/6fff7fefffef6ffef7g30/6f6fffefffffefefffffffffefeg",
  "50/7g42/eg11/efffefeefffeffffffff7g11/7f7f7fff7eg12/6g71/7ff7g11/7g50/eeg22/eefffffeg4",
  "7/eg43/efeg11/eeffeg23/7ffeffffeffffffeffffffffeg17/efffffffff6ffff76ffffffffeffffffff",
  "effeg28/77g16/7g34/eg23/eeeeffeeg23/7f7g14/e6f7g21/eg10/6g11/efeeg14/eeeeffffffff7777g",
  "20/ef67fffff7g21/eg146/eefeffffffff777f7g13/effffe6f7f77fffffffffeg17/effffffffefffffe",
  "fffffeffeg50/eg14/eg32/7g35/7ff7g19/7ffffff7ff7g254/eg19/efeg37/efffefffffffffeg19/eff",
  "fffff7f7fff7g51/7fffff7fffffff7g42/6g56/7fffffffffeefe77g28/"]

/-- Packed bitset 12 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask12 : Nat := sunMask% [
  "effff6g24/eeeffeg11/7g11/7g12/efffffffeg33/77g17/eefffeeg14/7ffffffff7g10/6fef7f7fffff",
  "eg34/7g19/effeffeffeefffffff7ff77g16/7fffff7g254/6eff6g19/eeg16/7f7g29/efefffeg32/eeg1",
  "9/eg15/7fff7g12/7fffffefffff6ffef7g30/6feg11/efffffffffefeg15/7ffff7g18/eg65/efffefeef",
  "ffeg22/7fffff7g13/eg71/7ff7g11/7g50/eeg22/eefffffeg91/efeg11/eeffeg11/7g11/7g23/eg465/",
  "6g22/eefefeffffff77ff7g19/6fff7g10/eg26/effffeeffffffffeg50/eg14/eg32/7g58/7ffffff7ff7",
  "g254/eg59/efffefffffffffeg27/7fffff7g51/7fffff7fffff7g44/6g16/eefefeg34/7fffffffeffeg3",
  "2/"]

/-- Packed bitset 13 in the quad geo2r00pos y certificate. -/
noncomputable def certificateQuadGeo2R00PosYMask13 : Nat := sunMask% [
  "eg29/eeeg10/7g28/efefffffeg52/eefffeeg23/7g10/6fff7f7fffff66g53/effeffeffeefffffff7ff7",
  "g17/7fffff7g254/6fff6g19/eeg20/7g17/7fffeffffeefef6feg10/effffffeg24/eefffffffffeeeg16",
  "/77g12/7fff7fefffef6ffef6g30/6g23/efeg15/7ffff7g24/7ffff7g54/efffefeefffeg54/eg59/7ff7",
  "g11/7g173/efefffffffffeffeffeg12/7g10/77fffff7ffff7ffeffffffffeffffffffeffffffffefffff",
  "ffff7g55/77g16/7g386/eefeffffffff77ff7g19/6ff66g10/eg17/effffffffeffffefffffffffeg65/e",
  "g91/7g286/eg37/efffeg29/efffffff7g15/eeg46/7fffef6fffeefeg21/eefffffff7g63/7g13/77g28/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2592/"])
private noncomputable def m2 : Nat := certificateQuadGeo2R00PosYMask0
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := certificateQuadGeo2R00PosYMask1
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R00PosYMask2
private noncomputable def m8 : Nat := certificateQuadGeo2R00PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo2R00PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo2R00PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := (sunMask% ["g2592/"])
private noncomputable def m13 : Nat := certificateQuadGeo2R00PosYMask6
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := certificateQuadGeo2R00PosYMask7
private noncomputable def m16 : Nat := certificateQuadGeo2R00PosYMask8
private noncomputable def m17 : Nat := (sunMask% ["g2592/"])
private noncomputable def m18 : Nat := certificateQuadGeo2R00PosYMask9
private noncomputable def m19 : Nat := (sunMask% ["g2592/"])
private noncomputable def m20 : Nat := (sunMask% ["g2592/"])
private noncomputable def m21 : Nat := certificateQuadGeo2R00PosYMask10
private noncomputable def m22 : Nat := certificateQuadGeo2R00PosYMask11
private noncomputable def m23 : Nat := certificateQuadGeo2R00PosYMask12
private noncomputable def m24 : Nat := certificateQuadGeo2R00PosYMask13
private noncomputable def m25 : Nat := (sunMask% ["g2592/"])
private noncomputable def m26 : Nat := (sunMask% ["g2592/"])
private noncomputable def m27 : Nat := (sunMask% ["g2592/"])
private noncomputable def m28 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [6790]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 24 m1 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c2 : List Nat :=
  [30834, 70275, 22224, 39794, 77891, 39784, 30857, 22369, 39837, 64974, 39899, 6953, 280, 25123,
    70314, 308, 31436, 81313, 44387, 78660, 17194, 81334, 386, 22737, 7092, 40870, 81348, 81372,
    40885, 24224, 34240, 81380, 81394, 65973, 38497, 27991, 79747, 7825, 34014, 81421, 706, 734,
    41132, 68815, 41246, 18089, 78614, 29629, 42416, 18109, 23171, 31509, 25200, 72933, 29695,
    41334, 1778, 34539, 1204, 41023, 1046, 81427, 65322, 25405, 81444, 25380, 38655, 30928, 81471,
    81476, 81495, 81504, 76959, 81524, 29657, 81544, 42208, 81555, 35019, 80896, 76992, 80709,
    51918, 9045, 40005, 42553, 81576, 9686, 81599, 45482, 81602, 41264, 81616, 81641, 45569,
    38599, 38634, 81653, 1808, 9038, 81669, 38755, 81685, 41213, 81707, 81718, 81730, 26572,
    40644, 23445, 35034, 23101, 81759, 81762, 25683, 80010, 81786, 81795, 81812, 77321, 81838,
    81855, 54410, 68865, 81870, 81878, 81889, 81912, 81924, 81936, 81966, 81977, 74314, 81984,
    82006, 40127, 20331, 11416, 3505, 30149, 82020, 82040, 82062, 41538, 82079, 4030, 82094,
    23585, 82104, 39245, 35693, 82118, 2652, 20450, 4104, 82140, 82156, 78048, 82173, 82189,
    82205, 82212, 82232, 20107, 82247, 82264, 79818, 82272, 82291, 3159, 82309, 35788, 82329,
    82347, 42260, 53777, 82364, 24688, 10186, 82380, 41495, 3823, 30113, 82384, 3365, 26794,
    82414, 39092, 20311, 3497, 39112, 40159, 2528, 82424, 82446, 11545, 82462, 82464, 11590,
    18719, 82486, 35628, 62024, 18818, 82508, 82513, 82541, 82547, 82574, 40167, 2601, 82576,
    20420, 43869, 82607, 35713, 82608, 82630, 4141, 82641, 82669, 82673, 82697, 82710, 20530,
    82735, 82742, 82759, 82768, 82792, 82815, 82828, 78157, 82843, 82862, 82873, 82888, 82899,
    82919, 82941, 36068, 55075, 82950, 82962, 82983, 82992, 83012, 36219, 20605, 83031, 83051,
    83059, 83074, 83095, 83113, 83122, 83144, 83154, 83170, 83188, 83212, 83221, 83234, 83255,
    83276, 83289, 83296, 13245, 83312, 83330, 83358, 83372, 83376, 83399, 83412, 83434, 83443,
    83470, 83480, 83503, 23688, 83504, 36707, 70509, 83522, 83536, 83567, 83574, 83597, 83600,
    83625, 49456, 83633, 83662, 83670, 83683, 15805, 83701, 83717, 83739, 83754, 83765, 15890,
    77840, 83791, 83800, 58038, 83822, 30704, 83829, 83853, 39564, 41834, 83862, 76382, 83874,
    40188, 83889, 83907, 83929, 41866, 67864, 83941, 58381, 21866, 83953, 83971, 41885, 83995,
    84013, 21998, 41894, 84017, 41910, 84033, 84062, 84077, 84088, 84109, 84119, 84128, 84159,
    40397, 84169, 84191, 84207, 84217, 16672, 84227, 84244, 41951, 84257, 31176, 84277, 84296,
    84311]
private theorem eq2 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6790]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 4, -1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6790]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 4, -3) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [6817, 63743, 22793, 75, 23986, 33960, 24063, 31249, 50355, 63824, 6914, 30891, 40508, 41104,
    17040, 64984, 68022, 31825, 39855, 16941, 40445, 31229, 29404, 84323, 17080, 84351, 50459,
    24110, 84361, 84374, 40295, 40517, 78324, 42033, 78177, 25344, 84393, 84407, 41053, 41137,
    84419, 17662, 84443, 8079, 40559, 1062, 24539, 84457, 84470, 60021, 22862, 69113, 76942, 8219,
    73098, 40967, 69190, 34388, 78716, 84480, 40979, 84511, 7761, 7459, 70329, 45173, 77134,
    77933, 84522, 847, 65375, 44755, 65213, 1863, 84529, 8934, 8948, 39030, 18004, 50976, 51142,
    29592, 79569, 84545, 40075, 84560, 84579, 41228, 28940, 18018, 40541, 38573, 24507, 84606,
    41004, 65841, 84609, 84629, 24574, 41101, 18970, 84655, 84657, 77084, 84674, 24428, 84692,
    84718, 53609, 84721, 84740, 35079, 41520, 35137, 84759, 11731, 41576, 18839, 84781, 84798,
    38705, 1020, 84808, 84818, 29671, 19619, 84839, 84862, 69469, 84878, 19920, 28973, 73558,
    84887, 84905, 61117, 46840, 84927, 78963, 84940, 79653, 11102, 84952, 3142, 65489, 84973,
    66907, 35771, 84980, 10119, 46993, 47008, 11915, 41471, 85001, 85019, 85039, 85040, 61914,
    19420, 85069, 85081, 85100, 85114, 35587, 11658, 41557, 43552, 39964, 80801, 32721, 26329,
    85130, 85149, 85165, 85180, 85186, 74551, 85210, 85218, 85235, 12624, 85255, 85264, 85287,
    85299, 85316, 85332, 4922, 85347, 85367, 85386, 85399, 85419, 85426, 85446, 24947, 85471,
    39569, 85482, 85503, 85516, 85522, 39672, 38182, 85536, 85564, 58732, 85583, 85598, 85608,
    85621, 85633, 16694, 16713, 85655, 41965, 40212, 50262]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 4, -3) (1, 0, 1) c5 = m5
  := by decide +kernel
private noncomputable def c6 : List Nat := [6790]
private theorem eq6 : m5 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 8, -5) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [63796, 22341, 16823, 64942, 22562, 78317, 17129, 6975, 24008, 42008, 38538, 22470, 17139,
    40256, 60156, 41996, 69034, 29512, 31234, 24073, 31458, 38895, 30964, 34334, 78421, 22361,
    25727, 85674, 17852, 25982, 38663, 85688, 24665, 34786, 8607, 39932, 85702, 65469, 85712,
    43830, 3995, 85733, 85751, 85775, 54290, 4306, 85779, 85792, 13411, 30659, 85820]
private theorem eq7 : m5 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 8, -7) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63796, 22341, 64942, 44138, 77946, 78317, 6973, 42008, 77916, 16945, 17553, 70608, 41996,
    40240, 78721, 50700, 7453, 30921, 70604, 40256, 85824, 60156, 69132, 44277, 38895, 31349,
    30964, 25727, 78350, 19662, 78421, 31234, 24073, 22361, 65932, 22764, 44751, 85846, 73483,
    34786, 8607, 39932, 85864, 85733, 77436, 85885, 85891, 85911, 85920, 13411, 85938, 85957,
    57969, 85969, 85995, 76760]
private theorem eq8 : m5 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 8, -7) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [77946, 78317, 6973, 77916, 25174, 59273, 41996, 44277, 70604, 86005, 40240, 921, 59570, 31234,
    60156, 85824, 17139, 69132, 24073, 22361, 18306, 44935, 1366, 41354, 25727, 72801, 69160,
    31572, 86023, 44329, 78551, 86034, 86051, 966, 43486, 86066, 22764, 51134, 44751, 25982,
    78421, 34786, 39932, 46808, 65469, 86083, 24716, 3995, 85733, 85775, 79480, 86110, 86113,
    54290, 77436, 65618, 4306, 85779, 85911, 36637, 85969, 30764]
private theorem eq9 : m5 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 8, -5) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [6817, 63743, 24008, 77916, 50355, 6914, 63824, 38538, 300, 33984, 41112, 86135, 25174, 86159,
    24110, 68022, 43436, 31825, 31229, 16941, 45173, 41045, 17139, 17662, 60156, 1062, 80816,
    25344, 921, 86166, 86187, 86202, 43491, 84470, 59570, 86005, 86218, 72641, 31282, 86230,
    40987, 966, 73114, 86249, 65213, 78035, 86271, 42239, 24507, 76940, 86280, 86296, 86304,
    86328, 84480, 76966, 8948, 72756, 86051, 43486, 70321, 1366, 86345, 84818, 44751, 86357,
    86383, 86391, 86411, 84655, 79569, 86420, 38686, 86440, 86459, 84579, 18018, 60035, 86469,
    45223, 86488, 84808, 50976, 86502, 19642, 34692, 84839, 86527, 84692, 84878, 86535, 86545,
    35771, 2381, 86565, 86582, 74333, 85061, 84759, 86592, 42057, 85775, 46312, 74140, 67095,
    74168, 18851, 34117, 22766, 38663, 86614, 86630, 19998, 9898, 65469, 86640, 86659, 86679,
    84905, 46165, 46840, 84940, 84952, 86691, 65489, 86083, 66907, 86719, 86721, 47008, 86738,
    85001, 86760, 43699, 3995, 35587, 86777, 85751, 86787, 43552, 23608, 79480, 64601, 18839,
    86110, 80801, 32721, 39982, 86801, 84781, 86817, 74551, 79131, 36002, 85789, 85239, 86833,
    86861, 86871, 86895, 86907, 55585, 86926, 86931, 86953, 86974, 86979, 85347, 87007, 15650,
    87014, 87037, 87040, 87066, 87075, 87090, 87116, 87120, 87145, 87158, 87171, 87192, 87214,
    87224, 87244, 30764, 87259, 87266, 87294, 87311, 85564, 85583, 87314, 85820, 87328, 87356,
    87361, 87390]
private theorem eq10 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [6790]
private theorem eq11 : m10 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 8, -1) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [6790]
private theorem eq12 : m10 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 8, -3) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22793, 31249, 23986, 24063, 33960, 77946, 76891, 22583, 30891, 44277, 31234, 17040, 78324,
    42033, 70604, 6975, 17080, 72801, 87406, 44329, 86034, 80751, 84323, 847, 69190, 40559, 24072,
    7761, 41137, 28636, 84393, 80701, 40517, 40541, 38573, 87412, 44856, 65873, 29671, 69160,
    60789, 61531, 50453, 84606, 84609, 87434, 65375, 84443, 84419, 44755, 39932, 24428, 39030,
    84560, 53609, 73558, 84798, 84511, 86066, 65841, 77134, 60021, 18004, 78891, 41101, 40018,
    25982, 84529, 78429, 78716, 46808, 3142, 69568, 11887, 11915, 85114, 87445, 87463, 87486,
    41576, 86113, 46331, 26329, 46365, 87501, 78224, 87518, 55500, 85316, 31612, 87531, 4922,
    87537, 85426, 87556, 85516, 87573, 16573, 85598, 87595, 76770, 41965, 40212]
private theorem eq13 : m10 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 8, -3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6790]
private theorem eq14 : m10 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 8, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30834, 70275, 63729, 39794, 77891, 39784, 30857, 63824, 24063, 77916, 50344, 77946, 30891,
    44277, 44329, 31234, 16941, 85824, 41045, 386, 40987, 50453, 7056, 78551, 84407, 44387, 86005,
    87613, 72801, 31825, 78564, 87621, 25492, 87635, 76848, 68022, 42418, 50976, 72671, 44751,
    44755, 87660, 29182, 78749, 78815, 60156, 79745, 60168, 69132, 40967, 38578, 25380, 65841,
    69214, 34388, 45603, 38599, 73114, 45173, 22766, 24507, 86034, 44935, 65932, 84629, 31509,
    76942, 70321, 86469, 87678, 84470, 87689, 69160, 86357, 43601, 79569, 87698, 23274, 38686,
    87713, 38705, 43444, 1403, 87742, 78817, 87747, 86296, 84657, 1504, 52164, 9263, 31572, 52519,
    87769, 79960, 41334, 87412, 76923, 66669, 78421, 73483, 64388, 8732, 52159, 45985, 86330,
    39932, 84692, 86420, 77090, 86535, 84579, 84862, 87777, 87799, 53609, 61578, 78062, 87813,
    82185, 69508, 46832, 82255, 78963, 87833, 87845, 82272, 87871, 87873, 35771, 87896, 11899,
    87919, 29264, 87927, 87939, 66114, 85019, 42763, 39112, 85733, 87954, 87983, 87998, 87486,
    64576, 88015, 88025, 47631, 74140, 77436, 62099, 46365, 47673, 88039, 84781, 87501, 88063,
    77253, 46808, 61590, 88079, 84905, 46129, 78078, 77321, 79653, 11104, 88093, 65489, 82301,
    52715, 66907, 46948, 86721, 69568, 79014, 47566, 81889, 42491, 88100, 19350, 82354, 85864,
    74333, 88122, 40113, 61914, 85081, 88133, 88156, 82044, 85100, 88169, 82054, 54119, 54136,
    88191, 88193, 60638, 84759, 60643, 88221, 20409, 74109, 88224, 88252, 78118, 88271, 88274,
    81100, 46312, 62053, 86113, 74160, 86801, 88302, 88311, 47708, 88328, 27017, 79099, 88340,
    12236, 62171, 88364, 88378, 79116, 88384, 85186, 79131, 88412, 77549, 88419, 35935, 88439,
    88450, 88464, 78157, 88484, 88506, 88521, 88542, 55187, 39377, 88555, 83012, 12791, 88575,
    69745, 88580, 4577, 88593, 88616, 88631, 83074, 88655, 88656, 55404, 88676, 88688, 62399,
    79175, 88719, 79191, 83296, 88732, 88737, 88758, 83372, 88777, 88792, 55585, 88814, 88830,
    31612, 88840, 88862, 86953, 86966, 83504, 88868, 70505, 88885, 88898, 79246, 87014, 88922,
    63452, 76122, 88931, 88947, 88969, 88984, 83683, 88998, 89010, 15858, 76197, 89036, 87158,
    83765, 85969, 89043, 89063, 89078, 89102, 89113, 40188, 85482, 89133, 89151, 89161, 89176,
    89186, 89200, 89228, 89232, 89256, 89270, 89287, 63555, 89310, 89319, 89329, 89347, 89373,
    89381, 89393, 89411, 84033, 58732, 89430, 89443, 89464, 89485, 89492, 85583, 84109, 89505,
    85598, 89535, 89545, 85621, 87318, 89563, 89570, 89587, 89601, 89623, 89646, 84257, 76770,
    31180, 64921, 89660]
private theorem eq15 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private noncomputable def c16 : List Nat :=
  [22208, 22238, 39817, 39837, 6914, 50355, 22369, 76891, 44269, 72641, 78729, 89670, 22583,
    87406, 65023, 27991, 80701, 24224, 70604, 31436, 1204, 59330, 78660, 18109, 59775, 44983,
    65873, 43569, 44856, 89687, 86187, 86202, 38722, 81495, 81348, 17555, 89707, 33984, 70643,
    89719, 17194, 44903, 34539, 89736, 89758, 40018, 24428, 79614, 65322, 38653, 81705, 51653,
    38663, 84529, 89769, 89777, 81641, 34117, 30928, 80751, 86066, 45223, 86488, 734, 84419,
    81669, 89801, 76959, 89818, 81730, 81524, 42208, 84878, 89838, 89846, 89866, 18018, 60035,
    81476, 1366, 86345, 84457, 7825, 86502, 89886, 81685, 84655, 81718, 84839, 61531, 73365,
    89892, 89908, 35788, 89927, 46284, 74314, 85040, 82486, 89937, 35693, 2601, 79480, 86110,
    60706, 26966, 35721, 72756, 41023, 76966, 80930, 47370, 84952, 89955, 89977, 85001, 89986,
    24688, 90002, 82384, 90030, 26794, 3409, 53035, 24716, 61823, 90039, 90055, 2500, 3513, 82424,
    90070, 90081, 90098, 90125, 74034, 90134, 90152, 90162, 43552, 71680, 42057, 23608, 4054,
    85775, 64601, 80801, 82608, 77999, 82140, 90179, 90202, 69709, 85789, 90217, 82919, 90226,
    90249, 90271, 55251, 90274, 90299, 83031, 90316, 90321, 90337, 90355, 90381, 90392, 90413,
    87518, 86895, 83358, 83395, 90429, 90433, 90461, 90464, 90495, 90502, 90524, 41834, 90534,
    87244, 76419, 90544, 90560, 38182, 87294, 90586, 90594, 90623, 16672, 90626, 84296, 84319,
    90642, 90670]
private theorem eq16 : m15 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat := [6791]
private theorem eq17 : m16 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 24 m17 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [33960, 70608, 38483, 64974, 22793, 39899, 38538, 25174, 70314, 25123, 308, 42033, 40517, 17040,
    31229, 41998, 59273, 34240, 86159, 280, 43486, 81427, 90674, 29671, 78350, 44782, 64985,
    68413, 7760, 41136, 90696, 43436, 78324, 41228, 28940, 921, 81653, 25344, 69190, 19642, 29657,
    19220, 7092, 84511, 90704, 706, 84818, 84522, 24574, 90731, 65213, 41213, 77159, 84545, 35079,
    11416, 90751, 86051, 84606, 38895, 25200, 60021, 18004, 41354, 41101, 66399, 78035, 78716,
    84480, 40652, 90763, 54378, 47127, 54462, 30113, 3497, 90772, 90790, 82079, 2570, 41576,
    82576, 26329, 2652, 82156, 85149, 90805, 85891, 55500, 85316, 83503, 79228, 78165, 36707,
    90826, 40369, 87573, 16573, 87311, 90842, 50091, 40397, 90848]
private theorem eq18 : m16 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [6791]
private theorem eq19 : m16 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [6791]
private theorem eq20 : m16 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22208, 22238, 33960, 44138, 38483, 22793, 64974, 70608, 6914, 22369, 50355, 70314, 78317,
    78721, 42033, 24073, 27991, 24224, 526, 31436, 29404, 70604, 90674, 40445, 59273, 90878, 7098,
    65023, 90887, 90904, 40614, 40517, 78324, 17040, 40256, 65873, 90696, 78668, 81334, 7760,
    84818, 51134, 84522, 78350, 59775, 44983, 38906, 84808, 81495, 18004, 25727, 78614, 34475,
    51242, 38655, 29671, 72933, 29592, 41101, 84529, 17186, 30936, 18306, 41136, 84606, 1204,
    38895, 39868, 706, 24574, 84443, 44782, 51653, 77159, 51671, 46038, 24428, 84480, 60021,
    69113, 7825, 8103, 78026, 81730, 84545, 42208, 84560, 41228, 28940, 40541, 60035, 38573,
    84511, 65322, 90704, 78637, 25200, 81444, 65375, 38749, 81685, 65213, 90915, 61051, 78716,
    81616, 84878, 73558, 90933, 78977, 90944, 85039, 11416, 73648, 82486, 4054, 54290, 26329,
    82140, 90751, 76992, 44973, 84457, 84419, 69190, 86502, 81759, 29932, 84655, 34786, 84718,
    81786, 90763, 82173, 82232, 20107, 61117, 89900, 86545, 54378, 11102, 84952, 42260, 41471,
    85001, 24688, 90972, 47127, 90981, 26794, 74314, 52934, 3392, 3409, 61761, 68668, 35079,
    91006, 19420, 3513, 91014, 82424, 90125, 41538, 74034, 54187, 12052, 43552, 41576, 71680,
    3629, 80801, 91035, 91043, 85149, 91070, 77513, 74551, 65618, 91086, 77552, 82843, 85255,
    91099, 91110, 91130, 85891, 91142, 91153, 90413, 13245, 83358, 83412, 91177, 85920, 83503,
    79228, 78165, 27271, 55688, 91190, 5063, 85938, 91201, 85446, 57969, 91222, 90530, 91244,
    85516, 83971, 91261, 38182, 91267, 91291, 87573, 91301, 50091, 90642]
private theorem eq21 : m15 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [39899, 40508, 41996, 39837, 22583, 17080, 6973, 31229, 308, 81348, 16945, 44856, 17555, 25123,
    18109, 59330, 81313, 29629, 63816, 64984, 7459, 1046, 45223, 78891, 22862, 34240, 40005,
    29657, 91318, 280, 40870, 86051, 80751, 44903, 81427, 86066, 41021, 734, 8079, 19619, 41213,
    66399, 40644, 65469, 81812, 47370, 89986, 24716, 3497, 11731, 39245, 42057, 82576, 85775,
    86110, 69709, 82992, 24947, 49923, 87234, 91334, 76764]
private theorem eq22 : m21 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 24 m22 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [63796, 22341, 23967, 75, 39899, 40508, 41996, 30921, 39837, 40240, 59568, 31249, 6973, 16945,
    41104, 50700, 7453, 31229, 42008, 78177, 81313, 29629, 18109, 308, 31349, 30964, 77134, 22862,
    40559, 8607, 40644, 25123, 63816, 64984, 25405, 41021, 734, 19619, 41213, 19662, 91351, 35034,
    81812, 82329, 39245, 91372, 91386, 12624, 82992, 85299, 91396, 36633, 85426, 91334, 58866,
    85633]
private theorem eq23 : m21 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63796, 22341, 16822, 23967, 63907, 40508, 59304, 41998, 39817, 30921, 76891, 63879, 59330,
    78177, 18109, 6973, 29499, 69049, 25123, 64985, 70707, 31349, 77134, 72911, 40644, 63816,
    22862, 25245, 91419, 91431, 26408, 19619, 41213, 19662, 66399, 91449, 76966, 81812, 47370,
    81063, 24716, 91457, 90134, 11731, 86110, 69794, 90429, 49923, 87234, 58866, 91473]
private theorem eq24 : m21 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [6791]
private theorem eq25 : m21 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [6791]
private theorem eq26 : m15 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [6791]
private theorem eq27 : m15 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 4, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [6791]
private theorem eq28 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 2, 1) (1, 0, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R00.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,4,-1) (1,0,1) R00.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,4,-3) (1,0,1) R00.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,4,-3) (1,0,1) R00.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,4,-1) (1,0,1) R00.union m2 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,4,-1) (1,0,1) R00.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,4,-3) (1,0,1) R00.union m15 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,4,-3) (1,0,1) R00.union m15 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,4,-1) (1,0,1) R00.union m15 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done27
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done28

theorem complete : Certified 17 23 dirs17 dirs23 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo2.R00.PosY
