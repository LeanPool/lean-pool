/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R00Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R00.PosY
/-- Packed bitset 0 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask0 : Nat := sunMask% [
  "6666f6fe66f667f6ff6666f66667f7777ff766e6f6ff77f7ffffff7e66f66666f6ff77f7fffffff6f6f6ff",
  "ffff7f77f7e6eff6f777f77666f666f7f76e6f6efe6e6e66f66f66666e666e6ef6fe7e66e76ee66ffeffff",
  "ff6ee6fe66666eff77fffffffff6fe6eeeffef77777fffffff777fff77f77f76f76eeeefeefe6f6666ff67",
  "666ff6666f66eeefee77ff77g12/ee6f66777f77f77ff7fffffff6ff66efefefffffff666f66777ff7766f",
  "6e77ff77eeeefefeeffefffeffeeeefeefeefeeeeeffeeeefeeeeffeffffffeeeefeg21/effeeeeg21/eee",
  "feeefffeg120/eeeffefe66f6e6f6f76666f7666ef77666f666eff7e7f7f6ffffff6e66ff6667f6g13/6f6",
  "f6ffeeff7777fffeeefe777ff77666f766f7f66e6767ffffff66ff6766666766666766f66777f777f76767",
  "fffffffe6667666667f7f7f7fffffff6ffe7eeeeef777777f666677f77f7766f6766f777666667fe66f766",
  "f667666767eeeeef66667f66e6f7e66767ffffff6e6667666667f777f7fffffff6f677eeeeef7777776666",
  "67f777f7f6e6f7e6ff6766767efe766f66ff6f66766e6e766f77777f66f66eg12/6f766efefeeeg13/6f66",
  "eeffeef77777f66f76ef777ff7f76eeffffff6767f6ff676667f767676766ffefee67676e67f766g12/6f6",
  "766fffffff77ff7g10/eeg12/676f67ffffff776f6667ff6e66ff66ffffff66ff7766ff666fff6666ff6f6",
  "6ff6ee6ff66g10/6676ff6ff7g11/6ff66feffef77ff7ff6ff7677fff77fff7776fffe6776f6ffffff67f6",
  "f76776fe6f76f66f76f66ffef6e7f7feffffff6f77f66f76f6f777f7fffffffffefeeffeff77f7f76776f6",
  "777ff777f6f667f7f667f666fef66f66f76766f7f6f7f666e6f666ffffffeef766ffffffeeffefeefefef7",
  "f7f7fffffff6f67effffff77f77766f67f77f7f777f77766f76666f666fe6ff6ffffffeefeee7f77776e66",
  "e666e666e6676fffffff6e6666e6f666ff7ff7g12/eeeeef7777777667f67777ff76666ee6f76766e66ffe",
  "6f66fff77766666e66f66766f6f676e666e76766ffffff6ee676766666f777f7fffffff6f666eefeefffff",
  "ff66f6e67777f7f6667666f77666f6f7fefeefffffff6ef667f6f66766ff7f66f6e7e6f777ffffff6ff667",
  "77f777f7f7f7fffffff6f667effeef77f77767f66777f7f776fe6766f767666e76fe6ef666f677666f7677",
  "f7776e667666f676e66f76ffffff6ef67666ef76f777f7fffffff6f6f6fffeffffffff6666f6ffffff76f6",
  "76ffffff6f6677ff66766ff6776ff6766f6e766f76767fe676ef6776ffffff6f66766f6f76ff7ff7ffffff",
  "fff676efeeff7f7ff7ffffff7f77ff7f7777fff77777f777fe6676g12/666f766e667666e676e667f6ffff",
  "ffeeeeff666676f777f7g12/eefeffffffff6666767777f77f76766ff777g240/66ff66ffffff76f667fff",
  "fff66f667ee666666e666e66766ffffff6e6e6e76f766f7f7f7fffffff6f666eefeef77777777777777f7f",
  "7766666eeffee77777fff777fffffff7ff777f77f77ffffff77f777f77777ffffff7f7f777f7f77f777f7g",
  "10/77ffffff77f777f777777777f77f777777f777676666ffe666ffffff66667666766f666f66f6e6f6e66",
  "76efffffffe6666fffffff77g10/6f676efeeff7777f76676667777f7f667666eff6f"]

/-- Packed bitset 1 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask1 : Nat := sunMask% [
  "fffffffef6fffff7ffffffff7ff7f77ffff7feeefefff7f7fffffffeeefe6fe6fefff7f7fffffffef6f7ff",
  "ffff7ff7f7fffffffff7f77eeeg15/eeeg17/efeffffffeeeffeg12/6ee6fe77777fff7g12/efeeffffff7",
  "777fffffff7f7fff77f7g15/eeffff7ff67fffffff66feg26/e6f66f7ff77ff7ff7fffffff7ff77ffefeg1",
  "5/7ffff77g256/efefff7f6f7g19/eeffff7f7g10/66fff767f6g13/efefefffefff77g11/7ff7feeeg21/",
  "7fff7g12/77fff7fffffff77g10/efeff677ef7fffff7fffffffeffffeffeg14/7f7ff776g17/efffff7g1",
  "1/eeffff77fffffeffffeefffffffff7effff776ff7g13/6fff7ffefff77fff7g13/6eg18/eefffff6ffff",
  "fff7f7eff7f7f7ffffeeg13/7f7ffffffeeg16/efffffeg16/7fffff7g39/77g39/7g36/77g27/7g12/7ff",
  "fffefffeeg18/7fffeg23/eg13/7g30/7f6f7g15/7f7effefee7fffeffffff7f77f7efffffff77f7g11/ef",
  "ffeff77g16/77g156/77f7ff7ff7ffffffffe76fffffffff6666fff66fff7g23/7ff7ffffffff77ffff66e",
  "g34/6e7ffffffffeffeefefeeffffff7ff676ff6666ff77g11/666effeeg13/7f77f7ff66g33/6f6eff7ff",
  "ffeefeffeef7g23/7fffffffff6f6effffffff7f7g15/7g23/7f677ffffff77f7f77f7f77eefefee6ff76f",
  "fffff6ef6f667ff7eff77f7fffffff6f7f7fffeg58/7ef7ffff77ffffffff7776ffffffff7f77ffffffff7",
  "ff7fffffffff676fffeffff7ff7ffffffff77fffff7g17/7g14/7f7ff77f77f7ffffffff77f7g12/7f7ff7",
  "g36/7f77ff7f7g265/eg11/efffffffefefeeffefeeffffffefeffeffffeeg18/efffeg21/efeg33/7g19/",
  "7g13/7f7fffff7g35/7fff7f7g17/e66g13/767eff777f7fffeefeeeefeefffffffe6eg10/7g21/7777fff",
  "fffff7f77fff6e7efffffff"]

/-- Packed bitset 2 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask2 : Nat := sunMask% [
  "g29/7g17/7fffffffeffff7feffffffff7g11/7g23/7g20/eg53/777fff7g15/eg17/7g24/eeffff7ff7ff",
  "ffffff6g29/eff6fffff77g20/efeg278/efefffff6g27/7g13/6fff77ff7g21/eg45/7g17/7fff7ffffff",
  "f7g11/efeff77fff7g18/eg17/7g30/7g11/efffff7g22/7effff77fff7g13/7fff7g45/eefffffeffffff",
  "fff7effff7f7g19/7ffffffffeeg22/eg216/eg23/eg44/7f7g17/7fffffffff7g10/7ff7g447/efeg14/e",
  "eg118/eeg10/effeg88/7ff7ffff77g10/77g10/77ffffffff7ff7fffffffff7f7fffeg58/7g75/7ff7g30",
  "8/eg29/eg61/7g33/7f7fffff7g60/66g14/67efff77g10/eg11/efeg10/7g33/7ff7g14/"]

/-- Packed bitset 3 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask3 : Nat := sunMask% [
  "fffffffeg21/7fffffffeeffffffff7fffffffeffff6feffffffff7fffffffefff7g23/77feg16/eeg27/e",
  "eeg15/6efffff7ff7g19/eg17/7fffff77g17/eeffff7ff77fffffff6g29/eff67ffff77g13/7ff77ffefe",
  "g21/7g256/efefff7f6f7g25/7g13/6fff76ff7g13/efeg25/7feeeg21/7fff7g13/7fff7fffffff7g11/e",
  "feff67fff7g13/effffeg17/7fffff7g24/7g12/effff77g11/efffffffff7ffffff77ff7g13/7fff7ffeg",
  "22/7eg19/efffffefffffffff7fffff7f7fffffeg13/7fffffffffeg45/7g40/7g76/77g46/efffeg23/eg",
  "68/7f7g17/7ffeffeffe7g13/7ffeg47/77g503/7f677fffffff7f7f7ff7f77eefeffe6ff77g13/7ff7g14",
  "/6fff7g117/eg47/7g16/7ff7g14/7g57/7ff7g270/eg27/efffffffffeg29/efffeg57/7g33/7f7fffff7",
  "g39/7g19/ee6g14/67efff77f7fffeeffeeefeffffffffefeg10/7g40/6efefffffff"]

/-- Packed bitset 4 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask4 : Nat := sunMask% [
  "fffffffeg16/7ffff77ffffffeeffefffff7fffffffeeffe7feffefffff7fffffffefff7g23/7g19/eeg18",
  "/efeffffffeeeg15/6ee6fef7f7g19/eeg17/7g24/eeffff7ff77fffffffeg29/e6f66ffff77g13/7ff77f",
  "fefeg278/efefff7f6f7g25/7g12/66fff767f6g41/7g25/7fff7g12/77fff7fffffff7g11/effff77fff7",
  "fffff7fffffffeffffeg17/7g24/eg17/efffff7g11/eg10/7efffff7fff7g13/6fff7g46/eg13/7f7fff7",
  "f7f7fffffeg23/eg85/77g124/efffeg23/eg23/eg44/7f7g17/7ffeffefee7fffefffffffff7g25/eg188",
  "/7ff7g10/6fffffffff6666fffe6fff7g36/7g41/6f7ffffffffeffeffffeefffffffff676ff6666ff77g1",
  "1/766ffffeg56/7f6fffffffffefefffeg25/7fffffffffeg55/677ffffff77f7f7ff7f77eefefee6ff76g",
  "13/7ff7efff7f7fffffff6f7f7g63/eg19/eg35/eg60/7f7ff77f77f7g24/7f7ff7g36/7ff7g290/efefee",
  "fffffeffffffefeffeg24/efffeg57/7g19/7g21/7g59/ee6g13/7f7eff777f7fffeefeeeffeffffffffe7",
  "eg10/7g51/"]

/-- Packed bitset 5 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask5 : Nat := sunMask% [
  "6ff6f6fefeff77ffff77f7ff6ef7f777fffff6f6f6fff7f7fffffffef6f677fff6fff7f7fffffffff7f7ff",
  "ffff7ff7f7eefffefff7f7g12/6eff6efeef6fe6ff7f7ff7ff6e6f6effffff66e7eeg12/eee6fe7766ffff",
  "7g13/6eeg17/7g17/efefeeffffffe6ff77777ff76e6f6ffffffff7fff7g12/ee6f6677ff7fff7g13/67ef",
  "efefffffffefffef7ffff7g252/eeeffefeeefff6f6f7ff77f7g12/77fff7e7f7f6ffffffee66ff7767f6g",
  "17/effeeff7f77fffeeeff7ffff7g12/7f77f7ffffff66fff77777ffffffff77f7f7f7fff7f7f7f7ffffff",
  "fef6f77776f7fff7f7g12/effeg14/7ff7g14/76ff67feffff7fff7f7fff77feffeff7ff7f76fff7ffffef",
  "fffffffeffe7f7ff67g19/effff77ff77ffffeg19/6e77fffffffff6ffff7777ff6e77ff777fff66g43/7f",
  "eeffffff77g12/7g146/6ffff77ffff7ffffff7fffff6fffeefffff7g10/eeffffeg23/ef7g10/e7ffff7g",
  "12/777g10/7ffff777fffffffff7fffff7ffffff7g12/7g11/7g21/77g10/7g17/77ff77fefe6f77f777ff",
  "fffffff666ffff77g10/eeffffffeeffeg22/77effffff7ff7f7eefeg20/66f666feeg21/7f7ff766e6e6e",
  "7f76fffffffee6666f7fe6fff7g15/eeeeef7777f7feeffefff7g14/6ff66g10/777ff777f6ef6677ff7f7",
  "7ee6f6g12/eee676ff6666ff77f7fffffffff766feffefffffffeffeee7ff7f7g19/efeeg16/6e7ffffff7",
  "6f6f7fffff7g12/77f7f7g15/7f7ffffff77f7f7efffeffff7f7g12/6f6e76ffffff6ef677777fff7ff777",
  "ffffff6ff6f6e7ff76ffffffeff6ff77ef76fff7f7fffffffff7f6fffefffffffffeeffeg18/6f6eg11/67",
  "f7ff77f6f6eff7f777fffffffeff77eg14/efffff7g12/77eefefff7f7fffffffff7ff7g38/7f7f777f77f",
  "777f7f7f7f7g15/77777g36/7ff7f7g276/eeffefffffffefefeeeffffeffffffeeefeeffffeeg16/eeeef",
  "feg31/7ff7ffffff7fffffff7ff777ff7f77ffffff7ff7f7ffff77g20/77g13/7g21/7f7g20/ee6fffffff",
  "7f7f776f7e6f7f7f7fffffffefffefffffffff6ef7ffffffff7g21/7f7ff7ffffff7g17/"]

/-- Packed bitset 6 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask6 : Nat := sunMask% [
  "fffffffeg16/7fffff7ffffffeg17/effff7g10/7g18/7ffff7g11/7g19/eeg16/effefffffffeeefeg13/",
  "eee6fef7e6g20/eg17/7g30/7ff77fffffffeffeg26/e6f66f7ff7fff7g17/efeg18/7g259/efefff7f6f7",
  "g25/7f7g10/66fff767f6g27/7g13/7g25/7fff7g12/77fff7fffffff7g11/efff7777ff7fffff7g12/eg1",
  "7/7g24/effffffff7g11/eff7ff7ffeffffffffeffffffffefffff7ff7g20/effff77ff7g50/eg231/7g12",
  "/7fffffefffeeg22/eg25/7g11/7ffff7g25/7g16/7g12/7g110/77g10/eg43/7ff7f7g56/7ff7ffefefff",
  "f76fffffffff6666fffe6fff7g23/77f7fffffffff7g38/7ff6ef7ff7f7ffeffeg15/676ff6666ff77g18/",
  "eg13/7ff7f7g39/6effffffffefeg51/7g43/677ffffff7ff7ffffffffeffefeefff7g17/7efff7f7g63/e",
  "g11/eg58/eg57/7fffff7f77f7fffffffff7g16/7ff7g36/7ff7g282/efffffffefefeeeg11/efefeeg24/",
  "efffeg77/7g21/7g59/ee6g13/7ffeff7f7f7fffffffefffefffffffff6eg10/7g23/7fffffffff7g17/"]

/-- Packed bitset 7 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask7 : Nat := sunMask% [
  "66e6e666e66ff7ef6666e66676e6e666ef6766fe6677f777feefee66e66667e666ffffff76e6fff6ef67fe",
  "efee66e666eeeeee77f777f6ee6fffffff66e66666e6ffffffff67e6e6fee6e6eeeeef66e66f66e666feef",
  "ef66e666f7e666ffffff66eeefe6e6f6efefeef6e666eeeeee77f777f6e7ffffffff66ef6676ef6ff76f66",
  "777ff77e6fef66eff7e66f6666ef76ffffff666fe667ff66ffffff666fefe6ef66eeeffef77f77eeffeeff",
  "ff77f66f6g127/777f77ffff7ff77ff7777f77777ff7777f7777ff777f7f77g12/777f77ffffff777ffff7",
  "7f77g18/77ff77ffff7fffffff666ff666e6fff766f67777f7ffffffeeeeff7777f76666f6feeffeeeeefe",
  "7766f6ffffffeeeeffe676f6eeeffe6666f6ffffff7ff7f7f666ffffffff66766666f66ff776766776f676",
  "7ff66676e7f67e7f667676ffffee667666677f67ffffffe676efeefeefeefffeffffffeefeee77f7fff676",
  "7fffffff666f666eff6ff76f66666f66ffefee666f67eeeffe66efe6ffefee666f66e76f66ffffff66efef",
  "e66f66feefee766ff7efefeefffffff66f6fffffff6e7f6e6eef6fffffff6e6f6e7e7fef6f6f7f6f6f6e6f",
  "6f6efeefee6f6f6e6f6feeffffff6e6fefee6f6feeeffe6e6f6eeeefef7fff7fff7f7fffffff6666ff66ee",
  "ffffffff6666ff7666ff6676ff66f6ff6f66fffeffffe6f6ffff66ffffffffe67fffefeeffeeeffff66eff",
  "eefefff7f7fff666ffffffff6e66e66ee6efff66e66e6fe6ffffff6e66ef6e76e6ff77f7feeffeffffff6f",
  "66e6ffffff6e76ffee66f6ffffff6ee6f6g14/77ffffffff66766e66f6fff7f66e667e6effffff66766fee",
  "feee67f66efffffff7777f6f766eg12/ef776efeffee6676efeefeee7ff77ff6766fffffff67e66fffffff",
  "f7f77f66ef6f76eeef66e76f66fefff6e66ffeefefeeeeef6fe66fffffff66e6efe6e67feeefef6ee66fee",
  "eeef7ff77ff6e66fffffff667666ffeeeff766f666f6677e66e6e66667666f6f66e66ffeefeee66666676e",
  "67ffffff666eeff66e66eeefee66676fffffff77f77ff6666fffffff77777ffffffff76ff666666f76f6e6",
  "666667676766efeeeeffeffe76666f676666ffffff76e6efe67666eeffeee66fe6eeeeee77f777g12/666f",
  "ef66e6eff7f66f6e666f7766efffffff76666ffe666ffeefef777f7f77f7ffffffff6666efeeeeefeeefef",
  "66fe6feeeeeffffffff67e6fffffff666e66ffffffff66676e66667676e6f66f676666f666f66efefffeff",
  "fffff76666ffffff67f6fff666e6eeefee66666eeeefee7fff77f66e6fffffffefeeeg10/eeeeefeeefeee",
  "eeeeeeeffffffffeeefefeefeeefeefeefeefeffffffeeeeefefeeeeeeefeefeeeeeeeeeefffffffffeeg1",
  "4/e6e66fffffff6666ff7666e666666777666666e66ffeefefe666ef677676ffffff7777ffe66666eeefef",
  "eeeeeeeeeeee77f77ff6666g260/76e66eeeeef766fe6666e67676e66666ef6feefee666e6677ff77fffff",
  "f6feeefef6e6eeeefee666e66ffffff77ff7g13/6f6e6f6fee6fff6e666fee667f6ee6ef6e676f6e6e6f6e",
  "76ffeffe6f6ef66f6e66ffffffffeeefefeeeeefffeeffffffefeffe7fff77ff6e6fffffff666ef666ee6f",
  "f76f76666e76766ef6666e6f676e66eeeeeffeefee666ef7676e6g13/e66e6fffffff666f66g10/7ff66f6",
  "fffffff"]

/-- Packed bitset 8 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask8 : Nat := sunMask% [
  "efeeffeffefff7ffffe6e6fffff7ffe6effffefefff7f7fffffffffee6fff7e7g29/7ffeeeefff7g16/eef",
  "fee66efffffffffefefeefeefeffeefffeeefefffffffffefefeeef6ef7ef6g19/efffeg13/7fff7g15/ef",
  "eef6ef6ff7ff77777ff77e6fefeeeg21/ee6fe677ff66g18/efeffff7ff77efffeeffff77ff7g249/eeeff",
  "e76eeffffffff7f77f7fffffffeefffffffff67f6f6fffffeeefeff7766f6g18/efefff7ff7ffffffff7ff",
  "7f7ffe6ffffffffefffef76fefff7f6f76776ffffffff6677e7ffffff6776f6fffffeeeff66777f67g18/e",
  "g17/7fffffff76ffffffffeeffefeefffff7ff7f6f6f6fffefeff66f6feeffff67efefffefefee6ffff76f",
  "6g21/efef777fffefefefffffffffefefffffffeefffefeg10/eefffefeffffefffffeg16/eg11/eg18/eg",
  "11/eeg22/efefff6feg17/efff6f77ffeg20/7ffff77g20/efefffff7fffeffffffff7g134/eeffeef6g10",
  "/67ffeeffffff66ffffeefffe67ffeeg40/effffffffefffe7fffffff7feg20/7f77fffffffffefffe6ef6",
  "fffffffffe76fffffffeeefeg27/efef7ff7ffeeefefffffffffefeg10/eeeffeeefffffff6ff66fffffff",
  "e76f67efefef67e66fffefeeff6666776e67g18/efefef7f777ffffffff7f7ffff66eg20/7fff766666f7e",
  "f6ef666767efeffeg11/efef67f776666g22/eff77ff7eeefee77f777g18/eeeeeff7f67feeeeffff77g10",
  "/eeffff666g13/77f7g26/77ff7fefefefffffffff7eefffffffefeefefffffffff677ffffff7ff7ffffff",
  "ffeffefe6ff67efffffeffffffffef76g18/eg11/efeffeg18/efeeeg10/effefffefffeeffefefeffffff",
  "fffeefeffffeeg32/efeg21/eg33/7f7fff7f77f7ffffff77f7g10/77ff7777f7g36/77f7ffff77g273/ef",
  "fefeeefefefefeeefeefefffffffeeeeeg24/efefeg31/effeeffffe6fffffff6fff767f7eefffffffeffe",
  "ee6fff76fffffefffff7g24/efffefffffffeffffe7ffff7ff7eefffffffeefffe67ee6fffffff6f6e767e",
  "6eff6f6f6fffffffefeeefffefefee6ef77fff6g26/77ff7g10/7fff6fefffffff"]

/-- Packed bitset 9 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask9 : Nat := sunMask% [
  "fffffffffefff7g13/7fff7fffffefefffff7fffffffffefefff7g34/eefefff7g23/eeg16/eg10/eeeg11",
  "/efffeeeffef7eg21/eg17/7g24/eef6ff7ff7ffffffffeffeg26/e6fe6ffff66g20/eg13/eg266/eeeg33",
  "/7f7fffffffefefefff766f6g20/eg18/7f7g25/7fff7g12/77f7f7fffffff7f7fffffffffeff67777f67g",
  "18/eg17/7g30/7g17/7ffffefffffefffffffefffeffffff7g24/efffffffffefeg28/eg17/eg10/eg91/e",
  "g21/7f77ffeg20/7g26/efefffffffffeg186/7g107/7ff7g10/76g50/eg54/7ff7efefefeff76fffffeef",
  "f6666ff6e6g19/efefeg16/7g41/6effff7f7ffeffeg11/efff67fff6666g22/efffffffffefeeg45/7g10",
  "/eeg56/efefeg34/677ffffff7ff7ffffffffeffefeefff7ffffffeg10/76g18/eg16/eg45/eg25/eg90/7",
  "fffff7f77f7fffffffff7g14/7f77f7g36/7ff7g282/efffffffefefeeeg13/effeg24/efffeg41/7g35/7",
  "g60/7g20/ee6g13/7ffeff7f7f7fffffffefffefffefefff7eg62/"]

/-- Packed bitset 10 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask10 : Nat := sunMask% [
  "fffffffefffff7g11/7fff7fffff7fefffef7fff7ffffffeeeff6e7g17/6fff7g12/eeeffffffff7f6eg16",
  "/eeg16/efffeffffffeeeg11/efff6eef7ef7ff7g13/e6ffffefeffeg12/7fff7ff7g17/eef6ff7ff7ffff",
  "ffffeffeff7fff7g19/e6fe6ffff66g13/7ff77ffeffefffffffefffeffff7ff77f7g254/ee6fff7fff7g2",
  "5/6f7f6ffeffefeeefff766f6g13/efffefffffeg15/7f7feeeg21/7ff77g12/777ff7ffffffff7f7fffff",
  "feeefeee677f67g12/eeffefeffffefffffffefeee7fffffff7f7g17/eff7ff6fffffffffefeff77f77efe",
  "fffefefefffefef6f7f67f77f77g12/e7ff77ffefefffffffefefeffffffff7ef6g14/eef6g13/7e7fff7f",
  "7f7fffefefffffffffefee7fffffefefeeg12/eeg16/eeffffffff7fff7g17/eg21/7f77ffeg17/eff7g26",
  "/eg20/7g50/eeg12/eg27/eeg49/6fffff77g16/77feffefeefff7efffffffff77feffffeg17/efffffeg1",
  "6/7fffff7g31/77ffef77ff7ffefffff6f76fffffeg26/eg17/effeffffffff6f76g31/7f77f7ff7ff7fff",
  "fffffe76fffffeeff6666ef6e6g17/66efefeeg12/7ff77fff666g34/6e7ffffffffeffeffefeefffffeff",
  "f66fff6666g15/766ffffeeffffffffeffeg153/667ffffff7777f7ff7f77eefefee6ff7efffffefffffff",
  "7ff76g13/6f7e7efffeeffffffeeffeeg45/eg19/efffffeeffffeg18/effffefffffeg39/7g16/77f77f7",
  "7f7fffffffff7g10/77ff7f7ff7g15/7f7g18/7ff7g270/efffffffffefeeffffffefefeeefeffeffffffe",
  "feffeg18/effffeefffeeg56/6eeeffffffffeeffffef7effeffeffffffffeefeg16/efffffeeffffffffe",
  "ffeffff7fff6e6g14/eee6g13/766eff777f7fefeefeeeefefffefee6e7eff676f6g41/7ff6efefffffff"]

/-- Packed bitset 11 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask11 : Nat := sunMask% [
  "g13/7g11/7g11/efffff7g11/eefffe7g47/6eg16/eeg16/eg10/eeeg11/efffeeeffff7g22/eg17/7ffff",
  "ff7g17/eef6ff7ff7ffffffffeg29/e6fe6ffff66g20/eg280/eeefff7fff7g25/7g12/eefff766f6g39/7",
  "f7feeeg21/7fff7g12/77fff7ffffffff7f7ffffffffeffef677f67g18/eg17/7fffffff7g22/7g12/efff",
  "f77ff7efffffefefffffefffef7ff7f77ff7g20/eg22/7eg16/effeg13/7e7fff7f7f7fffffeg23/eg45/7",
  "g39/7ff7g23/7g47/7g50/eeg97/7g17/7ffeffefeeffffefffffffff7g87/7fffff7ff7ffffffffeff6ff",
  "fffeg56/7g36/77ffff7ff7ffffffffef6fffffeeff6666ff6e6g40/7ffff66eg34/6g10/effeg11/efff6",
  "7fff6666g22/eg166/677ffffff77f7ffff7f77eefefeefff7efffffefffffff7ff7eg81/eg19/efffffeg",
  "92/7fff7f77f7g24/7f7ff7g36/7ff7g290/efefeeefeffeffffffefeffeg24/efffeg57/7g19/7g63/7g1",
  "7/ee6g13/766eff777f7fffeefeeeefefffefeffe7eg51/6efefffffff"]

/-- Packed bitset 12 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask12 : Nat := sunMask% [
  "fffffffeg21/7fffffffefffefffff7fffffffeeffeeg18/efff7g23/7feeg16/eeg16/eg11/eeg15/6eef",
  "fff7ff7g13/efffffeg17/7ffffff7g17/eef6ff7ff7ffffffffeg29/eeff6ffff6g14/7ff77ffeg22/7ff",
  "7g254/eeefff7fff7g25/6g12/eefff7e6g19/eg21/7f7feeeg21/7fff7g12/77fff7g19/efeff67g16/ee",
  "ffffeg17/7g30/7g12/effff7fff7ffffffffefffffefff6ffff7f7g16/effff7ffeg22/7eg16/effeg13/",
  "7effff7fff7fffffeg13/7fffffffffeg13/eeg70/7ff7g23/7g99/eg40/eeg49/7fffff7g17/7fffffefe",
  "fffffefffffffff7ffeg22/eg531/677ffffff77f7f7ffff77fefefef6ff7efffffefffffff7ff7g14/6f7",
  "f7g83/efffffeeffffeg18/eg50/7g19/7g30/7g41/7ff7g270/eg12/eg14/effeg36/efffeg143/7g14/e",
  "ee6g13/76eeff77ff7fffeefefeefeffffffffefeg51/6efffffffff"]

/-- Packed bitset 13 in the quad geo5r00pos y certificate. -/
noncomputable def certificateQuadGeo5R00PosYMask13 : Nat := sunMask% [
  "fffffffeg29/efffff7g10/eeefffe7g47/eeg16/eg17/eg11/eeg15/eeeffff7ff7g19/eg17/7g27/6ff7",
  "ff7ffffffffeg29/eeffeffff6g41/7g260/efefff7fff7g25/6g12/eefff7f6g41/7f7g29/7g35/efffee",
  "eg24/eg17/7g43/eg17/efffffefffeffff7f7g24/eg23/eg16/effeg14/eg14/eg19/efffeg112/7g47/7",
  "g143/7fffff77g22/efeffff7efffffffff77feg45/7g37/77g17/7ff7g448/66ffffffff7g11/efffef6f",
  "f7efffffefffffff7ff7g19/efffeg78/efffffeeffffeg120/7g41/7g304/eg36/efffeg57/eeg10/eeff",
  "ffeffeffeffeffffffffeeg42/7fffefeg31/77g34/7fff7g55/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g2880/"])
private noncomputable def m2 : Nat := certificateQuadGeo5R00PosYMask0
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := (sunMask% ["g2880/"])
private noncomputable def m5 : Nat := certificateQuadGeo5R00PosYMask1
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := certificateQuadGeo5R00PosYMask2
private noncomputable def m8 : Nat := certificateQuadGeo5R00PosYMask3
private noncomputable def m9 : Nat := certificateQuadGeo5R00PosYMask4
private noncomputable def m10 : Nat := certificateQuadGeo5R00PosYMask5
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := (sunMask% ["g2880/"])
private noncomputable def m13 : Nat := certificateQuadGeo5R00PosYMask6
private noncomputable def m14 : Nat := (sunMask% ["g2880/"])
private noncomputable def m15 : Nat := certificateQuadGeo5R00PosYMask7
private noncomputable def m16 : Nat := certificateQuadGeo5R00PosYMask8
private noncomputable def m17 : Nat := (sunMask% ["g2880/"])
private noncomputable def m18 : Nat := certificateQuadGeo5R00PosYMask9
private noncomputable def m19 : Nat := (sunMask% ["g2880/"])
private noncomputable def m20 : Nat := (sunMask% ["g2880/"])
private noncomputable def m21 : Nat := certificateQuadGeo5R00PosYMask10
private noncomputable def m22 : Nat := certificateQuadGeo5R00PosYMask11
private noncomputable def m23 : Nat := certificateQuadGeo5R00PosYMask12
private noncomputable def m24 : Nat := certificateQuadGeo5R00PosYMask13
private noncomputable def m25 : Nat := (sunMask% ["g2880/"])
private noncomputable def m26 : Nat := (sunMask% ["g2880/"])
private noncomputable def m27 : Nat := (sunMask% ["g2880/"])
private noncomputable def m28 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [7270]
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 24 m1 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c2 : List Nat :=
  [32754, 76147, 43505, 26143, 42344, 32777, 23921, 42390, 102, 43523, 41301, 7465, 42411, 64381,
    88708, 18524, 43697, 26204, 88721, 47475, 85588, 88742, 354, 18714, 24001, 7572, 43670, 24501,
    88758, 88774, 32945, 45655, 76272, 43741, 43681, 88798, 88806, 88820, 76181, 87395, 8817,
    36046, 88845, 786, 814, 79093, 31615, 19417, 85750, 31517, 41375, 45685, 88856, 45792, 19853,
    88879, 43949, 88881, 85204, 88900, 79141, 88922, 36404, 45702, 45459, 27377, 41604, 1212,
    19710, 43904, 48395, 26454, 26444, 8972, 88930, 77205, 88947, 88968, 88980, 88992, 85917,
    32910, 24543, 19732, 89011, 33572, 32845, 89030, 41420, 9345, 77303, 89040, 42521, 24722,
    89057, 2140, 37002, 87629, 89077, 20576, 89098, 89105, 44217, 44233, 89135, 46958, 88155,
    89148, 1195, 1293, 41633, 10610, 89162, 44060, 2118, 76545, 89179, 43965, 89187, 83796, 33232,
    44191, 89202, 89224, 36832, 89239, 89248, 79899, 87472, 86218, 89272, 89288, 56346, 50182,
    37124, 2513, 89310, 80396, 34609, 89326, 89342, 28226, 89359, 89364, 89384, 44527, 89407,
    66782, 89423, 89428, 31925, 89443, 26805, 89456, 3516, 89478, 72568, 89503, 89517, 42579,
    89530, 89548, 89567, 3587, 2719, 89581, 42672, 33099, 89595, 89606, 31758, 2905, 33336, 89625,
    44667, 89646, 89654, 89666, 89695, 89706, 89724, 89735, 89751, 11650, 44311, 37542, 3875,
    89771, 89778, 89796, 89813, 66501, 89838, 89846, 89858, 89881, 84817, 34522, 20704, 89893,
    11090, 89910, 89923, 89944, 89960, 76510, 89973, 80092, 89987, 90001, 90025, 4047, 4087,
    90039, 90059, 72559, 20825, 90064, 44600, 90085, 2749, 11374, 90107, 42653, 90120, 90143,
    90145, 2763, 42665, 26849, 90170, 21920, 90185, 90204, 90213, 3735, 86473, 26923, 25465,
    90238, 90255, 90261, 43280, 90286, 76895, 90294, 41799, 44765, 90310, 41816, 41828, 90324,
    66124, 44791, 3796, 90342, 3821, 90356, 90383, 90390, 90412, 45715, 75416, 90421, 90442,
    90450, 90472, 90490, 90506, 90524, 90542, 90551, 90569, 90589, 90592, 13263, 90619, 90627,
    84191, 90650, 4338, 90667, 90687, 90703, 13320, 90707, 4434, 90725, 90748, 90766, 90777,
    90789, 13502, 90809, 90826, 4616, 38340, 90841, 44922, 90858, 90866, 90891, 90897, 90927,
    90941, 90959, 90962, 90989, 91005, 91009, 41976, 91038, 91040, 44995, 91065, 91082, 91101,
    91119, 91134, 91146, 81110, 38623, 91160, 91173, 45036, 91199, 91208, 45046, 91231, 91235,
    91261, 5026, 45056, 91266, 33408, 22606, 91283, 45101, 91309, 91324, 91338, 91355, 91369,
    52895, 91388, 76004, 91400, 91420, 91435, 91443, 91458, 91478, 62686, 91503, 91516, 91532,
    91547, 62765, 91562, 91577, 91597, 91602, 91624, 91645, 30219, 91657, 91670, 91687, 91710,
    91726, 91734, 91748, 91771, 91783, 91797, 91822, 91829, 91852, 45361, 45385, 91870, 91880,
    91893, 91911, 91928, 91950, 35243, 91952, 91980, 91994, 92008, 92028, 92043, 92055, 92064,
    92095, 26071, 17848, 92110, 40855, 92120, 92142, 92158, 92171, 92189, 23715, 42276, 92207,
    92213, 92234, 92249, 23748, 92259, 92277, 88301, 43491, 92293, 92316, 42308, 92322, 92341,
    92359, 92370, 92391]
private theorem eq2 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [7270]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 4, -1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [7270]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 4, -3) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [23871, 23938, 7280, 83677, 7365, 85507, 43538, 91, 53907, 68768, 7522, 92405, 70653, 63965,
    43661, 42380, 43632, 43045, 26270, 70680, 87302, 92423, 43080, 92438, 92463, 85124, 18680,
    43121, 53896, 31415, 43879, 53947, 43987, 92475, 79130, 65416, 26729, 32929, 85660, 75081,
    92482, 83774, 31624, 18576, 74883, 1426, 64927, 92507, 92522, 47891, 43119, 42823, 20249,
    54864, 19598, 27760, 92537, 92551, 92574, 959, 70812, 36356, 25085, 1450, 54742, 70783, 8843,
    8687, 36324, 32986, 44354, 86179, 92576, 34228, 92607, 41241, 43827, 19676, 1075, 868, 71144,
    92608, 26365, 64543, 64933, 79189, 33632, 32850, 92627, 74918, 1495, 85956, 44046, 36487,
    66241, 87528, 21440, 43223, 44197, 92649, 37044, 79318, 48122, 92661, 27523, 55005, 26302,
    719, 85950, 85992, 36503, 76204, 92676, 92701, 34326, 92717, 92726, 92745, 92764, 71220,
    92781, 2826, 92796, 37903, 74229, 92813, 19294, 21270, 33000, 41429, 42475, 9848, 92830,
    92845, 92858, 49388, 92878, 49403, 92882, 92911, 92917, 92931, 71210, 92952, 92960, 92990,
    86093, 69878, 93000, 84850, 80463, 93023, 3439, 25351, 44268, 44580, 93039, 42629, 93052,
    45873, 93068, 93074, 93097, 93104, 93122, 26891, 70099, 66998, 93139, 22156, 46979, 67101,
    93159, 42719, 33740, 93181, 93191, 93206, 93223, 93240, 93263, 93276, 93293, 93297, 93322,
    93337, 93348, 93370, 38294, 93386, 93404, 93415, 13964, 33401, 93435, 93452, 84293, 93465,
    93478, 93490, 93516, 93524, 93547, 87981, 93552, 93575, 63081, 93586, 93613, 93627, 40601,
    93637, 93656, 45352, 93673, 93680, 17590, 93696, 93727, 93732, 40994, 68703, 93750, 93767]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 4, -3) (1, 0, 1) c5 = m5
  := by decide +kernel
private noncomputable def c6 : List Nat := [7270]
private theorem eq6 : m5 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 8, -5) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [78314, 68820, 54, 18665, 23973, 68787, 70622, 18547, 43597, 26233, 93789, 24374, 27574, 35947,
    18803, 8011, 93802, 41290, 43610, 31544, 30354, 34420, 54819, 45635, 7894, 26168, 84621,
    43898, 93811, 8192, 27836, 65036, 93825, 93847, 93870, 24057, 24980, 24587, 93881, 19196,
    9401, 20370, 44240, 87464, 93889, 93905, 93920, 21646, 56960, 93942, 93952, 93975, 58087,
    37444, 93991, 44768, 50514, 50536, 94009, 94028, 94037, 87271, 94061, 35801, 94079, 94090,
    94097]
private theorem eq7 : m5 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 8, -7) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [68820, 23973, 70622, 68787, 47274, 84634, 26233, 43597, 27284, 27574, 85569, 94112, 87348,
    85150, 43610, 94135, 65036, 84621, 24230, 8192, 71917, 27836, 47887, 43898, 24057, 70887,
    71650, 54819, 93811, 7894, 75020, 94158, 93847, 80558, 86134, 85976, 44341, 9401, 84760,
    87464, 94168, 93905, 37805, 93942, 93952, 21938, 94190, 50514, 94203, 59210, 94209, 78568,
    94231, 35801, 94079, 94254, 94269, 94285, 94090, 41116, 94290]
private theorem eq8 : m5 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 8, -7) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [78314, 68787, 84634, 26233, 27284, 35947, 87348, 94135, 18803, 94311, 84621, 94112, 64073,
    54119, 45635, 7894, 65036, 94329, 523, 54819, 93811, 1023, 94347, 47658, 75020, 66239, 85976,
    94158, 79302, 56707, 93847, 37507, 85607, 24057, 43205, 54718, 47887, 84760, 94365, 94168,
    49480, 94382, 94398, 94414, 28617, 37805, 94431, 58087, 94439, 94451, 94474, 94190, 86134,
    50514, 94484, 94506, 94209, 94519, 94537, 94550, 94079, 94562, 94090, 94585, 83526, 41116,
    94290]
private theorem eq9 : m5 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 8, -5) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [78314, 7280, 47319, 7365, 43538, 26168, 53907, 7522, 68768, 85552, 41290, 43653, 35947, 63965,
    36016, 43640, 18803, 46492, 26270, 94607, 94621, 27284, 87324, 88096, 94311, 32929, 94628,
    83772, 53896, 78801, 88081, 92431, 65036, 45645, 47887, 43987, 94649, 19598, 27760, 48030,
    94664, 92507, 960, 94677, 47658, 94697, 92661, 92574, 74883, 55005, 34064, 94329, 36356,
    94713, 76271, 523, 94726, 92482, 54864, 94746, 48714, 92607, 1023, 94347, 47969, 32850, 7709,
    41620, 94759, 43835, 70909, 70785, 868, 71144, 1426, 36465, 64933, 79189, 94772, 44046, 94785,
    94158, 85887, 92649, 94806, 94821, 79318, 94838, 31394, 94858, 43205, 1551, 94873, 21270,
    94895, 94906, 44197, 29871, 34326, 92717, 86197, 92743, 94414, 71220, 35665, 94912, 94940,
    94948, 94474, 94974, 21099, 93191, 94976, 65389, 48122, 76204, 92676, 95002, 92576, 44240,
    84760, 65730, 76360, 49403, 88557, 92882, 95011, 94168, 92931, 94382, 95029, 95048, 95069,
    50145, 71210, 95075, 92952, 95094, 37164, 94398, 28617, 93000, 95108, 50318, 88490, 95120,
    95143, 95161, 95175, 37257, 95196, 95210, 3503, 28706, 95223, 95241, 95261, 93975, 86446,
    95267, 94439, 93074, 95285, 80170, 37499, 26935, 44728, 93991, 70085, 31785, 95308, 22152,
    95324, 95340, 95355, 42719, 35726, 94484, 95365, 95379, 95397, 21170, 95421, 95430, 93263,
    95444, 95461, 93337, 42981, 95476, 95500, 95510, 59673, 94537, 95531, 95547, 81152, 95564,
    95576, 94552, 95586, 95608, 95626, 17000, 95641, 95659, 95664, 95682, 87981, 62895, 95698,
    95726, 93613, 94562, 95743, 93656, 95746, 95762, 95780, 95796, 23647, 95816, 93732, 95839,
    95853, 83526, 95871, 95880, 95902, 41116, 95915, 41177, 27138, 23827, 95920, 95950]
private theorem eq10 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [7270]
private theorem eq11 : m10 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 8, -1) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [7270]
private theorem eq12 : m10 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (3, 8, -3) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [23871, 23902, 85507, 35371, 23938, 84634, 95957, 70653, 83707, 78730, 26232, 95972, 87302,
    92463, 85124, 18680, 85660, 31624, 43121, 18576, 43045, 24401, 28311, 94135, 92701, 88029,
    87348, 64543, 33632, 79073, 31415, 43119, 95996, 53941, 96014, 26338, 96029, 92608, 1450, 719,
    70783, 47891, 75020, 74918, 36483, 84850, 92813, 19676, 69214, 54819, 26729, 19294, 71825,
    26302, 92475, 92627, 92537, 44341, 36503, 37044, 42475, 92830, 92878, 75183, 49480, 78480,
    72451, 37805, 94431, 72211, 33081, 93052, 93068, 94451, 84086, 96042, 67101, 86134, 50514,
    93181, 93223, 93348, 93415, 33401, 93435, 84247, 84293, 93478, 93490, 96059, 93627, 53427]
private theorem eq13 : m10 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 8, -3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [7270]
private theorem eq14 : m10 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (1, 8, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [32754, 76147, 7280, 70606, 42344, 32777, 68768, 42388, 47319, 41303, 85490, 53816, 84634,
    92405, 19052, 63965, 85632, 70653, 92551, 47475, 94112, 43653, 354, 43835, 53941, 7536, 85607,
    27284, 96071, 87302, 92423, 43056, 32929, 85660, 85616, 92463, 32804, 94135, 96085, 45794,
    54864, 78831, 47887, 47891, 96108, 75102, 36324, 83774, 64696, 75020, 43879, 87348, 94713,
    65036, 87393, 92574, 41628, 92608, 43205, 92661, 36356, 92507, 43904, 79189, 32850, 28311,
    48109, 8181, 64927, 1450, 27377, 70887, 70909, 55005, 88930, 96121, 96133, 94785, 44060,
    76239, 88947, 34228, 69214, 76805, 96146, 64933, 96171, 65457, 94772, 45916, 79579, 85976,
    96176, 85992, 94158, 46586, 88479, 96199, 76204, 55728, 83821, 92576, 84744, 69395, 92593,
    34326, 49277, 92813, 48122, 48252, 33232, 89162, 56707, 84000, 89179, 85917, 49287, 33292,
    85950, 96211, 94873, 41429, 76545, 96226, 79793, 96252, 49358, 96266, 84817, 76378, 94168,
    86218, 75183, 76601, 49480, 92743, 96279, 96291, 96319, 75332, 96325, 92990, 71220, 96338,
    28617, 50301, 96359, 96369, 96398, 50338, 96413, 96427, 96444, 84850, 96462, 96479, 34656,
    80117, 37805, 72211, 93039, 96495, 77648, 96510, 21823, 96521, 86446, 96542, 90085, 96545,
    96566, 45873, 37370, 93097, 90185, 44667, 3735, 10475, 96587, 96605, 96622, 96630, 96646,
    46979, 86134, 80231, 50514, 94484, 95365, 95379, 94506, 49338, 96656, 92830, 84760, 84780,
    96681, 92858, 56831, 49388, 71184, 96699, 94365, 89272, 66513, 96708, 50182, 50694, 92960,
    50750, 96728, 96738, 33215, 96756, 37197, 96769, 65896, 96794, 96806, 28606, 86297, 89364,
    95161, 96818, 96841, 96851, 96879, 96887, 21892, 42672, 96904, 77675, 96916, 65969, 57235,
    96935, 71258, 70024, 44728, 96959, 96967, 33726, 85265, 96991, 96996, 97022, 86540, 97031,
    84086, 97045, 84105, 84117, 94190, 93159, 97061, 42700, 86566, 50501, 21117, 93181, 93223,
    11826, 97073, 77850, 93263, 97099, 97113, 93293, 97130, 97142, 97165, 97175, 97189, 97215,
    90703, 97222, 97242, 86680, 86688, 97257, 97279, 97293, 97300, 97327, 93348, 90777, 97332,
    97350, 90809, 97372, 97379, 97404, 93400, 93415, 97416, 73866, 97430, 97450, 97469, 32021,
    97481, 97501, 4830, 97507, 97522, 97549, 97566, 97575, 13903, 97595, 13964, 97613, 97626,
    97647, 59673, 97662, 70214, 97665, 81046, 97684, 97710, 93452, 97722, 97743, 67474, 84245,
    97759, 94537, 97762, 67509, 97787, 91208, 97796, 97821, 85442, 97828, 46732, 97843, 84293,
    97860, 94550, 97875, 97894, 84441, 97904, 97932, 86898, 97937, 95663, 83077, 97963, 53113,
    91624, 97979, 97987, 98008, 86955, 98016, 98042, 98060, 98067, 98094, 98110, 98124, 98142,
    91710, 63081, 98154, 96059, 53267, 42174, 98170, 98178, 94562, 98196, 95743, 98221, 53427,
    63231, 98228, 91928, 98249, 98259, 32665, 98276, 98299, 98315, 98333, 93727, 98342, 98364,
    98376, 98395, 63310, 98401, 98427, 98443, 98460, 98478, 98495, 95816, 93732, 40919, 94585,
    83518, 98510, 92249, 87117, 53523, 87121, 98514, 98540, 87143, 98558, 41116, 98563, 76737,
    94290, 68703, 98586, 95915, 98604, 98621, 98632]
private theorem eq15 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35371, 43505, 102, 53796, 85507, 42361, 7522, 53907, 23921, 43617, 83707, 85588, 78730, 18524,
    78801, 85577, 88029, 64162, 70719, 96014, 98652, 24501, 45645, 46561, 94677, 92438, 76272,
    41373, 7497, 36016, 46544, 88782, 19853, 87324, 814, 1426, 98664, 71825, 64879, 1023, 88922,
    94329, 47969, 523, 94628, 98680, 88900, 88879, 31394, 94664, 79141, 36465, 8972, 88856, 32926,
    47658, 98699, 8817, 92627, 98711, 1547, 89054, 94858, 48030, 43941, 45459, 42508, 960, 94838,
    18714, 853, 26444, 26336, 26729, 34064, 43987, 36404, 19732, 44046, 98727, 98744, 98756,
    36503, 94759, 89077, 85887, 89135, 88992, 74883, 94347, 85204, 85956, 98779, 73662, 77303,
    48718, 98798, 89224, 66471, 95069, 78480, 98801, 26805, 94431, 44644, 93068, 89606, 98821,
    98847, 66074, 98859, 93206, 98865, 20236, 1195, 32845, 98891, 98901, 89057, 86001, 95011,
    98918, 98932, 98957, 98971, 79992, 89944, 95094, 98982, 93000, 99004, 99014, 50318, 72451,
    99026, 44527, 99055, 80109, 95175, 99065, 3503, 99077, 95241, 72568, 99094, 46971, 99105,
    33081, 20899, 42665, 94451, 93074, 47068, 2874, 99124, 99151, 93122, 89625, 99154, 26891,
    99177, 3776, 94940, 86473, 21990, 80170, 37499, 99190, 75256, 25572, 99213, 96042, 67097,
    99229, 99245, 84878, 78543, 99252, 89778, 89796, 89813, 66163, 99276, 99283, 99301, 67278,
    99317, 90707, 99343, 99356, 93337, 90766, 99363, 99379, 99393, 46220, 13646, 99411, 99433,
    99443, 99464, 99483, 59481, 91034, 91065, 91173, 99502, 38695, 95564, 99518, 99529, 99551,
    45101, 81288, 91338, 99567, 99569, 71347, 67602, 99589, 99613, 85108, 99620, 93656, 91950,
    99639, 99653, 99671, 17848, 92120, 40945, 95853, 99690, 99706, 99721, 92361]
private theorem eq16 : m15 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat := [7271]
private theorem eq17 : m16 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [23902, 23871, 43538, 78314, 68787, 42411, 95972, 26204, 41290, 35947, 70681, 95957, 88798,
    45655, 43045, 64073, 43741, 75081, 43121, 18576, 85124, 45702, 33632, 88806, 95996, 46492,
    45685, 24401, 19294, 85150, 36304, 74918, 92701, 7572, 94607, 70787, 88881, 99740, 48395,
    31517, 786, 26302, 31415, 47838, 79298, 42579, 24543, 89148, 64909, 71144, 8738, 64543, 92482,
    92522, 99752, 70783, 27760, 44341, 84682, 37044, 79318, 92845, 76360, 92717, 92882, 94414,
    80396, 28226, 35665, 28706, 90143, 99775, 31758, 2905, 41799, 22156, 95355, 44311, 3875,
    90390, 90412, 90650, 93322, 4434, 94519, 99779, 76728, 91670, 91797, 94090, 42278, 42308]
private theorem eq18 : m16 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [7271]
private theorem eq19 : m16 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [7271]
private theorem eq20 : m16 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [23902, 68787, 43505, 41212, 43538, 53796, 85507, 47274, 7522, 23921, 53907, 88708, 26204,
    18524, 85596, 84621, 85569, 85124, 70719, 26233, 88774, 45655, 41241, 94311, 88798, 43045,
    64073, 18576, 7497, 85750, 74918, 7578, 1426, 36299, 92522, 20249, 71144, 76272, 43741, 75081,
    41375, 92627, 31624, 43121, 31394, 19710, 88922, 43987, 786, 85150, 43158, 92475, 65416,
    71825, 99752, 8817, 64879, 88742, 88879, 79141, 26365, 47966, 69660, 48395, 54718, 54842,
    26302, 79093, 8711, 44354, 89054, 89057, 77205, 86179, 76347, 43080, 18706, 853, 48050, 64909,
    26729, 88881, 70812, 36404, 19732, 45459, 24401, 19294, 92482, 31415, 85956, 85222, 66241,
    44341, 98744, 36503, 21440, 79302, 85887, 48742, 44197, 46041, 71650, 88900, 1195, 8972,
    70783, 47838, 32845, 95996, 98901, 77303, 44191, 44217, 79318, 49451, 99805, 92764, 92781,
    26805, 93068, 89608, 93847, 80558, 30644, 89148, 64543, 83796, 1561, 84682, 9401, 66471,
    92845, 84788, 92717, 95011, 87472, 99809, 92931, 89288, 71210, 99838, 50206, 37694, 86093,
    69878, 89326, 86277, 89423, 90001, 99065, 25351, 44268, 95241, 42579, 2749, 90107, 90143,
    93052, 99844, 99870, 94451, 2874, 99775, 93122, 26891, 25586, 22087, 22156, 90342, 11650,
    67101, 99874, 84878, 90390, 93191, 93206, 90412, 37597, 58871, 99889, 93240, 93297, 90542,
    99907, 13320, 80904, 93322, 99356, 86713, 99924, 93337, 46220, 94209, 99942, 99960, 99981,
    94519, 99779, 99989, 100010, 91173, 81219, 22606, 100022, 100039, 76728, 62765, 100059, 91581,
    91670, 93627, 91797, 100075, 93656, 83399, 93673, 91950, 91980, 100093, 93696, 94090, 92189,
    42308]
private theorem eq21 : m15 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [35371, 23938, 42411, 70680, 24501, 78730, 45685, 88806, 64162, 92438, 42380, 88721, 18680,
    54119, 7894, 87314, 19853, 94664, 47658, 94858, 48030, 8738, 100098, 523, 31517, 10610, 36487,
    21470, 44233, 89135, 92726, 80194, 68856, 43670, 85204, 814, 8687, 92882, 98918, 94414, 80396,
    12246, 99055, 94431, 72568, 42665, 99151, 2905, 89625, 90204, 98859, 90383, 44311, 3875,
    89771, 89813, 90707, 100126, 93435, 91160, 38695, 91283, 45101, 93478, 93552, 92120, 92359]
private theorem eq22 : m21 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [23973, 68820, 26159, 23938, 91, 42411, 70680, 85532, 24501, 71671, 43632, 88721, 45685, 43119,
    85547, 88806, 19853, 42380, 54401, 68951, 71917, 27836, 814, 85787, 68856, 27523, 26454, 8738,
    100098, 54119, 31517, 89135, 92726, 37903, 44311, 44233, 37044, 9848, 100135, 80396, 93905,
    93952, 42665, 45897, 89625, 66947, 90383, 3875, 100156, 100175, 100126, 100182, 78568, 100204,
    93435, 91283, 45101, 35801, 93552, 100218, 17515]
private theorem eq23 : m21 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35371, 23973, 47239, 64056, 68820, 23938, 26159, 63986, 85532, 70681, 100236, 69047, 71671,
    78730, 64162, 54234, 100251, 83707, 85547, 74985, 74067, 77429, 8738, 54119, 87314, 42361,
    42380, 85787, 54401, 100098, 71917, 19853, 92726, 100256, 100287, 68856, 69589, 69226, 100296,
    27757, 86001, 65715, 9848, 34533, 11169, 66607, 100135, 93905, 98982, 12246, 100305, 93952,
    100320, 45897, 99190, 86545, 3875, 3913, 100126, 45574, 100340, 100364, 78568, 93435, 100368,
    100392, 100413]
private theorem eq24 : m21 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [7271]
private theorem eq25 : m21 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [7271]
private theorem eq26 : m15 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [7271]
private theorem eq27 : m15 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-3, 4, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [7271]
private theorem eq28 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 1, 3) (-1, 2, 1) (1, 0, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R00.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq1
    sp1
private theorem done3 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,4,-1) (1,0,1) R00.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,4,-3) (1,0,1) R00.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done6 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done5 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,4,-3) (1,0,1) R00.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (0,1,3) (3,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done10 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,4,-1) (1,0,1) R00.union m2 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 19 23 dirs19 dirs23 (0,1,3) (1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,4,-1) (1,0,1) R00.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,4,-3) (1,0,1) R00.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,4,-3) (1,0,1) R00.union m15 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (0,1,3) (-3,4,-1) (1,0,1) R00.union m15 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done15 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done27
private theorem done28 : Certified 19 23 dirs19 dirs23 (0,1,3) (-1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done0 : Certified 19 23 dirs19 dirs23 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done28

theorem complete : Certified 19 23 dirs19 dirs23 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo5.R00.PosY
