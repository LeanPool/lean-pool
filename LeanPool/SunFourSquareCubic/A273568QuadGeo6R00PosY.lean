/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R00Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R00.PosY
/-- Packed bitset 0 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask0 : Nat := sunMask% [
  "ffffffff777777f77777f7f7777777f7f77777f777f77777ffffff7f777ff7f777g13/7f777ffffff77777",
  "77777777777ff7f7777ffffffeefeeeff7666f6f66766766666766666766g25/66f66ff77ff7fffffffefe",
  "eefefeef777f776676767777f7767676f6f766f6ef66fe6ff6f6ff6ff6ff66f6ef66f66f66f6efe6f66f66",
  "fffffffe6f67f66ff6f77ff7g10/6ffeffeff77ff7f66f6ff77ff7fffffff6ff677f7ff7ff6e666ffff77f",
  "7e666fee666f6e66ffee66ef6f66g12/effe6g16/e66efeeef7f7f776ffe667f7fffff6e666ffff666f666",
  "fff66666f66766f6f6ffffff6ef66f66f666e6f766ffffff6ef66666f666f7f7f7fffffff6f676eefeef77",
  "f77f66f66677fff777f77ff6f7666666efff6f6666f6676666666e6666eefeee66f6f6ee6766ffffff7f77",
  "7ffffffff777f7fffffffffeeeffffff777777766e667777f7ffffff66f766eeeeeefefeeeeefeefefeeee",
  "g12/efeeeeeeeffeg12/eeeeeeg18/eeeeefffffffeeeeeefffffffeeeeg14/e6f676ef6e76e666f6f66e7",
  "66666f66f6e7f667f7ffffff6e66e7fffffff777f7fffffff6fee7eeeeeff77777e6e66f777ff7ffffff6e",
  "f76fef6776fe7776ffffffe66776ff67feeefffee6ff76e66776g19/777f7fffffff7f776eeeffff77777e",
  "66776f777f7f66776e6ff7677777fff777777ff77f77777ffffff77f7f77ff777f777f7ffffff7ff7777f7",
  "77ff7f7f7g18/7777f777777777f7ff77777777f7f7f7f777ff7ff7f7f77fff777ff77f77fffffff7f777f",
  "fff77ffffffff7777fffffff7f7f7fffffff7f777g13/7777ff777f7f777f7f7f7776ee7fffeef7f66f6ff",
  "66e66f66ef6f66e66f66e6ffe6f76g13/7ff77ff7f7fffffffff6ff6feeeeff77f7ff66e76ffffffff6f66",
  "fe6f76fff666efe666666f6f7777f7777777776666666e666e6676fffffff6e6666666666g15/6f6eeeeef",
  "7777776f67f6ffffff7f7777feffeefff7f7ffff777ff7777ff7777ff77f7ff7777ff777fff777ffffff7f",
  "f7777ff777g15/777ffffff7ff777ffffff7ffff77ff7777ff777f77777ff7f77fffffffff777f77777fff",
  "ffff7f777ff7777ffffffff7777f7777ff7f7f7fffffff7f777fffffff77f77f7777ff777f7ff7777f7f7f",
  "766666ffe6f6766f667766667f66667676667e7e667ef7f67g12/666667f777f7fffffff6f667eefeeffff",
  "fff66f66f77f7f77666676ff76f76766ffe667f76f66fffffff76666f766e6f76f66ff6e76fffffff7f7f7",
  "f7f666ff777fffffffff6f66fffffff77777fffffff777ffff66e6f76f76feeeeeefef6e6ffffff666ee66",
  "667e666f7e666e6e6e667f6ffffff6e76f6ef66e6f777f7fffffff6ffe6feeeff7777f76666ef777ff7767",
  "6e666f7e67767f6ff77f777f6ff7766f67767f677f6f677e6f6ff67f6ffffff7f77f77766f6g20/eeff7f7",
  "7f77766f67777f77f67f677f7f66ef6e6fff66e6ff667ffffff66fe6666fe6f66fe66e6f76eg13/6ff66f7",
  "f7f7g19/7f77766f66677f7ff7eff66eeffeef7f777ff77f777f7ff7777f7ffffff77f7f777f777f77777g",
  "12/77f77ff7f7f7fffffff7f777ffffff77ff7fffffff77f7ff77777777f777666766ffffff77f7776f676",
  "6f6e766e6676f77f777g12/6e676efeeffef777f7fffffff6ff66ffffff777777eeefee7777f776f77666f",
  "767676667ff666767f76f6766776fe66f67666f67e667e7e767ffffff6f6667efeefff777f7fffffff7f66",
  "7effeef777777676667ffffff77666767f7e776e6e6fef6e6e6f6f766e6e666e6ee66e6e6f7f7f7f7f7f7f",
  "fffffeeeeee77f7f7f7f7f7fffffff6f6e6fefeffffffff66e6e677f7f776e6e666f7e6666667fe66666ff",
  "66fef66666fe6666e76666ee676e66776ffffff6e7666g19/6f676efeeef777777e666667777f776766666",
  "f76667ef66ff6f66efff67e76f6667ff66676f6f67eff6f76fe6ffffff6f7f7667ff66f77g10/7ff66ffff",
  "ff7f7f77676f66777ff7776f66efffee7667e6fe67e6f6f7e77667e6f667ee766fef76efe6f66fe6ffffff",
  "ff77f7fffffff777f7fffffff6f7e6feefeff777f7f667e67777f77667e676f7e66667e6fe67e666f7e766",
  "67e66e6fe67667e667e7e6e667e6ffffff6e67e66ff7e6f77ff7fffffff6f7e6g12/6667effffffff66fe6",
  "76f7f666f6e6fe66ff77f7f76666f66666e67676ef66fee7e6f7e6ffffff6e66e66666f6ff77f7g25/676e",
  "6ffffff766ee6eeffee666776fe677666f7776667766667766667f6e6e776e66777g12/66f776f777fffff",
  "ffff6f77g13/7e67767777f77fef7766f776"]

/-- Packed bitset 1 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask1 : Nat := sunMask% [
  "ffffffff777777f77777f777777777f7777777f777f77777ffffff7f777ff7f777g13/7f777ffffff77777",
  "77777777777ff777777ffffffeefeeeff7666f6f66766766666766666766g25/66f66ff777f7fffffffefe",
  "eefefeef777f776676767777f7767676f6f766f66f66fe6ff6f6ff6ff6ff66f66f66f66f66f6ef66f66f66",
  "fffffffe6f67f66ff6f77ff7g10/6ffeffeff77ff7f66f6ff77ff7fffffff6ff677f7f77ff6e666ffff77f",
  "7e666f6e666f6e66ffee66ef6f66g12/6ffe6g16/e66efeeef7f7f776ffe667f7fffff6e666ffff666f666",
  "fff66666f66766f6f6ffffff66f66f66f666e6f766ffffff6ef66666f666f7f7f7fffffff6f676eefeef77",
  "f77f66f66677f7f777f77f76f76666666fff6f6666f667666666666666eefeee66f6f6e66766ffffff7f77",
  "7ffffffff777f7fffffffffeeeffffff7777777666667777f7ffffff66f766eeeeeefefeeeeefeefefeeee",
  "g12/efeeeeeeeffeg12/eeeeeeg18/eeeeefffffffeeeeeefffffffeeeeg14/e6f6766f66766666f6f6667",
  "66666f66f667f667f7ffffff6e66e7fffffff777f7fffffff6f6e7eeeeeff7777766666f777ff7ffffff66",
  "f76fef6776fe7776ffffffe66776ff677eeefffee6ff76e66776g19/777f7fffffff7f776eeeffff77777e",
  "66776f777f7f66776e6f77677777fff777777f777777777ffffff77f7777ff777f777f7ffffff7f77777f7",
  "77ff777f7g18/7777f77777777777ff77777777f7f7f77777ff7ff7f7f77ff7777ff77f77fffffff7f777f",
  "f7f77ffffffff7777fffffff777f7fffffff7f777g13/7777ff777f7f777f7f7f77766e7fffeef7f66f6ff",
  "66e66f66ef6f66e66f66e6ffe6f76g13/77f77ff7f7fffffffff6ff6feeeeff77f7ff66e76ffffffff6f66",
  "f66f76fff666efe666666f6f7777f7777777776666666e666e6676fffffff6e6666666666g15/6f6eeeeef",
  "7777776f67f6ffffff777777feffee7ff777ffff777ff7777ff7777ff77f7ff7777ff777fff777ffffff7f",
  "f7777ff777g15/777ffffff7ff777ffffff7ff7f77ff7777ff777f77777ff7777ffffffff7777f77777fff",
  "ffff7f777f77777ffffffff7777f7777ff777f7fffffff7f777fffffff77f77f7777ff777f7f77777f7f7f",
  "766666ffe6f6766f667766667f6666767666767e667ef7767g12/666667f777f7fffffff6f667eefeeffff",
  "fff66f66f7777f77666676ff76f76766ffe667f76f66fffffff76666f76666f76f66ff6676fffffff7f7f7",
  "f7f666ff777fffffffff6f66fffffff77777fffffff777fff76666f76f76feeeeeefef6e6ffffff6666e66",
  "667e666f7e666e6e6e667f6ffffff6e76f66f66e6f777f7fffffff6ffe6feeeff7777f76666ef7777f7767",
  "6e666f7e67767f6ff77f777f6ff7766f67767f677f6f677e6f6ff67f6ffffff7f77f77766f6g20/eeff7f7",
  "7f77766f67777f77f67f677f7f666f666fff66e6ff667ffffff66f66666f66f66f666e6f76eg13/6ff66f7",
  "f7f7g19/7f77766f66677f7ff76ff66eeffeef7f777ff777777f77f777777ffffff77777777f777f77777g",
  "12/77f77ff7f7f7fffffff7f777ffffff77f77fffffff7777ff77777777f777666766ffffff77f7776f676",
  "6f6676666676f77f777g12/6e676efeeffef777f7fffffff6ff66ffffff777777eeefee7777f776f77666f",
  "767676667ff666767f76f6766776f666f67666f67e667e76767ffffff6f6667efeefff777f7fffffff7f66",
  "7effeef777777676667ffffff77666767f7e776e6e6fef6e666f6f766e6e666e6ee66e6e677f7f7f7f7f7f",
  "fffffeeeeee77f7f7f7f7f7fffffff6f6e6fefeffffffff66e6e677f7f776e6e666f7e6666667fe66666ff",
  "66f6f66666f666666766666e676e66776ffffff6e7666g19/6f676efeeef7777776666667777f776766666",
  "f766676f66ff6f666fff67676f6667ff66676f6f67eff6f76fe6ffffff6f7f7667ff66f77g10/7ff66ffff",
  "ff7f7f77676f66777ff7776f66efffee7667e6fe67e676f7e77667e67667ee7667ef76e7e6f667e6ffffff",
  "7f77f7fffffff777f7fffffff6f7e6feefef7777f7f667e67777f77667e676f7e66667e6fe67e666f7e766",
  "67e66667e67667e667e7e6e667e6ffffff6e67e66ff7e6f77ff7fffffff6f7e6g12/6667effffffff66fe6",
  "76f7f666f6e6fe66ff77f7f76666f66666e67676ef66f6e7e6f7e6ffffff6e66e66666f6ff77f7g25/676e",
  "6ffffff7666e6eeffee666776fe677666f77766677666677666677666e776e66777g12/66f776f777fffff",
  "ffff6f77g13/7667767777f77f677766f776"]

/-- Packed bitset 2 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask2 : Nat := sunMask% [
  "g129/66ff7f66g13/77f77g25/67f66fff7g10/efeeeg25/777g15/efffff7ff6ffffffff6ffeeff7f7fff",
  "ffeeg19/77ffeff7g13/6fffffefff7g44/7ffffff7fffffff7g11/7f77g42/7f7f77ffffff7fffffff7g1",
  "8/67ff7f677g15/7ffeefffee6f776g12/e7f77efff7f7fffffff6f676fffffffff77g12/7f7f7g16/efef",
  "fffeffffffff7e66e6ffffffeefefeg12/7f77g23/eeefffffff777g42/eg26/eeg17/efeg44/eeg16/eef",
  "fffffff7ffffffff6ff7f77g22/e7g11/7ff7fffffffeffffffeffff77f77g50/efffffffffeffffeeg40/",
  "eefeg42/77ffffff7g12/7ff7f7ffffffff77ffffffff7fff7g31/7ff7ffffffff7ff7ff7f77g21/7f77ff",
  "ffffff7g20/7fffffffff777g10/7fffffffff7f7g23/7fff777g15/efffffffeg12/eg10/efffeffeg40/",
  "eg21/efeg138/7g43/7ff7f77ff777g15/7f7ffffff7ff777ffffff7ffff77ff7g375/efeeg18/effffffe",
  "effefeeg10/eeffffeffeeeg13/effeefffeg24/eg33/6ff6fffff7fffffeff6g11/7fffffeffeg20/efff",
  "fffff7ffffffff7ff7ff6g18/66ffff667g10/e6ffff7ffffeeffff76g17/66fffff7g21/777fffffffff7",
  "ffffffeg20/7g29/77777g12/77f77ffff7fffffffff7f777ffffff77ff7g50/6fff6f7ff7g36/7fffffff",
  "6ff66fffffff7ff7fffffff7ffff776g19/77g13/7fefeff7777fffeeeff7e76g21/77fffffffff7fe6fef",
  "ffef77777g13/7766eg14/eg17/eeeeeg24/effeeeg27/eg176/77fff67f7fffeffffff77ff7ffffff6f7f",
  "f7effffeg13/7fff6ffffff7f7g34/ef7effff7f7fffffff667eef77fffffeffef66fe6ffffffff77g30/e",
  "ff77ff7g13/eefeg17/eg17/eeffffffefffefefffeeffffffefffeeeffffeg17/eg44/effffff7fffffff",
  "f7f67ef7ff7g12/efffffff7f67efffefffff77g58/e77ff7f7f7fffffff667f6ff7ff7feeffef677f7g17",
  "/eg13/6f77g21/77g14/"]

/-- Packed bitset 3 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask3 : Nat := sunMask% [
  "g129/66ffff66g14/7f77g28/eefff7g64/7ff6ffffffff7ffffff7f7g33/7g19/eg63/7g13/77g54/7g30",
  "/7f7g27/6g17/7fffffff7fffffffff7f7g46/efeg15/6ff7g24/7g108/eg222/eg15/eg110/7g20/7g47/",
  "7ff7g27/7f77ffffffff7g20/7g10/77g10/7fffffffff7f7g23/7g264/7g43/7ff7f77ff777g15/7f7g18",
  "/7ffff7g415/eg20/eg81/eg103/7ffff77g17/7g30/7g39/7g159/6fffff7ff7g44/7g22/7g144/eg46/e",
  "ffeeg28/eg181/7ff7g14/7ffffff7g28/7g45/7fffff7fffffffff667g15/6fff7fffffffff7g30/eg41/",
  "eg124/7g10/67g18/efffffff7fffefffefffff77g58/ef7g15/6g93/"]

/-- Packed bitset 4 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask4 : Nat := sunMask% [
  "g129/66ffff66g51/7g12/eeg28/7g21/7ff6ffffffff7ffffff7f7fffffeg41/6fffffeg48/7g14/7g14/",
  "7g54/7fffffff7g22/7fff7g19/efffff6fff7g13/7fffffffff7fffffff6fef7g23/7f7g36/7ff7g134/e",
  "g82/eeffffffff7ffffffff6ff7f77g22/eg23/effffffeg59/eg15/eg41/eg44/7g23/7g10/7g60/7ffff",
  "f7g21/7f77ffffffff7g20/7g10/77g10/7g11/7g765/effeg26/effeffeg11/effffffffeg47/eg33/eg1",
  "7/eg17/eg47/6g18/7fffff77g17/7g11/7g17/7g40/7g57/77f77g12/7ff77ffff7g75/6fffff7ff7g44/",
  "6ff6g19/7fffff7eg42/77fffffeffffeg23/7g12/effeg23/7f66g33/eeeg26/effeeg210/7ff7g10/77f",
  "f7g11/7g23/7g45/7fffff7f7fffffff667g10/effff66ff7fffffffff7g30/eg20/effeg17/eg25/efffe",
  "fefffeg13/eg74/7g10/77fffff7g20/7g14/7g58/ef7ff7f7fffffffff667ffff7ffffefffff67g34/7f7",
  "7g22/7g14/"]

/-- Packed bitset 5 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask5 : Nat := sunMask% [
  "g265/7fffeff7f7fffffeg41/6fffffeg55/7fffffff7g14/7g85/7fff7g19/efffefffff6g13/7fffefff",
  "ff7g35/7g36/7f7ff7g24/7ff7g126/eg62/eeg17/6ffff77g22/e7g22/effffffeg59/eg14/eg41/eg172",
  "/7g52/7g11/7g45/efffffffeg23/efffeffeg682/eeg18/eg10/eg42/eg62/effefffff7fffffeg14/7ff",
  "fffeffeg64/7ffff77g17/7g11/7g17/7g40/7g27/7g29/7ff77g12/7ff77ffff7g75/efff7ffff7g44/ef",
  "f66g18/7g49/77fffffeeff7ff6g21/77fffffffff7ff7fefffeg38/eg17/eeefeg24/effeeeg204/7ffff",
  "6ff7fffeg10/7ffffff7f7ff7fffffeg17/6g46/effffff7fffffff66ffef77fffffeffef6ffe6ffffffff",
  "7g31/eg41/eg25/efffeg13/efffeeg23/eg44/effffff7ffffffff7f77ff7ff7g12/efffffff7f67efffe",
  "fffff77g58/ef7g14/667f6ff7ff7fefffef6fff7g17/eg13/7f77g22/7g14/"]

/-- Packed bitset 6 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask6 : Nat := sunMask% [
  "g130/7ff7f777f77777g37/7f77fff7ff7g33/7f7g13/effeefeg11/7ff77feff66fffffffeffeg15/7ff7",
  "f77ff6ff7ff7g10/6ffeffefff7ff7feffeg19/7ffff7ffffff6fffff7f7f776fee6e7f7g13/77g16/7g17",
  "/66fffeefffffffeffeee7g20/eeefffeef76f677g12/7ff77ffefeeefff7f6g12/77f766fff7f7g13/efe",
  "ff77fffffeffee7ffff7g30/77f7f77f7ff7ffffff77f7fffff7f7fffffffff7g11/7f7g18/7777f7fffff",
  "f7ff7f7g16/eg31/efffeeeffffeg16/eg19/eeffefffffffeeffeeg25/eef7f6ef6f77f777f7f66f77777",
  "7feffeg14/ee6g26/7eeeefff777f7eefefffffff7g14/effeg14/7777ffeffeg11/6ffff7g21/77f7ffff",
  "fffff776ffffffff7777ffeffffff7f7g12/777f7fffffff77ff7ff77f7fffffff77g11/7g14/7f7f7f7g2",
  "5/77g10/7g21/7g11/7fff77ffffff77fffffffff7f7g29/7fffffffff777g21/7f7g12/6ff7fffeff7f66",
  "f6fff7ff7feeff6f77f77f66f6ffe7f76g13/7ff7fffff7g12/6feefefffffffffeffeg27/ee6f66f6f777",
  "ff777ff77777f7776ee6e6f7f76fffffffeee666f7e66g16/7f6feeeeff7f777g265/eeefffeef6f66fe7f",
  "fffffffef667777777e7e6e7efffeg13/776667ff77g11/767eeg11/efeeffff7f7g12/7e766ffeff7f76f",
  "6ffffffff7e766f7f7f7f76f6eff7f7g22/77g12/6ffffffff7777g25/efffeefffeeg13/effffeg10/eee",
  "g40/efffeffffffffeffeeg19/776ff6ffffff77ffff777ff7ff6ff677fff777fff6g14/7g29/efff7f7ff",
  "7fffffeg21/6effffe6f7ff67fffffff7fff6fffff7f7ffeeffff76g17/eg28/77ffffeef7g29/77f7g20/",
  "77f7f7f7f777g12/77f77ffff7f7fffffffff777ffffff77ff7g26/effeg16/777fef7f6f7f77ffff7f7g4",
  "0/66fffffff7f777feffeefff7f7g12/7f677fffff7f6ff77f77f77f6fe7ff77777f77f7efe7ff6g21/77g",
  "12/6fefffefffffffefefeg20/eeeeefeffefeeg10/eeeeeeg24/eefeeeg22/eefefeffffffffeefeeeg14",
  "0/eff6ffffffeffff7ff7ff76ffff6ff7fff6feff7fffff6ffffffff7ff7fffffeff7g14/6ffffff7f7fff",
  "efeffe7ffff7g13/7f7fefeefeffffff7f77ff7fe67fef77ffff7efe6f7ffe6ffffffff77g11/7f7ffffff",
  "fff7fffeefeff77ff7ffefeeg18/66f7e6feffef77f7f7ffffff6effe6ffffff6ff7e6g12/eeffe6g11/7f",
  "ffffffff7f6g12/eeffeg19/eefffffeeffff7f7ffff77ffee67efff77fff7ffffefffefffffffee67eff7",
  "6fffff77g50/66677fffef7fffffff7f7ff7eeeffe7f77f7f6f7f6f7fff7g12/77f776g15/77g14/eeffe7",
  "ff7f7g12/"]

/-- Packed bitset 7 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask7 : Nat := sunMask% [
  "g268/eg11/eg20/77g25/efff7g59/7g100/7fef7g16/7ffefffeg19/7fff6fffff7g35/7g36/7g32/7g32",
  "/7777g68/eg21/eg62/eeffffff7ffffffff7ff6ff7777ffeffeg14/ee6g28/eeffff777g67/eg214/7g11",
  "0/efffffffefffffffffeffeg10/effffffeg81/ee7ffff6f7ffffff7ff7ff7ff777eeeeeef7f76fffffff",
  "eeeeeeg26/efeff7f77g273/ef6ffffe7g10/6ef7f7777efeeefefffeg13/7f7777ff77g35/7f7g22/7ff7",
  "g13/7ffffff7g56/7f77g34/eg30/eg114/7fffffeg14/7g29/effffffff7g33/e6ffff67g11/efffff7ff",
  "ffeeffff76g46/77g170/ef7fffff7g59/7g11/7g45/7777fffffeff7ff6g22/7g14/efffeg38/eg17/efe",
  "eg25/effeeg26/eg178/7fffffff7fffefeg17/7ff7fffffeg24/7f7fffffffff7ffff7g29/7fffffffeff",
  "fff77fffffefeef7ffefffffffff7g14/7g13/eefeff77ff7g31/effeff7fff7ffffff7fffefffffffefff",
  "eeg12/eeffe6g11/7g55/eeffff7f7g17/7ffffffffefffefffffffef67eff76fffff77g58/ef7g14/efff",
  "fff77f7fefffef7g21/eg39/7f7g12/"]

/-- Packed bitset 8 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask8 : Nat := sunMask% [
  "eeefefeeeeefffeeeefffffffeeeeeeeeeeffeeeefeeeeeefffffffeeeefeffeeeg12/efeeeeeeffeeeeee",
  "eeeeeeeefffffffeeeefffffff66666ef6e66fff666e77777g13/66f66e66666efeeffe66f66g14/666efe",
  "66e6eeeefee666e6eeeeefef7f77ff7777ffffffffeeeeeeeeeffffeeeeeefeeefeefeeefeeefeeefeffff",
  "ffffeefefeffeeeefeeefffffffeeefefeeeeeeeeffefeeeeeeeeefeeg18/766ee6fffffff76eee7f6ee67",
  "66ee6766eff777fffff7fe6feefeeg18/766efff66ee6feefee766ee6feeeee77fff7fe6eefffffff67f66",
  "667e76ff7e6f6fffffff6efe666e76f66f6666fe766feefeeffffff67e766ffffff67f6efffffffeeeffe7",
  "6f667feeeee77f777f6e77fffffff7f777777f77ff7777f777777777ff77f7777g18/777777g19/7f777ff",
  "ffff777777ffffff77f777g12/66666666e66fff66f666f7667766e6666f6f77777f676666feefeeffffff",
  "effeeeffffff6666efffffffeeefeee66676eeeeeeffffffff777fffffff666f6f66e66fff666f66666f76",
  "66ef66666f67f66ffffffffeefef66666f67666ffffffff666efeefeefeeefff66666feefeef77f77ff66e",
  "6fffffffef667e6fefffff6676efeffe7f66f6ff66776f66766f6677ffffff7ff67g13/6f6fffff6676eff",
  "ffe6f667fefeefe7ff777ff667ffffffff666fff6f6fff76ff6f666f7f666f6f667f7f666f6f666f7feeff",
  "ef66ff6f7e6f6fffffff6e6fffffffffeeffef6f6f6feeffef7f7fffff6ffffffff666776fffffff7676f7",
  "77777766fe66667676667ef6667e6feefee7f6766676f6effffff6667efe6676eeeeffe66f766eeefeef7f",
  "f77f667g14/e6f66ff7fe66e6f66ef6f6e7e6f66fe6f676e6f666feffeeeff666effefeffffffe6f6eff6f",
  "676eefffeffffffeefeeefffffff6f66fffffffe6e66666e66ff7e6f666f6667fe6fe7ee6676ee666f6e66",
  "6feefee66e666g12/6ff6efe6e666eeefef66f66fffffff77f77ff6e66fffffffffeeefffffffffeefefee",
  "eeeffeeeefeeeeffffffffeeeeefeefeffefeeeffeeeefffffffeefefffeeeefeefeefefeeefeeefefffff",
  "ffeeeefffffffefeeefefeeefffeeffffefefffeeefefeeefefeeefeffeefffffffefeeefefeeefffffffe",
  "feeefefeeefefefffffffffefeeefffffffffeeefffffffeeeefe66ef6ff76666ff766676f6e6666667e66",
  "666eeeeeeffffff666666676666fffffff777ffefeeeeffffff6f6fe6eeeeee77f777ff6f6fffffff66f66",
  "766ff6ff7fef767ffe776f6ef66ff6766f66766f6f7feffefeffeeg13/76f6eff6f66fffffff66f6e7eeff",
  "ef77ff77f6f6g11/eeefefeefffeffefeeeefffeefffeeeeffffffffeeefefeefefffffffffeeeefffffff",
  "eeeeffeefeefeefeefefeeeg13/eeeefffffff7e66f67fe6ffff66f66e66f7fe67f66e6ff76ef6f66e66ff",
  "fefffe6e66ff6f6efeffffff7f77ffee66f6eeeffe6e66f6efeefefffffffe66ffffffff7f66666ff66ff7",
  "666666e666766ee6676e6767666e6f6667g12/67666effffff6666efe6666eeeefee766666eeeeee7ff777",
  "f66e6fffffff66676776ef6ff7676fe66767feefeffeefef666767667767feefefeeefef777777ffffff66",
  "67efe66767eeefef666767fffffff7ff7ff6676fffffff6eee666ef6efffe6666ee6667ee6e76ee6676ef6",
  "666ff667feefee7fff776fe666ffffff6ee7efeee666ffffff6ee666eeeeee7ff77ffee66fffffff6f66e6",
  "eeeeefffffff6666e6ffffffeeeeef76f6e6f666e7feefeef77ff76776e6ffffff66e6efe66eefeeefee77",
  "77f7eeeeeefffffff666ffffffffeeefeeeeffefffefeefeeeeffeeeeeeeeeefeeefeffffffffeefefeefe",
  "eg13/eeeeefeeeeeeeeffefffffffeefefffffffffeeeeg13/6fe66fff766f67676f7676ef66667f66f67f",
  "66667ffeefeff666g14/7777ffe766ffeeffef66666ffeeeeg19/ee6f66eeff6fffefeeee6fe6ff6fe6ee6",
  "f67ee6f6fee6fe6ffffffee6f66efefeeffffffee6fefef6fe6eeefeeee6f66efefeeffff77g12/666ee66",
  "6eeeff76ee6666ee676eee6766ee7666fe6666ee6feffee666eeg13/666eefefeef7eeefeee76ee6g13/6f",
  "eefffffff666f66eeefeff7ff6666676f7667ef66e77fe6f76e666766ffefee666f66676766ffffff7777f",
  "fe66776fffffff6676eg24/6667e666e7eff767e66667e67667e66e67e7e667e66767f6feeffe6f67ef676",
  "7e6ffffffe66feff667f6ffffff66f7e6g13/667efffffffe667e6f6e7eff767e6e667e6f667f6e667f7e6",
  "f7f6f677e6feefeeffffffffefeeffffffe667efe667e6eeefeef667e6feefeef7f7f7f667efffffff"]

/-- Packed bitset 9 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask9 : Nat := sunMask% [
  "eeefefeeeeefffeeeefffffffeeeeeeeeeeffeeeefeeeeeefffffffeeeefeffeeeg12/efeeeeeeffeeeeee",
  "eeeeeeeefffffffeeeefffffff66666ef6e66ff7666e77777g13/66f66e66666efeeffe66f66g14/666efe",
  "6666eeeefee66666eeeeefef7f77ff7777fffffffeeeeeeeeeeffffeeeeeefeeefeefeeefeeefeeefeffff",
  "ffffeefefeffeeeefeeefffffffeeefefeeeeeeeeffefeeeeeeeeefeeg18/766ee6fffffff76ee67f6ee67",
  "66ee6766eff777fff7f7fe6feefeeg18/766efff66ee6feefee766ee6feeeee77fff7f66eefffffff66f66",
  "666e76ff7e6f6fffffff6efe666e76f66f6666fe766feefeeffffff67e766ffffff67f6efffffffeeeffe6",
  "6f667feeeee77f777f6e77fffffff7f777777f77ff777777777777777f77f7777g18/777777g19/77777ff",
  "ffff777777ffffff77f777g12/66666666e66fff66f666f7667666e6666f6f77777f666666feefeeffffff",
  "effeeeffffff6666efffffffeeefee666676eeeeeeffffffff777fffffff666f6f66e66fff666f66666f76",
  "66ef66666f66f66ffffffffeefef66666f67666fffffff6666efeefeefeeefff66666feefeef77f77ff666",
  "6fffffff6f66766fefffff6676efeffe7f66f6ff66776f66766f6677ffffff6ff67g13/6f6fffff6676eff",
  "ffe6f667fefeefe7ff777ff667ffffffff666fff6f6fff76ff6f666f7f666f6f667f7f666f6f666f7feeff",
  "ef66ff6f766f6fffffff666fffffffffeeffef6f6f6feeffef7f7fffff6ffffffff666776fffffff7676f7",
  "77777766fe666676766676f666766feefee6f6766676f66ffffff6667efe66766eeeffe66f766eeefeef7f",
  "f77f667g14/e6f66ff7f666e6f666f6f6e7e6f66fe6f676e6f666feffeeeff666effefeffffffe6f6efe6f",
  "676eefffeffffffeefeeefffffff6f66fffffff66e66666e66ff7e6f666f6667fe6f666e66766e666f6e66",
  "6feefee66e666g12/6ff6efe6e666eeefef66f66fffffff77f77ff6e66fffffffffeeefffffffffeefefee",
  "eeefeeeeefeeeeffffffffeeeeefeefeffefeeeffeeeefffffffeefefffeeeefeefeefefeeefeeefefffff",
  "ffeeeefffffffefeeefefeeefffeeffefefefffeeefefeeefefeeefeffeefffffffefeeefefeeefffffffe",
  "feeefefeeefefefffffffffefeeefffffffffeeefffffffeeeefe66ef6ff76666ff76667676e6666667666",
  "666eeeeeeffffff666666676666ffffff7777ffefeeeeffffff6f6f66eeeeee77f777ff6f6fffffff66f66",
  "766ff6ff7f6f766ff6776f6e766ff6766f66766f6f7feffefeffeeg13/66f6eff6f66fffffff66f667eeff",
  "ef77f777f6f6fffffffffefeeefefeefffeffefeeeefffeefffeeeeffffffffeeefefeefefffffffffeeee",
  "fffffffeeeeffeefeefeefeefefeeeg13/eeeefffffff6e66f66fe6ffff66f66e66f77e67f66e6ff76ef6f",
  "66e66fffefffe6e66ff6f66f6ffffff7f77ffee66f6eeeffe6e66f6efeefefffffffe66ffffffff6f66666",
  "ff66ff766666666667666e66666676666666f6667g12/676666ffffff6666efe66666eeefee666666eeeee",
  "e77f777f6666fffffff66676766ef6ff7676f666767feefefeeefef666767667767feefefeeefef777777f",
  "fffff6667efe66767eeefef666767fffffff7f77ff6676fffffff6ee6666ef66fffe6666ee6667ee6e76ee",
  "6676ef6666ff667feefee7fff776fe666ffffff6ee7efeee666ffffff6ee666eeeeee7ff77ffee66ffffff",
  "f6f66e6eeeeefffffff6666e6ffffffeeeeef66f6e6f666e7feefee777ff76776e6ffffff6666efe666efe",
  "eefee7777f7eeeeeefffffff666ffffffffeeefeeeeffefffefeefeeeeffeeeeeeeeeefeeefeffffffffee",
  "fefeefeeg13/eeeeefeeeeeeeeffefffffffeefefffffffffeeeeg13/6fe66ff7766f66676f7676ef66667",
  "f66f67f66667ffeefeff666g14/7777ffe766ffeeffef66666ffeeeeg19/ee6f66eeff6fffefeeee6f66ff",
  "6fe6ee6f67ee6f6fee6f66ffffffee6f66efefeeffffffee6fefef6f66eeefeeee6f66efefeeffff77g12/",
  "666ee666eeeff76ee6666ee6766ee6666ee7666fe6666ee6feffee666eeg13/666eefef6ef7eeefee676ee",
  "6g13/6feefffffff666f66eeefeff7ff6666676f7667ef66677766f766666766ffefee666766676766ffff",
  "ff7777ffe66776fffffff66766g24/6667e666e7eff767e66667e67667e66667e76667e66667f6feeffe6f",
  "67ef6767e6ffffff666feff667f6ffffff6677e6g13/667efffffffe667e6e6e7eff767e6e667e6f667f6e",
  "667f7e6f7f6e677e6feefeeffffffefefeeffffffe667efe667e6eeefeef667e6eeefeef7f7f7f667effff",
  "fff"]

/-- Packed bitset 10 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask10 : Nat := sunMask% [
  "g121/eeeeefeeeeffffeg34/effefefeeg27/efeg32/efefeeefeffffffffeefefefeg10/eeg16/effefef",
  "ffeg20/eg11/eeg24/eeeeg14/7ff7fffeffff6g11/7ff7ffefeeg32/efeffffff7ffeeeeffffffff6eeff",
  "fffffeffeee67ef6ff7fef7g12/7fff7feefeeeefef66g12/77fff6g20/efff77ff7ffeefee77ff77ffeg3",
  "0/7ff7f7fff7f77g23/7g32/7777ffffffff77f7g14/eeefeg21/efefeeffefffffffefeffeffefeg11/eg",
  "19/efefefffffffeeefeeg24/e6ee6ffff77fff777fff6feff7777feffeefffffffffefefee66eg25/efef",
  "fff777ffeefffff7ff7g13/efeefe6g11/efefffffeeffffffffeffffe6f7677fffffffffeg26/efffff7f",
  "777g10/77fff66fffffffffeeefffffffff7fffff777fffffffff7f7fffffffff766ffffeffefe6ffeffef",
  "feg25/7f7ffffeffef7f7fffff6g23/77f7f77ff7fffffff77ffffffff7f7g45/7ff77g11/7fff7g15/e6f",
  "f6ff7feffe7f66efeffefe6f76feffefee7f66effffeeg43/efeeefffffffff6g14/66fe7ff7f6f7f7ff77",
  "7ff7ff7ee767eeeeeef7e66fffffeeeee666g26/efeff7f77fffffff77ffffffe6eg247/eeeeff66ef6fff",
  "f677fffffffef6ef676767eeeeefefeeeffffffffef667776667g31/eeeeff7f777ff6feffffffffefeff6",
  "6ff6ff7feff6fffef7ef6ef66ff6feefeef77f6ffffffefefffeg32/7f7ffffffff77ff7ffff6g12/eefff",
  "eg11/eg10/efefffffffffeeffffeg35/efeg21/eeefffffffffeffe7feg11/6ff7ff6fff6feff7fffffe6",
  "f6ffffffffeff7fffffeffeg18/efefff7f7ff7effffeffffffff6g135/77fffff7f7fff77777g18/77777",
  "7g12/77777g25/77777ffffffff7ff7fff77ffffffffeefeef6ffeeffffeffeffee67ef6ffeef7efeefeee",
  "6fffe7ffffeeg36/7ff7f7ffffff7ff7fffff6g10/eeeg14/7f7g10/efeffefeeff76feg39/efeff777fff",
  "eeeefffffffff66g14/eeffeg14/eeeefeeefeg15/efefeefeeg37/eefeg10/eeeg13/effe6ffff67ffff7",
  "6ffff6efeff77ffffeffeff6g11/7g26/effffffff77ffffeeg19/eeeffeeeg10/ee6ff6ffffffee6fffee",
  "efffff6ff6g17/eg26/7fffefeffefffff7g12/efeffefffffffffef766fee6feeffff66fefefefee777ff",
  "7ffffffee6eeg25/efefeff77ff7g15/eeg11/eefeffeff7fff777ffff7ff7fffeffffffffee77f7e6ffff",
  "eefefff677f7e6g60/eeefeff7f7ff6667efffffff6f67efffffff6767ffffefffffffff7767g26/77f7g1",
  "6/6feffffffffeeffeffeffff7f7f7fe7feffe67fffe67f7fefffef77fe6ffefeg11/eeg26/77f7feeffef",
  "7f7f7ffffefffffff"]

/-- Packed bitset 11 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask11 : Nat := sunMask% [
  "g392/7g97/eff7fff7g12/7fff7feeffeeefff6g13/77fff6g31/effeef7fff7g36/7g32/7g104/eg21/eg",
  "31/eeffeeg25/eef7g20/77ffffffeg10/effffe6g29/eg74/eg111/7g11/7fffffffffefffeg41/efff7g",
  "30/7g16/7g93/efffffffeg23/effffffeg50/efeeg28/e7ffff6f7ffffff7ff7ff7ff777efeeeefff76ff",
  "fffeeefeeeeg26/efeg279/ef6ffffe77fffffffef6ef777777efeeefefffeg13/777777g31/efeeffff7f",
  "7g22/7ff7g13/7ffffff7ffffffff7f7g83/eg140/7ffff7fffffeeg13/7fffffeffeg18/efefffffffffe",
  "ffffeg151/7g29/7f77g13/7ff77g38/7g41/ef6fffff7fffefeeeg10/eg49/7ff7g54/eff7ffeg41/eg11",
  "/eg148/e6ffff67g10/6effff77ffffefffff7g53/eeg51/7fffffeg26/eg32/effffffff7g27/ef7fffff",
  "ffefffff77fffffefeef7g12/7g29/efeg38/effeff7fff7ffffff7ff7g12/eg11/eefefff67ff7e6g61/e",
  "effff7f7g14/7f77ffffffffeff7ffffefffffffff7767g64/eg16/ef7ffff77f7fefffef7ffffffeg14/e",
  "g31/eeffef7f7f7g12/"]

/-- Packed bitset 12 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask12 : Nat := sunMask% [
  "g127/ef66ffff66g19/eefeeg12/e6ef66g20/effeeg25/7777g15/effffffeeg11/eeffffffefefeg19/e",
  "ffeg14/efffeeefffefffffffefffeg43/7fffff7f7g14/7g54/7ffff7ff7g17/effff7fff7g19/efffeff",
  "eff6ffeffefffffff7fffeg31/eeefefffff7f7g19/7g15/7fff7g27/7f7g19/7fff7g46/7ffff7f7g12/7",
  "77f7fffffffe76766g12/efffeeg31/effeeffffffff777g14/eee6ffffe6fffffff766eef777fffffffef",
  "ffffffffefef7e7eeg20/effefffeg12/eeffffffff66e6g15/eg17/eefeg11/eeg40/eeg11/efeefeg25/",
  "ef6fff7g18/77fffffefef677fffffffefe7ffeg41/efff7fffff6g21/7f77fffffff77ffff77f7g10/7ff",
  "fffffff7f777f77g19/7g24/7ff777g383/eg38/efeeefefefeg13/efffefefefffffffffefeeeffffffff",
  "fefeg137/7ff7g11/7f7ffffff7g10/7g33/7ff7g23/7g20/efeeg16/eg15/effffffffeg10/eeeg13/eff",
  "eeffffeg20/effeg32/eeffe7fffffeffffeee6fffffffff7f7fff6feffeg30/effffefffffffe6g142/7g",
  "29/77777g12/7f777g41/7g28/eeffffffffef6e7fff777fefeeeeff7f7ffffeeg24/eef766g12/eefeee7",
  "ff7fffef67g44/efefff66fffffeg27/e6ffffefeg10/efefffffffff666g15/eg17/eeeeeg22/efeefeeg",
  "37/eefefffffffffeeeeg15/e66ffff66g10/6effff77ffffeffff67ffffefffff66g23/7ffffffeffffff",
  "fffeeeg48/6ff7fffffefffff6ff6ffffffff7ff7fffffeg17/6ffeffeffffffffeffffffff7g19/eefeff",
  "ffee7fffffff6efeef77ff7ffeffef66fe6ffffffff7g31/eeg19/6feeg17/effffff7fffffffff7ffffff",
  "ffefffefeff7e6ffffeefffff7eff7e6g69/7ffffffff7f77ff7ff7g10/77ffffffff7f7fff7f77g46/7g1",
  "7/efeff7f7effffffff667f6ff7ff7fefffef677e6g16/eeg13/7f7f7g13/eeffefff7g14/"]

/-- Packed bitset 13 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask13 : Nat := sunMask% [
  "g392/7g14/7g62/7g22/7fff7g19/efffefffff6g13/7fffeg41/7f7g67/7g104/efeffeg12/efffeg62/e",
  "eg17/6ffff77g17/effffe7g29/eg59/eg14/eeg110/7fffffefefe7g60/7fffff6g23/77g16/7g10/7g65",
  "/7g619/7ff7g11/7f7ffffff7g94/eg42/eg59/eg33/efff7g10/eef6g11/7fffefeffeg44/6g142/7g29/",
  "77f77g12/7f777g80/ef6fffff77fffffeeg10/eeg48/7ff7fffefeg47/efff7eg39/eg24/766g15/eg17/",
  "eeeg24/efeffeeg70/eeffffeg11/eg11/eg17/eg30/eg63/7fffffefffff7ff7ffffffff7ff7fffffeg69",
  "/ef7fffffff6effff77fffffeffef66fe6ffffffff7g31/eg20/efeeg17/effffff7fffffffff7ffffffff",
  "efffefefffeeffffeefffff7eff7e6g69/7g14/7ff7g26/7f77g46/7g17/effffff7fffffffff667ffff7f",
  "f7fefffef67ff6g17/eg39/7g14/"]

/-- Packed bitset 14 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask14 : Nat := sunMask% [
  "g129/66ffff66g36/eg28/eg28/77g23/eg12/eg10/eg41/efffffeg55/7g22/7g54/7g25/effff7fff7g1",
  "9/efffeffeff6g13/7g45/7f7g39/7g134/effeg79/eeg16/6effff7g18/effffeg23/effffffeg22/6ef7",
  "g15/eg17/eg14/eg41/eeg42/ef6g23/7fffffefefeg61/7fffff6g21/7f7fffffffff7fffff7f7g23/7ff",
  "f7g19/7g765/efeeg16/eg15/effffffffeg10/eeg47/eg32/eeffeg11/effeg17/eg47/eg172/7ff77g12",
  "/7ff77g84/7ffff7fffffeeg11/eg24/efff66g18/7fffffffff7g44/efefff6g34/e7ffffeg24/6f6g33/",
  "eeefeg22/efeffeeg70/eefffffeg10/eg11/eg17/eg30/eg60/7g17/7g11/7g23/6g43/effeffffef7fff",
  "ffff6fffef7fffffffffef6ffe6g40/eg20/efeeg17/eg29/efffffeeffffefffffffeg74/7ffffffff7ff",
  "7ff7ff7g20/7g73/efefffffeffffffff6eff6fffff7fffffff6ffe6g16/eg14/7f7g23/7g14/"]

/-- Packed bitset 15 in the quad geo6r00pos y certificate. -/
noncomputable def certificateQuadGeo6R00PosYMask15 : Nat := sunMask% [
  "g129/66ffff66g20/efeeg12/efff77g101/eg19/eg23/efffeg55/7g22/7g217/7g109/7f7g26/eff6g12",
  "/eg66/effeg14/6g26/effeg53/effeg33/eeg13/eg42/eg42/ef6g29/efefefffffffffeg51/7g39/7g31",
  "/7g437/eg38/efeeefefefeg19/efeg23/efeg254/efeeg16/eg15/effffffffeg10/eeg23/eg20/effeg3",
  "3/eg14/effeg15/eg49/eg142/7g46/7ff77g41/7g170/efefff6g40/eg24/eg139/eeffffeg23/eg16/eg",
  "31/eg78/7g87/ef7g29/6g82/eg16/7g18/e6ffffeefffff7eff7g71/7g114/efffffeffffffff6eg16/6f",
  "fe6g16/eg40/7g14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3600/"])
private noncomputable def m2 : Nat := certificateQuadGeo6R00PosYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo6R00PosYMask1
private noncomputable def m3 : Nat := (sunMask% ["g3600/"])
private noncomputable def m4 : Nat := (sunMask% ["g3600/"])
private noncomputable def m5 : Nat := certificateQuadGeo6R00PosYMask2
private noncomputable def m6 : Nat := (sunMask% ["g3600/"])
private noncomputable def m7 : Nat := certificateQuadGeo6R00PosYMask3
private noncomputable def m8 : Nat := certificateQuadGeo6R00PosYMask4
private noncomputable def m9 : Nat := certificateQuadGeo6R00PosYMask5
private noncomputable def m10 : Nat := certificateQuadGeo6R00PosYMask6
private noncomputable def m11 : Nat := (sunMask% ["g3600/"])
private noncomputable def m12 : Nat := (sunMask% ["g3600/"])
private noncomputable def m13 : Nat := certificateQuadGeo6R00PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3600/"])
private noncomputable def m15 : Nat := certificateQuadGeo6R00PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo6R00PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo6R00PosYMask10
private noncomputable def m17 : Nat := (sunMask% ["g3600/"])
private noncomputable def m18 : Nat := certificateQuadGeo6R00PosYMask11
private noncomputable def m19 : Nat := (sunMask% ["g3600/"])
private noncomputable def m20 : Nat := (sunMask% ["g3600/"])
private noncomputable def m21 : Nat := certificateQuadGeo6R00PosYMask12
private noncomputable def m22 : Nat := certificateQuadGeo6R00PosYMask13
private noncomputable def m23 : Nat := certificateQuadGeo6R00PosYMask14
private noncomputable def m24 : Nat := certificateQuadGeo6R00PosYMask15
private noncomputable def m25 : Nat := (sunMask% ["g3600/"])
private noncomputable def m26 : Nat := (sunMask% ["g3600/"])
private noncomputable def m27 : Nat := (sunMask% ["g3600/"])
private noncomputable def m28 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9062]
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 20 30 m1 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [37170, 88355, 50673, 29839, 49494, 102, 50691, 48149, 50814, 99555, 259, 104105, 82092, 9324,
    27920, 75853, 104116, 22492, 50897, 29916, 9406, 34893, 104137, 104152, 48268, 27955, 104166,
    88389, 52775, 104182, 104196, 88400, 50893, 379, 48286, 338, 37201, 27557, 104214, 50865,
    104238, 64471, 104250, 10662, 50975, 76274, 91721, 91828, 104262, 98494, 104276, 104295,
    104312, 9445, 50232, 104330, 104342, 104362, 48333, 41265, 789, 11002, 50401, 50317, 23619,
    49561, 50922, 104381, 10846, 35630, 725, 37284, 54023, 104385, 28422, 104408, 80405, 104427,
    50950, 51023, 86842, 55773, 11110, 104444, 49583, 35601, 99630, 104460, 86864, 30173, 104474,
    51288, 51116, 104488, 51155, 88942, 104499, 77194, 104516, 104536, 104545, 104562, 49612,
    104591, 104604, 104623, 104629, 104654, 104666, 104682, 28553, 57906, 104698, 104708, 104730,
    104745, 48717, 104752, 100804, 28720, 104780, 51298, 101410, 34858, 37936, 104799, 3256,
    104811, 104827, 92636, 101473, 104841, 48665, 48703, 104851, 42267, 51486, 101606, 99661,
    104865, 104881, 104908, 104915, 1582, 50933, 104941, 28134, 104945, 101097, 104960, 91769,
    48451, 49655, 51724, 104984, 104996, 105021, 99738, 51866, 25318, 105026, 105054, 105059,
    53400, 105072, 105102, 2204, 100282, 3320, 50350, 42319, 37600, 23372, 105112, 105133, 105151,
    15264, 13220, 105165, 105182, 105194, 105208, 25608, 105223, 105239, 105254, 105273, 105294,
    105307, 66810, 105327, 105342, 101286, 105348, 105360, 105391, 105398, 105410, 105432, 36050,
    105444, 87268, 36369, 101788, 105459, 105475, 43552, 105495, 2956, 105512, 105532, 39543,
    12689, 13626, 42715, 105542, 51577, 105560, 105574, 105598, 105615, 52070, 105621, 34867,
    87617, 42844, 105632, 105658, 51630, 50007, 105674, 38112, 30286, 42917, 105687, 105696,
    105723, 105740, 41969, 105749, 105762, 105783, 105799, 43732, 105816, 105830, 105841, 93454,
    105858, 105886, 105899, 105913, 37371, 105921, 32286, 105947, 105962, 105973, 25473, 105987,
    14301, 106008, 106025, 99755, 12603, 106037, 35397, 13329, 101678, 106053, 2750, 51917, 42444,
    106075, 51498, 106090, 106102, 106123, 51519, 106133, 106157, 2816, 2837, 106161, 106185,
    13472, 106199, 106219, 106232, 106249, 106264, 106278, 106302, 101342, 106313, 106330, 3963,
    12672, 106345, 4704, 106352, 106383, 106395, 106408, 106417, 42735, 106440, 49738, 106449,
    106474, 106484, 106511, 106512, 106536, 106547, 106566, 52111, 67152, 38090, 42874, 106585,
    87651, 42901, 106600, 24865, 106614, 106632, 106653, 106660, 106676, 106698, 106711, 106729,
    106747, 52141, 106765, 30542, 58560, 106781, 106787, 106813, 106830, 15125, 3182, 106838,
    4810, 106859, 106871, 106882, 26004, 106905, 106923, 106941, 106954, 106970, 106985, 106994,
    107013, 107024, 107051, 107064, 107083, 15804, 107089, 107118, 94485, 107128, 107140, 107167,
    107182, 44027, 107187, 49030, 107202, 107225, 107235, 107262, 69917, 107279, 107287, 44230,
    107302, 107320, 107337, 107348, 107364, 107380, 107397, 107411, 107433, 107452, 107469, 5597,
    107486, 107490, 107507, 107525, 107544, 107567, 107575, 107592, 107608, 50485, 107622, 107638,
    107657, 99216, 107673, 107680, 107707, 107720, 107730, 107757, 107773, 5926, 5940, 6005,
    107790, 107797, 20313, 107813, 107824, 107846, 107862, 107885, 107891, 107915, 20381, 107924,
    107942, 107965, 107981, 20403, 107987, 108006, 108019, 108032, 108060, 108078, 108092, 108108,
    108116, 108141, 108156, 108160, 108181, 99467, 108206, 108223, 108231]
private theorem eq2c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [108251, 108262, 108282, 108292, 108309, 108331, 108343, 108366, 108381, 108393, 108406, 108427,
    108438, 108458, 108474, 108495, 108500, 108527, 62522, 85088, 108535, 21093, 108552, 108572,
    62562, 108590, 108604, 50534, 108615, 108632, 108640, 74572, 108658, 108686, 108690, 108704,
    108729, 108748, 108762, 88827, 108781, 108790, 108805, 108821, 108845, 37114, 108859, 108868,
    108889, 108909, 108926, 108937, 108948, 108963, 108984, 108999, 52443, 47736, 47758, 109014,
    21721, 109032, 109049, 109067, 109076, 47776, 50589, 109088, 109116, 109126, 40716, 109141,
    109162, 109177, 109189, 109204, 109225, 47922, 109239, 109263, 109271, 27340, 109295, 109303,
    29753, 109318, 109343, 49377, 109356, 109363, 109391, 109399, 98292, 109420, 109431, 109445,
    48138, 109467, 109482, 49868, 52496, 109496, 109514]
private theorem eq2c450 : m2c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9062]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 4, -1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9062]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 4, -3) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [27458, 27439, 9072, 98413, 100627, 37828, 78, 9173, 50706, 22367, 49462, 31009, 29901, 109528,
    100654, 49506, 35488, 27697, 75565, 34753, 109541, 82109, 109564, 50216, 63192, 109581,
    109591, 22743, 52559, 102374, 100748, 48233, 54981, 63423, 109606, 109631, 91892, 76812, 1431,
    109632, 82364, 29864, 1456, 22915, 34750, 9431, 883, 109655, 292, 307, 27950, 51078, 37233,
    48391, 906, 109671, 109682, 35682, 1585, 109711, 1180, 86931, 10539, 23199, 31122, 63293,
    52540, 51659, 86331, 10010, 80547, 1647, 55703, 28146, 109726, 109730, 10699, 109753, 10576,
    109763, 50334, 11222, 109789, 109801, 109822, 38016, 22618, 55789, 23853, 1447, 11077, 24340,
    109838, 109840, 42297, 50395, 77445, 109858, 109877, 1126, 1139, 23241, 86927, 109903, 48500,
    82539, 51201, 109909, 109924, 98709, 101597, 87233, 109951, 51882, 101637, 109955, 82057,
    34454, 51682, 41365, 50274, 109971, 35856, 43202, 42344, 100335, 25442, 15198, 15209, 109984,
    92970, 101256, 110015, 14333, 102705, 78283, 110027, 66707, 110035, 43309, 52580, 110063,
    2760, 110077, 110095, 110107, 13450, 110127, 110135, 67746, 110145, 15412, 57425, 110166,
    110184, 101799, 110207, 84267, 68645, 25713, 110220, 110236, 43591, 110252, 78467, 110265,
    42762, 110276, 29271, 84368, 32545, 110297, 110311, 43693, 66386, 110332, 39662, 110341,
    43039, 30302, 110365, 69140, 110377, 110395, 110402, 110425, 110444, 110462, 110469, 110482,
    100137, 110511, 110517, 110541, 110554, 110562, 110579, 110604, 110610, 90633, 110628, 49107,
    110650, 110664, 110676, 110703, 102301, 110710, 110723, 110750, 110757, 110770, 110788,
    110801, 110819, 35216, 110836, 110859, 110868, 110889, 110898, 110916, 110929, 110947, 110975,
    110988, 47719, 111002, 111009, 111027, 52700, 111051]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 4, -3) (1, 0, 1) c5 = m5
  := by decide +kernel
private noncomputable def c6 : List Nat := [9062]
private theorem eq6 : m5 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 8, -5) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [80195, 82030, 90906, 37268, 54, 9146, 29841, 22563, 40859, 50858, 50765, 27683, 22698, 9643,
    10810, 37303, 75750, 52755, 50778, 75633, 38289, 31174, 35662, 49948, 111065, 9574, 51171,
    83436, 111073, 31377, 41176, 48313, 111101, 51320, 1237, 76821, 64234, 52831, 111106, 34959,
    28298, 12426, 37466, 37262, 9521, 34790, 22836, 30176, 111132, 111147, 41254, 40487, 111167,
    51186, 51735, 11555, 30267, 111170, 101056, 15291, 111194, 111215, 43429, 41803, 41848,
    111224, 20764, 49289, 111243, 100564]
private theorem eq7 : m5 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 8, -7) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 30 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [80195, 82030, 54962, 9343, 27683, 75906, 37303, 50765, 55554, 100823, 50751, 86271, 75750,
    9574, 50858, 50778, 75633, 48313, 55034, 63771, 35579, 111073, 31653, 10641, 34790, 80313,
    83436, 31377, 31044, 98445, 38289, 27736, 64234, 64458, 111251, 43096, 111106, 76984, 28298,
    12426, 111271, 31174, 100878, 88694, 37623, 100336, 10305, 111167, 34343, 11555, 57120,
    101056, 57945, 43429, 101323, 90271, 41803, 14731, 111294, 68689, 111307, 111320, 13714,
    111339, 78553, 111358, 89027, 111375, 77728, 82479, 111224, 111388, 111399, 111416, 111426,
    50554, 111447, 111458, 111475, 99474, 111499, 100564]
private theorem eq8 : m5 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 8, -7) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [80195, 90906, 9343, 75810, 54962, 40859, 27683, 22819, 63447, 27860, 9574, 55194, 111514,
    75750, 48313, 63771, 31653, 55554, 54995, 111524, 55034, 111542, 34790, 111271, 111553,
    111568, 1237, 53038, 111595, 41176, 23315, 31044, 98445, 523, 52755, 100878, 64234, 64458,
    10618, 28298, 101056, 111606, 111626, 37262, 111639, 51120, 22910, 100336, 111167, 52831,
    34343, 51186, 65689, 92649, 57069, 102446, 76984, 57120, 57945, 111662, 111665, 36319, 13424,
    101323, 111694, 111339, 78553, 12859, 111704, 111724, 111742, 111749, 111399, 111416, 111775,
    20780, 111781, 111798, 111499, 111818, 48093]
private theorem eq9 : m5 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 8, -5) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [90906, 9072, 37828, 54855, 50706, 9173, 31009, 109528, 29901, 54962, 49506, 9343, 75565, 22819,
    40859, 100688, 63192, 109599, 109564, 109581, 111837, 54981, 111845, 111860, 31044, 111879,
    111897, 55194, 292, 102396, 52765, 63423, 523, 10618, 55335, 111918, 52540, 37233, 1431,
    111927, 64458, 111941, 111639, 111961, 76812, 53038, 41400, 883, 109671, 109682, 10699,
    109763, 111978, 63293, 22838, 91892, 1237, 91929, 86931, 111989, 30071, 112007, 41176, 112024,
    37262, 82057, 111542, 3230, 22910, 41207, 112043, 11960, 112063, 12035, 1585, 27860, 111568,
    112074, 23480, 35579, 82364, 55871, 112089, 109971, 52968, 112104, 112118, 112128, 112148,
    112173, 112176, 112199, 77445, 109877, 112213, 92863, 111524, 112229, 112253, 111553, 1180,
    51735, 93580, 112262, 76984, 112284, 112303, 1647, 23241, 51120, 52988, 111147, 112314,
    112321, 51186, 112348, 112360, 24340, 109924, 57065, 50395, 112378, 42344, 112388, 112400,
    43277, 111606, 112428, 112436, 101637, 112454, 93745, 112477, 4536, 4550, 3886, 48873, 112495,
    112501, 23853, 41365, 76821, 52831, 64953, 112521, 112530, 112554, 112563, 92970, 101256,
    110015, 112578, 112601, 111665, 110027, 85646, 112621, 112628, 112648, 88506, 40518, 66849,
    52580, 112669, 36319, 112681, 99691, 110135, 36357, 51990, 57373, 112699, 2853, 112712, 52008,
    112724, 93868, 110184, 112742, 49642, 112756, 37732, 112773, 43578, 111694, 112793, 112813,
    101815, 112820, 112843, 78432, 110252, 112855, 112869, 14801, 111339, 78553, 110265, 112885,
    112905, 110276, 92424, 111626, 92435, 41954, 112914, 112935, 112958, 35032, 92464, 78724,
    24156, 110332, 112972, 68867, 15522, 112989, 113001, 113011, 93426, 113027, 4838, 113045,
    113064, 113079, 110395, 94377, 110425, 113101, 113111, 113132, 113140, 5171, 110511, 113154,
    110541, 110554, 113176, 110562, 113189, 113206, 113227, 110676, 52671, 113234, 113254, 113267,
    44642, 113284, 110710, 81747, 113307, 113319, 113334, 54229, 113352, 110819, 113363, 113384,
    113397, 20764, 113411, 35216, 34100, 113430, 110889, 97820, 110916, 113441, 113471, 113476,
    111781, 113501, 113515, 97930, 111798, 113531, 111002, 113546, 113564, 113569, 113593, 113610,
    113625, 113635, 75058, 113651, 98108, 113679, 113682, 48093, 113709, 113724, 113739]
private theorem eq10 : m2 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [9062]
private theorem eq11 : m10 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 8, -1) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9062]
private theorem eq12 : m10 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (3, 8, -3) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 30 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [27439, 27454, 27458, 40267, 100627, 91418, 82109, 9147, 113748, 34753, 75810, 113765, 35488,
    37840, 102374, 113788, 111271, 109631, 113802, 100748, 55554, 109801, 55034, 64234, 109655,
    10539, 23199, 27697, 54995, 88431, 98445, 332, 22618, 113815, 1126, 55844, 1199, 906, 111595,
    41495, 109909, 92246, 29864, 51078, 34750, 75659, 55703, 100878, 109730, 35682, 113839,
    100336, 23315, 50334, 13075, 48313, 51141, 109726, 109711, 109632, 113842, 11176, 48500,
    43202, 78239, 109840, 57120, 57945, 111662, 15198, 34976, 92990, 78283, 58287, 113865, 15412,
    113887, 101323, 57489, 43591, 42762, 113894, 51639, 113914, 43039, 111704, 113930, 110517,
    113943, 111399, 113963, 110650, 110664, 113976, 110836, 110868, 113986, 114004, 111009,
    114022, 114038, 111051]
private theorem eq13 : m10 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 8, -3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9062]
private theorem eq14 : m10 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (1, 8, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [37170, 88355, 9072, 82046, 49492, 54855, 48151, 100610, 9343, 49506, 29901, 109528, 54962,
    63245, 31009, 109541, 22860, 75565, 100768, 82109, 104137, 98445, 104152, 332, 63295, 52530,
    114055, 37220, 102374, 111271, 114069, 37233, 100748, 55034, 98463, 54995, 50256, 31044,
    100752, 109631, 109591, 10662, 48335, 109671, 41269, 114085, 114102, 114121, 111595, 64471,
    41176, 23315, 50334, 63316, 48313, 100252, 76562, 99608, 100795, 55396, 91824, 98492, 64683,
    100336, 112043, 112007, 114139, 104460, 64495, 86927, 55364, 88437, 103478, 104960, 1431,
    112089, 27860, 113802, 100823, 1180, 35579, 100878, 64743, 112253, 49583, 104381, 35601,
    99630, 86864, 82364, 114155, 28125, 101097, 111961, 50274, 109730, 37967, 24267, 112229,
    109632, 114169, 109971, 80824, 114187, 114203, 114219, 3283, 104827, 112360, 109909, 98828,
    114225, 114253, 114270, 99661, 112388, 109822, 112063, 86331, 51667, 101075, 51697, 50933,
    104941, 88913, 101135, 92538, 113842, 114280, 98776, 98814, 49612, 51735, 114288, 112128,
    114317, 57881, 114334, 112378, 42381, 104730, 51888, 104385, 51288, 100804, 31287, 104780,
    105072, 56111, 114338, 98594, 41240, 99702, 111251, 109903, 77959, 49675, 101451, 114354,
    102841, 101597, 109801, 114373, 114396, 104945, 92606, 114415, 57069, 50395, 100335, 57945,
    41185, 76365, 34976, 66635, 90150, 114423, 92970, 101256, 114441, 101639, 114463, 114478,
    114487, 36240, 86338, 114500, 114514, 51917, 87472, 114530, 93745, 57373, 105414, 114557,
    113865, 114574, 13499, 114586, 110207, 114597, 114609, 114638, 51559, 36085, 114645, 112793,
    105491, 87315, 114663, 111294, 68689, 114681, 110252, 67013, 114700, 111339, 114719, 114726,
    78553, 110265, 106486, 114743, 114767, 114776, 101359, 100054, 114795, 114801, 93293, 114827,
    82463, 89073, 114838, 111626, 114849, 93364, 114870, 114886, 114899, 114916, 92464, 114941,
    114953, 94085, 114967, 43039, 113011, 114976, 115002, 115023, 111662, 105921, 115034, 105945,
    58705, 115048, 92990, 115065, 99755, 115072, 115090, 112601, 111665, 115104, 115134, 105237,
    110027, 13281, 101678, 115143, 115161, 115174, 115194, 115208, 66849, 115216, 112681, 115240,
    51519, 110127, 110135, 66129, 3722, 112699, 112712, 101323, 93213, 115258, 101788, 57455,
    115274, 115287, 115307, 101342, 57489, 57508, 110220, 115316, 112820, 78432, 24671, 106352,
    111307, 106410, 88570, 115336, 111320, 49738, 68140, 115353, 115362, 115380, 66234, 110276,
    52111, 51584, 24116, 36434, 115400, 93259, 89035, 115417, 93300, 115429, 115452, 110297,
    77728, 110311, 115466, 115480, 115494, 115509, 115531, 110332, 115551, 68372, 115564, 115570,
    4241, 101836, 115596, 82703, 57583, 59147, 115607, 115626, 115644, 115655, 115668, 115684,
    115708, 111704, 115722, 87691, 115733, 101914, 115750, 110377, 94367, 94377, 115765, 115778,
    111724, 115800, 115823, 69256, 115833, 115848, 115863, 115887, 4947, 115901, 69428, 115910,
    115929, 4971, 115950, 32657, 115957, 115981, 115985, 107128, 116003, 107167, 116019, 116033,
    116057, 15885, 100455, 116070, 37770, 116091, 116109, 49050, 116116, 116140, 116157, 116161,
    110511, 116182, 116202, 116219, 116229, 116244, 116263, 116282, 107262, 116294, 116311,
    116331, 116350, 116363, 110554, 113176, 111399, 116383, 116396, 70120, 116407, 116417, 116436,
    116455, 116468, 116495, 116506, 110562, 116524, 110604, 70146, 116540, 116546, 116567, 70236,
    113189, 116589, 116605, 116613, 116639, 116641, 116669, 116679, 116690, 116717, 116725,
    100476, 94561, 116737, 116762, 116775]
private theorem eq15c0 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [116789, 111416, 116808, 110676, 116827, 91261, 116836, 116854, 79069, 116878, 94723, 113254,
    99216, 116887, 116910, 81736, 116926, 116934, 116958, 116973, 116978, 113284, 110710, 116998,
    44741, 107757, 117019, 99869, 117033, 101985, 117050, 94907, 117067, 117080, 117095, 117113,
    117125, 110757, 117141, 117165, 117180, 117192, 117202, 117220, 117234, 117251, 111775, 62348,
    117272, 117283, 99447, 108223, 20780, 117298, 117318, 97783, 117342, 74397, 117344, 110889,
    117370, 117386, 110916, 117393, 47508, 113471, 108686, 108729, 111781, 113986, 97914, 117423,
    117434, 80005, 117448, 117462, 117475, 117500, 117512, 117531, 113531, 117539, 117561, 117572,
    113593, 117598, 114022, 117609, 100564, 49377, 117624, 117639, 117655, 117672, 117681, 117708,
    117715, 117737, 109420, 117754, 62964, 63063, 63077]
private theorem eq15c450 : m15c0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [40267, 50673, 37557, 102, 100627, 63156, 27920, 104105, 82092, 259, 99555, 50814, 22492, 75810,
    91418, 50785, 9225, 104222, 109581, 109564, 117772, 292, 111845, 111860, 27557, 117782, 523,
    117800, 54981, 52765, 102396, 9550, 55194, 923, 710, 113839, 27965, 88400, 28422, 112118,
    10699, 111524, 109606, 23853, 104488, 91929, 1199, 109682, 117819, 64458, 104262, 109763,
    55554, 9404, 41365, 75831, 55844, 41400, 104342, 91721, 117833, 35682, 117844, 82262, 88431,
    29864, 113815, 57647, 75903, 91734, 104330, 65177, 104654, 65202, 80405, 56128, 111553, 30173,
    117867, 76441, 86842, 23897, 117881, 104562, 1310, 104408, 111927, 117893, 112262, 117905,
    117932, 117940, 42078, 24340, 109924, 104881, 111941, 104444, 104516, 111568, 55773, 23961,
    117965, 117982, 101606, 112199, 43277, 56222, 76232, 23857, 102541, 117994, 118011, 2200,
    104811, 100282, 93580, 118017, 92649, 104629, 118039, 101043, 118061, 118064, 104745, 77445,
    109877, 98888, 58287, 58983, 59001, 43552, 118092, 118109, 118117, 52068, 118135, 112958,
    118148, 91892, 76812, 23924, 11176, 102446, 118166, 105133, 112554, 105973, 25473, 118180,
    67664, 105194, 105208, 25608, 106053, 112628, 112648, 43309, 101705, 118197, 118215, 118233,
    99691, 118245, 118268, 51990, 105432, 93787, 113887, 2853, 118276, 118300, 102245, 38046,
    13472, 91095, 37419, 106264, 49642, 106278, 37732, 106313, 106330, 2956, 48596, 101815,
    112843, 118307, 118328, 42715, 51577, 118350, 118354, 106474, 106512, 106536, 118371, 112885,
    112905, 34015, 118396, 41929, 92435, 41954, 105723, 41969, 25877, 77053, 112495, 86473,
    118406, 118419, 112972, 68867, 15522, 106813, 112989, 118440, 59079, 43043, 118450, 105858,
    118473, 118484, 113079, 110395, 106970, 118507, 107013, 43949, 107064, 107118, 118512, 107140,
    110469, 43995, 113930, 118540, 113140, 118546, 69789, 85749, 16209, 113943, 110610, 118569,
    118578, 118601, 118621, 113227, 110664, 118624, 107592, 118642, 44541, 16867, 113234, 113267,
    118670, 118685, 118700, 94860, 118714, 107891, 107924, 62370, 113397, 108206, 118732, 118739,
    108393, 108427, 118764, 118774, 118797, 111798, 118808, 111002, 47736, 118823, 113610, 109189,
    113635, 109239, 102334, 98211, 113682, 118842, 109431, 29778, 109445, 118855, 103748, 118870]
private theorem eq16 : m15 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat := [9063]
private theorem eq17 : m16 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 30 m17 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [27454, 27439, 80195, 90906, 50706, 40859, 29916, 63130, 113765, 37840, 22819, 113748, 27697,
    34753, 52775, 118893, 104238, 104182, 104427, 50893, 883, 104984, 379, 118902, 64234, 76158,
    10539, 35488, 34893, 48268, 37262, 338, 75659, 111542, 55703, 1237, 53038, 104250, 55547,
    41495, 92246, 104708, 82057, 86271, 33847, 22618, 1126, 51023, 104499, 111918, 50401, 86931,
    50975, 76274, 66482, 50232, 109726, 100948, 109711, 104545, 93555, 25118, 2257, 118913, 3320,
    64953, 104851, 98709, 93654, 93051, 51498, 2816, 3886, 68645, 111694, 105512, 68751, 12689,
    106383, 42735, 25770, 118935, 101382, 118955, 93454, 118965, 107187, 110517, 111749, 118985,
    118992, 107575, 119015, 119034, 110836, 108406, 113430, 113515, 108889, 119050, 111499,
    113625]
private theorem eq18 : m16 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9063]
private theorem eq19 : m16 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [9063]
private theorem eq20 : m16 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [80195, 27454, 50673, 48204, 50706, 37557, 22367, 63156, 100627, 78, 37303, 27920, 82092,
    104105, 50751, 99555, 27697, 35488, 22492, 37840, 104116, 29916, 109581, 48233, 9225, 109564,
    104214, 75750, 27950, 52775, 50893, 50216, 292, 9550, 111639, 104238, 23853, 41365, 28422,
    30173, 104545, 82057, 56033, 75906, 86271, 34790, 118902, 55554, 54981, 31122, 52559, 33847,
    88400, 34454, 86931, 104262, 109763, 55547, 56128, 109726, 55773, 64234, 76158, 35682, 9404,
    307, 27965, 80547, 56222, 1126, 101434, 28146, 63771, 34858, 109711, 104499, 109682, 50975,
    64458, 119064, 10305, 119084, 34343, 104984, 104623, 88977, 75659, 76812, 1228, 56022, 64708,
    111167, 43096, 100282, 118913, 24340, 119091, 109924, 77445, 55703, 55714, 76232, 35630,
    35856, 51724, 48500, 119118, 101467, 30426, 98709, 105054, 104708, 101056, 109877, 119122,
    52068, 29864, 101395, 48391, 91892, 51155, 104562, 93555, 92649, 50350, 87233, 25442, 93654,
    105133, 119149, 93051, 105208, 106053, 119159, 2752, 51958, 105342, 118233, 32362, 106157,
    78352, 15412, 102245, 57433, 119182, 119186, 93868, 119212, 106278, 106302, 66955, 119226,
    119246, 68645, 14723, 119248, 68751, 68776, 78467, 42715, 51577, 118350, 119265, 13714,
    106474, 53200, 25770, 68188, 14886, 94044, 106614, 84368, 106632, 32545, 90399, 119284,
    106813, 12883, 82479, 93454, 119310, 110365, 110395, 94390, 107013, 119315, 107064, 119328,
    110482, 110517, 16209, 111749, 119354, 119362, 119391, 119397, 107348, 110579, 110610, 119408,
    118992, 119426, 102301, 119034, 107891, 110770, 39976, 107965, 110819, 119445, 108206, 118732,
    110836, 108427, 119469, 119487, 113476, 110947, 50120, 110988, 21509, 119491, 118808, 108984,
    111002, 99474, 111499, 113625, 119518, 109189, 52700, 109431]
private theorem eq21 : m15 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [27458, 40267, 50814, 22819, 259, 91418, 30002, 75810, 9574, 80405, 63447, 523, 119531, 22743,
    50232, 10010, 883, 10676, 338, 111941, 9431, 113815, 379, 104182, 111553, 111568, 55844, 1199,
    104250, 76274, 91721, 27557, 48268, 55194, 102386, 51023, 923, 10699, 10539, 80651, 51201,
    118039, 105723, 88431, 109606, 75903, 23857, 50401, 2204, 52831, 2257, 23961, 3320, 11222,
    109838, 102446, 101043, 42344, 12408, 105194, 25608, 51498, 113887, 38046, 66929, 106383,
    106512, 66362, 113079, 107140, 69917, 107486, 110650, 119547, 94860, 108406, 110868, 119567,
    108889, 108909, 109225]
private theorem eq22 : m21 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 30 m22 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [27458, 29823, 259, 50814, 30002, 22915, 49462, 100668, 883, 50950, 100654, 34750, 22743, 63447,
    100731, 100683, 22592, 50232, 379, 10010, 86842, 119568, 10676, 64304, 9431, 27736, 83360,
    31533, 27557, 89216, 48268, 80313, 10699, 10539, 80651, 23961, 65643, 105026, 42297, 119587,
    83191, 104182, 51023, 88694, 37623, 50401, 10576, 2257, 51201, 3320, 11222, 109838, 65602,
    105962, 105151, 15264, 106025, 105194, 25608, 66707, 51498, 92346, 39502, 67754, 93972, 38082,
    111358, 111375, 24865, 30302, 100443, 119606, 119619, 119635, 49107, 119650, 110650, 50485,
    108406, 119673, 119693, 109225]
private theorem eq23 : m21 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27458, 29823, 40267, 27477, 54791, 63131, 34176, 75602, 91418, 100731, 100668, 30002, 75723,
    63530, 64363, 49462, 22743, 102386, 100683, 89216, 22592, 83191, 86895, 99981, 63447, 119704,
    100962, 119568, 83360, 91721, 31533, 50232, 119724, 101113, 55844, 23924, 10539, 80651, 65643,
    102446, 119587, 86430, 88539, 88431, 63392, 9431, 75829, 119741, 82337, 91783, 117994, 91062,
    51201, 119747, 82394, 109838, 101043, 101606, 65602, 92346, 92409, 93972, 119771, 68794,
    119790, 99128, 119802, 69789, 50485, 119673]
private theorem eq24 : m21 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9063]
private theorem eq25 : m21 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [9063]
private theorem eq26 : m15 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9063]
private theorem eq27 : m15 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-3, 4, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [9063]
private theorem eq28 : m0 ||| fastAccum 8265 maskTab 15 pool (0, 1, 3) (-1, 2, 1) (1, 0, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 30 m28 maskTab R00.flagTab = true := by decide +kernel

private theorem done1 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq1
    sp1
private theorem done3 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,4,-1) (1,0,1) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,4,-3) (1,0,1) R00.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done6 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done5 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,4,-3) (1,0,1) R00.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 29 dirs19 dirs29 (0,1,3) (3,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done10 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,4,-1) (1,0,1) R00.union m2 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 19 29 dirs19 dirs29 (0,1,3) (1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,4,-1) (1,0,1) R00.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,4,-3) (1,0,1) R00.union m15 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,4,-3) (1,0,1) R00.union m15 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (0,1,3) (-3,4,-1) (1,0,1) R00.union m15 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done15 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done27
private theorem done28 : Certified 19 29 dirs19 dirs29 (0,1,3) (-1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done0 : Certified 19 29 dirs19 dirs29 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done28

theorem complete : Certified 19 29 dirs19 dirs29 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo6.R00.PosY
