/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R00Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R00.PosY
/-- Packed bitset 0 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask0 : Nat := sunMask% [
  "777f77fffffff77777g12/777777ffffff777f77ffffff7f7f7ff7f7777777f77f77777f777f777ff777f7",
  "7f7ff777ffffff667f6666ff67f67ff6g12/667666e6766666f767g12/66f67666f76767f6666776666676",
  "6efffffffff777fffffff66f66f6ff6g14/eefeff66f66f66f66f66f67fffffffe6f66f6ff7ff66f67ff6f",
  "66f76f66f67f66ffffffff6f6effffff6fff667fff776f6e6effffffeffeef6f6e666f6e666f6f67ffffff",
  "6fef66effefe6f6fe7g12/ef6ef67fff776f6e66ffffff66ff676fff6666f667ffffffeffefe66f6f6f7f6",
  "6666ffefffffff6ff7666efff666f7676ff666fffeef66f66677f7776ff666ffffff666ff6ffffff666e76",
  "ffffffeeefee667666e6666f66e777ffffff6e6f6666ff7eg12/6f666fffffff77f777ff666effffffefef",
  "eeefffeeeeeeeg13/efeefeeeeefeg13/eefefeffefeefefffefeeeeeffeeeeeeffeffffffffeeffffffff",
  "777f776fff676f666fffffffeeeeef6676676e6667666767g13/6f677eeefef6766676f666766666777ff7",
  "f6ff667ffffffeffffee6ff76e67776ffffffeeefffe66776e6e776fe6777ffffffef67f7e6f777ffffffe",
  "7f776e7ff76e66776f7f77fef6776ffffff777f7777ff77g24/7777f777777g13/7ff77777777777777777",
  "777777777777f7777ff777fffffff77f77f7ff77g19/77f77fffffff77777ffffffff7777f7f777f7777ff",
  "7ff77f77777f77f77f7f777ff7777ffffff66ef6f66ff6f6fe66fffffffefeeef66e66f67e6ef6fe76ffff",
  "fff6ef76ff6f77f6fe7ffffffffe7f66f66f66f77f77f6fe66fffffff6e6f66f6ff66666f66ffffffeeffe",
  "e666e66666f6e666767ffffffeeefee66f6f66667676766666766e66666667ff7777f6e76ffffff7ffff77",
  "fff7f7ff777g12/7ff77fffffff7ff777g10/77ffffff7ff7777fff77ffffff7fff7f7ff7777fff77fffff",
  "ff77f7fffff77f77777g13/7f777f7f777f7f777fffffffff777f7f777f7f777f77f77fffffff7777g10/7",
  "77ffffff66ef67e6ff67666667ffffffeeeeef66666766666ff667f7ffffff6ee7e766f67766776767666f",
  "6ff66766666777ff77g12/777f7f7eff6g14/eeeeff6676f766e6ffeefefffffff7e676f76f67f77777f7f",
  "766ff7666fffeeefffffff7f666fffffff66efe666ffe6667ee6g12/6666e67777f76f67e7ffffff6e67ee",
  "66f6f66667e77766e6f766f67777f77ff7f76f66e6ffffff777ff7f7fff677f6feffffffffeefff766f677",
  "f6f6ffeg15/77f6f67767f77776f7ffffff776ff677fff77f66f6ffffff67ff666fff6666ff66ffffffeef",
  "fee66f6666ff66676ff67ffffff6ff76666f67666f76767f666f7f66677f77777f7776ff666ffffff777f7",
  "777ff7777f777g12/77f77777f777777777g12/77f777777777ffffff777777777f77g18/6fef66f6ff666",
  "66766ffffffeeeffe7f777g19/6fe76666f7f666f767676766676766e7676677f7776f6766ffffff676ff7",
  "67ff67676e67ffffffefeeef67e767676667efefefffffff6f676767f677e767e767667fefeeefe76767ff",
  "ffff6f6f67ffffff66efe677fff766e6e6g12/66e6ee6fe7e666e7e7ffffff6fe7e66ffef66fe7f7f7f6e6",
  "67e6e676f6e6g18/766f6666ff67666666ffffffeeefee6667f666ff66g12/6e676666f67666e7f7676666",
  "676666666e6677f77f6f6666ffffffefffee7fff77676f76ffffffefffee676f66676f66777f7fffffff6f",
  "6f6e67ff7667ff67676f66677f66676f6677ff77efeffeg12/76ffe6766fe6fffffffeeffef677ef7667e6",
  "ffefeg14/efffef667e7776fe6776fee7667f6g18/666fe67fffe6g12/eeefee6f67fe6667ff7777f7ffff",
  "ff6e67e766fff66667f76767e67777f76667f777f7f7g13/66fe6e6ffe66676effffffffeeeef666ef6666",
  "6e667f7e7ffffff6ff7e6e6fef6667fe76766e66766ef6676e677f7f76f66f6ffffff676f766fff7f66677",
  "6ffffffeeeffe7777777667f6ef67f7g12/66f776ffffff676f77677776666776g18/"]

/-- Packed bitset 1 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask1 : Nat := sunMask% [
  "777f77fffffff77777g12/777777ffffff777f77ffffff7f7f7ff7f7777777f777777777777f777ff777f7",
  "7f7ff777ffffff667f6666ff67f67ff6g12/667666667666667767g12/66f67666f76767f6666776666676",
  "6efffffffff777fffffff66f66f6ff6g14/eefeff66f66f66f66f66f67fffffffe6f66f6ff7ff66f67ff6f",
  "66f76f66f67f66ffffffff6f6effffff6fff667fff776f6e6effffffeffeef6f6e666f6e666f6f67ffffff",
  "6fef66effefe6f6fe7g12/6f6ef67fff776f6e66ffffff66ff676fff6666f667ffffffeffefe66f6f6f7f6",
  "6666ffefffffff6ff76666fff666f7676ff666fffeef66f66677f7776ff666ffffff666ff6ffffff666e76",
  "ffffffeeefee66766666666f66e777ffffff6e6f6666ff7eg12/67666fffffff77f777ff666effffffefef",
  "eeefffeeeeeeeg13/efeefeeeeefeg13/eefefeffefeefefffefeeeeeffeeeeeeffeffffffffeeffffffff",
  "777f776fff676f666fffffffeeeeef667667666667666767g13/6f677eeefef6766676f666766666777ff7",
  "f6ff667ffffffeffffee6ff76e67776ffffffeeefffe66776e66776f66777ffffffef67f7e6f777ffffffe",
  "7f776e7ff76e66776f7f77fef6776ffffff777f7777ff77g24/7777f777777g13/77f77777777777777777",
  "777777777777f7777ff777fffffff77f77f7ff77g19/77f77fffffff77777ffffffff7777f7f777f7777ff",
  "7ff77f77777f77f77f7f777ff7777ffffff66ef6f66ff6f6fe66fffffffefeeef66e66f67e6ef6fe76ffff",
  "fff6ef76ff6f77f6fe7ffffffff67f66f66f66f77f77f6fe66fffffff666f66f6ff66666f66ffffffeeffe",
  "e666e66666f6e666767ffffffeeefee66f6f66667676766666766e66666667ff7777f6e76ffffff7ffff77",
  "fff7f7ff777g12/7ff77fffffff7ff777ffffff7fff77ffffff7ff7777fff77ffffff7fff7f7ff7777fff7",
  "7fffffff77f7ff7ff77f77777g13/7f777f7f777f7f777fffffffff777f7f777f7f777f77f77fffffff777",
  "7g10/777ffffff666f6766ff67666667ffffffeeeeef66666766666ff667f7ffffff6ee7e766f677667767",
  "67666f6ff66766666777ff77g12/777f7f76ff6g14/eeeef76676f766e6ffeefefffffff7e676f76f67f77",
  "777f7f766ff7666fffeeefffffff7f666fffffff666fe666ffe6667ee6g12/6666e67777f76767e7ffffff",
  "6e67ee66f6f66667e77766e6f766f67777f777f7f76f66e6ffffff777ff777fff677f6feffffffffeeff77",
  "66f677f6f6ffeg15/77f6f67767f77776f7ffffff776ff677fff77f66f6ffffff67ff666fff6666ff66fff",
  "fffeeffee66f6666ff66676ff67ffffff6ff76666f67666f76767f666f7f66677f77777f7776ff666fffff",
  "f777f7777ff77777777g12/77f77777f777777777g12/77f777777777ffffff777777777f77g18/6f6f66f",
  "6ff66666766ffffffeeeffe77777g19/6fe76666f7f666f76767676667676667676677f7776f6766ffffff",
  "676ff767ff67676e67ffffffefeeef676767676667efefefffffff6f676767f6776767e767667fefeeef67",
  "6767ffffff6f6f67ffffff66efe677fff766e6e6g12/66e6ee6fe7e666e7e7ffffff6fe7e66ffef66fe7f7",
  "f7f6e667e6e676f6e6g18/766f6666ff67666666ffffffeeefee6667f666ff66g12/6e676666f67666e7f7",
  "676666676666666e6677f77f6f6666ffffffefffee7fff77676f76ffffffefffee676f66676f66777f7fff",
  "ffff6f6f6e67ff7667ff67676f66677f66676f6677ff77efeffeg12/76ffe6766fe6fffffffeeffef677ef",
  "7667e6ffefeg14/efffe7667e7776fe6776fee7667f6g18/666fe67fffe6g12/eeefee6f67fe6667ff7777",
  "f7ffffff6e67e766fff66667f76767e67777f76667f777f7f7g12/766fe666ffe66676effffffffeeeef66",
  "6ef66666e667f7e7ffffff6ff7e666fef6667fe76766e66766ef6676e677f7f76f66f6ffffff676f766fff",
  "7f666776ffffffeeeffe7777777667f66f67f7g12/66f776ffffff676f77677776666776g18/"]

/-- Packed bitset 2 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask2 : Nat := sunMask% [
  "g108/6f7fee66ffeg26/7f7g20/66f67fefffef6ff6fe67feeg26/77ffff7g17/effefffffffff7f7ff77f",
  "7g14/6ff7fff7f6fff7f6fffffeg25/7ffff77ffff7g24/7f7f777fff7fffffff7g11/7f7g27/7ffff7g11",
  "/7effff6g15/efefffffff7f777g15/777eeffffeffffffff676fffeg12/7ffffff7ffffff6f6ff6ffffff",
  "fefefeffffffeeefeeffffffff7fff77fff7ffffff7ffff766fffeg12/6f6eeg27/efefffffeffeefeg102",
  "/7ffeg23/7f77ff7f77g13/7ff7fffefffff7f77ffff7g25/efffffeffffefffffeffffffefeg33/eg16/e",
  "g36/7ffff7g30/7f777g16/777ffff777f77777fff7g13/7fff7ffffffff77ffff7g35/777g22/7f7fffff",
  "7g23/7ffffffffeffeffefffffffeeg10/eg33/eg19/eeg133/7ffff77g35/7fff77g10/77ffffff7fff77",
  "g24/7fff77g330/eeffeeeeffeeg48/eefefeeffffffffefeg32/7ff7g11/effffffffeg41/6g44/6ffffe",
  "6ffffeeg11/eg16/77g10/7ffff676ffff67fff77ffffe6g11/7fffff7g43/77ff77g28/77ffffff7f7f7g",
  "25/6fffe7feffe6ffffeeg36/7ffff766fff6efffef6fff66ffffeg25/6f6fffe7ffefffeeefffffffefee",
  "eg25/7f7f7fe7f67fef6fef7ff77fefeeg14/7g71/effefeg12/efeeeg133/effffeffffffffeg27/7g11/",
  "7f7fff67ffff6ffff76f6ff6eg67/77f7g19/efffeg13/76feg29/eeffffeg17/eg31/effffeefffffefff",
  "eg33/6fefffffeg15/eg18/7g20/7fffef7fefef7f6feg10/7g39/eeg10/777g21/7f7f7ffffffff7f7ff7",
  "7g27/"]

/-- Packed bitset 3 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask3 : Nat := sunMask% [
  "g108/6f7g34/7f7g20/7fff7fefffefffffffeffeg27/7g36/7f7g20/7ff7fff7f6fffff6g31/7g35/7f7f",
  "ff7fff7g19/7f7g27/7ffff7g43/7f7g17/7g17/6fffffeg26/ef6g21/efeg11/7g20/76g60/effeg199/e",
  "g149/7f77g19/7fffffffff7f7g31/7g41/777g22/7f7fffff7g289/7ffff7g10/77g10/7g25/7fff7g392",
  "/eg48/7g23/eg41/6g86/7g10/7g11/77g22/7g121/6g59/77ffffefffef6fff7g397/7g13/7fffffffff6",
  "ffff76ffff7eg67/77f7g19/eg156/eg23/eg18/7g26/7fffefffeg53/eg11/7g37/7g31/"]

/-- Packed bitset 4 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask4 : Nat := sunMask% [
  "g108/6f7fff66g29/7f7g20/7fff7fefffef6ffeffeffeg27/77g35/7fffff7f7g17/7fff7feg37/7fffff",
  "7g29/7f7g29/7g44/7g21/efffffffff7g21/7g17/7fffeg28/7ff7g53/7g50/eg10/eeg107/eg23/7f77f",
  "f7f77g16/7fffeffffffff7g30/eg152/7g29/7g33/77ffff7g60/7f7g686/efffffeg102/7g65/6g97/7g",
  "11/7g73/77ff77g66/6ffffffeg52/7fffffffffef7g35/6f6g11/efffffffffeffeg28/7fffffffffef6f",
  "ff7ff7ffefeg299/7g20/7g110/eg55/eg37/eg43/7g42/7g26/7g60/eg11/7f7g68/"]

/-- Packed bitset 5 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask5 : Nat := sunMask% [
  "g217/7g36/7f7ff77f7g14/7ff7fffffeg37/7fffff7g35/7g11/7g13/7g44/7g31/7g21/7feg19/eg31/7",
  "g32/7g15/7ffff7f7g16/7f7g149/eg29/7f7g14/7ff7g60/eg59/eg206/7f7g38/eg13/eeg64/eg571/eg",
  "69/efeg47/eg50/6g85/7g11/7g11/7g23/7g49/7fff77g28/77ffffff7f7g27/6ffff7fefffffffffeg36",
  "/7ffff77ffff7efffef7ffff6g30/6ffffff7ffffffeg39/7f7fffe7ffffefefef7ff7ffefeg87/eg155/e",
  "ffffeffffffffeg27/7g11/7f7fffffffff6fffff6feff6eg90/eg18/6g32/eg54/efffffeg67/eg39/7ff",
  "fef7fefff7f6g52/eg11/777g21/7fff7g14/7g27/"]

/-- Packed bitset 6 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask6 : Nat := sunMask% [
  "g115/7fff7f7fff7g19/777f7f7g17/7f777ffff77f7f7f7f7ff7g26/6ff66f6ff6g14/effeffffffffe7f",
  "6ef67fe7g13/6ff7ffeff67ffff6ef7ff66g16/efffffff6fff667fff776fee6efffffffffeefffffffefe",
  "fef6fffeg21/6feg19/7fff7g13/76ff677fff66g25/7fe66g12/7ff7667efff77eff67g18/7fff77g17/7",
  "ffffff777ff7g19/77fff77f7f7ffffff7ffff777g16/7g29/efffeeefffeeeeffeg19/eefffeg16/efeff",
  "fffeg11/effffeg30/6fff776f667g19/efefff666ff7g24/67e6776ffef7ffffff7fffffeffeg13/effff",
  "f6fffffeffffffffeg11/e7f6ff77g11/7f7fff7g11/776ffff76fffffffff77fffeffeffffff77ff7f77g",
  "34/777g19/7fff7fff77ff7ff7g10/7fff7g17/77ffff77g32/77f7fffffffff77fffffffff7f7fffff77f",
  "fff77g11/7g12/66ffff66ff6f6ff66fffffffeffeffffffff67ffef6ff7g15/7f77f6g11/e7fe6fffffff",
  "7ff77feffeefffffff6efff6feff6666eff6g19/eefee66f7efffffffeeffef66f6ff6eef6767e66667fee",
  "6ffffff7ff777ffeefeg222/66ff67eeff6f777777ffffffeefeeffffffff7667g13/6ef7e766f7776e7f6",
  "767e66f6fff67ffffff7fff77g12/77ff7f7eff6g14/efeefffffff76ff6fffffefffffff7ef76f76f67g1",
  "0/66ffffe6g16/eefffffffefffeeefffeeeffeeg25/efffefffffffeffffeeffeffeffffffffeeefffeg1",
  "4/effffeffffff7ffff7fffff777fffeffffffffeg17/eg15/77ffff7f6ff77ffff7g12/7ffff7ffeffeff",
  "ffff7fff6f7fff6f7g29/7fffefffffff7fff6f7ff67fffffff7ff66fffff6fffffff7fff7ffffeeg13/77",
  "ff77g24/7ff777g18/77f777g12/7fff77g28/6ff6ff66ffff6eg43/7f7f7feff67fffffff7ff66g11/7g1",
  "2/6fffffe7ff6f676f7g19/efffeg13/6ff7ff67f7ffffffff67e77feg17/efeg21/eeeeg20/efefeeeeef",
  "efffffffefffefeffeffefefffffffffeffeeeg132/effffeffffff6f6g21/6f7ff67g11/6ffffeffffff6",
  "fffff6feff66ffff6ffffff7ffff7g22/eff77ff7g19/667e6ffefeg14/eg11/7ffe6ffffeeg24/e6ffe67",
  "fffeeg13/eg10/66ffff77fff7ffffff6ef7ef66fff76effff7ff7ff7ffff7ffffff7ff7f7g13/6ffefeff",
  "feg14/eeg16/7ffeg13/e7ffffee7fefe7e7efe7ffeg10/7ffefeg21/eeeffeffffffeeeffeg14/eg15/66",
  "f7ffffffff7fff7f77ff77g24/"]

/-- Packed bitset 7 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask7 : Nat := sunMask% [
  "g217/7fffff7g20/efffffffff7f7ff77g16/7ff7fffff6ffffffff7ff6g93/7g40/7g35/7ff7g17/77fef",
  "ffffeff7g23/7g51/7g15/7fffff77g16/7g29/eg11/eg47/eg53/6fffffefeeg56/67e6ff6g11/7g34/eg",
  "59/eg206/7f7g38/eg13/eeg64/eeg25/7g41/77f7g14/6fffff6effe767e6f667feeg241/6g23/effeeff",
  "fffffff777g19/6fff776f7f6f7fe7ff6fff6g11/7g14/7g35/7ff7g16/77ff7ff7g118/efeg47/eg50/6f",
  "f7g94/7fffff7g17/6g11/7g128/effffffffeeg47/7feffeg11/eg25/6ffffff7ffffefeg39/7ff7ff67g",
  "10/77f7ffeg89/eg17/effeeg133/eg35/7f7ff77g11/7g11/6fffff6feff6eg11/7g78/eg20/eg25/e6ff",
  "ff7g18/eg16/77fff7g12/66fff76effff7ff7ff7g30/6ffffeg18/eeg16/7g22/eeffefe7ffffe7g13/7g",
  "39/eg35/6g17/7g28/"]

/-- Packed bitset 8 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask8 : Nat := sunMask% [
  "eeeefeffffffeffefeffffffeeeefeffffffeeeeeeg13/eeeeeeffeeeefeeeeeeefeefeeeefffffffefeee",
  "feefeefeeeffe6666fe66e6g14/66e6ef76666e66666eg13/66ffe6e666e6e666f66e6ef666e6fffffffff",
  "eeefffffff66766eeeeefeeeeeg14/eefeeeeeefeeg24/eeeeeeeeeeeeeeeeeeefeeefffffffefeeefeeee",
  "efeeeeee7f7fff766eff7fefe6fffffff7eee6766ee7766ee677fff7ffffff766eee7e6eff7e6eefffffff",
  "76eeefffffff7f6ee6fefeef766ee6eeeefe6fe6g14/66e6e667e66666e66e77f777ffffff6ff6666fe666",
  "6ee66677f7f7f6ee6fffffff6fe66feefeff66e6667f77f77f77fff7f7f7g12/777f777f7f77g12/77f777",
  "7f777f7f77777ffff77f7f7g11/77ffffff777ff7666ff6ffffff6766f6ffffff66eee776f66666666e777",
  "7f7ffffff666e766ff666g12/667eg10/7666eeeeefffffff66e6ff6f66ff6f66efffffff66f7fffe666f6",
  "66f6f7f7f7fffffff66e66ffff77f6f666f66e6ef676fffffffff6f666feeeeef66666f6f66ffefeeff6f6",
  "6f7ffffff6fe6f66f66766f66767ff77fffffff6f7676g12/6fe7f67f7f7fffffff6f6676efeeff7f6f76f",
  "666f6f6f6fff766f6fffffff6e6f6f666f6f666f6f7f7f7g13/e66f6ff66f6f6e6f6f6feg10/76f6ffffff",
  "f666fe6667f76667ff6777e6ffffff6fe7e6eeefee666766g12/66677efe6f66ee676666e7e6666f6fffff",
  "ff6f6766efefefeeefeeeefefee7f6ffe7f6e6fffffff7f7f7e6f676f6f6e6f7f777g13/ef666eff66eeef",
  "eeee6fe6fffffffeff666fffffffff77766e6f776e6ff67e7e7fffffff6efe666f66666e66677f777fffff",
  "f66e6666fe66f6ef66666e6ee66ee6g13/eeeeff66e666fefefeffeeffffeeeffffffffeeeeffeeeeffeee",
  "eg14/eeeeefffffffeeefefeeeeffeeeefffffffffeeeffffffffefeeeefefffeffeffffeeffffffffefee",
  "efffffffeffeeg13/efeeefffffffefeeffefeeeg13/efeeffefeeefeffeff6766f6f666ff7777f7ffffff",
  "66e6e66676f66666767777ffffffff6666f66e67666e666666e6e6666f6fffffffef6e76efeeef66666666",
  "f6f766f6ff67f6efffffff6ff6e76ef76766f6677ff777ffffff6ff6677ef66fffffff6fffe7f6feefffff",
  "ff6ff667eefeef66f66ffeeefefeeeffffeeeefffffffeeeeefffffffeeefeg19/eeeeefeeefffefeeefee",
  "eefffffffffeeeefeeeeffeeefe7f77ffefeeff6f76f6ffffffeefefe6e66f66e66f67f77ffffffff6e6ef",
  "66e66fe6e66f66ee6ff6e6effffffff7f7ff7eeeeff6e66f6e666f666e6ff6766e6g12/6666ff666fe6777",
  "7f7ffffff6666666e66666e666666efe7666e6fffffff6f6666eefeef6666766667f7eeefff6f67e7fffff",
  "f66e7e76f67e7667767g12/6667676e6767fe676f6fefe76f6f7g19/e6676f6eeff66ee6ff6fe6e6ffffff",
  "7ff7f76ee6666ee6e77ff777ffffff6ee6767ff7776efe667ee7e66eee6fffffff6fe6f6ffffff7ee6e66f",
  "66f7f666ff6f66e7g18/effeee777ff7ffffff6666e66e66e66e66e666e6ef666fefffffff6f66e6eeeeef",
  "7e66e6eeeefeeeeeg14/eeeeeeeeeeefeeeeeg13/eeeeefeeeeeeffffffeeeeeeeeeeeg19/eeeefe6e66ff",
  "6f66ff6f66efffffffe6e6ff6f666f66666f7777ffffffff6666fffe666f6e666f66e6ef666e6fffffff6f",
  "666feeeeefeeeeefeeeffefe6g20/7ee6f6ffe6f66ffff77ffffffee7f6fffffffeeef6eeeefe6ee6f6fff",
  "ffffef6f66eeefffee6ff66e6ef66ffeg14/7fefe6e66fe6eeeeee777ff7ffffff666ee66e6eee6eeef6ff",
  "ffff666eeg19/666ee6f667f67667ff6f67efffffff6ee7ef666766666f76f7f777ffffff66f76e6ef7666",
  "e676666e7fe766f7fffffff6f6f66eeefef66676e6667f6ef67ff67e7e6ffffffeeefee66ffe66f7fe6777",
  "7f7g12/eeefee6e67e666efe6666g15/eeefef66efe6ffffffe667g17/7f7e667e6f6f7eef77ff7ffffffe",
  "667f6ee77f6ee67f6f6e7e6f77g21/e66fe6"]

/-- Packed bitset 9 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask9 : Nat := sunMask% [
  "eeeefeffffffeffefeffffffeeeefeffffffeeeeeeg13/eeeeeeffeeeefeeeeeeefeefeeeefffffffefeee",
  "feefeefeeeffe6666fe6666g14/66e6ef76666e66666eg13/66ffe6e666e6e666f66e6ef666e6fffffffff",
  "eeefffffff66766eeeeefeeeeeg14/eefeeeeeefeeg24/eeeeeeeeeeeeeeeeeeefeeefffffffefeeefeeee",
  "efeeeeee7f7fff766eff7f6fe6fffffff7eee6766ee7766ee677fff7ffffff766eee7e6eff7e6eefffffff",
  "76eeefffffff7f6ee6fefeef766ee6eeeefe6fe6g14/66e6e667e66666e66e77f777ffffff6ff6666fe666",
  "6ee66677f7f7f6ee6fffffff6fe66feefeff66e6667f77f77f77fff777f7g12/777f77777f77g12/777777",
  "7f777f7f77777ffff7777f7fffffff7fff77ffffff777ff7666ff6ffffff6766f6ffffff66eee776f66666",
  "666e7777f7ffffff666e766ff666g12/667eg10/7666eeeeefffffff6666ff6f66ff6766efffffff66f7ff",
  "f6666f666f6f777f7fffffff66666fff777f6f666f66e6ef676fffffffff6f666feeeeef66666f6f66ffef",
  "eeff6f66f7ffffff6fe6f66f66766f66767ff77fffffff6f7676g12/6fe7f67f7f7fffffff6f6676efeeff",
  "7f6f76f666f6f6f6fff766f6fffffff6e6f6f666f6f666f6f777f7g13/e66f6ff66f6f6e6f6f6feg10/76f",
  "6fffffff666fe6667f76667ff6777e6ffffff67e7e6eeefee666766g12/66677efe6f666e676666e7e6666",
  "f6fffffff6f6766efefefeeefeeeefefee7f6ffe7f6e6fffffff7f7f7e6f676f6f6e6f7f777g13/ef666ef",
  "f66eeefeeee6fe6fffffffeff666fffffff7f77766e6f776e6ff67e7e7fffffff6efe666f66666e66677f7",
  "77ffffff66e6666fe66f6ef66666e6ee66ee6g13/eeeeff66e666fefefeffeeffffeeeffffffffeeeeffee",
  "eeffeeeeg14/eeeeefffffffeeefefeeeeffeeeefffffffffeeeffffffffefeeeefefffeffeffffeefffff",
  "fffefeeefffffffeffeeg13/efeeefffffffefeeffefeeeg13/efeeffefeeefeffeff6766f6f666ff7777f",
  "7ffffff66e6e66676f66666767777ffffffff6666f66e67666e666666e6e6666f6fffffff6f6e76efeeef6",
  "6666666f6f766f6ff67f6efffffff6ff6e766f76766f6677ff777ffffff6ff6677ef66fffffff6fffe7f6f",
  "eefffffff6ff667eefeef66f66ffeeefefeeeffffeeeefffffffeeeeefffffffeeefeg19/eeeeefeeefffe",
  "feeefeeeefffffffffeeeefeeeeffeeefe7f77ffefeeff6f76f6ffffffeefefe6e66f66e66f67f77ffffff",
  "ff6e6ef66e66fe6e66f66ee6ff6e6effffffff7f7ff7eeeeff6e66f66666f66666ff6766e6g12/6666ff66",
  "6fe67777f7ffffff6666666e66666e666666efe7666e6fffffff6f6666eefeef6666766667f7eeefff6f67",
  "e7ffffff66e7e76f67e7667767g12/6667676e6767fe676f6fefe76f6f7g19/66676f6eeff66ee6ff6fe6e",
  "6ffffff7ff7f76ee6666ee6e77ff777ffffff6ee6767ff7776efe667ee7e66eee6fffffff6fe6f6ffffff7",
  "ee6e66f66f7f666ff6f66e7g18/effeee777ff7ffffff6666e66e66e66e66e666e6ef666fefffffff6f66e",
  "6eeeeef7666e6eeeefeeeeeg14/eeeeeeeeeeefeeeeeg13/eeeeefeeeeeeffffffeeeeeeeeeeeg19/eeeef",
  "e6666ff6f66ff6766efffffff66e6ff6f666f66666f7777ffffffff6666fffe666f6e666f66e6ef666e6ff",
  "fffff6f666feeeeefeeeeefeeeffefe6g20/7ee6f6ffe6f66ff7f77ffffffee7f6fffffffeeef6eeeefe6e",
  "e6f6fffffffef6f66eeefffee6ff6666ef66ffeg14/7fefe6666fe6eeeeee777ff7ffffff666ee66e6eee6",
  "eeef6ffffff666eeg19/666ee67667f67667ff6f67efffffff66e7ef666766666f76777777ffffff66776e",
  "6ef7666e676666e7fe766f7fffffff6f6f66eeefef66676e6667f66f67ff6767e6ffffffeeefee66ffe66f",
  "7fe67777f7g12/eeefee6e67e666efe6666g15/eeefef66efe6ffffffe667g15/7f7f7e667e6f6f7eef77f",
  "f7ffffffe667f6ee77f6ee67f6f6e7e6f77g21/e66fe6"]

/-- Packed bitset 10 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask10 : Nat := sunMask% [
  "g115/eeg16/efffffeefeeg19/eeffffefefffeefefffeefffeeeeg25/eefeffeeg16/eefffeg31/effffe",
  "efefffffffefffeg14/effeg10/7fffff6fffffefeg11/eeff6fe7g11/7ffffffff7fffff6effff6eeg11/",
  "efffffffff7ff7fffeeg13/6feeg14/66eff67ffff7g18/6ffe666fef7f6eee67g18/7fff7feg11/7f77ff",
  "7f77fffff7g14/777g21/77f7ff7f7fffffffff7fffff7g31/efffffffffefefffffffffeeefeffefffeg1",
  "8/eeeffeeg17/eeg28/e6e6ffef66ffef66eg14/e667g37/e7e6ffe7eg15/efeeffffffff6f66ffefeeg14",
  "/6ff7ff7ff7f7fffffffff77fffffff6f7677g15/7f6g18/effefffffffff666fff6f6g15/6e7fef776fef",
  "ffffff7f7g15/e66ffff76fff7e6fff6feg11/7g14/7f77ff7f77ff7f7fffffffff7ff7g26/7ff77fffff7",
  "fff777f7fffff7fff7fffffff7f7g15/eefeffe7f6ffe7f6eg10/7ffe6f6fffffffff7f77g16/67ffff66f",
  "ffffffe6fe6g10/77g13/66e6ff77f6ff67e7eg14/efe66ffffff77f77fffffffeeeeee6fe6ff6ef66767e",
  "6fe66eeeg13/efeeg224/676ffff766ff77f7ffffffff66f7eff777f7g18/666ff76e677f6e666767e6f76",
  "6ff6fffffffff7f77efeeefffffff66ffff66f6g14/6fffef6ef7ffffffff7fff7fffffff6ff66f7ef67ff",
  "fffff6ffffffefeefffffff7ff77feffeefffffffffeeffffeefffffeefffffffffefeeg32/eeffffeefff",
  "ffefeg20/efffffffff7f7fffffffff6f7fffffffffefffff6f6ffeg18/6ffff66f6fff6f6ff76g23/efeg",
  "129/7ff7ffffffff77f7f77f77f7g18/77ff777f777fffffff7ffff77fff7g25/6fffff7ef6ff6fffeg13/",
  "7ff7g20/6efef67fffff6efee7ffffff6effefffffff7ffff7g15/6fff666g46/76fffe66fffffffff7e6f",
  "ffeefeg15/eg15/eeeeg20/efeeeg25/efeeg14/eeeeeg25/eff6ffeff6ffeff6ffffffffeff7g26/effff",
  "ffff6ffeff66fffffffeffe6g10/77feffeffffffffefefffffeg20/7g17/7ffffffee7fffffffffefefff",
  "efeff6eeg12/7ff7efeg38/7g12/777ff7ffffff777ff7eeeeffeffeffffffff66ffeg26/6f7ff7ff7g15/",
  "ef7g15/7fff7g12/7ef7ff7ef7e777f7fe7eg10/7ffff7ffffefffffff7667ffef77ff67f7efffffffeeef",
  "ff66g11/7g16/efefffefffef67ffff66eg15/efefeg16/7g17/7f7f667e6g19/eeffeff77fffe67ffffff",
  "fff7g28/"]

/-- Packed bitset 11 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask11 : Nat := sunMask% [
  "g380/7g11/7g45/6g47/7fff776fffff6eff67g24/eg11/7g53/7g23/7g41/eg22/eg24/eg17/eeg29/eg1",
  "2/eeg15/efeg39/7fefff7g19/eg85/eg31/efffffeg17/efffefffefefffffffff7g15/ef6g11/6fffefe",
  "g94/7f7g38/eg13/eeg14/efeg45/efeg26/6g32/eeeffffff7ff77g13/6ff6ffefffe76ff6fe6feeg17/e",
  "g224/eg23/eeffeg31/6ef77f6e6f6767e7ff6g30/7g55/77ffff77g118/efeg30/7g11/eg11/efffffefe",
  "ffeg24/7fffff6f6ff76g23/eg179/7ff77g13/7g29/6ffffffeffffefffeg37/7ffff77fffffeeffeffff",
  "fff6eg35/7g48/77fffff7fffffffff7f7ffffeg150/eg47/6g17/eg17/eg64/7g17/eff6g73/7g17/eg17",
  "/6g29/6ffff7g18/eg17/7fff7g12/7effff7effff77f7g24/efffffff76ffffeg17/eeeg16/7g16/effff",
  "fefffef67ffff66eg90/7g15/7g28/"]

/-- Packed bitset 12 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask12 : Nat := sunMask% [
  "g108/6f77fe66f7g21/effeg25/6ef77f6f7f6f7ff7ff66fe6g31/efeg15/effeeeg30/effeffefeeeeffe",
  "effffeeefffffffeffeg14/7fffff7f7g33/7ffff7ffffffff7g11/7fffffffff7g37/eg17/eefeffeefeg",
  "23/7fffeffffeefefffff7fefeg29/7f7fff7g45/7f7f7g48/6f6ff6ffffffefefffffffffeeeffffffffe",
  "ffffff7777f7fffffff77f7f6ff776g12/667g29/efff7f6fffffeeeg14/eeeefffffffff7f7g17/7fff6e",
  "6f7fffff77g12/effffffeffffffffefefffefefffeg11/effeffefeefeg36/effffeg12/efeg16/efffef",
  "eg17/efefefffefefffffff7f7g17/7fffff6fefff6fef6feg26/7777ff7777g58/7f7f7fffff777f7g349",
  "/efefffefffffffeeffffffffefeeg44/efeeg14/efeeg123/7f7fff7g38/7g10/77ffff77g14/7g29/eff",
  "fefeg17/effeeg39/efffffefeg15/eg14/7f7fffffffffeffffeffffffeg34/77fffff6f6ff66fefff6eg",
  "196/7ff777g12/7f7f7g25/6ffff67ef7ffeffefeg24/7ff777fffffffff7777fff77effeef7ff7f67efe6",
  "fffffffeg17/6fe7fff767ffefeg41/77fffff7ff6f66ff7ff7ff666g57/eeeeg26/effefeffffffffeeg3",
  "4/6fffff67fffffeg10/eeg16/7g11/77fffff67ffffeefffe6ffff6e6g10/efffffeg10/effeg41/7ffff",
  "ffff7g20/6g61/effeefffffff7fff7g13/efffefffefefffffffeefeg28/7f6fff7g18/eg18/7g12/eff7",
  "f6eff7f7eff7g24/efffffffff77fffff7g35/7g20/7ff7ff7fffff7f7g59/efeeg25/ef7f6g13/77g27/"]

/-- Packed bitset 13 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask13 : Nat := sunMask% [
  "g380/7g11/7g66/efeg29/7g19/efeg136/efffffffffefeg20/eg24/effffeg13/eg30/eg11/eg16/eg32",
  "/7g14/7g28/efffffefffffeg11/eg52/eg31/eg23/efefefffefeg39/7fffefeg28/7g65/7f7g578/7g55",
  "/77fffff7g118/efeg30/7f7fffffffffeffffeffffffeg34/77fffff6f6ff76g221/7g29/6ffffffeffff",
  "effffeg41/77ffff7efffef7ff7f77eg28/6feffff7ffffefeg41/7fffffffffef6fff7ff7ffefeg57/efe",
  "eg26/effffeffffffffeeg47/eg11/eg47/eg23/eg64/7g20/6g61/effeefffffff7g21/eg13/eeg74/7g1",
  "2/effff6effff7eff7g34/7g69/7fffff7g94/6g13/7g28/"]

/-- Packed bitset 14 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask14 : Nat := sunMask% [
  "g108/6ffffe66g23/effeg25/7fff7f6fff7f7ff7ffeffeg54/eg41/eg37/7g133/eefeffeefeg23/7ffff",
  "ffffeffffffff7fffeg31/7g49/7fff7g50/effeffffffffeg95/eg11/eg16/eg14/7g17/7fffeg39/efff",
  "ffeg23/effffeg41/eg31/efffeg21/efefffffeg39/7fefffeg27/7fffff7g749/efffefeg67/efeg47/e",
  "g50/eg255/6ffff6g11/eg24/7fff7g12/77ffff7efffef7ffff6g30/6ffffff7g58/effffffff7ffeg59/",
  "eeeeg89/eg59/eg37/eg71/6g61/effeffffffff7g69/eg22/eg37/eg86/7g26/7g100/7g42/"]

/-- Packed bitset 15 in the quad geo3r00pos y certificate. -/
noncomputable def certificateQuadGeo3R00PosYMask15 : Nat := sunMask% [
  "g108/6ffffeg25/effeg25/7fff7fffffff7ff7ffeffeg50/efffeeg38/efefffffffffeg27/7g270/7f7g",
  "50/7ffff6ffffffffeg20/effffff7ffff7g30/6g45/eg14/effeg29/7fffff6g37/eg23/effeffeffffeg",
  "36/effffeg12/efeg16/eg31/efeg33/6fffff6fefefeg105/7g366/eeffffffffefeg48/eg14/effeg231",
  "/eg23/effeeg39/efffffefeg47/effffffeg35/7fffff6fefff6feg357/6g65/6ffeff7ff7ffeeg151/eg",
  "10/eg47/eeg23/eg13/eg41/7g29/6g65/eg11/7g21/eg43/7g22/eg18/7g17/7eff7g178/efeeg43/7g28",
  "/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3240/"])
private noncomputable def m2 : Nat := certificateQuadGeo3R00PosYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo3R00PosYMask1
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := (sunMask% ["g3240/"])
private noncomputable def m5 : Nat := certificateQuadGeo3R00PosYMask2
private noncomputable def m6 : Nat := (sunMask% ["g3240/"])
private noncomputable def m7 : Nat := certificateQuadGeo3R00PosYMask3
private noncomputable def m8 : Nat := certificateQuadGeo3R00PosYMask4
private noncomputable def m9 : Nat := certificateQuadGeo3R00PosYMask5
private noncomputable def m10 : Nat := certificateQuadGeo3R00PosYMask6
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := (sunMask% ["g3240/"])
private noncomputable def m13 : Nat := certificateQuadGeo3R00PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g3240/"])
private noncomputable def m15 : Nat := certificateQuadGeo3R00PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo3R00PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo3R00PosYMask10
private noncomputable def m17 : Nat := (sunMask% ["g3240/"])
private noncomputable def m18 : Nat := certificateQuadGeo3R00PosYMask11
private noncomputable def m19 : Nat := (sunMask% ["g3240/"])
private noncomputable def m20 : Nat := (sunMask% ["g3240/"])
private noncomputable def m21 : Nat := certificateQuadGeo3R00PosYMask12
private noncomputable def m22 : Nat := certificateQuadGeo3R00PosYMask13
private noncomputable def m23 : Nat := certificateQuadGeo3R00PosYMask14
private noncomputable def m24 : Nat := certificateQuadGeo3R00PosYMask15
private noncomputable def m25 : Nat := (sunMask% ["g3240/"])
private noncomputable def m26 : Nat := (sunMask% ["g3240/"])
private noncomputable def m27 : Nat := (sunMask% ["g3240/"])
private noncomputable def m28 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [8086]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 30 m1 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [35090, 81875, 25248, 47074, 92291, 47165, 75822, 92323, 291, 95801, 75900, 8284, 25504, 48382,
    200, 28355, 81914, 228, 35852, 45713, 39360, 8414, 32717, 95817, 395, 25603, 95832, 45740,
    45758, 466, 31767, 48389, 27504, 95844, 95868, 95876, 95890, 76773, 48040, 901, 35236, 50823,
    85556, 95910, 91198, 95924, 95943, 47257, 48426, 95962, 9334, 1476, 95978, 95990, 96010,
    33614, 59847, 96024, 8453, 93055, 48524, 48543, 71106, 85481, 47997, 20931, 92805, 96043,
    20978, 45806, 29410, 39533, 27565, 47287, 59772, 46188, 52857, 48466, 1586, 1205, 48577,
    95260, 45923, 1279, 92452, 48461, 96050, 96072, 1497, 45789, 9722, 1005, 39809, 92535, 46204,
    59740, 85596, 40389, 77168, 3215, 96094, 4814, 96100, 96114, 96137, 96144, 96172, 47379,
    93382, 96190, 50893, 10062, 21238, 96195, 25970, 96215, 4791, 80833, 23129, 46311, 41637,
    96232, 45902, 47363, 40221, 35327, 10246, 48850, 47327, 48551, 39677, 96243, 21106, 35635,
    47345, 96261, 96275, 96300, 40458, 3244, 77197, 96319, 91571, 91280, 96335, 41271, 22219,
    91228, 96340, 96361, 33789, 22412, 96383, 48621, 72009, 96388, 23382, 34142, 96407, 96416,
    29764, 96445, 96460, 35714, 29779, 3806, 94700, 96476, 13285, 4922, 96483, 96511, 48947,
    96525, 41428, 22634, 96541, 55422, 35356, 96546, 96564, 62571, 96583, 96601, 96613, 96638,
    96641, 22726, 96657, 12487, 13505, 96681, 96702, 41000, 91704, 96710, 36035, 96726, 96739,
    87348, 22054, 96757, 96769, 96785, 96806, 96823, 96835, 96861, 72308, 51063, 96875, 96887,
    96911, 37778, 3018, 4716, 96916, 37153, 94657, 93600, 96934, 95550, 96946, 96964, 96991,
    96999, 71518, 97019, 97029, 97051, 97070, 97072, 97089, 23429, 23450, 97116, 53787, 97129,
    97147, 97163, 97175, 48922, 97189, 97213, 3702, 97224, 91628, 41698, 97233, 97257, 2707, 3919,
    3935, 48651, 97278, 97286, 86994, 55204, 93714, 40652, 97302, 3955, 97322, 41409, 97337,
    46350, 48967, 83735, 33897, 87321, 97344, 50996, 97368, 49008, 51231, 97386, 97406, 97409,
    97431, 97455, 97463, 97486, 97502, 21630, 97519, 97528, 41464, 97545, 97559, 97572, 97588,
    49062, 97610, 97624, 97640, 48716, 97648, 49097, 97668, 97694, 97702, 97714, 97740, 4645,
    97746, 97763, 97787, 97803, 97819, 93867, 97833, 97854, 97861, 97879, 91776, 23788, 97900,
    97904, 97920, 97937, 97960, 97979, 97987, 98012, 14259, 98018, 98040, 98060, 98065, 42034,
    98093, 98107, 98122, 98139, 98153, 98172, 98188, 98204, 98215, 98228, 98247, 98261, 98272,
    5431, 98295, 98315, 98326, 98346, 98358, 98373, 98397, 42203, 34536, 98411, 98420, 47530,
    23816, 98436, 42272, 98451, 98477, 98493, 98507, 98522, 98543, 98546, 5725, 98562, 98582,
    98600, 14900, 98620, 98628, 98648, 98671, 98674, 98699, 65667, 98716, 98730, 98742, 98760,
    98779, 98788, 98800, 98819, 98834, 15094, 87984, 98860, 98872, 98887, 98900, 88129, 98923,
    98938, 98951, 98974, 98989, 99003, 99018, 99028, 58255, 99055, 99066, 99082, 99089, 99104,
    99128, 99142, 99155, 99178, 99198, 99208, 99221, 99236, 99263, 99267, 99292, 99310, 99321,
    99337, 99345, 99370, 99388, 99405, 99409, 99437, 99448, 99469, 99480, 99497, 99507, 99535,
    99548, 99565, 99576, 99595, 99612, 99618, 99642, 45216, 19129, 45236, 99661, 99678, 99692,
    99697, 49358, 99713]
private theorem eq2c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [99738, 99744, 99768, 99786, 49391, 25055, 99792, 99820, 99833, 99849, 99871, 99875, 99898,
    99906, 45452, 99933, 99939, 99955, 19738, 49408, 99975, 99990, 100014, 100021, 100040, 100060,
    92676, 100073, 100090, 100100, 47572, 100123, 100136, 100149, 100175, 100181, 100202]
private theorem eq2c450 : m2c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [8086]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 4, -1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [8086]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 4, -3) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [8113, 74527, 25577, 62, 35860, 20191, 27330, 47094, 35585, 39176, 27327, 27469, 93278, 28337,
    33440, 100216, 32865, 47122, 35131, 25585, 48486, 49487, 51877, 49548, 8439, 27368, 100233,
    36465, 35549, 20647, 92785, 92381, 47981, 100243, 20349, 33468, 100271, 79254, 47279, 435,
    80495, 21103, 28450, 94173, 59247, 100278, 33666, 100291, 32686, 9245, 82859, 819, 842, 9344,
    100311, 100335, 20394, 100349, 45969, 52776, 25860, 100359, 9755, 100377, 9483, 55798, 20803,
    420, 59133, 49500, 47716, 48506, 91485, 25759, 80531, 48110, 34064, 10717, 100389, 91454,
    25838, 100401, 35625, 31801, 47438, 100420, 9175, 27740, 9701, 100434, 100462, 100475, 92557,
    100493, 100499, 71445, 100517, 10593, 100540, 100559, 47484, 54669, 100562, 100586, 75849,
    47407, 70875, 47414, 93373, 1608, 46211, 100607, 100622, 50942, 85708, 100634, 100651, 91553,
    29619, 33743, 100671, 100676, 22569, 41677, 72200, 100689, 100705, 48733, 21354, 100725,
    27400, 48062, 27575, 48573, 100750, 91393, 77410, 87188, 100753, 13060, 55840, 100768, 100788,
    100808, 11402, 100819, 100832, 86886, 63136, 54910, 100862, 72077, 92878, 100876, 13813,
    82639, 54918, 100887, 63776, 100896, 13232, 34272, 100921, 100939, 13255, 93707, 12268, 40672,
    48685, 48985, 4993, 100958, 100970, 100991, 86633, 86717, 41056, 100994, 49115, 101015, 22867,
    101034, 101042, 77785, 29992, 46524, 101064, 101075, 101102, 101114, 101135, 14209, 34491,
    101151, 101161, 101177, 101195, 101202, 101222, 101242, 101254, 101279, 101287, 18150, 101298,
    92216, 90545, 101326, 101331, 101354, 90670, 101364, 49729, 101380, 101404, 101420, 79569,
    101439, 101441, 101469, 74257, 101479, 101490, 101505, 74285, 101530, 35456, 101546, 101560,
    101568, 101593, 101600, 101624, 101643, 74491, 101648, 101670]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 4, -3) (1, 0, 1) c5 = m5
  := by decide +kernel
private noncomputable def c6 : List Nat := [8086]
private theorem eq6 : m5 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 8, -5) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [20103, 35156, 75790, 25762, 27265, 49452, 8239, 35175, 80378, 8170, 35522, 49464, 8561, 38791,
    70278, 47696, 33630, 25491, 70049, 20506, 45769, 101692, 91298, 1452, 61209, 35214, 32758,
    49554, 59882, 3143, 101704, 51343, 10155, 101717, 101731, 46495, 36385, 60010, 28729, 76988,
    76864, 35665, 9898, 101752, 41617, 41185, 101760, 86307, 30274, 101791, 3823, 101807, 12215,
    86577, 101816, 48689, 51077, 41556, 4733, 22128, 101837, 101847, 65319, 33058, 101862, 101880,
    101891, 101917, 101928, 101936, 101965, 101980, 101995, 35488, 102012, 102027, 45509, 58926]
private theorem eq7 : m5 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 8, -7) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [75790, 20257, 51762, 49452, 82204, 8303, 8237, 79839, 92364, 51689, 59324, 35175, 49464, 51637,
    35522, 70402, 20689, 8637, 35145, 48335, 70049, 47696, 82224, 47584, 25491, 91181, 45769,
    51850, 101692, 1460, 28645, 52242, 9281, 55791, 70278, 32758, 60314, 93424, 101717, 26051,
    49554, 76988, 76864, 59882, 35665, 28801, 9457, 102033, 102053, 102074, 102087, 62223, 101791,
    3829, 12215, 86577, 102104, 82307, 13905, 102113, 102139, 102154, 102167, 102182, 102197,
    102222, 102231, 65319, 102253, 15152, 101862, 101917, 68789, 102266, 101936, 45048, 102285,
    102299, 102311]
private theorem eq8 : m5 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 8, -7) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [8303, 20579, 51762, 70210, 82204, 51637, 49452, 28438, 25491, 92364, 8237, 51689, 35522, 70290,
    102325, 45769, 51850, 102342, 102359, 33971, 28645, 33749, 51891, 91181, 70278, 102372, 32758,
    101692, 91298, 1460, 102394, 60314, 101717, 47584, 59882, 9658, 52242, 101704, 41185, 55791,
    10725, 35214, 85185, 39587, 102406, 93424, 21571, 3143, 81998, 11825, 4873, 102416, 101807,
    12215, 86577, 102104, 82307, 102446, 13905, 51013, 102139, 102154, 102459, 102182, 102197,
    102471, 102222, 65319, 87896, 102482, 102253, 92667, 102506, 102521, 68789, 102266, 101936,
    102285, 102299, 102529, 58926]
private theorem eq9 : m5 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 8, -5) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [8113, 74527, 35860, 92364, 27469, 28337, 8303, 100216, 20579, 47122, 28438, 220, 51762, 102551,
    102567, 49548, 52135, 36465, 51877, 35549, 79254, 20349, 102325, 49500, 70290, 35570, 59247,
    94173, 102342, 102581, 27527, 100420, 819, 1339, 48573, 1608, 60314, 420, 102592, 102359,
    102615, 102632, 59133, 102645, 102372, 102664, 52835, 39843, 39544, 52776, 102686, 100434,
    9755, 100291, 39736, 102698, 23262, 35214, 75849, 48506, 39898, 39869, 71222, 9175, 50131,
    100359, 9658, 102704, 91263, 55798, 10725, 102721, 39688, 27575, 85369, 85449, 25860, 74741,
    102749, 80531, 84778, 102759, 102770, 102799, 33749, 102808, 47207, 100415, 52386, 47716,
    30014, 52590, 102406, 91298, 31801, 93373, 102826, 102843, 3143, 102862, 92557, 102870, 47484,
    33557, 100389, 102895, 102905, 21525, 46274, 91393, 85708, 41185, 60665, 54655, 86886, 102916,
    102936, 102416, 102955, 34312, 102969, 102985, 102998, 103008, 41056, 103024, 103044, 102182,
    103067, 103082, 103094, 103115, 101704, 3262, 103129, 13060, 55840, 100808, 23369, 100672,
    103150, 103156, 103176, 103187, 62136, 100832, 103211, 41289, 54910, 100862, 72077, 86917,
    100876, 54914, 4873, 103222, 103241, 34253, 103262, 34272, 100921, 101807, 13255, 103271,
    103289, 103301, 22604, 103322, 86984, 103329, 103353, 48685, 102446, 103368, 103384, 41769,
    103405, 103413, 47518, 103425, 103450, 51013, 103471, 103472, 11491, 86633, 14000, 49082,
    103499, 102459, 103513, 100994, 103521, 101042, 34408, 29992, 103549, 103562, 103583, 103592,
    103601, 103619, 34491, 103645, 102467, 5311, 103657, 65228, 103671, 5675, 81379, 42474, 87896,
    103689, 103708, 88077, 103716, 103731, 103752, 90328, 103770, 103785, 92667, 103800, 103811,
    103827, 18150, 103853, 103865, 103879, 103897, 103915, 58412, 103929, 103946, 95610, 103956,
    103970, 90666, 49729, 103994, 104000, 24914, 74285, 104020, 104047, 90891, 45401, 104063,
    19541, 101600, 104069, 104091, 104105, 74464, 104120, 74491, 101670, 45648, 58926]
private theorem eq10 : m2 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [8086]
private theorem eq11 : m10 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 8, -1) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [8086]
private theorem eq12 : m10 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (3, 8, -3) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [27330, 25577, 51689, 27327, 35585, 39176, 35131, 82204, 35522, 70210, 25799, 32865, 51637,
    8239, 8171, 33440, 25585, 104140, 35904, 100243, 48486, 27368, 20394, 21103, 32686, 45769,
    70091, 51850, 59882, 9483, 104151, 85185, 86848, 101717, 86267, 85340, 9245, 85535, 45983,
    39806, 21571, 55791, 91181, 45820, 47414, 93404, 47438, 35940, 27740, 91501, 25759, 100311,
    104175, 100462, 104178, 82307, 104207, 51891, 81951, 27400, 48062, 104217, 842, 33666, 93424,
    52242, 48110, 81998, 100651, 71445, 10593, 54550, 100559, 104226, 100788, 22569, 86896,
    102104, 93707, 77570, 104246, 102139, 102154, 13627, 34388, 104261, 102197, 83360, 101075,
    101114, 104274, 104296, 104312, 65319, 104324, 102482, 104346, 104358, 104373, 102506, 101326,
    104390, 104409, 101490, 102285, 101593]
private theorem eq13 : m10 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 8, -3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [8086]
private theorem eq14 : m10 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (1, 8, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [35090, 81875, 74513, 47074, 92291, 27327, 92364, 8303, 47122, 27469, 100216, 51762, 59053,
    28337, 35131, 51637, 51689, 35522, 20349, 91136, 85185, 95832, 460, 59135, 51850, 49490,
    95817, 91181, 91167, 51891, 79254, 36465, 93316, 104421, 28596, 104435, 102325, 104461, 45769,
    45791, 100359, 39813, 104469, 104486, 92424, 93339, 52260, 81957, 95190, 104507, 59847, 52741,
    9334, 104521, 80495, 103115, 102759, 104539, 59156, 48062, 93373, 93004, 70466, 39736, 21571,
    48110, 47716, 33971, 103082, 39587, 47327, 85340, 9245, 92454, 75996, 52835, 91485, 1608,
    46211, 52564, 93424, 50893, 47285, 52590, 91298, 96195, 27740, 104217, 52776, 91196, 60347,
    52364, 85552, 47414, 39869, 9133, 91501, 104547, 102033, 101704, 92498, 100493, 86244, 29281,
    100335, 55791, 101717, 54606, 95260, 100415, 60479, 48551, 70775, 74819, 96050, 91526, 72392,
    87188, 60551, 92514, 85708, 81998, 104569, 91263, 48611, 104582, 34064, 55798, 45806, 93382,
    104594, 1116, 70675, 92480, 82242, 104622, 46274, 45825, 104638, 1766, 104644, 104226, 86267,
    104669, 54669, 29308, 71741, 100750, 71946, 45917, 104677, 104696, 80652, 48860, 104709,
    96991, 100788, 100808, 11994, 104726, 62086, 104736, 72023, 100832, 63136, 93634, 100862,
    86917, 100876, 3759, 82029, 104755, 72091, 104780, 104797, 82307, 77570, 63316, 50237, 103405,
    55391, 56027, 104802, 72871, 22712, 104821, 102113, 81103, 104838, 77717, 104860, 86633,
    104872, 97519, 41781, 71575, 104882, 104903, 82514, 46473, 104919, 103024, 103044, 104928,
    96806, 96823, 100994, 104956, 97670, 97694, 101034, 22901, 95398, 47821, 54203, 83939, 102197,
    83360, 95333, 104969, 93617, 95550, 104982, 104998, 105022, 105039, 97072, 105051, 93466,
    105071, 54878, 54910, 53794, 86896, 105083, 48899, 3685, 54914, 105095, 86493, 100887, 41347,
    105105, 41736, 93670, 37462, 80696, 102104, 91679, 105130, 105146, 2730, 105160, 103353,
    93707, 105172, 105196, 55223, 105206, 87283, 105216, 46381, 105240, 105251, 50240, 105271,
    48993, 51231, 21999, 96638, 104246, 105285, 72923, 72932, 103008, 103471, 97409, 102154,
    100970, 105300, 105325, 105343, 105352, 96702, 87065, 105369, 104207, 71167, 103499, 105382,
    105397, 105413, 93799, 103513, 105433, 100689, 93533, 93816, 105447, 96885, 96911, 105459,
    55620, 103549, 105475, 87409, 64184, 87429, 105491, 105515, 105531, 105545, 105553, 93919,
    105568, 105595, 105612, 105631, 105645, 105648, 93934, 105665, 73198, 105692, 105696, 105721,
    98012, 105741, 105756, 105769, 105788, 105801, 105818, 105837, 105854, 103645, 105858, 105880,
    105903, 102222, 104274, 105908, 105925, 103657, 105944, 98272, 105963, 105976, 105997, 106015,
    106031, 106044, 106054, 106075, 98411, 106090, 106105, 106119, 106130, 106144, 106161, 106187,
    106203, 106213, 5742, 106238, 106251, 106269, 106283, 106290, 106318, 98648, 106328, 106338,
    106364, 106371, 87917, 65771, 102482, 93953, 106391, 106406, 106431, 47541, 106441, 102253,
    106452, 106474, 106489, 106501, 92645, 106523, 106536, 98900, 106558, 106564, 101195, 106583,
    106603, 106615, 106628, 106645, 90353, 92667, 106661, 38393, 106684, 90426, 81705, 99018,
    58236, 103811, 101287, 106702, 103827, 106716, 106731, 102506, 106738, 106764, 102521, 68789,
    106781, 106797, 104390, 58486, 106806, 106826, 106836, 106854, 99345, 106869, 106883, 99405,
    69042, 106905, 106920, 106941, 106954, 106971, 103994, 90755, 104000, 101420, 106989, 107002,
    107010, 107032, 107050, 49322]
private theorem eq15c0 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [107066, 107073, 107088, 101505, 46913, 74285, 102285, 107119, 107126, 104020, 107145, 107162,
    107170, 107197, 107205, 99833, 101546, 101593, 107227, 107239, 19650, 107258, 107277, 107294,
    107299, 107317, 107329, 69623, 107346, 107363, 45521, 107382, 107401, 107421, 100149, 45648,
    107434]
private theorem eq15c450 : m15c0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [25232, 25262, 35557, 47165, 75900, 25504, 48382, 95801, 92323, 70210, 25799, 51629, 291,
    107446, 107462, 94173, 742, 27504, 420, 82204, 31767, 35852, 95844, 25613, 82211, 20691, 8542,
    49548, 104151, 107476, 75974, 107493, 52242, 93404, 52857, 39786, 9755, 51877, 102721, 102406,
    103094, 107513, 8412, 102645, 102372, 102905, 85369, 1586, 85570, 1497, 100434, 85481, 107531,
    60314, 104175, 100291, 72479, 81951, 27368, 93355, 94594, 59750, 21687, 85627, 85596, 859,
    95910, 4791, 60900, 107537, 45902, 102592, 39544, 39688, 76006, 85449, 25860, 74741, 107564,
    95990, 38747, 33666, 102862, 107577, 80580, 107587, 1027, 96190, 92406, 45923, 27400, 77823,
    1279, 102359, 92805, 102826, 102843, 48524, 80420, 107604, 92557, 107630, 54550, 102799,
    47484, 107639, 71060, 102664, 10104, 3262, 46080, 91571, 40221, 86848, 97089, 107655, 107674,
    80985, 103425, 107688, 107704, 41447, 107717, 107737, 86673, 96757, 96769, 101015, 107754,
    96043, 95978, 102615, 96137, 54655, 95348, 107771, 97070, 107777, 103211, 41289, 72077,
    107792, 97224, 102416, 87240, 92607, 107812, 96476, 100921, 101807, 107833, 93500, 96511,
    22604, 103322, 86984, 3935, 55976, 107847, 3955, 96525, 41428, 107862, 102446, 103368, 26806,
    107887, 81009, 81036, 107896, 107912, 107924, 107944, 72856, 107953, 107983, 96601, 4993,
    50101, 96641, 12441, 107989, 108009, 108018, 63953, 61762, 41000, 108042, 97610, 93787, 97624,
    108048, 96835, 108067, 77785, 97740, 81193, 97861, 108094, 23788, 41851, 94272, 98065, 73283,
    98139, 5309, 108101, 51243, 108123, 108136, 108147, 108169, 108185, 104312, 47530, 108203,
    42297, 108214, 108232, 65319, 98546, 108252, 98562, 108264, 108282, 108302, 65556, 42474,
    87896, 108305, 108330, 104324, 108344, 24106, 108361, 24113, 108375, 88129, 6015, 34866,
    58298, 18205, 108390, 58414, 99208, 81722, 108402, 99548, 108427, 108446, 108448, 108466,
    108489, 90891, 45401, 108504, 108525, 108533, 45596, 108546]
private theorem eq16 : m15 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat := [8087]
private theorem eq17 : m16 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [45683, 39176, 200, 75822, 82224, 25577, 35549, 28355, 81914, 20579, 28438, 35904, 228, 49454,
    58970, 25585, 33440, 108573, 32865, 108578, 31703, 75849, 70091, 70590, 79839, 20394, 48040,
    395, 59882, 9483, 102342, 39360, 40458, 96100, 41185, 39533, 59772, 91326, 85535, 39806,
    71106, 4814, 45740, 48733, 92535, 48461, 46204, 47438, 82453, 48573, 25759, 102686, 108598,
    100559, 108611, 35714, 97502, 35214, 466, 93055, 31801, 96072, 819, 48577, 80531, 48543,
    52235, 96275, 3143, 100462, 21716, 60784, 35327, 100586, 96999, 108634, 97019, 48922, 29779,
    41409, 97337, 72200, 96613, 63562, 108644, 81173, 96916, 37153, 101075, 97900, 104296, 108671,
    98215, 108679, 108692, 98507, 98760, 103785, 18150, 104409, 99267, 101490, 108715, 99955,
    104069, 108731]
private theorem eq18 : m16 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [8087]
private theorem eq19 : m16 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [8087]
private theorem eq20 : m16 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [25232, 25262, 39176, 20191, 35557, 62, 45683, 35175, 82224, 25577, 75822, 75900, 48335, 25504,
    25585, 95801, 35904, 92323, 81914, 33440, 31703, 25838, 94173, 420, 32758, 75849, 108744,
    27504, 82204, 70278, 47196, 33468, 47696, 108578, 35852, 108766, 31767, 686, 47981, 28450,
    33614, 70590, 49548, 435, 8542, 108775, 100434, 80531, 79839, 59772, 36490, 108598, 52235,
    52242, 9281, 96094, 70091, 101692, 91312, 1497, 74741, 59882, 60314, 95910, 108792, 4791,
    51877, 8412, 70402, 25613, 93355, 92805, 46188, 47438, 48543, 33666, 60892, 107604, 80833,
    46031, 49487, 96176, 27400, 35256, 48461, 107493, 59750, 25759, 100291, 60356, 100462, 108804,
    21716, 60784, 108829, 92557, 3244, 100651, 100499, 108842, 100559, 47484, 96172, 100562,
    27368, 32782, 21354, 92535, 52857, 48466, 48524, 100607, 100622, 46256, 77410, 1982, 95327,
    40221, 108859, 100586, 22569, 87276, 107957, 108878, 72200, 97648, 100704, 108884, 45820,
    70875, 93055, 31801, 93404, 76006, 108896, 41637, 46080, 29619, 96383, 55840, 108926, 97051,
    108943, 48922, 62221, 93688, 93500, 86577, 96511, 22604, 47791, 3935, 97286, 3959, 63844,
    36174, 96525, 103368, 108954, 26806, 81009, 63329, 13905, 108961, 61691, 96601, 4993, 50101,
    96613, 108977, 41447, 96641, 108994, 13505, 41000, 86673, 41052, 96835, 108067, 96875, 72354,
    102182, 32426, 77785, 91757, 29992, 101062, 101075, 109008, 23760, 109036, 32128, 101102,
    82049, 23788, 109051, 97920, 41855, 109061, 94272, 109085, 98093, 109093, 109107, 46537,
    42112, 108671, 109122, 109147, 109159, 109171, 109195, 109207, 65319, 109230, 98582, 109233,
    108305, 98760, 101177, 98779, 109257, 109274, 109281, 24106, 108375, 81722, 109310, 109320,
    101439, 101481, 101490, 108715, 109342, 69424, 101560, 100202]
private theorem eq21 : m15 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [48382, 70210, 291, 20579, 35549, 8237, 228, 25799, 27442, 47165, 49452, 200, 28355, 95844,
    20691, 48040, 104151, 395, 102406, 20978, 9556, 80580, 20647, 45740, 466, 102645, 8439, 45923,
    100349, 52725, 9755, 109355, 96100, 20257, 819, 859, 9483, 60900, 4814, 96137, 86848, 81951,
    39360, 29410, 102359, 48577, 71106, 61888, 54550, 35327, 95348, 108634, 97019, 35714, 63776,
    101807, 55976, 40672, 97337, 102446, 62374, 103425, 108042, 101015, 96916, 97900, 109361,
    109387, 47530, 98507, 98600, 14900, 109402, 109408, 6015, 18150, 99263, 108406, 45401, 99955,
    100060]
private theorem eq22 : m21 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [27247, 47584, 291, 35549, 8237, 48382, 49452, 32686, 47165, 200, 8637, 47094, 35145, 28355,
    228, 20803, 70288, 59324, 49464, 93278, 20352, 92785, 35585, 20257, 27442, 45740, 48040, 395,
    100349, 52725, 819, 9556, 9344, 4814, 20647, 8439, 48577, 9755, 96100, 26051, 49554, 82272,
    76864, 59856, 28801, 28941, 9483, 109435, 96144, 109444, 108634, 97019, 96416, 35714, 63776,
    12270, 40672, 97337, 62374, 55332, 109470, 109478, 109494, 101015, 96916, 97900, 87689,
    109361, 109387, 109516, 14900, 109402, 101862, 109526, 18150, 99263, 69681, 100060, 102311]
private theorem eq23 : m21 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20102, 25429, 27247, 74691, 32240, 8237, 49454, 47094, 33515, 58971, 35145, 28355, 59264,
    84822, 20647, 92785, 80479, 27442, 20352, 70171, 48040, 45923, 100349, 52765, 11272, 81951,
    8439, 26051, 9483, 60522, 96100, 96137, 41246, 54550, 109538, 91742, 82784, 9515, 76840,
    60139, 82272, 28801, 28941, 109553, 87200, 109577, 86848, 109593, 40672, 102446, 62374,
    109470, 55374, 40834, 78211, 93504, 95380, 87109, 55708, 71649, 109613, 109626, 82097, 109641,
    109361, 109660, 109673, 109682, 109516, 109709, 88004, 109722, 6015, 18150, 109740, 109750,
    80195, 102311]
private theorem eq24 : m21 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [8087]
private theorem eq25 : m21 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [8087]
private theorem eq26 : m15 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [8087]
private theorem eq27 : m15 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-3, 4, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [8087]
private theorem eq28 : m0 ||| fastAccum 7395 maskTab 15 pool (0, 1, 3) (-1, 2, 1) (1, 0, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R00.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq1
    sp1
private theorem done3 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,4,-1) (1,0,1) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,4,-3) (1,0,1) R00.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done6 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done5 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,4,-3) (1,0,1) R00.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (0,1,3) (3,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done10 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,4,-1) (1,0,1) R00.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 17 29 dirs17 dirs29 (0,1,3) (1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,4,-1) (1,0,1) R00.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,4,-3) (1,0,1) R00.union m15 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,4,-3) (1,0,1) R00.union m15 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (0,1,3) (-3,4,-1) (1,0,1) R00.union m15 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done15 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done27
private theorem done28 : Certified 17 29 dirs17 dirs29 (0,1,3) (-1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done0 : Certified 17 29 dirs17 dirs29 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done15
    done28

theorem complete : Certified 17 29 dirs17 dirs29 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo3.R00.PosY
