/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R00Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R00.PosY
/-- Packed bitset 0 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask0 : Nat := sunMask% [
  "7777f77f7f7f777f7g19/777f7fffffff77777f777f777ffff77777f7f7f777777777777f7777f7777777f",
  "77f7777777f77g12/777777fffffff7777f66f6f66ff66e667f66eefefeffffff6676f6ffffff667667667",
  "67e6f776666ff666ff6f666f666667f666f766666f6e76776766ff6f6667f76g12/667666fffffff67666f",
  "66ff6g13/eeg10/e7ff6ff6fe7f66f67f67f6ef76f66f6fffef77ffff6ff66f6ef67f6ff66ffff77f66f76",
  "ff6f76feeffeg13/6ef66fffffff76f7e6f6ef76f6e6e6f6f6g19/6f6e6f6f7e67ff7e6e7f6f666fff6eff",
  "ffff6ffe766f6ee67f6e666ffe676ffef66f6e766f6f76g12/6fee6f7f7f777f7f7feefffe66f66e66ff6f",
  "eefefeffffff66f6f7effeef66f67766f66ff7f76e6eff66fffffffff77766f67e66f66667f667f6f676ef",
  "fefe66f676g12/effeeeffffff66f666efeefeffffff66eff6eeeffeffffff7666ff66666766666f66766e",
  "677f7766ff667777f766f66666666666ff6677f7f76667f66f6676f66676g12/666666f7f777e6e66eefee",
  "feeeefeeeeffeeg12/effefeeeeeeffeeeefeefeeeefefeeeeffeeeffefeeefeeeffffffefeeeeffffffee",
  "eefeefeeffeeeefeg13/eeeeeffffffeeffee6666f766666fffffffeeeeffffffff7f77f766f66766e7676",
  "6f66f676767f6ff67677efff6f66766676766666fffffffeeeeffff6ff76fe677g12/77f777f7f77766666",
  "7f777f7e6f77ee66f76efeffeffffffe667f6e667f7e66777f7ff7fe76776e6ff76f77ffef6f776e66ff6f",
  "77f77e6f777e66f76ef6776ee6777g12/e66f76ff7f77e667767777f777777g31/77777777f77f77777f77",
  "ff777f77f7f7f777777777f7f77777f7777777f77f7777777777g12/777f777777f7f77777f777f7f7ff7f",
  "f77f77g14/7ff7f77777ff7777fffffffff777f7ff77f777f7f7f777f77ff7ff7777f7f777ff7777ff777f",
  "f77777g19/77777f7777766eeff66e66f77ffffeeeeffffffff7ee6ff66e66f66e66feff6ef67f76f76ff6",
  "f6ff6ff6ef66f66f76f66ee6fffffff66f6ff6fe67f77f77g13/e6e66f7ff7ff66ff6f6666ff6f66fe676f",
  "66eeeefeffffff6e66f6f67e67666f67ffffff67776666ff6e677ef666f6666666666f66666fff67666676",
  "6f6776777777g12/66766677f7f7ffffff7ff7f77ff77f7ffff7g12/7ff7f7ffffff7ff7777ff7ffffff7f",
  "7fff7f7ff7f77ff7777fff7f7ff77f7ff777ffffff7ff7777ff777g12/7ff777g13/7f7f7ff777ff7ff77g",
  "13/777f7f7ff7ff77777f7777ff7f777ffff77f7f7f7f7f777f77777ff7f77f7f77ff7f777ff7777f77777",
  "g13/77777f77777f777776666f766667f666fefeeeeffffffff666ff7eeefefe7666766766fffffff66ff6",
  "ff777f766f6676f6e6feefeef66ff67666ff76f66f7g18/66666f7777776666677666fff6676ff77f7g14/",
  "6f6fffefeef7f667f76766f77f76f7eff6f7f76g14/7666eff6f76g13/76f67g13/76ee6ff7777f76666f6",
  "666f76667ee6f6fe6eeeefeffffff6666f76666efeeefef6676ee6767e666ffe67ff6f667f6eeeeeeee666",
  "6f677f7f77777ff7f7ff7fe66f6g12/6e6fe67777f7e766e6fffffff7e7fe776ff6g12/7766fe7766f7f76",
  "6ffffffff7777f677fff67776f67ff6f6777fff7766fffffeff776ef67f66f77766f6g12/7766f67f7ff77",
  "7fffe66f6f6g24/66f6f666f767eefeef66f6ee67f7f666ff66f7f6f666f66666f66677f77766f6ff66f67",
  "66ff67666f776g12/76f666f7f77fe6f7667777f7ffffff777f77g12/7777f77777f7f777777f777f77f77",
  "777fff777f7f7f7f7f7777f777f777777f777ffffff7f7777777f77g12/77f7f77777777777f7ffffff666",
  "76e676f6eg12/7777f766676766677766777e676766ffffff6f77f6f6f76666ff6666676667ff6776677e6",
  "f67f6777777g12/6667f7777777e67766676ff7ffffffefeff7efeeffffffff6f6ff767666767f7676f766",
  "f67677767ff676f76f767f66767766f67766767ff6767667f6f6e77776677g12/efeeef7777777777f766e",
  "6f666e6ee67efefeeeefeffffff66e6f66fefe7eeeeef66f6efe7e7e6f6ffe66ffff666f6e7e6f6e666f6e",
  "666f6e766e6f76fe6f66fe6f6g12/66e6e6ffffff66efefffffffeeeeee66ef67eeeefeffffff6666f6666",
  "667f66e67667f6eefefee77ff77ff76f666f6f666e66666666666f66f6666766f66f66666f6g12/7e66667",
  "ff777fe666f776ff6676f6fffffffefeffeffffff676ff6676f77676f67777f7fe76f6667ff666f7ff667f",
  "f6f676f66776f666fff67676f76ff7f776f6f7eg12/776f66f77f77676f667f67f676efee766fe6feeffef",
  "fffff7767f77e67e77767f77677ef7777e67effe67777ffffffff7777f7f66fe676f7e77f77f77ff7f7fee",
  "ffeg12/76f7e677f7f77667e67667f6f667fe6e6fe6g12/6667f66667e77777f766f7ee6767e666fff66f7",
  "7f66ff7e66667e66677e666ffe76ee7f7ffffff7f67f6g12/6667e67f77ff6667ff66e6f66676eeeeefeef",
  "eeefeffffff6666f6666fe76666e76676eef7efeef6ffe66776f666f6f676f6e6f6e6ef66f6f766e6f67f6",
  "6f666f6g14/66fee67ff7ffffffff77f7f7f6677eeeeffeg12/e6f7fe666f7766f777677f7e67777666ff7",
  "67777ff6ff7776667f6777777f6f77766f7766f6f76g18/7667767777776f6776"]

/-- Packed bitset 1 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask1 : Nat := sunMask% [
  "7777f77f777f777f7g19/777f7fffffff77777f7777777ffff77777f7f7f777777777777f7777f77777777",
  "77f7777777f77g12/777777fffffff7777f66f6f66ff66e667f66eefefeffffff6676f6ffffff667667667",
  "67e6f776666ff6667f6f666f666667f666f766666f6676676766ff6f6667f76g12/667666fffffff67666f",
  "66ff6g13/eeg10/66ff6ff6f67f66f67f67f6ef76f66f6fff6f77ffff6ff66f66f67f6ff66f7ff77f66f76",
  "ff6f76feeffeg13/66f66fffffff66f766f6ef76f6e6e6f6f6g19/6f6e676f6e67ff7e6e6f6f666fff66ff",
  "ffff6ffe766f6e666f6e666ffe676ffef66f6e766f6f76g12/6f6e6f7f7f777f7f7feefefe66f66e66ff6f",
  "eefefeffffff66f6f7effeef66f66766f66ff7f76666ff66fffffffff77766f67666f66666f667f6f676ef",
  "fefe66f676g12/effeeeffffff66f666efeefeffffff666ff6eeeffeffffff6666ff66666766666766766e",
  "67677766ff667777f766f66666666666ff6677f7776666766f6676f66676g12/66666677f777666666efee",
  "feeeefeeeeffeeg12/eefefeeeeeeffeeeefeefeeeefefeeeeffeeeffefeeefeeeffffffeeeeeeffffffee",
  "eefeefeeffeeeefeg12/eeeeeeffffffeeefee6666f766666fffffffeeeeffffffff7f77f766f667666667",
  "66766f676767f6ff676776fff6f667666667666667ffffffeeeeffff6ff76f6677g12/77f777f777776666",
  "67f777f7e6f77ee66f76eeeffeffffffe667f6e667f7e66777f7ff7fe76776e6ff76f777f6f6f776e66776",
  "f77f77e6f777e66776ef6776e66777g12/e66f76ff7777e667767777f777777g31/77777777f77f7777777",
  "7ff777777f7f7f77777777777777777f7777777f77f7777777777g12/7777777777f7f77777f777f7f7777",
  "ff77f77g13/77ff7f77777ff7777fffffffff777f7ff77f777f7f7f777f777f7f77777f7f777ff7777ff77",
  "7ff77777g19/77777f7777766e6ff66e66f77ff7feeeeffffffff66e6ff66e66f66e66f6ff66f67f76f66f",
  "f6f67f6ff66f66f66f66f66e66fffffff66f67f6fe67f77f77g13/66e66f77f77f66ef6f6666ff6f66fe66",
  "6f66eeeefeffffff6666f6f66667666f67ffffff67676666ff666776f666f6666666666f66666fff676666",
  "766f6676777777g12/66666677f7f7ffffff7ff7f77ff77f7ffff7g12/7ff7f7ffffff7ff7777ff77f7fff",
  "777fff7f7ff7f77ff7777ff7777ff77f7ff777ffffff7ff7777ff777g12/7ff777g13/7f7f7f7777ff7ff7",
  "7g13/777f7f7777ff77777f7777ff7f777f7ff77f7f7f7f7f777f77777ff7777f7f777f7f777ff7777f777",
  "77g13/77777f77777f777776666f766666f666f67eeeeffffffff666ff7eeefef66666766766fffffff66f",
  "f6f6776f766f6676f6667eefeef66ff67666ff76f6677g18/66666f7777776666677666ff76666f777f7g1",
  "3/76f6fffefeef7f666f76766f77f76f76ff6f7f76g14/76666f76f66g13/76667g13/76666ff7777f7666",
  "6f6666f76666ee6f6fe6eeeefeffffff6666f76666efeeeeef6676ee6767e666ffe66ff6f666f6e6eeeeee",
  "6666f677f7f77777ff7f7ff7f666f6g12/666fe67777f76666e6ffffff7766fe776ff6g12/7766f67766f7",
  "f766f7ffffff7767f677fff67776f677f6f67777ff7766fffffeff7766f67f66f77766f6g12/7766f6777f",
  "f777fff666f6f6g24/66f6f666f667eefeef66f66e67f7f666ff66f7f6f666f66666f66677f77766f6f766",
  "f6766ff67666f676g12/66f666f7f77766f6667777f7ffffff777f77g12/7777f77777f77777777f777f77",
  "777777fff777f7f777f7f7777f777f777777f777ffffff7f7777777f77g12/7777f77777777777f7ffffff",
  "66676e666f66g12/7777f766676766676766777e676766ffffff6f77f6f6f76666ff6666676666f7676667",
  "766f6776777777g12/6667f77777776667666766f7ffffff676ff7efeeffffffff676ff767666767f6676f",
  "766f67677767ff676f76f767f66767666767666767ff676766776f6677676677g12/efeeef777777777777",
  "66e6f666e6ee66efefeeeefeffffff66e6f66fefe7eeeeef66f6ef67e7e6f6ffe66ffff666f6e766f6e666",
  "e6e666f6e766e6f76fe6f66fe6f6g12/66e6e6ffffff66efefffffffeeeeee666f67eeeefeffffff6666f6",
  "666667f66667667f6eefefee77ff77ff76f666f6f666666666666666f66f6666766f66f6666676g12/6666",
  "6677f777f6666f676ff6676f6fffffffefeffeffffff676ff6676f67676f67777f7f676f6667ff66677ff6",
  "67ff6f676f66676f6667ff67676f76ff7f776f6f76g12/676f66f77f77676f667f67f6766fee766fe6feef",
  "feffffff7667f77667e77667e77677ef7767e676ffe67777ffffffff7777f7766fe676f7e77f77f77ff7f7",
  "feeffeg12/76f7e67777f77667e66667f6f667fe666fe6g12/6667f66667e77777f766f7ee6767e666fff6",
  "6777f66ff7e66667e66667e666f7e76667f7ffffff6f67f6g12/6667e67f77f76667ff6666f66666eeeeef",
  "eefeeefeffffff6666f6666fe76666e76676eef76fe6f6ffe66776f666f6f666f6e6f666ef66f6f76666f6",
  "6f66f666f6g14/66f6e677f7ffffffff77f7f7f6677eeeeffeg12/66f7f666677766f777667f7e67677666",
  "ff767777f76ff7776667f6777777f6f77766f7766f6776g18/6667767777776f6776"]

/-- Packed bitset 2 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask2 : Nat := sunMask% [
  "g144/6ef6fffff67eg19/676feffffff76ffffff7e7f7fffff6fffeefffffeffffffff7f6e6f76feeefeff",
  "67767effffff7g30/ef66efeg29/e7fffff7ffff6ffffff7f6ef7g11/77g19/6eg14/7f7eg31/77ffe7fff",
  "f77f7f7fff7f7g19/7g13/7f7f7ffff77g35/7fffffff7f777f7ff7g18/7f7f7fffffffeefffeeef6fff6f",
  "f7g16/effeffefffffff7fffffff7fffffffff7g15/67efff6fff7f6fff6f67ffffeg20/eg17/effffefff",
  "ffffeeff6g13/66fffeefeff7f7fff7f7fff77fff7ffffff7777g10/e6e6fffffff7f7ff6677fefffff7ff",
  "77f7g12/efeffefffffff6e6feg13/effeg20/eg14/eg33/efeffffffffeg30/efeffffffffeffeffeeff7",
  "ffff7g21/7ffffffff7f6eg20/7g16/77ff6f7g15/7ff7g31/6ef7fffffffeg25/effeeg28/efffffeg24/",
  "effffeeffffeg18/effffeffffffefffff7ff7f77f77g32/7f7ff77fff7g13/7f77f7ffffffff77f7fffff",
  "ffff7ff7f7ff7g38/777ffffffff7ff7fffff7g20/77fffff7g35/7g23/7f7g27/7g40/efefffefffffeff",
  "fffffeeg11/effffeg17/eeffffffffeg32/eg11/eg145/7ff7f77g26/7ffffffff7fffff7g11/7fffff7f",
  "f7f7g15/77ffff7g12/777g467/effeffeefffeg24/eefeg44/effeg53/eeeffffffffeffeff7ff6g23/7g",
  "17/7fffff6g14/7fffffeg26/7g29/efff6f6g27/efffffff7fffffffffeeeg15/6f6fffffffff666ffff7",
  "7fff7fffff676fff67g23/eeffff7fffff7ffff7f7fffffff77f7g14/777f7777fffff7ff77f7f7ff7fff7",
  "fffffff7f7f7g12/7f777ff7g12/7f777f7ff7g18/7f7fff77f7ffffffff6eff7ef7ff6eg17/766fff7fef",
  "fff7fff7eg12/7ffff6g10/667ffff6efffef76ff7eeffffeg18/efffff7fff7ff7ff7f6feg11/eg17/7ff",
  "f677efff7ffffff7eef77g10/6f7eg10/7fff6f76eff7ffef67767feffe7f7ff7g14/efefefffff7f7777f",
  "fffeefeeefefeffefeg26/eeg21/effffefffffffffeeeeffefefeffffefffffeffffeg20/effeffffffef",
  "efeg151/67g23/76ffe777ff7ffffffff7ffff7fff76fffffff7ff6ffffffffeff77ffff6g38/effeg14/e",
  "7fffeeffeg19/7f7f7fe7ff7ff6ff7ff7feff7ffffffffe6g14/77f7ff6fe6fff7effff7f7fff7g33/767e",
  "g12/effffeeg18/eg15/efffffffefffffeffffeg16/efefffefeg41/eg11/7f77g22/67ffff7fffffefff",
  "7f7g13/ef7g14/7efffefeffff7ff7fffffff7fff7ff7g18/eg16/7f7f6677efefffeg19/77ff7f6fff7g1",
  "9/7f7g11/7f6g13/6f776ff7f77g20/effeffffffffeffe"]

/-- Packed bitset 3 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask3 : Nat := sunMask% [
  "g144/6effffffff7g21/77g16/7fffffffffefffeg25/eefffffffeg42/7g33/7g10/7ffffff7f6g14/7g3",
  "6/7f7g33/7fff7ffff77f7f7fff7f7g33/7g53/7f777f7g21/7f7f7ffffffffefffffff6fffeg25/eg53/e",
  "g50/eg13/eff7g14/7fffeg29/7f7g38/7ff7g15/efeg11/eg19/eg20/eg14/eg44/eg41/eg184/eg65/eg",
  "23/eg22/77g35/7ffff77g17/7f77g84/7fffff7g20/7g96/7g297/7ffff7g36/7fffff7g17/7ff7g36/7f",
  "7g619/efffff7g170/7g63/77g29/7fffff7g151/6fff7ff7ff7g19/eefffffeffff7fff7g13/7g23/efff",
  "effeffffeg23/efffff7fff7g157/effeffffeg28/eg47/effffeg31/eg11/efeg151/6g29/7ffff7g18/e",
  "fffffff7g77/efffffeg22/7fffffffff7fffff7ff7feg41/eg10/7g33/777g18/eg73/efffffeg41/eg11",
  "/7ff7g22/77g14/7g17/7g37/7g47/ef7g93/7f7g21/eg11/efff"]

/-- Packed bitset 4 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask4 : Nat := sunMask% [
  "g144/6eg29/777g16/7fff7fffffefffeg32/7767g38/efe6g33/7g10/7ffffff7f6ff7g11/77g70/7ffff",
  "7ffff77fffffff7g35/7fff7ffff7g36/7g11/7f7ff7g18/7f7g10/efffffefffffeg25/efffffff7fffff",
  "ff7g49/eg70/7g11/7g14/7g38/7g11/7ff7g43/eg23/eg14/eg44/eg30/efeffffffffeg14/7g30/7f7g1",
  "36/eg65/eg23/eg61/7g23/77g28/7g52/7ff7fffff7g20/7g96/7g880/eg29/eg114/efffff7g228/77g4",
  "1/7ffffff7fffffff77f7g15/77f777ffffff7ff77f7g16/7f7g38/7f7ff7g18/7f7g15/6eff7ff7g22/66",
  "g10/7fff7g13/7g29/76ff7g25/efffff7fff7ff7ff7f6feg11/eg17/7fffeffeg10/7g15/6f7eg29/effe",
  "ffefffff7g14/efeg11/7fffffffffeeffffffefeg27/eg21/eg35/eg25/eg190/77ffff7fff7g13/7fff7",
  "g86/effffeeg32/7ff6ff7ffffeg46/7f7g37/76feg17/eg19/eg29/eg29/eg41/eg11/7g25/77g14/7g17",
  "/7g85/ef7g26/7g29/7f7g27/6f77g39/efff"]

/-- Packed bitset 5 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask5 : Nat := sunMask% [
  "g320/7g10/7ffffff7f6eg13/77g19/6eg49/7fffe7ffff77fffffff7g21/7g13/7fff7g41/7g11/7f7ff7",
  "g18/7f7g10/efffffefeg23/efffffefffffff7fffffff7g25/efefffefffffefff6feg75/77fffffffff7",
  "fffff7f7fff77g10/7777g13/7fffffff7f7ff7777g10/77f7g25/7g17/eg38/eg44/eg32/effffffffeff",
  "efffeg40/6g38/7fff7f7g50/6ef7g36/eg35/eg29/efffffeg23/eg80/7g11/7g17/7g55/7fffff7g117/",
  "7g40/efffffefffffeffffffffeg11/effffeg27/eg32/eg744/eg140/effeff7ff7g62/7fffffeg26/7g1",
  "11/77fffff7g47/7g12/7fffffff77f7g15/77f777fffffffff77f7ffff7g13/7g16/777g19/7f7ff7g18/",
  "7f7fff77g10/6eff7efffffeg25/effff7fff7eg12/7ffffeg10/6efffffeefffef7eff7eeffffeg18/eff",
  "fff7fff7fffff7f7g13/eg17/7fff67feg10/7feg13/6f7eg10/7fffff76fff7ffeffffeffeffeg20/efef",
  "ffffff7ff77fffffeffeeefffeffefeg49/effffefffffffffeeefffffffeffffefffffeffffeg20/effeg",
  "162/6g25/6ffe7ffff7g18/eg10/effffffffeff7fffffeg38/effeg14/effffeeffeg19/7fff7fffff7g1",
  "0/eff7ffffffffeg15/7ff7ff6fefffffeffffff7g37/76feg12/effffeeg48/effffeg16/efefffeg43/e",
  "g11/7ff7g22/67g14/7f7g15/7g14/7efffefeffff7ff7g11/7ff7g18/eg18/7f7e77efeg23/7fff7fffff",
  "7g21/7g11/7f6g13/6f776g41/e"]

/-- Packed bitset 6 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask6 : Nat := sunMask% [
  "g145/7f7f7fffffff77f77g14/77f7fffffff7ff7ff777g21/7f777f77f77fffffff7f7fff77777fffffff",
  "77f77g26/7f77f6fff6g25/e7fffff7ff7f6ffe7f67ffeg11/ef77ffff7ff77f7ff7ffeff66fffffff67f7",
  "6ff7f7eg19/effeg11/7f6ffef76f6e6e6f6f6g19/6f7effffffefff7ffeg22/77efeefeffefeefffff77f",
  "fef66f6e7e7f7f77g12/efefef7f7f777f7f7fffffff76f66f77ff7g13/76f6fffffffffeff7776f7fffff",
  "fff7fffe6g12/76fffe7ef6f6fffeeff7f676ffffff7ff7g18/eeg24/7ffff7g12/7777ff7777f77fffff7",
  "777g15/77fffffffff77fff77ffff777f7f77ff7ff7f77fff777f7g21/7f7ffffffeffffeeeffeeeeffeeg",
  "12/effffeeeffffffffeffefffeffffffefffeeffffffeeffeeffffffeg12/effffeg24/efffeffffffeff",
  "fef76fef76667g26/66f6f776fff7g17/777fffff7f677f767f77f777g15/efff7ff777g24/7f6e77fff7f",
  "ffff77eff6ff7g14/67f6ff77f7fffff7g17/6ff7ffffff776ff6ff6ff7f77g10/76ffe77efff777g14/ef",
  "feff7f77ff6f7f77ffff7f7f7g31/77ff7f77g16/7f7ffff7ff7f777f7g13/777fff7f7f7f77ff7g19/7f7",
  "fffff7f7ffff7f7ffff7fff7f77g14/7ff7ff77f7g23/7ff7g11/7ff7fffffffff7f7ffffffff777g29/7f",
  "ffffff66feff77ff7f77g17/effff66f6fffeffefeff7ffffffff7fffefffffff6ef66ffeffef6efeeffff",
  "fff66g10/77f77g13/eeffef7fffff6fff7f7ff7fffffffff7eff6g15/7f7f6fff776ff67g18/77ffff66f",
  "6666ee6f6effeefffffff66e6766fe77f77f777g12/eeffee7ff7f7g294/66f6f7666effefefeg13/6e6ff",
  "feefffff7ff676677g16/7ffff7f777ffffffeefeeff6ffe7666fff6f6g21/eeefff7f77ff7f7f7777f7ff",
  "f6f76ff77g16/6f6fffefeff7fff7f7777ffffffff7fffef7f7g15/7e76eff6f7eg32/effefffffff7f7ff",
  "feffeffefffeeefffeeg12/effeffefffffffffeffffffeg10/efffffffeffefeffffffeffefeg61/7effe",
  "777ff7g18/777ff7g18/7ffff677ffff7ffff6777fff7feg11/effeff6fff777ff7g24/7g38/6ff7ff7g11",
  "/7g20/7ff6fffff66f7fff7f7g11/7ff67fffff7g17/effff77fffffff77f7f7ffffff777f77g12/7777f7",
  "7777f7f7ff777ff7g14/7ffffff7f7f7f77f777f7777g12/7f777ff77f77g18/7f77777f7ff7fffffffef7",
  "6ef7ff6eg13/7g11/efffff6f7feg19/7f766fffffffefffef7ffe7f6f77efff7fef7f777g13/effffffff",
  "77ffff6777g10/efeg15/6f7fff6777ffffffefef77ffffffff6fffef7f7fff6ff76fe77fffffffff67ffe",
  "f67677fffff7f77f7g14/efefff7f7f7fff7fffeefefeeefeeeefefeg13/eeeefefffffffeffeg17/effff",
  "fffeffeefeefeeeeefefeeeffefeeeeffefeefeg19/eefeeffffffffefeg151/efeg21/6f6ffe7f7ff7fff",
  "fff7f7fffffffff6g11/6fffff6ffff7fffffe6ffff76f6g29/effeff7ff7efeffffff7f6f6effeg19/7ff",
  "f7fe7ff7f7fff7f677g12/e6g13/777f7fe6fe6fff7e7ff77f7g25/effefffffffff6fef76f7f6fff7fe6e",
  "ffe6g12/66f7f6f6f7f777ffff66f7feffffff6ffff67fffff6ff7e6eeffee6ef7ef66fff7g30/eeffeeff",
  "ffff6fffffe6ffffe6f7efeeefeg13/ef67ffee7ffff6ffefe777g12/eff77fffe6fffff6f7effef7efeff",
  "7ffe6efffff67fff7g16/eeffeg13/7ff7f7f66f7eeeeffeg12/eefffe667ff77fff77g12/6ffff67fffff",
  "efffff6667f6fff777feffff66f77e6f7f7eg30/6f7f77"]

/-- Packed bitset 7 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask7 : Nat := sunMask% [
  "g320/7fffff7ffff7fffffffffeg13/77ffff7ff7g11/6eg17/eg41/7ffffffff7g23/7g71/7ff7g20/7ff",
  "fff7g10/6feg21/efeg12/7g36/efffefffffefffffe76g73/77fffffffff7g24/77g22/7f7ff7ff7g10/7",
  "7g32/eg12/eg35/eg10/eg11/eeffefffffffeg53/efffef7effff7ff7g26/6fffff76g22/77fffffff77f",
  "ffffff7f7g21/7ff7g28/6e7g12/eg23/eg29/eg35/effeffeg20/effeg80/7g11/7g17/7g41/7g13/7fff",
  "ff7g21/7g41/7g94/efffffefffffeffeg17/effffffffeffeg53/eg30/7g15/7f7f6fff776g23/7fffff6",
  "f767fff7f7effeffffffff6ff676eg10/7g18/7g299/effff7ffeeffffefeg15/eg13/7g37/effeefffffe",
  "fffffffeg25/efff7fffff7f7f7ffffffff7f77ff7g32/7g46/7g60/eeg21/eg12/eg17/eg87/effeff7ff",
  "7g23/7g23/6g11/7ff7fffffeg23/7ff7g63/6g47/66fffff7g16/eg24/efffff7g158/ef7eeffffeeg25/",
  "efffffffffeg21/7f7g11/effffeffffffefffffeg34/ef7g13/eg17/7fff677g21/efffef7f7fff7ff77f",
  "ff7g10/7ffef7f777fffffff7ff7g14/efefff7f7f7fff7fffffffffeeffeeffefeg14/eeefefffffffeff",
  "eg25/efffeffffeeeeffefefeffefefffffefeffeg20/effeg162/eg25/effe7f7ff7g18/6g22/7fffffef",
  "fffff6f7g29/effeg19/eeffeg19/7fff7fe7ff7fffffffeg14/e6g14/7ff7ff6fe6ffffefff7ff7g38/6f",
  "ef7efff7fff7feffffe6g19/6ffff77fffffeg10/6ffff7ffffff6fffe7fffffffff7efe6g34/efffeffff",
  "fff6fffffeefffff6f7eg21/67ffff7ffff6ffeg17/eff7ffffe6fffffff7efffffefeff7ffeg52/7f7ef7",
  "efeeffeg19/77ff7ffff7g33/67f6g15/77eg42/"]

/-- Packed bitset 8 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask8 : Nat := sunMask% [
  "ffffffeefefeg18/eefefeeffefeeeefeeeeefeeefefffeeeefeeefeeeeeeeefeeeefeeeeeeefeeeeffefe",
  "eeffffffeeeeeeg12/eeeefeefeeeeeeefee66e66effffff666f6effffff777f7f6666fe6f766f666f6f6f",
  "6f6f6666ff6f66ee667e6e66e76f6f666e6666fe66666ff6666effffff66666eg12/666efe6f6f6f6e6e6e",
  "eeeeeeg30/eefeeeeeefeeefefeeeeeeffeefeeeeefeefeeeeeffeeeefeeeeeefeeeeffeeeeeeeefeeeeee",
  "feg12/eeeeeeefeeeeeeefee76eee676efe6766fe6ffffff7f7ff7766ef6767eeffeefeefe7ffe766eff7e",
  "6ee6fefeff76eeeffeeefe766ff6f66eef766ee6ffeefe766ef6g12/77eee67f6ee6766ef666e6e766e66f",
  "efefeeffffff77ff77ffffff66f66666ef666eff7ef6e6ff6ee6e666f66fffffff66f66666e6e6f6e66f66",
  "e666feeeefeeeeeg13/6fee67ffeff677ff77f7f77777f7777f7f7g13/7777ff7777f77f7f777f7f7f7777",
  "ff7f77f777777fffffff7f7777ffffff77777f7777fffffffff77777g12/777f777fff77777f7766f66666",
  "e666e6ff66ffffff777ff7666ff7ffffff7f7f77eeefee6666ff6eeefe66766eeeefef6666ff6666666666",
  "6f767667feeeef666666g13/66e666f6e66666fe666ee6f7ff77f66ef6fffffff777f7f66f6ff66766f777",
  "fffffffff6766fffe76ef66f66f6ee66f66666f667e6fffeeef66666fffffff7f777g13/666e6f7f7f7ff6",
  "6e6f6fe67e6ff676g18/6ff6f66f76766fef76ffffff6f76ffef66f6ff767e6fe67fef66766f67766f6e7f",
  "effefeefeefe6ff677g12/6f6ef66f6e766f6f7ff6e6f6ffe7f6f76ffefffffff7fff7g13/66ff6fefffef",
  "67ffffe66f6f676feffeefff666fff6e6f7f666fffe7ef6fffffff666f7g13/77ff7ff6ef6f66ef677f7f7",
  "66f76666ef66ffffff777f776f67f66677e666ef66ef6f6f6667ff6e67e666776eeeefef666f667777776e",
  "776f7e6766eeefee6767f6g13/76f66efeffeeeffeeeffe66f7f77ff6ff6g14/efefef6f6e6e6ff66efff6",
  "ee7f6ffeef6efe6f66ef6f6efe6f766g12/e6f666fefeeee6f677g12/e6fe6g13/7ee66677f7f766eff6ff",
  "ffff77ff7766f7f666fe6666ef66feefee66f6ffffffff66f66e66e6ff77f77f6ff67666e66f66e666eeee",
  "ee66f666g18/6fef6666eff6feeeeefefefffeefeeg13/eeefffffeeefeefeffeefefffeefffeeeeffefee",
  "efefeefffeefefeeeeefeeeeffeeeeefeeeeefeeeeeg13/eeeeeffeeeefeeeefefeeefffffffefefeg13/e",
  "fefffeffeefefefefefefefeffefffffeffefffefefeeefeffeefeffeffefeeeg13/efeeeg13/efeeefefe",
  "eefffffff66e6f6f6e67e676f66ffffff777f776e66f66f7f6666ff666e6f7e6676ff6e66eeffffff6fe6f",
  "f6f666666666666666fffffffeeefef66666eg12/eeeeee6f6ee6666e6666f66766f667e7ff67ffffff77f",
  "f77eeffff66f66766ff776fff6fe6f6ff6ef6ef7ff76fffffff66f67766f6ef67f66f66f6ffefffef76f66",
  "7g12/eefeef6ffe6766ff6fffeeeefeeeeeffeffeg13/eeefefefefffeefeefeefeefeeeffffeeefffffff",
  "feeeefffeeeefeeffefeeeeffeeeeefeeeeeg19/eeeeefffeeeffeeee6ee6f66eeef66e6ff6ffffff7f7ff",
  "7ffffff6ef6f6ee6ff66f6ffe6e66ff7e66f6eefefe6fe6ffee66f66e66f66ef6ff6e66f6feeefeee66f6g",
  "12/6f7ef6ffeefe6e6ef6f6e67666e666666f66ffffff777f7766e6f7777777ffffffff6f6eeeeeff7f77f",
  "76676fe66f66f666666666667666f6ff7f666efeeefe76666g12/666f666f6f66666e6677f7776fe7f7666",
  "f67ffffff777f776ef7f7667767666f676f6ffff667ff7e67e766f76f66e76f66676f76676f66e76f66f7f",
  "7ffffff666767g12/6f6f676f6f6766ef676ee6ef6ee6666feff6ffffff7fff777feff7ffffff6eeff66fe",
  "f6e6ee6ff6eeee66ff66e6ee6ff6ee66e6ef66e6ee66feeefeeeeeeee7ff777g12/eeee666fee766efe666",
  "6eee666e6e6eeefeeg12/6e76f66676e6ffffff6f6feeffffff6e66e6667eee6ee6ff6666e66666fff666e",
  "f7666eeeeeeee66efe6g12/eeeeee6f6fe6e67ee6feeeeeeeefeeeeefeeg12/eeeefeffffffeeefeeeeefe",
  "feeefffeeeeefeffeeeeeeeefefeeeeeeeefefeefefeeefeeeeeeeeeeefeg13/eeeefeefeeeeffffff77f7",
  "7f66e6ef666f6g25/666f6ffe6f6f6666ff6e6fef66776f66ff6feeeeef66666f66666f7666effefeefe66",
  "66g13/666eef6f6e6f666e6ffeff66eeef66ee7f66g12/ee6ff6fe7fe7ffffffee6f6eee6fffee6feeg10/",
  "7feeff66eefffeef6f6fee7fffefeffeee6f66g12/ee6f66efef66ee6f7666eeef66eef6767feg13/777ff",
  "7f67ee6eeefefeeffee666eff6e6eee6e7efef6eeefeeeeee666fe66feeef6f6ee6eeeeeee66ee6g18/6f6",
  "ef6666eef66e76666e7f6666f66fffffff77f777777f766776e666f676e6f6ef667fffe77f766776e66ef6",
  "ff6f767e6676f666f6fffffffefffef66677g13/66ff6fef6f66666f67eeefee66e7e6666fe6g12/6767f6",
  "f67fe6e66fe66f6fee666fff6e67e66677ef66e7ff6667ee6667e66f67ef66ffe6efffee6667e6g12/ef6f",
  "e6ffffff67efe7eeefe6e7e7e6eeefe6fffffff77ff7e667f6e677f7ef6fe6eeffeee767ffee67eee6f7ee",
  "e6e7eff667f6eeefeeffffffe667e6eeefefe667eg14/77ff7efefefefefee"]

/-- Packed bitset 9 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask9 : Nat := sunMask% [
  "ffffffeefefeg18/eefefeeffeeeeeefeeeeefeeefefffeeeeeeeefeeeeeeeefeeeefeeeeeeefeeeeffefe",
  "eeffffffeeeeeeg12/eeeefeefeeeeeeeeee66e66effffff666f6effffff777f7f6666fe6f766f666f6f6e",
  "6f6f6666ff6f66ee66766e66e66f6f666e6666fe66666ff6666effffff66666eg12/666efe6f6f6f666e6e",
  "eeeeeeg30/eefeeeeeefeeeeefeeeeeeffeeeeeeeefeefeeeeefeeeeefeeeeeefeeeeffeeeeeeeefeeeeee",
  "eeg12/eeeeeeefeeeeeeefee76eee676efe6766fe6ffffff777ff7766ef6767eeffeefeefe6fee766eff7e",
  "6ee6fefeff76eeeffeeefe766ee6f66eef766ee6ffeeee766ef6g12/766ee67f6ee6766ef666e66766e66f",
  "efefeeffffff77ff77ffffff66f66666ef666eff6ef6e6ff6ee6e666f66fffffff66e66666e666f6e66f66",
  "e666feeeefeeeeeg13/6fee67ffeff677ff77f7f77777f777777f7g13/7777ff7777f77f7f777f7f7f7777",
  "ff7f77f777777fffffff777777ffffff77777f7777f7ffffff777777g12/777f777fff77777f7766e66666",
  "e66666ff66ffffff777ff7666ff7ffffff7f7f77eeefee6666ff6e66e666766eeeeeef6666ff6666666666",
  "6f666667eeeeef666666g13/66e666f6e66666e6666e66f7ff77f666f6fffffff777f7f66f6ff66766f777",
  "f7fffffff6666fffe66ef66766f66e66f66666f66666fffeeef66666fffffff7f777g13/666e6f7f7f7ff6",
  "6e6f6fe6766fe676g18/6ff6f66f76766f6f76ffffff6f66ff6f66f6ff767e6fe67f6f66766f66766f667f",
  "effefeefeefe6ff677g12/6f6ef66f6e766f6f7ff6e6f6ffe6f6f66ff6fffffff77ff7g13/66ff6fefffef",
  "66ffffe66f6f676fefeeefff666fff666f7f666fff666f6fffffff666f7g13/77ff7ff6ef6f66ef677f777",
  "66f766666f66ffffff777f776f67f6667766666f666f6f6f6667ff6e67e666776eeeefef666f6677777766",
  "676f666766eeefee6667f6g13/66f66efeffeeeffeeeff666f7f77fe6ff6g13/eefefee6f666e6ff66efff",
  "6ee6f6ffeef6efe6f66ee6f66fe6f666g12/e6f666fefeeee6f667g12/e6fe67g12/66e66677f7f766eff6",
  "ffffff77ff7766e6f666f66666ef666eef6e66f6ffffffff66f66e66e6ff77f77f6fe66666e66f66e666ee",
  "eeee66f666g18/6fee6666eff6feeeeefefeeffeefeeg13/eeefffefeeefeefeffeefeffeeefffeeeeffef",
  "eeefeeeefffeeeefeeeeefeeeeffeeeeefeeeeefeeeeeg13/eeeeeffeeeefeeeefefeeefffffffefefeg13",
  "/efefffeffeefefefefefefefeffeffefeeffeffeefefeeefeffeefefeeefefeeeg13/efeeeg13/efeeefe",
  "feeefffffff66e6f6f6e666666f66ffffff777f776666f66f7f6666ff666e6f6e6666ff6e66e6ffffff6fe",
  "6ff6f666666666666666fffffffeeefef666666g12/eeeeee6f6e66666e6666f66766f66766ff67ffffff7",
  "7ff77eefeff66f66766ff676eff6f66f6ff6ef6ef6ff66fffffff66f66766f66f66f66f66f6f7eefeef66f",
  "667g12/eefeef6ffe6766fe6fffeeeefeeeeefeeffeg13/eeefefefeeffeefeefeefeefeeeffffeeefffff",
  "fffeeeeffeeeeefeefeefeeeeffeeeeefeeeeeg19/eeeeefffeeeffeeee6ee6f66ee6f66e6ff6ffffff7f7",
  "ff7ffffff6e76f66e6ff66e6ffe6e66ff6e66f6eefefe6ee6ff6e66f66e66f66ef6ff6e66f6feeefe6e66f",
  "6g12/6f6ef6ffeefe6e6ef6f6e66666e666666f66ffffff777f776666f7777777ffffffff6f6eeeeeff7f7",
  "7f76676fe66f66f666666666667666f6ff6f666eeeeef666666g12/666e666f6f66666e6677f7776fe7f76",
  "66f67ffffff777f7766f7f7667767666f676f6ffff667ff6e67e766776f66e76f66676766676f66676f66f",
  "7f7ffffff666767g12/6f6f676f6f67666f676ee66f6ee6666eeff6ffffff7fff776eeff7ffffff6eef666",
  "fef6e6ee6ff6ee6e66ff66e6ee6ff6ee6666ee6666ee66feeeeeeeeeeee7ff777g12/6eee666fee666eee6",
  "666e6e666e6e6eeefeeg12/6666f66676e6ffffff6f6feeffffff6e66e66676ee66e6ef6666e66666fff66",
  "6ef6666e6eeeeee666fe6g12/eeeeee6f6ee6666ee6eeeeeeeeefeeeeefeeg12/eeeefeffffffeeefeeeee",
  "fefeeefffeeeeefeffeeeeeeeefefeeeeeeeefeeeefefeeefeeeeeeeeeeefeg13/eeeefeefeeeeffffff77",
  "f77f66e66f666f6g25/666f6ffe6f6f6666ff6e6fef66766f66ef6feeeeef66666f66666f66666ffeeeef6",
  "6666g13/666e6f6f6e6f666e6ffeef66eeef66ee6f66g12/ee6ff6ee7f67ffffffee6f6eee6fffee6fe6g1",
  "0/7feeff66eeffeeee6f6fee6fffeeeffeee6f66g12/ee6f66ef6f66ee6f7666eeef66eee6666feg13/777",
  "ff7f67ee6eeefefeeefee666eff6e6ee6667efef6eeefeeeeee666fe66f6eef6f6ee6eeeeee666ee6g18/6",
  "f6ef6666eef66e76666e7f6666f66fffffff77f777777f7667766666f676e6f6ef667fffe67f766776e66e",
  "76ff6f76766676f66676fffffffeeffef66676g13/66ff6f6f6f66666f67eeefee66e7e6666fe6g12/6667",
  "f6f67fe6666fe66e6fee666fff6e67e66677ef66e7ef6667e66667e66f67ef66f7e6efefee6667e6g12/6f",
  "6fe6ffffff666fe7e6e7e6e6e7e6e66fe6fffffff77ff7e667f6e677f7ef6fe6eeffeee667ffee67e6e6f7",
  "eee6e7efe667f6eeefeeffffffe667e6eeefefe667eg14/77ff7ef6fefefefee"]

/-- Packed bitset 10 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask10 : Nat := sunMask% [
  "g145/efeg10/efeeg13/eeefefffffffeefeg20/effeefeffeffffffffeeefefeeeefffeefeg25/eeefeff",
  "fffffeeeeeeefeg32/effefeeeffffeffffeg12/eeg16/eefefefefefffffefeeffffeg18/eefeffeffefe",
  "eefffeffefffffefeeff6fe6g14/eff6ff7eefffffeffffffeff6g23/eefeff6ff6ff6eeffffef6ffeefef",
  "f7ff7g14/eeefff7ee7ff6effe6efff66ef6g25/66ffe6e6ef7feeffffffeg21/effeeefeefe6feee6fefe",
  "e76g24/efeeeffffff7fffffffff7ff77ffff7f7g15/7777ff7777ff7f7fffffffff7f77fffffffff77fff",
  "ffffff7g11/7777ff7ff7fffffffff77g21/7ffffff7ffffefffffeeefeeeeffeeg12/efeg16/efffeg12/",
  "eeffeeeeefefefefffeeeg17/efeg20/eefeeefffeeefffeff7eeffffffffe6ff6g13/eefeffe6f66g13/e",
  "f67ffffffffe6ffeffff77fe76f6fe67g23/77g14/efffeffffffffe6e6ffff7ff6fff7eg18/6ff6f66f76",
  "766fef7g21/7ffeffefffff77f77f7f77ffeeffeffefeefeefe7ff7f7g12/efeefe6f7e76ef6f7ff6e7fff",
  "feffef7fffeg25/66ffffefffeff7g10/67ffefffffff766fffefefffeeefffffefffffffff7f7g22/7efe",
  "f66efefff7ff7fffff7fff7g13/7f77ff7f77ff7fff7g10/7g10/7fffffffff7f7f7fffffff7f7f7g49/ef",
  "fefff7ff7ff6ff6g14/efffef6f6efeeffefeffffeeff7ffffffffeeffeef6f7efe7f76eg12/effffeffff",
  "fff7f7g33/ee6ff77ffff67fff6g12/7ff7f766ff7666ef6ffffffeg12/66ffeef6e7ff77f77ffffffffee",
  "eefefeefeefffee77fff7g18/6ffff666fff6g288/e6e6fff6efffffefeg14/e6ff7ffffffefffefeeg28/",
  "7ff77f676f6766666fffffffefefef7777g14/eeeeef6ffee7666e67f7f7ff66ff6ff7g16/eeffffeefeff",
  "66ff7fffffffeff7ffffffff7fffefffffff67f77ff7f7ff67f66f6ffeffefffff77f7g14/eefeefffffff",
  "66g12/efeeffeffeg14/eefefffeffffefeffffffeffeg17/efefffffffffeffeg15/eg29/eeeg12/efeff",
  "e6f7ff6g18/7ffff7g12/6g11/effffe6fefffff7fff6fefff6fffff7ffff7ffeffeff7ff7g24/6ffff6g1",
  "45/7f7ffffffff777f77g12/7ff7f777777f777f7g10/7g14/77f7ff777f7f77777f7ff77ffff7f7ffffff",
  "f777f7g18/7f7f7777ff77fff7ff6effee6ffffeg12/7ffff7ffffffeeffffeffffe6ff7ffffffff7fffee",
  "6ef7ffffffff7efffe6ff6effffffeeffefe7ffff7g12/eeffeffffeff6efee6f7g11/eg17/e76fff776eg",
  "26/67feffee7fff77g10/e66efffe6ffffeefff7g17/eeeefff7feff67eeffeeeffeeefeeeeefeeg12/eee",
  "efeffffffeeefefeg17/efffefffffffefeeeefeeefefeefefefeffeefeeeeg19/eeefeeffeeeg12/efffe",
  "fffff6g53/efefffffeffefffff66fefff6g10/eeffff7g17/effeffe6g13/eeeffeg18/eeeffefe7ff7ff",
  "ffffeeffffef6g21/effff7eefffeef6fffeg29/eeeffefffff6ff7ff7efeeff66effe777g15/777ff7f67",
  "ef6efefefefffff6f6g16/7ffffffeeef666fe67fffff6feefeg30/6f7efe667eeff6f7ff77fffe7fffe6g",
  "12/77f7f776f7ef76fffffefffefff7ffffffff7effee7fffeff7f7eff6f7ef76g16/77f7g15/effffffff",
  "e676fff7eefffff6efef666feg13/6767ffff7fefe66fefefffff6f6fffffffff667fef66efff67f7ef777",
  "7ff6f67ef6g11/7777g33/eeffff7effefeeg22/67ff7ff6fefffffffff67fffffffff6ffeeffe7eff767f",
  "6feefeefffffffff7f6fffffff7f7g28/efee"]

/-- Packed bitset 11 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask11 : Nat := sunMask% [
  "g341/eg35/eg11/eg41/eg14/7g23/7g17/7g53/7ff7g20/7ff7ff7fffe6ffff6g29/efffefe7ffffeeg28",
  "/effffefffffffffeeffffe76g24/efffeg44/7g10/7g11/7g12/7g10/7g11/77f7ff7ff7g44/eg12/efff",
  "eg31/efffeg19/effeg53/eeffffffefffeffffefffffffff7ff7g20/6ff7g35/7fffff7fff7g53/6e7g12",
  "/eg23/effffffffeg56/efffffeg20/effeg13/efffffffffefffffeg31/efffeg14/7g11/76fffffffffe",
  "feg40/7g12/7g12/7g21/77g17/7g89/eg27/efffffefeeg35/eg70/eg13/7g15/7f7ffff777feg30/7ff7",
  "ff77g13/effefeeg10/7g18/7g299/e6fffff6efffffefeg15/eg16/eg28/7fff7fffefeff6e6efffffffe",
  "g25/efff7fffff6f6e6ff7f7fff7fffff7g43/7g33/7f7g17/7g43/eg21/efffffeg49/eg60/efeffeff7f",
  "f7g18/7g17/6g25/7fffffeg23/7ff7g24/6ffffeg145/7f7fffffffff77f77g15/7f77777g33/7f7ff7f7",
  "f7fff777f7ff7g16/7ff7g18/7f7ff77g11/6efffefffffeg17/7ffffffefffffeffffe7ff7g15/ef7g13/",
  "eeffeeffffffeeffefe7ffff7g12/efffefffffffeffeeef7g30/77fff777eg27/7ffffff7ffff7g11/efe",
  "ffff7g34/7fffff7g163/6g64/efffff66g16/efffff7g24/7g15/eg23/effeff7ff7g14/6g26/7fffffef",
  "feg35/effeg15/efffeeffeg19/77ff7fe7ef7ffeg41/6fe6g50/7eeff6f7fffffffeffffe6g19/6f7ef77",
  "fffffefffffff7g14/7fffeffff7fffff7ef76g46/7fffffeefffff6g24/67ffff7fefe7efffffffff6feg",
  "10/7ffff76fffffff7efffffff6fe7ff6g11/7ff7g39/7effefeeg22/77ff7g14/67fffffffff7fffffff7",
  "ffff67f6ffeffefffffffff7f6g38/effe"]

/-- Packed bitset 12 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask12 : Nat := sunMask% [
  "g144/e6g11/67f6eg20/7e6f67ff6fff7fff6f77ffeffffffffe7e77ff7f6f7f6eff76fefffffff7766g25",
  "/eg11/6e7e6eefeffeg30/efffeeefefefefefeeg12/effeffffffefffffffffefeefffffffffeeeg36/ef",
  "effeffffff7fffffff7ff7g18/7g13/7fffff7g39/7g11/7f7g21/7f7fff7f7ffff6fff7ffeffffffffeg2",
  "1/efff7eff7ffffffffeg24/ef6ffeefffffffff6fef7g32/effeg13/7g23/7f7g35/7g11/7f7g13/7f7g1",
  "1/7f7g25/7ffffeffffe77ff7ff6fff6g13/76ff7ffffff7f7fffeeffeeffffffeeefffeffffefeffeffff",
  "fffff6767fffffff67f67ffffff7f7ff7g14/efeeffefff667feeffefff7fff7fffff7g14/6feff77ff6f7",
  "77g11/effffeg11/eff6fffff6fff7e6g19/7g27/7ff6fe6fffffffeg26/efeeffefeefefffffffffeffff",
  "fefeffffffefeg30/effefeg18/efeffeffeefeeffffff6fffffffffef7fffeg25/7fffffefffefffffffe",
  "ffffff76feffffffff76g15/e7ffeg32/7efeg12/77ff7g25/777fff7fff7g31/7fff7g15/777g475/eg15",
  "/eg19/efffffefefefefefefeg11/efffffffffeffffeeg43/efffffffeeg153/7fffff7fffff7ff7g35/7",
  "ffff7g11/77g10/77g16/7g11/7g27/7fffffffffefefffeg21/efffefeg49/eg17/eg27/efeg12/eeeffe",
  "fe7ff6g18/6eg12/6ffe6ffffffeeffffffffeffffffef6fffffeff7g20/7ff7g175/7fff7g27/7f7777f7",
  "fff7f777f7g22/7ffff7f7f7fff777fffffff7ff7f7ffffffff7ff7g18/7f7fff7ffffffeffff6eff7efff",
  "ffeg17/7ffffff6ffff76fff7effffffeefffffff77efef7ff6ff76efffffeffffffeeffeefffeff7ff7f7",
  "g12/efffef7ffe7f6efe6ef7ffff66efffffeg16/e76ff677effffffffef6g15/ef7eff7ff7ffef6fffff6",
  "6fffffffffefeffeffeff7g23/7f7fffe67effffeffeeefffefeefeeg13/efefeffffffffefeffeefeffff",
  "ffffeefffeffefefeffffeffeeeg12/eeffefeffffeg18/efeffeffeefeg14/efffffff7g27/6f6fff6f6g",
  "15/777fffffefffeeffff666g10/efffffeffff77g23/e6fff6e6fffffffffeg23/6ffeff7ff7g14/6ffff",
  "feg20/7fffffeffffffff7g29/eg16/6effffeeffeg19/77ffff67ee6ffefeffeffeg33/6fefffffffff7f",
  "f7ffffffff7ff7g20/eefef66eeffffff7fffffeffffe6g18/efffeeffffffeffffffff7ffffffffeffffe",
  "ffffeffff7f7fff7eg22/7g14/efffeffffffeeg11/7g25/77ffff7fffffffff7f7fff7g14/7ff7ff7ffff",
  "f7g14/7g41/7fffffffeff6f7effefeefeg20/77ff7ffffe7ffffffff67fffefffffff7fefff7efff67f6f",
  "fefeefffffffef7e6g34/efffefef"]

/-- Packed bitset 13 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask13 : Nat := sunMask% [
  "g341/eg35/eg53/eg14/7g35/7g59/7g23/7fffff7ffff6g45/7g33/efefffefffffffff6fef7g73/7g37/",
  "7g27/7f7g11/7g27/7ffffeg12/efffeg30/eeffeeffffffeeffffeffffefeffefffffffffeg10/eg30/ef",
  "eeffffffeeffeeffefffffff7fffff7g20/7ff7ff7g17/eg14/7fffff7fff7f7g50/6ff7fffffffeg28/ee",
  "fffffefeg15/eg10/eg30/effffeg18/efeffeffffffeffffffeg15/eg31/efffeg14/76feffffffff76g1",
  "5/e7g83/7g826/7fffff7fffff7g38/7ffff7g11/7g41/7g27/7g37/efffffeg67/eg42/efefffff7ff6g1",
  "8/6g13/7fff7g25/7fffffeff7g20/7ff7g207/7f7777fffff7ff77f7g22/7g12/777g21/7ff7g18/7f7ff",
  "f7g11/6eff7ffffffeg17/7ffffffefffff6fff7eg15/7fefef7ffffff6efffffefffffffefffefffeff7f",
  "fff7g18/7fff7fffff7ff7g30/7fff677effffffffef7g15/ef7eff7ff7ffff7fffff76g11/effeffeff7g",
  "23/7f7fffe77effffefffeeffffffefeeg13/efefeffffffffefffffffeffffffffeffffeffffeffffffff",
  "feeeg12/eeffffeffffeg18/efeffeg93/efffffeeg16/eg70/effeff7ff7g41/7fffffeg38/eg17/effff",
  "eeg22/7fffffe7ee7ffefffffffeg33/6fefffffffff7g40/66eeg17/e6g18/efffefffffffeg17/effffe",
  "ffffeffff7f7fff7eg22/7g14/efffefffffffeg37/77ffff7fffffffff7f7g21/7ff7fffff7g14/7g55/e",
  "ffffeeg22/77ff7fffff7fffffffff7fffefffffff7fffff7fffff7f6ffeffefffffffef7f6g38/efff"]

/-- Packed bitset 14 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask14 : Nat := sunMask% [
  "g157/effeeg24/67g10/7ff7ffeg10/eg25/7f67g38/efe6efffffeg46/eeg89/effffff7g101/7g23/7g1",
  "2/effffffeg30/eg111/7g23/7g37/7g27/7g13/7f7g25/7fffffffffeg11/eg44/eg65/effeg11/effeff",
  "fffff7g20/7fffff7fffff7g17/eg74/7g42/eefffffefeg15/efeffffffffeg30/effffeg18/efeffefff",
  "fffeffffffeg15/eg31/efffefffffffefffffff6feg25/eg53/7g29/7g977/eg25/efffefeg67/eg43/ee",
  "ffffefffeg43/eeg230/7g27/7f777g10/7g64/7g18/7g17/7fff7ffffffeg17/7ffffff6ffff76fff7eg1",
  "7/eg29/effffff7ffff7g16/ef7fff7fffff7fffffff66g23/effff67feffffffffeg17/effeg27/efeffe",
  "ffeff7g29/e6feffffeffeeeffffffefeeg13/efefeffffffffeffffeffeg13/effffeg30/effffeg18/ef",
  "effeg111/eg41/eeg36/efffff7g109/eg31/ef7fffffffeffeg48/7g37/6feeg17/eeg18/eg11/eg17/eg",
  "83/7g26/7g14/7g47/7g41/7fffffffeff6ffeg28/7fff7fffff7g21/7g27/ef7f6g38/efef"]

/-- Packed bitset 15 in the quad geo8r00pos y certificate. -/
noncomputable def certificateQuadGeo8R00PosYMask15 : Nat := sunMask% [
  "g160/eeg21/eff67g10/7ff7g13/e77g25/eg42/7fefeg33/efffffffefffefffeeg12/eg83/7g101/7g23",
  "/7g162/7g25/7g35/7g27/7g41/7g10/7g10/eg14/eff7ffffff7fffffeffffeg47/7ffffff7ffff7g17/e",
  "ffeg19/7g20/7ffffffff6ff7g32/7g100/efeeffefeefeg26/eg30/effefeg18/effffeffeefefffffffe",
  "g15/eg31/eg19/6feg29/eg33/efeg582/eg41/efefffefffeg13/eg59/effffffffeg303/eg25/efffffe",
  "g67/eg42/efeg27/6g16/e7g234/7g33/77fff7g32/7g25/7f7g11/7g24/7g150/7ffff77g23/efeff6ffe",
  "ffffffffeg17/effeff7ff7g26/effeff7g23/7ffffff7g156/eg90/efffffeg29/eeg42/efffff7g141/e",
  "f7g59/7g11/7g21/efeg22/eeg18/efffefffffffeg17/eg70/eg39/7g38/7g23/7g41/7fffffffefffffe",
  "ffffeg27/7fffff7g21/7fefff7g21/effeeg34/efffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g4320/"])
private noncomputable def m2 : Nat := certificateQuadGeo8R00PosYMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo8R00PosYMask1
private noncomputable def m3 : Nat := (sunMask% ["g4320/"])
private noncomputable def m4 : Nat := (sunMask% ["g4320/"])
private noncomputable def m5 : Nat := certificateQuadGeo8R00PosYMask2
private noncomputable def m6 : Nat := (sunMask% ["g4320/"])
private noncomputable def m7 : Nat := certificateQuadGeo8R00PosYMask3
private noncomputable def m8 : Nat := certificateQuadGeo8R00PosYMask4
private noncomputable def m9 : Nat := certificateQuadGeo8R00PosYMask5
private noncomputable def m10 : Nat := certificateQuadGeo8R00PosYMask6
private noncomputable def m11 : Nat := (sunMask% ["g4320/"])
private noncomputable def m12 : Nat := (sunMask% ["g4320/"])
private noncomputable def m13 : Nat := certificateQuadGeo8R00PosYMask7
private noncomputable def m14 : Nat := (sunMask% ["g4320/"])
private noncomputable def m15 : Nat := certificateQuadGeo8R00PosYMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo8R00PosYMask9
private noncomputable def m16 : Nat := certificateQuadGeo8R00PosYMask10
private noncomputable def m17 : Nat := (sunMask% ["g4320/"])
private noncomputable def m18 : Nat := certificateQuadGeo8R00PosYMask11
private noncomputable def m19 : Nat := (sunMask% ["g4320/"])
private noncomputable def m20 : Nat := (sunMask% ["g4320/"])
private noncomputable def m21 : Nat := certificateQuadGeo8R00PosYMask12
private noncomputable def m22 : Nat := certificateQuadGeo8R00PosYMask13
private noncomputable def m23 : Nat := certificateQuadGeo8R00PosYMask14
private noncomputable def m24 : Nat := certificateQuadGeo8R00PosYMask15
private noncomputable def m25 : Nat := (sunMask% ["g4320/"])
private noncomputable def m26 : Nat := (sunMask% ["g4320/"])
private noncomputable def m27 : Nat := (sunMask% ["g4320/"])
private noncomputable def m28 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [9942]
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 24 30 m1 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [48098, 111267, 63064, 48121, 34337, 63099, 10105, 124483, 307, 129673, 103068, 10124, 34736,
    64542, 129681, 69763, 125492, 129702, 242, 34465, 10276, 64518, 26890, 10366, 44621, 379,
    34771, 129720, 61580, 129737, 61614, 482, 127379, 10609, 53438, 129757, 562, 590, 115493,
    45887, 27497, 125622, 45821, 61695, 66960, 27869, 64152, 789, 48244, 68327, 63193, 64730,
    129768, 80071, 10421, 129786, 129798, 129818, 61645, 53697, 837, 11114, 64001, 64703, 95026,
    115849, 115684, 129830, 123134, 129844, 129863, 64093, 27587, 45934, 129882, 11542, 64781,
    79691, 3729, 64870, 53850, 61732, 63310, 97331, 1771, 129895, 54024, 124609, 3727, 129906,
    53906, 129924, 35962, 29288, 11522, 61768, 28726, 44745, 129936, 62103, 36021, 64953, 129956,
    44674, 129980, 129998, 123235, 27528, 63238, 130014, 73042, 54545, 130025, 130036, 130060,
    130066, 12113, 42724, 123225, 103326, 111856, 69216, 130085, 130097, 130124, 2428, 130140,
    130155, 130160, 14146, 67196, 103698, 130177, 130202, 130217, 130234, 130243, 117467, 128679,
    130269, 71493, 64669, 28473, 35407, 37884, 44054, 64904, 61823, 1688, 37972, 130272, 130303,
    130313, 130324, 44820, 130349, 62117, 111405, 112400, 130357, 2472, 64990, 130382, 130399,
    3866, 130400, 130425, 130435, 127743, 46381, 38345, 130462, 130475, 130495, 130509, 130513,
    130540, 2404, 127013, 54111, 29415, 80677, 69013, 127060, 38000, 36145, 80738, 3795, 38168,
    130548, 130568, 130583, 130604, 130609, 130624, 130652, 130658, 130677, 130699, 130708,
    130732, 31233, 130744, 130755, 65382, 65056, 130769, 130784, 55017, 130810, 130818, 130844,
    130862, 83569, 130870, 130893, 4411, 130902, 130927, 31320, 4434, 130938, 126240, 55125,
    130945, 130961, 15482, 130981, 14514, 72638, 130992, 131012, 131027, 63433, 131048, 131058,
    38062, 131076, 131100, 3396, 131118, 131129, 131148, 56432, 56046, 3499, 131152, 131183,
    131197, 131204, 131231, 63775, 131235, 131254, 85271, 131272, 17398, 118156, 131285, 131303,
    131325, 41250, 38482, 30405, 48672, 65728, 131332, 131345, 65753, 5016, 103853, 131370, 3584,
    131376, 131392, 131413, 131439, 131443, 131467, 131475, 43323, 131492, 131515, 131525, 131540,
    131554, 63262, 123518, 116595, 131580, 131584, 131614, 131623, 131632, 74352, 131657, 131668,
    131683, 117523, 131705, 131716, 131729, 126103, 131755, 131771, 131784, 131792, 82576, 131812,
    131832, 123403, 131847, 131860, 65422, 116915, 131887, 131889, 123415, 126164, 65118, 131909,
    131933, 131951, 126178, 131959, 17971, 40993, 131978, 65493, 36489, 131989, 105027, 36520,
    65512, 31306, 65541, 125936, 54647, 132000, 132030, 132044, 63385, 132061, 132072, 132089,
    46985, 65600, 84923, 62333, 4696, 132107, 30153, 63420, 5571, 102204, 132115, 132134, 3361,
    132152, 4876, 132162, 132185, 132200, 132216, 66612, 132224, 132252, 132267, 132283, 132298,
    132319, 132324, 36672, 31613, 132341, 30297, 66863, 36734, 5602, 132356, 132372, 132386,
    132415, 132421, 31708, 132442, 117178, 132449, 132474, 132493, 132501, 132515, 132536, 132550,
    132569, 132590, 47121, 132594, 132612, 123856, 132639, 132649, 132671, 36815, 132679, 132702,
    69252, 31853, 132704, 67325, 3575, 63805, 132725, 132743, 16209, 132758, 132773, 56253, 31930,
    107576, 132791, 132801, 85981, 41357, 132826, 132834, 132858, 132865, 132890, 132903, 132917,
    132943, 132956, 132960, 132987, 132997, 133020, 123979, 133030, 133041, 133069, 133077,
    133101, 133109, 133126, 133149, 133158, 133178, 133195, 5768]
private theorem eq2c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1) c2c0
  = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [133215, 65805, 133229, 133234, 133249, 133268, 133289, 133306, 133316, 6019, 133331, 115192,
    133353, 19051, 133373, 133389, 133397, 133408, 65847, 133435, 133452, 133467, 6241, 133477,
    6280, 133491, 19290, 133517, 65886, 63547, 19369, 133532, 47248, 133546, 133553, 133570,
    133598, 133608, 133619, 6635, 133645, 65905, 133657, 133674, 133687, 133702, 133718, 133732,
    133758, 133766, 133786, 133804, 133815, 47331, 63864, 65949, 133824, 133847, 118778, 133869,
    20260, 133875, 57592, 133896, 133914, 133929, 57664, 133940, 111465, 133966, 133973, 133984,
    6771, 134008, 134024, 134045, 134059, 134067, 134095, 134097, 134116, 134138, 134156, 134164,
    134188, 134200, 134213, 134234, 134240, 134267, 134280, 134296, 134310, 134335, 134351,
    134367, 134383, 134399, 124284, 104002, 134402, 134428, 134434, 134463, 24901, 134465, 134494,
    134508, 92065, 134524, 134539, 134548, 134572, 134576, 134593, 134611, 134637, 134648, 134667,
    53337, 134686, 134691, 134712, 134729, 134740, 25194, 134765, 134771, 134792, 134802, 122203,
    134827, 134834, 134850, 134871, 122287, 134885, 134904, 134913, 134937, 33896, 134944, 134964,
    134985, 134999, 135018, 135024, 135049, 135061, 135084, 135091, 135109, 135123, 135141,
    135160, 122431, 126844, 135180, 135198, 135213, 135218, 61108, 135239, 135252, 135271, 135286,
    135306, 135321, 135338, 135346, 135363, 48015, 66176, 135390, 106847, 135400, 135419, 135431,
    135443, 135470, 52347, 135473, 135489, 135508, 135528, 135543, 135567, 61173, 135583, 135591,
    135613, 135627, 135636, 61227, 135652, 135667, 135688, 122600, 135704, 135717, 122652, 135735,
    135748, 135771, 62990, 135781, 135795, 34198, 135813, 135831, 126898, 135853, 135868, 135873,
    135896, 61315, 135909, 122763, 135926, 135948, 135962, 135970, 135987, 136008, 136018, 66301,
    136047, 136049, 136065, 136082, 136099, 136127, 124386, 78628, 136140, 136145, 37498, 78658,
    136169, 136185, 128452, 136202]
private theorem eq2c450 : m2c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 2, -1) (1, 0, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat := [9942]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 4, -1) (1, 0, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [9942]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 4, -3) (1, 0, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [75, 48804, 94, 26639, 78867, 63126, 125486, 38801, 136216, 45728, 37613, 63116, 10018, 44561,
    100624, 63170, 34785, 125124, 27000, 37678, 103080, 64033, 63957, 64480, 64477, 451, 26784,
    69909, 66351, 79135, 66380, 27111, 37576, 64678, 10343, 126941, 46050, 38850, 79312, 109359,
    136231, 103033, 27171, 45799, 136243, 78987, 26746, 136266, 37966, 79366, 123166, 10655,
    136281, 11189, 136295, 64643, 44558, 109257, 735, 27342, 136315, 39008, 115594, 53556, 136325,
    64110, 70067, 10523, 64631, 64079, 63607, 136338, 109459, 11328, 136359, 34926, 66332, 103375,
    109206, 436, 136370, 64933, 136393, 79053, 45864, 66470, 28515, 136415, 1050, 11467, 28207,
    35079, 95384, 95655, 1027, 11307, 136419, 101214, 136437, 44756, 10948, 127411, 136459,
    136477, 136482, 49793, 66510, 136504, 64766, 44599, 42647, 38102, 54078, 61783, 36005, 35118,
    64880, 101604, 115951, 123254, 48617, 136514, 46706, 80999, 136538, 136551, 13557, 66484,
    136571, 116748, 54562, 136590, 67452, 136607, 14301, 115752, 53785, 64790, 48600, 125771,
    95147, 111848, 1163, 35258, 136619, 28122, 66994, 95560, 101636, 11096, 136639, 64816, 127055,
    61850, 12678, 1908, 66401, 136651, 136665, 136687, 136688, 136708, 136725, 136743, 136761,
    48364, 53012, 49707, 72201, 31144, 136780, 136789, 15078, 136814, 118017, 136826, 116932,
    136839, 136859, 65561, 4602, 55954, 15613, 136868, 15679, 15770, 56477, 102318, 136885,
    136903, 136919, 123479, 62077, 61753, 80582, 136932, 11832, 49930, 123526, 48913, 28553,
    116063, 29367, 136948, 54765, 136962, 71957, 136981, 136995, 96530, 65329, 38354, 137023,
    29872, 137033, 103471, 137045, 14328, 16465, 137070, 109822, 137077, 137103, 73293, 40823,
    137107, 137120, 102001, 137148, 97740, 97772, 137167, 137169, 137187, 72394, 137214, 137216,
    97855, 65361, 40218, 65085, 137239, 137252, 4157, 128702, 137276, 137286, 15259, 137298,
    67216, 137313, 137337, 14473, 43237, 137345, 137364, 137378, 137401, 137421, 15502, 137424,
    53140, 15557, 137444, 29056, 17143, 137469, 65622, 137473, 137503, 137506, 14573, 31645,
    15900, 137522, 16002, 137542, 137565, 56162, 117891, 137582, 62481, 137596, 137610, 137622,
    17549, 72694, 14676, 137636, 137662, 48578, 137672, 65783, 107556, 63488, 62038, 137688,
    54739, 137707, 137714, 137731, 137753, 137765, 137791, 137796, 137811, 137833, 137854, 137867,
    111962, 137873, 56619, 137892, 18959, 137907, 137922, 19552, 137941, 137965, 57202, 137974,
    137998, 138006, 138026, 138041, 138057, 138077, 138086, 138096, 138127, 20247, 138128, 138151,
    138164, 138182, 67733, 138205, 138212, 138226, 138241, 91891, 106708, 121923, 111126, 92222,
    138261, 138277, 66107, 45108, 138303, 25414, 138312, 62837, 138324, 138348, 138355, 138370,
    66153, 138395, 138413, 138422, 138436, 138457, 138472, 106814, 138483, 138504, 138513, 62922,
    138529, 138545, 138571, 138581, 66224, 138598, 138615, 138631, 138655, 93624, 138658, 45136,
    138679, 138700, 138706]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 4, -3) (1, 0, 1) c5 =
  m5 := by decide +kernel
private noncomputable def c6 : List Nat := [9942]
private theorem eq6 : m5 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 8, -5) (1, 0, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [103006, 48212, 100644, 34357, 10010, 26953, 37537, 37528, 48167, 37625, 34710, 43778, 10449,
    124445, 34643, 26851, 34457, 26874, 49249, 94988, 44630, 27628, 48481, 61673, 45832, 100982,
    64925, 79914, 64810, 31063, 61562, 138730, 53949, 103495, 53831, 28331, 34861, 11431, 39585,
    11370, 138750, 81788, 14259, 138767, 93985, 48238, 53982, 46127, 71094, 61727, 48952, 63312,
    104316, 104544, 46030, 52599, 53928, 61833, 54795, 110011, 138775, 110035, 46858, 116452,
    82536, 138789, 65054, 96915, 55816, 138803, 126200, 55846, 65187, 66825, 113342, 55991,
    138818, 138845, 62471, 65269, 126392, 138858, 138866, 30627, 124804, 138880, 56797, 138897,
    65864, 20158, 57536, 138921, 138932, 138955, 122403, 138964, 138980, 139006, 139011, 66243]
private theorem eq7 : m5 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 8, -7) (1, 0, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 24 30 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [103006, 100644, 34357, 124426, 69642, 10143, 69842, 48167, 37625, 125505, 34457, 124445, 34643,
    69882, 125198, 70063, 10449, 94988, 34861, 11441, 11633, 64463, 94354, 108287, 44630, 109244,
    100908, 48481, 39585, 125152, 49249, 61673, 139037, 108375, 1340, 39461, 79866, 139050,
    139056, 93985, 123069, 103495, 53831, 124923, 64925, 104544, 79914, 81788, 138767, 3199,
    123878, 126392, 100982, 53982, 1498, 46127, 71094, 96137, 61727, 63312, 44774, 68399, 104316,
    127501, 139085, 110011, 138775, 110035, 139101, 13290, 103721, 14259, 46858, 102049, 138789,
    83323, 139104, 126200, 73659, 85783, 139129, 98160, 83837, 83990, 139141, 62471, 139158,
    18149, 139175, 139199, 138858, 139202, 139225, 138964, 138980, 139239, 125113, 139253, 139272,
    139288]
private theorem eq8 : m5 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 8, -7) (1, 0, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27219, 94370, 10143, 124426, 34643, 69842, 26851, 34457, 37625, 94185, 124445, 69882, 139302,
    39461, 125527, 70063, 72798, 79866, 70466, 139050, 44630, 109244, 125152, 139323, 11402,
    53928, 69923, 94262, 61673, 79310, 94988, 139037, 103495, 79914, 28003, 139056, 123069, 48238,
    139332, 139347, 71066, 96137, 139370, 127501, 116099, 139391, 83100, 3199, 139141, 53954,
    100982, 11162, 71094, 70554, 115811, 28256, 139393, 116014, 13290, 103721, 139410, 139424,
    138767, 83163, 83278, 102049, 139441, 96915, 139468, 139104, 73659, 73683, 43207, 66825,
    139472, 125919, 139493, 139511, 139526, 105734, 139129, 62471, 139540, 126370, 18145, 138858,
    30627, 139564, 139583, 139594, 139602, 139621, 139646, 139651, 139673, 118707, 139686, 139703,
    139725, 91832, 139739, 77964, 139759, 139225, 138980, 139770, 139789, 139796, 139823, 125113]
private theorem eq9 : m5 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 8, -5) (1, 0, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [37528, 48804, 78867, 10143, 27219, 136216, 38801, 37613, 10018, 100624, 63170, 69842, 37678,
    26851, 61562, 139839, 53408, 68236, 64488, 64469, 70215, 66332, 69909, 139847, 79135, 66380,
    436, 115377, 128592, 70063, 126941, 103033, 79312, 123164, 139866, 139880, 27342, 139898,
    64651, 39008, 37927, 139911, 139929, 79866, 139947, 139302, 136370, 139957, 11402, 139974,
    94988, 139991, 140005, 139332, 136295, 53928, 136419, 70955, 140021, 1027, 136338, 109459,
    80582, 1618, 115723, 140038, 48238, 136325, 35013, 11162, 115947, 123526, 48617, 140062,
    11307, 140067, 140088, 64790, 139351, 38100, 136932, 53993, 35209, 107959, 140102, 80374,
    72796, 114906, 2310, 12644, 136538, 140124, 117377, 14199, 140129, 140149, 13278, 136571,
    66510, 140169, 30989, 108960, 140187, 139424, 79053, 103493, 12183, 28074, 30722, 53794,
    127411, 127501, 140198, 63335, 29435, 140220, 140231, 55683, 136477, 71957, 140255, 136743,
    116014, 48364, 108405, 140261, 136590, 73094, 67452, 140283, 140290, 115752, 53785, 140306,
    54074, 94617, 111848, 35118, 136619, 95655, 140328, 68399, 28432, 54765, 139393, 3879, 54510,
    140351, 50602, 55696, 12563, 140353, 116452, 140373, 137103, 136806, 137167, 107444, 136824,
    137252, 136835, 140385, 140402, 140417, 140437, 43237, 139472, 140448, 137468, 140477, 140493,
    140500, 56473, 139141, 140526, 140541, 140556, 68783, 140567, 30625, 140579, 108360, 1476,
    136437, 66994, 48913, 136639, 140598, 139391, 136725, 116748, 140615, 111434, 103471, 137045,
    140626, 14328, 72269, 36445, 140655, 140657, 140678, 44881, 140698, 74371, 50706, 82563,
    72394, 140707, 65054, 137247, 74424, 140729, 65121, 140744, 140758, 140770, 140791, 73683,
    41029, 140806, 109856, 107230, 140822, 66825, 137337, 137364, 140834, 66833, 136859, 5465,
    125965, 139493, 140854, 4562, 66582, 139511, 55907, 3324, 140877, 140880, 140907, 55954,
    140923, 65622, 65637, 140935, 138818, 31645, 36697, 140945, 140974, 98271, 140982, 102310,
    141007, 103827, 126370, 117299, 98366, 141015, 141036, 141044, 141058, 101518, 141077, 72749,
    137731, 141103, 141112, 141122, 137753, 139583, 141140, 139602, 139621, 141159, 141173, 56733,
    141184, 141204, 141230, 139651, 141233, 141261, 137965, 57202, 141274, 141292, 141307, 141324,
    141340, 57437, 141356, 57536, 141374, 20247, 141386, 115266, 141400, 67733, 141420, 77546,
    141438, 138226, 141449, 141460, 139725, 121874, 141479, 121923, 139739, 141497, 77966, 141509,
    141531, 42284, 141543, 141552, 78192, 141568, 122136, 141587, 141611, 62837, 92694, 141617,
    141643, 141663, 141671, 122447, 141683, 139225, 141706, 141719, 141733, 64327, 138472, 138483,
    141758, 141769, 141790, 141796, 141815, 139796, 141836, 141848, 141857, 66243, 138631, 141879,
    141899, 141915, 93702, 111254, 141922, 141942, 141953, 141971, 141988, 138679, 142013, 142029]
private theorem eq10 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 4, -1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private noncomputable def c11 : List Nat := [9942]
private theorem eq11 : m10 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 8, -1) (1, 0, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [9942]
private theorem eq12 : m10 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (3, 8, -3) (1, 0, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 24 30 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [10011, 123051, 45728, 94370, 124426, 34785, 44561, 142046, 125124, 37576, 48880, 64033, 142060,
    37624, 26784, 27000, 45799, 78981, 63957, 69923, 26746, 11189, 44558, 69882, 142071, 37966,
    109206, 64079, 142095, 128493, 111327, 123069, 94011, 142106, 104113, 45864, 46050, 125152,
    61673, 109244, 136281, 28553, 136359, 70466, 476, 115569, 735, 136315, 70067, 101099, 79914,
    28003, 64110, 64678, 103375, 136243, 115785, 125708, 35079, 101080, 95560, 1050, 139323,
    28207, 116112, 136651, 136665, 49793, 136504, 66470, 139037, 1274, 71066, 28256, 44756, 11467,
    142126, 64816, 127055, 29395, 66401, 142138, 66484, 142152, 138767, 136789, 15078, 136868,
    136903, 48578, 43310, 124575, 61753, 64167, 48600, 80512, 42647, 142161, 136415, 142179,
    61783, 123254, 28122, 115811, 53754, 101636, 116063, 142202, 61850, 142212, 1908, 142225,
    65329, 29825, 137023, 142243, 142259, 142278, 139410, 142299, 29872, 136607, 142309, 142329,
    137077, 40823, 137107, 137120, 142339, 118017, 137216, 97851, 40218, 142353, 4157, 97897,
    4282, 73659, 15259, 14473, 137401, 125919, 142376, 142389, 15502, 83626, 4602, 139526, 137444,
    142414, 142419, 137473, 139129, 15770, 136885, 142444, 137582, 137596, 72657, 14676, 137636,
    54738, 97216, 137707, 137791, 137873, 142449, 137892, 18717, 18959, 142469, 142485, 142503,
    138086, 142525, 139686, 138127, 142537, 142546, 139703, 138128, 138205, 142560, 142582,
    142604, 78367, 138413, 62922, 142622, 138529, 142631, 142647, 64382, 138615, 142664, 142676,
    142703, 142716]
private theorem eq13 : m10 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 8, -3) (1, 0, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [9942]
private theorem eq14 : m10 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (1, 8, -1) (1, 0, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [48098, 111267, 63064, 48121, 100624, 78808, 124426, 10143, 63170, 37613, 136216, 69842, 78893,
    38801, 78981, 10240, 125527, 136231, 69763, 139056, 64469, 242, 64651, 476, 79055, 69882,
    66322, 129737, 123069, 123103, 69923, 129720, 66962, 79312, 115407, 70063, 70067, 142732,
    109294, 53556, 94988, 127377, 123166, 94600, 109244, 64631, 61673, 124504, 125659, 70228,
    111349, 128582, 142745, 11542, 79108, 125212, 94626, 61647, 136295, 53701, 142757, 142774,
    70276, 115680, 123132, 79675, 125152, 139947, 139991, 142795, 53928, 28003, 64110, 109359,
    139323, 80071, 125708, 11162, 28256, 64167, 115787, 123205, 68399, 71066, 30722, 140102,
    115811, 142803, 72798, 48617, 63312, 142821, 101595, 96137, 95655, 79955, 123225, 108360,
    142161, 123526, 125784, 101636, 139037, 28051, 136437, 136415, 94617, 61794, 3747, 130303,
    124551, 116112, 142840, 142861, 142867, 142885, 107061, 80512, 48913, 61768, 37919, 127501,
    81651, 38147, 142908, 1908, 68422, 142914, 55594, 140088, 136651, 130160, 142939, 136477,
    142944, 136708, 129329, 142973, 72077, 130177, 142986, 103293, 95496, 101214, 125644, 107959,
    125769, 71017, 103381, 1742, 143007, 103528, 109628, 143022, 142202, 139085, 143024, 143052,
    143061, 130014, 143080, 142225, 49793, 123620, 48364, 108405, 143100, 143108, 139410, 67454,
    142152, 143134, 143137, 73115, 125839, 138767, 72201, 66484, 71957, 96550, 116014, 53012,
    66533, 12532, 12563, 103441, 101936, 73058, 103721, 103471, 137045, 143155, 142329, 124680,
    143170, 140373, 137103, 143192, 72309, 143213, 143229, 143244, 143249, 143278, 72394, 118017,
    117679, 143294, 143303, 73402, 143324, 15184, 143343, 143351, 116932, 65441, 97897, 143371,
    73491, 143376, 139104, 3199, 140417, 131972, 82659, 83563, 43207, 139472, 125969, 117016,
    143393, 132093, 143419, 143427, 143440, 140877, 143461, 143478, 143497, 143507, 143521,
    140493, 143540, 132298, 143554, 143581, 139129, 98160, 132341, 143598, 124990, 132386, 132421,
    140500, 56477, 85271, 17398, 143609, 143623, 132550, 139141, 111681, 126337, 97060, 105795,
    103827, 137596, 72657, 143643, 73961, 38524, 143648, 126392, 137636, 137662, 143665, 143681,
    132773, 138858, 131492, 143698, 107562, 131525, 143722, 141058, 54738, 62063, 124575, 143731,
    72208, 143751, 143762, 36445, 143786, 31144, 124701, 74354, 73293, 143795, 143817, 143834,
    143854, 130699, 140698, 143869, 131729, 143880, 143897, 143913, 127093, 127294, 102015, 74371,
    96776, 97772, 130708, 102049, 143925, 97851, 40210, 102105, 56313, 143940, 102136, 126148,
    137247, 139441, 126164, 65121, 116518, 143964, 143977, 131933, 124744, 123772, 73529, 16794,
    126209, 130840, 110168, 55090, 143984, 144014, 144022, 144037, 126239, 61946, 140437, 144057,
    14465, 137364, 65541, 125919, 61958, 132044, 144078, 65571, 130987, 105632, 139526, 85714,
    144088, 144097, 5569, 144118, 144143, 140477, 144145, 55954, 144162, 144181, 65622, 132224,
    144197, 144216, 144225, 144250, 144266, 144281, 131204, 98205, 144302, 131235, 144309, 144325,
    144336, 144363, 55403, 132485, 132515, 144383, 64240, 144392, 132594, 144404, 132620, 144427,
    131303, 144441, 140982, 102318, 144462, 144472, 137582, 62481, 4956, 144481, 98364, 127676,
    72694, 144511, 129365, 84160, 144518, 144532, 144551, 131540, 43337, 62092, 98427, 144571,
    144584, 144599, 137707, 118181, 144614, 144630, 132805, 144652, 137731, 141103, 110382,
    126465, 144659, 132850, 144681, 137791, 41406, 144697, 144704, 144720, 144741, 144767, 137810,
    113722, 144774, 139594, 144790, 56558, 144803]
private theorem eq15c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [144819, 144835, 56586, 144858, 144873, 98633, 144888, 144901, 142449, 144918, 144936, 144944,
    133124, 144969, 137892, 144989, 145003, 145016, 145025, 65805, 133229, 145049, 56782, 145060,
    133268, 145074, 145090, 141184, 145106, 145132, 145149, 145153, 145173, 145194, 145213,
    145218, 145247, 115192, 145257, 145274, 145289, 145301, 145320, 145330, 145356, 86779, 145373,
    133477, 145389, 142469, 145403, 145410, 145424, 145454, 145463, 145473, 145497, 145514,
    139673, 145531, 145545, 145556, 62573, 38595, 145581, 145587, 145614, 145630, 145646, 145662,
    145678, 137965, 19600, 145680, 145711, 87156, 145715, 137998, 145733, 145749, 118586, 145772,
    145786, 145806, 145822, 118628, 145830, 145846, 145865, 145876, 57385, 145890, 145913, 145924,
    98791, 145938, 145956, 57437, 145974, 145989, 146010, 124079, 57466, 118722, 146020, 65939,
    146032, 146061, 141356, 146073, 139686, 146089, 142546, 146109, 139703, 146123, 146131,
    138128, 146144, 126604, 146174, 146179, 6757, 146206, 146210, 62643, 146227, 67733, 146251,
    146264, 134008, 102555, 6883, 138205, 146272, 146300, 91803, 134164, 77641, 138226, 139725,
    126783, 91832, 124858, 146315, 111089, 146320, 146339, 146367, 146380, 77834, 146386, 141497,
    77970, 141509, 146411, 146424, 53337, 146440, 146450, 92362, 146474, 78192, 126790, 146493,
    146506, 146513, 146540, 146556, 146564, 146588, 146596, 134887, 146620, 146628, 142604,
    138330, 78377, 146647, 146667, 135141, 146672, 146702, 126844, 135180, 141683, 146715, 138355,
    25612, 106764, 135248, 138422, 146720, 146747, 135371, 146756, 141758, 146774, 139239, 146784,
    62922, 146813, 146820, 146845, 138529, 146858, 138571, 126864, 146872, 138581, 146887, 146902,
    142647, 146927, 126908, 125113, 141857, 111234, 146941, 138598, 141879, 141899, 139272,
    141915, 122809, 146953, 146966, 93685, 146988, 61467, 146994, 48440, 122897, 147013, 78594,
    147025, 147044, 147071, 138700, 147082, 136185, 147097]
private theorem eq15c450 : m15c0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [63081, 48453, 10018, 64542, 94370, 129673, 34736, 103068, 78867, 34337, 124483, 307, 103119,
    94082, 123051, 142046, 115377, 128493, 125492, 125513, 774, 34781, 436, 147110, 10446, 126941,
    69909, 53408, 590, 68337, 66380, 37576, 61693, 147131, 10609, 147145, 94527, 147163, 26890,
    104113, 140038, 103334, 147176, 129786, 11307, 142071, 136243, 1067, 147188, 27869, 147207,
    129798, 140005, 139332, 115849, 129830, 136338, 147220, 1626, 46050, 136419, 70466, 12183,
    70947, 53754, 139911, 111327, 79691, 1476, 136932, 54074, 62103, 54024, 79866, 142095, 130217,
    140290, 147238, 103493, 136325, 44599, 44054, 115880, 101080, 129895, 12023, 3725, 52731,
    147248, 81622, 147274, 97372, 45409, 136538, 81023, 127055, 147288, 147300, 139393, 72055,
    147325, 136571, 81461, 55696, 10364, 80582, 95115, 38100, 97331, 115763, 66994, 142126, 2404,
    117362, 130124, 44820, 111405, 54111, 147334, 147354, 140067, 139391, 147364, 3879, 127741,
    67196, 147383, 140349, 96570, 124662, 147398, 115752, 53785, 142179, 147418, 101023, 48905,
    115947, 27528, 95409, 63310, 28726, 147433, 116063, 140222, 112939, 54197, 147440, 117377,
    80738, 116748, 73094, 139424, 131580, 147469, 130652, 107444, 131812, 142353, 130769, 43237,
    147475, 140834, 147488, 136857, 142389, 130992, 131012, 131118, 147511, 147534, 118152,
    131285, 142444, 147551, 131332, 147565, 147574, 43310, 147586, 97216, 35013, 129956, 44745,
    111856, 127411, 147604, 54765, 48331, 140598, 147630, 140615, 136590, 147633, 117474, 130604,
    72269, 147658, 117523, 147674, 147686, 126103, 29956, 142339, 97740, 102040, 147704, 127304,
    147719, 105444, 147735, 42927, 46449, 65052, 136826, 74424, 136835, 127328, 131909, 40311,
    140758, 140791, 147748, 73683, 147762, 137401, 125936, 142376, 132030, 5465, 125967, 147779,
    140854, 4562, 139511, 147792, 142414, 102204, 38425, 3324, 142419, 38062, 131076, 147815,
    108448, 132267, 3499, 38451, 14594, 5602, 147824, 147855, 31774, 38482, 147870, 36807, 132679,
    137622, 31855, 55490, 65763, 147885, 131443, 35807, 141044, 141077, 3692, 147892, 147910,
    147931, 147944, 141122, 125302, 137753, 132943, 147960, 147978, 147986, 123988, 56718, 133234,
    148010, 148022, 148046, 148048, 18839, 148074, 133316, 5999, 148086, 106045, 56985, 148097,
    6241, 148113, 148143, 133491, 6347, 133532, 148152, 148165, 57123, 133608, 148186, 57202,
    137974, 148197, 148223, 148230, 148245, 133766, 133786, 148262, 133824, 126562, 148281,
    148301, 20247, 133914, 148306, 148325, 148336, 138151, 148355, 47351, 138182, 148380, 141420,
    148384, 148402, 121923, 148428, 134508, 134593, 148447, 148453, 148468, 142582, 148484,
    148499, 33948, 135198, 135218, 138472, 148521, 138483, 142622, 148533, 148555, 148573, 139770,
    139789, 148589, 122652, 135853, 148603, 93702, 122849, 148623, 53347, 148633, 142013, 128452]
private theorem eq16 : m15 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat := [9943]
private theorem eq17 : m16 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 24 30 m17 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [78794, 61562, 34785, 27219, 63099, 45728, 48880, 139839, 63957, 103033, 44561, 26784, 148653,
    103081, 64033, 94185, 109206, 10276, 125124, 482, 94011, 79748, 108287, 139302, 379, 45799,
    125198, 103375, 140062, 68236, 61580, 48238, 26746, 109257, 39008, 148667, 64001, 109459,
    64152, 45821, 148680, 95560, 1027, 148694, 44621, 562, 136266, 53616, 70206, 35258, 64703,
    95026, 11467, 42679, 136370, 37966, 64781, 100982, 53848, 35209, 28553, 129882, 95214, 70459,
    112400, 136665, 54545, 136504, 130234, 70699, 129980, 42647, 1771, 64933, 3729, 79914, 127013,
    130382, 130425, 140255, 96530, 65329, 66510, 142299, 29872, 136789, 136868, 83735, 148710,
    68783, 111619, 63262, 66470, 61753, 12113, 64870, 48600, 140306, 129998, 129936, 61783, 95147,
    123254, 36021, 115723, 53906, 130272, 148734, 64816, 96208, 148743, 136962, 148754, 142212,
    66401, 142138, 148782, 130435, 54510, 130475, 123355, 142309, 71493, 140626, 140655, 137077,
    137120, 83163, 130744, 82584, 137252, 65118, 140729, 140744, 131959, 73659, 83551, 15259,
    105035, 31306, 137345, 31320, 73756, 140448, 83626, 4602, 73915, 137444, 131048, 105734,
    137473, 148786, 56432, 138818, 131325, 132639, 140541, 139540, 3584, 131413, 82789, 30625,
    116595, 139564, 132960, 139583, 123979, 141159, 133101, 5710, 148801, 133702, 148822, 138086,
    125375, 142537, 148837, 148862, 148877, 134116, 148884, 92222, 148896, 134944, 135061, 61068,
    135306, 135390, 148918, 148942, 135831, 148956, 138615, 135926, 135987, 142664, 136065,
    136140]
private theorem eq18 : m16 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [9943]
private theorem eq19 : m16 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [9943]
private theorem eq20 : m16 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [69642, 48453, 26639, 94, 10018, 48167, 64463, 34736, 129673, 34785, 103068, 124445, 78867,
    48880, 34337, 124483, 45728, 63957, 94185, 103119, 37625, 26784, 125124, 125500, 125505,
    38850, 64033, 436, 34926, 10446, 94262, 126941, 103033, 42679, 44630, 66380, 109459, 451,
    10609, 45934, 129702, 37576, 94354, 136370, 109206, 10282, 94011, 79310, 61695, 148680,
    103375, 136315, 10823, 129830, 79748, 26882, 108287, 53611, 104113, 136266, 115493, 45864,
    70206, 94527, 136932, 64703, 125622, 562, 79210, 125198, 64054, 148694, 46050, 136419, 11633,
    66351, 34781, 37966, 45799, 69909, 136243, 44756, 148968, 10364, 109257, 53954, 42647, 129998,
    79914, 95214, 70459, 100982, 28393, 28726, 136338, 79866, 70466, 35407, 129956, 66994, 64933,
    79541, 148979, 130124, 112400, 127055, 136665, 139050, 66470, 103495, 64790, 46127, 54078,
    61783, 36005, 101023, 101604, 43937, 115951, 123254, 54024, 127013, 116099, 136538, 54765,
    81788, 148782, 139391, 127741, 13158, 148995, 110035, 136571, 149014, 82468, 61753, 115752,
    44599, 53785, 147418, 95147, 101099, 48905, 70554, 64906, 28122, 1785, 28553, 36021, 127411,
    147604, 149025, 130085, 149054, 111405, 147334, 149064, 69013, 2472, 112346, 147630, 65329,
    66510, 123355, 81527, 136504, 130234, 29872, 71493, 83100, 136789, 117523, 83163, 83278,
    136826, 126200, 73659, 140838, 136859, 55125, 149085, 30153, 136868, 83735, 147519, 56432,
    118156, 148710, 139540, 36815, 149094, 62038, 123500, 136325, 12183, 48600, 62103, 80233,
    112555, 95560, 111856, 149106, 2404, 149124, 63635, 148734, 64816, 29395, 149144, 66401,
    54510, 116748, 17782, 149157, 142243, 147468, 95937, 84422, 137077, 137120, 126103, 97740,
    82540, 137187, 137214, 147704, 82584, 107444, 137216, 149171, 127601, 149184, 149203, 131909,
    140744, 139468, 83508, 50853, 149217, 83551, 16896, 105035, 31310, 137345, 73756, 68463,
    132022, 142389, 125996, 149245, 83626, 149255, 137444, 46511, 84976, 149279, 38425, 38062,
    131076, 131118, 4876, 105734, 137473, 148786, 137503, 3499, 137506, 149280, 31613, 147534,
    31645, 36720, 149309, 83837, 149315, 83971, 131325, 123856, 132639, 56162, 117891, 149335,
    149356, 3575, 85436, 149371, 141015, 111619, 131413, 82789, 131439, 124785, 123479, 43317,
    126406, 149385, 116594, 149401, 149416, 149429, 132791, 149450, 139564, 132834, 149459,
    126456, 41375, 141122, 137753, 149472, 132960, 123979, 137833, 149488, 86247, 149513, 108469,
    149534, 126490, 123988, 133189, 149549, 18959, 149556, 149572, 133491, 149589, 41493, 19426,
    149600, 57202, 47287, 133674, 133732, 138086, 148262, 149630, 133815, 126545, 20329, 149635,
    108545, 138182, 149651, 134045, 149667, 141479, 149687, 134463, 121923, 134508, 149700, 92161,
    92222, 149714, 148896, 49067, 149738, 122330, 135061, 135218, 149747, 135306, 138472, 149765,
    135390, 138980, 138504, 149791, 135442, 149803, 149816, 149832, 148942, 149841, 138615,
    149868, 93702, 141942, 149877, 136065, 138679, 136140, 128452]
private theorem eq21 : m15 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [94370, 27219, 64542, 63099, 37634, 307, 94082, 100696, 103080, 27000, 63116, 142071, 379,
    11284, 64518, 590, 3727, 1027, 11307, 136459, 10343, 45821, 129882, 1067, 64001, 115849,
    27111, 482, 64152, 27869, 10655, 129980, 38102, 95026, 11467, 129681, 111327, 61580, 140005,
    147234, 1771, 29288, 149899, 67196, 54562, 136590, 72638, 15613, 131332, 79691, 28515, 35079,
    1163, 1815, 3729, 53906, 54111, 38168, 67083, 130382, 139393, 130435, 139424, 40823, 130744,
    127304, 65382, 65118, 130769, 131959, 140758, 147748, 132000, 137421, 130945, 30130, 4562,
    4602, 15679, 36672, 15770, 136885, 123878, 85824, 65763, 131515, 97218, 147944, 137765,
    139646, 5997, 19369, 133532, 148186, 141307, 141340, 148245, 149918, 63864, 148402, 134296,
    148468, 148499, 139759, 138413, 135419, 142622, 135831, 61330, 135926]
private theorem eq22 : m21 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 24 30 m22 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [37519, 34357, 100644, 63099, 75, 64542, 307, 63126, 103080, 100696, 64480, 63116, 37634, 379,
    590, 64079, 79136, 27869, 100908, 79888, 11328, 125486, 27171, 44558, 10343, 45821, 34861,
    64001, 111520, 104544, 112096, 64152, 129980, 70733, 44774, 11284, 11307, 136459, 129681,
    61580, 26720, 44022, 38102, 63690, 64396, 39585, 11467, 130382, 14301, 72638, 62471, 65753,
    64766, 28491, 115871, 35079, 123198, 29288, 1815, 63310, 108375, 124609, 39261, 149932, 46706,
    38168, 81698, 67083, 110011, 67196, 149942, 46858, 130540, 17862, 31233, 130744, 15322,
    149956, 130945, 65561, 4602, 36672, 15900, 15991, 123878, 131332, 149982, 139158, 85828,
    139175, 131515, 147944, 149989, 137765, 133030, 150004, 63864, 133929, 150025, 150035]
private theorem eq23 : m21 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 24 30 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [37519, 34405, 34357, 100644, 78795, 94136, 43568, 63081, 63126, 103081, 100823, 107875, 79136,
    63116, 37634, 94082, 100696, 94107, 112096, 27869, 10343, 39005, 111520, 64152, 109225, 35079,
    64396, 11467, 97430, 125739, 123051, 150059, 100908, 95322, 44022, 28092, 38102, 39878, 79819,
    104544, 81698, 130382, 150079, 14301, 111327, 26720, 64766, 115871, 123198, 1815, 44809,
    124609, 114822, 109423, 115849, 39585, 39261, 46706, 54197, 110011, 123336, 116778, 149942,
    46858, 117606, 142339, 150092, 127304, 125890, 50911, 149956, 125967, 150098, 65561, 117817,
    30130, 117831, 14569, 123878, 16068, 65753, 131515, 150113, 63509, 97218, 150131, 149989,
    137765, 150159, 56754, 150170, 150181, 150194, 126562, 150208, 126809, 122396, 93471, 150232,
    122849]
private theorem eq24 : m21 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [9943]
private theorem eq25 : m21 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [9943]
private theorem eq26 : m15 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [9943]
private theorem eq27 : m15 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-3, 4, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [9943]
private theorem eq28 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 1, 3) (-1, 2, 1) (1, 0, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 24 30 m28 maskTab R00.flagTab = true := by decide +kernel

private theorem done1 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq1
    sp1
private theorem done3 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,4,-1) (1,0,1) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,4,-3) (1,0,1) R00.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,8,-7) (1,0,1) R00.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,8,-5) (1,0,1) R00.union m5 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,4,-3) (1,0,1) R00.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq5 done6 done7 done8
    done9
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,1,3) (3,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,8,-3) (1,0,1) R00.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,8,-1) (1,0,1) R00.union m10 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,4,-1) (1,0,1) R00.union m2 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq10 done11 done12
    done13 done14
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,1,3) (1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done10
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq17
    sp17
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,8,-3) (1,0,1) R00.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,8,-1) (1,0,1) R00.union m16 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,4,-1) (1,0,1) R00.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq22
    sp22
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,8,-7) (1,0,1) R00.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,8,-5) (1,0,1) R00.union m21 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,4,-3) (1,0,1) R00.union m15 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,4,-3) (1,0,1) R00.union m15 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,1,3) (-3,4,-1) (1,0,1) R00.union m15 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq27
    sp27
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,2,-1) (1,0,1) R00.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done27
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,1,3) (-1,2,1) (1,0,1) R00.union m0 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2
    done15 done28

theorem complete : Certified 23 29 dirs23 dirs29 (0,1,3) (0,1,0) (1,0,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo8.R00.PosY
