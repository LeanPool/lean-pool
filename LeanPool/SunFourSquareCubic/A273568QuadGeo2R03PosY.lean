/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R03Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R03.PosY
/-- Packed bitset 0 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask0 : Nat := sunMask% [
  "g216/cffccf676e6f474c4fffffffcffccf474f4f47fc4fc74cff475c5f576c4f777f7f47fc4g13/474c6f",
  "f74cffffffff4f4ccff4fcc5f6fee6f5fdfdfffffffffcc4f4ffc4fefeeef5fcf4f4fcf5f4fccff5fcc4f4",
  "fcccfffdd5fffffff7fdfff4fcf4fefcfcf4fcc4444c44666e66444cccg12/464df467fe66ffffff444c6d",
  "444ccf454c4c44dffc7f7f7fffffff444f74f44cf444ffcf5f5dd5fffffff77f77g13/6fc56f64f56f7fc5",
  "4fffffffefc55f64e5cfffcdcf6fe5cff5d55fffffff64cf4ff6ff6f64dd4f64fd4g114/6f6e66ff7e4cff",
  "ffff4ffc445f7d754ffc6fcf6cf54f6cc57fee66ff6c4f4ffc4cdf7d75ffffff4f6c64ffecf44f6cc45f7f",
  "d5647cf4eeeeee444c4cg12/66ff6646fcf6c54df4444c65444c44ffffff44fc4f5f5d55ffffff446f65f6",
  "6ef6454cd4444cf4564c6cf67e6eg12/46fc6effffffc6fc6dc74cff464c6d464f6c474efd6ffc6e5ffd7d",
  "ffffff564c6cf64cff464cec464cef446c4f676e6ec44c4effffff44fe46546d6e46fc46ddddff555d5766",
  "6e66654c46ffffff5fddf7ffffff44cc66f54cfe644cc6444cc74ffc446ffef6ddfdddffffff4cfc546fff",
  "66f6fc4fc5fcf444fc4544fd4445fd4f44fc4cdffdddffffff45fc64fffcf466fee6ecfcfc4f6c55ffffff",
  "f6fc5cfffffff5fc55757d5546fc54f56cf4446c55ffffff457c5444fe5d5f7d57ffffff456c74f57ff544",
  "6cd4f46cd64f4c4f6f6e6f4f4c4cffffffcfffcc4f6d444fff44cf4cf4ff4c4d4f4cf44f4c444fdc4c5f5f",
  "55ffffff4f4c64ff4cfccfcccc4f4fc54ccc646efe664ccc4effffff4cfd44cccdcc4efff4cfccf44dfc45",
  "4ccc444dccf45ddd5d7fff77ffffffcfcf64fcccfc4cccc44ccccc546c446e6e66546f4cffffff4fff44ff",
  "ffff4eff44f56cf5446c45646c45656c4477ff7f5f7d55ffffffccececfcefffcdecfc44eec4ff4cff666e",
  "ff444cffffffff55fdff444dff46fcffc55cff676eff444cff676eff44dfff5ffdffffffff444cfff4fdff",
  "444cff444fff6ffc65f6fef766fe6fffffff65fc65f6fd654efce5c5fcf544fc654ffc6545fc6544fc6d5f",
  "fff5ffffff64fcf5ffffff44fce555fdf5c44df4ffffff44ef4cg12/44fd44ffffffcfcdfcdddddd444f64",
  "654d44f4dd4dg12/444d64f46df4555dd5cccdcc667f66667f66667f6fffffff77ff77f77f7766ff6fef7f",
  "ffe77f67667f66677ff66fff6e7fff77ffffff667f66f67ff6667fef6f7fe6cccceceeeeefccceccffffff",
  "eefeeecccdcccefccdcfccfccccccdcccccccdccccffffffdfddddffffffcccdffffffffcccccccccdcc4f",
  "4ccc6f6ef64f4eceffffff4ffcc6ffffff4ffcd4cf4cf4ffffff4f4cd44f4fc45fdccc5f5dd7ffffffcf4e",
  "efff4cff4f4cf44f4cd4f66e67f66ee7f66e7ffffffff6fef7f66f6ff6ff67ff7ef7fe6f67f7ef67f76e67",
  "f7ff7fff7ff7fffffffeeefff66efff76eeff66ee7444c456f6e67444fcdg12/4c4d4f4efc4df77ff7fccc",
  "ff644c4545fe4d44dc4dg13/e6f67f64cf5ecdfcd544cc5"]

/-- Packed bitset 1 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask1 : Nat := sunMask% [
  "g216/cffccf676e6f474c4fffffffcffccf474f4f47fc4fc74cff475c5f576c4f777f7f47fc4g13/474c6f",
  "f74cffffffff4f4ccff4fcc5f6fee6f5fdfdfffffffffcc4f4ffc4f6feeef5fcf4f4fcf5f4fccff5fcc4f4",
  "fcccfffdd5fffffff7fdfff4fcf4fefcfcf4fcc4444c44666e66444cccg12/464df467fe66ffffff444c6d",
  "444ccf454c4c44dffc7f7f7fffffff444f74f44cf444ffcf5f5dd5fffffff77f77g13/6fc56f64f56f7fc5",
  "4fffffff6fc55f64e5cfffcdcf6fe5cff5d55fffffff64cf4ff6ff6f64dd4f64fd4g114/6f6e66ff7e4cff",
  "ffff4ffc445f7d754ffc6fcf6cf54f6cc57f6e66ff6c4f4ffc4c5f7d75ffffff4f6c64ff6cf44f6cc45f7f",
  "d5647cf4eeeeee444c4cg12/66ff6646fcf6c54df4444c65444c44ffffff44fc4f5f5d55ffffff446f65f6",
  "6ef6454cd4444cf4564c6cf67e6eg12/46fc6effffff46fc6dc74cff464c6d464f6c474efd6ffc6e5ffd7d",
  "ffffff564c6cf64cff464cec464cef446c4f676e6e444c4effffff44fe46546d6e46fc46ddddff555d5766",
  "6e66654c46ffffff5f5df7ffffff444c66f54cfe644cc6444cc74ffc446ffef6ddfdddffffff44fc546fff",
  "66f6fc4fc5fcf444fc4544fd4445fd4f44fc4cdffdddffffff45fc64fffcf466fee6ecfcfc4f6c55ffffff",
  "f6fc5cfffffff5fc55757d5546fc54f56cf4446c55ffffff457c5444fe5d5f7d57ffffff456c74f57ff544",
  "6cd4f46cd64f4c4f6f6e6f4f4c4cffffffcfffcc4f6d444fff44cf4cf4ff4c4d4f4cf44f4c444fdc4c5f5f",
  "55ffffff4f4c64ff4cfccfcccc4f4fc54ccc646efe664ccc4effffff4cfd44cccdcc4efff4cfccf44dfc45",
  "4ccc444dccf45ddd5d7fff77ffffff4fcf64fcccfc4cccc44ccccc546c44666e66546f4cffffff4fff44ff",
  "ffff46ff44f56cf5446c45646c45656c4477ff7f5f7d55ffffffccececfcefffcdecfc44eec4ff4cff666e",
  "ff444cffffffff55fdff444dff46fcffc55cff676eff444cff676eff44dfff5ffdffffffff444cfff4fdff",
  "444cff444fff6ffc65f6fef766fe6fffffff65fc65f6fd6546fce5c5fcf544fc654ffc6545fc6544fc6d5f",
  "fff5ffffff64fcf5ffffff44fce555fdf5444df4ffffff446f4cg12/44fd44ffffffcfcdfcdddddd444f64",
  "654d44f4dd4dg12/444d64f46df4555dd5cccdcc667f66667f66667f6fffffff77ff77f77f7766ff6fef7f",
  "ff677f67667f66677ff66fff6e7fff77ffffff667f66f67ff6667fef6f7fe6cccceceeeeefccceccffffff",
  "eefeeecccdcccefccdcfccfccccccdcccccccdccccffffffdfddddffffffcccdffffffffcccccccccdcc4f",
  "4ccc6f6ef64f4eceffffff4ffcc6ffffff4ffcd4cf4cf4ffffff4f4cd44f4fc45fdccc5f5dd7ffffff4f4e",
  "efff4cff4f4cf44f4cd4f66e67f66ee7f66e7ffffffff6fef7f66f6ff6ff67ff7ef7f66f67f76f67f76e67",
  "f7ff7fff7ff7fffffffeeefff66efff76eeff66ee7444c456f6e67444fcdg12/444d4f46fc4df77ff7fccc",
  "ff644c4545fe4d44dc4dg13/66f67f64cf5ecdfcd544cc5"]

/-- Packed bitset 2 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask2 : Nat := sunMask% [
  "g232/7g10/cffffef7ff7ff5ff7g12/ec5g10/eg18/7g16/ddg10/eeg16/dfff7g23/7fccffffcdfffffef",
  "fffddg20/efcfffefeeg32/7fffff7ff7g14/7fddffffddg20/7ff7g16/ddg26/6fefffffffff7fdg15/64",
  "efffffcfffffeffff7dfffffffff7dg10/64ffffeeg126/efefffffffffdfdfffffffffdffff7ff5ffffff",
  "ffeff6fffdg10/7ff5g20/6cg23/eg18/7ffffffff77ff5fffffff6fc45fffffffffeefffdfdffffffff7f",
  "f7ffffffff75fdg32/7g11/7ffffff7g10/7g42/7g18/eeffffe7efffffffffeg12/dg15/7e66g26/ddg24",
  "6/effffe6g15/7f7fffff7g15/7efffffeg10/7g13/7g28/eefffff7ffffffffeg30/cccfffdcg22/df7ff",
  "fffffffcccfffeeeg17/6g38/77e6ffffffeg33/effffffeeg124/7g12/dg17/7fffffffffd75g17/5ffff",
  "fffffdg17/dg19/eg17/eg11/dfffffff6fffdg25/7g11/7ddfffeedfeg16/7ffffffff7g11/7ff7g15/7g",
  "31/7fffffffff7g56/dfffffffeccccffddddg20/ddfffffffffecccffeefeg10/efefffefefffffffffcg",
  "11/dfffffff7g17/dfffeeefffff7g21/efffffcfeffffffffefeg14/7fffff76f7ff7ff7fff7g29/7g22/",
  "77feg39/7f7fffffdff77g11/5fd5ffffddg32/dfffffffff"]

/-- Packed bitset 3 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask3 : Nat := sunMask% [
  "g243/cffffff7ff7ff7g15/ed7g10/eg35/dg245/efffffffff7fdg15/74g12/eg15/7dg10/7cffffeeg13",
  "8/dfdg26/eff6g38/7dg65/dddfffffffffeeg27/dfdg105/7g18/eg30/dg17/eeg26/ddg292/7g107/cfc",
  "g27/dg11/cfcfffefeg56/77f7g47/eeg137/dg27/d75g27/dg17/dg57/6g29/7g11/7fffffeeffeg163/e",
  "cfcg27/dg11/cfcffeefeg10/efeg15/dg41/eeeg33/cfeffffffffeg16/7fffff7ff7ff7g59/77feg63/5",
  "ff5g38/dfffffffff"]

/-- Packed bitset 4 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask4 : Nat := sunMask% [
  "g232/7g15/ef7fffff5g15/eeg11/eg35/ddg244/efffffffff7fdg15/66eg11/eg15/7dg10/6dffffeeg1",
  "28/eg38/eff6g14/7g23/7g24/eg18/7g20/6fee7fffffffffeefffdg10/7g11/7dg107/7g25/7eg22/dg1",
  "7/eeg26/dg269/7g84/eg46/eeg28/dg12/effffeeeg17/6g38/77f7g47/eeg124/7g12/dg28/77g17/5ff",
  "fffffffdg17/dg19/eg80/dffffeeffeg163/eeeeg27/ddg10/ddfffeefeg10/efefffefeg51/eeefffff7",
  "g27/cfeg25/7fffff7g65/7g50/dg67/"]

/-- Packed bitset 5 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask5 : Nat := sunMask% [
  "g219/eeg22/eeg27/efeg10/eeg16/eeg15/dg115/77g82/7g44/6fefff6ffdff7fdg16/4fdffffddffeff",
  "dg14/66g11/4ddff65fdg136/eeeffff7g10/cg10/efe6fffddfffffcg16/eg16/7fd7fefeg27/effeefff",
  "dfffdfffefffffffdfdddfffffffcfecg14/effefffffffffdfdffcdffeg25/7g11/7fffff7g65/eee6fff",
  "feeeg19/4ff6ff7ffd7fffdg39/6fe6g15/7fe7g110/eg37/dg23/dfffffdg15/eg13/dfffffdg10/eeg17",
  "/eeffff5effff57fffcf4ffffffff5df4ffffffffdfddg16/7g17/c7ffef66ffffeeg16/eefcfffeffffff",
  "fffdfffffffffccd44ffddg22/ef6fffffffffcdcfffffeef7fe76g23/eg76/e6ffeeffffeg16/7fffff4g",
  "13/cg10/6g28/76eg10/effff47fffffff77fffeg21/eg25/d75fffffffdfffdg31/5fffff6fff7g25/eff",
  "eg20/eff6g26/e6f6g23/7g23/7g11/7g45/7f7g15/7ffffeefefffeg22/dffdg12/dfffffffccfcefddfd",
  "dg19/eeg11/cfcffcdfceg41/7fffff7ffffffff7ff7g26/7g11/7fffff7g11/eeeg14/7fffff6ff6ff7ff",
  "77fffeg39/eeeg10/6fefff7g34/dfffffffdfff7fff7g11/5fdfffdfdfffdg26/dfffffffff"]

/-- Packed bitset 6 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask6 : Nat := sunMask% [
  "g219/eeg22/eeg27/efeg28/eeg132/7g82/7g58/dg16/cfdffffddfffffdg15/eg17/dfdg143/7g29/dff",
  "fffcg16/eg16/7ffffefeg27/efffefffdg15/dfddffffffffeffcg17/eg11/dffcdffeg25/7g11/7g79/e",
  "feg25/7ffdffffdg58/7g151/dg23/dfffffdg15/eg30/eg18/eefffffeffffd7fffdf5ffffffff5dfdfff",
  "fffffdfdg35/cg12/eg17/efffffefffffffffdg11/dcdfffdg24/7g10/ddfffffeeg111/effffeg16/7g1",
  "9/eg10/6g41/effff67g60/dfffffffffdg35/dfffffeg29/effeg20/eff6g26/eef6g59/7g47/7g15/7g1",
  "52/7fffff7g68/efeg14/7fffff6ff6ff7fff7fffeg39/eeeg51/dfffffffdfffffff7g11/dfffffdg42/"]

/-- Packed bitset 7 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask7 : Nat := sunMask% [
  "g219/eeg22/eeg27/efeg10/eeg16/eeg131/77g82/7g50/7fffff7fdg16/4ffffffdg21/66g11/6dfffe5",
  "g145/7g10/cg17/ddfffffcg16/eg18/d7feg29/effeefffdfffdg11/dfddg10/ecg14/effeg11/dg32/7g",
  "11/7fffff7g65/efe6ffffefeg19/4ff6ff7ffdffffdg39/6fe6g15/7fe7g148/dg23/dfffffdg29/dg16/",
  "eg18/eefffffeffffd7fffdf5ffffffff5dfdffffffffdfdg35/c7g11/eg17/efffffeg22/4dg28/7g11/d",
  "fffffeeg220/77g25/eg25/d7ffffffffdfffdg31/dfffffeg53/eff6g26/e6f6g47/7g11/7g45/7f7g15/",
  "7g152/7fffff7g68/eg25/6fffff77fffeg52/6feg38/dfffffffdfff7fff7g11/dfffffdfdfffdg36/"]

/-- Packed bitset 8 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask8 : Nat := sunMask% [
  "g243/eg28/eg12/eg234/7g46/efff7fffff7fdg16/4ffffffdg21/7g12/4dfffeg168/eff6fffdg101/dd",
  "dfffffffffecg27/dfdg32/7g11/7fffff7g73/efeg28/dg292/eg46/7g11/dg37/eg32/eg24/cfcfffdg2",
  "5/7fffffffffcfcfffffeg30/eg76/eeg165/d75g11/dg91/eg92/7g47/7g66/dfffffffecfcfffdfddg32",
  "/cfcffeffeg48/7g68/eeg15/7fffff6ff7ff7ff7g57/7feg50/7fff7g11/5fffffdfffffdg26/dfffffff",
  "ff"]

/-- Packed bitset 9 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask9 : Nat := sunMask% [
  "g216/effeeg19/effeefcfffffdffdg14/dfecefffffffcffceg13/efeeffffceg126/77fffff7g18/dfff",
  "f7g24/dddd5ddddffdg23/7ddffffdfddddg11/7g19/7fff6f7fdf7g14/4efffffdfff7fffeg13/66effff",
  "fffff74df6fe4ff6g119/7g12/effeeeffff7fffff7g15/ef67ff7d5feffd4cg12/effeffffecf4ef6de4f",
  "fffd5fefffeg25/effeeg19/dfdddfffffffffccg14/eeffffeeefefdcddeffffff7g53/7fffff7f7fff7g",
  "25/7fffff7fffffffff6ffe6feffefeg12/effe6e5fff6e4fffc6g18/7f7f77g18/effefffffcffffffff4",
  "f5fc7effffeeffef6g16/7f6fff66f6fc4g13/4cfd65f5fd5f4ffc4dg21/ef6g120/7g29/dfffdf5fffd5g",
  "12/5f5df5ffffff5fddddg14/7fffff5dffdfffdd5f5fd56eef66effff6g12/efff6eccfffe4efff4g12/4",
  "ccf45dddff55ddf5dg12/efeffffccffccdcfc44fcfcc76fe66g18/efff6effffff4eff4cg12/647f4ffdf",
  "ddd77ff7g31/45fec4fffeffeg18/7ffff44ffffc6g16/4fdcff777fff55dg16/77ffff4ffffc55fff445f",
  "ffffff77fffeg14/efff7ff6fff76efef7g12/4ffd75ffffff45ff7dg12/e6feffffffffc5fdf5ffffffee",
  "effeg48/e4ff6d7f5d5dg18/e67ffff46dfdf77fffffffff66ff66effff6g13/7ff7fffffff6fff6g13/76",
  "7f67777ff76ffffeg12/ee7ffff67fffe77fff6f7fe6eeefefeg17/efffefddffdfceffcdg12/cccfcfddd",
  "ffdg30/cdcfcceeefef7g10/7g27/dd7g12/dfdddd7f5fd55fddddg14/7fffff5fffdf5df55f5fddffffff",
  "ffeff7g15/effffff6fffff67g16/77g32/6effff6fefffeeeg12/7g18/ddffff5ffd7dg13/5fd7f55ff7d",
  "75fdg16/7ffff75dfffddffdffffff"]

/-- Packed bitset 10 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask10 : Nat := sunMask% [
  "g219/eeg22/eg11/dg16/edeg10/ceg22/eg127/7g100/dg32/7fffff7fdg16/cg40/74dfffeg139/efeg2",
  "6/eff7fffffffffdg23/cfcg13/eg29/efffeg21/dddfffffffffccg27/dddg105/7g18/efeg22/7fffffd",
  "g52/cg19/eg28/7ef7fd5g17/77fffffffffccg22/eg178/7g11/ddg39/eef6g26/eg23/ecfcg39/cfcfff",
  "ffeffffef6g23/eg25/77f7g46/eeeg113/7g25/7g25/df5g11/dg91/6g39/dg16/eg104/eefeg29/dg20/",
  "ecfcg39/cfccfeffeg40/dg17/dfdfffffffffdfdg27/dfdg14/eg25/7fffff7g52/effff7feffffeg100/",
  "dfffffffff"]

/-- Packed bitset 11 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask11 : Nat := sunMask% [
  "g219/eg23/eg11/dg17/dg11/deg16/eg132/77g133/7fffff7fdg16/5g28/66g10/74dfffe5g220/eg29/",
  "effeeg19/dffddfffffffffecg14/efffffefffefddfdg118/e6ffffefeg22/7fffffd7g45/eg16/5fc7ff",
  "fffeg22/7fffff6ef7ff5g17/77g11/dg23/6g160/d7g14/5df5ffffffffdddg35/d7fffffefffffeg17/e",
  "fffffefffff7g17/5g35/cfffff5fffffefffef6g23/eg77/6g112/77fffeg21/6g25/d77fffffffdfffdg",
  "27/df7fffffffeg53/7ff7g26/e7ffffeg44/7g57/7g17/7feffeefeg26/dffdg20/dffdg44/effeg42/7g",
  "44/7g11/7ff7ff7g11/eg18/effffff6fffff77g16/77g38/6fefffffeg32/dfffffffdg17/dfffffffffd",
  "fdg27/dg10/"]

/-- Packed bitset 12 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask12 : Nat := sunMask% [
  "g219/eg20/effeffeffffffffdg26/effdg14/efeeffffceg152/dg37/dg33/dfdfdg32/7fffff7fdg45/e",
  "eeg10/cdfffecg220/efffeg25/efffeg19/dffdg10/ecg14/eeg11/cfdeg60/7g11/7g41/7ffe6ffffefe",
  "g16/7f5fffff5fffcg46/efffffeffffffffdfdfcffffffeeffffeg16/7f6ffff6f6ff4g13/7fff77fffff",
  "feg28/7g150/dfffff7fffd7g12/5f7ff7ffffff7fdddg15/7fffff7fffffffffdfdfdfeffffefffffeg12",
  "/effffecffffe4ffff6g12/7ffff7ffffff7g17/eg10/ecffff6dffffe7efeeeg18/efff7effffff7eff4e",
  "g24/7fff7g31/cdfecg118/eg26/6efef7g24/7dg16/eefeffffffffcg66/7ff7g25/eefffffc6g15/efff",
  "feg22/7g11/eg17/7fffffffeffffeg12/ef7fffff7fffffffffefffeffeefeg26/dfffffeffeg14/dffdg",
  "44/eefff7g40/7g12/dfdfdg27/7fffff5fffdf5ff7dfdfdfffffffffeg18/eg12/67g16/77g32/6effff6",
  "fefffeeeg32/dffffdffdg15/7g11/dfdg16/7fffff5g15/"]

/-- Packed bitset 13 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask13 : Nat := sunMask% [
  "g246/eg35/efffeg175/dg71/dfffddg37/7g33/eg13/eg11/7fffefefffeg217/efffeg25/eg26/ddg10/",
  "cg14/eg14/deg60/7g64/eg17/e5fffff4fffd7g42/eg17/cfffcfeffffeg24/6ffff7f7ff5g17/67fffff",
  "fefffcg175/dfffff7g17/7g41/dfffffdfffffeffff6fffffeg17/ecfffff6ffff7g12/6ffff7g24/eg10",
  "/ecg10/effffe6g23/eg10/dg17/4g47/cdg113/7g30/6ffff7g12/5ffff5g11/dg12/eeg10/c7fffdg64/",
  "6g25/eg10/dg12/66ffe6g19/7g28/7g11/effffeg30/efffeeeeffeg25/dg23/dg41/dffffdeeffff7g40",
  "/7g12/dfffddg36/dffffdfffffdg40/77g16/77g40/eg37/dfffffdffffdg13/7ff7g32/7fffffffffdff",
  "ffff"]

/-- Packed bitset 14 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask14 : Nat := sunMask% [
  "g216/effeefffffffdf7d5g13/efef7f47fd5g13/dfecffffffffeffccg13/5ffffff74effffffffdffddg",
  "121/dfffddg66/dg17/dffdddg27/effff7ff7f7fdg15/eceg28/dg10/64dfffeeg125/7fffffffffdffff",
  "dfffff7cg19/eff6ffffffeffcfcdf7ff5ffffffdffdfdfffcfcff6cfcfffffdeeg10/dfffdg13/eefffeg",
  "18/dfffddffffffeffecfdfdfdfffffffdffffdffffffefcfdefffffffffefefffeg26/cffdg14/4f5ffcg",
  "11/e5ffdfdffffff5fddffff5fffdf5ffdcffcg16/7f7fffffffdfffff7fff7f5fffdg15/efeeg24/dfdff",
  "ffffdfeffffffffefcfeffeeeffffffdffdddg19/7fddg16/de4ffffffeffccfdffdddffffff7ffdfdfffc",
  "fdfffeeeeffefcg120/df7fffffffffdfffff7f7fff5g17/7f7g11/ddff5f5fffffffff7fffffff5fffdff",
  "dffdfffff6eee6ffffeffdg11/dfffffeeffff6g17/4ece4fffffffffdfdg13/dfdfffffceff4ececfffee",
  "efffeee6ffffffff7f5dg11/dg10/dg14/77f5g28/dfdg14/eeccg108/7fff77g10/7ffffffff7fffdf7ff",
  "f77g17/5ffd75g11/dfffff5ffffff7g11/57fdffdffdfdg12/dfff5dg37/e5f7g25/dffffdff6ffc7f7ff",
  "fceefdc66ffeffeg17/7g10/77g16/7g11/efffef7g23/6effefffffefeeefeffefeffdfffddfffffffeg2",
  "8/cecccdg12/dfdfdfffffffdfddffffffffcecdcceeefef6ffeeffffefedfffdfffffffdffdg11/ddg27/",
  "dccd5f5dd7ffffffdfdfffff5fffcffcfceffcfcf6ff67fffeg15/6fefff67f7ff7ff7g14/7fff7g14/7ff",
  "7g13/e7efff77eeffefeffe6ef77fffeffff7fddg12/ee6f7g20/64ecg32/64fffeedffddeeecf"]

/-- Packed bitset 15 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask15 : Nat := sunMask% [
  "g232/7g17/7f67ff5g25/efffdg13/7ffffff7g14/dg125/ddg88/dg38/7g17/eg41/efffffeg290/eg91/",
  "7g16/eg12/7g39/7g13/7fff7f7g21/eg36/eg433/effffffffeg17/7g38/7ff7g47/eeg124/7g12/dg28/",
  "77g11/dfffff5g125/dffffffeefffeg208/efeeg15/eg28/dg29/cdffffd7g24/effffeg25/7g14/7g50/",
  "efffff7ffeg24/dg16/7g20/7g35/7g16/"]

/-- Packed bitset 16 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask16 : Nat := sunMask% [
  "g231/dg18/7ff7ff7g15/ecg11/cg21/7feg134/dfffddg84/dffddg28/efffffffff7fdg15/eceg28/dg1",
  "0/64ffffeeg135/dffffdffffffdg19/eff6ffffffeffdg23/cfcff6dg66/ddfffffffffecg27/dfdg61/7",
  "g43/7g25/7fffffffdfffff7fff7f5fffdg15/efeeg24/dfdffffffdfeg252/dfffff7fffff5g17/7f7g11",
  "/ddg14/7g11/dffdffdg14/eg21/eg24/cecg27/dffffffefffecfcfffeeeg17/7g38/77f7g47/eeg133/7",
  "fffdf7ffff7g17/7ffdf5g11/dg12/7g17/dffdg14/dffffdg37/eg28/dg10/dffffffceeffeg25/7g10/7",
  "7g16/7g107/eecfcdg24/dfdfffffffffcecfcfeeefeg10/efeg12/dffdg11/ddg28/ccdg12/dg11/cffdf",
  "feffffeg25/7fffff6ff7ff7ff7g50/efffff77feg24/dg16/7g21/7g34/7ffffffdfffffffff"]

/-- Packed bitset 17 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask17 : Nat := sunMask% [
  "g246/efffff77ff7g25/efffeg13/7ffffff7g136/dfffddg66/dg17/dfffddg37/7g59/7fffffeg220/ee",
  "g52/dfffddffffffefffcfffffdfffffffdg15/deg11/eg48/6g16/eg12/7g47/dfffff7fffff7g47/dg10",
  "/eg10/efeffffeffffffdfffddg19/7ffdg17/e7ffffffefffcfffffddg17/dg144/dg11/5g17/7g29/7g1",
  "1/dfffffdfffffeeff6fffffffdg11/dfffffeeffffeg17/6eff6g11/dg13/dg11/deffffffffefffffe6g",
  "10/5dg11/dg25/7ff5g47/cdg137/dg24/dffffdg11/dfffffdg18/dg23/dfff5g41/7g25/dg10/dffffff",
  "cfffdc66ffeffeg17/7g28/7g11/eg30/effefffffefeeffeffeffffdffffdfffffffeg28/dffffdg24/dg",
  "11/deffeceeffff7g23/dg45/ddffffdfffffffdg11/dffffdfffffdf6ff67g19/6fffff6ffffffff7g14/",
  "7fff7g31/efffff7ffeffeffffe6ff77g11/dg12/eeg23/6ffeg32/6fffffefffdffffef"]

/-- Packed bitset 18 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask18 : Nat := sunMask% [
  "g232/5g17/7ff7ffdg29/dg161/ddg88/ddg37/7g17/eg47/eg309/dg89/eg70/7g60/eg28/ddg19/7ffdg",
  "48/dfffffdffffeffffffcg247/eg26/eg38/effffffffeffffff7g10/5dg11/dg25/7ff7g30/dg16/cg13",
  "8/dg41/dg125/dfffffdg11/cg115/eg17/eg74/effeg15/effffdg53/cdg35/ef7fff7g19/6g65/efffff",
  "7fffffefffff7g32/7g23/eg32/7g14/ef"]

/-- Packed bitset 19 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask19 : Nat := sunMask% [
  "fc2e58488470591d5fffffffee2672dd155fffffff6baf724804dfcc8ed8599d51480652591f5fff14ffff",
  "ffff4a06d0cf65f0d80450f43cf0f484f0f5f5fffffffff6a6f3f41ff0f71df1f504f0f515f1fc0ff0f517",
  "f1fd15f1ff0ffff515fff406fffe04f2f645f0f737f3ccfc88ffffffd99dffffffffefaeaadd9d9bdbdd99",
  "c9fd88cf9c88dcae88d99df9c9accfffdf8ffa9c9fecceefcecffcc8cd88d88c88g108/4f2f00428f04531",
  "f1g13/571ff5g12/622f22ffffffd31f11420f41420ffff21f1f460f2f4a0f18c24f00f20f41ffffffdd95",
  "1ff5f55fffffffef272fc4158fd31d1fffffffc0fc4fcf464ff1f51fc024cfe80f0ff8141fc40f2fffffff",
  "c0450fd4044f4ffc004ff6005ff51fffffffeffe2f4ff5225ff511efff88ffffff4ff6005ff5114ffc404f",
  "ff0ffff51f4ff62f4ff410cff5087ff6227d3d1968b41079351fffffffeeaeaa6c3500ffffffff24816826",
  "0ffc2628f9fd9f68f64068af0ff8741f6cb6afea2510e86520782f00f62ef2f88c8ff1151ffffffff626a6",
  "f4f54cf33593f10f02f04400fc8f88fffffff0fc40f02f1ff05f1ff5062ffa2636f04500f4440f442c12c0",
  "a61f71f51fffffffe62632547510f33551c12c105175115cf6117135114f2458402f1ff0341f44663fca24",
  "10c0f510ffffff543c04549400dddf9fffffffff7f2a541500579f15d51400551400ffffff751511541440",
  "541f0ff4145f54f62f7e367fffffff545400ffffffc08f04db9f9fffffffe62f2e663fa6537f15490f0440",
  "0f244c0f04511f1f400ff4402f0ff11f1f6f8f2f4a8f14f2ff265fff044f2f20628ff053ff1fffffffe66f",
  "67461f41531f11fffffff20f006f0f00531f1f420f40622f2ff3ff1ff62f2f4a1f10c24f00520f00f42c86",
  "f0c485g13/6f6e6fc5fe4f31595ffffffff9c8cfc86f4fffffff88ccff24f8ff23efff406affa26fffffff",
  "ff004854ffd444ff5005ff51fffffffeff732cff5f45ffd114ff5024ff5004ff7005ff5134ff550efffaff",
  "ffd9fcff72fcffdf8cff5005ff5004c2c20f084f051171fffffffe62f22c4154073f511d98c88400408fff",
  "fffd99d99511573444f4fffffff4606g14/510480462c824484f059151fffffffe62622551591df1511450",
  "40062262a4c0600733733ffffff640f0ff0141f773f3f6a0510c24500500f18442f3040a430711d3ffffff",
  "fe62636461534fbbfbbcb8cff5005306c0632f3373f400470f00f3ff89cbf4c2f7f4a0430c06530580430e",
  "eaeab66a62373373fffffffef26f766372373373363a62b6236236ef6237337336226f3f32f2ff6f77f666",
  "66f6a2f3g18/7ffb733ff373fffffffff7733ff3733ff3733fff7f7fff733fff733ffbffbff77f7ff7f7ff",
  "f777fff7f3g15/3733442d4f44840055551fffffffe6a623461514ffbfbb4f04104484804c2e02555519f5",
  "1551444ffff4141g13/c44500540f00662fafc0ff9c5f1f9fffffffe62fa2441f80531f91450f80400fc04",
  "f0f81711f914f0fc0402f8ff01f9f450fff4e0f9fc04f80511f9fffffff4f8f017f373fffffffef36234f5",
  "f4f5f15114f06014f14015f9751df9d9fffffff4f4f0fff541fdf1f3f7f2633cfcd8bffac89g12/511ffff",
  "fffffe666f6dc9dfa5315f16104f24004f04ef6f05115f14804f0400ffff094ff4f06ff4e44f4c045faffa",
  "efa"]

/-- Packed bitset 20 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask20 : Nat := sunMask% [
  "fc2e5048847059155fffffffee26725d155fffffff6b2f7248045fcc8ed8591551480652591f5fff147fff",
  "ffff4a0650cf65f0580450f43cf0f484f0f5f5fffffffff626f3f41ff0f715f1f504f0f515f1fc0ff0f517",
  "f1f515f1ff0ffff515fff406fffe04f2f445f0f737f3ccfc88ffffffd99dffffffffefaeaadd9d9bdb9d99",
  "c9fd88cf9c88dc8e88d99df9c98ccfff9f8ff89c9fccceefcecffcc8cd88d88c88g108/4f2f00428f00531",
  "f1g13/571ff1g12/622f22ffffff531f11420f41420ffff21f1f460f2f4a0f10c24f00f20f01ffffffd195",
  "1ff5f55fffffffef272fc4150fd3151fffffffc0f40fcf464ff1f51fc0244fc00f0ff0141fc40f2fffffff",
  "c0450fd0040f4ffc004ff6005ff51fffffffeff62f4ff5225ff511cfff88ffffff4ff6005ff5114ff4404f",
  "ff0ffff51f4ff62f4ff410cff5007ff6227d3d1168b41079351fffffffeeaeaa6c3500ffffffff24016826",
  "0ffc2620f9fd9f68f640682f0ff8341f6c362f6a2510e86520782f00f62ef2f88c8ff1151ffffffff62622",
  "f4f544f31513f10f02f00400fc8f88fffffff0f440f02f1ff01f1ff5062ffa2632f04500f0040f442c1240",
  "a61f51f51fffffffe62632543510f335114124105135115cf6115135114f2450402f1ff0341f44263f4a24",
  "10c0f510ffffff543c00549400dd9f9fffffffff3f22541500571f11551400551400ffffff551511541440",
  "541f0ff4141f54f62f7e363fffffff541400ffffff408f04d99f9fffffffe62f26663f26531f15410f0440",
  "0f244c0f04511f1f400ff4402f0ff11f1f4f0f2f4a0f14f27f265fff044f2f20428ff053ff1fffffffe66f",
  "67461f01531f11fffffff20f004f0f00531f1f420f40622f2ff3ff1ff62f2f4a1f10c24f00520f00f42c86",
  "f08485g13/6f6e6f45fe4f31595ffffffff9c8cfc06f4fffffff88ccff00f8ff236fff406affa26fffffff",
  "ff004854ffd444ff5005ff51fffffffeff7324ff5f45ff5114ff5024ff5004ff7005ff5134ff550efffaff",
  "ffd9f4ff72fcffdf8cff5005ff500442c20f084f051171fffffffe62f2244150053f511d98c88400400fff",
  "fffd99d99511573444f4fffffff4406g14/510400442c024084f051151fffffffe626225515115f1511410",
  "4006226224c0600733733ffffff400f0ff0141f77373f4a0510c04500500f10442f3040843051153ffffff",
  "fe62632441530fbbfbbc98cff5005304c0632f3373f400470f00f3ff89cbf442f3f4a0430c06530500430e",
  "eaeab62a62373373fffffffef26f36637237337336326236236236ef6237337336226f3f32f2ff6f77f666",
  "66f6a2f3g15/7f77ffb733ff373fffffffff3733ff3733ff3733fff7f3fff733fff733ffbffbff7777ff7f",
  "7fff777fff373g15/3733442d0f44840055151fffffffe62623441510ffbfbb4f04104404004c060255151",
  "1f51551440ffff4141g13/c44500540f00662faf40ff905f1f9fffffffe62fa2441f80531f91410f80400f",
  "804f0f81511f914f0fc0402f8ff01f9f450fff4a0f9fc04f80511f9fffffff4f8f017f373fffffffef3623",
  "4f5f4f5f15114f06014f14015f1711df9d9fffffff4f0f0fff141f5f173f7f2633cfcd8bffac89g12/511f",
  "ffffffffe666f6dc9dfa5315f14104f24004f04cf6f05115f14004f0400ffff014ff4f06ff4e44f4c045f2",
  "ffaefa"]

/-- Packed bitset 21 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask21 : Nat := sunMask% [
  "ffff7fffcffeg16/7effff7g12/6ffdfdg11/ddffdffeg26/6ff4ffdfdcfffeffffcffeg23/cfffdf5fffc",
  "f4fffff5ffdffdffdffdffdffdg26/6ff4ff7ff7fffeeeg21/eeeg11/dfffffcfffffdfffffdg27/eeg17/",
  "ecg110/ef66ffefeeg37/e6f67g13/eefeg14/e7f7g11/6fff7ff7fffffffffddg17/effcffcffffddffff",
  "ffffcfecfffdfdffffffffcefcg14/ccfefffffffffedcffcdfcg119/deg13/efeeefdff7g10/cfffe6eff",
  "fffffffdffdfffffcg14/cffeg14/d7fd7g133/7g11/7g71/efe76ffdcdeg19/4ff5ff7ffdffffdfdg13/d",
  "ddfdg37/45fd4ffffffffeffeg13/6ff6effffeeffff55fffff4fd4ff5fd5f5dffffdffccffcg14/efeg21",
  "/ef6fffcffeg16/6fffff5dffff5g21/dfdfffcfddg14/6f6g11/5cff7feefeeefffffcg15/6feeefeffec",
  "f7fdg10/deefffdg10/ecceg14/7dg16/effedffffeefffddg17/7efffffcfffd5ffffdf6fffff7ffff5df",
  "ffdg24/6g10/dddffffccg25/7g24/7f7g57/eef6ffeffeg19/7ffffffff77fffef6ff6effff7f7g26/77f",
  "7fffffffffeffffe7ffefeef77ffedg21/6ff7dg13/e4ff5fd5f7ffffffffdcffdg14/7g11/6f7ffdfffff",
  "effeg26/6ff6g17/77ffff7fffffffffeg16/e6f6g59/7g11/7fffff7g27/7f7g15/7g112/7g23/7fffff7",
  "fffff7fff7fffff7g37/7g15/7g14/efeg23/4fffff55fffeffff7e45ffff5dfffddg21/7g11/edcfffffc",
  "dg31/dfffff7fdfffffffffdg58/"]

/-- Packed bitset 22 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask22 : Nat := sunMask% [
  "g219/eeg22/eeeg17/cg39/eeg131/7g47/7g35/7g11/7g35/efffffeffffddg10/ecfffdfdg11/cg15/ef",
  "efffffffffedcfffdfcg120/eg19/dff7g10/cfffe6g10/dffdfffffcg14/effeg14/d7g136/7g11/7g79/",
  "efeg25/7ffdffffdg15/ddg43/dg113/7fffeg25/7fffff5g21/dfdfffffdg15/6f7g11/5fff7g12/eg17/",
  "eeeffffecg15/eefffdg11/dg17/dg19/eg30/efffffcfffdfffffff6g10/5dfffdg24/7g10/dddffffeeg",
  "50/7f7g198/dg14/dfffffdg10/ddg34/dfffffeffeg53/7g26/e6f6g59/7g11/7g33/7f7g15/7g152/7ff",
  "fff7g53/7g14/efeg23/6fffff77fffeffff7eg87/dfffff7g11/dg58/"]

/-- Packed bitset 23 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask23 : Nat := sunMask% [
  "g52/dg11/dg33/7fffffdffffffeg31/efffff7fffdfefffff7ffffffffdg35/6ff6ff7ffffffeg23/eeeg",
  "17/eg39/eeg18/eg112/eg44/e6feg32/eg18/7g12/ddg17/effdffcffffddffffffffdfecfffdfdg27/ef",
  "efffffffffedffffdg156/efffe6g34/effeg15/7g136/7g11/7g73/efefffdg52/dg44/eg25/6ffefffff",
  "feg14/7g37/eg53/dg27/dfdg21/6g17/7g12/dg15/6feeeffffeef7fdg12/efffdg28/7dg16/eg13/ddg1",
  "8/efffffefffddffffffefffff7fffffffffdg24/eg10/dfffffffeg111/efeg39/efeg37/7g12/effffef",
  "ffefffffffffdg45/ddg46/dffffffffeg26/7g53/e6feg105/7g17/7g136/7fffff7fffff7fff7g43/7g1",
  "5/7g40/cfffffd7fffeffff7ef7ffffdg27/7g11/eg40/dfffff7g11/dg58/"]

/-- Packed bitset 24 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask24 : Nat := sunMask% [
  "g29/eg17/eg16/dg33/6ff6ffdffefffeg31/efffff7fffffeg14/dg35/6fffff7ffffffefeg21/eeeg17/",
  "eg39/eeg129/efeg80/eg18/7g12/dg21/dfffffffdg16/dg28/eeg11/efffffdg136/efeeeg15/eg39/ef",
  "feg238/efeg56/ddg43/eg35/effffdg14/d5fdfffffdg21/efeg23/eg57/dfdg21/7feg12/eff7ffeffff",
  "fffffdg15/7g11/7fdg16/dg28/7g51/efffffeffffdffffffeg40/eg18/eg218/effffffdg45/d5g29/7g",
  "11/effffdffffffffeg26/7g53/e6feg105/7g17/7g152/7g59/7g40/efffffdffffeg12/dg39/eg40/dff",
  "fff7g70/"]

/-- Packed bitset 25 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask25 : Nat := sunMask% [
  "g219/eeeg21/efeg17/eg39/eeg129/ef6effeg58/eg17/e7f7g15/7ff7g31/efffffffdg16/dg28/eeg11",
  "/edfffedg122/eg15/efeffff7g10/cg18/dfffffcg17/eg17/d7g217/efe7ffffefeg19/4ff7ff7ffdfff",
  "fdg58/5fd7g35/effff57fffffefffffffdff5fffffdffffffeg16/eg23/7g23/7fffff5fffffdg21/dfdf",
  "ffdfdg15/7f7g11/dfff7g59/dg11/dg67/7efffffeg11/eg10/5g29/6g11/dfffffeeg220/7g53/7fffff",
  "fffdg35/dfffffeffeg53/7g26/e6f6g105/7f7g15/7g152/7g59/7g14/eg25/6fffff7ffffeg52/efefff",
  "ffeg32/dfffff7fdg68/"]

/-- Packed bitset 26 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask26 : Nat := sunMask% [
  "ff7ffbfffffbg17/6g22/dg11/dbg32/6ff6ffdffaff7efbfffffbg13/ee7f7fd5ffag13/d77f3fffffffd",
  "dffbg14/77fffc5eg10/6ff6ff7ffbfffebag22/eefffffbg15/ebbffffdffffffbg21/eeg18/eg110/7fe",
  "bffffbg38/a6fabg10/bg15/7fbff6ffefffffffff7ffff77ffbfffffffffddg15/efaffddfag14/cfecff",
  "fdfdg22/d9ffecfefffffffffefffffdg113/7g22/eefeeff77fbg13/a66g28/77fffeffeg14/b7ffbg113",
  "/bg47/bg11/bg19/dg24/7efefffffbg20/55fbg26/ddfbg14/ddg25/eg10/9g14/e6fafff7ffeg13/d6ff",
  "efd5fdffdff9g15/5f9fffefeg21/7feg20/66ff7f75g16/e6fefffffd7ffdfdg20/e6feg12/efffffffff",
  "efefffdbg14/6f7e6fddfeg17/eefdd7g22/7ffff5d7g15/8g117/bfffdg15/7fffff5f5fbg17/bfffffff",
  "dfffbg19/7f7g23/eeag59/bg19/7g12/effffafffag112/eg26/77feg15/7fe7g31/e6eeg29/bbg16/bff",
  "f77g17/7bbg11/bg20/7g17/7g113/7fbfffff9g14/77faff55fbeg14/7ff6ff5ff7fddf9g20/5dg14/6f1",
  "7g13/bg15/77b7ff5feg22/7d7ffffbg21/5g11/eg34/777fffdfdg15/977g28/d5g26/"]

/-- Packed bitset 27 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask27 : Nat := sunMask% [
  "g52/dg11/dg33/6fffffdffffffefbfffffbg13/efff7fd5ffag13/dfff3ffffffffdffbg14/7ffffdg12/",
  "6ff6ff7ffbfffebag22/eefffffbg16/bbg11/bg21/eeg18/eg112/ebffffbg38/a6fabg10/bg15/7fbffe",
  "g12/7fffff7g12/ddg17/affddfag14/cfecfffdfdg26/eefefffffffffefffffdg143/7ffbg13/a6eg28/",
  "7ffffeffeg14/b7ffbg113/bg47/bg11/bg45/efefffffbg50/ddfbg14/dg26/eg25/effafff7ffeg13/d6",
  "ffffddfdffdff9g15/5f9fffefeg51/5g29/dfdg21/7g24/efefffdg15/6ffe6fdffeg17/efffdg23/7fff",
  "f5dg16/cg177/bg45/efeg79/7g12/effffbfffeg112/eg26/7g20/e7g31/eefeg29/bbg16/bg23/bbg11/",
  "bg20/7g17/7g121/bg14/7ffaff7g32/bg20/7g15/6fbg14/bg18/7ff7g25/dfffffbg21/7g11/eg34/7ff",
  "fffdg76/"]

/-- Packed bitset 28 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask28 : Nat := sunMask% [
  "ff7g95/6fffffdfffff7efbg19/efff7fddffag13/dfff3fffffffddg22/cfeg10/6ff6ff7ffbg218/7ffb",
  "ffffbg38/effeg11/bg15/7fffffffefffffffff7fffff7ffbfffffffffdg18/affddfag14/cffefffdg24",
  "/dbffeefefffffffffefffffdg143/7ffbg44/7g22/b7ffbg113/bg59/bg45/efefffffbg20/5ffbg26/dd",
  "fbg15/dg25/eg10/bg14/effafff7ffeg13/dfffffddffffdffbg15/5fbfffefeg21/7g28/75g29/dg22/e",
  "7g14/eg11/efffdg15/6ffeefddfeg17/efffdg23/7ffff5dg16/ag117/bg25/7g33/bg47/eg79/7g12/ef",
  "fffbfffeg160/eg32/eeeeg29/bbg16/bfff7g19/bbg32/7g17/7g136/7ffag32/dffbg20/5g15/6f1g14/",
  "bg17/b7g34/bg33/eg34/7fffffdg48/dg27/"]

/-- Packed bitset 29 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask29 : Nat := sunMask% [
  "g98/effeffdffefffeg31/eg15/7g276/eg44/effeg27/7ffffeg12/7fffff7g12/dg16/efeffdffeg14/c",
  "ffcfffdfdg22/ddffeefefffffffffefffffdg137/efeefff7g17/7g28/77g22/7g222/efeg27/5g47/dg2",
  "5/eg35/eg17/effdfdg27/efeg23/eg21/7ffff7g17/effeg32/e7feg12/eg11/efffdg17/7eefdffeg17/",
  "eefdd7g22/7ffff7f7g15/cg121/dg21/df5g78/eeg79/7g12/effffffffeg112/eg47/eg32/e6eeg70/7g",
  "34/7g17/7g139/eff5g24/dg28/7g15/efd7g30/7g29/7dg39/eg35/7ffffdfdg17/7g28/d7g26/"]

/-- Packed bitset 30 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask30 : Nat := sunMask% [
  "g29/6g34/dg33/6ff6ffdffefffeg25/7fffffeg17/7ffffffffdg23/7g11/6ff6ff7g223/eg47/eg27/7f",
  "fffeg12/7fffff7g12/dg18/effdffeg16/ecfffdfdg26/eefefffffffffefffffdg136/effeeg21/eg28/",
  "7g23/7g222/efeg56/ddg16/dg26/eg35/eg17/efd5fdffdffdg21/efeg23/eg24/7f7g27/7ffdfdg20/e7",
  "feg12/efffffffffefefffdg15/7ffe6fdffeg17/efffdg23/7ffff7g17/cg224/eeg79/7g12/effffffff",
  "eg112/eg26/7g20/e7g31/e6eeg105/7g17/7g136/7fffff5g27/7fdffdg20/7g15/7fdg33/7g28/d7g38/",
  "eg34/7fffffdg48/dg27/"]

/-- Packed bitset 31 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask31 : Nat := sunMask% [
  "fffffffffdf7ffffdfffffffff6ff6g17/eg17/7ffffffff7fffff5dg10/5ff7ff6ff6ff5ffefffefffff5",
  "f7fff5g11/7fffffff6g11/efff5f7fffff7g33/7f7g11/7g218/efeeg10/dg35/e7ffffffff7g11/6ffff",
  "f5ffffeffffff5fdffffffffe4ff7fffffffffdg21/dfdg17/cffffdg16/eefffffddfffeeg11/efffffcf",
  "fffffeeefffffffff5dg16/5e6g10/dg10/7dffff7f7g15/5dg10/7d7fffffeg21/7fffffffffeeefeffff",
  "f7g15/6g28/77g10/7ff7ff6ff6ff7ff7g110/effefdg17/efffeg17/effffdfffffdg15/eg11/efffffff",
  "dg16/efefff7f7g21/5f7g27/7f7ffffffff7g12/7ffff7g11/5ffeg16/dg18/effffffffdfcefffffeff5",
  "fdfff7g23/efeg18/effffeeg10/dffffffff67ff7f7fff7g16/eeff5fd7ff7g10/effeffffffff67fefff",
  "5ffffffffefffffff7fffffdf5f7g13/7f7f7fdg23/dd7g16/7fffff7ffff777fffff7fffffffff57g118/",
  "df5f7fdg12/7ffffdf5f7ffffffffddg28/7g12/7g16/dffff6efeefff7f7fff7g17/7g10/77fefff7eeff",
  "ffffff77f7ffffffff6fffff7ffff77fffff7ff7ff6ffffeeffef6effefdf5f7f7fdg10/76f6g21/dfffd5",
  "7fff77g10/e6fffffddffff6fffff77f7fffffffe6ff6feeeeffffffff7g12/eeffffffeg10/effffffe7f",
  "ffffff77g11/6feg40/7g41/7f7g20/7g11/7g17/7g142/dg12/dfdfffffffffdg37/dffffffffddg14/7g",
  "14/7ef7ffffeg10/ecg11/d7g14/efeg21/efffffeg16/7g11/77ffffdfdg10/54fffff4fffff7fff77g11",
  "/7fffffd7ffff76ffff57g14/"]

/-- Packed bitset 32 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask32 : Nat := sunMask% [
  "g11/7ffffdg12/6g17/eg26/7g23/6ff6ffdffefffefffffff7fff5g19/eg11/efff7f7fffff7g47/7g220",
  "/eg47/e7g20/6g10/eg18/7ff7fffffffffdg21/dg19/effffdg16/eeg10/eeg11/efffffcg18/7g41/7g6",
  "5/7g10/eefeg21/6g55/7g219/efefff7g64/7g12/7g16/5ffeg16/dg18/eg11/effffffff5fdg27/efeg3",
  "5/dfffffffff7ffff7g20/efff7ff7g25/67feg12/eg15/5f7g15/7f7g26/d7g16/7g10/7f7g15/77g120/",
  "5f7fdg73/7g133/efff5fff7fdg11/6f6g25/d57g15/e6g11/7g16/e6ff6ffffeg40/effffffe7g20/6g42",
  "/7g41/7g34/7g17/7g167/dg77/7ef7ffffeg23/d7g14/eg23/efffffeg16/7g12/7ffffdg19/7g22/7g11",
  "/77g20/"]

/-- Packed bitset 33 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask33 : Nat := sunMask% [
  "g16/dg81/effeffdffefffeg11/5g11/7fffffffeg15/7g276/eg11/dg35/efffffffff7g17/7ffffeg17/",
  "e5g12/dg21/dg24/dg23/ddfffeeg11/efffffdg18/5g17/7g23/7fffff7g59/7g10/effeg21/7g28/77g2",
  "2/7g222/efefff7g23/5g29/7g40/5ffeg16/dg18/eg17/effdfdfff7g23/efeg35/dfffffffff7g25/eff",
  "fffffff7g23/7feg12/eg15/dg21/dg23/ddg46/dg121/5fffdg17/df5g53/7g16/dfffffffeefff7g70/7",
  "ffff77g11/effffffffeg112/eg29/eg17/effffffff77g54/7g41/7g34/7g17/7g142/dg24/dg46/ddg29",
  "/7g71/eg22/7g12/7ffffdfdg17/7g10/7g17/d7ffff77g20/"]

/-- Packed bitset 34 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask34 : Nat := sunMask% [
  "g16/dg63/dg11/7fffffeffeff5ffeg15/5g11/7fffffffeg15/7g288/dg35/efffffffff7g17/5ffffeg1",
  "7/e5g12/dg21/dg24/dg23/dffffeg12/eg24/7dg16/7feg21/7fffff7g17/5dg40/7g13/eg21/7g28/77g",
  "10/7fffff6fffff7g118/dg21/eg182/dffeg16/dg18/eg17/effdfffff7g23/eg37/dfffffffff7g25/ee",
  "ff7fffff7g23/7fefff7g22/dfdg21/dg23/ddg46/dg119/df5fffdg19/7g53/7g154/7ffeg32/7g17/dff",
  "fff6fffff7g28/7g20/eg26/7g55/7g41/7g34/7g17/7g142/dg24/dg46/ddg29/7fffffffeg63/eg22/7g",
  "12/7ffffdfdg17/7g29/7ffff76ffff77g14/"]

/-- Packed bitset 35 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask35 : Nat := sunMask% [
  "g16/dfffffffff6g47/7g17/5fffffeffeff5ffefffeg11/5g19/eg15/7g274/efeeg10/dg35/effffffff",
  "f7g11/6g10/eg17/e4g12/dg21/dg19/effffdg16/eeg10/eeg11/efffffdg18/7dg40/7fffff7g373/eg9",
  "8/dffeg16/dg18/eg20/5fffff7g23/eg37/dfffffffff7ffff7g20/eeff7fffff7g10/effeffffffff67f",
  "ffff5ffffffffeg15/dg46/dg172/dg12/7g47/7g12/7g129/6effeg20/7ffeg25/d5ffff77g10/eeg11/6",
  "fffff7g16/eeeeffffffff7g12/eeg33/7g12/6feg105/7g11/7g17/7g167/dg47/dg29/7effffffeg39/e",
  "feg21/efffffeg16/7g12/7ffffdg13/dg11/7g16/7g11/76ffff57g14/"]

/-- Packed bitset 36 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask36 : Nat := sunMask% [
  "ffff7fcfcff65f5f5fffffffef6f76dfff5fffffffeffffeg16/576fcf5e5f5fdg15/4fd6cf6ff6dfdffef",
  "ffeffffcef6fffdg10/effffffff6ffddf7fffefeffffffff5ff7ff5ff7ffddffff6g17/4ef6ff4fffff7f",
  "f7fffeeefffffffffdffffffffeffefefffffffffdffeffffeg15/dffeffdeg13/effeeffffffefffdeg11",
  "5/efef6ecfcff6df5f5g13/dffff7g24/df5f57eecfffde6g10/e7f7ffefffeffff57fe4ff7ffffffdfddf",
  "ff5fdg10/effff5ffffffddg14/dfdffffdfdfffffffffeeg10/6efffffffffdfcdffdccg220/eeefeffff",
  "ffffdfdg17/eeg11/eg10/dg11/dffeefdfffffffffeffffeeefeffcfdefecfffffffffdg18/7ff7ffffff",
  "ff7ff5ff5fdffffffff5dff5f75fddf7ffd5f77g18/7f5fdfff5fffffff7ffe6edfdcfedfdfdfffffffff7",
  "f7e5fff7f5fdfdfdffdg14/7fff777ffe6e7f7feg10/e6fff7e7fffffffff5fffffffffefeff6dfdfdg13/",
  "67fff6d7ff57cffffeffffff5d5f5fd55f5fefcffedcefcfffffffffef6ffeef76g12/6fff6fffdff6d7ff",
  "5fffffffe67f77f7ff4757df57g12/7f7f77575f5ff6df4f7effeffffffff67f6fff5f77cfffcefe7ff6f7",
  "fffffffdf7g13/7fff7fffffff7dg17/dff7ffffffffdddff75fdffffffff77fffff7g10/75ff7efffeecf",
  "fff65fff7fffffffefff76cffffe5ffff7fffffeffffff5fff77dffff76fff7effffefffffffefff6fffff",
  "fecfff665ffff67efefefffcf65d7fffffffffee7ff6effff67ffdg20/ddfdff7fffff5c7g27/ddfffeg10",
  "9/eef7edfecff7f5d7fffffffff6e76dg24/d5f77ffffff74cc7efc4g10/e6ffffecefedfedffffffffeee",
  "eefefeeff777f7fffffffff6eg14/effeffffffff7fff7f777f77ffeg15/ee6e6ffeff7g24/7g16/77g28/",
  "77g26/7f7g15/7g111/7fffffdfffff7f7g14/7ffffffffdfd7dg11/dfdfff7f5fd77fdfdf5f7fdfffffff",
  "ff7fffff5fdfdf5ff75f7fffffffffcfcff7g12/ef7e7f6fff6f5fff5fcffeffffffff5fff57dfdddfffff",
  "ff5f4fcg15/6e7fcfcdcfffeg16/55g16/dfffff7ddf7f5fdg13/7f5g11/77g11/7fffff5ff7g12/"]

/-- Packed bitset 37 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask37 : Nat := sunMask% [
  "g111/effffeg26/efffdfffffefeffffffffdfffffdfffffdg29/6fffff7ff7fffefeg21/efeg17/eg22/e",
  "g16/eeg129/ef6effeg58/eeg16/e7f7g15/7g34/5fffffffdg16/dffffdg23/6eg11/edfffcdg352/7g11",
  "/7g73/e6ffffefeg22/7fffffdffffdg41/e6g15/5g14/eg23/ef7ff57fffffefffffffdff5fffffdfffff",
  "feg16/eg23/6ffffffeg16/7fffff5fffffdg21/dfdfffdfdg15/7f6g11/ceff7ffeg25/7g11/7g18/dg11",
  "/dddg14/7g26/eeg22/7efffffefffff7fffffeg10/7g29/6g12/7fffffeg61/dfdg156/7ffffeg48/7fff",
  "fffffcg31/dfffffffffeefeg53/7fffffffffeg16/e6f6g47/7g29/7g27/7f7g15/7g152/7g59/7g14/eg",
  "18/effffff6fffff7ffffeg12/7g39/efeg38/dfffff7fdg21/dg46/"]

/-- Packed bitset 38 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask38 : Nat := sunMask% [
  "g11/eg17/6g34/dg33/6ff6ffdffefffefffffffeg23/efffffffffefeffffffffdfffffdg35/6fffff7ff",
  "7g27/eg19/eg39/eeg129/efeefffffeg73/e7g17/7ff7fffffffffdg21/dg24/dg28/eeg11/efffffdg43",
  "8/efefffefeg92/5g14/eg23/eg11/efffffffd5fdffdffdg21/efeg23/eg20/6fff7f7g30/dfdg20/67fe",
  "g12/eg15/dg15/7fff7g26/dg28/7g139/dg51/dfdg153/eeffffffdg19/7g25/d5g29/7g22/eeeeg22/eg",
  "17/eg148/7g17/7g167/dfffffdfdg33/7ff7ff7g30/effffffeg10/eg12/d7ffdddg33/eg40/dg54/7g21",
  "/"]

/-- Packed bitset 39 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask39 : Nat := sunMask% [
  "g14/7fdfffffffff7ff7g44/7g17/5ff7fffff6ffdffefffffffffefffffdg19/6fffffffffefeg11/7fff",
  "ff7ffffffffeg20/7ffeffffffff7g15/dg11/eg19/eg39/eg130/efeeg10/dg45/7g10/e6g10/e7g17/4f",
  "f7fffffffffdg21/dg24/dg16/eeg10/6eg11/effffcdg421/dg16/efefffcfeffdg30/dg58/dg14/6ffdf",
  "dg14/7fff6g11/effffffff7ffff77g10/effefffffffffeg25/effffffeffffdffffffff67ff7f7fff7g2",
  "0/7ff7ff7g10/effeffffffff67fffff5ffffffffeg15/df7g17/7g26/dff7g14/7g11/7fffff7g11/7g12",
  "4/d7g11/7ffffffff7g38/7g143/effefffcffff5dg10/6ef6g25/d5g17/6g10/e6g22/eeeeffffefff77g",
  "11/eeg17/eg15/77g131/7g17/7g167/dg37/dg24/7g14/7effffffeg24/7g14/6feg21/efffffeg17/7g3",
  "0/dg40/7fffff5g15/"]

/-- Packed bitset 40 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask40 : Nat := sunMask% [
  "g116/eefffffdg19/6g33/dg22/eef6ffeffffffff7fffefeg18/effefeg36/effdg14/effefffffffefff",
  "deg115/efefeefffff7df5fdg13/dffff7g30/eecffffe6g10/e7ffffefffeffffffff5g34/5g24/dg16/e",
  "g11/6eg11/effffcdg220/efffeffffffffdg19/eeg40/dfffffffffeffffeeefeffdfdfffdg28/7g28/7g",
  "18/7g18/7g15/7ffeeffffefedfdfdg13/5g56/efffffeg10/5fffffffffeffff6dfffdg13/6ffff6g18/7",
  "g11/effffefcffdg14/efff7g12/7g12/7ffdffffffff7fffff7g38/dg14/77fffff7fffffffdfff7g32/7",
  "g29/7ffffffffdddfff5g11/7fffff7g11/5ff7effffefffff65g11/effff6cffffeg18/5ffff7ffffff7g",
  "17/eg11/effff65ffff67efefffffffffd7fffffffffeffff7effff6g30/7fffff5cg28/ddg121/eff7g16",
  "/7g36/7cfefffdg11/eg10/dg11/eeefeffffffff77g76/eg45/7g56/7g17/7g165/dfdg11/dfdfdfffdg1",
  "5/dfffdfdfffdg11/efeff7g12/effeff6fffeg19/7ffff7g12/7f7g17/7effefefefffeg17/7g44/7g26/",
  "7fffff5ff7g12/"]

/-- Packed bitset 41 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask41 : Nat := sunMask% [
  "44644e0000ff11711311951364447701002fffffff15111fff20025557ff104002a22222111913ffffff00",
  "02f60002424f8802080286646f4f1022f211f113f020231f313b01a022ffffff1139f3ff31135577f71020",
  "02302002902813ffffff00f2ff0022422f2f2f082082f575ff2008f2315513200002200072210022ffffff",
  "313f17ff2f023313f33000832028f2745c56ffffff6446f62002f62f0802280092f4f44ff1f3fffff93ff0",
  "f00ff0f03ff1f02g10/11ffffc4ff5f3fffff0fffcff0ff4f80ffffffff0f2fff0f24ffff80ff8f88f6666",
  "6e1151f311515f004042f040f2517373g14/62625153f3326f723151f3104842fffffff052f2224242ffff",
  "ff0c40c264f4fe2f84f2ffffff4085f2119ff7ddccfeffffff11f5f3ffa4f6d1d7f71184f62f84fabaaffe",
  "ffffff22eff20086f22faef20894f3ceeece02f0f23fd31306f002ffffff0bc0f2ffffff9b511bff600613",
  "53ff324002224002125812ffffff0652ffffffff1f48420a4082f766fe222af23b7337aaaafaaaaaba232f",
  "f2g14/66ef3333fbffffffaaafaa322a26ffffff2222f2222f622f2e223b33b346644e8208faf3551b0200",
  "0a02043a03f82affffff1b711bff280a1313fbf2120aa6f02a1b395fffffff0f02fa42024aff184a0a008f",
  "44f44e0418f2b9f99ba2ff22021032g12/111113ff31021113f31010f2f01002f27a22fffffff556f68012",
  "421f980ffef4c6cffcee8ffcfadfdddfffffff8f98ba9fbfbbffffff9ff99bffb88a9f9bfbbfbaaaafb98a",
  "9f988affffff8f9aff8f9acfefdcffffdcceffffff444ff6575f57454f4efccffe656fe6ffffffdfdfdfff",
  "7f665d5fff544f4664ff46544f46fffffff4cff6644f46ffffff4c4ffe54744effffff115113101a825454",
  "7611f2a2ffffff111113ff32063113f310110e3292025ab902ffffff1032f210124abff89a3a32a2cf744e",
  "ff40f71f511f0f02060f20760f0f26ffffff3f33b7ff20065f93f75f00062f80061f081fffffff8f02f60f",
  "02f70f08161f0286g108/5c645effffff195f130804120c01338d2832fffffff95113ff2112g12/3900125",
  "f4f76ffffff1b13ff888ada8f0812080093g108/66645e0000f211595300044f3f2232g12/111113ffa98a",
  "1113ff100f02319113180a42ffffff002ff20046428ff88effffff44644ec444f67777775d555744447g13",
  "/575557ff777f7777ff55d55765c44e54ff4eg12/44cf466f4c464cf4f66666ff6222f7337373222f6b3f2",
  "27363a263g15/663ffffffbbbfff222667766ee7ffffff2232f3f2226fff2a632a22ef4f644e00f0f21151",
  "530f20c200007f319173ffffff51f153ff20f2333ff310204620014210084affffff1197f300f64fffffff",
  "0c00c2ffffdfdf9ffbffffbb9fff9b9f9ffbbfbfbbffffff9f9ffbffbf9b9f9ffbbf9f9bffdfdf9fff9bff",
  "ffff9f9ffb9fffdb9f9f9b9fdf9b466c4e022ff213ff1f020f46060c3223fe62ffffff139f13ff2c06335f",
  "fb128c82ffffff124f0affffff8a8eff021e4f2f0c02fa0cc2f464feff00f2f5f5f7f000faf104faf988fa",
  "fffffff711f3ff64f6f313f3f080f2f000f6f62af2fffffff006f2f546f6fff8faff84f2"]

/-- Packed bitset 42 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask42 : Nat := sunMask% [
  "44644e0000ff11711311111364447701002fffffff11111fff20025557ff100002222222111913ffffff00",
  "02f20002420f0802080282446f4f1022f211f113f020231f3133012022ffffff1131f3ff31135577f71020",
  "02302002102813ffffff00f2ff0022422f2f2f082082f575ff2000f2315113200002200032210022ffffff",
  "313f13ff2f023313f33000032020f2745c56ffffff6446f62002f22f0802280092f4f44ff1f3fffff13ff0",
  "f00ff0f03ff1f02g10/11ffff44ff1f3fffff0fff0ff0ff0f80ffffffff0f2fff0f24ffff80ff8f88f6666",
  "6e1151f311515f004042f040f2117373g14/62621153f3326f723151f3104842fffffff052f2224242ffff",
  "ff0840c244f4fe2f84f2ffffff0085f2119ff3ddccfeffffff11f5f3ffa4f21197f31184f22f84f2baaffa",
  "ffffff22aff20086f22faef20894f3ceeece02f0f23f531302f002ffffff0340f2ffffff135113ff600213",
  "53ff324002224002125812ffffff0252ffffffff1f48020a4082f7667e2222f2337333aaaafaaaaaba232f",
  "f2g14/666f3333f3ffffffaaafaa322a22ffffff2222f2222f622f2a223b33b346644e0200faf3511b0200",
  "0a02003a03f02affffff13311bff200a1313fbf2120a22f02a13391fffffff0f02fa02024aff180a0a008f",
  "44744e0010f2b9f99b22ff22021032g12/111113ff31021113f31010f2f01002f23a22fffffff556f60012",
  "421f180ffef4c6cffcee8ff8fadfdddfffffff8f98ba9fbfbbffffff9ff99bffb88a9f9bfbbfbaaaafb98a",
  "9f988affffff8f9aff8f9acfefdcffffdcceffffff444ff6575f57454f46fccffe656f66ffffffdfdfdfff",
  "7f66555fff544f4664ff46544f46fffffff44ff6644f46ffffff4c4ff654744effffff1151131012025454",
  "7611f222ffffff111113ff32023113f3101102321202123902ffffff1032f2101242bff89a3a32a24f744e",
  "ff00f71f511f0f02060f20360f0f26ffffff3f3337ff20061f13f71f00062f00061f081fffffff0f02f60f",
  "02f70f08161f0286g108/5c645effffff195f13080012080133092032fffffff91113ff2112g12/3900125",
  "f4f76ffffff1b13ff888ada0f0812080093g108/66645e0000f211511300000f3f2232g12/111113ffa98a",
  "1113ff100f02311113100a02ffffff002ff20002428ff88affffff44644e4444f677777755555744447g13",
  "/575557ff777f7777ff55555765444654ff46g12/444f466f4c464cf4f66666ff2222f3337373222f633f2",
  "273232263g15/263ffffffbbbfff222263766e67ffffff2232f3f2226fff2a632a22ef4f644e00f0f21151",
  "530f204200007f311173ffffff11f153ff20f23333f3102042200142100842ffffff1113f300f24fffffff",
  "0800c2ffffdf9f9ffbbfffbb9fff9b9f9fbbbfbfbbffffff9f9ffbffbf9b9f9ffbbf9f9bffdfdf9fff9bff",
  "ffff9f9ffb9fffdb9f9f9b9f9f9b466c4e022ff213ff1f020f02020c3223fe22ffffff131f13ff2c02331f",
  "f3120c02ffffff120f02ffffff8a8eff021e4f2f0c02fa0c82f464feff00f2f5f5f7f000f2f100f2f988fa",
  "fffffff311f3ff64f6f313f3f000f2f000f2f22af2fffffff002f2f546f6fff8faff00f2"]

/-- Packed bitset 43 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask43 : Nat := sunMask% [
  "77f7ffe7f6ff7777ffffffff6676fff7ffeg19/7f77ffffffffeef6ee777fffffffffeef6ff6e7fee6ffff",
  "eff77g116/edcefefdddffffffffefeefeedffeeg27/effecedfefcdcfeffffffeeeffeeccefeffcdeefff",
  "ffff7f6fff7f7g15/6f6ffffffeg22/7fffffefffeffeff6feeg14/ef6eg13/efe6eeddd7ffdd55dffffff",
  "fff77ffddg30/effefdd5ffde6ccefffffffe76feeef6eeffffffcf4dfef6fffeffc6feg19/dfffeg15/df",
  "fdfd7fffffefe7fdffffefffefffffffeeffeffffff7feffe7effffffeeeedff6fe7fd7dg13/5g23/5f57f",
  "fffeefefff5ee7f5cfeffffffff76ffffffff5f4fee5f64eg110/6e6eeffeefff7d7dffffffff6f7fef7ff",
  "eg28/eeeg10/dfffffffffeffefee6feffdfcffec6ef66f7eec5fefeg12/667ffeg21/ddf5ff7fffffefff",
  "cf6cef77eeefffffffff6fede76ce5fffdg10/efedffefedfdddg10/efedg33/eeffffeedfdcceffffffff",
  "feffdfdeefffffffffdfeeffffffe7effedf5fdg13/67fffeg18/7f7fffffefef6fffcfdccfcffffffffee",
  "ffefeefeg13/77ffefffffffd57fdfffffff767ffe55ffeg17/df7f5fffffffff7edfce7effeefffffffe7",
  "ffe5c5ffeffffdefe7feefffffffff7ffff55dg10/7g23/ddfffd7g10/dddfff5g11/77ffff57ffffdg117",
  "/7ef6ffffffff5f5fffffffff6e7fffcffffeg15/dg14/7ff6fe5f5ffeffffffff77g129/6e6fed5e6fe5f",
  "5fffffffff7f66feg32/effe7dd7ffdd4ffeffffffee6fff4c47fecffffeffffffeeeeeec5cefe777g11/6",
  "eg26/7f7g33/4cffceffffffcefcfee6efffffeffff77g11/6g39/eeefeff76fefffffffee7ffffe6fffff",
  "6fefee6fefefefefcdffffddffdfffffffef6ffffdg30/effefccfcfdc4fceg12/ccffcfffffffcc5feeff",
  "ffffdg45/dfdfdg11/dfdfdfffdg13/dfffdfdfdfdfdfdfffffffffcfeg15/effeffefffeg16/ddfffffff",
  "ffeeefffffffdfcfcg13/dfdecfefcdcfffcceg16/7g10/66fefffffeg21/7ffffeefeffc4g16/6ffeffce",
  "fefffdfeffc4fe"]

/-- Packed bitset 44 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask44 : Nat := sunMask% [
  "g240/effffeedg34/edg16/effffeedfffeffffeg127/dfffdg13/dg41/deffdg13/eeffeeffffffdfffff",
  "f7g71/eg11/eg17/eg221/efffeg10/dg17/eg41/dg12/efefffeffffdfffffff77fffff7g16/66fffeg24",
  "/5g12/dffceg18/dfffffdfffdg12/efffffedfffdg13/dg39/eedg17/dfffeg19/effffedfffdg13/67g2",
  "2/7g11/6fffffdcffdg12/efeg16/77g11/7ffdffffffff7ffff77g22/7g15/df7g17/5fffffffffdg77/d",
  "g145/7g11/5g11/6effffcg35/7fffff5g148/ef7ffff5g11/7ffffeg36/7dfffffdg10/eeg10/cffffeg1",
  "3/7fffff7g40/7g35/4cffeg13/eg65/efffeg13/eg15/efffffffefffefefffffddffdfffffffeg42/eff",
  "efdcg16/ecffefffffffdcfffeg54/dg17/dfffdg13/dfffffdfffffdg39/eg59/efffffeg96/efffffeff",
  "fffefffffe"]

/-- Packed bitset 45 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask45 : Nat := sunMask% [
  "f7fffff7ffff77g12/7ffff7g35/efffe777fffffffffeeffff6efffe6ffffeff7g126/dg11/efeg39/dg1",
  "4/efffffeffefefffdeg115/efefeeg10/dg51/dfffff6g10/e7fffeeffefffffffff4ffffefffffff6g21",
  "/dg19/dffffd7g15/eg11/eeg11/effffefffffffeeefffefe7ff7dg13/7g23/7ff7g11/dfe7g23/7fffee",
  "7ff6g112/effefffeffffffdg17/eg41/dg15/eefeffdfffffeeffeeffeefffeg19/eg21/ddg14/dfffeff",
  "ffeg10/efffefeeeg17/efffefeffffdg54/eg15/efffffeefffffffffdg19/dg13/e7fffeg20/7g16/dff",
  "dfffffffffeffffeeg15/7fffeg11/dfffffffff7ffef7g20/df7f7g10/edffe7effeffffffffe7fff7edf",
  "fefffffeg57/dffffdg11/ddffffdg141/7ef6g22/7fffeffffeg33/7ffff7g143/effeffffff7g13/6ffe",
  "g44/4fffffffffef6fffffcffefffffeffffffeeeeeff7fefff7g40/7g35/7effeg39/7g47/7g11/7g17/7",
  "g163/dfffdg11/dfffffffdg21/dfffffdg30/effefffeg16/dg22/cfeg16/eefefcdefffeg38/eg21/7g1",
  "1/6g16/7ffffffefefffdfefffffe"]

/-- Packed bitset 46 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask46 : Nat := sunMask% [
  "f7fffff7g18/7g46/77g215/dg23/ddg15/7g112/ddfddg13/ddg40/dfffdg25/dfddg11/7g21/dg24/d7g",
  "38/7g26/7dg39/57g16/5g23/5ffffffdg126/dg59/dg21/dg16/dg43/dffdg41/dg26/ddg87/dg15/dfff",
  "dg91/7g11/dfffdfffffff7f7g27/7f7g33/5g44/7g23/dfffff7g16/5g11/77fffff7ffffdg117/7ff7ff",
  "ffffffdg11/7f7g45/dg13/77g135/dffff5g11/7f7g46/ddg11/7fff5dg24/dg45/7f7g33/5fffdg39/7g",
  "47/7g11/7g183/dfdg15/dfffdg13/dfffdfffffffdfdg54/dg20/dfdg23/ddfffffdg28/77g58/7g12/df",
  "fffffff"]

/-- Packed bitset 47 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask47 : Nat := sunMask% [
  "g247/dg59/dg137/dffdg13/ddg70/dffffff7g52/dg285/dg91/7g53/5g12/dg28/5g27/dg107/dg91/7g",
  "12/5ffdg37/7g35/5dg232/7g23/7g203/7g11/7g42/dg22/5dg28/77g76/5g11/dffffff7g11/7g256/dg",
  "35/dg11/dg221/"]

/-- Packed bitset 48 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask48 : Nat := sunMask% [
  "f77ffff5ffff55ffd7ffffffff7ff755g10/55dfffffffe6ffffff76efffffffff555fdfffffffe6fff64c",
  "4fff4feff64c5ff6ffffeffff6f6fff5d7fffffffff7fffff4e6g15/5f7fffff7ffffe6g28/c6g127/7g26",
  "/eg17/eg38/effeffffffffeffff6f6feeffffff5dffdg13/dg21/e7fffffffe6fffffffff5d6g11/7ff7g",
  "13/c4ff6fffffffff6g21/dfcffffffff55f5fffffcfffdd7ff77f7fffffffffeefffffffffeeeffffffff",
  "f6feeff6ef6ffeffeeefffefe7ff7dg13/cffdfeffffffff5fdfffffffdf57ffff76f6ffffff7f5fdg19/5",
  "f5cfe4fd4fff777fffffff7g14/eefeg21/6ef7f77g14/77g16/6e6fe6ef6ef6fffffffffefefffefffffd",
  "dg10/efefffceg11/dffffdg11/eeeg10/dg10/efefffecefffdfffffcffefffeefdfeg17/cfeg24/ddfff",
  "ffefefeg21/efefefefedffcfffffdfeffffeefffefedfffdg13/dg11/dffddg17/eeg24/dfdeeffffffff",
  "fdcfeg12/dfffd7g12/effffeffffffdfdfdffffff6df5fffff6ff7ffffffdf5fdfffffffffeff6g12/cff",
  "ffe7f76feffffffdff5d7ffffffff74f65ff7f7g15/6e67f7ff77f77efffffff5fffdfffffffff7ff65f56",
  "cffffcfeg62/dg47/dg111/7e66ffffffffddg12/6fffeffef6fffffffd57fffff7feg18/df4g11/77ffcc",
  "cefeff4ef6ffeeg112/6ffefffff65ffff7ffffffff7ff6g26/5fffff6g11/cfffffffffef6fff4f4ff6df",
  "fffeffffffeefeeff7fef7f7fff7g24/57dddfffffff7fffff77g10/55ffdg13/5cffc7ffffffeefffff77",
  "7fff7f7fff7f7f7ffffffff77g23/7g21/77g11/77f7g14/7fffeff7fffff6f6ddf5f7fffffffff4fffffd",
  "ffffffffdff5fffff5f6fffff7fef6fffffffffeg13/7fffcf6ffffffffeef7f6g44/dg11/dg19/dg21/df",
  "ffffdg14/7g14/7cf767feefffffffdfdfffffffff7fdfff77eeefffffff574g11/eeff7f7eefefccffffe",
  "dg15/7fff7ffffffff75fffdfcfefffffff755fffff4f6fffffff7f7f7fffffffeg12/76f6fd56f6ffffff",
  "ffdffe"]

/-- Packed bitset 49 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask49 : Nat := sunMask% [
  "g12/7g13/7g45/7f7fffffffffeeffff6eefffefeffefe7ffefffffffff6fefff5g11/7fffffffeg15/dg1",
  "3/eg29/eg228/6fefeeffffff7fffdg35/effffffffe6fffffffff7f6g11/7g16/e4ffefffffffff6g21/d",
  "g19/cffffd7g15/eefffffffffeeefffffffffefeefffefffffffeeefffefe7ff7dg18/eg21/7fffff6feg",
  "10/dg22/efeg222/efffeeg23/eg31/efffeg25/efffeg16/eefffefeffffdg47/eeg27/eefffffffffdef",
  "eg16/dg13/effffeg20/7fffff6g13/dfffffffffeg21/7g15/dfffffffff7ffeg22/ef7f7fff7f7g23/7f",
  "ff7fdg71/dg185/7g47/7g12/7g130/effefffffe7g13/7ffeg26/5fffff6g11/cfffffffffef6fffffcff",
  "efffffeffffffeefeeffffefff7g40/7fffff77g10/77g17/effeg87/7g11/7g17/7g14/efdg47/eg11/eg",
  "29/efffeg56/dg19/dg27/dg30/effefffeg21/dfffffeeefffffffffcg18/eefefeeffffeg29/7fffffff",
  "feg50/77fffffefeg11/e"]

/-- Packed bitset 50 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask50 : Nat := sunMask% [
  "ff7g13/dg35/eeg38/4fffffeffeff5ffeffffeg10/5dg10/7ffffffeeg15/5g42/ceg228/ef6feeg10/dg",
  "35/efffffffff6g40/e5ffeg108/effeeefffffffff7dg13/effffeg21/7fffff6feg35/effffffff77g23",
  "/efeg21/7eg37/ee6feeff6ffeg118/eefdg21/eg35/eg25/efffeg16/eeg10/dg48/eg27/eefffffffffd",
  "efeg30/effffeg17/eff5fffff6g23/eg20/eff7g13/dfffffffff7g29/7fffff7g23/7fffff5fdg69/dg1",
  "72/dg12/7g60/7g130/6ffeg20/7ffeg26/5fffff6g21/ef6fffeffffeg12/eeffeffffffff7g47/7g29/e",
  "ffeg14/7f7fffff7g41/7g34/77g16/7ffffff7g11/7g11/6g23/7fefffffffff6g23/7g15/efffeg56/dg",
  "47/dg29/7cffeffeeg27/eg30/eefefeg35/7dfffdfcfeg15/7fffffffff7g24/76fffd56feg11/e"]

/-- Packed bitset 51 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask51 : Nat := sunMask% [
  "fffffffdfffffdg38/eeg31/efffefeffffffeffefcfffeg250/eg17/eg38/effeg15/efeeffffffdfffdg",
  "13/dg31/efffffffffdfeg32/eg111/eeeg10/dg13/dffffeg18/dg21/dg22/efffffcg218/efffeefdg46",
  "/dg34/efefffeg16/eeg10/dg47/eeg27/eeg10/cfeg12/dg22/eg17/effffffffefffffffffdfffdfffff",
  "ffffeffeg17/eg12/dffddg13/dg59/dg73/dg161/eeg29/eg19/eg18/dfcg15/cefefeffeeg118/effeg5",
  "6/eg11/cfffffffffefefffcg10/effffffeeffeg67/ddffdg13/dfffcg134/dfdg17/dg17/dg11/efffff",
  "ffffeg17/efefffffffffefffeg76/dg64/eeg27/efefffffffdfcg11/eefffffeefefeefffffdg35/cfeg",
  "17/eg33/efefffefeg12/"]

/-- Packed bitset 52 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask52 : Nat := sunMask% [
  "f77ffff5ffffddg16/dg41/d55fdg13/dfffffdfffffdd5g226/7g100/7f7fffffffff5dffdg13/dg41/5g",
  "13/7g16/d5g12/7g21/dg24/d7g38/7fffff7ff7g17/7dg39/57g16/5g23/5ffffff5g225/dg46/dg41/df",
  "fdfffffdg18/dg87/dg15/dg59/dfdfdg31/7f7fffffffffdffddg13/dg23/7f7g19/dg13/5ffffffffdg6",
  "4/dg159/7f77ffffffffdg59/df5g11/77ffdfffffff5g119/7fffffffff5g43/7g17/dg11/7fff5g71/7g",
  "17/55ffdg13/5fffdg14/7fffff7g65/77g11/7g17/7ffffff7ffffffffddf5g35/dg112/dg19/dg21/dff",
  "fffdg75/dfdg30/dg88/77g20/"]

/-- Packed bitset 53 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask53 : Nat := sunMask% [
  "g216/46fff6eafffeffffffc8ff8840ffa042ff8451ff1140ff00ffffffcaffd8ffffff69ff0048ff09f6f",
  "f6f4cfff4f4ff64ffff26c8ff8cg108/dffffdfbffffddffdfc8ff8ecfffa8c8ff88d9ff99g12/caff88g1",
  "2/c8ff8ffaffafddfffdeeffeeffffffccff88ffffffeefffefffffffeffba4fff7445ff9055ff51c4ff10",
  "ffffffceffdcffffff6dff10ccff98f6ffff7cfff444ff7445ff14ccff98feffe6fefffef5ff5g14/cffcf",
  "f7fff7fcffccfffffff6ff4g12/7fcfffcf6ff6ffcfff4fffffff4ff4cfcffccffffffeffffef7ffffeeff",
  "fee6fff6e6fffef7fff7e6fff7ffffffe6fff6ffffffeffff6eefffef6ffffeefff6f6fff6f7fff6eeffff",
  "46ff4cffffff75ff5fcfffc8f0ff6f40ffc0ffffff50ff40ffffff42ff40ffffff6dff6448ff48f2ff6f4c",
  "fff444ff666fff44caffc94fffc4effffedfffdfcfffcf6fff66ffffc45fff5fffff45ffffff4fff44ffff",
  "ff6fff444fff4cffff6f4ffff4cfffecdfff44ffffff4ffff4effffedfff9fdffffc4fff284fff805fff51",
  "cfff08ffffff4ffff1ffffff6fff10cfff88ffff2f4ffff44fff644fff04cfffcccfff44eefffe55ff1fcd",
  "ff8c75ff3544ff84f5ff1745fff4ffffff4eff26ffffff6fff444cff0cf6ff2f4cfff464ff65ffff04ffff",
  "ff57fff5fffffff5ffffd9fff9ffffff75fff1g11/1ffffff73fff1ffffff79fff159fff9f3ffffddfffd5",
  "5fff551fff5dffff9f7ff55fbffff75ff5fd9ff9f59ff3151ff9151ff1151ff13ffffff53ff11ffffff7bf",
  "f11dbff1ffbffff7ffff755ff7fd1ff15ddffddceff44fafffed5ffffccffec4fff24c8ff8c51fff146ff4",
  "4ffffff62ff23ffffff7dff5548ff08faffaf4ffff4dcfffc40ff06cfff886fffc6eefffe77ff1feaff886",
  "0ff2160ff8271ff1f66ff00ffffff63ff0fffffff79ff3168ff08f2ff6f7dfffde4ff66e8ff8ce8ff89cef",
  "fffeag10/caffffcafffff8ffffddffffd8g10/dbg11/9ffffcffffffaffffeeffffcfffffc8ffffc8ffff",
  "f6fff4eefffe55g10/62fff2ffffff73fff340fff0ffffff42fff0ffffff79fff0f8fff8f2ffff6efff644",
  "ffff64fffccffff8g12/55ff1fc8ffcfffffff5fffb151fff1g12/42ff0fffffff69ff0048ff0af6ff2f4c",
  "fff455ff7573ff37ccff8846ff4eeaffffd7ff1fceff8efffffff2ff8253ff3f42ff02ffffff4fff02ffff",
  "ff6fff224aff0effff2f4efff666ff6652ff0feaff8a4eff4ceaffff5dff1fd9ff994cff2859ffd959ff19",
  "efff2effffff4aff88fffffff9ff0f4cff4cfaff2f5dfffdffffff48ff0cccfff846ff4feafffe5fff1fca",
  "fff84aff2042ff8853fff142ff22ffffff5fff11g12/4aff0cf2ff2f4efff446ff6c42ff04dbff99c6ff45",
  "efffffd7ff1fceffcdc2ff2fc2ffc3d3ff11efff01ffffffc2ff01fffffffbff0ffffffff2ff2fcefff5c6",
  "ff65c2ff05faff8dc7ff44ebfffed5ff1fe9ffc8f1ffffc1ff80d1fff9e7ff22ffffffc3ff0fffffffe9ff",
  "8ffffffff7ff6fcdfffcc5ff74c1ff0ccdffce"]

/-- Packed bitset 54 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask54 : Nat := sunMask% [
  "g217/efffffbg14/8g11/9ff3ff9g14/eg11/bffffffff3g14/6ff6ffffffffaff8g116/bffffffffdg14/",
  "bg23/bffbg17/bffbffbffffffdg16/99fffffffefffeg11/afffff6fffffff7fff5g13/efffdg11/8ffff",
  "faf7fffffffff5fffffff7fff4fefffcfefff6fefffef7ff7g20/7fff7g16/dg18/ef7ff7g14/6fffeg115",
  "/6g11/7ffdg14/6g23/7ff5g20/7g11/7ff7fffffdg12/6fffffeg17/6fffff7g23/5g11/cfffffeg17/dg",
  "23/effffdffffffeg11/7fffff7g29/efffffeffff6ffffff7ffffeeffffdeffffcfffffeeg10/dg12/7ff",
  "fff7f7ffd7g17/7g19/7ffeffffff5ffffedffffc4g334/e6fffffff7ff1ffffffff7fff5g25/3ff5fffff",
  "fffbffffffffbff7ff6ffffffdf6ff6ffffffffaff8dg113/efffffeg13/efffag29/dg11/8fffffag19/e",
  "fffcfffffag16/5fffffdg35/7g17/7affff7ffffffdfffffdg10/d8f6ffeffag26/b3f7ffbg17/b7g10/e",
  "fffffbg12/7ffffeff6ffafffffebfeffeffag15/9fefff8fbfffbg23/dg17/eg19/effecfefffbf6ffeff",
  "afffeffff9ffffff8fefff0fffffff7fff1g16/bbg17/ef3g11/6ffeff3fff5fffffdf6ff67fffffff7ff3",
  "fffffeff6fffff2fff3fffff3g13/3ff6bfffffffbg11/bg11/eff6ff7fff7faffaff7ff66fffffef7ff3f",
  "fffffffbfffffbffb3fbfffbg16/2ffffffffbg11/7ffeffffffff7ff7efbffbeffffee"]

/-- Packed bitset 55 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask55 : Nat := sunMask% [
  "g223/bg26/bff3ffdg26/bg155/bg23/bg44/bffbg26/9dfffffffeg15/bfffff7fffffff7g17/efffdg11",
  "/9g17/5g11/7fefffdg359/7g23/5g11/cg107/eg10/6ffffff7fffffefffffeffffcg30/7fffffff7ffdg",
  "38/7ffeffffff5ffffedffffc4g343/7ff3g12/5g25/3ff5g17/bg12/df6g11/aff8g138/bg29/dg17/bg4",
  "6/7fffffdg66/dfffffdg10/dcf7fffffag27/3f7ffbg18/7g10/eg18/7ffffeffeffefffffeffffffffag",
  "17/eg74/effeg15/effffbg92/7fff7g10/bfffffeff6g32/6bg19/bg11/eff7ff7fffffafffff7fff7fff",
  "ffff7g23/bg20/2ffffffffbg11/7ffeffffffff7g14/ef"]

/-- Packed bitset 56 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask56 : Nat := sunMask% [
  "g250/bff3ff9g26/bg164/dg14/bg44/bg29/99g11/eg11/ag13/7fff5g17/dg11/8g17/dfffffff7fff6f",
  "efffcg217/eg14/dg14/eg26/dg41/dg78/eg77/7g52/eeg10/cffffffeg31/7ffdg18/7g29/dffffeg341",
  "/e6fffffff7ff1ffffffff7fffdg25/3ff5ffffffffbffffffffbg12/df6ff6ffffffffaff8dg113/eg23/",
  "ag41/cfffffbg19/efffcg22/5fffffdg35/7g30/dfffffdg10/dcf6ffeffeg27/3g34/eg26/effefffffe",
  "bfeffeffeg15/dfffff8fbfffbg23/dg37/effecfefffbffffeffffffeffff9ffffff8fffffag11/3g16/b",
  "bg41/dfffffdffff67g10/bfffffeg18/3g16/6bg34/6g14/7ff67fffffff7ffbg20/bfffbg16/2fffffff",
  "fbg23/7ffffffffbfffffef"]

/-- Packed bitset 57 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask57 : Nat := sunMask% [
  "g217/efffeeafffefffffff8ff8aeaffbaeaffaff9ff9bg12/eaffdbffffffe9fffbe8ff9bffffffeefffe",
  "fcffeeffffeg122/bffffddffdfffffceffffffc8ffcg37/caffdg13/eeffeeffffffcfffcag11/effffff",
  "fefffag13/5g17/eg11/dfffafcfffafffffffefffefffffff5fffefcfffeg217/effeeg10/dfffffcefef",
  "ffffeffeg23/dg11/efffffdffffffffefffefefffeffffcfffffff7g10/eg12/6fff7effffdfffffdg13/",
  "5fff4fffffff6fff6effff5effffff6fffffdfffffdfffdfffffff6ffffeeffffedfffdfffffff6fff3a5f",
  "ffbb7fff5bg12/7ffffbffffff6fff5acffffaffffff6ffffecfffefffffffcfffcfeffffeeffffeddffdf",
  "fdfffeffff7f66fffff5ff5g13/6eff6fffffff6fff4eccffdffffffffefffe66ff6g13/77g11/5fffff9g",
  "10/75fffbg18/73fffbfffffffdfffb7bfffbg12/55fffffdfffffffffbg12/7fffdfffff9fffffffdfff9",
  "f7fffdg13/5g11/7fffdfdg11/7fffff5fffffdfffffdfffdfeffffefffffedg10/e6ffffecfffff7ffffb",
  "g12/6g11/7g17/effffedfffffcffffefffffa7fffeeffffff77ff1ffaff8a62ff3b6fff8b79ff3g13/63f",
  "f0fffffff7bff7b7fff1effffff7fffffe4ff6fffffffe8ff8bg113/eeeffff5g11/6ffffaffffff73fffb",
  "g24/79fffaf9fffaffffff6efffeffffff64fffeg18/5fff5fffffcg35/6g25/effffe5fff7f7fffffcfff",
  "ca66fffefaffffdfffdffeffceg42/6fff6e6bffdeffffff6efffe66fffe56ffcfeaffca6eff6eeaffff5d",
  "ff1ff9ffbb6fff3ff9fffb79ff1bg12/5fffdffffffff9ff4f4cff5eg18/ddffdfccfffa7fff7fffffff7f",
  "ff3ffffffb7fff3bffffff7ffffbg12/dfff9bg12/5fff5fffffff7fffff5fff7f5fffffdfff9bg16/3fff",
  "ffeg11/efffff3bg16/3bg10/7g23/6fffffefffffaff7ff6eeffffed5ff3ff9fffaf3fffff9ffabf1fffb",
  "g12/c3ff2ffffffff9g21/ec7ff7eedffeedfffee"]

/-- Packed bitset 58 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask58 : Nat := sunMask% [
  "g246/eg35/eg161/dfffdg13/dg71/dfffdg12/eg25/7g33/efffffefffffffefffefffffff7fffefefffe",
  "g217/eg14/dg14/eg26/dg26/eg14/dfffffff7g10/eg12/effffeg24/7g11/effffefffffeg36/effffed",
  "fffdfffffff6fff7e5fffffffffdg36/effffffeffffecg15/dfeffffeg10/dg13/6ffffff7ffdg25/efff",
  "dg18/e6g155/dg23/7g35/5fffffdfffffdfffffeg11/dg11/6fffffcg23/6g29/efffffdfffffcg11/7ff",
  "ffeg10/5fffffff6fff7g25/6fff5g13/7fff7g25/eeffdg114/eeg17/7ffffeg41/efffffeffffffeefff",
  "effffffe7fffeg18/dfff5g41/7g25/effffe5g11/cfffdef6fffffeffffdfffdg49/efffff7g11/eeffff",
  "66ffffdfffdfefffdfeeffffeeg16/eg52/eg24/eeffff7g23/7g47/7g17/5fffffdg51/7g17/7g35/7g14",
  "/7ff7feffffff7g41/7ff7g31/c7ff7feg11/"]

/-- Packed bitset 59 in the quad geo2r03pos y certificate. -/
noncomputable def certificateQuadGeo2R03PosYMask59 : Nat := sunMask% [
  "g221/eeffffeg12/effffeeffffffdg28/edg16/effffefdfffeg132/dfffdg13/dfffdg38/eg16/eeffee",
  "ffffffdfffdg12/eg25/5g35/eg11/efffeg11/efeg221/efffeg25/eg26/dg26/efffeg10/dfffffff7g1",
  "0/eg12/6ffffeg10/dg13/5fffdfffffff6fffeeg18/dfffffdfffdfffffffefffffeffffedfffdfffffff",
  "effffedfffffffffdg43/efffffcfffefffffffdfffcfffffffeffffedfffdg13/66fffff5ffdg13/7g11/",
  "6fffdefeg15/e6eg16/77g11/5g16/75g40/7g47/7g17/dfffff7g17/5g11/7g23/5fffffdfffffdg17/dg",
  "11/7fffffdg23/7g11/7g23/dg17/7g11/7fffdfffffff6eg10/7dg28/7fffff7g148/eeeffff7g11/7fff",
  "feffffff7g29/7dfffeg12/eeg10/effffeg18/7g71/effffe5g17/e6fffffeg58/efffeg13/eefffffeff",
  "ffffffefeeffefefffefeeffffdfffdfffffffeg48/eg28/cefffeg54/dfffdg31/dfffffdfffffdfffdg9",
  "5/efffffefffffefffffffeffffedg41/dg34/ecffffeeffffefffffe"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R03PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R03PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R03PosYMask2
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := (sunMask% ["g2592/"])
private noncomputable def m5 : Nat := certificateQuadGeo2R03PosYMask3
private noncomputable def m6 : Nat := certificateQuadGeo2R03PosYMask4
private noncomputable def m7 : Nat := certificateQuadGeo2R03PosYMask5
private noncomputable def m8 : Nat := (sunMask% ["g2592/"])
private noncomputable def m9 : Nat := certificateQuadGeo2R03PosYMask6
private noncomputable def m10 : Nat := certificateQuadGeo2R03PosYMask7
private noncomputable def m11 : Nat := certificateQuadGeo2R03PosYMask8
private noncomputable def m12 : Nat := certificateQuadGeo2R03PosYMask9
private noncomputable def m13 : Nat := certificateQuadGeo2R03PosYMask10
private noncomputable def m14 : Nat := certificateQuadGeo2R03PosYMask11
private noncomputable def m15 : Nat := certificateQuadGeo2R03PosYMask12
private noncomputable def m16 : Nat := certificateQuadGeo2R03PosYMask13
private noncomputable def m17 : Nat := certificateQuadGeo2R03PosYMask14
private noncomputable def m18 : Nat := certificateQuadGeo2R03PosYMask15
private noncomputable def m19 : Nat := certificateQuadGeo2R03PosYMask16
private noncomputable def m20 : Nat := certificateQuadGeo2R03PosYMask17
private noncomputable def m21 : Nat := certificateQuadGeo2R03PosYMask18
private noncomputable def m22 : Nat := certificateQuadGeo2R03PosYMask19
private noncomputable def m22c0 : Nat := certificateQuadGeo2R03PosYMask20
private noncomputable def m23 : Nat := certificateQuadGeo2R03PosYMask21
private noncomputable def m24 : Nat := certificateQuadGeo2R03PosYMask22
private noncomputable def m25 : Nat := certificateQuadGeo2R03PosYMask23
private noncomputable def m26 : Nat := certificateQuadGeo2R03PosYMask24
private noncomputable def m27 : Nat := certificateQuadGeo2R03PosYMask25
private noncomputable def m28 : Nat := certificateQuadGeo2R03PosYMask26
private noncomputable def m29 : Nat := certificateQuadGeo2R03PosYMask27
private noncomputable def m30 : Nat := certificateQuadGeo2R03PosYMask28
private noncomputable def m31 : Nat := certificateQuadGeo2R03PosYMask29
private noncomputable def m32 : Nat := certificateQuadGeo2R03PosYMask30
private noncomputable def m33 : Nat := certificateQuadGeo2R03PosYMask31
private noncomputable def m34 : Nat := certificateQuadGeo2R03PosYMask32
private noncomputable def m35 : Nat := certificateQuadGeo2R03PosYMask33
private noncomputable def m36 : Nat := certificateQuadGeo2R03PosYMask34
private noncomputable def m37 : Nat := certificateQuadGeo2R03PosYMask35
private noncomputable def m38 : Nat := certificateQuadGeo2R03PosYMask36
private noncomputable def m39 : Nat := certificateQuadGeo2R03PosYMask37
private noncomputable def m40 : Nat := certificateQuadGeo2R03PosYMask38
private noncomputable def m41 : Nat := certificateQuadGeo2R03PosYMask39
private noncomputable def m42 : Nat := certificateQuadGeo2R03PosYMask40
private noncomputable def m43 : Nat := certificateQuadGeo2R03PosYMask41
private noncomputable def m43c0 : Nat := certificateQuadGeo2R03PosYMask42
private noncomputable def m44 : Nat := certificateQuadGeo2R03PosYMask43
private noncomputable def m45 : Nat := certificateQuadGeo2R03PosYMask44
private noncomputable def m46 : Nat := certificateQuadGeo2R03PosYMask45
private noncomputable def m47 : Nat := certificateQuadGeo2R03PosYMask46
private noncomputable def m48 : Nat := certificateQuadGeo2R03PosYMask47
private noncomputable def m49 : Nat := certificateQuadGeo2R03PosYMask48
private noncomputable def m50 : Nat := certificateQuadGeo2R03PosYMask49
private noncomputable def m51 : Nat := certificateQuadGeo2R03PosYMask50
private noncomputable def m52 : Nat := certificateQuadGeo2R03PosYMask51
private noncomputable def m53 : Nat := certificateQuadGeo2R03PosYMask52
private noncomputable def m54 : Nat := (sunMask% ["g2592/"])
private noncomputable def m55 : Nat := (sunMask% ["g2592/"])
private noncomputable def m56 : Nat := certificateQuadGeo2R03PosYMask53
private noncomputable def m57 : Nat := certificateQuadGeo2R03PosYMask54
private noncomputable def m58 : Nat := certificateQuadGeo2R03PosYMask55
private noncomputable def m59 : Nat := certificateQuadGeo2R03PosYMask56
private noncomputable def m60 : Nat := (sunMask% ["g2592/"])
private noncomputable def m61 : Nat := (sunMask% ["g2592/"])
private noncomputable def m62 : Nat := certificateQuadGeo2R03PosYMask57
private noncomputable def m63 : Nat := certificateQuadGeo2R03PosYMask58
private noncomputable def m64 : Nat := certificateQuadGeo2R03PosYMask59
private noncomputable def m65 : Nat := (sunMask% ["g2592/"])
private noncomputable def m66 : Nat := (sunMask% ["g2592/"])
private noncomputable def m67 : Nat := (sunMask% ["g2592/"])
private noncomputable def m68 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [70283, 25006, 77899, 167114, 29121, 68776, 25046, 72368, 101928, 134062, 167, 80684, 7138,
    59208, 91510, 435, 59150, 189635, 95941, 22541, 78334, 17343, 42032, 22615, 29144, 7077,
    22459, 59404, 65777, 63854, 162736, 25264, 25292, 31782, 7561, 141779, 126860, 108787, 134193,
    156589, 50549, 50717, 218944, 7972, 189732, 98969, 178346, 113307, 66644, 86220, 44860, 7650,
    44840, 7679, 18066, 34326, 136060, 17812, 156598, 23167, 25388, 136720, 102176, 91795, 77122,
    86228, 91783, 7949, 149934, 134169, 147555, 189830, 70725, 44872, 98999, 65896, 175826,
    236642, 170182, 1305, 42094, 69181, 51381, 86480, 96225, 106396, 149244, 68415, 50541, 24332,
    59973, 60187, 66273, 1802, 122268, 121117, 117669, 40028, 169042, 1475, 180258, 23290, 1938,
    61407, 18524, 26001, 1635, 121202, 184968, 79775, 32034, 128929, 105843, 92359, 189877,
    189200, 180782, 102335, 78395, 34694, 2740, 81582, 78016, 119207, 136783, 8526, 18506, 28122,
    2840, 156730, 128900, 127810, 175926, 201889, 42609, 169477, 170338, 9287, 180281, 18487,
    167881, 79577, 168450, 141362, 19210, 220607, 84837, 34798, 18627, 206452, 172822, 96433,
    121420, 86432, 101098, 79635, 66827, 52584, 61598, 198884, 129940, 84881, 77280, 187800,
    26165, 46912, 35769, 203488, 202023, 175880, 183019, 46995, 54504, 125725, 2495, 35557,
    175897, 127176, 210806, 142029, 99730, 145702, 82539, 93033, 100545, 78112, 54284, 32727,
    96925, 176901, 175356, 46361, 157515, 164681, 142067, 97575, 179881, 99538, 179372, 46764,
    26123, 20010, 232263, 176727, 230412, 74216, 146687, 164760, 115378, 78992, 193241, 32512,
    46850, 46895, 217454, 107966, 187940, 80984, 192605, 64497, 10141, 10149, 106424, 19332,
    47046, 216911, 11272, 11294, 92427, 54432, 3314, 182333, 214744, 127494, 11317, 20257, 141965,
    90016, 130310, 86752, 172964, 187870, 64521, 35851, 137640, 91020, 93315, 100313, 54084,
    126922, 69664, 219222, 221417, 9563, 74086, 86031, 32700, 35211, 109507, 2642, 20456, 142351,
    102660, 107223, 87785, 80028, 172936, 192544, 98786, 61132, 65501, 3163, 71517, 84997, 66939,
    151055, 233226, 11304, 53924, 182294, 185171, 135940, 11520, 230859, 18766, 109540, 205572,
    27011, 205595, 221454, 103171, 134939, 109630, 165104, 251097, 64609, 178510, 206365, 225739,
    170901, 251114, 251134, 12390, 185517, 136682, 248262, 88454, 206043, 74692, 140563, 214485,
    67155, 4337, 122405, 219370, 251144, 248676, 122456, 201001, 177127, 193283, 207591, 251163,
    251180, 110059, 4743, 146600, 4803, 242944, 135129, 203038, 206534, 135162, 152547, 228330,
    130874, 203884, 220900, 162431, 138875, 183886, 13216, 184121, 251199, 167498, 67253, 67271,
    85800, 232407, 247090, 152817, 87541, 85353, 13582, 251211, 205731, 237372, 152884, 236369,
    116561, 251222, 194956, 13831, 185972, 251247, 251263, 137094, 79303, 204502, 228369, 251277,
    236062, 241466, 93703, 75175, 211407, 251287, 103868, 157115, 237814, 5303, 158744, 175783,
    236232, 193898, 79339, 48272, 110760, 203792, 242073, 163846, 103968, 230802, 191060, 211442,
    227765, 43063, 158111, 204605, 251304, 228444, 135344, 196199, 161026, 228478, 139269, 181615,
    108431, 247960, 227138, 144049, 106183, 141161, 14397, 21456, 196211, 123303, 5598, 251318,
    37324, 171686, 171704, 48534, 62748, 111162, 222131, 187542, 48686, 15618, 213916, 148806,
    251337, 63446, 101513, 172215, 207180, 251349, 133137, 227856, 89000, 245867, 15811, 230252,
    160050, 233016, 149752, 250183, 210601, 58026, 196715]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [58272, 209072, 133676, 251374, 89264, 238421, 150255, 201743, 231773, 211124, 251389, 173619,
    234607, 210695, 192141, 162118, 149167, 231046, 149170, 124701, 162196, 202990, 187286]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [167715, 169385, 39800, 22264, 79445, 77, 25033, 33541, 28401, 23990, 65820, 33977, 29388,
    28890, 50320, 44150, 76855, 24061, 64951, 217310, 50345, 59299, 40502, 33559, 170019, 188732,
    163663, 70588, 17153, 28455, 59390, 187736, 17259, 44373, 64983, 43401, 64063, 176241, 24100,
    221317, 29461, 44397, 227387, 183696, 141244, 155718, 95865, 61264, 27997, 137700, 50830,
    87627, 180716, 97888, 336, 66129, 172755, 72719, 28574, 95963, 44966, 78294, 59858, 222623,
    151683, 59639, 33748, 1247, 96062, 84809, 29403, 60231, 50437, 84411, 7780, 98155, 128638,
    124991, 193049, 17614, 51699, 201310, 142189, 61898, 67993, 18199, 189719, 24317, 70325,
    112374, 45158, 1312, 24247, 51636, 121721, 77962, 170255, 155446, 146436, 66294, 117625,
    108537, 91873, 109582, 41266, 91448, 79016, 164841, 38715, 41128, 29533, 129368, 29518,
    184873, 164408, 51664, 8498, 164298, 60404, 42574, 197983, 121219, 115214, 109066, 151986,
    180827, 87765, 96173, 98955, 53647, 100458, 182405, 77333, 222415, 87834, 3736, 47496, 164768,
    214818, 164790, 40084, 217016, 106050, 35497, 113423, 183308, 46247, 164614, 136135, 162979,
    74302, 176891, 92493, 53011, 20294, 159150, 40149, 53090, 226419, 71307, 129713, 69657,
    157373, 156637, 128879, 69685, 122115, 60699, 54589, 232996, 114626, 251404, 251419, 185630,
    207567, 126002, 177159, 251432, 69786, 4608, 4709, 4793, 207218, 55528, 210233, 232449, 5124,
    110695, 107871, 251455, 193920, 251461, 23697, 241739, 162648, 158218, 251478, 58236, 58543,
    207302, 133805, 156257, 162057, 222016, 248946]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [6798]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [6798]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [63834, 50281, 22279, 25022, 27932, 76895, 81398, 30862, 167729, 128741, 70666, 25164, 44333,
    126842, 140243, 44468, 65009, 34382, 174669, 29573, 158897, 51087, 17691, 8018, 89807, 61232,
    175841, 78801, 1357, 73275, 86387, 60371, 26420, 190056, 9153, 73442, 136952, 151631, 171375,
    251502, 226156, 149771]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [135840, 22279, 25022, 63834, 30862, 6930, 25098, 29573, 41054, 33639, 146628, 90673, 34500,
    25164, 44333, 65009, 69185, 174669, 71108, 65175, 193581, 17691, 86385, 47275, 47338, 245082,
    61232, 31268, 169952, 25427, 78801, 189847, 8018, 52410, 9153, 136319, 89921, 105910, 92411,
    185376, 147973, 31076, 30236, 73442, 142485, 188042, 165674, 5389, 133387, 226156, 251507,
    146297, 149771, 58355]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [167715, 39800, 50281, 22264, 25033, 63834, 27932, 167127, 63906, 23990, 33977, 50305, 65820,
    40502, 76855, 22436, 31426, 141089, 167729, 188277, 24085, 33559, 59299, 50345, 63971, 31902,
    76895, 70666, 188732, 70588, 43401, 65829, 17259, 33620, 140243, 44468, 118224, 59390, 135893,
    31800, 81398, 34254, 128741, 50830, 262, 180716, 7063, 127342, 164195, 60330, 95865, 119839,
    61264, 34576, 168801, 1357, 72719, 716, 84411, 120524, 18199, 34125, 146670, 137693, 72419,
    34382, 95893, 70750, 81437, 44966, 96062, 222623, 107188, 81152, 126842, 89807, 81724, 51699,
    67993, 336, 70325, 17597, 51087, 172771, 77966, 207096, 66294, 108537, 108025, 248389, 52611,
    29168, 38582, 28628, 114287, 175841, 124991, 24247, 41390, 155446, 51664, 60404, 109066,
    91448, 87765, 96173, 98955, 187928, 53639, 71478, 129682, 35809, 115727, 149440, 142189,
    129713, 20384, 142007, 109158, 23558, 17960, 38715, 41128, 45259, 98155, 51636, 121721, 51497,
    84643, 175912, 141914, 51520, 8958, 160410, 179451, 220548, 9831, 19892, 20054, 154697, 52650,
    79743, 10009, 87834, 47498, 214818, 109129, 40084, 35501, 24694, 66984, 3331, 72538, 118539,
    81969, 162979, 3897, 218632, 42286, 100527, 217117, 53981, 34880, 20294, 66581, 159150, 61890,
    71307, 249003, 102927, 69657, 187395, 65565, 150590, 114208, 35636, 60699, 236656, 73442,
    54693, 118585, 69708, 54948, 242021, 251524, 185630, 165317, 242060, 115061, 247074, 62392,
    152693, 13749, 171375, 174739, 242286, 156859, 103986, 237826, 251537, 166521, 135587, 133087,
    83725, 251560, 251478, 251569, 235219, 251598, 83931, 33460, 133743, 156345]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat := [6798]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39788, 59315, 28049, 198720, 71000, 40459, 1247, 17751, 120661, 77945, 187738, 40525, 51095,
    78001, 29372, 45048, 73148, 96217, 44515, 227387, 7920, 145650, 28455, 25178, 50771, 100767,
    51247, 61306, 248246, 41203, 151980, 160399, 32233, 19887, 10203, 180765, 168920, 105882,
    136326, 25984, 136607, 61463, 70762, 77076, 167939, 151986, 217350, 42661, 20094, 11058,
    53706, 240364, 190256, 52918, 35141, 184535, 248153, 54976, 130599, 82880, 194094, 251018,
    182590, 226517, 224544, 240535, 251614, 226156, 220580]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39788, 33543, 28049, 44397, 198720, 71000, 40985, 44333, 187738, 40525, 95963, 8018, 45048,
    100767, 7920, 8502, 145650, 78801, 50771, 29403, 193563, 40627, 151980, 160399, 32233, 19887,
    61236, 180765, 115140, 136326, 70762, 53553, 42661, 81230, 20094, 52918, 107317, 35141,
    184535, 248153, 54976, 194094, 12776, 213592, 215159, 182590, 226517, 217246, 224544, 251610,
    124402, 231012]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [169385, 28401, 79445, 33541, 28890, 29461, 221317, 17153, 64979, 44397, 77, 217310, 44333,
    64063, 24100, 183696, 227387, 69078, 176241, 141244, 8018, 7920, 28455, 187736, 95963, 29403,
    59858, 164408, 8502, 69425, 61232, 24061, 28574, 66129, 45158, 1312, 78801, 1247, 193049,
    77152, 117625, 151986, 226423, 54589, 136952, 4608, 55528, 162648]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39800, 50281, 25022, 77, 63834, 27932, 167127, 63906, 50305, 40502, 183, 141089, 59299, 50345,
    24085, 76895, 33620, 24100, 167729, 59390, 188732, 25164, 44333, 40985, 40227, 180716, 78801,
    44397, 44468, 214726, 29168, 61264, 31800, 234074, 50830, 203937, 68443, 25586, 65009, 38582,
    81437, 164195, 126842, 262, 95963, 180765, 25427, 70325, 50771, 25532, 45605, 119189, 45090,
    716, 34352, 128741, 158897, 137693, 24562, 124991, 31880, 8018, 151812, 26420, 84411, 60330,
    29403, 51087, 115140, 216247, 29518, 251621, 60404, 117625, 86430, 64266, 45156, 98139, 96062,
    34382, 7920, 59967, 89807, 207100, 60821, 51699, 118711, 248389, 187928, 18902, 95893, 98155,
    84809, 248246, 1497, 73320, 66294, 71439, 141914, 134687, 198815, 23453, 142189, 109158,
    18894, 120840, 175841, 40627, 155446, 86294, 102352, 70762, 34824, 80910, 80915, 178420,
    61601, 115686, 106693, 129682, 47039, 24692, 115571, 81969, 162979, 19395, 149440, 69657,
    216285, 251647, 114208, 159174, 11771, 93049, 108212, 167318, 109066, 179451, 32233, 99552,
    212324, 167953, 52650, 79743, 61669, 11263, 212523, 96689, 73904, 41487, 66984, 136135,
    176891, 52918, 3402, 107317, 61898, 226423, 180836, 60699, 236656, 73442, 122209, 54589,
    221429, 187997, 204218, 185630, 90224, 165317, 88563, 213592, 231384, 115061, 251660, 215159,
    24868, 83464, 219561, 235682, 171375, 249929, 188442, 131230, 80181, 204492, 13893, 158705,
    237795, 251502, 204551, 237826, 251610, 251678, 204808, 37338, 251683, 135597, 87098, 166556,
    156541, 196581, 251478, 161828, 33460, 251708, 145124, 231012, 251713, 176197, 27913, 202964,
    251735]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [167715, 22279, 79445, 33541, 17153, 38501, 23990, 28401, 28890, 217310, 176241, 33559, 65820,
    64983, 120524, 67993, 17259, 187736, 34125, 29461, 29573, 183696, 227387, 70588, 38715,
    141244, 118224, 60231, 193049, 18001, 17759, 95865, 84324, 72719, 237568, 102147, 79876,
    28455, 140243, 64063, 120329, 28574, 184689, 70750, 45019, 84458, 81398, 150984, 24247,
    121721, 159774, 69425, 42461, 91448, 53647, 72669, 17960, 112374, 134148, 17691, 25756, 86387,
    51664, 108537, 190056, 151986, 40650, 87765, 52571, 154697, 10009, 87834, 47498, 66581,
    115652, 99520, 134900, 245200, 242021, 4608, 251749, 240389, 47712, 251773, 33397, 220588,
    133805]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [167715, 22279, 22389, 33543, 33966, 63971, 23990, 38501, 332, 146646, 17259, 70666, 67993,
    28049, 120524, 40525, 96196, 33559, 65820, 72647, 188277, 146670, 1357, 70921, 70588, 118224,
    78604, 72719, 755, 175862, 65829, 140243, 184689, 18199, 184256, 95865, 150984, 121721,
    179042, 42463, 200952, 81263, 106449, 142007, 17960, 41128, 70746, 34576, 84458, 72419, 24247,
    136326, 175912, 208795, 8958, 19887, 81230, 10009, 47498, 35501, 43701, 217117, 34880, 20294,
    66581, 249003, 204232, 251524, 165241, 47712, 98391, 182590, 224544, 103986, 110855, 191147,
    240048, 251569, 235219, 83931, 133743, 133805]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22279, 33543, 22389, 70297, 33966, 28890, 332, 31426, 28049, 17204, 65820, 40525, 17259, 72647,
    120524, 119821, 34576, 79460, 22981, 96196, 69024, 120329, 7182, 18001, 141244, 184256, 78604,
    31827, 68053, 79876, 6930, 141821, 87670, 154591, 237568, 44671, 169970, 200952, 140243,
    22812, 17960, 18199, 150984, 755, 51219, 159774, 42463, 20094, 81263, 72669, 184689, 189719,
    744, 192253, 175862, 179042, 45657, 190056, 155474, 175912, 150047, 64454, 18606, 208795,
    19887, 152012, 220548, 152137, 228024, 3054, 10023, 10088, 35467, 47022, 43701, 217117, 66581,
    54042, 129789, 126937, 88317, 47698, 117925, 134900, 165241, 238729, 13412, 116375, 4969,
    83512, 90468, 224544, 110855, 191083, 191147, 166073, 194429, 155657, 33397, 133974]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [44099, 59103, 22279, 33541, 22397, 79445, 33559, 28890, 332, 217310, 17095, 65820, 31918,
    29461, 119821, 112374, 179134, 29573, 40521, 182930, 34217, 222459, 245559, 6930, 17759,
    141244, 134148, 87670, 17517, 159085, 154591, 129403, 44671, 102147, 9006, 170268, 251780,
    120329, 17960, 7182, 91651, 18001, 237568, 175862, 79876, 67053, 26951, 189719, 45019, 84458,
    84324, 51219, 155462, 155474, 69425, 42463, 19076, 208795, 87765, 152012, 52571, 154717,
    113218, 228024, 87834, 114509, 3054, 47498, 138510, 10088, 47022, 156637, 115652, 99520, 3605,
    82115, 90749, 47698, 117925, 182491, 134900, 4258, 183867, 194910, 62472, 13412, 116375,
    107128, 194429, 155657, 77790, 33397, 240127, 87384]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39800, 22279, 25022, 77, 33541, 63834, 28401, 79445, 16978, 167127, 65820, 28890, 76895, 64951,
    50345, 33561, 6930, 217310, 28455, 176241, 17153, 29461, 29573, 17095, 24100, 64983, 65009,
    67993, 84403, 183696, 25060, 61264, 44397, 162912, 167793, 119821, 44333, 141244, 222459, 700,
    227387, 31800, 95963, 78294, 34217, 159085, 50830, 25594, 124897, 25164, 163663, 78801,
    101955, 117656, 8018, 38582, 18001, 17759, 134148, 237568, 59664, 193581, 43581, 222623,
    31880, 755, 102147, 89807, 70627, 25427, 7780, 1229, 84324, 34500, 69041, 25949, 193049,
    251621, 26420, 157264, 336, 71108, 112374, 29403, 51219, 51636, 79876, 86385, 207100, 117625,
    174669, 46056, 45090, 65175, 96062, 84809, 22981, 17691, 89738, 69185, 18931, 86367, 129501,
    1963, 157257, 136600, 69425, 34722, 2923, 109582, 198815, 154719, 19395, 82115, 251780, 93053,
    189719, 120832, 64264, 43478, 45156, 84458, 81420, 77152, 60821, 51699, 108537, 118711, 19018,
    141914, 163361, 19789, 40650, 163773, 23453, 52571, 61601, 115686, 66895, 89921, 138510,
    105910, 108968, 11934, 221401, 92851, 34896, 32687, 157484, 67053, 115652, 61232, 99520,
    90164, 39958, 77451, 45019, 60371, 66294, 19084, 115214, 125538, 87765, 152012, 80915, 26111,
    77333, 32284, 235536, 10009, 87834, 114509, 47498, 47039, 40084, 185376, 35497, 24692, 66984,
    115571, 162979, 176891, 183313, 141983, 152073, 10283, 44038, 92877, 172986, 53011, 20294,
    61898, 39162, 53090, 102927, 69657, 54099, 195048, 69685, 122115, 73442, 106808, 26316, 26951,
    64577, 3605, 10765, 122209, 121705, 90749, 54589, 134900, 200751, 136952, 235855, 134970,
    218726, 192686, 103502, 188042, 251796, 125958, 126002, 213592, 155521, 251749, 240389,
    207766, 103626, 219561, 116375, 211354, 98393, 235682, 100569, 176499, 232449, 5124, 204492,
    5285, 193886, 251773, 237803, 107871, 233451, 251455, 251502, 251808, 204551, 107128, 107683,
    194623, 223104, 204795, 158218, 251478, 161828, 33397, 89315, 251831, 58543, 214213, 145355,
    38399, 22104, 162237]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [44099, 59103, 42304, 169385, 25033, 22397, 30862, 135840, 59299, 70588, 76855, 59264, 22346,
    64063, 95865, 189847, 40294, 40227, 137700, 129403, 151683, 170268, 188732, 167140, 50437,
    28574, 525, 72719, 138114, 54372, 180716, 31268, 70750, 120550, 189697, 203937, 59858, 52410,
    164408, 51664, 60404, 137840, 125504, 77033, 91448, 151986, 66861, 78083, 3054, 46989, 129713,
    147973, 31076, 60699, 88001, 85126, 221429, 205612, 142485, 55528, 183604, 149075]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [169385, 27932, 25033, 38501, 59299, 59390, 59264, 17051, 70588, 76855, 43401, 40502, 170019,
    40227, 167729, 97888, 44468, 95865, 64063, 38715, 34382, 188732, 28574, 128741, 72719, 34352,
    156797, 120329, 187736, 70750, 234477, 203937, 164408, 77033, 91448, 53647, 212523, 142189,
    180716, 180765, 59858, 124991, 121721, 1497, 51664, 60404, 198798, 2902, 109066, 151986,
    79016, 138222, 164790, 217016, 74302, 159150, 129713, 60699, 10689, 221429, 185630, 55528,
    110695, 174778, 58236, 133805]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [44099, 59103, 22397, 77950, 167140, 24085, 59390, 525, 44671, 188732, 154591, 129403, 34382,
    45605, 50771, 203937, 34352, 170268, 164410, 31918, 25532, 119189, 50810, 155474, 125504,
    77033, 208795, 54372, 18894, 91651, 61342, 229710, 73320, 60404, 108025, 80910, 9316, 78083,
    3054, 106693, 10088, 79016, 138222, 11263, 47022, 217413, 114208, 31076, 211310, 85122,
    117925, 251852, 86993, 181397, 93606, 94212, 128286, 40215, 87384]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [167720, 44099, 59103, 115035, 22397, 135840, 77950, 30862, 76855, 51348, 64063, 91543, 70690,
    51106, 129291, 77924, 189847, 31918, 28574, 50771, 156357, 129403, 170268, 164408, 91448,
    138114, 54372, 200947, 31268, 25532, 180765, 7956, 68419, 70750, 91651, 25910, 59810, 59858,
    61342, 229710, 77183, 125504, 151986, 78083, 226600, 3054, 61657, 10088, 147973, 150581,
    31076, 54203, 117925, 251852, 55528, 116446, 93606, 168245, 149075]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [77899, 63834, 28369, 40413, 63906, 23990, 16988, 141089, 33620, 167, 188277, 188732, 30881,
    59171, 43401, 89666, 67983, 22605, 140243, 455, 28049, 22359, 40985, 40525, 70706, 17259,
    22812, 135893, 72647, 72669, 17072, 40227, 28547, 120524, 18894, 25427, 61264, 59973, 120840,
    28628, 34576, 164195, 164076, 71024, 115134, 40899, 214726, 18199, 45090, 86479, 87422,
    149920, 41344, 108791, 22865, 106616, 7866, 25594, 64266, 24332, 41015, 60330, 34328, 162736,
    28644, 113307, 107933, 167318, 120824, 90872, 197515, 203937, 149244, 208776, 40551, 84472,
    151802, 100726, 175826, 168403, 29168, 18902, 128741, 126860, 79460, 120617, 127380, 44872,
    105865, 216247, 7920, 7972, 24156, 68053, 184689, 8439, 24497, 81437, 175841, 164130, 7347,
    150984, 34254, 78699, 114287, 7679, 716, 192253, 248493, 41181, 25309, 164238, 51087, 28720,
    29710, 101625, 45171, 115140, 22981, 200860, 136050, 72419, 101943, 17960, 64190, 40028,
    137988, 28122, 128900, 129876, 86430, 8942, 201310, 46707, 8958, 248246, 60357, 8526, 60404,
    23290, 71419, 60864, 2003, 175912, 184968, 248389, 70762, 134687, 77094, 40058, 34826, 9316,
    32233, 60343, 8456, 40627, 64336, 155446, 117803, 184475, 220849, 51497, 60853, 46403, 45657,
    18506, 99397, 100810, 141914, 170318, 9735, 121880, 80852, 77076, 160383, 45500, 31574,
    126951, 198365, 190079, 92293, 179449, 86432, 92359, 238997, 79635, 102749, 211254, 164730,
    32284, 79743, 69549, 2357, 129682, 142399, 248445, 147674, 158570, 85029, 149440, 35557,
    54099, 173203, 9563, 1857, 203698, 65407, 60937, 41248, 206017, 129593, 65108, 176465, 163717,
    195499, 9831, 212320, 192516, 117818, 190288, 218616, 147906, 235550, 241795, 200952, 35769,
    175880, 146954, 46995, 97662, 106424, 120437, 120090, 72538, 52918, 53981, 98802, 35077,
    35845, 142189, 159150, 85071, 120121, 10387, 93325, 163788, 87977, 88197, 121036, 180836,
    74042, 127698, 65536, 100886, 228200, 183596, 121674, 39954, 136382, 9604, 93150, 18944,
    201139, 61407, 38985, 195385, 3000, 66760, 31709, 47292, 61014, 142124, 92205, 173753, 39918,
    115494, 99552, 81230, 9902, 114397, 52584, 61594, 192544, 11118, 117842, 224444, 106716,
    80039, 179263, 138222, 174062, 81914, 35501, 127656, 30117, 82388, 162979, 35825, 203467,
    92473, 90016, 197998, 86752, 3897, 217117, 66581, 122330, 10383, 91020, 26864, 20369, 100313,
    217421, 53231, 114208, 35170, 88215, 35636, 164657, 228156, 61236, 93031, 138243, 3539, 2581,
    53403, 38699, 232878, 121682, 85122, 91427, 106555, 108042, 61713, 212410, 86697, 107958,
    46933, 106065, 195568, 61866, 152087, 85749, 155878, 90170, 170643, 20437, 20469, 205580,
    181010, 181035, 243294, 205611, 64623, 247709, 251865, 225739, 243202, 220888, 152294, 251873,
    54904, 224183, 142539, 54976, 67155, 86839, 219370, 251889, 142579, 142599, 169351, 213506,
    55160, 194094, 210191, 4649, 142707, 115061, 90301, 27208, 215009, 229050, 110059, 217604,
    120158, 88674, 251660, 251912, 251018, 91159, 110135, 222757, 79173, 36436, 152745, 210281,
    247090, 227611, 251920, 244878, 69877, 47712, 251948, 13691, 116514, 236441, 13749, 171375,
    182590, 139149, 119459, 174739, 116561, 110494, 201244, 178695, 251955, 224470, 248413,
    188442, 75142, 204446, 110544, 160853, 224544, 183088, 251977, 182641, 184514, 237803, 168370,
    178748, 236457, 251989, 228951, 238336, 5374, 48341, 93848, 252007, 197135, 158092, 100606,
    207929, 207947, 245930, 21234, 137128, 158111]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [204605, 110855, 251304, 224093, 252016, 236065, 252036, 153251, 100621, 252056, 163638, 191147,
    111037, 62690, 106183, 252067, 252082, 222211, 204794, 237896, 123347, 226728, 204808, 171708,
    108442, 249129, 111138, 230676, 118928, 166073, 216557, 211667, 252104, 150656, 62942, 154884,
    250229, 208145, 132063, 252124, 239040, 219797, 248324, 107492, 244401, 107506, 114833,
    174793, 252135, 174807, 252155, 98848, 166132, 252164, 37423, 177819, 252176, 239208, 217962,
    21577, 94658, 63163, 172003, 230173, 211879, 198458, 163960, 188533, 63196, 208298, 242581,
    120300, 235483, 6384, 197721, 230577, 206694, 128345, 252203, 191523, 75818, 212783, 144593,
    166416, 238499, 212924, 239672, 216031, 144787, 233771, 205168, 240048, 15692, 100290, 176097,
    160181, 28334, 33280, 95202, 76145, 236607, 15795, 181936, 33920, 221099, 49657, 83725,
    203314, 168275, 156212, 155291, 181986, 91226, 233036, 178085, 189500, 133406, 180537, 202758,
    16031, 37901, 154405, 154424, 252209, 252236, 182039, 111916, 232686, 136523, 98724, 30760,
    208519, 124358, 191924, 203821, 158293, 233883, 89246, 41864, 33460, 91240, 208585, 252252,
    251372, 40373, 161966, 87253, 235441, 238238, 173912, 252269, 218902, 124402, 166897, 200001,
    41890, 230348, 63678, 84039, 89453, 84054, 58813, 218516, 124578, 240856, 180150, 42164,
    231046, 89580, 76782, 198528, 251735, 226284, 112309, 97470, 134005, 136538, 50247]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [70283, 167715, 167114, 22321, 39788, 22264, 27932, 25006, 50281, 29121, 33966, 33559, 33977,
    65820, 70588, 63971, 59390, 71000, 79682, 167127, 167729, 24085, 435, 31426, 22436, 59299,
    59208, 40502, 31463, 91512, 70666, 180716, 59315, 65829, 72719, 50830, 198720, 127342, 24527,
    31800, 59464, 29372, 24076, 118224, 71017, 25292, 59232, 25388, 120771, 207070, 102077, 84411,
    169960, 364, 34125, 17354, 17812, 262, 147555, 34382, 40459, 25264, 24262, 187738, 45605,
    50549, 51247, 44810, 69085, 172771, 124932, 137786, 91783, 119189, 70746, 728, 140308, 41390,
    23159, 25395, 45048, 102176, 84621, 100767, 126842, 121117, 78016, 79577, 25984, 1656, 53553,
    66379, 35417, 176283, 3457, 95893, 168801, 189732, 1357, 86480, 1802, 136326, 41203, 78395,
    102468, 34694, 51664, 84643, 71155, 29956, 136607, 159112, 164473, 109563, 109066, 187789,
    145650, 19887, 19892, 225622, 101098, 20054, 138428, 77267, 20094, 154697, 187800, 52725,
    24694, 66984, 46296, 101829, 183329, 100527, 54504, 3974, 87995, 142007, 10495, 74086, 82539,
    98155, 98969, 44860, 18066, 189877, 115280, 81582, 162304, 121202, 102222, 158999, 176671,
    217350, 220548, 225654, 81764, 53639, 114408, 33786, 71478, 73602, 81849, 134537, 98786,
    46881, 41451, 46912, 53737, 190195, 64497, 35809, 10149, 115727, 216911, 96344, 100511, 44030,
    47131, 11304, 97612, 18685, 182471, 35141, 243722, 236656, 134939, 243302, 190407, 248264,
    252286, 130599, 82880, 185630, 12776, 165317, 185682, 245232, 201625, 190609, 55430, 62392,
    219500, 55739, 80132, 252290, 239016, 241466, 159653, 240535, 103986, 223718, 97042, 225350,
    116907, 248196, 15618, 77758, 252318, 137339, 251478, 251571, 251598, 83931, 161950, 222007,
    252323, 247723, 133743, 200067, 232229, 162139, 156345]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [25033, 68776, 33543, 25046, 50345, 134062, 101928, 77945, 28455, 78334, 28905, 7063, 22541,
    1247, 17751, 120661, 51381, 96217, 7561, 95865, 134169, 336, 78001, 20384, 25178, 180765,
    66644, 61306, 77966, 159442, 160399, 96173, 77383, 203488, 66517, 17742, 113174, 44515,
    119839, 7292, 68033, 108537, 167914, 155391, 2057, 112389, 61463, 170338, 91448, 160410,
    87834, 11058, 47496, 146960, 109337, 3367, 141965, 210806, 142029, 27011, 248132, 248153,
    190544, 242060, 252337, 206297]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [33949, 70295, 67959, 25119, 44289, 24100, 43926, 50401, 77945, 25101, 28455, 59339, 176606,
    314, 96217, 29501, 78001, 120661, 89724, 7000, 173945, 17366, 69024, 134169, 7063, 45120,
    137711, 42420, 60144, 160399, 167914, 172855, 77383, 66517, 1210, 141751, 17742, 1058, 73148,
    68033, 90721, 175862, 136581, 159442, 179430, 112389, 141383, 81059, 187962, 109337, 196888,
    3367, 10230, 98213, 54115, 74590, 248132, 204230, 190544, 213534, 242060, 55278, 190978,
    67391]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [39800, 33949, 67959, 70297, 25119, 33543, 183, 44289, 44397, 24100, 50409, 50297, 22541,
    176606, 314, 96112, 78001, 8018, 50305, 173945, 137711, 69024, 17296, 25101, 7000, 44541,
    193563, 160399, 172855, 176835, 66517, 54115, 44333, 180765, 1210, 141751, 60144, 175862,
    136577, 159442, 169892, 113612, 150047, 98949, 87821, 187962, 146960, 3367, 10230, 107317,
    98213, 74590, 204230, 213534, 190978, 67391, 31642]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [39800, 70297, 33543, 68776, 25046, 183, 44397, 101928, 7077, 134062, 22459, 17343, 22541,
    96112, 78801, 7561, 134169, 8018, 51381, 7063, 78334, 44966, 176606, 69024, 31782, 193563,
    20384, 50305, 17296, 44333, 180765, 184256, 160399, 98955, 203488, 216285, 119839, 175862,
    78359, 102688, 108537, 170338, 91448, 208795, 240300, 87821, 164760, 26165, 47498, 187962,
    141965, 107317, 136363, 210806, 145702, 27011, 197022, 74614, 236062]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [167715, 30874, 33949, 67959, 25023, 22264, 27932, 22210, 39788, 22321, 95799, 50281, 70295,
    63794, 29121, 25119, 33966, 40250, 33977, 31426, 65820, 44289, 25101, 17296, 71000, 7000, 124,
    65829, 180716, 50297, 173945, 59299, 50409, 79682, 59315, 84411, 40502, 31212, 24076, 22644,
    24100, 72719, 59464, 45120, 29479, 17366, 70666, 81138, 179949, 99312, 78001, 314, 364, 64281,
    126873, 59232, 118224, 137711, 17354, 69024, 207070, 72627, 102077, 146646, 29501, 41371,
    89724, 30942, 24527, 70652, 44541, 50899, 91413, 90721, 118296, 34125, 25395, 141751, 73148,
    69043, 98999, 128780, 41390, 193200, 41128, 7648, 84343, 69085, 172771, 64314, 173695, 137780,
    60144, 172855, 102927, 35898, 40459, 45006, 45048, 1357, 68033, 8101, 78016, 2803, 1656,
    66379, 121359, 92260, 147612, 217350, 225622, 101111, 20101, 92658, 174558, 96311, 52725,
    187962, 115713, 100511, 66517, 98213, 180138, 20317, 115642, 32654, 54115, 122085, 39216,
    23159, 164019, 29679, 184628, 248503, 1802, 18978, 81582, 179040, 71159, 162304, 9702, 102222,
    113612, 122296, 60917, 210728, 107267, 53511, 23330, 3038, 71444, 120431, 46613, 160269,
    164473, 174475, 176671, 80910, 73390, 19934, 101098, 100452, 242756, 114408, 69518, 69524,
    81059, 138449, 134537, 185036, 176283, 102838, 154765, 146960, 32583, 47131, 164614, 127646,
    26219, 196888, 46285, 101829, 130203, 43701, 100527, 18685, 39114, 35141, 185252, 160452,
    93423, 117954, 228257, 205811, 74590, 243302, 206043, 78159, 80082, 28808, 204230, 130728,
    116226, 12862, 135139, 152601, 219500, 36770, 252367, 159653, 183399, 103986, 30380, 168565,
    223718, 237248, 131607, 107480, 139525, 94391, 48917, 6050, 108516, 133087, 199793, 49847,
    203343, 218207, 252380, 83931, 228783, 38190, 133743, 246930]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [167114, 63971, 435, 59339, 31800, 127342, 70588, 187738, 16922, 7063, 120771, 96217, 25265,
    72890, 40466, 175862, 262, 169960, 198720, 134169, 24262, 126842, 115280, 138182, 10149, 3457,
    34896, 159164, 59390, 50549, 98155, 147555, 193563, 134106, 34382, 102468, 51651, 192464,
    159442, 167914, 1688, 112859, 19162, 106664, 53551, 141383, 33786, 154697, 129664, 64497,
    248264, 181108, 228444, 64789, 114057, 248548, 248359, 248208, 252323]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [167114, 6863, 97487, 22709, 435, 59339, 187738, 70588, 91800, 134086, 78810, 96217, 25265,
    198720, 72890, 214383, 262, 200876, 120771, 34057, 24262, 59948, 126842, 3457, 159164, 128851,
    99714, 59390, 95893, 22931, 65960, 134169, 244927, 193580, 193563, 134106, 40466, 51651,
    167914, 209320, 19162, 106664, 26555, 141383, 170367, 45590, 32167, 29263, 106736, 142306,
    23533, 151576, 142028, 42864, 247616, 114057, 146501, 248338, 248548, 248571, 76130, 189575]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [70283, 167729, 16838, 68972, 22709, 22499, 97487, 50305, 59418, 31800, 44333, 31463, 995,
    96112, 76911, 95893, 200876, 34057, 193563, 59948, 126842, 43442, 22931, 98155, 1368, 244927,
    193580, 134106, 175862, 51651, 192464, 159442, 170275, 157294, 105944, 96170, 33786, 92443,
    97612, 23533, 85118, 159164, 128851, 248264, 42864, 238199, 239589, 83977, 252323]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [70283, 167114, 167729, 22709, 435, 97487, 50305, 78203, 31800, 24085, 70588, 187738, 31463,
    44333, 16922, 995, 175862, 262, 200876, 96112, 126842, 99714, 22931, 120771, 244927, 193563,
    134106, 51651, 159442, 170275, 157294, 33786, 10953, 138182, 92443, 248264, 248543, 114057,
    31642, 252323]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [70283, 167715, 33949, 67959, 70297, 22321, 39788, 22210, 97487, 63794, 25119, 33966, 39831,
    17296, 68972, 79682, 22709, 78203, 114175, 50365, 50297, 71000, 40250, 183, 167729, 24085,
    50409, 65829, 31463, 59315, 59418, 24100, 44289, 170018, 167127, 31426, 50305, 173945, 102077,
    44397, 193200, 76911, 69024, 91413, 314, 29479, 7575, 31800, 59464, 43415, 176606, 40441,
    25101, 44333, 29372, 118296, 137711, 84343, 203138, 60144, 44757, 107672, 44541, 98761, 64281,
    24527, 87670, 184256, 66056, 193563, 175862, 126842, 189719, 200876, 30942, 45229, 78604,
    146646, 118284, 995, 168815, 96112, 244927, 157204, 121117, 81681, 84494, 217350, 29868,
    28067, 108802, 45006, 22931, 45048, 98155, 98969, 1357, 178346, 77126, 51349, 85852, 34694,
    78016, 71159, 112479, 184491, 1656, 157294, 160269, 53553, 150047, 121359, 92260, 174475,
    221020, 206452, 84587, 225622, 176835, 92443, 26219, 98213, 165054, 54115, 236656, 29532,
    174434, 69085, 125437, 184863, 51972, 81578, 179042, 2766, 2781, 190039, 9702, 102222, 136617,
    77037, 113612, 42609, 24667, 78039, 34798, 200181, 80910, 147612, 136767, 151751, 152137,
    114373, 81764, 19934, 61080, 87785, 101652, 198227, 100452, 29263, 68395, 114408, 138406,
    70386, 47375, 54362, 119739, 115526, 114416, 92658, 185036, 96311, 52725, 176283, 73626,
    179755, 187962, 73904, 53787, 47131, 81960, 69590, 190103, 145664, 172964, 74329, 81994,
    52973, 114582, 66116, 167395, 180138, 39114, 61924, 10412, 102927, 142007, 35581, 121064,
    160452, 65575, 108054, 176296, 9583, 100822, 239726, 228271, 243302, 248264, 130558, 247760,
    35999, 130728, 69740, 204241, 252386, 126091, 240419, 212763, 5180, 36770, 42864, 101341,
    67387, 103986, 179834, 32930, 218054, 95082, 133087, 252415, 133133, 249290, 97318, 180453,
    214132, 128492, 238199, 233132, 218222, 31642, 228760, 201525, 146402, 133787]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [33543, 22264, 25006, 33977, 262, 40502, 59250, 59208, 72719, 22436, 22499, 180716, 7000, 34125,
    17354, 59299, 70594, 29501, 124932, 59390, 70666, 22541, 7648, 187336, 90721, 1802, 170275,
    101829, 32654, 24076, 45605, 172811, 17597, 25705, 98999, 137780, 159442, 121202, 92231,
    164473, 184797, 101111, 78948, 134537, 183807, 127646, 97612, 130203, 107317, 182294, 61966,
    74590, 252424, 185682, 252434, 183399, 189575, 156541, 245867, 67818, 83931]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [16838, 95799, 25023, 27932, 22264, 97629, 59250, 40502, 127337, 118224, 180716, 7000, 34125,
    45124, 1368, 34057, 70652, 29501, 17354, 187336, 22499, 84411, 24077, 170275, 78714, 89991,
    101835, 20317, 59299, 40459, 7648, 25705, 134106, 51413, 90721, 51651, 52011, 194495, 164473,
    45460, 105944, 172840, 73390, 101111, 183807, 127646, 46285, 130203, 115642, 35141, 251120,
    74590, 252461, 83977]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [16838, 33543, 27932, 25023, 115036, 97629, 50525, 127364, 78307, 17190, 59222, 22499, 118224,
    127337, 1368, 34057, 70652, 17354, 24077, 25532, 92233, 101835, 35871, 84411, 66268, 7648,
    34479, 25949, 90721, 78395, 127520, 194495, 105944, 9249, 45984, 73390, 98291, 79993, 52745,
    127646, 157337, 46285, 66558, 61793, 52292, 35141, 54595, 252473, 234412, 252434, 147133,
    105554, 58390, 233143, 83977]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [16838, 33543, 25006, 22389, 97629, 24061, 262, 50525, 40502, 59250, 78307, 59222, 22436, 59208,
    78334, 25532, 22499, 42407, 96062, 25164, 84403, 22735, 22541, 17354, 120626, 118719, 101835,
    24077, 45605, 17597, 78801, 78395, 127520, 200089, 92233, 105944, 9249, 45984, 78948, 183807,
    97612, 66558, 35141, 106020, 85170, 251120, 252485, 27147, 55835, 252434, 147133, 67818,
    112142, 58390, 233143]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [70283, 39800, 33543, 167114, 39788, 70297, 22389, 29121, 25006, 33966, 40502, 24085, 76895,
    59299, 183, 44289, 180716, 50305, 167127, 44333, 167729, 59150, 59208, 22436, 31426, 24100,
    44397, 31463, 65829, 146646, 102091, 22541, 50717, 364, 134193, 59456, 119821, 59232, 200633,
    262, 176606, 69024, 31800, 24076, 25532, 87625, 96112, 68443, 234074, 193563, 117592, 8018,
    44671, 175862, 78801, 98969, 64045, 164121, 126842, 178346, 137711, 218944, 124991, 78675,
    34382, 98999, 91783, 169970, 17597, 44840, 17871, 755, 151812, 45605, 119189, 95893, 50541,
    102176, 91795, 184256, 78604, 124932, 225677, 19629, 98949, 68092, 70325, 168801, 44860,
    129368, 214771, 134295, 137851, 136607, 175292, 71431, 1656, 77037, 53553, 150047, 121359,
    19809, 109066, 34798, 198815, 220548, 26165, 66558, 216285, 80074, 98155, 189200, 34694,
    179042, 81724, 71159, 25985, 102352, 128834, 28912, 26001, 170275, 98228, 92231, 159112,
    164473, 170338, 208795, 189991, 19887, 176835, 43701, 54504, 114582, 2495, 182471, 136363,
    236656, 106020, 64582, 54284, 74134, 35227, 195593, 93049, 180765, 66273, 118711, 169892,
    122268, 9287, 18627, 172822, 80910, 136767, 152137, 81764, 61560, 87785, 134388, 87821, 77267,
    20094, 175606, 54362, 193241, 46881, 96575, 46912, 202021, 187962, 216911, 96344, 92427,
    174718, 66984, 47131, 118539, 11304, 141965, 97612, 100527, 182294, 64521, 18685, 39118,
    61898, 85118, 35107, 10412, 53265, 122103, 78112, 3553, 211310, 3638, 185267, 102653, 35245,
    52391, 108212, 47698, 27011, 134939, 70826, 236362, 251120, 243302, 136682, 248264, 165241,
    204241, 245233, 204326, 85353, 212763, 36770, 226666, 236062, 193886, 188115, 157136, 183399,
    204575, 252502, 204622, 108406, 165874, 245991, 128232, 218050, 63446, 133087, 87098, 89000,
    249288, 156541, 245867, 210978, 232651, 178070, 251478, 67885, 228760, 95587, 231740, 231012,
    133743, 228801, 89389, 232229, 133974, 27913, 85816, 22175, 192177]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [167715, 22264, 27932, 50281, 25046, 33977, 22321, 101928, 59390, 7077, 65820, 71000, 127342,
    134062, 63971, 435, 198720, 22459, 50830, 33559, 91510, 70666, 72719, 147555, 84411, 172771,
    29372, 187738, 25388, 118224, 17812, 66379, 50549, 1357, 100767, 31782, 140308, 136326, 24694,
    102077, 23167, 41128, 70746, 86480, 1802, 81582, 84643, 121202, 8818, 240300, 101098, 46146,
    134727, 164760, 64497, 44030, 101829, 102927, 142007, 210806, 74086, 145702, 54799, 197022,
    252286, 204232, 79313, 103986, 225350, 15618, 135597, 137339, 251571, 83931, 161950, 162139]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [167715, 33949, 22264, 27932, 67959, 50281, 22210, 33977, 22321, 63794, 314, 50297, 435, 65820,
    71000, 59390, 107672, 72719, 118296, 70666, 25101, 29372, 72897, 118224, 66379, 59315, 173945,
    25395, 50549, 44541, 17812, 54115, 17296, 102077, 189719, 1357, 86480, 172771, 1802, 125437,
    197774, 81582, 121202, 113612, 174475, 217350, 68395, 114408, 20101, 46844, 115526, 101829,
    81994, 102927, 142007, 35141, 74086, 194328, 12776, 185682, 67387, 103986, 223718, 240315,
    199793, 252380, 83931, 161950, 162139]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [167715, 33949, 67959, 22210, 22321, 68972, 39831, 63802, 314, 50297, 114175, 71000, 50365,
    86155, 69128, 78307, 17296, 25164, 78334, 118296, 107672, 25101, 59222, 173945, 77126, 72897,
    96062, 44541, 164247, 25734, 65371, 42463, 134727, 197609, 142227, 29372, 193200, 189719,
    68415, 120855, 1357, 98139, 29518, 125437, 197774, 81578, 115370, 147576, 136617, 164598,
    34845, 147612, 217350, 151747, 114373, 77261, 100452, 68395, 119739, 46844, 228024, 114416,
    32306, 81994, 52973, 102927, 126922, 176296, 145702, 85170, 252424, 27147, 244559, 185781,
    103986, 179834, 14180, 204747, 252522, 111784, 218486, 218222, 201525, 133787]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [33949, 22279, 25046, 22210, 25022, 101928, 7077, 63885, 50365, 134062, 22459, 59390, 435,
    107672, 140314, 78334, 69128, 25164, 86155, 25388, 150490, 17812, 25734, 42032, 77122, 86480,
    96062, 744, 147576, 42463, 332, 189719, 60187, 141821, 50549, 31827, 147555, 65896, 168964,
    1802, 121755, 169042, 43619, 155414, 134727, 43881, 7138, 59222, 68415, 38582, 120855, 87670,
    44541, 162973, 65201, 159760, 18524, 136617, 61030, 87793, 228024, 146687, 32296, 164760,
    52707, 10023, 79016, 47022, 176891, 150567, 32306, 96356, 74086, 142029, 145702, 78380, 10758,
    157515, 117925, 82683, 134900, 252530, 213592, 27147, 252558, 72568, 165366, 135129, 185781,
    90468, 48034, 191083, 131753, 30477, 177568, 135597, 240315, 89541, 202964, 173661]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [25006, 22210, 33543, 63802, 70297, 33966, 24061, 16978, 187312, 50365, 78307, 22644, 17419,
    25164, 44333, 31426, 78203, 16910, 167, 50401, 24085, 59222, 59404, 102091, 22615, 78334,
    140243, 44397, 72647, 44373, 24100, 22812, 22541, 25532, 80711, 167318, 29223, 87670, 98969,
    59683, 96196, 189719, 96062, 96225, 64045, 17366, 7347, 17549, 69024, 197538, 86072, 184256,
    197515, 79466, 203412, 149934, 78801, 50694, 34174, 78604, 119821, 34265, 25288, 84343,
    137711, 169970, 44541, 200850, 72993, 79753, 25455, 25734, 164113, 44671, 929, 107672, 34576,
    28676, 201974, 44757, 29532, 45229, 41344, 193563, 115148, 25949, 78766, 118757, 51053,
    119189, 77122, 120855, 91759, 34559, 175862, 59705, 90702, 68457, 121117, 26414, 164272,
    120370, 108924, 8722, 53533, 206017, 96262, 176465, 134314, 46040, 126951, 179449, 61063,
    241013, 9008, 9032, 121755, 1871, 61345, 207100, 220851, 2781, 115370, 147576, 25985, 137851,
    2028, 2171, 77048, 53507, 1709, 112356, 195387, 66760, 115235, 125303, 84845, 200181, 225635,
    51892, 121775, 78395, 117801, 179042, 28912, 107247, 71431, 179482, 164428, 52474, 60937,
    60958, 79951, 106035, 73203, 150047, 121359, 170338, 221020, 34824, 34845, 10023, 187936,
    157308, 46246, 81960, 9489, 203467, 43701, 179774, 85029, 53081, 91020, 226423, 136363,
    130126, 113951, 86027, 100830, 155876, 4036, 151548, 138517, 127985, 93131, 43619, 1921,
    167905, 128834, 64216, 190056, 77037, 170322, 149345, 39924, 61080, 176835, 87785, 115482,
    30027, 141407, 164730, 52650, 9977, 197609, 61713, 212410, 47505, 134741, 130283, 52745,
    53787, 81914, 196944, 118539, 190103, 3864, 52882, 172964, 32306, 26822, 81994, 3462, 136834,
    3493, 122330, 10356, 92934, 43756, 127680, 217421, 11574, 128877, 73681, 236656, 99507, 10619,
    151760, 88001, 118846, 169084, 211310, 23599, 10758, 4070, 2646, 237065, 73177, 100802, 98228,
    168847, 164537, 152137, 238997, 178416, 212324, 200930, 220621, 217427, 179467, 68395, 155493,
    102739, 20071, 54362, 74226, 175130, 78858, 115378, 54387, 26165, 32537, 242770, 81263, 47022,
    96344, 174062, 35501, 3797, 96718, 96724, 145596, 157337, 90989, 11328, 52916, 218632, 100527,
    52973, 11361, 61924, 3515, 93311, 187872, 229281, 28578, 71301, 90774, 10606, 64582, 78380,
    35725, 96957, 188803, 97554, 42609, 107283, 46800, 247482, 154717, 134388, 85714, 106736,
    189612, 70905, 53863, 26864, 163778, 114206, 47698, 117925, 74368, 234878, 227467, 12272,
    252530, 85170, 220360, 220888, 243302, 157596, 79129, 190407, 138661, 82796, 82805, 199010,
    213373, 77624, 4322, 222702, 252563, 142617, 219421, 224034, 213510, 152403, 252586, 39391,
    155157, 177173, 27147, 252558, 72568, 20567, 24846, 245233, 130812, 90301, 137017, 180567,
    231910, 249484, 126091, 184107, 83190, 206546, 190749, 129070, 202278, 143109, 238739, 193493,
    36603, 83482, 252605, 138978, 160234, 83512, 177382, 85353, 139204, 48044, 216124, 93703,
    135312, 114830, 241624, 252621, 158744, 175638, 56101, 238336, 103921, 197073, 227703, 48309,
    32832, 252434, 114034, 157150, 227728, 207929, 207947, 137584, 137128, 161014, 204605, 173806,
    165838, 252624, 159315, 208974, 135344, 56345, 232513, 147386, 14180, 155551, 207996, 211576,
    100621, 140784, 252640, 191147, 231481, 248636, 227138, 208036, 252658, 252067, 183151,
    139385, 137161, 30477, 123303, 246015, 80244, 204808, 27464, 203279, 111138, 240651, 216791,
    94176, 211667, 153402, 14563, 252680, 187538]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [14577, 252697, 112901, 27473, 252715, 206654, 80378, 206994, 81302, 146055, 177669, 230077,
    252726, 72134, 249166, 131930, 14705, 204891, 62950, 242967, 235626, 104425, 250988, 229636,
    149644, 118133, 67561, 150777, 174847, 14957, 228633, 177825, 214419, 75654, 174856, 252741,
    199547, 199557, 112759, 48994, 94506, 135495, 117248, 97194, 132500, 252754, 252771, 94615,
    174191, 208271, 199613, 219915, 111507, 234655, 100064, 211879, 192953, 252797, 186520,
    197230, 167612, 57222, 252203, 117398, 108516, 21602, 252807, 244224, 252829, 252847, 186679,
    240280, 246107, 199727, 100104, 225413, 132838, 186720, 238037, 250268, 212703, 37829, 129152,
    57566, 154139, 76056, 132896, 49310, 205147, 33193, 57604, 33212, 57662, 252522, 196458,
    221890, 87012, 199769, 87058, 252857, 155100, 176097, 57715, 136691, 249290, 252877, 137311,
    252882, 133338, 205289, 135681, 233014, 205342, 89071, 189500, 105283, 161852, 77856, 252898,
    232686, 154435, 95427, 252920, 83899, 252935, 58152, 203821, 161887, 58161, 105517, 233132,
    252956, 166787, 235236, 218486, 63520, 95527, 41864, 67885, 31659, 230320, 85532, 243138,
    58390, 21884, 233143, 40373, 41877, 252975, 197429, 182134, 58446, 21945, 182159, 91295,
    228801, 89389, 206838, 63656, 176205, 16610, 24986, 187187, 154488, 89488, 247007, 240856,
    252976, 207316, 76758, 146769, 172693, 31182, 226284, 149784, 252994, 105777, 59063]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [70283, 77899, 16840, 33949, 68776, 25022, 22389, 68972, 184555, 141089, 33976, 167127, 33620,
    183, 50421, 50305, 25140, 262, 44468, 40227, 167729, 135893, 163989, 22735, 86155, 17072,
    128741, 22709, 70706, 7748, 38582, 150984, 7299, 31800, 8116, 120329, 64266, 141779, 207337,
    137679, 214726, 237582, 34254, 45605, 184689, 120840, 164056, 31827, 164247, 68053, 151812,
    180765, 25427, 50541, 50717, 136060, 59733, 22981, 40985, 18894, 141821, 68443, 234074, 17679,
    17871, 755, 91415, 126842, 45090, 120824, 105865, 24202, 126911, 71159, 68415, 41015, 60330,
    194696, 124991, 34382, 748, 19629, 190000, 176702, 26001, 59791, 24317, 84602, 98155, 96112,
    178346, 18426, 40627, 214771, 102352, 159112, 34798, 66558, 146646, 61278, 164195, 24527,
    98139, 129368, 61366, 65407, 175292, 42463, 174579, 73217, 32233, 152024, 102768, 47039,
    47044, 66939, 92427, 66984, 183313, 3413, 114582, 200137, 149440, 122346, 126922, 216285,
    164657, 106020, 47633, 35245, 108212, 42407, 18931, 118711, 184968, 136617, 31574, 198365,
    92367, 46741, 77261, 151160, 167953, 52572, 64464, 140485, 147906, 79729, 32296, 35357, 52707,
    81233, 33819, 80039, 80057, 187962, 185164, 96689, 90016, 39118, 159150, 61898, 10391, 172992,
    87977, 90791, 62016, 60699, 85749, 138243, 78112, 38699, 122370, 102653, 126937, 4135, 82683,
    130355, 229828, 142433, 130381, 247709, 54722, 251114, 251120, 204197, 130509, 193805, 62283,
    88447, 232071, 203520, 253018, 39348, 209644, 12668, 242865, 165241, 253026, 223901, 69755,
    253055, 165366, 171138, 116265, 217604, 229925, 185781, 240419, 219549, 202302, 165552,
    152745, 74880, 219628, 202347, 225896, 253060, 120209, 193886, 241839, 5303, 211421, 56207,
    225077, 204575, 251304, 253076, 236065, 108406, 165874, 227058, 208022, 253094, 191188,
    212860, 95272, 137385, 252236, 214563, 38009, 89246, 67856, 101595, 191978, 145284, 158365,
    27858, 124578, 187260, 97470, 192179, 22195]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [44099, 59103, 25046, 29121, 63885, 101928, 63834, 22279, 59171, 120524, 150490, 134062, 60187,
    44289, 17259, 39800, 76895, 63854, 42032, 29168, 18005, 182930, 198059, 70725, 1541, 28644,
    78699, 192253, 8667, 149320, 44840, 84472, 72429, 34471, 117687, 26435, 145702, 7182, 44860,
    45171, 120810, 40434, 203937, 168964, 40028, 159760, 119856, 198336, 61463, 61560, 26111,
    192516, 32284, 193241, 69549, 217454, 200952, 46995, 180836, 127698, 151261, 32700, 39954,
    46361, 157519, 102660, 27011, 181010, 236362, 136682, 204218, 160148, 143103, 153353, 111162,
    158391, 173661]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [42304, 39788, 63906, 63834, 43401, 170018, 17296, 72669, 24077, 27946, 314, 22359, 59232,
    97629, 76895, 59171, 410, 17190, 188732, 167684, 50525, 364, 67983, 22499, 25059, 44289,
    29168, 44860, 34231, 17259, 68337, 66048, 192253, 188277, 120524, 38554, 118296, 7779, 7648,
    44570, 72429, 51413, 34313, 78699, 85852, 51501, 118284, 72918, 1347, 45171, 84461, 84472,
    164238, 44778, 101617, 40028, 32034, 2357, 157317, 18199, 44840, 7679, 28644, 120626, 34479,
    69085, 108838, 98999, 41203, 81578, 71419, 200089, 45657, 60864, 45284, 136607, 206498, 19809,
    235504, 84587, 61560, 81191, 32284, 46995, 221406, 86752, 106065, 145509, 142189, 180836,
    176296, 93031, 93150, 27011, 181010, 236362, 136682, 71813, 252485, 213592, 12845, 20744,
    160148, 194515, 158637, 13338, 197135, 227255, 21232, 158111, 147133, 182039, 76712, 64906,
    50201, 173661]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [31754, 67957, 170018, 148, 17296, 28882, 38510, 68380, 6930, 76887, 25059, 59771, 24077, 38485,
    59232, 34231, 645, 97514, 67983, 50525, 46389, 124967, 174287, 22499, 45171, 78699, 120524,
    118284, 7779, 91699, 51413, 151684, 60422, 45284, 109582, 52372, 59632, 1099, 72918, 90706,
    7648, 84461, 84472, 108838, 34313, 98999, 44778, 71419, 92233, 146700, 78039, 52517, 235504,
    84587, 157317, 128969, 86752, 150567, 154769, 92877, 238986, 10446, 250912, 93031, 39954,
    127513, 197135, 227255, 191083, 147133, 194390, 223102, 238650, 112142, 83977, 76712, 105744,
    173661]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [31754, 44099, 59103, 114164, 101928, 25046, 29121, 148, 537, 39800, 33561, 38485, 65820, 34231,
    158481, 198059, 63834, 76895, 147538, 90706, 59658, 174287, 101617, 134062, 45019, 32079,
    120810, 40434, 51381, 151684, 44778, 45284, 92233, 109582, 78039, 73369, 235504, 137432,
    250912, 93031, 82115, 194390, 223102]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [70283, 77893, 67957, 97487, 33949, 68972, 167127, 97629, 17296, 183, 76887, 25059, 50305,
    43401, 312, 22499, 410, 24077, 59171, 31463, 44289, 22709, 28547, 25101, 72659, 170018, 17190,
    167729, 127337, 76911, 163989, 17259, 50525, 67983, 59418, 27967, 98930, 645, 70706, 40227,
    18220, 150481, 64266, 200876, 8116, 482, 184689, 108802, 60330, 7299, 34254, 229783, 91415,
    97514, 87422, 150984, 64026, 120328, 17076, 41015, 207337, 176606, 68443, 136060, 24202,
    126842, 212457, 118296, 45090, 24156, 34328, 66056, 108838, 44778, 101983, 72918, 184653,
    159438, 68053, 71159, 8795, 38554, 51480, 61264, 118284, 64281, 24527, 168815, 7648, 7679,
    129368, 120824, 72429, 50980, 176694, 45284, 53553, 146646, 41224, 7779, 22955, 98155, 1347,
    178346, 34347, 42077, 34479, 22981, 51413, 121122, 8488, 81578, 137994, 117618, 60422, 127520,
    77076, 52517, 92309, 32233, 157317, 158570, 3539, 18199, 101951, 1103, 164195, 96112, 45171,
    84461, 91697, 183743, 105865, 121720, 117687, 81681, 87749, 2766, 51700, 71419, 70856, 92233,
    136617, 70762, 206498, 78799, 84874, 201986, 147614, 235504, 84587, 46741, 115515, 151160,
    69497, 114397, 100452, 52604, 114416, 170583, 81922, 92443, 69590, 30117, 61177, 121036,
    121049, 195360, 99751, 39954, 3638, 108212, 40459, 69085, 85852, 51972, 200089, 45657, 169892,
    77216, 247730, 2932, 248389, 8918, 101652, 46764, 9902, 198227, 117822, 192544, 119739, 47427,
    32284, 147906, 79729, 32296, 52701, 2357, 92680, 102851, 183807, 46995, 226635, 109005, 72538,
    90016, 86752, 106065, 114582, 149440, 142179, 102927, 187395, 151261, 60683, 62016, 10644,
    239726, 138243, 138281, 170643, 122397, 127513, 102653, 93150, 130381, 228271, 54722, 88447,
    71813, 4337, 155954, 253036, 12738, 130767, 210191, 252485, 69755, 204241, 217604, 252386,
    180582, 222757, 240419, 20744, 194515, 152737, 158637, 74880, 152764, 219628, 253060, 131254,
    181515, 101341, 56147, 197135, 100606, 37010, 204571, 147133, 247960, 131693, 212850, 118928,
    191740, 205168, 133107, 28334, 135623, 253111, 97318, 253128, 87229, 136523, 21835, 112142,
    208585, 252252, 251372, 87253, 235441, 251713, 150879, 27856, 158382, 64906, 89572, 41947,
    173661, 192179]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [16840, 42304, 25022, 22389, 22321, 71000, 44468, 135893, 50421, 25140, 262, 193200, 22359,
    40551, 63834, 455, 22735, 28644, 31800, 50297, 188732, 86155, 25264, 188277, 120524, 28067,
    68337, 25395, 84602, 42407, 203951, 192253, 141089, 59973, 120840, 44570, 194696, 164056,
    17679, 34313, 40627, 145650, 152024, 47044, 29168, 59791, 45605, 18894, 25427, 120626, 203138,
    164238, 101617, 61366, 60864, 65407, 42463, 73217, 19809, 78039, 34798, 217350, 47131, 167395,
    10743, 82665, 251120, 171004, 13338, 13545, 43031, 21234, 191188, 238199, 124578, 167032,
    50201, 97470]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16838, 27932, 25023, 197482, 42304, 22321, 118214, 71000, 135893, 59464, 25119, 63885, 193200,
    63834, 50297, 159, 22359, 28644, 188732, 28392, 7104, 28067, 59973, 128741, 141777, 92473,
    107821, 188277, 40985, 120840, 45048, 174434, 34057, 118224, 44570, 203138, 192253, 40627,
    217350, 145658, 29168, 18894, 25427, 8267, 1368, 208776, 60404, 60864, 81168, 194495, 179237,
    81764, 29263, 97662, 47131, 47150, 26219, 101835, 167395, 18685, 39118, 160452, 82551, 90749,
    219249, 236517, 252473, 13545, 77711, 103986, 238199, 218222, 218902, 156680]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [0, 25023, 22321, 118214, 23968, 68776, 50297, 22389, 63885, 168889, 25119, 38510, 7104, 225593,
    193200, 25251, 120615, 189706, 71053, 141779, 174287, 22359, 86155, 64126, 65407, 42463,
    29168, 7748, 18894, 27975, 34057, 17679, 8365, 18426, 1460, 81168, 102222, 88053, 64464,
    106754, 152024, 136910, 47150, 18685, 39118, 250912, 99520, 185427, 12111, 142402, 236517,
    13545, 246551, 77711, 216779, 21234, 159684, 204747, 191188, 94192, 216557, 219736]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [31754, 16840, 25022, 33976, 23968, 22389, 38510, 68776, 68380, 25140, 262, 59771, 22735,
    120615, 164056, 124967, 755, 33986, 174287, 17706, 38485, 194696, 179430, 42463, 86155, 59791,
    45605, 18902, 42407, 237582, 34313, 73217, 146700, 78039, 34798, 179237, 152024, 81233,
    136910, 97658, 47039, 20218, 39118, 182350, 52372, 77711, 241839, 253142, 56207, 159684,
    253094, 191188, 223102, 253153, 168310, 83977, 218902]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [6789]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [6789]
private theorem eq55 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [59103, 44099, 40413, 22279, 39800, 63834, 68776, 25046, 23991, 16978, 22292, 101928, 28890,
    163980, 65820, 25164, 6886, 187312, 30881, 89666, 24100, 65009, 183, 63885, 50401, 120329,
    29146, 6930, 189645, 68380, 126873, 7120, 64979, 28500, 22605, 44325, 17128, 7030, 63992,
    119821, 50810, 194696, 113729, 29403, 198059, 34174, 81139, 25228, 175803, 237568, 40434,
    31827, 154591, 31347, 45067, 7650, 68415, 68419, 162929, 7182, 136050, 42094, 51348, 96089,
    95852, 184628, 248503, 251621, 59973, 149920, 87670, 18001, 201976, 113591, 8173, 51219,
    97883, 45605, 189719, 45156, 34326, 45019, 170175, 24202, 80711, 170077, 59658, 59683, 23195,
    248493, 77122, 120810, 18894, 125158, 18066, 84809, 60343, 117669, 61342, 129501, 207100,
    159442, 60821, 71143, 149320, 26420, 45621, 121202, 66326, 65421, 169477, 160383, 40650,
    46056, 167953, 61601, 154717, 115686, 65258, 61106, 68875, 32547, 128993, 73442, 9010, 9036,
    117687, 40028, 169042, 119856, 147576, 118711, 19018, 1963, 2830, 155474, 141914, 73494,
    164428, 210911, 1690, 151856, 19683, 38995, 73813, 45932, 64454, 92293, 172822, 88061, 80028,
    32256, 200111, 155493, 113218, 140485, 175606, 26608, 235536, 3054, 81233, 138510, 10088,
    210109, 203488, 82333, 211199, 35477, 105910, 185164, 47022, 11987, 69657, 32687, 30185,
    73641, 35578, 67053, 230859, 129736, 65575, 61232, 134632, 53307, 90170, 118342, 39958,
    185267, 109540, 115679, 35739, 108212, 86377, 203698, 163361, 125525, 70362, 53507, 68105,
    173741, 47288, 138357, 146700, 173753, 155414, 39924, 9316, 241013, 179881, 99552, 179467,
    230412, 73419, 129995, 61643, 86699, 138182, 31314, 126972, 113478, 219222, 53231, 35170,
    106808, 99520, 100545, 155876, 3557, 38703, 20456, 176901, 39272, 65603, 157519, 82152, 96225,
    127835, 2308, 163755, 52124, 71444, 92309, 228024, 114554, 105958, 221417, 216285, 183596,
    10644, 3625, 212801, 117925, 79095, 117954, 134900, 222185, 209609, 253172, 88356, 207470,
    64623, 252540, 251114, 180039, 88402, 116090, 4258, 126074, 251852, 194910, 171231, 215159,
    129070, 217710, 193493, 103626, 88779, 4850, 253197, 13412, 83462, 222476, 194370, 116423,
    90468, 211354, 103728, 119083, 47787, 253206, 181397, 171385, 212368, 226440, 103774, 226342,
    140746, 199278, 221664, 152993, 204446, 48044, 204492, 218829, 203561, 215213, 213697, 206619,
    163638, 239449, 213742, 144049, 169820, 253229, 239655, 21448, 191188, 161253, 223102, 194623,
    101804, 246015, 97077, 111138, 244368, 111162, 246020, 67517, 94212, 128278, 204834, 107484,
    149569, 208126, 62857, 14720, 202561, 148536, 56782, 139560, 248004, 94443, 253240, 226005,
    148622, 114977, 174847, 153597, 166202, 104544, 5969, 117398, 208318, 108512, 253252, 37674,
    252829, 240280, 72256, 106277, 174385, 33151, 212920, 233771, 33909, 205168, 202709, 140000,
    27716, 77758, 133141, 177979, 166556, 236607, 57779, 253275, 196581, 144923, 133434, 33397,
    253295, 30727, 253303, 176205, 233910, 253322, 253337, 182914, 84092, 145355, 84099, 40399,
    150351, 76782, 33507, 16785, 154562, 87384, 158416]
private theorem eq56 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 2, 1) (1, 0, 1) c56 =
  m56 := by decide +kernel
private noncomputable def c57 : List Nat :=
  [167720, 25022, 79445, 77, 95941, 22397, 217310, 17153, 63858, 332, 29573, 84403, 65777, 28401,
    29461, 114164, 33561, 50345, 40280, 134062, 40521, 33541, 70690, 44397, 78334, 77950, 31918,
    167127, 17219, 31782, 141244, 40887, 66644, 150490, 17419, 91795, 189732, 84324, 28676, 59810,
    60123, 25427, 156357, 129403, 91759, 163, 125068, 137693, 149244, 102147, 89738, 28067, 38582,
    175841, 50771, 182930, 40899, 210083, 64155, 80684, 64264, 81420, 51258, 25339, 29518, 65933,
    112374, 91651, 65175, 187909, 64232, 61080, 87857, 195048, 122115, 95963, 23159, 1305, 38897,
    7679, 96062, 84458, 17759, 119801, 170268, 151132, 157264, 115191, 193485, 8579, 79635, 66827,
    26111, 52571, 81807, 206876, 61657, 193241, 92658, 109272, 200947, 10025, 175880, 64246,
    10103, 54084, 157484, 127176, 150581, 31076, 74086, 60187, 19599, 78801, 168820, 8667, 79876,
    121733, 86367, 237462, 155462, 86385, 89807, 52420, 66294, 117625, 125504, 184968, 122268,
    34722, 115214, 92025, 115217, 175065, 136855, 31709, 189949, 154634, 142274, 192376, 129441,
    99362, 42609, 9243, 61030, 170338, 167331, 109582, 198815, 174669, 180827, 87765, 121399,
    189991, 86432, 23453, 180281, 99538, 46764, 30026, 19966, 138174, 114509, 194236, 41430,
    89921, 46995, 115652, 89943, 86031, 145702, 54589, 27011, 229828, 218726, 192686, 197638,
    158612, 245207, 203038, 203884, 20779, 83297, 148343, 113968, 116514, 225896, 79303, 93606,
    236062, 146882, 62926, 148502, 132063, 243526, 252154, 132161, 243190, 94486, 153802, 205040,
    215427, 15383, 202672, 21620, 100104, 225393, 155100, 220136, 191812, 140081, 155054, 196628,
    214213, 133839, 210695, 237509]
private theorem eq57 : m56 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [115035, 29121, 31268, 22541, 176241, 76895, 44145, 59664, 72368, 180765, 7956, 50655, 86228,
    129387, 120480, 24505, 66022, 78294, 64314, 164572, 9388, 54203, 50541, 66273, 45090, 77924,
    189847, 79618, 163763, 192544, 87834, 118499, 114432, 64951, 25532, 71108, 192268, 66129,
    40997, 51106, 1312, 1229, 44860, 50563, 25451, 70725, 164410, 198064, 19789, 164490, 102732,
    107223, 179372, 149363, 74216, 20098, 170506, 32284, 32296, 224420, 214413, 101186, 65514,
    147979, 164860, 142029, 236362, 134970, 62268, 67125, 184121, 98393, 243469, 111353, 104509,
    166162, 5941, 156084, 89000, 186858, 250183, 58543, 200000]
private theorem eq58 : m57 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [25006, 40985, 29121, 22541, 72368, 76895, 180765, 119189, 50830, 86228, 34555, 7956, 137743,
    101955, 66022, 91783, 164572, 25532, 61264, 50541, 66273, 45090, 70725, 192544, 87834, 71108,
    25388, 141821, 1229, 44860, 50563, 98139, 25451, 137808, 51471, 1541, 102352, 9162, 2923,
    222666, 19789, 208795, 34826, 163763, 107223, 179372, 232247, 84881, 32284, 11263, 114208,
    60699, 236670, 236362, 134970, 67125, 62283, 152681, 243469, 100569, 236369, 194956, 143456,
    14812, 111552, 155657, 89000, 186858, 250183, 58543]
private theorem eq59 : m57 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 18 24 m59 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat := [6789]
private theorem eq60 : m57 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat := [6789]
private theorem eq61 : m57 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [25022, 70297, 16840, 25006, 33543, 29121, 22389, 24085, 40227, 332, 40521, 40985, 31918, 78334,
    42032, 59153, 50305, 167127, 120480, 33620, 44397, 134062, 76895, 141089, 22541, 182930,
    34086, 150490, 31782, 180765, 120855, 45090, 40899, 63854, 50541, 141821, 184256, 7920, 17417,
    38582, 98155, 34352, 25427, 61278, 60187, 50771, 68457, 95963, 43474, 91795, 164113, 200860,
    34559, 25532, 64266, 175841, 78801, 193435, 64155, 9006, 90791, 119189, 91651, 7679, 96062,
    44671, 60123, 8667, 170268, 1541, 184968, 193485, 208795, 86432, 90774, 236656, 137941, 78380,
    82115, 102176, 65332, 178346, 60330, 18931, 121755, 86367, 89807, 179042, 65407, 77033,
    121355, 61030, 34798, 198815, 197445, 189991, 52650, 52707, 217454, 10023, 35761, 64497,
    10103, 81263, 11263, 126922, 106020, 145702, 26953, 211310, 129789, 18902, 98139, 25455,
    155446, 229710, 167366, 25985, 102352, 26001, 190056, 42463, 1635, 122268, 115217, 31709,
    179493, 129593, 73203, 42609, 18606, 34826, 201986, 80910, 96433, 99538, 87793, 212324, 26111,
    20010, 102767, 35357, 102768, 35467, 187962, 185140, 217413, 159174, 60699, 89943, 86031,
    32700, 100830, 35211, 35725, 126937, 102660, 129804, 47698, 27011, 82683, 30267, 229828,
    204103, 236362, 62283, 158612, 229925, 185781, 67253, 148382, 210281, 85353, 143375, 253346,
    93606, 236062, 143456, 120231, 181615, 253094, 196211, 30477, 211620, 240651, 209867, 199468,
    253361, 132063, 111312, 228633, 181856, 168259, 133338, 173619, 147312, 76721, 231046, 158391]
private theorem eq62 : m56 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [70283, 187297, 79445, 77899, 114164, 33561, 77, 80684, 50345, 70725, 59390, 68443, 167194,
    86228, 28676, 206410, 95941, 29573, 64045, 124897, 129403, 149244, 120840, 203937, 28188,
    89730, 65777, 63858, 84411, 25388, 189732, 17759, 175862, 84458, 158897, 34382, 157264,
    127176, 74086, 64577, 122209, 251780, 67108, 164195, 44860, 44840, 65175, 129368, 189801,
    79876, 66294, 60404, 69425, 175926, 87765, 19966, 52571, 79743, 114509, 175880, 54084, 115652,
    114208, 121705, 54589, 130874, 20779, 148343, 67271, 62472, 247090, 83512, 107128, 220136,
    251478, 250183, 58543, 211124, 251389, 220317]
private theorem eq63 : m62 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [70283, 33949, 77899, 114164, 33966, 108756, 86155, 31426, 50365, 78307, 59171, 70725, 80684,
    141244, 64045, 68053, 167, 29573, 29168, 7748, 120840, 28676, 8158, 65936, 68443, 140243,
    25388, 34576, 189732, 1802, 96196, 1305, 50549, 41344, 150984, 203937, 34471, 34382, 175862,
    79876, 220849, 64216, 77048, 183038, 98969, 44840, 41015, 59705, 19629, 214771, 60404, 176702,
    175912, 175926, 151160, 217427, 79729, 32296, 164760, 212410, 79016, 46995, 180836, 136363,
    151760, 169084, 119580, 74368, 136682, 109690, 221029, 67271, 83512, 252640, 141161, 252067,
    165968, 251389]
private theorem eq64 : m62 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 18 24 m64 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat := [6789]
private theorem eq65 : m62 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 18 24 m65 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat := [6789]
private theorem eq66 : m62 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [6789]
private theorem eq67 : m56 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [6789]
private theorem eq68 : m56 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,8,5) (1,0,1) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,8,7) (1,0,1) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,8,1) (1,0,1) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,8,3) (1,0,1) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,8,1) (1,0,1) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,8,3) (1,0,1) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,4,1) (1,0,1) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,8,5) (1,0,1) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,8,7) (1,0,1) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,4,3) (1,0,1) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,8,-3) (1,0,1) R03.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,8,-1) (1,0,1) R03.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,8,-7) (1,0,1) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,8,-5) (1,0,1) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,8,-7) (1,0,1) R03.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,8,-5) (1,0,1) R03.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,4,-3) (1,0,1) R03.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,8,-3) (1,0,1) R03.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,8,-1) (1,0,1) R03.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,4,-1) (1,0,1) R03.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,8,-3) (1,0,1) R03.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,8,-1) (1,0,1) R03.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,4,-1) (1,0,1) R03.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,8,-7) (1,0,1) R03.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,8,-5) (1,0,1) R03.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,4,-3) (1,0,1) R03.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,4,-3) (1,0,1) R03.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,4,-1) (1,0,1) R03.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,2,-1) (1,0,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done59 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq59
    sp59
private theorem done60 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,8,5) (1,0,1) R03.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,8,7) (1,0,1) R03.union m57 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done57 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,4,3) (1,0,1) R03.union m56 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done64 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq64
    sp64
private theorem done65 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,8,1) (1,0,1) R03.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,8,3) (1,0,1) R03.union m62 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done62 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,4,1) (1,0,1) R03.union m56 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,4,1) (1,0,1) R03.union m56 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,4,3) (1,0,1) R03.union m56 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done56 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,2,1) (1,0,1) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 17 23 dirs17 dirs23 (1,2,4) (0,1,0) (1,0,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo2.R03.PosY
