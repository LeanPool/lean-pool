/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R04Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R04.PosZ
/-- Packed bitset 0 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask0 : Nat := sunMask% [
  "575f5557f5f75557d55ff5ff5f55d5ffffff5d55f757f5d55555f7d5d5f5df5555g12/55f577555d55dddf",
  "ddd55f55ffddfd5d75f5fffddd46ff66d6ffd5dffffdf7ffdfc7ffe4ffffff5fff75ffffff46fff4c6fff4",
  "46ff446fff6fffffff47ff6646ff66deffcdc7ff44d7fff54eff456fff4c444f45ffffffdf57f7ffffff45",
  "44c5ffffff6e66f74ef44dcccffdc4c4f5f4f4456f6f6ffffffff57467f45c45cccfcde4444fc545654c64",
  "4566f45d666f667ff6f6ff7ff777e66f7666e6g12/66f67e6f6ff6e66ef6e66e666f6f6effffff6f666e6f",
  "6ee6eeefeff77ff7ef66666ef66766f66f555ff554f4f4ffffff45f46f447de4ffffffddddfdf6f6764456",
  "fce454f44cf4646f766effffff455466445c64ccdffdc454f5ffffff4c756566f46dc64f44d6f4d4d7ffd5",
  "c7f44fcfccecffffffcef565e6f444d755fdf644f5e6c444ef666effffffff4466cf4c44cfcfcdd755f5cf",
  "ccccce6445e6f44c666f6e54f6d4dddfdd55f75f4446c4ffffffff5775cefece5557f5c446f4444644g13/",
  "dcefe444e44eccfcdc44644d556546ff645ffffff55ff5dfff7dd55f75ffff57g13/5dff7d5ff55d55f5fd",
  "d5f5fd55f55dg12/77f77f55fd5dddffdfd5f55dd7f55d5df55d7ff55dcf5ff4f6f7f6d5f7d5f7effff445",
  "d6ffffffcc4774eefddcec45f5c445f6c44554efeffeffffffcf4576c44d54ffffffcceddec54d54cffd5f",
  "e6f55c4d6f445cf4d45d5f5d5de54f6d44c4ffffff5c4466cefcec5c44f4cd45f44cf4446f666effffff4d",
  "44664c4c44dccfcdee6666cdf444cceccf6ef66e6fcf4f5ffcdf5fd75f5ff55f4fc4cfffffff4ff46f4ff4",
  "4f4fc4ffcfc4ffffffff7ff77fffffff4fc46f4fcccfffcfffcfc64fdfc45f4fe44f6ff45fcfffcddfffdf",
  "dfdfdfffffffcedccdffffffdffdffcefccfeedcfdcedcfdcedccdeffeefffffffcfdcefcedccfcedfcdce",
  "dccdffffffcefccdeefccd4f4f745ff4f45ff7756fe46fff44e4ffffff4f6464cffcec4f44f4cfcffcffff",
  "ff6f76eeffffff4f44664f4c64cfcfefef4464ff44644f6465effceeffefeeg20/eeeeffffffefeeefeffe",
  "eeffffffefeefeffffffffeeeeffffffeffeeeefefeeffefeg13/efeeefeffeeg121/5d5f5555fdf5f57fd",
  "5d5fd5f55dddfffffff5d5d7557fd57ddddfdffffff555d557f7f7fffffff555f77f55f55dddfddd55d55d",
  "55d55dffddd77fd5d76ff7f54f4f6555757ffffff4444f6ffffff4c447646f4d6464ff6c445f6f4f4567f6",
  "67fffffff4d5476454c5fddffdfc44456c54457fc645766f45e64ff6fd4f4df55f75fcdfccf55f5dffffff",
  "f4cf4ffffffff44f5ffc4f4ffc4f44f6ff66fffffff5df56f44fc4fccffffc5f44fcdfdef4cf44f66f44f4",
  "54ff6dffefe555ff745eeff444ef6ffffff4c6ff657fff7444ff6d44ef6544ef66f6efeffffff555ff7464",
  "efffccfffc44ef6c56ef66ffeff66fefef44fcff4fcdf55ffdf65eccf4c4fcffffffffc4cef4efccf444cf",
  "fd55dfff55ddf6f6efffffffff54cefffffffeeefefc44ccfc54fcf5c6cefffffff5c4f645df4d45d57575",
  "de54f5c44c4ffffff7c44645ef44c5c44f4ddc4f45c44647f666effffff5d44675c6f55dedfcdfc5444fd4",
  "4545c6445g126/666ff7ffffffdddfdd45e44f464fd5ffffff4c447546f4456445f5c446f5ffffff6f66ff",
  "ffffff654477666ee7cfcfcdd54f45cd44455c654df6f44d544f4475f5d5ddffdf57e44f5444d4ffffff5c",
  "6f64defccc54ccffd444f454444c7f676effffff5d4476f44cf4fccffdd4444cf544f47f777f7ff4g11/ef",
  "effffffefeeefeeeeeeffffffeeeeeeeefefeeeeefeeeeefeeeeeeeefeefeffffffefffeeg12/eeeeeefff",
  "fffefefefeefeee4f4f4f54f4dfd557574fe44f44c4fcffffff4c4474f6f6664444fcf644f544c444ff666",
  "effffff454666444cc4ffffffc4c44fcf44444cf44d66f44ce44ff4f4fff4f57ff5f5effff55ff5ffffffe",
  "ccff4effffee44ff4e44ff4e44ff4ff7fffffffffe54ffee44ff4eccffde4cff4f55ff5ec6ff5efffff666",
  "f6e54ffdc7f5f5dcdefcf4f4fccffffffcccfed46ff4c444ffcc44ffc444f4c6f6f6efffffffd4f6e44ff4",
  "cffffffc44f4cffffff4c6fcd66ff4cg120/44ff64ffffff55577745e46fc54ce4ffffff4c457446f464dd",
  "ddfdc6f4f44644f46f666effffff454f66464c74eccfefc44c64edcf644c64f566fcfc"]

/-- Packed bitset 1 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask1 : Nat := sunMask% [
  "555f5555f5f55557555ff5ff5f55d5ffffff5d55f557f5555555f5d555f55f5555g12/55f577555d55dddf",
  "ddd55f55ff55f55d75f5fffddd46ff4456ffd5dfffddf7ff5f46ffc4ffffff5fff75ffffff46fff4c6fff4",
  "46ff446fff6fffffff47ff6646ff44ceffcdc7ff44d7fff54eff456fff4c444f45ffffff5f57f5ffffff44",
  "44c5ffffff6e66f746f445cccffdc444f5f4f4456f6f6ffffffff55467f45c45cccfcdc4444fc545454c64",
  "4566f45d666f6676f6f67f7f7767e66f6666e6g12/66f6766f6ff6e666f66666666f6f6effffff6f66666f",
  "6e66eeefeff777f7e766666ef66766f66f555f7554f4f4ffffff45f46f4455e4ffffffddddfdf6f6764454",
  "f4c454f44454646f766effffff455466445c64ccdffdc454f5ffffff4c756566f46dc64f44d6f4d4d7f755",
  "c7f44fcfccccffffffcef565c6f444d755f5f644f5c64444ef666effffffff4466cf4c44cfcfcdd755f5cf",
  "ccccce6445e6f44c666f6654f6d4dddfdd55f75f4446c4ffffffff5775cefecc5557f5c446f4444644g13/",
  "dcefe444e44cccfcdc44644c556544ff645ffffff55ff5dfff5dd55f75dfff55g13/5dff7d5ff55d55f5fd",
  "d5f5fd55f55dg12/77f77f55fd5dddffdfd5f55dd5f55d5df55d77f55dcf5ff4f6f7f6d5f755f7ef7ff445",
  "d4ffffffcc4574cefddcc445f5c445f4c44554efeffeffffffcf4576c44d54ffffffcccddcc54554cff55f",
  "e6f55c4c4f445cf4d45d5f554de54f4c44c4ffffff4c4464cefccc4c44f4cd45f44cf4446f666effffff4d",
  "44664c4c44cccfcdee6666cdf444cceccf6ef66e4fcf4f5ff4df5fd75f5ff55f4fc4cfffffff4ff46f4ff4",
  "4f4fc4ffcfc4ffffffff7ff77fffffff4fc46f4fcc4fffcfffcfc44fcfc45f4fe44f6ff45fcfdfcddfffdf",
  "dfdfddffffffcedccdffffffdffdffcefccdcedcfdcedcfdcedccdeffeefffffffcfdcefcedccdcedfcdce",
  "dccdffffffcefccdeefccd4f4f745ff4f45ff7754fe46fff44e4ffffff4f4464cffcec4f44f4cfcffcffff",
  "ff6f766effffff4f44664f4c64cfcfedcf4464ff44644f6465effcecffefeeg20/eeeeffffffefeeefeffe",
  "eeffffffefeefeffffffefeeeeffffffeffeeeefefeeffefeg13/efeeefeffeeg121/555f5555fdf5f55f5",
  "555fd5f555ddfffffff5d5d7557fd55ddddfdffffff555d557f7f7fffffff555f77f55f55dddfddd55d55d",
  "55d55dffddd77fd5d66ff7f54f4f6555757ffffff4444d6ffffff4c447646f456444ff6c445f6f4f4566f6",
  "67fffffff455476454c5fddffdfc44456c54457fc645766f45e44ff4f54f4df55f75fcdfccf55f5dffffff",
  "f4cf4ffffffff44f5ffc4f4ff44f44f6ff66fffffff45f56f44fc4fccffffc5f44fcdfdcf4cf44f66f44f4",
  "44ff65ffef6555ff745eeff444ef6ffffff4c4ff657fff7444ff6c44ef6444ef66f6efeffffff555ff7444",
  "efffccfffc44ef6c54ef64ffef766fefef44fcff4fcdf55ffdf45eccf444fcffffffffc4cef46fccf444cf",
  "fd55dfff55ddf6f6efffffffff54cefffffffeeefefc44ccfc54fcf4c6ccfffffff5c4f445cf4d45d57555",
  "de54f5c44c4ffffff5c44645ef4445c44f4dd44f45c44447f666effffff5d44675c4f55dcdfcddc5444fd4",
  "4545c6445g126/666ff7ffffffdddfdd45e44f444fd5ffffff4c447546f4454445f5c444f5ffffff6f66ff",
  "ffffff454477666e67cfcfcdc54f45c544454c6545f6f44d544f4455f5d5ddffdf55e44f5444d4ffffff5c",
  "4f64defccc5444ffd444f45444447f676effffff554476f44cf4dccffdd44444f544f47f777f7ff4g11/ef",
  "effffffefeeefeeeeeeffffffeeeeeeeefefeeeeefeeeeefeeeeeeeefeefeffffffefffeeg12/eeeeeefff",
  "fffefefefeefeee4f4f4f54f4df5557554fe44f4444f4ffffff4c4474f6f6664444f4f444f5444444ff666",
  "effffff454466444c44ffffffc4444fcf44444cf44566f44ce44ff4f4fff4f55ff5f5effff55ff5ffffffe",
  "c4ff4effff4e44ff4e44ff4e44ff4ff7fffffffffe54ff6e44ff4eccffde44ff4f55ff5ec6ff5efffff666",
  "f6e54ffdc5f5f5dcdefcf4f4fccffffffcccfed46ff4c444ffcc44ffc444f4c6f6f6efffffff54f6e44ff4",
  "cffffffc44f4cffffff4c6f4d66ff4cg120/44ff64ffffff55577545e46f4544e4ffffff4c457446f464dd",
  "ddfdc4f4f44444f46f666effffff454f66444c74cccfedc44464c54f644c64f566f4fc"]

/-- Packed bitset 2 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask2 : Nat := sunMask% [
  "fffff5ffffffffd7fdfffffffff7f7fffffffff7g10/d7f7fffff5ffdg32/dg15/7fffffffdg120/4g16/7",
  "fffffffff7f7ffffff7fffff7ff7ffcg10/7ffffff7feg12/dffffffffefefffffffffeffff7ffedffeffd",
  "ff6ffff6fffffefffff7ffffff7g17/7ff7feg11/6effffe6feffeffffff7feg33/eff7ff5ffffddffdg14",
  "/7ffff7g17/6dfdffffffff4dffdfe7ffffeffffffdfddg29/dg14/dffdg29/7fffff5fddfddfdfffff5ff",
  "dffffff7g20/dffffdg12/dffdfffff5fdg120/dffffdfffffddff7g26/dffdg44/dg14/7ffdffffffff5f",
  "ddg38/7g10/dfffdg23/dfdg36/5ffeffffedffffcdffffdg29/edfcffcdffffdcffffeefeffeg18/dfeff",
  "dg12/cfefffffffff6g13/d7ffffffff7ff7ffffffff7fffff7ff5ffcff5ffcg11/7ff7g10/cg23/e7ffcf",
  "e5fffff5g14/dfdg39/cffffdffffffeg41/cfffffeffdfffffff5g23/7ffffff7fffffdffffecffffcg17",
  "/eg35/6cfffffeffffeg38/eg15/eg37/eg147/7fffffdffdg26/7fffff5ffdg14/dfdfff7g11/5fdg27/d",
  "ffdff7g14/dg32/dffdffcfdfffcffffffffdg16/ddffffffffdg23/eg130/7fffffedffff7g11/7g12/df",
  "fff7dfffffdffff6ffffffeffffeg30/effff6efffffeffffefffffffffdg28/efffdfffffcfedffdg13/e",
  "g11/efffffffffeg11/efefffdffdffffffffdfffffdffdffdff7g29/5fffffdffdffffffffdg14/dg29/d",
  "ff7g142/dg36/5g17/7g10/cdg10/eg11/efffffeg14/6g21/7f7g29/efffffffff7g41/7fffff7g13/eff",
  "ffffffeg17/eg20/eeffffeg44/efffeffffeffffffdffdffdfd7ffffffff7ff7g17/7f6dfd5fcfffffdg1",
  "8/7g23/eff7f6cff5ff6ff5ffeg47/efffffefffffeg29/eg71/7g23/7g47/7g245/"]

/-- Packed bitset 3 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask3 : Nat := sunMask% [
  "fffff5g11/dg32/dff7fffff7g59/dg137/7g41/7ffffffffeg23/eg14/7g12/effff6g11/7g24/7ffffeg",
  "11/7ffffff6feffeffffff7feg33/efffffdg46/6dg10/7g11/effffffdfdg87/dfdffdfffff5ffdg27/dg",
  "28/dg125/dffffffdff7g26/dffdg44/dg26/7fddg49/dg27/dfdg39/effffeffffffdffffdg29/edfcffc",
  "dffffdcfffffefeffeg18/dfeg41/d7g20/7fffff7ff5ffdff5ffcg11/7ff7g34/e7fffff5fffff7g56/cf",
  "fffdffffffeg47/eg10/5g30/7fffffdffffecffffcg17/eg42/effffeg54/eg37/eg183/7fffff5ffdg14",
  "/dfdg17/dg30/dff7g47/dffdffcfdfffcg59/eg130/7ffffffdg29/dffff7dfffffdffff6g11/eg35/6ff",
  "ffffeffffeg38/efffdfffffffedg16/eg11/eg21/efeffffffdffffffffdg11/dg32/5fffffdffdg23/dg",
  "32/7g388/eg17/eg20/eeg53/effffeg12/dff7g29/7ffdff5g50/eff7fffff5ff6ff7ffeg47/efffffeff",
  "fffeg29/eg389/"]

/-- Packed bitset 4 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask4 : Nat := sunMask% [
  "fffff5g11/dg21/7g10/dff7fffff7g35/dg15/7fffffffdg120/5g35/7fffff7g16/7ffffff7g23/eg11/",
  "effff7ffffffefffff7ffff6fffffefffff7g24/7ff7feg11/7efffff6feffeffffff7g35/eff7g128/dg4",
  "0/ddffffdfffff5g30/dffffdg23/dg120/dffffdfffffddff7g26/dffdg44/dg26/7fddg49/dfffdg23/d",
  "fdg44/efffffcdffffdg29/edfcffcdffffdcfffffefeffeg18/dfeffdg24/7g13/d7g20/7ffffffffdffd",
  "ff7ffdg11/7g38/7fffff5fffff7g56/cffffdffffffeg47/eg179/eg185/7fffffdffdg26/7fffff5ffdg",
  "20/7g11/5fdg30/dg17/dg35/dffcfdfffcg59/eg130/7fffffedg29/dffff7dfffffdffff6ffffffeffff",
  "eg30/effff6g54/dg47/eg11/effffffffdffffffffdfffffdffdffdg32/dffffffffdg23/dg286/eg53/e",
  "fffffffff7g41/7fffff7g13/eg26/eg20/eg59/effffffdffdffdff7g29/7ffdff7g26/7g32/5ffeff7g5",
  "0/efffffefffffeg29/eg389/"]

/-- Packed bitset 5 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask5 : Nat := sunMask% [
  "fffff5g23/7g20/dff7fffff7ffdg56/dg137/7fffffffff7g17/7g13/7g21/dg10/eg14/7fffdfffffdff",
  "fffff6g11/7ffffff7g17/7ffffeg11/7effffe7ffffeffffff7g35/efffffdffffdg18/7ffff7g17/6dg1",
  "0/7g99/7ffffffffdfddfffffff5ffdffffff7g38/dffdfffffdfdg125/dfffffffff7g26/dg62/7g13/dd",
  "g49/dg66/5fffffffeg41/edfdffedffffddfffffeffffeg36/cg26/7ffffffff7ff7ffffffff7fffff7ff",
  "5ffcff5ffcg49/e7fffff7fffff5g56/cffffdffffffeg47/eg10/5g23/7ffffff7fffffdfffffdg59/dg6",
  "5/eg221/7fffff5ffdg14/dfdg45/dffdff7g47/dffdffdfffffcg59/eg130/7g11/7g11/7g12/dffff7df",
  "ffffdffff6ffffffeffffeg30/effff6eg53/dfffffcffdffdg47/efefffdffdffffffffdg44/5fffffdff",
  "dg23/dg29/dff7g209/dg10/eg11/eg20/7g63/7g41/7fffff7g22/eg38/eeffffeg53/eg15/7g11/7g17/",
  "7ffdff5g50/eff7ffcff5ffeff5g50/efffffefffffeg29/eg95/7g47/7g245/"]

/-- Packed bitset 6 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask6 : Nat := sunMask% [
  "fffff5ffffffffdffdfffffffff7f7fffffffff7g10/d7f7fffff7g35/dg15/7fffffffdg137/7g24/7g16",
  "/7ffffff7g23/eg11/effff7ffffffeg10/6g11/7ffffff7g17/7ff7feg11/6ffffff6feffeffffff7g35/",
  "eff7g169/ddfdffdfffff5g30/dffffdg23/dg120/dffffdffffffdff7g26/dg47/dg14/7g11/7fddg49/d",
  "fffdg23/dg46/effffffdffffdg29/edfdffcdffffdffffffefeffeg18/dfeffdg14/eg23/d7ffffffff7f",
  "f7ffffffff7fffff7ff5ffdff5ffdg11/7ff7g34/e7fffff5fffff7g14/dfdg39/dffffdffffffeg47/eg1",
  "79/eg221/7fffff5g23/7g44/dff7g50/dffcfffffcg59/eg130/7ffffffdffff7g11/7g12/dffff7dffff",
  "fdffff6ffffffeffffeg30/effff6g54/dfffffcffdffdg35/eg20/dg373/6g53/efffffffff7g41/7ffff",
  "f7g61/eg59/eg12/dfd7g11/7g17/7f6dff5fdfffffdg18/7g26/7fffff5ff6ff7g50/efffffeg35/eg389",
  "/"]

/-- Packed bitset 7 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask7 : Nat := sunMask% [
  "ffff55fffdffffdff5g23/7ffffffffd5f7fffff7g23/7ffffffffdffdg15/5ffffffddg120/5fff55g30/",
  "7ffff74fffdffffffdfffff5ffffdf6fff7g12/7ffffffcfffddffffffefff77ffffffefff5d7fff76ffff",
  "fefffff7g24/6ff7feffffffeffff6efffff6feffeffffff6g27/77fff77feff77g125/dedfffdfdg29/ef",
  "ffdcdffffdfffffdefefffefeffeg18/cfefddffffffeffffeffffdffffffcfffffedffffcdfdffdg24/cf",
  "fffedff7f5ffffffdfc7g16/cffeffffffefcg27/5ffffdfffffd5ff7g26/dffdfffff5fdffffff5ff7g14",
  "/7g11/dg23/7ff7fddg39/7fffffffffdfffdfffffdfdg15/dfdg39/7fff76dfffde5g29/effffedfcdfed",
  "ffff74fffdfefeffeffffffcfcffeffffffdfefdg15/eddf7ff77f7fff5fdffddfffd7g20/7fff7f5ff5df",
  "dfd5ffdg11/7fff7fffffffffcg11/cg12/77ffff5dffff75fffffddffffffdfdg36/dfdcffffdffffffeg",
  "11/eg11/cfdfddg18/eg130/eg36/eg11/effffeg18/effffeg156/5fff5fdffdg26/7fff7f5fffdg13/df",
  "dfdf7fff7g35/7ffffdff7fff5g10/dg28/effffffddfcfdg13/dfffeg11/dg13/dfffffffefefffffffff",
  "efffdfffffffdfffffdg35/dfffffcfffffefffdg13/dg23/efffffffffdfefffdfdffff6fffffedg28/6f",
  "ffff7cfffffdffff6ffffffeffffeg11/7g18/effff6g16/dffffddfdg29/cfffdfcffdffdg35/eg11/eff",
  "ffffffdffffffffdfffffdffddfdfdg27/dffddffffdffdfffffffcg15/dg11/dfdfdfffffffffefffffff",
  "dg251/54g32/effefffffffffdfffffff4ffd7dffff77fffffffffcff6ffffffffcg18/77ffff7g13/eg26",
  "/efffeffffeffffffeffffeeg49/effffffffe5fff5fdffddfdff7g23/777fff7f6dff5fdfffffdfffffff",
  "ff77fffffff6ffff6g22/7efff55f6ff75cg42/efffffefcfffefffffefdg15/efcfffffffffefcg387/"]

/-- Packed bitset 8 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask8 : Nat := sunMask% [
  "fffff5fffdffffdff5g32/dff7fffff7g35/dg15/dfffffffdg120/5fff55g30/7fffffeg10/dfffff5fff",
  "fff6fff7g19/cffffdffffffeffff7g10/dd7fff76fffffefffff7g27/7feg11/eefffff6feffeg42/eff7",
  "7g125/dfdfffdg35/dddffffdfffffdg35/dg16/dffffffdfffffeffffffdfdffdg35/5ffffffffcg17/cg",
  "39/dffffdfffffddff7g26/dffdfffff7fdfffffffff7g26/dg26/7fddg39/7fffffffffdfffdg23/dfdg3",
  "9/7fff7effffdedg29/effffedfcffedfffff4fffdfefeffeg18/dfeg17/efdfffffff7fff5fffffffffd7",
  "g20/7fff7ffffddfffd7ffdg11/7fff7fffffffffeg24/77ffff5dffff75g55/eg11/eg11/eg35/eg130/e",
  "g36/eg11/effffeg18/eg161/7fff5fdffdg26/7fff7f5fffdg19/7fff7g35/7ffffdffffff5g10/dg35/d",
  "dfcfdg13/dg15/dg33/efffdg65/dg47/dfffffdffffff7fffffedg34/7dfffffdffff6ffffffeffffeg30",
  "/effffeg16/dfffffdg31/cfffdfffffffdg35/eg11/effffffffdffffffffdfffffdffdffdfdg27/dffdf",
  "fffffffdfffffffdg15/dg11/dg273/5cg32/eg20/cffdfdffff77fffffffffdg11/eg18/77g18/eg26/eg",
  "20/eg50/effffffffeffffffdffddfdff7g23/7fffff7ffdff7g26/6g32/5ffeff7dg49/efffffefffffeg",
  "17/eg11/eg389/"]

/-- Packed bitset 9 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask9 : Nat := sunMask% [
  "fffff5fffdffffdff5g32/dff7fffff7g35/dg15/dg128/7ffff7g30/7fffffcg10/dfffff5ffffff6g23/",
  "dffffdffffffeffff7g12/7ffff7g11/7g48/7g40/7fffffffff7g127/edg35/effffcdffffdfffffdg11/",
  "eg23/dffffffeg22/eg36/cffffedffff5g26/cg39/7ffffdfffffddff7g29/dfffff7g38/dg26/7ffdg49",
  "/dg69/7fffffdfffffdg29/efffffdfffffdg11/eg23/dg29/7fffffdffdg26/7fffffdffdffffdfffdg11",
  "/7g13/eg30/dg86/eg35/eg130/eg234/5fffffdffdg26/7fffff5g23/7g44/dg17/dg35/dffcfdg63/eg1",
  "1/dfffffdg65/dg46/7fffffedg34/7eg10/6ffffffeffffeg30/eg65/efffffdg56/dffffffffdfffffdf",
  "fdffdfdg27/dffdffffffffdg23/dg11/dg13/eg260/dg32/eg20/5g20/cg50/eg26/eg20/eg50/effffff",
  "fffdfffffdffdffdg35/dg29/eg32/dffeg47/efffffefffffeg23/eg401/"]

/-- Packed bitset 10 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask10 : Nat := sunMask% [
  "fffff5ffffffffdffdg33/7f7fffff7g35/dg15/5fffffffdg120/5ffffdg30/7fffff6g23/7g23/cffffd",
  "ffffffeffff7ffffffeg22/7g24/6ff7g13/6ffffff6feffeffffff7g32/7ffeff7g247/effffffdfdffdg",
  "33/7f7g26/cg39/5ffffdffffffdff7g26/dffdfffff7g26/7g11/dg23/7ff7fddg119/7g11/dg29/effff",
  "fffefffdg11/efeg21/dfeg17/efffffffff7g14/7g20/7fffff7ff5fffff7ffdg11/7g13/eg24/7fffff5",
  "fffff7fffffffdffffffdg41/dffffdffffffeg47/eg130/eg36/eg11/effffeg180/7g35/7fffff5g23/7",
  "g44/dff7g43/effffffdffeg19/eg11/dg33/eg125/dffff7ffffffdg34/7ffffffdffff6ffffffeffffeg",
  "30/effff6g54/cg11/dg35/eg20/dg373/4g32/eg20/4g20/cg11/eg18/7fffff7g40/efffeg16/eg50/ef",
  "fffffffeg12/dff7g23/7fffff7f7fff7fffffffdg18/7g32/5ff6ff7g50/efffffeg35/eg389/"]

/-- Packed bitset 11 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask11 : Nat := sunMask% [
  "fffff5ffffffffdff5g23/7g11/7fffff7g23/7ffffffffdffdg15/5g128/5ffff5g30/7ffff7cg23/6g16",
  "/7ffffffcffffdffffffeffff7g29/7g48/7g44/7fffff7g247/edffffdg30/cg10/7g26/cffeg36/7ffff",
  "dfffffd5ff7g29/dfffff7g38/dg23/7ff7ffdg119/7fffffdfffff5g29/eg11/dg11/eg23/dg23/7fffff",
  "7fffffdffdg26/7fffffdffdffffffffdg11/7g13/eg11/cg18/dg13/dg53/dg18/eg35/eg130/eg36/eg3",
  "5/effffeg156/7fffffdffdg26/7fffff5g23/7g44/dff7g14/dg35/dffeg19/eg11/dg21/efefffffffff",
  "eg11/dfffffdg41/cg23/dg23/eg11/eg10/7fffffedg28/6fffff7g11/6ffffffeffffeg11/7g18/eg26/",
  "dffdg29/cg11/dg35/eg20/dg14/dffdffdfdg27/dffdffffffffdg35/dfdg11/eg260/4g32/effeg17/4g",
  "20/cff6ffffffffcg18/7g19/eg26/efffeg11/effffeg50/efffffffffdfffffdffdffdg46/dg18/effff",
  "eg27/dffeg47/efffffefefffeg23/efcfffffffffefdg387/"]

/-- Packed bitset 12 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask12 : Nat := sunMask% [
  "fffff5g18/7ff7ffffffff5fd7ff5ffff5fff7f7dfdff5dfdg15/5ffff7ffffffdffffdfffff5ffdfff5ff",
  "7f5fffffdfffffeg18/eg41/6g11/7ffffeg12/eg11/7g10/eg17/7ffffff6ff7g14/4fffffeffffffffcf",
  "7ffffff7g14/cf7ffffffcfefffeff4ffdfc5f76feff7effcg16/7ff7ffffff7f7g15/6g11/effff6fffff",
  "f6ffffeffffff7ffffeg17/7ffffff6ffff76fffffdffff5g18/7g11/dffdfffffff7g11/7g39/6f5fffff",
  "f7ff7f5g23/7fffffffffdffffffffdff5fffffffdff77ffffddf5ffdffffff7g20/dffffdffffffdfddff",
  "df77f5fffdfdg24/df5g11/57g10/77ffff5ffddg20/efeg12/eff6g20/dffffdfffffffff7g26/dffffff",
  "ff7ffdffdg20/7g20/dfddff5ffffffff7ffffddg35/df57g10/7fffcf5fffdfddg17/dg20/ef7fffcffff",
  "feff5fffffffeg18/efdcg14/effffffffefedffdfddffdffeffefeffffffdffffeffffffdfeffdg12/cfe",
  "effeffefeg15/7ffffffff5fd5ffffffff5fffff6fffffeff6ffcfecg20/dg20/6ffffc5ff6fe6fffff4g2",
  "6/dfdcg26/dfddfdffffffeffeg26/effcfdg12/effffdfffffdg11/7g18/5fffffdg23/7g16/7ffffffdg",
  "10/7ffffff5ffff5g11/eg36/eg40/eg161/5g11/7g18/7f7fff5g17/dfdfff7g16/7ffffffdffffdfffff",
  "fff5df7dffffd7ffdfdg24/df5cg14/cg11/cfcdg32/dffffffffeffcfffffff6efffffcg122/dffff7g11",
  "/7ffffffeffeg14/dffff7fffff6dffef6dfffffeffefeffffffdg17/effef7cffef6effeg26/efffff4g1",
  "4/cffcg11/dffdfffffdg26/efffffeffcffefffff5g11/dffff7g18/dffcg11/cffdffffffffef6dffcf6",
  "fffdg14/dg20/6f7ffffffdff6f7g146/efffff5g15/dffffffff7ffff5g12/6ffffffff7ffeffffffffcf",
  "efffffffffcf4fffdfeffffff4fffffff7g14/efffff76g28/eef7fffffffff7g11/ef7ffffffffeg11/77",
  "ffff77fffff6g20/efffffeffeg11/effefffffeffefeffeefeffffffeffffeg11/eg33/efeg14/77f7fff",
  "fff4fd4ffffffffdff4fffffff7eff6feffdffdg18/5ffff6g15/4ffcf54ff4ff6ff6ff4fefffff6g11/7g",
  "30/effffeeffff6g23/effffffeg10/7fffff7effff7eg10/effffffff7fffffefffeg41/7g16/eg24/6f6",
  "fff6ffffeg240/"]

/-- Packed bitset 13 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask13 : Nat := sunMask% [
  "g24/7ff7ffffffff7ff7g11/7f7fffff5ffdg15/7g22/5g11/7fffffdg24/eg41/6g29/eg50/7g64/effff",
  "ff4g17/cg19/7ffffff7g17/7g11/effff7ffffff7g11/7g22/7ffffffeffff7efffffdffffdg18/7g22/7",
  "g11/7g39/ef5g35/7fffffffffdg11/7g19/5ffdg45/dffff7fffdfdg59/dg21/eg14/effeg25/dfffffff",
  "ff7g89/7g13/ddg61/ddg191/7ffffffff5fd5ffffffff7fffff7fffffeff6ffeg44/6ffffe7ffeff6ffff",
  "f4g26/dfdcg38/effeg26/effcfdg17/dfffffdg30/7fffffdg58/7ffffffdffffdg288/5g19/dg45/dfff",
  "ff7g29/dfdcg14/dg11/eg44/eg17/dg149/eg31/7fffffffffeg31/7effef7effeg26/efffffdg17/dg53",
  "/effcffffffffdg11/dg23/dffcg23/eg11/dg35/6ffffffffdff7g148/efffffdg24/7g17/eg11/eg10/e",
  "g11/eg153/efffffeffeg11/eg77/eg17/7ffffffffcfd6g19/7fff6fffffffdg39/5ffeff7ffcff6ffeff",
  "4g50/efffffeg89/eg41/7g41/efffff7g245/"]

/-- Packed bitset 14 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask14 : Nat := sunMask% [
  "fffff5g18/7ff7ffffffff7ff7g11/7f7dffff5dg17/7g11/dffffdfffff5ffffffdg10/dfffffeg60/6g2",
  "9/eg22/eg27/7g14/4fffffeg17/7g23/efffffeff5fffff7ffffffffeffdg19/7ffffff7g17/6g11/efff",
  "f6g11/effffff7g22/7g12/efffffdffff7g18/7g22/7g11/7g41/dg162/dfdg24/7g44/eff7g20/dffffd",
  "fffffffff7g26/dffffffff7g53/7g13/ddg53/dfffffdfdg83/dg15/eg11/dfffffdfffffeg23/dg17/df",
  "eg24/7ffffffff5fd5ffffffff7fffff6fffffeff7ffcg44/7ffffe7ffffe7fffff5g26/dfddg26/dffffd",
  "ffffffeg29/effdfdg12/effffdg162/eg233/7fffff5g17/dfdfff7g41/dfffff7g29/dfddg14/eg11/cg",
  "35/dg26/dg127/7g11/7g24/dffff7ffffffdffff6dfffffeffffeg29/7effff6g36/dg17/cg11/dg35/ef",
  "ffffeffdffffffffdg376/7g21/7g41/7g22/eg12/7fffff7fffff7g61/eg59/eg15/7g10/d5g11/7fffff",
  "ff7fff7fffffffdg18/7g20/5fffff7ffdff7ff6ff5feg48/efffffeg35/eg389/"]

/-- Packed bitset 15 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask15 : Nat := sunMask% [
  "g24/7g11/7fffff5ffff5fffff7fffff5g18/7g22/dg42/eg41/6g11/7g17/eg11/7g35/6ff7g14/5fffff",
  "eg17/7g14/effffffffefffffeff4ffffdfff6fffffeffeg19/7g24/7g11/eg23/7g29/6fffffefffffdg9",
  "8/eg47/dg74/dfddffdff7g89/eg14/effeg25/dg45/7g47/dfdfff5g76/ddg44/dg146/7g11/5ffffffff",
  "7fffff7fffffeff6ffeg44/6ffffc5ff6fe6fffff6g26/dffeg38/effeg26/effefdg23/dg11/7g24/dg65",
  "/5g256/dg11/7g24/5g64/7ffffff7g47/dg256/7fffffffffeg26/efffffcffff7effeg32/dg17/dg20/d",
  "g35/dffffffffdg11/dg23/dffcg11/effdffffffffef7fffff7fffdg35/6ffffffffdffeg148/eg30/7ff",
  "ff5g12/effffffff7ffeffffffffefefffffffffcfcg153/efffffeffeg11/eg16/efffffffffeg50/eg16",
  "/77ffffffffcff4g19/7fff6ffffdffdg39/5ffcfd5ffcff6ffeff6g50/eg59/efffffeg365/"]

/-- Packed bitset 16 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask16 : Nat := sunMask% [
  "g24/7g11/5fffff5ffff5fffff7fffff5dg29/dffffdfffff5ffffff5g77/6g11/7g17/eg11/7g38/7g14/",
  "4fffffeffffffffeffffffff7g14/effffffffcfffffeff4fffffdff7fffffeffeg19/7g24/7g11/effff7",
  "g18/7g22/7ffffff7fffffefffffdg23/7g11/dffdfffffff7g11/7g39/efdffffff7g155/df7g24/7ffff",
  "7fffdg20/eg14/eff6g25/dg45/7g47/dfdfff5g14/dg35/dg17/efffffdfdg203/d5ffffffff5fffff6ff",
  "fffeff6ffefeeg41/6ffffc5ff7feffffff6g26/dfddg38/effeg26/effcfdg180/eg202/dg11/7g44/dg3",
  "2/dg11/7g36/dfddg14/eg47/dffffffffeffcg14/eg122/dg16/7g24/dffff7fffffffffef7dfffffeffe",
  "g31/7cffff7g36/5g14/cffcg20/dg35/cffffffff5g271/efffff5g29/5g12/6ffffffff7ffeffffffffc",
  "feg186/effeg13/eeg59/eg16/77f7ffffffdfd5g19/7fff7ffffdffdg39/5ffffd4ffdfffffeff6g19/7g",
  "30/efffffeffff7g41/7fffff7ffffffeg365/"]

/-- Packed bitset 17 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask17 : Nat := sunMask% [
  "5ffff5fffffff7fff7dffdff7ff7f7ffffff5ff7f757fff5f7f7f7dffdf5g18/7ff7f75fffffddfffdffff",
  "f5ffffff5ffffffffdfd7efff6g23/7g11/7g17/7ffffff6g11/6ffff67eg10/effff6fffff77effffefff",
  "fe56g13/7g26/4efffffefffff6fdffffffff6g14/7fff6ffffcfffffeff5fffff5ff5effffeefdg16/7ff",
  "7ffffff7777f7g12/66ffffff7ff6e66ff6ffffffefeffeffffff6ff7fe6f6g14/7ffffff7effffe6f7fff",
  "ffff7g13/dfdff55fdf7ffffffdffffdf7fff7e6f7ffe6fff6g24/44fffffcfffdcffffdffffff5cffffee",
  "fdfdg121/66ffeg12/dfffffd557f5g12/cefffff777f7g29/eeccfffffffffcff7g20/55fffdfffffff7f",
  "ffffffdg14/5ffffd5ffffdf7f7fff7g22/7ff7ff55fffffdffffdffdfddff5ffffffff7ff5fddffff4fff",
  "ffff7g22/df4ffcfffffffe7ff7f4cff6ffffffefeffeg11/7e66fffffffffcffffedfdfffffffffe6ffff",
  "7f6g11/7fffffffff7d5fffffffff5effffeefffffeffffdfcfffffffff6fefffffffff6fffff4d4fffdcc",
  "fffefffffcfffffdcefff7fffff7g17/dfffff5fd5ffffffff5ff7ff5ffffffff7ffdfcdffffffff7ff7g1",
  "4/7feg12/7ffdfc5ff7feffffff5ffdffffdg18/dfddfdffffffdfffffcg11/dfddfdffffffeg11/efffff",
  "ffdfffffffffeffdfdffffffdeffffeefffdg125/eg36/eg11/effffeg11/effffffeffffeeg155/7d5g11",
  "/7ffffdfdg14/5f5fff5g23/7g18/d5fffddg12/ddffdffffffffdg26/dffdffffffffdfcfffffffffefff",
  "ffffcdg10/efffffffffefffffcfcfffdg11/cfcdg11/dg122/d5fff6fffffff7fff7ddffffd5fff7fffff",
  "fdefff6d7fff7f6fff6d4fff6ffffffeffffeg11/7f6fffffcffffdffff7cffff6fffffff7fffff4g11/7f",
  "ffffffdff5dg16/4eg10/d5fdg32/eeffffcffdffffffff5cg250/7f6ff7g12/ddfdff575ffdffffff5e4f",
  "f756fff5e677f7f44ff5ffffff7fe7ffffffffeg11/cfcffddffff5ffffff5c6ffff6f5fff74ff4g15/dff",
  "ff55f5fffffffeeffeg13/64df4ffffffffe7fefffffffff7f6f6cffffecffdfffffdffc5f6ff7ffffff5g",
  "39/eeffeeeffffeffffefeeffeg18/effffeg12/effffeg13/efffe5f4g10/777ffdffdfff5d5fdg13/6ff",
  "f7f7f7fffeddfdg18/6ff7f6644fffffffffcff5ffffc5ff5cffff6ff5fefccffefffffff7fff7fdffffff",
  "dff7g12/efffffeffffeeccffeg18/effffee4cfffecdfffeffff6fffff7ffffffeg245/55fffdfffffff7",
  "fff7ddfffffdfffdffffffdffff5f7fff5ffffffc7fffcffffff6ffffeffffffeffff667ffffefffffdfff",
  "ffeffff65dfffff7fffc"]

/-- Packed bitset 18 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask18 : Nat := sunMask% [
  "fffff5g18/7ff7ffffffff7ff7g11/7f7dffff5g18/7ffff7ffffffdffffdfffff5g17/dg120/dg41/4g23",
  "/7g23/cffffffffdg14/effdg19/7ffffff7g17/6g11/effff6ffffffeffffeffffff7g22/7g12/eff7g24",
  "7/eg18/dfd7g14/cffffffff7g31/eg15/7g20/dffffdg36/dffffffff7g26/7g20/dfdfff7ffffffff7ff",
  "5fddg161/eg11/dg11/eg23/dfcg17/eg33/5fd5ffffffff7fffff7ffffffff7ffdg11/7ff7g29/7fffff7",
  "g11/5g26/dffdg26/dffffdffffffeg47/eg130/eg36/eg11/effffeg23/eg192/7fffff5g23/7g77/dffd",
  "g74/eg14/dg122/dffff7g11/7ffffffdg17/dffff7ffffffdffff6ffffffeffffeg11/7g17/7effff6g36",
  "/dg17/cg11/dg35/effffffffdg385/4g20/d5g31/4fffffffff7g13/6ffffffffcffffffffdg15/5g44/e",
  "g16/eg59/eg15/7g10/d5g19/7fff7fffffffdg18/7ffff6g15/5fffff7ffffffff6ff5feg48/efffffeg3",
  "5/eg389/"]

/-- Packed bitset 19 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask19 : Nat := sunMask% [
  "5ffff5g11/7ffffff7ff7f7ffffff5ffff7g11/7dffff5g30/dffffdfffffdg138/5g41/4g14/dffffffff",
  "6g23/cffffffffdg14/eg370/eg18/dff7f5g12/cffffffff7f7g71/dg30/5fffff5ffffffff7g47/dfdff",
  "f7ffffffff7ff7ffdg113/efffff7g23/7g11/5fffffeg11/dg11/eg23/dfdg21/7fffff7g23/5fddfffff",
  "fff5fffffdg11/dffdffffffff7g58/dg18/dffdfdffffffdfffffcg14/dfdg54/eg130/eg36/eg16/eg18",
  "0/7fdg33/5fdfff5g23/7g77/dffdg20/effffffffdg44/eg137/dffff6g18/dffff7ffffffdffff6fffff",
  "7ffffffdffff6ffffffeffffeg30/effff7g36/dg17/cg11/dffdg32/effffffffdg385/4g20/d5f5g11/e",
  "g15/df4g32/dffffffffdg59/eeg16/eg41/eg18/dfdg23/ddfdg27/dfdg39/dg14/efffffffdffeg11/7g",
  "11/7g12/efffffeffffeg36/efdffffffffeg275/7g11/dffffffdffff5fffffdffffffdffffdffffff7g4",
  "0/7g12/"]

/-- Packed bitset 20 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask20 : Nat := sunMask% [
  "fffff7g18/7ff7ffffffff5ff7ff5ffff5fff7f7dffdf5g30/ddfffdfffff5ffffff5g12/efff6g60/6g11",
  "/7g17/effff6fffff77fffffeffffef6g40/4ffffffefffff7fdffffffff7g14/7ffffffffcfffffeff5ff",
  "fff5ff7effffeeg129/7g18/77g10/dffffdfffff7f7fffff6g35/dffffdffffdffffff5cg131/6fffeg18",
  "/d5g16/cffffff7f7g31/eg15/7g25/dg35/d5ffffff7f7fff7g22/7ff7fffffffffdffffdffdfddff5g50",
  "/dfdg16/4dg45/dfdg161/d5ffffffff5fffff7ffffffff7ffdfcdg41/7ffffc5ff7feffffff7g26/dfddg",
  "28/ddfdffffffeg29/effdfdffffffdfffffeeg129/eg36/eg40/eg175/dg71/dg52/dffdg62/dg11/cg13",
  "7/d5fff6g11/7fdg21/edffff7f6ffffd4fff6ffffffeffffeg11/7g17/7cffff6g13/eg22/5g17/4g11/d",
  "ffdg32/eeffffcffdffffffff5g376/dg50/cdfdg32/cffffffffdffcdg51/efffeefffffeffffefeeffeg",
  "23/eg35/eg15/7fffffffff7d5g19/7f7f7fffedffdg23/eg15/dffffd5ff5dffffeff7fefffffeg11/7ff",
  "ffffffdg21/effffefecffeg23/effffffeefffffffff6fffff7ffffffeg270/dg10/dffffdfffff5g18/6",
  "ffffeg11/6ffffffefffffdfffffeffff65dg10/"]

/-- Packed bitset 21 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask21 : Nat := sunMask% [
  "fffff7g11/7ffffff7ff7ffffffff5ff7ffdffff5fffff7dffff5g24/5fffffdffffdfffff5ffffff5g12/",
  "efff6g35/7g24/7g17/7g16/6ffffff7fffffefffffd6g40/4g12/6fdffffffff7g23/cffffffffdffffff",
  "ff5effffeeg129/7g18/55fdg13/dfffff7e7fffff6g28/4ffffffcfffffffffdffffff7cfffffeg125/ef",
  "ffeg18/d5g16/dffffff7f7g47/7g25/dfffffff7g22/7ffffd5ffffdf7f7fff7g28/5g14/dfdfff7g11/7",
  "g15/7g22/dfdffcg11/7fdfff7g41/eg13/7g148/5fd5ffffffff5ff7ff5g11/dffdffffffff7ff7g14/7g",
  "20/7ff7ffffffff7ffdffffdg18/dffdg14/cg14/dfdg39/dfdffffffdeg135/eg36/eg16/eg182/dg35/d",
  "g105/dffdg56/efffffdg11/eg137/d5fff6fffffff7fff7ffffffd5g11/efff6fffff7f7fff6d4fff6fff",
  "fffeffffeg19/cg15/7g13/cg19/dff7g17/4g11/ddfdg32/eefffffffdffffffff5cg255/7g18/5fdffff",
  "fffffdffff77ffff7effff7fffff5ffffff7ff7g31/5g15/7ffffdffeg15/dffffddfffffffffefffeg13/",
  "efdfcg11/eg20/dffdfffffdg55/efffeefffffeffffefefffeg41/eg13/effffdfdg12/7g10/d5g19/7ff",
  "f7fffefdfdg24/6g14/dfffff7ff5cffffeff7fffddffeg11/7ffffffffdg15/eg10/efefffeg24/efffff",
  "ecfffffffff6g258/d5fffdg19/dg10/dffff5fffffdg18/7g17/7g22/75dg10/"]

/-- Packed bitset 22 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask22 : Nat := sunMask% [
  "1393f1fbbbff57d7f5dffffd1bd3f11bf3f1539bf1939bf1d7dff713fbf1ffffff7f93ff1393f1ffffff13",
  "93f3139ff1fffbf9139bf51b93f19b9bg122/12f9f0ffffff13f9f9dff9f902f8f11ff9f102faf20af8f08",
  "3f8f012f8ffffffff2ff8f246fcf4fffffff2f9fa02f9f0fff8ff0ff8f142f8f002fdff32a2f2999bf91fd",
  "1f1fefffe009ff180f8f0ffffff4f88f0ffffffaafcf8ffffff2f80f08c8af8ffffff4fc5f60091f0fff8f",
  "f11b1f12080f080a1ff54c4f4ffffff57d5f5ddfdfd55d5f5c4f4f444c6fdf6cef4c5c4fc44fcf6ffffff6",
  "fc4f444c4f5ffffff44c4f6c4c5fffffcfc5fd5f744c4f4c4cdfff080f09999f9f191f59cf8f80091f104f",
  "0f00882f50a88f08190f100f8f0ffffff6f80f00080f0ffffff4184f2f485f1fff9f9888cf92090f00f85f",
  "f98acf8999df9ffffffdcfcfc00d4f111f5f14f86f0028cf08184f1f0fcf0ffffff3fdff10086f0g12/ac8",
  "df8fffcf8f0f4f5g12/74c4fc8f9df81195fbbffefa44d4fda1f5f80c86f8028cf88584fc00fcfag12/008",
  "4f8ffffff0496fa4fc5fcfffcf81195f90f85f81095ff56d6f5cccefd55d7f5fcfefdffffff44f6f466e6f",
  "657dff5c5c6f4f4fef4ffffff6fc6f444c6f4ffffff44c6f644c7f4fffefe55dfffffffff45e7ff1880f08",
  "888fc1991f199f9fb2bf2f309f0f0f8caff0aa8f0a988f888fffcffffff2f88f00f90f0ffffff0884f2c88",
  "9f8fffafa08a1f14cc4f41bb1ff11c8f29888faf199f7dcfcff1098f390faf254eef61288f29399f354fcf",
  "effffff3f99f2f088f2ffffff1098ff108ff2fff8fa1199f338a8f25fcdff1084ff888cfafffffffcfcfc8",
  "89cf911f7f90086fa038cf8f584f8f0fcf8ffffff3f95f9f0a4f8g12/63e7feffffff22a6ff0084f844c5f",
  "f11f1f19f99f951b1f199f9fd7191f111f1f151b3f1ffffffff91f111fff1ffffff3f91f133b3f3ffffff5",
  "1f1f313f1f1ffffff1191f11191f91199ff98fbfa88f9f811f9f998f8fc00f0ff00fff844f6fc02f9ff81f",
  "0f800f8f8ffffff3ff1f902f0f8ffffff04f1fb24f1f8ffffff04f0f900f0f820f5fff080f0ffffffffb5f",
  "1f8faf8f090f9f1f1f1f4f6f4f288f0f988f8f1f8f2ffffffff8ff0f080f0fffffff6e6f6f281f8fff8f8f",
  "080f1f080f0f2a3ff1080ff98a8ffffffff98ffff7092ff1ff2ff1086ff128fff91c0ff30g10/3f80ff10c",
  "0ffffffff1080ff76e7fffff8ff108fff1088ff10a1ff91f0f68988fcfffffffdfcfc09f0f101f2f00982f",
  "0f388f09191f101f8f1ffffff6f81f12980f0ffffff2180f31181f0fffafa0980f141f0f0cdcffff1c8f08",
  "888fa9999fbf8f8f80090ff00f0f00486f0ffffffb591f100f8f0ffffff2fa3ff67eef6ffffff0080f2fff",
  "ffffffcfc0086f10080f000f1ff1088f28f88fe9d9dfbdcfcfe40d8f300fff2008ef233bbf3a188f200f8f",
  "2ffffff2f88f2008cf2ffffff1088f60889f6fffffe00a8f73098f21089ff54f4f7f8f8f991f1f398f8f94",
  "0f0f55ff5f504f2f502faf1ffffff10f8f1ffffff2ff0f100f0f1ffffff20f1f364f7f5fff8f940f0f100f",
  "0f1f0f1fff9c0f08888f81d91f1dcfcfc4cd4f5faf0f04cf6ff0a88f99991f108fff0ffffff2f90f00af0f",
  "0ffffff088ff34cd5f4fff8f88888f91890f08889fff0ffff89fffc11fff199fff980fff524fff001ffff8",
  "bfff8a5fff000fff0ffffffaffff815fff1ffffff01fff200fff4fffff8f0fff100fff010ffff3fe2f2ffa",
  "afaffffffbffffa2fbff32ff2f22ff6f23feaf2afa2f23ffaf7ffffff2fa2fa2fa2f2ffffff2fa2ff2fa3f",
  "2fffafeeffeff2fa2f26fa3ff1084f0989cf81995f19dfdf9ff94f510f4f25086f0ffffff918cf054fcf4f",
  "fffffbffcf810f4f0g12/3f85f0fffcf8988df91195f1ffffff9dacf8a88af89999f998f8ff8898f989f8f",
  "88c8af8ceccfccdccfc88f8f8g12/8898f8ffffff9999fbfffffffffcf89999f98f89f888d9ff5fc4f68f8",
  "9f89f95f19ff8f80f90f1g12/0f88f28f81f08ffcf8ffffffff80ff0f90f0ffffff2f85f22fa3fffff8faf",
  "f80fd4ff0f08f8dff9888f88898f8599ff1f9f9f90fd0f100f0f0ffffff02f8f8a180f0c8fff8ffffff2f8",
  "1f02080f0ffffffa6a2ff0081f0fff8fa1191f91591f10081g122/54c4f4aaaffa1591f19cf8f80190f180",
  "f1f662a3fa22eaf29180ff00f8f0g12/00e0f8fffffff084f200a1f2fff8f81191f58888f81191ff11f3f1",
  "ffffff1191f199f9f9999df991f3f11393f19b9ffd9391f1f1f9f5ffffff3f91f119f7f5ffffff33b7f333",
  "b3f3fffffd3991f111b1f11191ff"]

/-- Packed bitset 23 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask23 : Nat := sunMask% [
  "1393f1fbbbff57d7f5dffffd1393f113f3f11393f1139bf1d7dff513fbf1ffffff3f93ff1393f1ffffff13",
  "93f3139ff1fffbf91393f11393f19b9bg122/12f9f0ffffff13f9f19ff9f902f8f11ff9f102faf002f8f08",
  "3f8f002f8ffffffff2ff8f046fcf4fffffff2f9f202f9f0fff8ff0ff8f102f8f002f9ff32a2f29999f91f9",
  "1f1fefffe009ff100f0f0ffffff0f88f0ffffff88f8f8ffffff2f80f08888f8ffffff4fc5f60091f0fff8f",
  "f1191f10080f00081ff54c4f4ffffff55d5f5ddfdfd55d5f544f4f444c6f5f6ccf4c5c4f444fcf4ffffff6",
  "fc4f444c4f5ffffff44c4f644c5fffffcfc5fd5f544c4f444c5fff080f09999f9f191f198f8f80091f100f",
  "0f00082f10288f08190f100f8f0ffffff2f80f00080f0ffffff0180f2f081f1fff9f98888f90090f00f81f",
  "f988cf8999df9ffffffdcfcfc0094f111f5f10f86f0028cf08184f1f0fcf0ffffff3f9ff10084f0g12/888",
  "df8fffcf8f0f4f1g12/54c4fc8f9df81195f9bffefa44d4fd01f5f80086f8028cf88184f800fcf8g12/008",
  "4f8ffffff0094fa4fc5fcfffcf81195f90f85f81095ff54d6f5cccefd55d7f5fcfefdffffff44f6f466e6f",
  "657dff5c5c6f4f4fef4ffffff6fc6f444c6f4ffffff44c6f644c7f4fffefc55dfffffffff45c7ff1880f08",
  "888f81991f199f9f92bf2f309f0f0f882ff0a88f08988f888fff8ffffff2f80f00f90f0ffffff0880f2888",
  "9f8fffafa0881f14cc4f41991ff1188f29888faf199f3dcfcff1098f310f8f254cef61288f29199f354fcf",
  "6ffffff3f99f2f088f2ffffff1098ff108ff2fff8fa1199f31088f25fcdff1084ff888cf8ffffffdcfcfc8",
  "89cf911f5f90086f8038cf8f184f8f0fcf8ffffff3f95f9f084f8g12/23a7faffffff22a6ff0084f844c5f",
  "f11f1f19f99f91191f199f9f91191f111f1f11193f1ffffffff91f111fff1ffffff3f91f133b3f3ffffff1",
  "1f1f311f1f1ffffff1191f11191f11191ff98f9f888f9f811f1f998f8f800f0ff00fff844f6fc02f9ff81f",
  "0f800f8f8ffffff3ff1f900f0f8ffffff00f1fb00f1f8ffffff00f0f900f0f800f1fff080f0ffffffff91f",
  "1f8f8f8f090f1f1f1f1f4f6f4f288f0f988f8f1f8f0ffffffff8ff0f080f0fffffff6e6f6f081f0fff8f8f",
  "080f1f080f0f2a3ff1080ff9888ffffffff98ffff1090ff1ff0ff1082ff128fff9180ff10g10/3f80ff108",
  "0ffffffff1080ff76e7fffff8ff108fff1080ff1081ff11f0f08988f8fffffffdfcfc01f0f101f0f00182f",
  "0f388f09191f101f8f1ffffff2f81f10180f0ffffff0180f30181f0fffafa0180f101f0f0cdcdfff180f08",
  "888f89999f9f8f8f80090ff00f0f00082f0ffffff9191f100f8f0ffffff2fa3ff67e6f6ffffff0080f2fff",
  "ffffffcfc0080f10080f000f1ff1088f28f88fa9999fbdcfcfe0098f300fff2008af233bbf38188f200f8f",
  "2ffffff2f88f20088f2ffffff0088f20089f2fffffa0088f30098f21089ff54f4f5f8f8f911f1f198f8f90",
  "0f0f15ff5f500f2f102f8f1ffffff00f8f1ffffff2ff0f100f0f1ffffff00f1f344f5f5fff8f900f0f100f",
  "0f1f0f1fff980f08888f81991f1dcfcfc4cd4f5f8f0f04cf6ff0a88f19991f108fff0ffffff2f90f008f0f",
  "0ffffff088ff34cd5f4fff8f88888f90890f08889fff0ffff89fff811fff199fff900fff100fff001ffff8",
  "bfff881fff000fff0ffffffaffff811fff1ffffff01fff200fff0fffff8f0fff100fff010ffff3fa2f2ffa",
  "afaffffffbffffa2fbff32ff2f22ff2f22faaf2afa2f22ffaf3ffffff2fa2f22fa2f2ffffff2fa2ff2fa3f",
  "2fffafaeffeff2fa2f22fa3ff1084f0989cf81195f199fdf9ff94f110f4f01086f0ffffff9184f054fcf4f",
  "fffffbffcf810f4f0g12/1f85f0fffcf8988df91195f1ffffff9988f88888f89999f998f8ff8898f989f8f",
  "8888af8ceccfccdccfc88f8f8g12/8898f8ffffff9999fbfffffffff8f89999f98f89f88899ff5fc4f48f8",
  "9f81f91f19ff8f80f90f1g12/0f88f08f81f08ff8f8ffffffff80ff0f90f0ffffff0f81f22fa3fffff8f8f",
  "f80f10ff0f08f89ff9888f88898f8119ff1f9f9f90f90f100f0f0ffffff02f8f08180f088fff8ffffff2f8",
  "1f00080f0ffffff22a2ff0081f0fff8f81191f11191f10081g122/54c4f4aaaffa1191f198f8f80190f100",
  "f1f022a3f222aaf28180ff00f8f0g12/0080f0fffffff080f20081f0fff8f81191f18888f81191ff11f1f1",
  "ffffff1191f199f9f99999f911f1f11193f19b9ff99191f1f1f9f1ffffff3f91f111f1f1ffffff33b3f333",
  "b3f3fffffd1191f11191f11191ff"]

/-- Packed bitset 24 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask24 : Nat := sunMask% [
  "ffdff5fffffff7dff5g23/7f7fff5f7fff7fffff7g26/dfffffdffdg11/7g132/5ffff5ffffffd7g21/76f",
  "fff7dffdg11/dffffffff6g23/cefffdffffff6ffff7f6fdfff7g249/edffffdfdffffdg17/eg10/dfffff",
  "ffcfffdffffffefeffeg20/effdffffffeffffffcg15/edffffdffffffddg22/dffffdfffff7g36/eccg14",
  "/7g12/7fdffdfffffd55d7g20/7ffffffffdfdf7f7ff77g28/5ddfffdfdffdfffffffff7fffff5ff7ff7ff",
  "dfdff7ffffffd5g21/6ffeff6ffffffe7eff7f5fff7g55/7ffff7ffff6fffdfe5g22/6ffffffdffdffffff",
  "fecg11/effffeg12/dfffffcffffeffffff6ffff7fffdff7ff7ff7fffffdffdffffdfffdffdg13/67ffff7",
  "dffdffffffff5ffdfeffffff7g17/5fdfffffcffeffffff7ffff7fffdff7fffffffdg33/efffffdffdfdff",
  "fffffefdfdg30/eg23/eeg129/efffffe7g23/7ff7fe7ffffffff7g14/7ff7g25/effffff7ffffffff7g13",
  "/5fffffffff7g19/7fffff7fffdf5fffffff7fff7g49/dfdfffff7ff5fdfffdffdffffffffddg16/7fffff",
  "dg23/7ff7g14/7ddg22/dfdff7ff7g11/dg35/dg11/dffffffffefeg17/dg15/efefffffffffeg11/dffff",
  "fddfffffdg16/7ff7g14/4cg10/7ff7g14/5dg16/eg11/eef7fffffff6dffffedddfffddg15/6efeff6f7f",
  "ff7f7eff6f6fff6ffffffefeffeg14/dfffdccfffffffffeg12/7g13/dfdddffffdffdg32/ddfdfdg25/df",
  "fffeeg19/dfffeffffffdfffdffdffdddfffdffdg20/dffdffffffffddg28/ddffffdedg11/effffdfdg19",
  "/e77fff7g17/eg18/6efff6ffffffeffffeg12/7g10/eg11/7f7ffff76g124/7ffff7g32/eg11/efff7fff",
  "f7g32/eg18/7g19/eg24/efeffeg12/eefffeg50/efffffffffdffffedffdffdfffffdffdg35/dg53/dffe",
  "fffffdfdfffffffffddfffffdg22/dfffffefefffeg35/cccg16/dfffffeg244/7ffff5ffffff75fff7fdg",
  "15/7fffff7fffffdfffffff7fff5ffffff7g35/7ffff7f5fffff7ffff"]

/-- Packed bitset 25 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask25 : Nat := sunMask% [
  "fffff7g11/7g23/7g11/7g53/7g132/7ffff7g30/7ffff7g60/6ffff7g257/eg96/eg22/eg47/7g66/7g11",
  "/7ff7g35/7ff7g56/7fffff7fffffff7g35/eg11/7g66/7ffff6fffffe7g40/eg48/6ffff7fffffffff7ff",
  "7g35/7ffff7g17/eg42/7g131/eg130/efffffe7g23/7ffffeg60/7g137/7g35/7g185/eg11/eg41/7g17/",
  "7g70/6fffffeg29/6fffff7g11/eg540/7g53/7g76/eg47/eg174/eg53/efffffeg425/"]

/-- Packed bitset 26 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask26 : Nat := sunMask% [
  "fffff7g11/7g329/7g377/eg47/7g227/eg198/7g53/7ffffeg42/7g53/eg77/eg136/e7g28/eg60/7g22/",
  "7g41/7g69/7ff7g116/7g104/eg11/eg59/7g62/7fffffff6fffffeg29/efffff7fffff6g317/e7ffff7g4",
  "1/eg47/7g132/7g53/7g76/eg47/eg65/eg108/eg53/eg431/"]

/-- Packed bitset 27 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask27 : Nat := sunMask% [
  "fffff7g11/7g23/7g11/7fffff7g47/7g132/7ffff7g30/7ffff7g24/6g23/eg11/6ffff7g377/eg47/7g3",
  "6/eg29/7g11/7ff7g20/7g14/7g59/7ff7ff7fffffff7g35/effffffeffff7fffff7g60/7g11/7g53/eg47",
  "/7fffff7g35/7g29/7g35/7g11/7g95/eg23/eg130/efffffe7g23/7ff7fe7ffffffff7g14/7ff7g32/7g1",
  "37/7g35/7g29/7g47/7g107/eg53/7ff7g26/7ff7g32/eg11/eff7fffffff6fffffeg29/6fffff7fffff6f",
  "ffff6ffffffeffffeg138/eg389/7g58/7g51/7g19/eg29/eg17/eg174/eg95/eg389/"]

/-- Packed bitset 28 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask28 : Nat := sunMask% [
  "fffff7g11/7g23/7fffff7g233/7g24/eg35/effff7g377/eg47/7g53/7g252/7g11/7g107/7g35/7ffff7",
  "g17/effffff7g17/7g17/7g107/eg161/7g23/7ff7fe7g23/7ff7g32/7g137/7g35/7g29/7g119/eg35/eg",
  "53/7ff7g14/7g11/7ff7g14/7g17/eg11/eff7fffffff6g35/6fffff7fffff6g12/eg143/eg161/7ffff7g",
  "41/effffffeg40/7g132/7g53/7g106/eg17/eg174/eg95/eg269/7ffff7ffffff7ffff7g48/7g35/7ffff",
  "7g12/"]

/-- Packed bitset 29 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask29 : Nat := sunMask% [
  "fffff7g281/7eg53/effff7g377/eg47/7g426/7g53/7g29/7fffff7g11/7g11/7g41/eg53/eg161/7g28/",
  "eg11/eg36/7ffffeffffff7g14/7fffffff7g41/7g69/7ff7g53/7g29/7fffff7g23/7g52/7g54/6ffff7f",
  "fffffeg41/eg14/7f77g29/7g17/eg53/eg119/eg53/eg11/eg22/eg17/eg35/eg72/7ffff7g36/7ffffeg",
  "24/7g10/6g11/7g132/7g53/7g35/7g172/eg90/eg17/7ffff7g35/6fffffeg30/6ffff6ffffff7g257/7f",
  "fff7g11/7g84/7ffff7ffffff7fffff"]

/-- Packed bitset 30 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask30 : Nat := sunMask% [
  "fffff7g281/7g59/7g1008/eg215/7g28/eg48/7g11/7g22/7g41/7g69/7ff7g53/7g29/7fffff7g203/7g",
  "29/7g407/7ffff7g36/7ffffeg24/7g10/7g11/7g132/7g53/7g299/eg17/7g77/7g11/7g377/"]

/-- Packed bitset 31 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask31 : Nat := sunMask% [
  "fffff7g281/7g59/7g1008/eg215/7g28/eg11/eg36/7g11/7g22/7g41/7g69/7g56/7g35/7g136/7g63/7",
  "ff7g328/eg35/eg77/7g41/eg35/7g144/7g53/7g299/eg17/7g77/7g11/7g262/7g11/7g89/7ffffff7ff",
  "fff"]

/-- Packed bitset 32 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask32 : Nat := sunMask% [
  "fffff7g281/7g54/effff7g377/eg47/7g582/eg53/eg161/7g28/eg48/7ffffeffffff7g191/7g29/7fff",
  "ff7g23/7g107/eg71/7g29/7g17/eg173/eg215/7ffff7g36/7ffffeg35/6g11/7g486/eg22/7g35/6ffff",
  "feg30/effff6g264/7ffff7g11/7g89/7g12/"]

/-- Packed bitset 33 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask33 : Nat := sunMask% [
  "g287/7g59/7g1062/eg161/7g40/eg36/7ffffeffffff7g14/7fffffff7g41/7g69/7g56/7g29/7fffff7g",
  "136/7g63/7f77g29/7g17/eg280/eg113/7g41/eg35/6g11/7g132/7g53/7g299/eg22/7g35/6fffffeg30",
  "/effff6g269/7g11/7g89/7ffffff7fffff"]

/-- Packed bitset 34 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask34 : Nat := sunMask% [
  "57f7f5ffffff57fff5ffffff7ff7f7ffffff57fff7d7fff5f7fff7dffff5g12/dffffdffffff57fff75fff",
  "f5fffffd57fff75g131/56g10/d7g10/dg11/77ffff4eg10/d6g10/6fffffdg12/7ffff4g17/56ffff66g1",
  "25/4f7f4g18/55fff7g11/df7ffffe7f7fef4g17/dfffdffffff45fff6fcf7fffffffcffffff7effffeeg1",
  "25/efffedffffdg12/55f7f5g12/cefffff7f7f7g67/5d7fddffffd55dfffffffff55d7fdffffff5ddffd7",
  "fdffdf7f7fff7g16/dfdffdffffff55dfffffd7fffffffd55f7ff5fdfffffd7ffffffffdffffdd5g27/eff",
  "dffdf7fff7f5fff7ffffffeffff6dddg26/ed5dfffffffffe7ffff7fffffdfffff5ddfffffffff7g12/cdf",
  "fffeg10/dg11/7g17/5ddfffdcdg15/dcdfff7fffff5fffffdg17/5fdfffffffff5fffffdg11/dg11/7g17",
  "/5fdfffffdfffffffff5fdfff7fffff7fdfffdg23/dffffdffffffdfd7ffe7fffffff7fff6fffdg30/eff7",
  "g14/d6dg134/effffff7g23/7ff7fe6ffffffff7fffffffeffffff7ff7g20/6ff7ffffffff7g137/55dfff",
  "dg17/75dfffffffff55dfff57dffff7fffff5g10/7fffffdddfffffffffd7dfff7g17/dddffff7g10/dg17",
  "/ddg11/dffffffdg10/dg10/efffffffdfffffffffeddfffddg10/cddfffddffffffdffff5ffffdfffffdd",
  "g10/ddg10/54f7fffffffff7ffffd4g10/7ff7g14/45g16/ccffff74ffffe6f7ff55dff6dfffffdddfffff",
  "ffff55dfffffffff55dff677fff7e7fff6f7fff7ffffffeffffefddg10/7fff64ddfffffffff5dfff775ff",
  "ff77dffff4fff7fffffdd5fff7ffffff5ffff5fffffff4fff546g10/d5fff5ffffff6ffff7ddg10/65fff7",
  "6efff7fffffff4fff754g16/dffffffddfffffffffdddg10/dffffcedfffffffffdcg10/eg17/efdfffcfd",
  "g10/cdfffdcffffeedg15/77g11/7g10/77ffffeffffff7fff7fefffeffffffeffffeg12/effffefefff7f",
  "ffffff6fff7ffffff76ffff7ff7f6g18/7ffff7ffffff7ffff67ffff7eff7f6fffff7ffffff7ff7feg18/6",
  "ff7f7g12/7fffff6ff7ffdddffcg20/dffdffffffdcfffeg11/edcfffcg11/edg19/dffdfffffddcdg52/e",
  "fffeffffffeffffefefffeg41/eg13/effffdfdffedfffffdfdg11/dffdg24/dffffcg12/dg11/efdffeg1",
  "4/dfffdfffffefdfffdddfffdffffffdfff5ffffffdfdff5g12/cffffffff7f6defffcffffffeff7f6fddf",
  "fdffffffe7ffffccf7f5fffffeddf7fff7ffffffdg243/55fff5ffffff55fff5fffffffdfffdffffffd7ff",
  "f5fffffdf7fff7f5fffdffffff7ffff7ddfffdffffff77fff7fffff7fffffd7dfff755g10/"]

/-- Packed bitset 35 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask35 : Nat := sunMask% [
  "fffff5fffffff7fff5fffffffff7f7g11/7fffffff7fff7fffff5g35/dfffffdfffff7g132/5g11/dg23/7",
  "fffffceg22/6g23/cg18/eg375/edffffdg12/5dfffdg12/cefffff7fff7g68/dffdfffffd55g10/55d7fd",
  "ffffff5fdfff7ffffdf7f7fff7g28/5fdfffffdffffffffdfff7g11/7g14/d5g27/efffffff7fff7f5fff7",
  "g41/eg12/e7ffff7g11/5g11/7g29/dg11/7g17/dfffffdg23/7fffff7fffffdg17/5fdfffffffff5fffff",
  "dg11/dg11/7g17/5fdfffffdfffffffff7g11/7g29/dffffdffffffdfffffeg16/dg30/eg154/eg30/7ff7",
  "fe7ffffffff7g14/7ff7g32/7g137/7fdfffdg17/75dfffffffff5fdfff57g22/7g19/dg22/dg16/dg17/d",
  "g41/eg19/dg15/eg23/dfffffddg22/7ff7g14/dcg10/7ff7g14/5g17/eg11/eef7fffffff6ffffffddg10",
  "/d7g10/dffff6f7fff7e7fff6f7fff7ffffffeffffeg18/ddg23/7g15/dddg10/dffffdg11/dceg10/ddff",
  "fdg30/eeg17/cg375/eg35/eg17/eg101/eg13/efffeg41/eg18/dfdfffdfffffdg13/dffdg29/dg54/eff",
  "fffffdg10/dfff5ffffffffdff5g12/eg10/efefffeg30/ecfffffffffeg258/7ffffdffffff75fff7ffff",
  "fffdfffdg11/5fffffdfffffff7fffdffffff7g35/7ffff7fdg10/"]

/-- Packed bitset 36 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask36 : Nat := sunMask% [
  "fffff7g11/7g23/7fffff7fffff7g252/eg23/eg154/5g18/dffff7g18/eff7feg30/5g160/edffffdg12/",
  "dffffdg12/dg10/7g68/dffdfffffd5fdfffffffffdfdffdffffff7g10/dg36/5fdfffffdg17/dg50/eg11",
  "/7g66/7g11/7g41/dg29/dfffffdg23/7fffff7g23/dfdfffffffff7fffffdg23/7g17/5fdfffffdffffff",
  "fff7g11/7g29/dffffdg29/dg30/eg161/7g23/7ff7fe7g23/7ff7g32/7g137/7fffffdg19/dfffffffff7",
  "fffffdg23/7g19/dg23/dg15/dg17/dg41/eg35/eg23/dfffffdg11/dg11/7ff7g26/7ff7g14/5g17/eg22",
  "/6dfffffdg11/dfdg14/6fffff7fffff6g12/effffeg18/dfdg39/dg77/eg43/dfffffffffdfdg15/dg11/",
  "dg31/dfffdfdg86/eg11/eg35/7g293/eg17/eg66/dfffffdg16/dg84/efffffdg16/5g11/5g21/7f6dfff",
  "fcg30/cg269/7ffff5ffffff7ffff7g11/dg11/7fffffdg11/dffffff7g35/7ffff7g12/"]

/-- Packed bitset 37 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask37 : Nat := sunMask% [
  "fffff7fffffff7fff7g18/dfffffd7fff5f7fff7dffff5g41/dfffff7dg132/6g40/ceg10/d6g34/cg17/d",
  "effffe6g129/7g18/d5g15/df7ffffe7f7fff6g28/cffffffcfffffffffcfffffffeffffeeg148/d5f7g14",
  "/cffffff7f7f7g67/7g11/7g10/d5dfffffffffdfdffffffffdf7fffff7g28/dfdfffffdg10/7g29/7g27/",
  "efffffff7fff7fdfff7ffffffeffffeg29/effdg10/7g41/edffffeg40/dfdfffdedg15/dcg36/dfffffff",
  "ffdfffffdg41/dfdg17/dg39/dg11/dfffffe7g11/7fffdg30/eg17/dedg134/eg35/eeg16/eg224/dg41/",
  "dg22/ddg33/ddg18/dg21/eg24/dg10/eddfffddg131/7fff6g18/d5g11/7fff6f7fff7f7fff6f7fff7fff",
  "fffeffffeg18/cdg11/dfff7g13/6g11/7fff7g19/7fff5c6g10/d5fff5g30/eeg11/6fff7dcg255/eg35/",
  "6fffff7effff6fffff7fffffffff7g44/eff7fffffffeg31/efffeg29/eg96/effffefefffeg55/eg30/dg",
  "32/dg24/efdg17/dfffdfffffeg47/eg10/efefffeg24/efffffecfffffffffeg259/7g23/dg11/7fff5ff",
  "fffdfffffff7fffdg43/dfff7fdg10/"]

/-- Packed bitset 38 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask38 : Nat := sunMask% [
  "g17/7g29/7fffff7g49/7fff7g133/eg11/7g40/d6g34/eg17/deffffe6g125/efff6g19/5g22/effffef6",
  "g17/dg17/dg17/effffeg131/dffffdg13/5f7g14/dffffff7f7f7g72/dffffdf7g11/7dg22/7g22/dfdff",
  "dffffffdfdfffffdg10/7g29/7g30/dffff7fff7fdg15/7dddg39/e7g88/dfffffdg55/dg15/dg41/dfdff",
  "fffdg11/dg66/7fffffffdg30/eg154/eg45/7g213/7g18/dffff7fffff5g17/ddg34/ddffff7g10/dg18/",
  "dg18/dg21/efffffffdg16/dg10/efdfffddg59/7fffff7g70/dg18/7dg22/7fffff7g10/eg23/cddg10/d",
  "fffffdfffff7fffffeg40/dg12/dfffdffffffeffff7g18/eefff7fffffff6ffffdcg298/eff7f7g60/eff",
  "7g105/eg142/dg19/dg27/dffffcg12/dg13/dg17/dfffdfffffeg56/7fefefffcffffffeffffefffffdg1",
  "2/eeg388/"]

/-- Packed bitset 39 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask39 : Nat := sunMask% [
  "g43/7fff7fffff7g12/7g35/77ffff7ffff7g150/eg22/7fffff7f6g10/effff6g18/eg11/effff7e6fff7",
  "f6g126/dff5g11/5fffffffddg16/7ffffeffffc75g10/efdff4g13/ddfffe5dg15/66ffffeg149/edg23/",
  "5fff7g53/7g14/dffdeffffd77g10/eedffdg18/e7fffd7eg28/7fdfffffdffdfffffff7fffdffdffdf6ff",
  "fffffff7fffffff5fff7feg24/dff7e5fff4f5fffdffffffefdg21/66g22/e7ffff7g11/7g71/7g23/7fff",
  "ff7fffff7ffffffcg11/efffffedg17/dfffffffff75g10/7g17/7ddfff74dfffffffff7fdfff7cffff7ff",
  "fffffdg16/efffeg29/cfffffdg30/eg34/dfffffdfffffdg35/dfffffdffffffffdg58/cffff7g12/cg16",
  "/7g10/c77fffdffffff7g23/74g10/7ff7fffdfffff6f7g129/cg11/efffffcdg15/77dfffffffff74g10/",
  "7fdg15/7fffff76g16/74dffff6g11/dfffdg13/dfffdg14/dffdf5fff5f5fffdffffffffdg22/5fff5fff",
  "ffffddff7f5fff7ffffffffdff5ecfffffdfffffefffeecdg22/5f7f576fffeffffff6g17/7ddff7g12/6f",
  "d7fd6fdffdffffff7fffffeffffffdg10/efdg15/77fffff7ffff77g10/efdg21/6ddg10/dffff75dfff77",
  "fffffffff7fcfffffdfffffeg35/cfffdffffffeffff5g13/dfff7e4fff5fffffff6f7fde4fff5g13/cfff",
  "d7df7fdfffffffcdg15/7ffffdfff7f57eg12/dff4g12/7ddfff7ddff5fffffffcdffd7cfff7feg16/77ff",
  "f7fffffffeg28/76fffeg11/eg19/6fff7fffffff6fff7fffffffeg124/7ffffffeg41/7ffff77g34/7g12",
  "/eg142/eg17/efdg26/efffffeg26/dg17/dfffefffffeg22/5g11/dg21/7f4fffffcffffffeffff4g18/e",
  "ffff7g11/dfffff5eg250/5fffffff7fff7fffffffddffdg14/dffdfffffdf7fffdffffff7fdff7g12/7ff",
  "ff7f7fff7ffffff7dfff5f5fffdffffff"]

/-- Packed bitset 40 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask40 : Nat := sunMask% [
  "g47/7g258/eg35/eg154/7g30/effffe7g35/eg23/eg178/7g306/7g11/7g101/7fffff7g65/7g17/7g17/",
  "7g11/7g95/eg161/7g53/7g23/7g11/7g14/7g176/7g11/7g17/7fffff7g202/77g11/6g17/7g17/eg83/e",
  "g119/eg23/eg161/7ffff7g36/7ffffeg35/7g11/7g486/eg56/7fefffffeffffffeg23/eg274/7g11/7g4",
  "8/7g40/7g12/"]

/-- Packed bitset 41 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask41 : Nat := sunMask% [
  "g47/7g239/7g209/7g30/effffeg36/eg23/eg748/eg29/eg36/eg161/7g40/eg36/7g11/7g14/7g206/7f",
  "ffff7g136/7g36/eg26/7f7g30/7g17/6ff7g38/eg17/7g47/7g23/7g262/7g77/7g11/7g486/eg22/7g33",
  "/7f6g36/effff7g18/eg262/7g89/7g12/"]

/-- Packed bitset 42 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask42 : Nat := sunMask% [
  "g47/7g55/7g226/eg18/efffff6g141/7fffffffdg22/effffeg12/eg24/dg22/eg150/dg23/7fff7g72/e",
  "ffffdg13/edg21/eg37/dfffffdffdg14/dffffeg17/5g30/dff7e7fff6g12/eg47/e7g149/edg17/dg41/",
  "dfffffdg11/dffffeg33/eg29/eg36/eg266/7g147/eg18/dg46/eg17/cdffff6g29/dfffdg14/dffdg47/",
  "dffffffffdffffdg59/7fff7g51/7g20/effffffdg12/dg22/7g16/eg23/eddg10/dg11/7g17/dg57/5g13",
  "/dfffffcfff5fffffff6fffffcg35/eg77/efffffefffffeg347/eg142/eg19/dg59/dg17/dfffffffffeg",
  "22/dg11/dg21/7feg12/effffcg18/eg23/eg365/"]

/-- Packed bitset 43 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask43 : Nat := sunMask% [
  "g47/7g18/7g46/7g216/eg17/eg148/7g30/effffeg12/effff7g18/eg17/7fffffeg251/effffdg14/dg2",
  "1/effffdg38/dffdg14/dffdg272/dg17/dg47/dg11/dg146/dg120/7g40/cg12/7g23/7g11/7ff7g11/7g",
  "166/dg21/7g17/7fffff7g17/7fdg38/dg14/dffdfffff5g41/5ffffffffdff7fffff7g12/eg17/eg28/7g",
  "12/6g35/6ff7ff6g17/eg17/efdg15/7g23/eg23/6fdg15/7fffff7g76/dg17/7fffff5fffffffff7fdfff",
  "ff7g21/7g10/dg24/7g40/dg513/eg17/eg89/eg22/dg11/dg21/7fcg12/effffdg18/eg16/dfffffdeg36",
  "5/"]

/-- Packed bitset 44 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask44 : Nat := sunMask% [
  "ffffff7ff7f755ffd775ff7f55f7ff55f55555f55f55f7d5f7f7f755f5d555f5557ff777ffffff77f7775f",
  "f55f5dff5d75f5555dffff5dff5f7fff7feefeeeff77f7677ee6667fee6676ef6e76f66676eefffffffff7",
  "ff6676e67f7ff767f6e6eefeee66f6ef7ff7ff767fe66676e6e6f6fe7e7fffe6f6eecedecfffffff47544f",
  "665c6f6676ff57557fffffff4e544fe6ff6f4654ff57555f77f66fcedcef66f66f5ff55f46df5f4f544ff6",
  "d44f5edf5f6ef67fffffff5efff447ff4476ff6e46ffcf47ff4466ff6e66ff44e6ff6646ff44dfffdde7ff",
  "66ceffee66ff665fff5f57ff5546ffc4c6ff467eff5f66ff7eccfccedcf4c4c5ff46f4f46ee6f6efc4fcc4",
  "dffdddf5f444e6f666e6f667fdfddfffffffccfcecffffffddf5ffe4ff54d4f6f4d5f557dcff5feefefecf",
  "cccc5fd4644fe5447fc46e4fd4cf5fd5555fd55d4fc44cefe6e6efccccffffff6ffe66cfcccc6ff6675ff5",
  "5f4fdf444ff4f4cfc446dfdf5f6ff66eccecec5e64cc45644466746e447fff5574447575fd446444e66666",
  "55755f55ff5567ff6fccecccf6f6f6ddfddfccefcc44f44f55f55ffffffff6ff6eccccccddd55545cf4cf4",
  "c46e44d4cf44c44444f44d5fd555e6e66666f66655d55567f666ffffff66f6665df5fff4cf4446dcc444f4",
  "f6ffffff6ff66effffffdc4454c544d4e46cfef4fcdfccc455c454dcccccdcffffffc45554d55555e7fe76",
  "ccccdcf7f777fff77fc44f54eefefed4d456dd4g130/dccfc5c44f645f4f46444fef454ff4644f44f44ff4",
  "df4f4e666ff4444f65557f567f6f6cccdfc6ef6f65g12/45ff464c4f65c4fffeff6feecdcfc5c544455555",
  "564546edcdccf4454fcffffff455444fffffff4544d7777776ff6f6ccdccfffffff5df55f4f5f446454444",
  "4d4465c5f5f66f66eg120/dfcdccdfdddfcfcfcdefcceecfdccfcfcccccfcccccffcecefeeeecfecccdfdd",
  "dfeffeefcfdccceffefedffddfcfcfcecfdecccfcdcfffefffeffeefcccccc7e444c4544446444ee4454ef",
  "57f5557555fdf46456eeeefe4454445555556ff6e6ccfccc66fef65df55ff64f44ffffffc4c4465c4fff66",
  "ffeedfdeed5e76654d56e5fe766f6e76ef5c566d4c566d4c5665eef66fffffff5d57756ff6e7effeef6ef6",
  "77ffffff4c5f6dffffff6ef6675f5f7f7ff66fcfcccfdc4f6ff5444fef446fc454efc44c7fe6f66fe444cf",
  "ff777fffffffd55d5fe7f66fcdcdcfeeff6fddf55fc54ffff47c4fc4e44fdc4f5ff6f66g121/cdfefc7cf6",
  "5c45ff5474f67effffff44f65466ff7e45f654e6f77644f6d455f75567f676ccfedc66f6f67ff75fffffff",
  "66f67644ff565fff5f66f67fccccdc5ed4444dcf446cc4fe6ef6ef4ccf444cc44c4cc454ffffff5dd5755f",
  "d5556ff666cccfcffef7667df55f6eef664cd4f44cc5475cffff6ff66eg124/ee7efff4ddffdc74ff6e54f",
  "fcf55ff4454fffc5fff44f7ff77dcffdc55ff5577ff77dcffccf6ff665dff5f56ff6454ff5554ff4fdcffd",
  "f76ff6ecffedd5c4c55cddcdd64457f445fdf445455c644fd544455e67f77444455ffffff67f677ffffff6",
  "6f6f7ffffff4f4f57ddddddcccfdffc4fdf66f67ffccccc5ef45fcddcccf6546effffff44444645444c445",
  "464ffffff44444455555ff7f666ffeeee66f66e7df75f654f44555f5544c4665d4f5fffffffccfcccfffff",
  "f4564c6e464ee4f74ffccfccc4464cc6666e6e66ee6f464c4557fd56ff6e6cceecc66fff6ffffdfffffff4",
  "474c45dfdd75fffdf66feeecccccc5c44cc4544c46445ef45d4cf5555dfffffff6f66e6e666eef4d4ecf5f",
  "fd5fffeffcecccc66f6f65ff5df4f4fcff4dcc444c4cf5c4fdf6ff6eecdcfce5c4f46554fc6644f6e4f5fe",
  "fedffcec44f4e44ff46e66f6e44cf465f5f57f7ff67ffffff66fff65dff5f444f46767ff644cf467e6f7f6",
  "6ff6fcdcfcc5ecf4445cf4464cf6effffff55df5544cf4cf4cf56e6ef66f4ff4477ff7767ff66cccfcc66f",
  "f665dff5ff4fff455df5555df5f5ecf5f66ff7ececccd5dd55ff7e66664c4eecfd4cfc4f44444c54c4cc44",
  "4fffffff4c4445dd5f5ffffffcccfccffffffddf5dfffffffc4d44455d57f5ccfffffffffccceec5f4664d",
  "dfcec64446eeddcef4f54664445fcf44664f66666g12/67f666ccccee66ff667ff57f4f4f64ccdcee44c5f",
  "65c6f7fffffff"]

/-- Packed bitset 45 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask45 : Nat := sunMask% [
  "ffffff7ff7f755ff5575ff7f55f5df55f55555f55f55f555f7f7f755f55555f55577f777ffffff77f7775f",
  "f55f55ff5555f55555fff75dff5f7ff77feefeee7f77f76776e6667fee6676ef6676f66676eeffffffff77",
  "f76676e67f77f767f6e6eefeee66f6ef7ff7ff667fe66676e666f6f67e7fff66f6eecedccfffffff47544f",
  "66546f6676ff57555fffffff46544fe67f6f4654ff57555f67f66fcedccf66f66f5ff55f465f5f4f544ff6",
  "d44f5e5f5f66f67fffffff5efff447ff4466ff6e46ffcf46ff4466ff6e46ff44e6ff6646ff44dfffdd67ff",
  "66ceffcc66ff665fff5f57ff5546ff4446ff465eff5f66ff7eccfcccdcf444c5ff44f4f46ee6f6efc4f444",
  "dffdddf4f444e6f666e6f667ddfddfffffffccfcccffffffddf5ffc4ff54c4f4f4d5f557dcff5feefefecf",
  "cccc5fc4444fc4446fc46e4fd4cf5fd5555fd55d4fc444efe666cfccccffffff6ff666cfcccc6ff6675ff5",
  "5f4fcf444fd4f44fc4465fcf5f6ff66ecceccc5c644445644464646e447fff4464445575fd446444e66666",
  "55755f55ff5567ff6fccecccf6f676ddfddfccefcc44744f55f557fffffff6ff6ecccccc5dd55545cf44f4",
  "c46e44d4cf44c44444f44d5fd555e6e66666e66655d55567f666ffffff66f6665df5fff4cf4444d44444f4",
  "f6ffffff6ff66effffffdc4454c54454e444fef4f4dfc44455c4445cccccdcffffffc44554d55555e7f676",
  "ccccdcf7f777fff77fc44f54eefefec4c456dc4g130/cccfc5c44f445f4f46444fef454ff4444f44f44ff4",
  "4f4f4e666ff4444f45555f567f6f6cccdfc66f6f65dg11/45ff444c4f65c4fff6ff6feccdcfc5c54445555",
  "5564546eccdccf4454f4ffffff445444fffffff4544577777767f6f6ccdccfffffff5df55f4f5f44445444",
  "44d4465c5f5f66f66eg120/cfccccdfdddfcfcfcdefcceecfdccfcfcccccfcccccffcccefeeeecfccccdfd",
  "ddfeffeefcfcccceffefedffddfcfcfcccfdccccfcdcfffefffeffeefcccccc5c444445444464446e4454c",
  "f55f5555555fdf44454eeeefe44444455555567f666ccfccc66f6f65df55ff44f44ffffff44c4465c4fff6",
  "6ff6ecfdeed5c56654d5665fe766f6e76ef4c56654c566d4c5665ee7667ffffff5d57756ff667eefeef6ef",
  "677ffffff4c5f65ffffff6ef6675f5f7f6ef66fcfcccfdc4f4ff5444fef446fc454cfc4445fe6f66fc4444",
  "ff7777fffffffd5555fe7f66fcccdcfe6ff6fddf55fc44ffff4544fc4c44fdc4f5ff6f66g121/ccfedc5cf",
  "65445ff5464f67effffff44f65466ff7e44f654e6f77644f65455f75567f676ccfedc66f6765ff75ffffff",
  "f66f67644ff565fff5f66f67fccccdc5cc4444dcf446cc4fe6ef6ef4ccf444cc44c4cc454ffffff5dd5555",
  "fd5556ff666cccfcffef7665df55f6eef664cd4f44cc5475cffff6ff66eg124/ee5cfff4ddffdc74ff6e54",
  "ffcf54ff4454fffc5fff44f7ff77dcffdc55ff5577ff77dcffcc76ff665dff5f54ff4454ff5554ff4f5cff",
  "5f76ff6ecffcdd5c4455cdccdd64447f445fdf4444554444fd444455e66f77444455ffffff67f677ffffff",
  "66f677ffffff4f4f55ddddddcccfdffc4f5f66f67ffccccc5cf45fcdcccc64446effffff44444444444c44",
  "4444ffffff44444455555ff7f666feeeee66f6665df55f444f44555f5544c4465c4f5fffffffccfcccffff",
  "ff4564c46464ee4f74ffcceccc4464cc6666e6e666e6f464c4557fd567f6e6cceccc66fff6ffffdfffffff",
  "4474c455f5d75fffdf66f6eecccccc5c44c44544c46444ef4454cf5555dfffffff6f66e6e666e6f444c4f5",
  "ffd5fffeffcccccc66f6f65df5df4f4fcff454c444c4cf5c4fdf6ff6eecccfce5c4f46454f46644f6e4f5f",
  "cfccffce444f4e44ff46e66f66444f465f5f57f7ff67ffffff66fff65dff5f444f46667ff644cf467e6f7f",
  "66ff6fcccfcc5ccf4445cf4464cf6effffff55df5544cf4cf4cf54e6ef66f4ff4477ff7767ff66cccfcc66",
  "ff665dff5ff4fff455df5555df5f5ccf5f66ff7ecccccd5dd55ff7e66664c46e4fd4cf44f44444c44c44c4",
  "44fffffff4c44455d5f5ffffffcccfccffffff5df55fffffff44d44455d5575ccfffffffffccccec5f4464",
  "cdfcec64446eccdcef4f44644445fcf44464e66666g12/67f666ccccec66ff665df57f4f4f64ccdcec44c5",
  "f65c4f7fffffff"]

/-- Packed bitset 46 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask46 : Nat := sunMask% [
  "g24/5g11/5dffff5ffff5fffff7fdfff5dg23/5g16/dffffff5dg28/eeffffe6g10/eefeg11/7fff7f7fff",
  "fffff67fef7eefefe76f6ff7g10/7eff6fffff7ff7eg24/77ff6ffdff6ff7g14/4f57ffefffffeff6ffdff",
  "dff7ffeffcfdcff7ff6ffffffffefffff4ff4ffffdcff7fffffeffeg19/7g24/7ffff5e6fff7e6fffddfff",
  "ffefffffefffff7ffff77g10/7ffffffdfffff7fffffeeffffdg24/6f7ffffffffdffffffff6fff7fffff7",
  "f7g17/effffffffdffffff7ffffdcfeffdff5fffcg168/77ffdffffff7f7fff577g21/6fefefdg10/c4f6g",
  "25/dg15/dg15/dffff7ff7fdf7f7fff7f7fffffdff77f7ffffffff77f7ff7ffffff7fffff7fdfdfff5ffff",
  "ffff7g19/77f7g18/cc57ffffdffcffffffeff7f4ddddffffffffeefffefffff7g21/5f6dg146/7ffefeff",
  "ffff4ffffffff4ff6ff4ff6ffeff6ffeff6g14/cfdfffffffff7g19/c4ff7fefffeff6ffedg17/cffffdcf",
  "eg14/cfdefdg18/effeg14/ddg10/ecfefdcfdg10/eg129/eg36/effefeeffefeg12/effeffeffefefffef",
  "eg37/dfffcg13/cfdfffefcg17/efefefefefefefcfffffffffefefcfefcfefefefdg19/cfefcfffffefff",
  "effdffdffffffff77f7g24/4f77ffeefeffffffffddfffffffff7effeg14/eg11/effff7ffffff7ff7g16/",
  "7ffffffdfff5fdg14/efeeg21/7fffffdfdfffefffffdfffff7fffff7feffeffffffceffffffeg122/ddg1",
  "7/dg16/eg12/6f7f7f4f6f7ddffffe7f6fffcfefffefeg14/e6f6ffcffff7dg13/cg15/eeefffeeg11/dff",
  "ffcfcg10/ddfffffddffffffffcfdffffeg16/defdffdfdfffdcg250/eg17/7eefffe6g10/ee76ffffe6f7",
  "f6fffff777f7fffffff7f6ffffffff76f6f7ffffffefefffffffffefeg10/6feg140/ecfdffcffcfffffff",
  "fddffffefeefeeefefefeeefeddffffeffefefcfefffefffeg18/dffdffdffffffefefeg14/7ff7ffffff4",
  "5f4g14/6f76f6e6f6fefedffdfdg11/efcfefefffe5fffffeffffff5fcfdcfd4ffffffff6ff6fefffffeg1",
  "1/7ffffff7g11/eefffffffffee6fffef6fff6fffffff7fff7ffffff76fffe7g17/effff77effff66ffffe",
  "feffeg11/7ffeg23/eff6fffffeg12/6ffff6g11/67g23/7fefff6ffffececffdg12/7dffffcff6fffffff",
  "f4cd7ff4fc6f6fffffff4fef4fddfffffffffccdffcffffffddg10/c4fffddfd7ff7cg10/cccffcg12/ece",
  "dffedfcffffffff5d57ffff46f4g18/77f7f7eefefef7fff6ffffffeffff7ddfdffcfcff6dcefffffffff"]

/-- Packed bitset 47 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask47 : Nat := sunMask% [
  "g144/eg41/6g11/7g17/eg11/7g25/7fffefffff6ff7g14/4fdfffefffffeffeffffffff7fffffffdcffff",
  "feffffffffefffffeff4fffffcff7fffffeffeg19/7g24/7fffffeffff7eg23/7g29/7fffffefffffdg35/",
  "dg38/eg23/eg221/eg14/effeg71/7g17/7g29/dfffff5g52/57ffffdg17/ddg41/dg149/7g11/5fffffff",
  "f5fffff6ffffffff6ffeffeg16/dg30/5ff7feffffff6ffeg23/dffeg19/dg18/effeg26/effffdg380/df",
  "fdg11/7g24/4fffffeffeg19/7g18/eg11/effff7ffffff7g19/7g27/eg32/dg223/7ffffffeffefffffeg",
  "20/effeffcg19/eg41/dg11/dfffffddg10/dg24/dg260/eg19/eg35/7g12/effffffff7ffeg10/eg24/eg",
  "140/efffffcffcg14/efefffeffeffffeeg17/eg26/dffdffdffffffffeg16/7fffffffffcff4g14/effff",
  "7eff6ffffdffdg15/cg23/cffcff5ffffffffeff6g19/7g30/eg10/7g47/7ffffffefffffefeg17/eg23/e",
  "g21/7g43/efff6g125/dfdffdg21/dffffffff5f57ffffdff5g18/7ff7f7g27/dfffffff7dg11/"]

/-- Packed bitset 48 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask48 : Nat := sunMask% [
  "g186/6g29/eg11/7g25/7fff6fffff7ff7g14/4fffffefffffeg26/effffffffefffff6ff4ffffdcff7fff",
  "ffeffeg19/7g30/e6fff7eeg52/7fffffeeg40/dg62/efffffffffcg185/dg101/dffff7ffffff7f7fff7g",
  "43/dfffff5g61/dg212/effffff5ffffffff5ffeff7ffffffff6fffffeg46/c4ff7feffffff6ffeg23/dg1",
  "9/dg21/effeg26/effefdcfdg177/eg199/dffdg11/7g31/efefffffffffdg45/7g26/7g10/5fdg14/efeg",
  "54/effeffffffceffffffeg122/ddg47/6fff7f4fef7ddffffeffeg26/effeffcg35/eg23/cg56/dffffff",
  "ffdg251/eg17/7feffff7g23/6fffff77g12/6g11/eg33/6g142/edffffdffdffffffffddffffefefffeff",
  "ffffeeeffddg40/dffdffdffffffefeg16/7fffffffff55f5g19/7f6f6fffedffdfdg37/cffdfd4fffffff",
  "f7ff6g19/7g19/eg10/e6fffff6fff7g47/7feffffeg71/7g41/7fffff7g125/cccffdg12/efeffffdfdff",
  "ffffff5f57ffffcff5g18/7ff7g20/effffffffdffefcff7dcefffffffff"]

/-- Packed bitset 49 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask49 : Nat := sunMask% [
  "g159/eg11/7fff7f7fffffffff7fefffffefffffeg17/efffff7g28/7fffefffff6ff7g14/6fd7ffffffff",
  "eg14/effffdcg14/efffffcff4fffffcff7fffffeffeg19/7g24/7g10/7ffffffdg41/dfffff7fffffeeg2",
  "9/eg10/dffffffffeg51/cfeffdffdg176/dg53/ddg59/dffff7ff7fffffffff7f7fffffffff7f7g27/7fd",
  "fffff5g53/7fffffffdg57/7f7g159/5g11/7fffff6fffff6fffff6g16/dg30/4g11/6fffdg22/dcg16/cf",
  "fefdg18/effeg26/edffffcg203/eg78/efcg17/efffffefffefeg47/cg16/dffdfffffffff7f7g24/cff7",
  "fffffeffffffffddfffffffff7fffeg14/eg11/effff7ffffff7ff7g44/efeg22/7fffffffdg26/eg138/d",
  "g34/eg16/7f6ffffdfffffe7f6fffffefffffeg14/e6f6ffcfffffdg13/cg22/eg11/dffffffcg29/dg22/",
  "efdg260/eg18/effffeeg19/6fffffffff777fffffffff7g13/eg33/6feg140/eeffffcffcffffffffdfff",
  "ffefeefffffffffeeeg17/eg26/dffdffdffffffefeg16/7g12/7g17/7fffff7g45/7fffffff7g11/7g19/",
  "7g18/eg22/7g47/7g12/efeg14/7g26/eg21/eg47/7ffffffeeg21/eff7fffffffffef7ff7ff7f7fffffff",
  "efeg38/e6fffffff7g14/ddfffdg19/dfdffffffff5fd7ffffd7f5g19/7f7f7g24/ddfdffdffff7g12/"]

/-- Packed bitset 50 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask50 : Nat := sunMask% [
  "g139/eg37/7g11/ef7fffefffffeg17/6fffff7g28/77g11/7g35/dg10/dcg23/4fffffcg11/eg177/7g41",
  "/cfefffffffffcg227/dg59/dg17/7f7fffffdfff7g23/7fffff7fdfffff5g29/7g23/7fffffffcfffffff",
  "ff7fffffdg41/7f6g159/5g11/6g11/6fffff6g16/dg30/4g11/6g21/eg24/dffdg261/efffffefffffeg1",
  "43/dfffdg12/dg11/77f7g33/eg19/7fffeg31/7fffffffff7g46/eg28/dfdg23/efffffffffcfffffffeg",
  "123/dg51/7f6f6fffffffff7f6fffcfefffffeg40/cg34/dffffffcg17/dg11/dg22/efdfffffffffcg269",
  "/eg17/e76ffffeg10/777fffffffff7g13/eg33/6feg141/efffffffdg16/effefffffffeeeg11/efefefe",
  "fffffffeg21/dfffffffffefefeg14/7g12/7g19/7fff7g45/7fffffff7g11/7g19/7g29/efffffeg29/eg",
  "23/7g59/efffffeg17/eg11/eg38/dg24/7fffffffffdd7fffffff7fffffff7ffffffdg34/7fffffff7g15",
  "/eeg16/efffffffdg10/dfffffcffcg25/efefffffffeg15/dfffffffefeg10/"]

/-- Packed bitset 51 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask51 : Nat := sunMask% [
  "g17/77dffff77f7ffffffff5df5ff5ffff5f7f7f7dff5f5d7f5f5g18/5ffdff5ffffd7dfff5ddffff5ffff",
  "f7fffffeefffeffffffff7ff7ffffff7f7fffffffff7f7g21/7ffff76ff6f6g12/7fffff7e7ff66ef6f6ee",
  "f7fe7f7fffeef6feceg13/7ffeffcff77f7g14/4fffffeeffffd6ffff57f5ffffffffdffdg11/dff4fffff",
  "6ff4fff6f4ff5effff6ef6g127/eg19/7f7ffffffffdffdfdfffff5e6f6f6f6f6g26/dffffff4fff4dcfef",
  "cfffffffcffffeefefeg120/dceffcg12/7efcfe557g15/dfeffff7f7ffd575ff57fffdg21/dffffffff5c",
  "f5g22/cg10/7g10/ddddffffffff55ffff5fdfffe7f6fff7f6ff77f5g20/5ffdfff5cfff4fdcffc7f4g11/",
  "6g15/7ffffecfffeg12/d4fffcfffffdfffffffcfff5d7fff5ffffffddg22/eefffef4fff6dg149/7feeff",
  "ff55ffffffff5ff5ff5ffffffff6ffdf44ffffffff7ff7ffdffdffffffff5g13/5fffffc4ff7feffffff6f",
  "feffffdg12/eeffffdfddg14/cfdg11/ddfdg24/dffdffcfdffdeffcfdcedfffdedg134/eg35/eg24/effe",
  "g20/eg11/eg139/dffdffffffff7ff7fefeg22/dff7fefeg13/dfffff7g19/cdffdg14/dffffffeg20/efe",
  "dffddddfffffffffeffffffcg15/dfddffefffffffddg11/dffddfffffffeffccecfffccffffefeg122/cd",
  "fffcfffffff7fff77cfefeg12/76fffe4ffff5f6f7f6d4f6ff57f7ff67f6fffdfffdffffff7g17/c4fff65",
  "g12/cg16/6cfdff7g12/df5fd4g11/ddf5f57ff7f5fff7f7ddg16/6efff74ef5f7cdf7f75cg250/cffffdg",
  "18/575fffffffffd655ff5fcff5e6fff7f444f5ffffff77f6g26/ddddfdfffffffcffff76f7fffecffeg13",
  "/efcfeg13/dfdfcfffffdfffffffccdfdffddfffffefeg19/dcffcfddffdfcccfeffefffffffffcdfffcff",
  "ffffff77f7ecfcfe5ff5ffffffff5d75fd6feff7effff6fe66f75f7ff57ff7f7g30/ddfdf75ffffffefefe",
  "ffeg11/7fff7eefff7ff7g14/7feff7fff7fffef6g26/7g14/efffff6ff7eefff7ff6feedcffefffffff77",
  "ff7fceffe7f5g10/45ffe6ffff7e6fffef6cff77f5ff7f7fff7g12/7fffff64fff67e7ff6ffdff77fffff6",
  "fffffeffffeg12/effffeg24/effffeg12/effffeg23/eg18/effffedfdffdfffffff7f7f77dffffdfd7ff",
  "ffffff55d7fd7ffff7fffffff5d7f57fd7f5ffffffdddffdffffffdg12/dd7f5d5d7ffddg10/cccffcg12/",
  "ececfefdddffffffffdfddfdffcffdg21/efeddfdg14/cfdffcddddffcccffedcefffffffff"]

/-- Packed bitset 52 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask52 : Nat := sunMask% [
  "g24/7g11/5dffff5ffff5fffff7dffff5dg23/5fffffdffffdg12/5g12/efffeg60/6g17/7g11/eg11/7g2",
  "6/7fffffcff7ff7g14/4fffffeg11/dffdg26/cfffff6ff4fffffdff5fffffeffeg147/7g10/dg10/7f7ff",
  "fff7g28/dffffffdffffdffefffffffffcg154/d57g15/dffffff7f7fff57fffdg35/dff7g56/7dffff7ff",
  "ffff7f7fff7g28/7ffffffdfffffffdfffff5g11/7g39/cfffffffffdg11/7g198/7ffeffff55ffffffff5",
  "fffff5ffffffff6ffdffcg26/7g19/c4ff7feffffff6g26/dfdg15/cfdg11/dffdg36/effeffcfdg140/eg",
  "63/eg172/dffdffffffff7ff7g26/dffffefeg39/cg53/dfdfffffffffeffffffdg46/dfffffffeffeffff",
  "ffceffffefeg122/ddg15/7fdg22/dffff7f6fff7d4feffdfffffeffeg32/cffff7g13/cg16/7fffff7g12",
  "/dffff4g11/ddfdg32/eeffff4ffdffffffff5cg274/777g10/e7fff7ffff7eefffff77ff7fffffffff6g4",
  "5/6f7g143/eg20/efffffeffffefeeeg57/efefeg14/7g12/7g19/7fff7fffeg28/7g14/efffff6ff7ffff",
  "ffff6fefffffeffffffff7ff7ffffffff5g21/eefffef6dff7ffdg27/eeg15/7ffffffeg245/decffcg15/",
  "cffffddffffffffdfdfffffdffdg42/efdffddffdffefeffedeefffffffff"]

/-- Packed bitset 53 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask53 : Nat := sunMask% [
  "g17/7fffffffff7ffffffffdfffffdffff5fffff7dffdf5g24/dfffffdffffdfffff5dfffffdg12/efffeg",
  "11/7g48/effff7g23/7effffeg12/eeffffdeg19/cfff7g16/cffffffeffffd6g34/efffffeffdfffffdff",
  "deffffeeg129/eg19/7g10/dffffdfffff5e6fffef6feg26/dffffff4ffffdffefdfffffffcffffeeg124/",
  "dceffdg15/dffd57g15/dffffff7f7fff57dg38/dff5g33/7g11/dfdg21/7fffff7g35/5fffffffdfff7f5",
  "g11/7g15/7g22/dffffcfffffdfffffffdfff5g36/effffef5ffffdg152/effff55ffffffffdfffffdg13/",
  "6cg26/dg19/c4ffffeffffff7fffffffdg18/dfddg14/cfdg12/dfdg30/cfdfffeffcfdcedfffdg136/eg6",
  "0/effeg32/eg139/dg41/dffffefeg39/cg49/dffddddg16/dg21/eg23/ddfffffffeffcdecfffdg130/dd",
  "fffefffffff7fff7fffeg15/efffefffff7f6fff6d4feffffffffeffeg32/ddfff7g13/cg19/dg19/dcg11",
  "/ddfdf5g11/7g18/eefff7fffdf7fffff7dcg250/dffffdg18/df5fffffffffdfffffdfdff5effff7ffeef",
  "dfffffffff7g26/dffffdg15/7fffeg19/dg35/dfdg35/dfffffdfefcg31/7fffefffff7g10/7fffeffff7",
  "effff6fefef7g47/7fffffffeffffffeg24/7g19/7fff7fffefeg41/efffff6fffefffffff7fffdeg39/ef",
  "fffffefffffeeg33/e4g22/eg365/"]

/-- Packed bitset 54 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask54 : Nat := sunMask% [
  "g189/ef6g23/7fef7fffff7g35/dg41/dg35/dfffffcg11/eg169/5fffff7g37/5fff5feg11/cg131/dg19",
  "/dg75/dfdg45/dfdfffffffffdg25/dg27/5fffffffdfffff4g11/6g39/cfffffffffdg59/7g158/55g76/",
  "c4g40/dg17/dg59/dg204/eg172/dg11/7g29/dffffffeg39/cg55/dfffffffffeffffffeg46/dg17/cfff",
  "ffffeg123/dg45/7fffff7g13/7f6g37/7g13/cg35/dg53/efffffefdfffffffffcg288/7ffffffff7g19/",
  "7f6g45/7g145/dfffffdfffffffffdffffffeg60/dfffffffffefefeg14/7g12/7g19/7fff7g53/6fffeff",
  "fffff6feg14/7g11/5g11/5g23/dg41/dg68/eg17/eg50/dg12/7f7fffffffff7fffffffffddffffffff7g",
  "14/dg41/d7fffdg11/eeg18/dffffddg10/dfffffcffdg44/dffdfffdffffcffffeg10/"]

/-- Packed bitset 55 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask55 : Nat := sunMask% [
  "g47/dfffff7fffffff7fff5g29/dfdfff5g35/7g20/7g30/6f7g19/e7ff7fef7fffff7fffffffffef6fffe",
  "g19/efff7g35/7fdg11/dg11/dg11/dfffefcfffefffffefeg147/7g21/dfffff6g37/4fff5fefffcg13/e",
  "g125/ceg22/5g25/7g35/dfffffffffcf5g33/7g13/dfffffffff5g23/7f5g23/dfff5fffffffdfff7f4g1",
  "1/6g15/7fffffffffeg13/4fffffffffdg13/7g11/dg23/efffef7fff7g153/effff55g76/c4g40/dg17/d",
  "g50/dfffffdfedffffeg199/eg172/dg41/dffffffeg39/cg25/eg29/dfffffffffeffffffeg42/dfffdg1",
  "7/cfffffffeg123/dg11/7fff7fffeg15/eg15/7fffffff7fffffffeg33/6fff7g13/cg71/dg17/efffffe",
  "fdfffffffffcg303/7g15/7g47/7g269/7g16/effffff7g53/6g11/6fffdeg23/7g10/c7g23/7g28/cffff",
  "feg75/eg17/eg50/dg10/7f7g10/d7g34/d7fffffffffdg25/7fff7d7fffdg130/"]

/-- Packed bitset 56 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask56 : Nat := sunMask% [
  "g135/eeef7fffffeffeffff7f7fefeeg14/7fffffffff7f7fee6fffefffefeeg12/efef6fffff7ffffffff",
  "f7ffffffffdfffffffff7eg16/7f7g11/5fffffffff7g12/e7fffdcg18/7ffffc5ffffcffffff5ffffeg13",
  "/dffff6ff6ff7g11/67feff7fffff77ffff67g16/effeffffffffeffffffff7ff77g16/7ffefffffcffeff",
  "ffeg21/7g13/e6fffff7ff7ff7g38/4fefffffd7ffcff7g22/76g10/dfffff77fffd75fffd66g10/eg12/6",
  "g23/6g10/44fffff7ffffeeffdfffffffdfdg34/dg50/dfddffffdg16/cfffffffdfffff7ffffffffdf5cf",
  "fff66ffdf64fffd7dffffffff7f66ffff5fff7g13/eeffffffff7ef6ff7fcfffff4g23/dddfff6g11/dfff",
  "ffefffff6fffffedcfffffffff7ffffffdg10/cg19/6fffffffff6d6g134/effffffeg11/7fffff5fffff7",
  "ffff56fffff6fffff6fffff6fffff7g10/dg30/4feg11/efedg22/cffcg17/ccfffffffffeeg14/cfeg21/",
  "dffdg143/effffdg23/eeffffeeg10/eg17/eeffffcfffffeg23/deg17/effffeffff7677f7f7fffdfdfff",
  "7f777fffffffff6f6fffefef7f67ff5f757fff7f7g22/7efffffffffcfefddfffffffeeffdffffffffdff7",
  "6f7fffffffefffffff67fffffffffd7fdfffefffffffffdf7fffffff7fffeg15/eff7g11/77fffffffff7g",
  "39/efeffffeedg26/dfdfffeg12/effffffeffffffdffcfffffffeg123/dfffffffedffffffff6f7ffffff",
  "fff7f7f7fffffffff6d7fffff7f6fffff7f7fff7f6fffcfefffefeg24/dg15/cfdffffddg14/effeffefff",
  "ffcffcfffcfdg17/dfffffffffdfffffffeffffffffeffeffcfdfffffddffcffffffffeg149/efffffeefe",
  "ffffffffeefffffffefffffdffdffffffffcfffdg13/effeefcffdfffffcffcfffffeffeeg15/efffeffff",
  "feg11/e76ffffe67fffff7ff7777ffffffff7g11/efeg33/6feg149/dfffeffeeffffdfffeeeefffffffee",
  "eeg10/eeefcfefffefffeg13/dfdfffffddffffffffefefeg14/7g12/7g17/7fffff7fff7g41/7fffffff7",
  "g11/7ffffeg14/6g17/effdg14/effefffffdg20/eg23/7g16/eg12/7ffff7g12/7g10/76ffff66g10/7ff",
  "fffe6g11/eg37/ecfcfffffdffff666f7f7fffff7cffefeeefcd74fffe666fffffff6fe6ffdd7g33/6ffff",
  "fff77ffeg21/dfffefef7f7fffffdfffff6f6fff7fffff6f4g19/7f7f7fffefffffffeg11/6fffdfffffff",
  "6g12/"]

/-- Packed bitset 57 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask57 : Nat := sunMask% [
  "g135/eg23/eg29/ef7fffefffffeg17/efffff7g28/7eg16/7g36/effffdcg23/cfffffcg11/eg21/eg15/",
  "7g11/7fffff7g37/7g23/eg49/eg51/cfefffffdg231/dfffffffdg47/efffdfffffff7fffffffff7f6fff",
  "ffdfff7g23/7fffff7fcfffff4g29/7g11/dg11/7fffffffdg57/7f7g159/5g11/7fffff6fffff6fffff6g",
  "16/dg30/4g16/dg22/cg21/dg27/eg21/dg289/dg17/efffffeg53/cg16/dg11/76f7g15/eg11/7fffffef",
  "ffffffffdfffffffff7fffeg31/7fffffffff7g46/eg34/eg161/dg29/7fff7g17/7f6g11/7f6fffffefff",
  "efeg40/cg22/efffffefffffdffffffcg29/dg22/cfdg279/efffffeg12/77g15/777g21/efeg33/efeg14",
  "9/dfffeg12/eefffffffffeeeg11/efffffefffeg19/dg15/efeg16/7g12/7g17/7fffff7g45/7fffffff7",
  "g11/7g19/7g89/7g29/7g17/7g85/ecg12/eg11/7fffefefffed7ffffe6f7fffffff6feffffdg34/6fffff",
  "ff7g41/dfffffff7fff7fffff7f5g19/7f7f7g27/dfffffff7g12/"]

/-- Packed bitset 58 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask58 : Nat := sunMask% [
  "g145/eg39/7fffef6fffefffefeg13/efef7fffff7g28/7g54/effffdcg23/dfffffcg11/eg219/4ffffff",
  "fdg135/dg95/dfdg45/df5fffffffffdg25/5fff7g13/efffffffff7fffff7fdfffff4g29/7g31/cg47/6f",
  "ffffffff7f6g159/5g23/6g11/7g10/dg30/4feg11/effdg22/cg21/cg25/cfeg21/dg247/dg39/dfdg41/",
  "7g35/dfffdg12/dg11/77g28/dffffffeg11/7g11/eg41/7g46/eg28/dfdfffeg29/cfffffffeg123/dg17",
  "/eg33/7fffffff7f7fff7f6fffcfefffefeg40/cg22/eg11/dffffffcg29/dg22/cfdfffffffffcg288/7f",
  "ffffeg22/7g13/eg33/7feg149/dg16/effeg21/efefcfeg29/dfffffffffefefeg14/7g12/7g23/7g45/7",
  "fffffff7g11/7g40/dg23/dg74/7g35/eg17/6g11/eg38/dg24/7fffffffffddffffffff7g14/d7g33/7ff",
  "fffff7g31/efffffffffdg19/cg27/efffffffeg11/efffdfffffffeg12/"]

/-- Packed bitset 59 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask59 : Nat := sunMask% [
  "g123/eg19/efffffffff6f6g33/6e6fffeeffefeeffff7fffeffe6fef7fffff7fffffffffef6eefedfdfff",
  "fffff77g10/77ffff77g28/75dfffffefffedcfffefffffffd7ff6ff5fff5d5ff6dcfffedf5ffefeg123/c",
  "ffeg11/66fffffff7fffff4fff5g16/66g43/6fffff7ff77fffffffefffefffddg22/dfffff55dffff5g10",
  "/7eg17/6g17/7fffff5dfff5fffff46fffff5ffff6fffdfdg83/dffffffdffdfddg21/cecffffffff7ef6f",
  "fffffff5d5dfffc4dff5ff4g20/7g19/eeffff7fff5ef4ff7ddfff7f4g11/6eg14/7f7fffffffef5ffffff",
  "f4f5f6ffdg20/7fdfffffff6fcfefdg13/5ffd5fefffffff7d7fdg133/dg19/effddfffffdfdg26/dffdg1",
  "5/eg16/dfffffccffffdffffffffefcfeg19/efddfdffcfefcg37/cfeeg17/ccfdffdffedeeffeg134/eff",
  "fffffffeg17/dfffffdg12/eg17/efffffcfdfffefeffffffffeg13/eg10/eeg14/77777fffffff7f7fff7",
  "f555g25/77777fff7f7g15/dfff77f5dffffffffddffffdg11/deg10/77g10/77fffcf6g17/67g10/7ffff",
  "feg21/eff7g22/6g33/eeffffeffeg29/efffffeffeffeg26/efffffffeeg122/dg11/7fff7g15/7f5feg1",
  "5/7fffffff7f7fff7f6fffefefffefeg21/6fff7g13/ccg28/cfffffdffeg29/eefcdfefffffeffffdfffe",
  "efeffcddffffddfffcfffffffffeg243/eg21/7fffffffefff7g14/77g13/7f77g10/eg33/7f6fffefeeg2",
  "6/cffdffdffcg22/dfffffefefffffffefeeffffffffdffccfdffdffffdeffdffdffffffffdfecg22/7fff",
  "cfedcf7ffdg20/7ffd5fff6e6fcfeeg29/d7fffffff6fefefffeefffffffff7g12/7g23/7eg23/effffeg2",
  "3/6eg10/6efffcfefffffffff6g11/5fffffffdfff5f4g21/5g25/7fffffcfff7fffffdf4fffff7g11/eg1",
  "1/eefffffeg28/eeg16/eefeffeffefffeg38/dddffffffff7e767ffffffffd5dffefddff4df4g21/d5fff",
  "ffffffcg13/dfffffffff6ddfff7d77ffeg130/"]

/-- Packed bitset 60 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask60 : Nat := sunMask% [
  "g189/6f6fffeg19/efef7fffff7g28/7g48/dg10/dcg23/dfffffcffffdffffffeg175/7g43/efffffffff",
  "7g133/dg95/dfdg45/df5fffffffffdg53/dfffff7fdfffff4g11/6g17/7fffffffffdg11/eg23/7g11/cg",
  "21/dfffffffff7f7g159/dg77/cg15/eg71/efeg19/dg213/efffffeg58/77f7g47/7fff7f7g23/dffffff",
  "fffdffffdg11/dg11/77g35/eg11/7g27/eg25/7g39/eg71/efffffffeg123/dg35/eg15/7fffffff7f7ff",
  "f7f6fffefeg45/ccg34/dg36/dg16/efffffefdfffffdfffcg317/7g47/7feg195/dg60/7g12/7g23/7g53",
  "/7g11/7ffffeg11/7g23/7g98/eg35/eg17/eg50/dg12/7f7fffffffff7fffffffffddg23/d7fffffffffd",
  "g23/7fffffff7g134/"]

/-- Packed bitset 61 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask61 : Nat := sunMask% [
  "g143/eg45/6f7g15/7fffffffffefffffff7g77/dg11/cg11/dg11/dfffffcg11/eg139/6fffffff7g27/6",
  "g61/eg211/dfffffffffdfdg45/7d5fffffffff5g49/7ffffefffffddfff7f6g11/6g15/7f7fffffffef5g",
  "11/6g23/7fffffffff6fcg21/dfffffffff7f7g158/ddg34/dg35/dfffffdcg37/eg49/efeg19/dfffffff",
  "edffffeg199/efffffefdg177/7g10/77g23/6g11/7g53/6g39/eg71/efffffffeg159/eg15/7g15/efffe",
  "feg27/efff7g85/cdg12/dfffffffffeddffffddfffcg275/7g11/7g29/7g47/7f6g39/dg25/dfffffefeg",
  "23/dfdfffffffdg161/7g23/7g53/7g11/7g28/7g35/7g35/7g154/7f7g10/d7fffffffff7g24/d7ffffff",
  "fffdg24/dffff7d7g134/"]

/-- Packed bitset 62 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask62 : Nat := sunMask% [
  "g153/7f7g33/6f7ffffeg20/efffffff7g77/dfffffefffffcg23/d7ffffcffffff7ffffeg139/eg13/eff",
  "fdg79/eg31/dfffffddfffffdg58/dg12/dffffeg99/dfddg32/7g11/5d5dfffc5fff5ff4g51/efdfffddf",
  "ffff7g11/6g15/7g11/5fffffff7fff6g23/7fffffffff6fcfeg19/dfffffffff7fffdg156/ddfffffdfdg",
  "26/dg35/dffffffcg45/efffeg37/efeeg17/ddffffdg171/dg42/cg77/dfdg58/ddfffffffffdg40/77ff",
  "fcf7g29/7fffffeg47/6g39/effeg76/eeg156/dfeg31/efffefeg75/dffffffffeg32/cdfeg20/cddffff",
  "fdfffdg401/cffdffdffcg22/dfffffefeg23/dfdffdffffdfffdffdg154/7g77/7g11/7g28/7fffffffdf",
  "ffff4g21/7g31/dg17/7g83/eg56/7g13/5fffffdfff7g24/d7fffffffffdg24/ddfffff7g134/"]

/-- Packed bitset 63 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask63 : Nat := sunMask% [
  "fffffffd999ffff3b7ff26a7f51195fdfc9cff0f8ff71f85f572e4fffffff541c4f5f694fd888cfffffff5",
  "00c4ff888dfd1085f54085fd5f84f722affff22ffd999dfff337ff2626fffffffcf414fc0f04ffffffffb2",
  "24fffffffc4164fcf655ff898cfffffffc44f6fc8045feba26ff0105fffffffe2a2ff6fa2ffcf8aff7fb3f",
  "fffeeff5fd3ff4fdfff5ff6ff4ff2ff6fa2ffffffff4f9effcfa3ffcfceffffffff4f86ffff82ffdf92ff4",
  "f82ffcfffff6fe6ff6fffffeffeef7ff77ffff66f7ff77f6ff76f6ff66ffff67f6ff66fffffffefffef6ff",
  "76feffeefffffff6ffe6f7ff77feff66f6ff67fefff6f6ff6ff66f6fffcfccf7ff77ffeffef77f77fcfffc",
  "f44f4df46f4ff47f7cfffffffccfccf4ff54fdcfccg13/46f45fedffcff4f57fc4f44feefeffffaaffffaa",
  "ffffbbfffffbffff99ffffc9fffff8fffff8ffffaag11/effffefffffag11/98ffff8cffff88ffff88ffff",
  "f8ffffaaffeaeaffeac9df7f737ff2727f5f535f4f415f46ff5f4af05f53735fffffffc654df5ff1ffcaf8",
  "dfffffff42405f4a4fffc3415f4240ffcff0ffffffff6226ffda8ecf7f377fffffff5155ff4f5d4f40f4ff",
  "4ff45f4fae5fffffff4f144fffffffd8cccfffffff40466f40045fe98cef53155fc0f4cf6226ff6666ffcc",
  "cccf7f777ff66f6f55555fff454f44ff4fd5fd5f47664fffffff44dfff4f654fccccg14/44645fc5444f55",
  "755fc4ff4f766eff62f2ffeafaef7ff37fffffff51f15f4ff14f40ff4f40f05f43f24fffffffcffccf6ff5",
  "4fcaf8efffffff40f35f40f05fc3f04fffffffc2f06f62f3ff6fbfffc98fcf7fbf7ff3ef6f519f5f6fcf4f",
  "5fff4f41ff5g13/45df4fefaf6fcfcfffffffff41ff4f418f5fc18fcf418f7fe3ff6f67ffff6f22ffeaaae",
  "f7f337ffa626ff9115fef5fdf6cf44g19/6e564fffffffeaaeg14/69005ff9884f68f25feaf04f6e66fff3",
  "f7fffafccffff77ffafeeff1f55ffff54ff2f44ff0f4fff3f64ffffffff4fc4ffffdfff8fccffffffff0f6",
  "4ffff45ff1f44ff3f77ff0f44ffafeff6222ffc888ff7fb77g13/4fcf4f40ffcfd1f3fff3224fffffff441",
  "cdf4f214fcccdcfffffff51115f6120ffc1204f40067fc0f04f6a22ff7333ffca88ffff33fff262ff7333f",
  "f4f4fff55f1ffc0f0ff432affffffffcc9fff4f31ffc888ffffffff4402ff4100ffc100ffc888ffe3f2ff6",
  "23fff6262ffc88cffff3bfff2f2ff733fffcf41ffe2f2ff40f0ff4722ffffffff4454ff4f2fffc888fffff",
  "fff4400ff4f10ffc11fffffffffc0f1ff6222ffeaaaffc888cffffffffafaefd999dfcfffcfeafaefc8f8d",
  "fdbbbdffffffffd9ddfcfa9cff8f8cfffffffc888cfdb9fdfe9a8cfc88fdfc8f8cfeeeeff7733fffbbbfff",
  "fbbfff3737f7333ff7f737f73f37ffff3ff73f77fffffff7737ff7f337ffbbfffffffff77777ffffffff3b",
  "37ff3337ff7f77fffffff7636ffc88fcf7f377g13/cfcdcfe2f66f48f65f63266fffffff7f944fcfafcfea",
  "aeefffffff40264f400f5fffffff40f45fcff44fffffff6622ffc98fcfffbbfff26f6f55575fffffff40f2",
  "4fc8ffff4f66ffffffffd5175f4ff34fc88ecfffffff4c02ff40165fd1025f60025fcff24f7222ffffffff",
  "eaaaef7f73ffffffff7333ff6fe36ff2f26f62f27f73737fffffff66f66fef676feaabefffffff73337f62",
  "227fe32fff66667feff26f6a22g122/6226fff888cg13/51115fff494f6ff04f40f65f43224fffffffff14",
  "4f7f33ffcfcfffffffff48204fffffffd1004fc898dfc0f04f6666ffefafffef88ffffbbffffeaefffffff",
  "cff9cfcff8cffffaffcfeecfffffffcf9cdfdfa9cfefefefffffffefaaefcf8fdfcffccfcf88dfcffccfef",
  "aaff62a2ffffffff7fbb7fffffff53135fffffff53f15f62f27ff7f66fffffff5f155fcfa9cfdb99ffffff",
  "ffc2004ff3115fffffffcb98dfc3f44f6222fff222fffbbbfffffffff2627ff3737g10/76ff2f27ff3266g",
  "15/abeffbaaeffffffffaaaeffffffff323fff3227ff3f27ffa22ff7fa2ffcfa8ffff33ffff62ff5ff3ffc",
  "f49ff4ff0ff4ff0ffcf22ffffffff4f5fff4f29ffcf8affffffff6f20ff4f08ffcf2fff6f00ffdff2ff6f2",
  "fff7f32ffcf88cf7f33fffff2effff1df4f61cf4ff0cf6ff5dfff32efffffff4f14cf4f21efcf88cffffff",
  "f6f23efff00dfefa2efcf00ffcff0cf6f22ff66efffebafff7f3ffff26fff511fffcf5fff62ffff62g16/4",
  "41fff4f6fffc88fffffffffc89fff400ffff10fff411fffc0fffff2g123/"]

/-- Packed bitset 64 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask64 : Nat := sunMask% [
  "fffffffd999ffff3b7ff26a7f51195fdfc9cff0f8ff50f85f532a4fffffff541c4f5f294fd888cfffffff5",
  "0084ff888dfd1085f50085fd1f84f722affef22ffd999dfff337ff2626fffffffcf414fc0f04ffffffff32",
  "24fffffffc4144fcf655ff898cfffffffc44f4fc0005fe3226ff0105fffffffe222ff6fa2ffcf8aff7fb3f",
  "fffeaff5f93ff4fdfff4ff6ff4ff2ff4fa2ffffffff4f96ff4fa3ffcfceffffffff4f82ffff82ffcf92ff4",
  "f82ffcfffff6fe6ff6fffffeffeef7ff77ffff66f7ff77f6ff76f6ff66ffff67f6ff66fffffffefffef6ff",
  "76feffeefffffff6ff66f7ff77feff66f6ff67fefff6f6ff6ff66f6fffcfccf7ff77ffeffef77f77fcfffc",
  "f44f45f44f4ff47f74fffffffccfccf4ff54fccfccg13/44f45fcdffcff4f55fc4f44feefeffffaaffffaa",
  "ffffbbfffffbffff99ffffc9fffff8fffff8ffffaag11/effffefffffag11/98ffff88ffff88ffff88ffff",
  "f8ffffaaffeaeaffcac9df7f737ff2727f5f515f4f415f46ff5f42f05f53735fffffff46545f5ff1ffcad8",
  "dfffffff42405f424fffc3415f4240ffcff0ffffffff6226ffc88ccf7f377fffffff5115ff4f554f40f4ff",
  "4ff45f4f265fffffff4f144fffffffc88ccfffffff40044f40045fc98ccf51155fc0f44f6226ff6666ffcc",
  "cccf7f777ff66f6f55555fff454f44ff4f55f55f47664fffffff445fff4f654fccccg14/44445fc5444f55",
  "555fc4ff4f6666ff62f2ffeafaef7ff37fffffff51f15f4ff14f40ff4f40f05f43f24fffffffcffccf4ff1",
  "4fc8f8cfffffff40f15f40f05fc1f04fffffffc0f04f62f3ff6fbfffc98fcf7fbf7ff3ef6f519f5f4fcf4f",
  "4fff4f41ff5g13/45df4f6faf6fcdcfffffffff41ff4f418f5fc18f4f418f5fe3ff6f67ffff6f22ffeaaae",
  "f7f337ffa626f79115f6f5f5f6cf44g19/6c544fffffffeaaag14/69005fe9004f68f05fe8f04f6e66fff3",
  "f7fff8fccffff77ffafeeff1f55ffff54ff0f44ff0f4fff3f64ffffffff4f44ffff5fff8fccffffffff0f4",
  "4ffff45ff1f44ff3f77ff0f44ff2f6ff6222ffc888ff7f337g13/4f4f4f40ff4f51f1fff3224fffffff441",
  "45f4f214fcccdcfffffff51115f4100ffc1004f40005fc0f04f6222ff7333ffc888ffff33fff262ff7333f",
  "f4f4fff51f1ff40f0ff4322ffffffffcc9fff4f31ffc888ffffffff4000ff4100ffc100ffc888ffe3f2ff6",
  "23fff6222ffc888ffff33fff2f2ff733fff4f41ff62f2ff40f0ff4322ffffffff4454ff4f2fffc888fffff",
  "fff4000ff4f10ffc11fffffffffc0f1ff6222ffeaaaffc888cffffffffafaefd999dfcfffcfeafaefc8f8d",
  "fdbbbdfffffffdd9ddfcfa9cff8f8cfffffffc888cfd99fdfc988cfc88fdfc8f8cfeeeeff7333fffbbbfff",
  "fbbfff3737f7333ff7f737f73f37ffff3ff73f37fffffff77377f7f337ffbbbffffffff77777ffffffff33",
  "37ff3337ff7f77fffffff6236ffc88fcf7f377g13/cfcdcf62f66f40f45f43264fffffff4f144fcfadcfea",
  "aeefffffff40044f400f5fffffff40f45fcff44fffffff6222ffc88fcfffbbfff26f6f55575fffffff40f2",
  "4fc8ffff4f66ffffffff55175f4ff34fc88acfffffff4002ff40125fc1025f40025fcff24f6222ffffffff",
  "eaaaef7f337fffffff7333ff6f636ff2f26f62f27f73337fffffff66366f6f676feaabefffffff73337f62",
  "227fe32fff66667feff26f6222g122/6222fff888cg13/51115fff414f4ff04f40f05f43224fffffffff14",
  "4f7f33ffcfcfffffffff40004fffffffc1004fc898dfc0f04f6666ffefafffcf88ffffbbffffeaefffffff",
  "cff9cfcff8cfeffaffcfeecfffffffcf9cdfcfa9cfefefefffffffefaaefcf8fdfcff8cfcf88dfcff8cfef",
  "aaff6222ffffffff7f337fffffff53115fffffff53f15f62f27ff7f64fffffff5f155fcfa9cfdb99ffffff",
  "ff42004ff3115fffffffcb98dfc3f04f6222fff222fffbbbfffffffff2627ff3337g10/76ff2f27ff3226g",
  "15/abeffaaaeffffffffaaaeffffffff323fff3227ff3f27ff222ff6f22ffcf88ff7f33ffff62ff5ff1ff4",
  "f41ff4ff0ff4ff0ff4f22ffffffff4f5fff4f21ffcf88ffffffff4f00ff4f00ffcf0fff4f00ffcff0ff6f2",
  "fff6f32ffcf88cf7f33fffff2effff1df4f41cf4ff0cf4ff5dfff32efffffff4f14cf4f21cfcf88cffffff",
  "f6f23efff00dfef22ef4f00ffcff0cf6f22ff666fffeaafff7f3ffff26fff511fff4f5fff62ffff62g16/4",
  "41fff4f6fffc88fffffffffc89fff400ffff10fff411fffc0fffff2g123/"]

/-- Packed bitset 65 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask65 : Nat := sunMask% [
  "g15/7f7g25/7fff5f7g23/dfffdg17/dfdfff5fdfff5g15/6g13/7g20/7ff7g27/6f7g14/66f6feeff7fff",
  "ff6ffe7f7fffffffe6ffff6g11/7g11/7g11/7fffff6fffff6feg51/efefffefffff6g125/6g11/7fff7ff",
  "fffff7g15/df5fffff6fffeg19/dfffdg13/4fff5fefffcfffffffefffffeg125/efeg21/5f7g15/ceffff",
  "7f7g34/eefffffffffdf7g21/76g10/7fff7fffffff7dg11/cffffffff7f7g24/dg11/eff7f74g10/7fff7",
  "fffffff76g16/7fffffffffeg13/4fffcfdfff5f6fffeg13/7fff6fdg23/efffef5fff5fefffff7g145/ef",
  "fff5g59/7g17/deffff7g10/6g11/7f7fffffefeffdg10/6cg52/7dffdfffffcf6cffffeeg131/67g33/54",
  "ffcfd5g24/6f6ffdffdffffffff7ff7f75g10/5c6f7fdeffff7e7g124/6eg21/77g10/e6ffff44ffff6feg",
  "15/7fefffddg11/6efff4fffffeg11/c4ffff76g26/efddg10/eeffffccffdg23/effdffdg13/dfffdffff",
  "fcffeefdfccffffeeg124/767fffffffff7fff7g19/e6ff6f7eff7f6f7feg15/efeg14/e6f6fc4g10/ddff",
  "5fcg11/6f6g17/eg15/5fff5fcfffff6g17/7fff7fdg17/6fff7fff7f7f6f6f5fcfffff7f7g244/66g22/5",
  "7g13/eff5ff5fffffeg15/7g16/eg12/7f5g14/67fffeg35/dfffeg27/efeg19/dfffdfdfffdfcfefdg158",
  "/77g19/7fff6feg32/effeg15/6g10/e7fffffeg11/7g21/4g11/ef6g15/7f6fffdg17/4fffffef7fff6f6",
  "g11/7g362/"]

/-- Packed bitset 66 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask66 : Nat := sunMask% [
  "g17/7g29/df7g45/dfffff5fffff7g15/7g13/7g23/7g27/6f7g15/efffefff7fffffefff7fffffffffeff",
  "fff6g11/7g11/7g23/eg59/efffffeg149/7g15/dfffffff6fffeg19/dfffdg13/4fffffffffcfffffffef",
  "ffffeg125/eg23/5f7g21/7f7g47/7g21/7g11/7g11/7dg22/7g24/dg17/dg10/7g29/7g27/cfffffdg25/",
  "dg27/eg159/effffdg77/dg41/dg64/7fffffffffdf6fffffeg171/eg27/eg207/effffffdffffefeg21/d",
  "dg12/efffcg17/cdg34/dg18/dg29/dg16/dg17/dg131/7g11/7fff7g19/efff6fffffff6fffeg15/efeg1",
  "5/efffcg11/dfff7g13/ef7g17/eg19/dg29/7fdg17/efff7fff7f7fffff7fcg253/7g22/d7g13/effdffd",
  "fffffeg15/7g31/5g15/7fffeg35/dfffeg29/eg19/dfffdfffffdfcfeg161/7g23/7g53/6g11/7g51/eg4",
  "1/4g11/6g376/"]

/-- Packed bitset 67 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask67 : Nat := sunMask% [
  "g17/7g29/7g59/7g145/7g11/7g83/efffff6g141/7g23/dfffffff6fffeg19/dfffdg13/4g23/eg149/5f",
  "7g109/7ffffffffdg11/dg10/7g24/dg17/dg10/7fff7fffffff7g17/7g27/cfffff5f6fffeg17/6fdg192",
  "/dg77/dg36/effffdg10/7dg52/7g185/7fffeg27/efeg19/7g13/6g11/7g147/7g11/effffffdffff6feg",
  "17/efffddg12/efff4g17/cdffff7g29/dg18/dg29/dg16/dg13/efffdg221/ddg10/ddg86/7g19/6fff7f",
  "ffffff6f6f7fcg277/7g19/7g69/7g39/dg65/cg241/eg63/ef6g39/6g11/6f7g374/"]

/-- Packed bitset 68 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask68 : Nat := sunMask% [
  "g17/7g77/dfdfff5fdfff7g29/7g51/ef7g15/6fffffff7fffffefff7fffffffffeg17/7g11/7g25/eg51/",
  "efefffefffffeg137/7fff7fffffff7g27/eg19/dfffdg17/5fefffcg13/eg149/7g61/efffffffffdf7g4",
  "5/7dg47/dg17/dg10/7g29/7fffffffffeg13/4g29/7fff6fdg23/efffef5fff7feg151/effffdg77/deg3",
  "5/efeg68/dffdfffffcfedg204/effffdffdg14/dg172/7g11/eg13/eg15/7g41/edffff7g41/eg71/efff",
  "ffeg141/7g19/eg31/eg17/7g15/dfff7g83/7fdg21/7fff7f7fef7f7fcg277/7g25/eg47/dg15/7g39/dg",
  "31/efeg23/dfdfffdfdg163/7g23/7g53/6g11/7g39/cg59/efffffeg376/"]

/-- Packed bitset 69 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask69 : Nat := sunMask% [
  "g15/7f7g89/7g99/7g17/7g10/7g16/7g11/7g25/eg57/efffffeg141/7g59/dg17/5g19/eg270/dg47/dg",
  "17/5g10/7g11/77g16/7g27/cg25/7fff6fdg33/5g153/effff5g77/dfffff7g30/efeg257/cg27/efefff",
  "ffdg27/7g11/7g147/77g10/eg13/eg15/7feg17/eg21/c5ffff77g26/eg47/eg185/7g23/6g29/eg15/7f",
  "fff5g10/ddff5g83/7fdg21/7fffffff6f6f5fcg276/dg14/eg115/dfffeg27/efeg23/dg171/7g23/7g53",
  "/6g51/5g13/6g21/dg29/6f6g11/7g362/"]

/-- Packed bitset 70 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask70 : Nat := sunMask% [
  "g15/7f7g29/7g19/7feg33/7fff7fffff6g13/ddffdfff7g25/dg32/dg10/d77fffdfffdffffffff57fdff",
  "ffffff7g10/efefff7g37/eg33/7feg15/efffffefffff6g141/7fffffeg13/dfffdff7g22/5fff6fddffd",
  "g13/57ff5g13/e7ff6feg209/dg51/7ffffffffdg10/eg11/6g24/dg10/7fff6f65ff7fffffff7fffffedf",
  "fef67g11/dffdf7fff7g19/cfffcff5ff5f4g17/5fffffdg17/67g11/5ff5ff7ff6g55/cg21/eg41/eg13/",
  "cdeg16/dg10/dffffff7g28/dg11/77ffff55g11/5ffffe7g16/efeg11/efeffdffdfffffffefffcg49/7g",
  "39/dg29/dg32/dffdg11/eg23/eg13/cfefff7g23/cfffcfffffffffeg15/dfefcfffffdfffffff5f7fff6",
  "g13/6fffdfffdf6f7g129/cdeg27/effffff5ffff7g17/5fefffddg10/77efff4g17/c5ffffeg11/dfeg13",
  "/efdfffdg14/dffdfdg17/dffffffdffdg13/dfffdffffffffdffdfdfffeg55/7g17/7g36/77f7g19/dg83",
  "/d5g10/ddg22/cfefdg55/5fff5fffffdfffffff5fffff4fff5fffffff6f6fdfcfff5g13/efefff7f7g35/",
  "7g17/efeg13/777f7f77ff7fffffff676f7fefff6feg251/efeg27/efffefffffffefeg17/efcg19/efffd",
  "fffffffeg157/eg47/efeg15/eg17/eg21/cfeg15/dg11/dg11/cf6g15/dfffffdg11/7f6fff4g11/6ffff",
  "fdfffffeg364/"]

/-- Packed bitset 71 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask71 : Nat := sunMask% [
  "g47/7g55/7g31/7g71/7g41/eg41/eg57/efffff6g141/7g53/eg19/5g23/eg261/7ffffffffdg22/7g42/",
  "dg10/7ffffffdffff6g15/df7g33/5f7g54/dg144/eg16/dg65/dg11/dffffeg31/efeg67/7g199/eg17/e",
  "feg15/7fff7g13/6fffffffff7f7g166/dffff7g19/eg21/4g17/cdffffeg13/eg159/7g55/7f7g103/ddg",
  "10/ddg24/eg61/dg19/4fff5fffffff6f6fdfcg421/eg17/eg33/eg157/eg83/eg65/6g35/7fff6g11/6g3",
  "76/"]

/-- Packed bitset 72 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask72 : Nat := sunMask% [
  "g47/7g55/7fffffffff7g133/efeg41/eg205/7g53/eg19/5g294/dg65/dg17/dffeg14/dffff7fff7g26/",
  "dff5f5g41/6g12/dg143/dg17/dg64/7dg11/dg146/dg115/cfeg59/efcg13/dfffff6g13/eg141/cdeg34",
  "/dffff7g19/eg21/4g18/dg16/dfeg15/dfffdg14/dffdfdg45/dffffffffdffdg61/7g57/7g103/ddg10/",
  "ddg22/cfeg61/dg13/dfffff4fff5fffffff6fefffffff7g13/efefff7g55/efeg17/7f7fff7fffffff7fe",
  "f7fffff6g253/efeg41/eg17/eg191/eg47/efeg57/eg41/eg428/"]

/-- Packed bitset 73 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask73 : Nat := sunMask% [
  "g113/eg92/77g28/7g54/eg63/6g191/7fffefffffdg14/7ff5g19/eg270/dg22/6g24/dg17/5g17/dffff",
  "67g40/cfffcg25/7fffffdg33/dfffffeg152/dg59/7fffffdg11/dfffff7g286/dfffcfffffffffeg17/e",
  "fefffffdfffffffff7g17/efffffffff7f7g159/eg11/7g17/7feg16/7eg22/5ffffeg27/eg89/eg218/5g",
  "10/ddg92/dg17/7fffffffefefffffff7g435/efeg23/dg165/eg65/eg69/dg11/ef6g21/dg29/eg376/"]

/-- Packed bitset 74 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask74 : Nat := sunMask% [
  "g127/ddg77/7g17/dg22/efeg41/eg51/eg203/7g24/7g293/dg65/7g17/dg76/7g179/ddg17/dg59/7fff",
  "ff5g11/dg262/cfeg59/eg35/eg141/cdg58/7feg16/7g23/5g196/7g179/cfeg57/7g35/efeg21/efeg59",
  "/eg16/7g16/efeg263/eg41/eg17/eg191/eg105/cg17/dg23/efeg51/eg376/"]

/-- Packed bitset 75 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask75 : Nat := sunMask% [
  "g15/7f7g16/dcffffcg20/7ddc4f7f7f7g16/c5ffdfddfdd5d5ffd7f7ffffddf7f7g18/77fffffefffffff",
  "ff555ffff7g28/677fffdeg10/4f7fffffffeff76fff5fffffffffe7e7g14/7ff7ffffefff7fdfff7fdfff",
  "7ff7g10/e7ffffffff6fdfffffefffefcg11/dg11/d7ffefcfffffffffefeg138/77fffffff77f7ffefffc",
  "g16/7ffffffffedffff7fff7fffffdg17/dffdffcff5ff7fffffffeg38/dfffffcg11/eg11/effffeg18/c",
  "g11/dffffeffffffdffffeg15/7f777g13/7f777g31/7ff7g16/5dfffffffff7777g10/dg33/d55ff6f5df",
  "f4ff4g11/effffffff6f5effffffffddfeg10/4ffffdfdffeddfff5f7fffffffff6f67g14/7f7fffffefef",
  "5ff7ffff47ff6g23/6fdfffff676fcfceg18/dfffffff5f7f7fffffdg147/efefdddfffefcfcg25/edffcf",
  "ffefefcfeg13/dfffffffcddfeffdcg35/efefffffffefffdfeffeg23/eefffffffefeeg17/ddffffdcfed",
  "g186/e6g10/deffff67effdcfdfffffffff5fdffffffff577dfff7g11/67g22/eg11/dg17/eefffffffffd",
  "dg11/eeg10/cefffdfdffffffffddcg29/7fffffffff777fffcf6fffeff7g10/67ffffffff657fff7feg17",
  "/6g22/df7ff7767g38/eg38/eg10/eg27/efeg137/7f7g15/efdfeg31/efffefeg11/7f7ffdg10/d5ff7ff",
  "fffdg31/77f7ffffffff7ff6g10/7g10/57f7ffff77fcdfeg10/5effffffffd55f7f655f7fdfff7f7777g2",
  "66/dfddffffcfcg16/eg35/cdfffffffddddcg15/eg23/efffffffffdffdffdffcg22/dcffffefefffeg19",
  "/dfdffdffdfdfffdffddg153/77g11/7g10/66g22/eeg10/eefffffffff7f7fff76ffffff77fff77g29/7f",
  "fdffdff4ff4g20/6fffff7fffffcffeg11/cfffffdffefffff6ffffffff7ff6g137/7f7fffffefff7d5fff",
  "ff5fff7g24/d5fffffffffdg13/dffffdfffffd5fff5d7fffddg129/"]

/-- Packed bitset 76 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask76 : Nat := sunMask% [
  "g15/7f7g43/7fff7g31/df7f7fffff7g29/7g51/ef7g15/6fffffffffefffffff7fffffffffeg17/7fffff",
  "ffefff7g26/7ffffffff7fffffffeg30/7ffefefffffffffeg141/7fffffff7ff7g23/7g42/dfffffcg13/",
  "eg137/7f7f7g70/dg10/77g45/d75g11/5g20/7f7g23/6ffffffdfffdffff7f7g11/7g15/7f7fffffefeg1",
  "3/6g23/7ffffffff76fdg21/dfffffff5f7f7g153/effffdg71/dfffffdeg35/efeg70/ddffffdcfedg186",
  "/eg17/effffdg190/777fffffffffeff7g10/67ffffffff7f7fff7feg17/6g22/df7ff7f7g39/eg217/7f7",
  "g19/eg31/eg17/7g15/dfff7g85/dg35/dg348/dffdg39/eg15/dffdg28/efeg23/dfdffdffdfffffdffdg",
  "154/77g22/7g48/7ffff6ffffff7ffff7g30/7ffffffffcff5g47/dfffffdffefffffeffffffff7g140/7f",
  "7fffffeffffd7g35/7fffffffffdg24/d7fff5d7g134/"]

/-- Packed bitset 77 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask77 : Nat := sunMask% [
  "g15/7f7g43/7fff7g41/7g28/7g23/7g29/7g16/7g17/7g10/7g16/7ff7ffffffff7g26/7ffffffff6g41/",
  "eg11/eg140/77g34/7ffffffffefffff7fffffffffdg17/dg19/eg212/dg57/df5g11/5g20/6g12/dg17/d",
  "g10/7g11/6g17/7fffffffffeg13/6g23/6fffffffffefdg29/5fff7fffffdg147/efffddg34/eg11/dg30",
  "/dg36/efeg41/eg29/dfffffffedg204/efeffdffdg11/dg175/77g10/eff7g11/7ffffffff67ffff7feg1",
  "7/eg22/dffff77g260/7g69/7f7ffdg10/ddff7fffffdg69/7f7ffff7ffdg29/6f7f7fdfff7g435/efeg23",
  "/dg171/77g22/7g35/eg17/6ffffff77g34/7ffffffff4ff5g32/dg14/dg14/6ffffffff7g140/7f7fffff",
  "eg41/7fffffffffdg29/5d7fffddg129/"]

/-- Packed bitset 78 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask78 : Nat := sunMask% [
  "g61/7fdg41/7fffffffff7g20/7ffffffefffffffff777ffff7g28/67fffffeg10/6f7g10/7ffff7ffffff",
  "fffefeg15/7g11/7fffff7g29/6fdfffffeg17/dg12/7ffefcfffffffffefeg138/7ffffffff7ff7ffefff",
  "eg25/edg52/eg38/dfffffdg47/eg23/dffffeg33/7f777g31/7ff7g28/77g45/d55ffff5fff4ff4g20/6g",
  "25/4ffffffdffffffff5f7g11/6g15/7fffffffffef5fffffff6fff6g23/6fffffffffefcfeeg18/dfffff",
  "ffdf7fffffffdg149/efdddfffffdg27/edffcfffffffcfeg28/dcg37/efffffffeg32/eefffffffefeeg1",
  "7/ddfffffffedg198/defffffffffdcg41/eg35/dg28/dg24/dffffffdffffffffdddg39/777fffcf6g27/",
  "6f7fff7feg17/6g22/dffff7f6g78/eg10/eg29/eg155/efffeg31/efffefeg27/ddffffffffdg79/cdfeg",
  "10/deg20/dg338/eg65/dg28/dcffffefeg23/dfffffffffdffffffddg153/7g60/eg16/6g11/7g30/7fff",
  "ffdfffff4g47/efffffdg17/7g140/7g11/7d5fffffdfff7g24/d5fffffffffdg13/dg11/7fffdd7g134/"]

/-- Packed bitset 79 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask79 : Nat := sunMask% [
  "g61/7fffff7g49/7g35/75g35/7g16/7g12/7g44/7fffff7g29/6g38/7ffeg11/eg155/efffeg25/efffff",
  "7fffffffffdg17/dg19/eg38/dfffffdg47/dg23/dg38/7f777g63/77g11/dg33/df5g11/dg20/6g12/dg1",
  "2/effffffdg46/efef5ff7ffffffffeg23/6ffffffff7efdg21/dfffffffdfffffffffdg147/efffddg34/",
  "eg11/dg30/deg324/7fffdg12/7g10/777g16/7g89/eg15/ddeg39/777fffef6fffeg23/6f7fff7feg17/6",
  "g22/dffff7f7g345/ddg88/dg35/dg404/dg34/efeg23/dg16/ddg153/77g58/eg10/7f7g16/7g33/dffdf",
  "fcffdg20/6g26/dg14/effffffff7g190/7g35/7fffddg135/"]

/-- Packed bitset 80 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask80 : Nat := sunMask% [
  "g35/eg13/7g11/7ffeff7g26/eg17/eeg37/dff5fffffddg28/7fffffdfffffffff7g20/dffffffff7g28/",
  "dfffff5fffffdffeg11/7ffffffff6fffffeg35/cg11/6g38/77g16/7g36/7g23/7g37/efffeg14/7f7fff",
  "fffffefffff6fffefffffdg17/dg19/eg165/dg31/dg14/dg23/5g33/dfdg11/cffffffff7g11/effeg11/",
  "dfffffffff7fffffffcg15/5ffff67g24/efffdffdffffefffcfffcg19/6fffff6fe7efdffdg26/dfffdff",
  "fffcg147/efffddffffefeg27/efffffefefffdg18/dg11/dg10/eg158/dfffffddg22/efffffffffdffdg",
  "11/cg20/dfceg47/cffffffff7f7g16/e7effdffdffffffff7ffdffffeg10/efffffffdg27/eeg14/dg23/",
  "eg25/effffdfcg17/effeg35/efefffeg11/77f7ffffffff67ffff6feg16/7eg22/5ffffeg26/eg89/eg21",
  "6/dffdg10/ddffdg61/7g17/6ff7ffdfffdg16/effffffffefefdffffe6g46/eg28/efeg22/eg17/eeg280",
  "/deg28/effffefeg23/dg165/eg19/eg45/eg24/77g31/dfffffdfffffdffdg20/6fffffefffffdg14/dg1",
  "4/effffffff6g148/efffffffffdg35/7feg22/dg10/ddfffffdg129/"]

/-- Packed bitset 81 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask81 : Nat := sunMask% [
  "g61/7fffff7g128/dfffffffff7g29/7g55/7ffffffff6g41/eg11/eg185/efffff7fffefffffdg17/dg19",
  "/eg212/dg23/dg33/dg13/dffffffff7g11/eg14/dg33/dffff67g40/cfffcg19/6fffff7ffffffffdg36/",
  "dg147/efffddg34/eg11/dg30/dg176/dg32/dffdg11/cg71/cg10/7g16/efefffffdg11/dg15/eg171/eg",
  "11/7ff7ffffffff67ffff7feg16/7eg22/5g341/dg10/ddg88/dfffdg25/efefffffff7g435/efeg23/dg2",
  "31/eg24/77g43/dffdg20/6g11/dg29/effffffff7g148/eg45/7feg22/dg10/ddfffffdg129/"]

/-- Packed bitset 82 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask82 : Nat := sunMask% [
  "g67/7g128/dfffffffff7g85/7ffffffff6fffffeg35/eg522/dg34/eg48/5g70/6fffff6ffffffffdg188",
  "/ddg34/efffffefefffdg18/dg11/dg209/dg37/dg59/7g16/eg35/eg35/eg39/eg30/dg76/7ff7fffffff",
  "f67ffff6feg16/7eg22/5g436/6fffffdg115/eg359/eg282/7g74/efffffdg29/effffffff7g367/"]

/-- Packed bitset 83 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask83 : Nat := sunMask% [
  "g67/7g86/5g35/7g15/7g29/7g34/7g29/6g41/eg11/eg155/efffeg25/efffff7fffefffffdg17/dg19/e",
  "g236/5g68/eg53/6g25/efffdg11/eg23/6fffffffe7efdg29/dfffffffffdg147/efffddffffefeg27/ef",
  "ffffffefffdg30/dg209/dffdg11/cg20/dg79/7fffdg30/eg35/eg65/eg63/efefffeg23/6fffff7feg16",
  "/7eg22/dg341/dg10/ddg88/dg440/deg33/efeg23/dg256/77g37/dfffffdffdg47/dg14/effffffff7g1",
  "94/7g24/dg10/ddfffffdg129/"]

/-- Packed bitset 84 in the quad geo6r04pos z certificate. -/
noncomputable def certificateQuadGeo6R04PosZMask84 : Nat := sunMask% [
  "g67/7g83/dff5fffffdg35/dg68/dfffff5fffffdg23/6fffffeg35/eg449/dg38/5g68/effeg45/7g30/e",
  "fffdg35/6ffffffff7ffdffdg26/dg161/ddffffffeg27/efffffefffffdg30/dg175/dg23/efffffffffd",
  "g35/dfdg81/dg11/7g18/eg35/eg39/eg25/eg69/eg23/67ffff6g18/7eg22/5g31/eg404/6ff7ffdg440/",
  "dg29/eg287/7g119/7g158/dg35/7g24/dg17/dg129/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R04PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R04PosZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R04PosZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R04PosZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R04PosZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R04PosZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R04PosZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R04PosZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R04PosZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R04PosZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R04PosZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R04PosZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R04PosZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R04PosZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R04PosZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R04PosZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R04PosZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R04PosZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R04PosZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R04PosZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R04PosZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R04PosZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R04PosZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R04PosZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R04PosZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R04PosZMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R04PosZMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R04PosZMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R04PosZMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R04PosZMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R04PosZMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R04PosZMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R04PosZMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R04PosZMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R04PosZMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R04PosZMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R04PosZMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R04PosZMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R04PosZMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R04PosZMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R04PosZMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R04PosZMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R04PosZMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R04PosZMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R04PosZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R04PosZMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R04PosZMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R04PosZMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R04PosZMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R04PosZMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R04PosZMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R04PosZMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R04PosZMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R04PosZMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R04PosZMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R04PosZMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R04PosZMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R04PosZMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R04PosZMask58
private noncomputable def m57 : Nat := (sunMask% ["g3600/"])
private noncomputable def m58 : Nat := (sunMask% ["g3600/"])
private noncomputable def m59 : Nat := certificateQuadGeo6R04PosZMask59
private noncomputable def m60 : Nat := certificateQuadGeo6R04PosZMask60
private noncomputable def m61 : Nat := certificateQuadGeo6R04PosZMask61
private noncomputable def m62 : Nat := (sunMask% ["g3600/"])
private noncomputable def m63 : Nat := certificateQuadGeo6R04PosZMask62
private noncomputable def m64 : Nat := certificateQuadGeo6R04PosZMask63
private noncomputable def m64c0 : Nat := certificateQuadGeo6R04PosZMask64
private noncomputable def m65 : Nat := certificateQuadGeo6R04PosZMask65
private noncomputable def m66 : Nat := certificateQuadGeo6R04PosZMask66
private noncomputable def m67 : Nat := certificateQuadGeo6R04PosZMask67
private noncomputable def m68 : Nat := certificateQuadGeo6R04PosZMask68
private noncomputable def m69 : Nat := certificateQuadGeo6R04PosZMask69
private noncomputable def m70 : Nat := certificateQuadGeo6R04PosZMask70
private noncomputable def m71 : Nat := certificateQuadGeo6R04PosZMask71
private noncomputable def m72 : Nat := certificateQuadGeo6R04PosZMask72
private noncomputable def m73 : Nat := certificateQuadGeo6R04PosZMask73
private noncomputable def m74 : Nat := certificateQuadGeo6R04PosZMask74
private noncomputable def m75 : Nat := certificateQuadGeo6R04PosZMask75
private noncomputable def m76 : Nat := certificateQuadGeo6R04PosZMask76
private noncomputable def m77 : Nat := certificateQuadGeo6R04PosZMask77
private noncomputable def m78 : Nat := certificateQuadGeo6R04PosZMask78
private noncomputable def m79 : Nat := certificateQuadGeo6R04PosZMask79
private noncomputable def m80 : Nat := certificateQuadGeo6R04PosZMask80
private noncomputable def m81 : Nat := certificateQuadGeo6R04PosZMask81
private noncomputable def m82 : Nat := certificateQuadGeo6R04PosZMask82
private noncomputable def m83 : Nat := certificateQuadGeo6R04PosZMask83
private noncomputable def m84 : Nat := certificateQuadGeo6R04PosZMask84

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [88362, 50681, 54796, 9122, 27482, 127017, 102339, 127056, 75568, 75622, 164326, 27929, 63204,
    130261, 170270, 30005, 54968, 34760, 246913, 235479, 54894, 119876, 75841, 40855, 127085,
    118890, 111520, 119925, 111877, 80262, 23213, 127295, 261604, 9463, 85429, 104133, 63193,
    76198, 63303, 27672, 88851, 88665, 232542, 91641, 102384, 63458, 225676, 9956, 197621, 338649,
    134136, 153116, 120048, 109621, 9558, 63751, 76018, 158899, 296673, 242901, 100706, 236554,
    153542, 63576, 242893, 215061, 279719, 23844, 1651, 221467, 88461, 80566, 113796, 50405,
    120285, 183191, 38521, 120357, 23420, 83619, 223560, 314635, 28130, 23713, 34902, 164193,
    10658, 31818, 100905, 134883, 250934, 127601, 302237, 10530, 80434, 50921, 10304, 229977,
    104326, 161558, 55431, 129977, 28721, 1630, 55463, 64100, 183839, 104924, 249223, 131121,
    30166, 241172, 104475, 188703, 127709, 89708, 55589, 76258, 240883, 1556, 221780, 159320,
    105083, 120597, 104429, 64502, 234837, 188680, 137618, 1714, 109908, 211044, 12185, 165492,
    266384, 181527, 220172, 185206, 181469, 219713, 11492, 236829, 28820, 118920, 184149, 294853,
    276284, 176754, 120665, 147282, 101576, 42119, 262213, 200198, 38986, 230874, 340149, 173258,
    48569, 24542, 112177, 120635, 49663, 144473, 164834, 159402, 65144, 138364, 312999, 302187,
    156071, 200210, 265353, 185875, 114310, 332940, 261837, 28012, 196216, 154283, 2548, 48692,
    147320, 11921, 263333, 243168, 311897, 263345, 236775, 56639, 28409, 176444, 156017, 225722,
    321442, 31846, 80658, 12238, 215327, 48658, 181506, 121118, 92255, 348188, 307431, 93663,
    115074, 138102, 290884, 177306, 176890, 39439, 32388, 171334, 2905, 93909, 132466, 109962,
    181802, 48819, 154381, 238129, 148173, 4102, 106499, 53236, 51634, 115493, 148221, 105801,
    32083, 122818, 145740, 29386, 203465, 195540, 58613, 78799, 176744, 93466, 68907, 102839,
    87152, 247486, 102929, 14230, 105127, 177268, 78268, 147859, 185985, 176879, 33962, 252914,
    261916, 303134, 102224, 222545, 235085, 185709, 155115, 243559, 232856, 185726, 43808, 81447,
    57350, 226592, 338079, 177329, 32041, 261922, 191939, 203347, 24615, 278706, 166353, 215864,
    66948, 166870, 237971, 173520, 68097, 210000, 156300, 29229, 293917, 81467, 12758, 177403,
    263412, 290964, 171546, 282502, 297717, 38081, 68209, 36432, 43632, 89824, 226678, 85709,
    170491, 36468, 34402, 166563, 13911, 171671, 42981, 172901, 148198, 173996, 112939, 263498,
    136320, 136755, 68425, 29372, 106810, 160684, 68458, 67442, 77792, 105832, 262721, 173665,
    59076, 198131, 127962, 103637, 67540, 135382, 25052, 138345, 156574, 135117, 203742, 242326,
    164046, 144711, 253018, 163458, 138081, 32305, 235071, 40514, 215788, 176607, 236908, 251793,
    138565, 57383, 258805, 166329, 128487, 243819, 114654, 106321, 2944, 173567, 145715, 166941,
    152242, 101357, 66311, 87655, 14948, 165870, 106648, 216109, 172912, 114898, 78725, 32568,
    110333, 171720, 310538, 251542, 289303, 261755, 77927, 351343, 156692, 336377, 256393, 303917,
    319197, 110353, 344024, 311934, 110411, 340448, 275919, 342764, 156920, 69374, 190379, 4942,
    186340, 159896, 285429, 111733, 267771, 253628, 148574, 350040, 116001, 210915, 340489,
    177957, 244149, 330400, 139559, 44034, 287441, 49049, 171735, 345802, 84465, 349896, 16084,
    204147, 346237, 259155, 336195, 353020, 178103, 307700, 244298, 90617, 276634, 278774, 223884,
    211181, 291215, 216639, 5377, 291258, 253834, 266172, 148930, 309230, 87874, 350110, 295373,
    16753, 193017, 70408, 332011, 100511]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [167586, 167630, 322201, 315402, 227819, 167673, 149307, 157120, 332585, 272666, 160009, 208219,
    175975, 157207, 315425, 149404, 26204, 32786, 99845, 291466, 212351, 163826, 295050, 5946,
    352215, 186761, 344097, 247898, 291522, 190652, 333957, 340524, 305327, 251264, 70961, 336552,
    32908, 251297, 357376, 232211, 254216, 149639, 333450, 71109, 327737, 271518, 17481, 230149,
    103189, 228088, 249788, 284664, 347252, 210399, 307863, 310568, 357396, 103667, 102020,
    273568, 71484, 187073, 6533, 26380, 268415, 306031, 233726, 225334, 157666, 178960, 134704,
    53677, 357416, 261095, 355540, 324326, 217456, 17963, 214530, 341959, 7322, 239151, 349536,
    124162, 45806, 270758, 345186, 354903, 356487, 305485, 272569, 189573, 212762, 45960, 355112,
    357433, 245103, 176058, 174608, 245130, 353806, 7477, 60058, 283559, 132975, 261348, 84923,
    128920, 168438, 268676, 348065, 7749, 347856, 18372, 217830, 29561, 72556, 236640, 237016,
    343488, 329073, 107807, 299076, 352150, 208691, 62203, 308342, 237028, 129821, 326913, 326942,
    308354, 343564, 293504, 250651, 62313, 338443, 312573, 237561, 311070, 189852, 189859, 205431,
    347161, 230984, 20921, 199538, 20994, 21037, 255394, 201185, 180632, 288645, 288668, 347884,
    135882, 266605, 356248, 330163, 330185, 176146, 316681, 203112, 357451, 328135, 316039,
    246556, 234668, 312588, 278371, 274411, 292894, 234710, 184840, 142460, 142475, 21544, 341426,
    240014, 113523, 109061, 205565, 347535, 183761, 325294, 169631, 246687, 74991, 265139, 255942,
    29687, 188429, 196173, 98085, 308585, 109354, 109365, 182967, 325704, 343956, 299413, 52507,
    196581, 324213, 102504, 248671, 75374]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 22266, 22331, 29822, 30929, 27469, 75442, 75469, 219435, 248687, 82078, 27597, 102364, 113,
    52716, 50754, 164276, 219445, 219459, 82222, 83107, 214703, 235953, 170064, 98408, 9339,
    232502, 54342, 704, 224042, 232005, 129857, 27624, 144821, 109545, 225999, 664, 31125, 75743,
    83209, 83266, 246958, 27608, 31247, 214983, 246972, 85367, 219483, 83192, 222167, 294832,
    89430, 30079, 23573, 83369, 83355, 248694, 103395, 76565, 338658, 82266, 297197, 222223,
    112310, 55559, 214809, 101091, 23044, 164687, 120617, 38723, 1157, 63849, 309381, 214248,
    1385, 112243, 91770, 76340, 76612, 202556, 89411, 23406, 145508, 165158, 30237, 56304, 120763,
    105901, 197260, 37882, 77160, 1003, 84050, 82311, 88875, 80480, 1668, 80780, 10271, 22846,
    10477, 89559, 219636, 104564, 37955, 238169, 80640, 224333, 312668, 146935, 120923, 196618,
    207132, 101030, 171264, 102434, 241623, 40497, 131398, 15304, 156175, 122350, 271323, 210709,
    58991, 13680, 222321, 91136, 200994, 90410, 94231, 14052, 302622, 4340, 224969, 1355, 226151,
    54541, 41111, 104518, 51306, 34854, 215139, 51139, 129558, 10447, 35835, 81050, 76433, 64167,
    64196, 10227, 37595, 10870, 219583, 219654, 3237, 137928, 203317, 119756, 117980, 146900,
    31541, 48682, 56545, 56618, 42311, 270289, 127838, 173513, 251677, 13192, 66092, 14356,
    200943, 43824, 83876, 122985, 32409, 221802, 256347, 29142, 84242, 85689, 43521, 249373, 3865,
    58950, 253214, 87282, 177598, 42578, 15482, 195494, 210125, 119781, 112883, 177056, 333536,
    115591, 159280, 43017, 94125, 114961, 243845, 53016, 68477, 210247, 84040, 219909, 67579,
    165980, 279068, 162844, 249706, 351358, 355077, 139869, 17034, 70629, 351464, 351389, 17508,
    280283, 254327, 325715, 6844, 265555, 300469, 71974, 45990, 302892, 143719, 168504, 104053,
    187375, 188041, 110829, 79999, 180375, 315955, 351483, 237587, 246477, 234776, 248624, 275688,
    22117]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [230814, 100769, 22280, 377, 37277, 38291, 80253, 63120, 134856, 100665, 88733, 63502, 302000,
    214837, 242817, 48264, 172730, 49584, 22667, 31147, 63881, 55974, 120299, 64477, 86079,
    161849, 123305, 127347, 28382, 10196, 104448, 51159, 98532, 89968, 101519, 263261, 83849,
    232695, 93870, 121871, 159623, 106771, 84403, 49745, 300359, 208252, 70641, 329428, 103164,
    140099, 276946, 241420, 194021, 301612]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [34187, 69, 100769, 22280, 37277, 38291, 80245, 134856, 48279, 226019, 63502, 22754, 100665,
    75680, 48264, 172730, 49584, 22667, 9444, 89233, 31147, 40985, 55974, 170295, 28461, 164546,
    302519, 197805, 86079, 240355, 123305, 121891, 119906, 9311, 127347, 28382, 104448, 89452,
    101519, 232695, 249479, 67947, 198008, 2932, 41852, 121871, 300248, 220387, 300359, 174158,
    103164, 276946, 168429, 108051, 272102]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [230814, 75524, 377, 104122, 22714, 54830, 80253, 88733, 63502, 249198, 226019, 302000, 242817,
    281759, 9976, 88441, 214918, 31147, 28719, 76323, 89542, 10196, 250437, 64477, 137961, 152045,
    41769, 243886, 209149, 4627, 161849, 9444, 80403, 63881, 51159, 1245, 88693, 89968, 28466,
    236638, 320528, 39404, 137851, 83721, 93870, 110242, 226486, 258870, 81551, 87676, 106771,
    82697, 130570, 84403, 207543, 300359, 99202, 162066, 103164, 143642, 241420, 194021, 324547,
    328013]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [34187, 230814, 69, 63103, 100769, 37277, 9141, 38291, 104122, 134856, 226019, 48264, 48279,
    302000, 63117, 89233, 49584, 9444, 164546, 197805, 41769, 13149, 161849, 121891, 119906, 9311,
    214918, 281759, 136904, 336151, 210616, 171307, 14675, 2932, 145027, 226486, 258870, 81551,
    300248, 32576, 15533, 67504, 166687, 244338, 103164, 143642, 168429]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 22280, 30929, 27469, 22331, 246885, 29822, 75442, 69, 37277, 34187, 63117, 27597, 248687,
    82078, 75680, 82222, 100769, 100665, 170064, 50754, 75768, 219459, 98408, 52716, 219445,
    83107, 119906, 29899, 232502, 33579, 235953, 214907, 27624, 103395, 31139, 246958, 75743,
    27608, 134856, 109549, 22667, 48277, 226019, 89227, 83192, 119996, 48264, 89233, 23573, 49584,
    181283, 9397, 246972, 103411, 9311, 297197, 76433, 185110, 80480, 222223, 64492, 202556,
    164546, 38291, 9444, 1385, 23044, 1157, 10447, 10477, 103962, 302519, 214809, 1355, 51676,
    83743, 91770, 230684, 76340, 76612, 37616, 34520, 165158, 38794, 109942, 159335, 80780,
    144862, 219636, 219583, 29946, 197805, 80620, 173707, 203317, 80640, 210616, 137409, 30237,
    120923, 120763, 207132, 185571, 39341, 173513, 197753, 40497, 200943, 43805, 271323, 211907,
    119278, 232918, 115591, 94231, 132198, 302622, 121891, 4287, 84040, 224969, 82311, 28367,
    36126, 127347, 51139, 22846, 82346, 81050, 104564, 3237, 2165, 89452, 81112, 42026, 311033,
    146935, 56324, 121283, 184925, 56618, 232695, 251677, 163147, 93669, 191895, 58081, 66092,
    293885, 14356, 15304, 290908, 66766, 248964, 236319, 249479, 67947, 249373, 14675, 87282,
    2932, 106425, 249402, 105553, 177056, 333536, 81551, 91136, 300248, 15533, 39696, 43017,
    53016, 216136, 66433, 77090, 67579, 4340, 82485, 69070, 110424, 162831, 244338, 174097, 5338,
    174115, 174158, 5470, 233326, 178233, 341122, 182231, 162908, 160055, 134353, 103164, 348029,
    319460, 280281, 6844, 265555, 351040, 34661, 7193, 323374, 7692, 168504, 104053, 99400,
    108051, 313167, 74171, 343583, 218929, 142339, 234776, 322875]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [9339, 54561, 232005, 48311, 80245, 22754, 85367, 223549, 144821, 120106, 664, 82266, 101091,
    40985, 170295, 1079, 37955, 23286, 23406, 28461, 247008, 38374, 34231, 88875, 54541, 127405,
    30143, 89430, 76494, 64460, 202438, 56304, 196618, 102434, 240365, 123305, 54192, 37882,
    41093, 1003, 112243, 10271, 129558, 10870, 185187, 275321, 236809, 224333, 23769, 1999,
    171264, 57066, 42311, 285194, 93015, 223617, 41852, 146022, 94125, 243845, 77851, 58632,
    219909, 220387, 300793, 294078, 351464, 6107, 349566, 329276, 187287, 143719, 187375, 272102,
    218797, 329737]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22266, 63103, 75807, 127094, 27706, 232005, 54561, 98431, 22754, 38330, 106, 9511, 183851,
    144821, 80245, 85367, 40985, 111148, 23286, 738, 99603, 38374, 197568, 50259, 37882, 54541,
    101091, 64627, 250446, 28461, 202438, 209161, 43135, 34231, 9571, 41093, 88875, 104486, 10870,
    275321, 206346, 224073, 224333, 2377, 23769, 137351, 24389, 225772, 1999, 57070, 224462,
    285194, 240365, 93015, 41852, 146022, 14808, 32576, 77068, 99793, 77851, 54192, 219909,
    294078, 217096, 349566, 84910, 357459, 217771, 237468, 194030, 272102, 169408, 329737]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22266, 40821, 63103, 230814, 22382, 9141, 232005, 102364, 144821, 38330, 31247, 664, 85367,
    137160, 112243, 101091, 10091, 38374, 37882, 54541, 127405, 1079, 23406, 209161, 241623,
    240838, 1003, 51306, 10271, 41245, 10870, 219612, 336151, 224333, 23769, 196618, 225772,
    102434, 224462, 13149, 32576, 114961, 99807, 243845, 58632, 17034, 351464, 340188, 143719,
    187375, 79995, 351483]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [22266, 40821, 63103, 22382, 127094, 27706, 38330, 98431, 9511, 183851, 112243, 137160, 127405,
    111148, 38374, 197568, 50259, 101091, 28440, 10091, 224073, 209161, 240838, 181851, 34231,
    9571, 41093, 63760, 41245, 275321, 206346, 109921, 224333, 23769, 137351, 225772, 252714,
    100305, 1999, 57066, 102434, 224462, 285194, 240365, 198008, 32576, 99793, 54192, 249674,
    294078, 351464, 237468, 187375, 194030, 329737]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 22266, 30929, 75442, 230814, 40821, 102364, 163206, 164276, 222150, 104122, 219445, 91408,
    100720, 75524, 144821, 22714, 91468, 249198, 224042, 9339, 54342, 75743, 53923, 129861, 85367,
    48279, 203530, 27608, 302000, 225999, 246972, 83414, 31125, 9397, 9879, 225895, 31247, 226019,
    83209, 127205, 98408, 222167, 170064, 137160, 214918, 83192, 33611, 664, 119952, 281759, 9766,
    37882, 30079, 219483, 55492, 85881, 51676, 89559, 83355, 86925, 23573, 336, 103395, 28367,
    27856, 243015, 267335, 338658, 248694, 76779, 226151, 80480, 250437, 55357, 265261, 191598,
    154008, 28719, 80403, 136686, 89542, 51321, 1157, 76433, 64196, 10227, 104576, 9444, 54639,
    38705, 112243, 127405, 55964, 10271, 215139, 222223, 23044, 38510, 136904, 83369, 85541,
    263214, 165158, 114221, 80640, 299531, 171182, 155542, 173462, 32409, 87282, 13607, 90441,
    25085, 120533, 77170, 1668, 80780, 76323, 10196, 55793, 164687, 41245, 120617, 1079, 134932,
    88695, 10091, 183203, 238169, 34360, 336151, 89968, 99974, 23963, 51756, 236638, 120763,
    308634, 81216, 207132, 101030, 171264, 102434, 56618, 323251, 13149, 83725, 243886, 42522,
    106187, 128385, 256347, 29142, 93870, 84242, 94201, 58926, 224982, 222606, 115354, 147676,
    91150, 161849, 90410, 89881, 159280, 302622, 25007, 251179, 77090, 63873, 131666, 41111,
    51306, 55746, 111963, 129558, 219624, 76122, 76375, 37595, 219636, 104564, 23406, 164649,
    29950, 64784, 137928, 28466, 100590, 224333, 152045, 247073, 313365, 257580, 232775, 183271,
    153744, 302067, 65507, 270289, 165505, 30269, 173513, 197753, 121190, 104734, 211813, 215743,
    297710, 241288, 66092, 58442, 110186, 3865, 173840, 210709, 135270, 15482, 2932, 145027,
    111318, 226486, 258870, 176650, 135319, 81551, 137008, 93398, 115547, 15024, 177469, 68412,
    115591, 82697, 94125, 114961, 77823, 145585, 247659, 130140, 58632, 303337, 52151, 105901,
    166687, 251840, 320712, 329128, 259118, 116300, 171890, 355522, 338046, 355077, 280215,
    237444, 306482, 17034, 351464, 44718, 174366, 355340, 139982, 227938, 332377, 315477, 79167,
    289341, 351389, 17508, 336295, 221942, 324349, 6688, 325715, 233782, 7135, 45990, 289707,
    304366, 190805, 72453, 60114, 143719, 268706, 187375, 18463, 124549, 353619, 188041, 79999,
    180375, 351483, 324547, 131316, 246477, 346762, 312880, 111796, 355234, 354760, 275688,
    355597]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [82017, 29822, 22396, 248687, 63120, 82078, 83107, 377, 50754, 54830, 575, 83266, 75510, 246958,
    232502, 214983, 235953, 63386, 704, 63502, 40319, 219459, 202556, 63160, 232005, 50808, 77160,
    89906, 88441, 76544, 223586, 104544, 89088, 82266, 311883, 54067, 2343, 253214, 214809, 1355,
    82311, 54541, 53992, 30145, 51139, 38723, 81050, 76424, 31594, 63849, 236594, 33861, 55559,
    3237, 2165, 165181, 80832, 185256, 197711, 66005, 320528, 127838, 40497, 39404, 14356, 83876,
    221800, 83946, 333536, 67368, 32576, 68386, 106771, 297555, 84403, 14052, 68477, 165980,
    192666, 240521, 167006, 210301, 263675, 293615, 107630, 254017, 162066, 70629, 100183, 153499,
    327776, 281244, 260452, 328013]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22331, 29822, 22382, 9141, 37277, 248687, 232005, 69, 82078, 63117, 50754, 232502, 37208,
    83266, 113, 75518, 109549, 83107, 246958, 38330, 49584, 202556, 219459, 63390, 89233, 38374,
    297197, 91770, 76340, 55559, 82266, 210616, 2343, 40497, 67504, 214809, 127188, 1003, 1355,
    82311, 54541, 104518, 30145, 51139, 64492, 144862, 309381, 137613, 119756, 309677, 120923,
    25334, 42311, 14356, 83876, 110242, 333536, 300248, 32576, 210247, 165980, 162066, 189442,
    302892, 329276, 168429, 260452, 234776, 263142]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [82017, 22396, 63120, 82078, 54383, 109549, 83107, 63117, 54830, 113758, 561, 169987, 75510,
    214983, 50800, 120077, 63160, 232005, 40319, 219459, 88421, 88733, 111103, 803, 88441, 232502,
    63390, 127188, 76033, 10703, 89088, 119897, 214808, 34835, 63672, 155258, 54541, 51159,
    223586, 76424, 55662, 64178, 48474, 243088, 82266, 311883, 170582, 185256, 221800, 164090,
    22732, 76544, 1355, 80387, 53992, 219698, 10839, 231693, 104544, 31594, 88674, 236594, 28781,
    24317, 165181, 80832, 175597, 54067, 197711, 320528, 127838, 210034, 213780, 58072, 40511,
    14356, 32417, 84287, 132494, 53496, 128549, 106476, 67368, 206409, 106771, 297555, 84403,
    14052, 57554, 303874, 165980, 207827, 240521, 167006, 69869, 79077, 162066, 70629, 130662,
    199356, 269651, 288678, 328013, 30908, 263142]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [82017, 22382, 9141, 22396, 63120, 69, 113, 54383, 63117, 109549, 134117, 86277, 561, 37208,
    75518, 131652, 63160, 104782, 63390, 89247, 127188, 56006, 88441, 49584, 88733, 111103, 76033,
    144862, 89088, 119897, 82222, 22732, 297197, 155258, 34268, 28781, 82266, 137613, 210616,
    311883, 170582, 185256, 25334, 67021, 106476, 300248, 164090, 76544, 82311, 53992, 83743,
    231693, 76424, 76138, 236594, 112310, 165181, 89644, 93578, 197711, 48558, 58072, 40497,
    209142, 132494, 67368, 32576, 206409, 106771, 303874, 210247, 207827, 222778, 161182, 79077,
    162066, 189442, 168429, 269651, 296260, 263142]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22266, 63103, 22331, 9141, 230814, 69, 22382, 63117, 102364, 40821, 113, 75518, 82222, 75524,
    214828, 222151, 27563, 98408, 134117, 104122, 38330, 27608, 100720, 50219, 89233, 48279,
    109549, 258500, 203530, 38374, 103395, 37208, 63390, 127188, 164378, 246958, 49584, 226019,
    100703, 336, 28021, 246972, 64492, 56006, 33736, 137160, 214918, 83192, 23573, 33611, 83293,
    225017, 9311, 131645, 127201, 104782, 35843, 9444, 297197, 10091, 164546, 9397, 111103, 37857,
    37882, 127405, 136214, 82346, 64196, 303607, 51676, 112243, 27856, 23878, 144862, 10227,
    55357, 23180, 89542, 164533, 342881, 29950, 120923, 80403, 10271, 91770, 41245, 35835, 136904,
    197805, 190079, 165158, 238169, 99974, 210616, 261270, 236638, 81216, 48686, 171264, 243507,
    56618, 171307, 190139, 58727, 278615, 350752, 38705, 51306, 219624, 120617, 10447, 80620,
    3243, 137613, 261812, 336151, 247073, 41595, 155540, 282994, 207132, 102434, 25334, 165460,
    184207, 197753, 11966, 307473, 57974, 13149, 128385, 24139, 122536, 81481, 39087, 85981,
    211392, 195392, 92470, 189962, 290922, 300248, 32576, 206411, 198106, 293283, 276359, 159280,
    77823, 132198, 99807, 302622, 4287, 67504, 14191, 224969, 82311, 83743, 76138, 102576, 164785,
    190086, 65634, 309685, 80889, 152045, 285100, 120763, 39341, 284524, 118163, 131398, 14356,
    101689, 83721, 54467, 84242, 132494, 2932, 145027, 159583, 278033, 226486, 29272, 173595,
    256376, 123219, 271230, 138817, 81551, 137008, 53513, 112971, 177469, 68412, 106794, 94231,
    114961, 130140, 121891, 114996, 249674, 107351, 253925, 241029, 331446, 149224, 116801,
    178472, 208228, 227911, 274799, 351464, 198770, 174366, 315477, 254188, 357481, 353733,
    189442, 221942, 354894, 210459, 45675, 82926, 285969, 36768, 315679, 187203, 300383, 357492,
    313472, 356464, 323517, 187375, 62229, 353619, 277710, 20411, 231950, 131316, 126387, 294702,
    108880, 199795, 256023, 234776, 354760, 297261, 263138, 109406, 355597]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [39, 37277, 30929, 75442, 34187, 29822, 27597, 248687, 50754, 127036, 82078, 100769, 170064,
    91408, 75743, 219445, 83107, 232502, 31247, 302000, 119906, 144821, 249198, 224042, 281759,
    1385, 202556, 235741, 219459, 214809, 85367, 80766, 76340, 1157, 40497, 251179, 80480, 25085,
    23406, 83369, 263214, 89452, 173699, 203317, 28466, 224333, 38794, 90994, 173513, 66092,
    83876, 87525, 87282, 42578, 13607, 333536, 15533, 58632, 77090, 4340, 69070, 251840, 244338,
    17034, 293647, 134353, 17508, 259635, 143719, 124549, 79995]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [39, 37277, 30929, 40264, 75422, 34187, 29822, 248687, 54810, 127036, 100769, 27597, 170064,
    75743, 127094, 50754, 164313, 134856, 183851, 98431, 54862, 202556, 1385, 56073, 214809,
    302061, 80766, 76340, 235741, 77325, 40497, 181633, 197568, 41093, 28771, 203317, 65115,
    206346, 266940, 38794, 121283, 90994, 224462, 109942, 202507, 240365, 232695, 92964, 66092,
    183285, 253053, 198008, 211932, 333536, 156535, 15533, 181851, 4340, 134353, 128868, 259635,
    26472, 95923, 97479, 142339]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30929, 37277, 22396, 54810, 49515, 54383, 91408, 219445, 75743, 152985, 9244, 86277, 31247,
    29822, 91468, 302000, 91571, 250437, 99624, 281759, 234822, 56073, 64405, 265748, 249184,
    206054, 302061, 76544, 34268, 76033, 55662, 308634, 48554, 120252, 76779, 1551, 25085, 77170,
    10554, 76323, 243015, 170222, 23963, 162710, 56804, 226812, 222319, 40497, 13607, 211410,
    15024, 251179, 77090, 164090, 54639, 55746, 55793, 76367, 76424, 134932, 112087, 23406, 88674,
    83369, 85541, 28781, 263214, 206322, 137928, 164800, 226226, 28466, 215647, 257580, 232775,
    38161, 119599, 115067, 66092, 243886, 106187, 58926, 135270, 224982, 173548, 81493, 221502,
    166586, 133805, 115547, 181851, 58632, 181633, 166687, 251840, 70328, 174219, 350114, 119434,
    113236, 306482, 268055, 17034, 134353, 244696, 17508, 150201, 289707, 143719, 18463, 79995,
    241936, 242756, 194820, 80101]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [75422, 40264, 22396, 54814, 48236, 29814, 127036, 248687, 54383, 31422, 91408, 152985, 164313,
    49515, 302014, 50762, 27527, 86277, 91571, 91442, 256858, 3223, 88674, 98431, 302061, 99624,
    235741, 41169, 170222, 197568, 76767, 55746, 10579, 206322, 177187, 247263, 120940, 297618,
    1880, 56804, 119599, 222319, 211410, 35040, 120252, 54639, 55713, 56127, 222024, 1418, 76033,
    50947, 80425, 134932, 112087, 83404, 28781, 29970, 263214, 155780, 65115, 28466, 38794,
    121283, 232775, 146969, 202507, 57188, 25478, 92315, 165598, 253053, 209142, 135270, 198008,
    224982, 152203, 138941, 173548, 78544, 111349, 226663, 13832, 166586, 133805, 165903, 67415,
    181851, 12919, 181633, 113236, 201062, 17034, 70595, 348493, 308742, 259635, 157943, 150201,
    45991, 174638, 95944, 357517, 97479, 241936, 219240, 52701, 80101, 142961, 344784]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22266, 40264, 63103, 29814, 63117, 27597, 102339, 54862, 98406, 52716, 98431, 63193, 222,
    169973, 30967, 164313, 22714, 27929, 222151, 50754, 145402, 9311, 214830, 127036, 22912,
    55014, 246958, 9479, 30005, 31422, 304, 48277, 9444, 89233, 120151, 131645, 120062, 85843,
    127201, 9571, 246972, 197568, 240171, 50866, 41042, 297197, 226019, 256858, 225895, 28367,
    159335, 252656, 103917, 1121, 82346, 241174, 10375, 1159, 10447, 131121, 263187, 83356, 10599,
    120285, 185154, 219560, 265291, 303607, 29970, 120635, 89337, 41245, 56006, 219642, 263228,
    191292, 164546, 240204, 127601, 302237, 10530, 41093, 104914, 82311, 28440, 111148, 181362,
    223560, 183851, 235741, 28401, 10448, 160543, 1282, 118012, 91770, 10227, 38597, 89708,
    221459, 188703, 120551, 109733, 80766, 3243, 276265, 312999, 164875, 109921, 247301, 161736,
    28868, 285100, 306097, 131797, 165301, 90994, 272911, 145915, 170456, 241673, 293835, 38973,
    65928, 32248, 56399, 235756, 197855, 163241, 226201, 220086, 112238, 144473, 226294, 176444,
    181469, 190079, 28787, 89614, 165158, 206346, 155225, 251131, 42026, 28466, 260796, 161058,
    266060, 90005, 38794, 30217, 236081, 143128, 91036, 77325, 146969, 2496, 314741, 120682,
    25227, 56363, 316199, 257599, 202560, 28237, 133995, 295150, 92207, 134625, 215727, 56436,
    243484, 147197, 36206, 37934, 2717, 258896, 265386, 24449, 86084, 197413, 38986, 130343,
    192122, 11966, 166772, 307473, 57188, 93669, 57235, 240838, 138476, 247529, 247546, 112629,
    238117, 191939, 58471, 93946, 42578, 77653, 211950, 226663, 106648, 221622, 195392, 271230,
    43712, 300248, 68852, 15014, 110336, 303868, 122828, 127927, 181851, 145587, 4287, 113030,
    261531, 77215, 80620, 89452, 297335, 65115, 311033, 147046, 93587, 165250, 155863, 309677,
    117980, 3298, 173374, 166700, 84125, 121283, 252714, 2025, 164994, 56929, 51252, 42242, 48692,
    76732, 336793, 215537, 224462, 184207, 285194, 11942, 202507, 25347, 258625, 232695, 54518,
    191701, 191881, 105125, 112556, 25478, 163567, 185628, 122060, 57262, 58081, 241308, 12619,
    58138, 163529, 128409, 68572, 258831, 209329, 177554, 110202, 14675, 114598, 109962, 42600,
    43571, 122403, 237979, 159583, 29190, 301694, 53482, 38066, 226511, 290964, 192222, 152250,
    215595, 13832, 170491, 225927, 238240, 114848, 251839, 172912, 115493, 263498, 58598, 77792,
    210134, 99793, 216134, 198141, 15150, 84041, 219909, 25052, 3200, 106860, 57621, 82485,
    137628, 102822, 247075, 211052, 164211, 215457, 252305, 51871, 87052, 65543, 56618, 251750,
    39341, 118163, 106036, 58418, 13506, 121675, 278706, 49635, 152203, 58532, 13639, 303806,
    220241, 78544, 66252, 138319, 137889, 53236, 278600, 156615, 226947, 110300, 172901, 35033,
    32597, 289303, 243755, 91164, 305014, 152075, 258696, 234957, 198008, 175804, 290661, 291038,
    165877, 58660, 261755, 272970, 238364, 256393, 156768, 357529, 15643, 262760, 139087, 295212,
    207627, 317466, 184959, 340448, 305055, 333396, 118499, 291192, 311958, 44034, 5134, 216456,
    297862, 44079, 285596, 84465, 49765, 174053, 84495, 313086, 259104, 314908, 16187, 224496,
    346827, 227351, 259214, 270395, 52650, 49801, 332363, 148796, 207900, 139577, 280028, 44271,
    297919, 174097, 291215, 174115, 26049, 160824, 343923, 355515, 240542, 178208, 162000, 209854,
    110631, 192968, 357547, 87878, 52253, 227575, 330982, 263886, 202826, 287675, 333035, 331446,
    119538, 216865, 240558, 275439, 333914, 167586, 16872, 328607, 301715, 94720, 348321, 336245,
    99202, 216904]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [149347, 295420, 174324, 5712, 345984, 160863, 139934, 214634, 174366, 186788, 84666, 17200,
    344097, 283180, 59325, 285727, 289341, 264112, 305327, 233516, 244771, 235263, 241592, 320909,
    307821, 103173, 32926, 327737, 163847, 17460, 182333, 353467, 217122, 275194, 355608, 354365,
    346916, 328052, 59821, 149766, 204584, 6846, 59897, 6872, 6881, 193564, 271735, 328456,
    339436, 299836, 317674, 323666, 349496, 26392, 176009, 220741, 214604, 157637, 224241, 280389,
    157666, 280419, 210477, 144624, 353109, 298281, 304337, 324324, 196432, 341307, 315620,
    323705, 7283, 182447, 268493, 288026, 140607, 179068, 240645, 193858, 357566, 335735, 278996,
    340735, 179104, 328913, 321774, 45960, 143707, 145771, 335272, 357433, 353806, 245142, 46026,
    7477, 357492, 237669, 174638, 329796, 46106, 314096, 310590, 193953, 145783, 357459, 217771,
    298537, 153508, 355464, 187337, 46246, 259839, 60250, 194030, 161026, 124613, 124644, 32980,
    307234, 190911, 336442, 296575, 304440, 18464, 124717, 316727, 190914, 187458, 319583, 254679,
    350208, 183452, 60466, 162489, 163912, 296708, 235865, 254701, 275146, 283682, 349607, 249919,
    271924, 228823, 18771, 141055, 96552, 354523, 213012, 228874, 289910, 282129, 217974, 61218,
    354542, 254850, 310231, 223107, 308796, 202981, 162253, 179692, 321072, 321101, 349293,
    168682, 282651, 316751, 279533, 300012, 201981, 357573, 353166, 174765, 292296, 168868, 34673,
    348900, 357587, 229062, 280919, 302313, 260137, 143771, 86225, 352257, 288329, 294553, 179866,
    302333, 73369, 187603, 301300, 310289, 194350, 172357, 309509, 322618, 174896, 133086, 327464,
    141583, 319696, 280950, 248387, 349045, 286350, 311358, 277477, 322633, 334324, 169115,
    239587, 180045, 73508, 333148, 287156, 218384, 335962, 61574, 357612, 237507, 294585, 169197,
    174999, 305153, 33195, 169240, 61795, 350694, 8934, 246002, 141807, 158798, 305954, 141837,
    163365, 260213, 357618, 278961, 292652, 214755, 20256, 343507, 97479, 99400, 231330, 252503,
    201078, 126158, 357633, 129821, 326913, 326942, 199402, 246194, 200804, 108051, 175064,
    231016, 296252, 266605, 353355, 126332, 316681, 327886, 142339, 201210, 286639, 357652, 21754,
    109100, 205565, 255733, 299311, 225978, 194997, 109136, 188429, 88272, 191242, 246762, 47887,
    345461, 339666, 52701, 326271, 109304, 234776, 282794, 353287, 142961, 357670, 293252, 29776,
    293113, 347961, 136576, 169889, 52507, 133606, 22255]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, 2) (1, 1, 0) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [88362, 50681, 22329, 22280, 34187, 9122, 54814, 69, 40821, 248687, 27547, 75568, 82078, 37277,
    9164, 40893, 109549, 100769, 27910, 127056, 27469, 214809, 63204, 75768, 119876, 40912,
    130261, 82222, 246913, 50211, 34209, 127085, 224838, 54337, 91486, 75841, 85353, 164326,
    75680, 34758, 232502, 271, 88665, 111520, 127094, 80262, 33736, 27624, 40855, 261604, 626,
    235953, 229977, 88851, 134856, 75622, 9511, 100706, 153116, 252290, 83295, 236554, 119921,
    9397, 38347, 197621, 318941, 242893, 215061, 120597, 250446, 23573, 50921, 34231, 22667,
    76198, 127177, 64492, 88461, 99603, 103411, 49584, 38291, 28021, 144862, 23713, 34902, 31818,
    80434, 63920, 35835, 100905, 34520, 302519, 303595, 87117, 222022, 104429, 76340, 10286,
    38521, 266940, 120923, 24528, 197753, 38081, 303643, 80335, 224969, 2142, 55790, 76612, 64627,
    1630, 219583, 275321, 247263, 210616, 118920, 28012, 137429, 137351, 82597, 196216, 282994,
    147282, 1997, 262213, 24476, 181506, 340149, 136707, 173258, 112397, 240365, 243168, 173513,
    163147, 111188, 293885, 34915, 101687, 138100, 316779, 173565, 93994, 66311, 115410, 262721,
    132198, 173673, 302622, 284654, 258500, 55589, 1355, 1385, 105083, 1556, 56213, 221782, 28751,
    152023, 104475, 63816, 1196, 54582, 170391, 296419, 197805, 215603, 2165, 81112, 159402,
    65136, 224073, 138364, 184149, 170573, 276284, 137409, 35950, 207132, 147320, 200198, 57070,
    81291, 109942, 185364, 147356, 176501, 138427, 147799, 302599, 147563, 14356, 86345, 15304,
    203167, 132052, 86103, 93219, 66956, 114652, 2932, 106456, 293917, 106499, 177403, 24139,
    81493, 265779, 221497, 85709, 317305, 85981, 270366, 290922, 333536, 81551, 211427, 32576,
    112971, 68356, 39659, 15533, 29372, 293283, 24981, 121891, 78799, 43786, 67579, 220387,
    138345, 4340, 238414, 344024, 311934, 352833, 244338, 313884, 5338, 307778, 70408, 341122,
    216928, 162908, 99845, 291466, 81751, 161445, 340524, 103164, 254216, 271518, 316445, 348029,
    225334, 134704, 17963, 349536, 45806, 345186, 254489, 245061, 287134, 79407, 313500, 237468,
    268676, 236640, 79953, 250651, 288700, 260463, 21097, 255492, 74814, 322749, 109061, 142590,
    200019, 88244, 98038, 181141, 255967, 40707, 322850, 322875, 130984, 274467, 329737, 109406,
    324213]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [37173, 39, 82045, 75422, 54792, 27482, 106, 75442, 127017, 83192, 48148, 184812, 40985, 85873,
    738, 23557, 40497, 111537, 127347, 51676, 202556, 242223, 28461, 314629, 80640, 185948,
    226760, 159623, 162831, 235159, 277710, 272102, 169408, 301645]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [37173, 41, 82045, 75422, 22397, 100624, 54796, 29843, 106, 75442, 184812, 48148, 302061, 22382,
    40985, 34748, 738, 64603, 251586, 103384, 111537, 51676, 202556, 221484, 28461, 28811, 30438,
    185948, 112296, 226760, 207403, 101263, 39391, 206461, 156007, 59122, 162831, 115868, 169408]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [37173, 41, 75422, 27482, 54796, 75442, 38330, 127017, 22382, 30929, 23213, 302061, 83192,
    102384, 314629, 156535, 38374, 296673, 127347, 51676, 202556, 155780, 30438, 290884, 137008,
    220371, 12919, 175975, 277710, 272102]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [37173, 41, 75422, 54796, 29843, 38330, 184812, 127017, 87, 22382, 302061, 35527, 83192, 40985,
    251586, 296673, 224957, 9807, 314635, 103384, 38374, 76767, 127405, 154154, 23397, 155780,
    30438, 11256, 127810, 112296, 207403, 101263, 39391, 206461, 137008, 156535, 12919, 115868,
    274252, 135861, 169408, 126814, 301645]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [37173, 88360, 41, 22329, 75422, 50680, 54796, 82045, 63139, 100624, 100769, 109545, 9126,
    29843, 22397, 37277, 87, 22382, 54814, 34187, 69, 9164, 214809, 127094, 75680, 75700, 27910,
    113, 103384, 23213, 37829, 34758, 88851, 27469, 33736, 35527, 302061, 184812, 215067, 23573,
    251586, 119921, 271, 27624, 127177, 119877, 23713, 99603, 261604, 160527, 34902, 88461,
    131712, 28382, 63920, 181506, 34231, 2142, 170987, 127405, 154154, 55991, 243008, 10286,
    221484, 81056, 170391, 314635, 210616, 109908, 24528, 333536, 39659, 76767, 243086, 1551,
    105083, 1558, 63945, 56213, 64492, 1440, 202546, 56675, 104475, 23397, 275321, 155780, 224073,
    118920, 332940, 65487, 30438, 188705, 340149, 173258, 112397, 240365, 112300, 207403, 111188,
    39391, 190258, 58144, 12668, 201685, 206461, 132579, 24920, 132206, 12919, 24981, 58639,
    59122, 4334, 68989, 115868, 216928, 62326, 169408, 288700, 117369, 21097, 130984, 274467]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [75442, 75469, 106, 82222, 232502, 235953, 80262, 34748, 75658, 50233, 40985, 224969, 76122,
    111996, 738, 28811, 138364, 132052, 284615, 121891]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [106, 50233, 232502, 48148, 75658, 75469, 55336, 111996, 738, 34748, 274753, 224969, 76122,
    28811, 111653, 76740, 66074, 53513, 59068, 284615, 121891, 221408, 219389]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [50233, 127017, 49515, 82222, 235953, 80434, 80262, 34748, 224969, 77941, 138364, 11256, 122141,
    132052, 290922, 137008, 59068, 32576, 121891, 81751, 219389]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [55, 75469, 55336, 75656, 50233, 274753, 77941, 80434, 28811, 13074, 104763, 122141, 53513,
    59068, 32576, 284615, 121891, 192532, 221408, 219389]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [88360, 40280, 22331, 54796, 75422, 22382, 9122, 54814, 127017, 69, 164269, 40821, 170066,
    158848, 109549, 63204, 82222, 229977, 85353, 111520, 113, 127056, 75680, 164326, 49515, 38330,
    63390, 34209, 127094, 130261, 80262, 235953, 23213, 88665, 9397, 83192, 127085, 37208, 88851,
    153116, 215061, 102384, 134117, 336, 127188, 302061, 120597, 75622, 35527, 117769, 30020,
    91442, 33736, 296673, 137160, 33611, 222024, 88674, 83619, 80434, 103486, 76198, 144862,
    91718, 314635, 246913, 258500, 64492, 76258, 224957, 38521, 50921, 38374, 49584, 76767, 1551,
    51676, 127405, 89542, 105083, 1649, 54036, 176776, 224969, 23713, 80889, 176754, 209238,
    261408, 207132, 262213, 181506, 11256, 24528, 112177, 243354, 32576, 206411, 120252, 159320,
    136214, 221780, 49663, 230884, 37616, 145531, 52967, 170391, 28771, 247263, 210616, 307445,
    138364, 215628, 28012, 130422, 137351, 120923, 196216, 81216, 224441, 147320, 203339, 127810,
    311897, 51873, 171307, 58727, 222319, 25586, 138075, 101689, 58144, 171546, 82674, 256376,
    13911, 78674, 123219, 42975, 78725, 110333, 156535, 39657, 29372, 106794, 198106, 67415,
    78799, 68907, 14191, 104782, 56127, 1556, 1418, 76138, 219583, 155780, 164785, 65044, 81112,
    65136, 118922, 294853, 127619, 327382, 120763, 120665, 48686, 30438, 200198, 240365, 243168,
    93663, 238073, 138427, 94152, 247498, 163515, 177284, 14356, 226875, 267556, 138100, 132052,
    66948, 132494, 2932, 59035, 211898, 173520, 135300, 173548, 173567, 156333, 66208, 177403,
    24137, 29272, 84312, 166963, 85981, 211392, 152095, 165870, 81551, 137008, 53513, 133805,
    293283, 33808, 132206, 12919, 130140, 121891, 350752, 59076, 303337, 43786, 67504, 163658,
    181633, 275872, 311934, 106995, 167378, 273274, 149224, 79054, 110700, 113236, 178472, 149307,
    201062, 329034, 227911, 59263, 345048, 178696, 178713, 340524, 251264, 32908, 254188, 357376,
    353733, 210459, 208624, 261095, 128868, 259635, 17963, 341959, 349536, 191323, 288057, 220876,
    157943, 268539, 254526, 46032, 131265, 132975, 237468, 348065, 357517, 356464, 7811, 62229,
    277710, 199563, 21097, 126387, 357685, 357451, 109061, 333288, 279030, 219209, 221264, 322850,
    304925, 126814, 109406, 324213]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [34187, 9141, 37277, 50681, 248687, 214809, 27482, 40912, 40893, 100769, 27624, 48236, 54337,
    75568, 27910, 75841, 50219, 38347, 63751, 80566, 23573, 27608, 9511, 40855, 34758, 28021,
    55790, 27563, 236554, 202556, 303595, 119876, 261604, 34231, 242893, 104429, 76340, 102537,
    99603, 275321, 266940, 147282, 171264, 340149, 303643, 115410, 56213, 219624, 76612, 35835,
    55895, 296419, 203317, 224073, 336151, 12138, 236195, 131824, 1997, 57066, 81291, 183285,
    290884, 145715, 121835, 81493, 38081, 221497, 112939, 68356, 15533, 160684, 159280, 262721,
    302622, 210247, 220387, 138345, 4340, 110353, 216928, 186814, 356660, 254216, 17982, 345186,
    327334, 104053, 187375, 236640, 353619, 246210, 231950, 74814, 322749, 98038, 181141, 221314,
    329737]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [41, 37277, 50681, 100769, 82078, 75568, 248687, 27910, 257560, 214809, 54337, 9164, 242949,
    27469, 54383, 9386, 40855, 103384, 22750, 27624, 23573, 251586, 22667, 9511, 127177, 55790,
    184812, 88461, 119877, 34758, 34231, 85360, 242893, 131712, 76340, 257057, 23397, 303595,
    266940, 147282, 1997, 120804, 252781, 111188, 28712, 56213, 63920, 64627, 35835, 56675,
    127460, 64061, 99603, 275321, 224073, 261837, 285176, 87029, 1891, 83792, 65487, 57070, 81291,
    109942, 340149, 112397, 173513, 207403, 43841, 206461, 211427, 165903, 68356, 15533, 160684,
    262721, 77827, 24981, 58639, 77913, 58683, 77136, 220387, 138345, 4340, 115868, 216928,
    162908, 186814, 352133, 313979, 240924, 60130, 79446, 214263, 236640, 246214]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [261385, 102364, 9141, 127052, 50681, 75524, 27482, 230814, 91408, 48236, 54337, 75568, 27563,
    9858, 164533, 54383, 164378, 63751, 22750, 86277, 242893, 80566, 119876, 54968, 261604, 27608,
    80403, 63945, 104946, 35835, 243051, 55357, 197406, 137968, 272473, 261837, 155754, 340149,
    119595, 188740, 136880, 85360, 54639, 1385, 103440, 25084, 3223, 51306, 22894, 76033, 104429,
    219624, 120617, 136904, 257057, 23397, 11086, 177187, 159032, 209217, 336151, 236638, 232775,
    171183, 155540, 252781, 131398, 183284, 92309, 144919, 209142, 129539, 145715, 38081, 89824,
    122729, 112939, 189962, 138817, 15533, 310538, 174019, 159280, 89896, 262721, 4264, 24981,
    249565, 110353, 116801, 298157, 314035, 168039, 18017, 239151, 270729, 345186, 349159, 60140,
    347853, 79456, 231950, 269564, 219240]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [261385, 55, 75449, 9141, 127052, 75524, 27482, 48236, 91408, 257560, 54337, 9917, 9164, 75700,
    27910, 127114, 206999, 27469, 54383, 119921, 152983, 99537, 9858, 63751, 37829, 22750, 86277,
    103384, 38347, 184812, 146749, 80566, 197406, 119877, 9511, 127177, 28712, 36126, 104321,
    64402, 85360, 131712, 80403, 3223, 263238, 266940, 120891, 155754, 260868, 242816, 63945,
    104946, 160938, 55605, 76033, 23397, 236594, 11086, 243051, 99603, 137968, 224073, 336151,
    155232, 247320, 236638, 121126, 165505, 252781, 192261, 66091, 66751, 144919, 43841, 129539,
    177647, 173216, 134681, 77771, 15533, 89896, 77827, 4264, 24981, 25020, 77136, 220387, 267981,
    186814, 184019, 313979, 18017, 168148, 327334, 302887, 245193, 60140, 96005, 182711, 269564,
    270107, 219240, 321944, 308562]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [88360, 40280, 52911, 22329, 50680, 55, 54796, 75422, 22382, 9122, 54814, 127017, 63139, 37829,
    40893, 37277, 170066, 27910, 9164, 22577, 54383, 54337, 38330, 27469, 34758, 85353, 127094,
    257560, 75720, 75700, 119897, 23213, 252290, 127085, 38347, 75656, 103384, 22878, 215067,
    119921, 119877, 22495, 146749, 158897, 296673, 274753, 302061, 184812, 35527, 34329, 251586,
    9386, 41143, 91718, 99603, 224957, 297601, 80434, 85360, 64061, 88461, 173179, 263238, 9511,
    131712, 28712, 1551, 235668, 243051, 22750, 37263, 234876, 36126, 1649, 222024, 257057, 81056,
    10813, 38374, 49584, 63945, 104946, 64627, 219583, 52967, 215628, 144876, 24528, 260868,
    132380, 303643, 67194, 25779, 34227, 242816, 120252, 76767, 105083, 127405, 22894, 1418,
    221780, 241187, 10474, 41208, 55878, 76138, 236594, 11086, 38521, 55492, 314635, 224073,
    247263, 209238, 247320, 102614, 87029, 144168, 1891, 252688, 88903, 65487, 104838, 57048,
    30438, 57066, 11256, 81306, 340149, 201638, 13074, 240365, 173513, 266384, 144713, 138075,
    177647, 13784, 34020, 29272, 166498, 284882, 272492, 134681, 181837, 162552, 106794, 1558,
    76214, 80425, 23686, 23397, 76561, 65012, 34933, 155780, 137968, 51379, 307447, 118922,
    200210, 210111, 31541, 65329, 137351, 147458, 1997, 120804, 203333, 112300, 12533, 115035,
    207403, 226798, 66626, 39022, 110008, 222319, 66091, 263373, 122141, 267556, 24587, 66751,
    58144, 185985, 224891, 43841, 206461, 211898, 135300, 166427, 130126, 129539, 24137, 68283,
    67283, 270139, 67309, 35014, 238319, 53513, 132579, 133805, 224385, 32576, 156535, 68356,
    4244, 39659, 293283, 67413, 12917, 297521, 24981, 121891, 4334, 77913, 58683, 209388, 181633,
    14191, 192528, 139119, 100105, 115738, 273274, 267981, 149169, 149208, 167616, 149338, 183379,
    353870, 70848, 94928, 123371, 186814, 103142, 249745, 251264, 184019, 353733, 59446, 313979,
    300551, 123917, 342502, 167892, 71766, 172034, 18017, 345186, 245003, 327334, 245027, 158029,
    230785, 205295, 126113, 182711, 79937, 141896, 304646, 180353, 270107, 321944, 172671, 319939,
    265219, 328234, 316160, 209029, 62907, 126922, 129329, 343715, 221410, 219379]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [37173, 41, 100769, 75680, 87, 29843, 214809, 63390, 113, 197406, 23573, 82222, 9807, 49515,
    88851, 27624, 127177, 242893, 160527, 23713, 181506, 109549, 170987, 154154, 56213, 89542,
    1440, 210616, 138364, 188705, 81291, 112397, 12040, 111188, 39391, 132052, 333536, 59068,
    29372, 216928, 62326, 21097, 274467, 301645]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [37173, 41, 82045, 9088, 100783, 27434, 75680, 87, 29843, 109549, 50233, 22397, 75469, 214809,
    88851, 127177, 55336, 27624, 170987, 154154, 56213, 55991, 1440, 111996, 210616, 51421,
    134956, 121944, 173258, 112397, 39391, 77038, 59068, 206409, 284615, 210249, 216928, 21097]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [261385, 9088, 75449, 75670, 127114, 34209, 27482, 40821, 27434, 109549, 99537, 30020, 249184,
    63751, 91442, 75680, 63390, 102383, 152983, 82222, 83141, 37208, 197406, 130261, 336, 33611,
    190047, 28170, 247213, 69, 51077, 127177, 120597, 155754, 49515, 235953, 51676, 160942, 51719,
    236809, 210616, 138364, 39391, 147581, 101689, 32039, 132052, 173520, 173216, 176656, 206409,
    198106, 89896, 39783, 206229, 302828, 21097, 277788]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [41, 9088, 27434, 75449, 87, 127114, 267335, 249184, 63390, 50233, 27482, 53937, 170030, 197406,
    37302, 22397, 300122, 75461, 9807, 111996, 120299, 83141, 38667, 49513, 160922, 127990, 1440,
    63849, 297403, 51719, 210616, 130310, 1871, 155754, 317101, 39391, 147581, 77038, 132052,
    173520, 12740, 206409, 171727, 89896, 210249, 113308, 157319, 95028, 206229, 129794, 30909,
    263155]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [88360, 9141, 102364, 69, 22396, 27911, 163206, 54383, 75510, 127056, 40821, 164269, 63162,
    27929, 54968, 203530, 109549, 91408, 134117, 119925, 55074, 304, 27608, 336, 22732, 9530,
    27563, 127291, 261604, 22912, 119952, 9397, 63390, 75841, 27527, 104122, 249184, 229977,
    127188, 37208, 88851, 91571, 246962, 31198, 536, 109621, 63751, 252291, 50890, 154018, 100745,
    33611, 127341, 63576, 234822, 55289, 63519, 225895, 111103, 99624, 104429, 38705, 10420,
    56006, 134932, 31630, 33674, 10658, 98611, 102208, 154008, 50913, 23198, 104326, 64061, 11032,
    303607, 223549, 120727, 64517, 28781, 170222, 120635, 76033, 136904, 104349, 55431, 100905,
    51176, 35618, 240235, 206938, 211757, 86055, 317409, 64714, 164533, 51306, 23838, 23844,
    89708, 91079, 31818, 83404, 41167, 10554, 10027, 219624, 88674, 10703, 55357, 77199, 55964,
    100856, 134154, 120617, 76367, 30166, 120252, 1109, 41093, 27856, 155467, 89337, 10839, 41245,
    170502, 55662, 80403, 28367, 89542, 76544, 136214, 10091, 226296, 181469, 89935, 65136,
    104576, 138382, 88980, 109908, 161287, 93587, 207383, 92698, 159213, 120923, 196218, 144331,
    316999, 128138, 119599, 266384, 181527, 10122, 226160, 31834, 89610, 164785, 28466, 2281,
    137675, 294853, 303837, 159090, 159169, 243137, 28012, 56724, 236638, 12280, 297618, 1880,
    252714, 56804, 76732, 230874, 130343, 11942, 311897, 12421, 13093, 92537, 238169, 261812,
    266060, 11549, 102839, 1800, 80889, 236843, 215647, 261270, 170605, 232775, 308634, 155540,
    267416, 43209, 121541, 220116, 127810, 185340, 11966, 258639, 77451, 65044, 307447, 65282,
    170582, 247341, 155754, 48686, 165460, 112177, 58727, 112556, 237789, 4389, 186227, 102224,
    222559, 31961, 4429, 222456, 177313, 93772, 144792, 98980, 165598, 138643, 109962, 224982,
    176976, 132494, 231821, 112797, 226511, 66208, 66276, 52099, 275304, 42873, 226680, 341680,
    115435, 251816, 32554, 92449, 195392, 105694, 25878, 206411, 15024, 68412, 114951, 221506,
    106794, 85993, 173662, 262721, 114961, 181851, 350752, 25007, 224911, 164090, 161080, 2481,
    13149, 111652, 226812, 94152, 252363, 13170, 13192, 58072, 89693, 114474, 105211, 105272,
    77554, 3576, 14397, 122938, 290601, 303134, 186027, 78315, 66848, 112658, 14451, 43388,
    352708, 235123, 145967, 43457, 183297, 300640, 58810, 122298, 87274, 266825, 171320, 32409,
    32417, 54467, 128385, 54154, 279767, 2905, 58451, 93870, 57451, 3834, 121673, 93899, 195371,
    28306, 209142, 215866, 128487, 253064, 138941, 3924, 195485, 2932, 145027, 171436, 135300,
    24652, 123041, 51570, 41883, 121811, 106451, 106492, 42763, 42782, 226643, 67088, 279847,
    4747, 81481, 192222, 243726, 152242, 38081, 101357, 13815, 173949, 170936, 165870, 112956,
    92470, 138812, 166586, 272943, 35040, 177469, 3107, 29378, 68458, 174019, 102559, 132608,
    198141, 103637, 114996, 67540, 131881, 24229, 324679, 215960, 247486, 198187, 57993, 93669,
    147829, 122880, 92315, 24587, 192272, 261916, 87487, 110060, 279827, 243377, 242378, 57391,
    111314, 314760, 186283, 171557, 90321, 94015, 39087, 24833, 12818, 122668, 191784, 25892,
    137008, 38211, 77800, 165124, 207543, 242154, 159699, 184695, 285306, 249565, 251840, 139119,
    357711, 257676, 159832, 342276, 69289, 156881, 227191, 304010, 156920, 139247, 163181, 249616,
    4979, 204004, 267771, 207762, 354875, 209428, 139330, 43957, 340257, 260991, 263591, 139428,
    325957, 237768, 346663, 244210, 321500, 357714, 336842, 311809, 148716, 353020, 307700]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [346827, 306377, 357737, 256458, 148796, 174097, 306473, 312122, 5416, 107351, 356648, 182068,
    110578, 335236, 299587, 139682, 32746, 107464, 139700, 321652, 350082, 192952, 227460, 90649,
    195644, 329907, 287580, 295350, 357752, 193001, 174229, 287623, 328814, 270421, 247732,
    331442, 275415, 149224, 244513, 186568, 167540, 216893, 278148, 100511, 167563, 238796,
    113236, 167673, 348321, 347717, 161182, 306482, 268055, 157207, 17034, 251257, 174366, 139967,
    276723, 139982, 5914, 257993, 198812, 5946, 202854, 300901, 54238, 54244, 298136, 294165,
    244658, 222895, 123398, 144421, 149594, 296771, 317651, 320909, 17433, 39783, 40592, 145627,
    189442, 81818, 128742, 146115, 291797, 95274, 123497, 140193, 196394, 357764, 329459, 95348,
    157455, 45093, 307863, 86518, 291847, 347273, 328100, 59771, 140267, 140315, 221942, 353775,
    261330, 276826, 17656, 6862, 208575, 284913, 349500, 268470, 259502, 224241, 71710, 71735,
    86555, 213921, 343198, 150025, 217474, 323705, 95616, 302842, 26518, 288026, 124166, 157853,
    353779, 45845, 273766, 174548, 288145, 272569, 36768, 193946, 18151, 265859, 288205, 300510,
    270058, 158029, 95793, 335274, 196449, 315679, 187203, 353806, 26597, 300383, 289755, 237669,
    289767, 187277, 85782, 168429, 193985, 323314, 46229, 182502, 356464, 304406, 104053, 95990,
    18463, 210528, 274862, 294960, 107807, 296607, 229347, 97498, 276048, 73966, 353619, 308340,
    141963, 318408, 188033, 352760, 300071, 255300, 250080, 62313, 251025, 341394, 108157, 269602,
    255341, 262894, 304774, 282456, 297147, 74233, 36963, 223280, 311861, 314975, 356720, 229510,
    347153, 230984, 325812, 342990, 246346, 142211, 20957, 21004, 21037, 180632, 230537, 113432,
    337778, 281230, 169482, 241950, 133248, 131316, 208839, 327861, 328981, 261232, 278340,
    229647, 108694, 111244, 308491, 353227, 357782, 102112, 151519, 299146, 278371, 264915,
    184558, 308530, 274428, 294706, 275037, 357794, 219130, 240014, 319855, 74818, 333230, 191565,
    74991, 99472, 333236, 327073, 357823, 47855, 255869, 230572, 75032, 40720, 188429, 336051,
    338568, 256023, 354762, 191251, 277964, 103727, 201293, 246783, 200067, 195133, 126781,
    126847, 263142, 357836, 344784, 293252, 234797, 109469, 270916, 175378, 75374]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 1, 2) (1, 1, 0) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [22266, 54796, 230814, 63120, 22382, 27482, 75524, 164276, 102339, 50219, 54830, 164326, 152985,
    30005, 109522, 34760, 130261, 214808, 213, 119876, 129861, 85367, 111520, 23213, 144821,
    27945, 34835, 31097, 55014, 113758, 41070, 246912, 119897, 88733, 31247, 80335, 75943, 222150,
    9244, 111877, 76018, 37882, 9766, 222167, 83293, 152869, 200185, 232542, 9703, 131652, 131644,
    215061, 279719, 102384, 296673, 153542, 561, 120077, 281731, 76424, 23573, 281745, 51101,
    236554, 63672, 54037, 23406, 28076, 237730, 89088, 55492, 63695, 25085, 98582, 164649, 50405,
    30079, 80566, 28095, 127601, 9444, 127982, 223586, 104544, 76122, 64741, 48474, 54639, 83743,
    64196, 64502, 63816, 23713, 340972, 64405, 206322, 29950, 102853, 120597, 76333, 55746, 10227,
    83369, 243088, 175583, 263214, 88947, 114221, 99974, 118920, 238024, 328364, 48558, 27672,
    104924, 28719, 51676, 53992, 55793, 243015, 241172, 1498, 54010, 120285, 197269, 156017,
    102576, 196198, 28820, 272471, 189933, 173358, 191618, 185256, 302067, 340149, 128549, 77681,
    303874, 76779, 155258, 80387, 185206, 77170, 127405, 34268, 55736, 221780, 49663, 111963,
    1202, 249223, 171016, 10196, 51321, 119735, 85899, 37595, 236617, 111149, 170391, 85541,
    91806, 134883, 64784, 24317, 225722, 336151, 89968, 23963, 65634, 114302, 290942, 332940,
    247073, 2467, 197711, 171264, 183601, 25334, 65507, 11900, 56618, 24528, 214037, 241288,
    32388, 106187, 238114, 83888, 67913, 202538, 215909, 67021, 115354, 293917, 24137, 247612,
    87634, 14948, 68318, 200965, 114933, 189962, 136320, 90363, 122828, 261424, 94073, 33822,
    89881, 84403, 58632, 303337, 78799, 52151, 68907, 166687, 131666, 240883, 28130, 10271, 91935,
    31594, 85578, 219713, 165158, 65621, 219756, 93578, 200210, 92657, 152045, 41595, 236098,
    28927, 258105, 48692, 102434, 57091, 11921, 12021, 56639, 253179, 252865, 115067, 83725,
    87087, 32041, 93833, 58442, 84242, 38051, 58926, 135270, 66948, 258836, 68089, 13607, 209357,
    156333, 53496, 148173, 303418, 209202, 297717, 68209, 278013, 198074, 327547, 34402, 285201,
    106648, 171671, 172901, 211410, 81551, 43712, 67368, 115547, 171720, 207327, 261938, 106771,
    310538, 15087, 226972, 145740, 159280, 220371, 190179, 105832, 57554, 247659, 43031, 77090,
    48962, 113047, 227051, 319197, 110353, 259118, 328395, 242029, 90617, 116300, 52237, 279070,
    171894, 16619, 291328, 315375, 16753, 208124, 44436, 116758, 280166, 116801, 119434, 101975,
    342927, 79077, 99845, 94758, 351464, 332377, 186739, 94911, 178696, 298162, 32908, 17508,
    249886, 354894, 299908, 341959, 357847, 320054, 303498, 168159, 354903, 153695, 343295,
    355448, 7354, 45990, 289707, 95825, 187375, 352150, 126159, 199356, 249018, 136501, 326913,
    79995, 269651, 272284, 296260, 286603, 62631, 302043, 108598, 119485, 239976, 211614, 108903,
    108916, 354738, 292981, 74994, 317375, 126766, 297261, 355597, 344998, 343958, 169920, 75331]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [39, 82017, 9122, 100720, 214796, 127017, 164318, 214862, 30929, 9463, 31046, 127205, 51077,
    75743, 83192, 40319, 170064, 50808, 85881, 9879, 9627, 265238, 80434, 82266, 75568, 170270,
    55005, 83209, 1649, 89559, 250934, 223560, 88441, 98408, 31125, 105083, 63798, 104564, 803,
    112310, 86684, 314635, 89646, 87282, 251179, 169987, 91641, 54541, 1558, 10246, 129558, 51159,
    231693, 1079, 64178, 86925, 164834, 34360, 138364, 51756, 175597, 98820, 320528, 226737,
    93663, 251071, 40511, 58861, 24615, 52032, 15482, 135319, 91150, 52135, 175865, 203465, 34047,
    136781, 90441, 165980, 240521, 320712, 308981, 294150, 32779, 162066, 70646, 139946, 325715,
    330657, 145126, 45960, 357433, 143719, 308354, 113968, 135882]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [9122, 82017, 50681, 127017, 22413, 214796, 113, 100720, 214828, 30929, 9964, 127201, 48279,
    86277, 63193, 214703, 50800, 9463, 75568, 197621, 83192, 91468, 169987, 49584, 35516, 9879,
    242893, 76476, 164546, 170270, 265238, 89559, 22773, 55005, 85881, 52538, 265748, 38521,
    86684, 223560, 80434, 31125, 104782, 1649, 3223, 28409, 129558, 63978, 250934, 314635, 342881,
    89644, 171546, 251179, 76759, 1079, 76375, 76138, 104564, 137928, 164834, 138364, 156071,
    38161, 226737, 118163, 93663, 24615, 41825, 58937, 29235, 135319, 111349, 84357, 68351, 34047,
    89896, 99807, 93466, 14191, 207827, 307768, 162066, 340524, 336552, 230180, 325715, 279002,
    45960, 357433, 304366, 143719, 189804, 113968, 242756, 194820, 172616, 62775, 50190]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [82017, 209079, 22413, 214796, 164318, 137149, 9218, 30929, 54934, 50226, 50793, 170064, 48218,
    214862, 9956, 50808, 144229, 31046, 169987, 51077, 22551, 114059, 75721, 75568, 85881, 35516,
    89559, 9310, 22773, 265238, 111858, 127227, 98408, 219459, 55005, 63503, 86872, 803, 86684,
    80434, 88441, 325878, 80245, 31125, 52538, 3223, 251610, 104373, 129558, 51159, 64178, 104564,
    89646, 53332, 84151, 90265, 52040, 41825, 159645, 22806, 91641, 76759, 51658, 104782, 32165,
    127435, 76351, 38723, 11105, 219636, 76138, 86925, 129957, 154081, 214614, 176445, 51756,
    103903, 77292, 98820, 128075, 226737, 251071, 101263, 145923, 58861, 201381, 58489, 253426,
    135319, 348533, 288976, 333547, 224385, 52135, 165980, 4339, 14187, 210294, 314514, 346839,
    44168, 313754, 307768, 273248, 322201, 162066, 139946, 178664, 272323, 230180, 325715, 330657,
    45696, 312356, 279002, 152405, 228648, 168449, 355909, 308354, 338521, 194820, 62775, 263155]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [221770, 271, 100720, 83127, 22413, 9218, 137149, 170064, 50744, 31046, 113, 22680, 54934,
    91494, 54810, 50808, 75721, 214796, 9964, 30929, 144229, 9310, 82222, 35516, 120043, 275758,
    22773, 257034, 63503, 111858, 56125, 22806, 52538, 265238, 203226, 38521, 250934, 55564, 295,
    251610, 76351, 64178, 342881, 138364, 156071, 90265, 41825, 31125, 55005, 76767, 1649, 3223,
    1668, 127435, 1418, 38723, 23878, 11105, 76138, 154081, 41521, 143128, 99993, 53332, 226737,
    153481, 251071, 101689, 58861, 219826, 58489, 29235, 111349, 210294, 224941, 273256, 198684,
    272323, 230180, 45696, 95606, 140563, 239157, 152405, 230457, 113968]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [22266, 54796, 230814, 127017, 40264, 22382, 75524, 54810, 27482, 158848, 102339, 100720, 34760,
    113, 152985, 49515, 54934, 130261, 129861, 91494, 100651, 119876, 82222, 50744, 111520, 55001,
    86277, 23213, 35516, 49584, 89247, 119897, 48279, 83192, 137160, 75943, 25084, 103395, 120043,
    200185, 37882, 282387, 302061, 232542, 102384, 48236, 242696, 153542, 215061, 100937, 80566,
    281759, 279719, 120597, 225904, 340972, 38521, 314635, 342881, 56125, 3223, 127405, 144862,
    181366, 23713, 50289, 76476, 9444, 54639, 104782, 1649, 153572, 164546, 10579, 41169, 98511,
    265238, 51676, 28409, 249223, 50947, 76424, 112087, 295, 159320, 127435, 55746, 23686, 103461,
    170391, 263214, 102576, 207205, 76767, 104924, 1551, 185206, 1556, 49663, 55878, 48474, 89644,
    28820, 210616, 138364, 118920, 327382, 307385, 143128, 11973, 220172, 41825, 68684, 173548,
    338084, 28130, 1418, 221780, 10227, 76258, 64784, 225722, 336151, 65634, 272473, 156071,
    176754, 152045, 247073, 81216, 25334, 93663, 252865, 135178, 101263, 25586, 93832, 261922,
    66948, 112775, 111288, 53496, 293917, 24137, 171546, 29272, 85981, 189962, 81551, 133805,
    122828, 159280, 303337, 78799, 289303, 68907, 181633, 14191, 10271, 55793, 23878, 76138,
    41521, 30217, 147322, 24528, 325561, 226798, 253179, 203875, 25545, 222319, 14356, 101689,
    290884, 144919, 32388, 67913, 306222, 58937, 166870, 68625, 68089, 220241, 249312, 68209,
    111349, 43632, 348533, 307515, 166963, 341878, 84357, 165877, 112939, 77771, 211410, 68351,
    13987, 198106, 24927, 226972, 94073, 33808, 89896, 77823, 99807, 24981, 4287, 227051, 110411,
    207827, 345813, 259071, 259104, 314908, 224941, 333252, 175903, 347214, 16307, 52237, 171890,
    337796, 16647, 291328, 273256, 116801, 315415, 328607, 342927, 297302, 17008, 227911, 59263,
    231674, 70961, 336552, 32908, 357481, 348493, 157472, 341263, 230180, 354894, 276916, 167892,
    208624, 298328, 261095, 341959, 82926, 239151, 357847, 239157, 157943, 278996, 305485, 275517,
    158060, 45991, 290275, 174608, 46106, 313507, 95890, 182493, 337868, 62271, 302042, 239976,
    176191, 357857, 357879, 349039, 40159, 196565, 108990, 113523, 219244, 221264, 286811, 88315,
    182967]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [9122, 63120, 164276, 213, 30005, 50219, 63204, 50681, 75568, 63117, 22806, 214828, 164326,
    197621, 127201, 144821, 226019, 9463, 88733, 31099, 297197, 246913, 137172, 89088, 80434,
    23573, 222151, 9311, 111877, 83293, 76018, 9244, 27672, 63303, 296673, 222167, 131644, 76779,
    112243, 82346, 275758, 28095, 83619, 23963, 63193, 236554, 242893, 28076, 243088, 134883,
    64405, 86684, 29950, 88947, 114221, 66511, 262213, 128549, 28719, 76333, 111963, 64502,
    236617, 119569, 83369, 120285, 223560, 206322, 156017, 196198, 89968, 2467, 171264, 118163,
    106187, 77681, 32576, 155258, 77170, 76122, 104475, 63816, 64741, 85578, 219713, 226226,
    312999, 92657, 203648, 332940, 261837, 41595, 215327, 48692, 56639, 131398, 241288, 58926,
    135270, 13607, 278033, 198074, 136320, 171720, 207327, 261938, 310538, 276359, 220371, 145585,
    58632, 59076, 67504, 166687, 319197, 345802, 70328, 119434, 26204, 353068, 244696, 340524,
    17508, 325715, 123917, 210459, 45675, 54715, 45960, 357433, 245130, 292008, 136501, 326913,
    79995, 296260, 126387, 242756, 357451, 209782, 209969, 80101, 126766, 48020, 355597, 343956]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [261385, 75449, 63103, 9122, 91442, 63204, 31422, 232497, 50681, 63117, 136880, 214830, 164326,
    214894, 127201, 50866, 226019, 232483, 9463, 83293, 164378, 250437, 89088, 222151, 246958,
    63303, 137172, 64118, 235741, 98431, 246913, 9311, 27672, 86800, 76018, 263228, 197568,
    236554, 209112, 23180, 83619, 25478, 63193, 91770, 80425, 82346, 120285, 223560, 206322,
    155780, 156017, 258557, 135270, 275121, 78544, 215595, 32576, 81575, 296673, 103917, 76323,
    11082, 29970, 225017, 190079, 209217, 137968, 247263, 312999, 309677, 332940, 276284, 121283,
    184207, 118163, 248944, 253018, 171334, 198008, 42600, 237979, 159583, 278032, 123219, 310538,
    145585, 12919, 121891, 336377, 319197, 345802, 116117, 204147, 16600, 333865, 339379, 254188,
    268415, 18017, 45960, 302887, 60140, 357898, 129821, 281312, 357451, 286615, 219209, 209782,
    52701]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [221770, 9088, 63120, 214796, 50211, 164276, 22680, 91442, 50681, 22806, 9218, 136880, 144821,
    30005, 75721, 213, 232497, 27672, 9678, 41070, 246912, 214808, 222167, 222150, 9310, 83293,
    76018, 235741, 197269, 9244, 22773, 50808, 246958, 31099, 197568, 296673, 63503, 175583,
    275758, 76779, 54534, 76275, 88947, 236554, 111858, 80425, 83369, 243088, 55564, 196198,
    23963, 57412, 28719, 77170, 76333, 111963, 76351, 104552, 11105, 104475, 31594, 64741, 28076,
    119569, 120285, 154081, 85578, 226234, 147029, 56639, 87087, 83888, 58489, 278032, 159264,
    144550, 191743, 247612, 198074, 93348, 226709, 307687, 119434, 339379, 45696, 54715, 140563,
    124152, 136501, 269651, 108598, 281312]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [221770, 9088, 75449, 37825, 63120, 91442, 22680, 9218, 232497, 136880, 213, 214808, 54980,
    27672, 31422, 9678, 54866, 144821, 33656, 235741, 88733, 64118, 175583, 170066, 98431, 222151,
    9311, 246958, 242816, 86800, 54534, 87110, 197568, 296673, 63503, 41383, 243088, 89909, 80425,
    28076, 120891, 203339, 161673, 242718, 57412, 9479, 63672, 80387, 76333, 111963, 100820,
    82363, 202457, 11086, 196606, 190079, 209217, 147029, 42035, 137414, 232971, 121283, 134956,
    297643, 58489, 42600, 278032, 159264, 225164, 249428, 78544, 191743, 90306, 66303, 92431,
    122729, 93348, 226709, 319197, 307687, 116362, 212249, 349141, 349011, 124156, 320985, 327347,
    79995, 47517, 281312, 142710, 188462]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [221770, 63120, 27541, 75524, 214796, 30929, 144229, 52712, 137149, 22413, 50219, 22773, 170064,
    54830, 50808, 22806, 34760, 82222, 152985, 30005, 22680, 85429, 54934, 119876, 214808, 144821,
    83127, 54955, 111520, 258511, 27945, 213, 52538, 9310, 75721, 235923, 35516, 55005, 88421,
    31097, 31046, 34835, 127085, 113758, 9218, 34209, 129861, 164437, 41070, 246912, 243006,
    267327, 9444, 152869, 257034, 285105, 131644, 844, 102401, 119897, 111877, 164193, 222150,
    35527, 222167, 235741, 83243, 114119, 225904, 9244, 226002, 76018, 237730, 27746, 63503, 9703,
    281745, 99599, 63672, 111858, 76424, 2144, 28076, 921, 35844, 137265, 64108, 55564, 63458,
    63695, 267255, 48474, 120472, 275758, 35685, 214088, 265238, 340972, 243088, 175583, 31125,
    54639, 76767, 28719, 56125, 203226, 251610, 127435, 86872, 38723, 83339, 64741, 197269, 88947,
    185351, 80253, 136686, 53992, 1668, 54037, 114345, 76333, 55746, 111963, 76351, 248907,
    129467, 215092, 64178, 91935, 23686, 76138, 219583, 219689, 237889, 120285, 164831, 89733,
    114221, 89968, 99974, 272471, 170557, 117922, 156090, 81120, 247073, 128019, 143128, 57765,
    53332, 98688, 11900, 220150, 42406, 295, 76779, 80387, 127982, 240881, 3223, 83743, 32165,
    80772, 1418, 104373, 171016, 10196, 51321, 55793, 119735, 85899, 55771, 87096, 164740, 76258,
    170391, 185154, 225022, 64784, 83642, 156017, 238014, 65621, 196198, 28820, 23963, 41521,
    200877, 215283, 64938, 127751, 2442, 101030, 102434, 340149, 11921, 104885, 240872, 66033,
    258765, 101689, 251073, 188826, 207445, 88504, 122227, 235097, 201342, 258656, 232910, 57412,
    32388, 106187, 238114, 83888, 90265, 67913, 219826, 201381, 52040, 128549, 198074, 327547,
    114933, 155258, 28721, 131666, 77170, 222221, 23878, 144862, 104552, 11105, 127460, 10870,
    31594, 55895, 127709, 145531, 154081, 85578, 176445, 24317, 165158, 102576, 99726, 93578,
    173358, 102805, 102829, 77292, 84096, 247301, 163445, 152045, 328364, 170625, 128075, 133649,
    57744, 83670, 83499, 162537, 51467, 197711, 11383, 263345, 56639, 226737, 253179, 251071,
    252865, 243526, 58057, 135178, 242718, 203682, 58167, 110044, 81413, 14381, 114522, 243778,
    82643, 118205, 250822, 242355, 52588, 4475, 270953, 3658, 216171, 235803, 215823, 226431,
    226447, 287313, 232880, 226613, 87087, 93833, 58861, 38051, 83946, 58926, 41825, 58489,
    215883, 202538, 68625, 14722, 105499, 105510, 68089, 171443, 216205, 253426, 53496, 303418,
    128562, 41889, 25761, 148185, 209202, 247612, 111349, 348533, 14948, 290982, 221622, 68289,
    200965, 211410, 226709, 276516, 69036, 250363, 356767, 78961, 274940, 244137, 32688, 16096,
    210294, 259104, 328395, 242029, 148740, 225233, 210792, 279070, 192908, 16619, 273256, 244469,
    44436, 149169, 119434, 342860, 231674, 32908, 102013, 182367, 248004, 45106, 272323, 230180,
    149788, 311656, 338780, 208661, 330657, 217452, 54715, 193781, 95606, 140563, 168159, 312356,
    152405, 270244, 231330, 230457, 196515, 337868, 354206, 111773, 20748, 342175, 234510, 282343,
    40110, 348501, 329865, 269651, 272284, 324547, 108598, 119485, 333658, 239978, 318643, 213551,
    354738, 296340, 278439, 272761]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [22266, 82017, 109522, 230814, 22382, 27482, 98408, 50793, 48218, 85881, 164276, 242681, 219459,
    318941, 33596, 164318, 85367, 27672, 214837, 169987, 223586, 64502, 51101, 170349, 214037,
    58991, 66948, 293917, 189962, 80335, 75827, 51159, 243015, 241172, 35571, 64196, 76375,
    164649, 65103, 336151, 102853, 154269, 297381, 320528, 145923, 241288, 32041, 66913, 14712,
    173567, 115354, 24137, 171582, 122714, 317531, 346839, 107265, 307768, 116801, 342927, 208495,
    289478, 299908, 355448, 355917, 249018, 338521]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [22266, 54796, 9088, 100720, 27482, 136880, 230814, 54810, 50744, 22382, 271, 91494, 63429,
    232497, 9678, 76275, 104103, 246958, 27672, 200185, 75943, 211732, 120043, 80335, 51101,
    89909, 25084, 89397, 50405, 342881, 250811, 214037, 145923, 293917, 189962, 51676, 223586,
    243015, 64196, 252582, 119569, 225722, 156071, 102853, 53404, 32041, 24137, 116801, 342927,
    45390, 324943, 249018]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [9069]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [9069]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [221770, 75405, 9088, 230812, 75449, 27482, 75524, 54810, 98406, 214796, 22413, 170066, 271,
    22806, 22773, 113, 136880, 82222, 54934, 34760, 50808, 82149, 49513, 22680, 49487, 129861,
    100651, 144821, 75721, 213, 214808, 55001, 242816, 35516, 9218, 104133, 91442, 214894, 267327,
    75999, 41070, 111520, 9678, 232497, 9479, 257034, 119897, 9310, 63429, 76305, 33656, 120043,
    844, 226002, 285105, 235741, 48236, 196956, 63503, 281745, 1668, 137265, 197269, 342881,
    246958, 197568, 9703, 671, 25084, 921, 225904, 243088, 80253, 99599, 28076, 76283, 64100,
    38466, 214088, 63672, 28401, 76424, 163439, 42383, 54639, 76767, 54534, 1551, 3223, 114345,
    127435, 76351, 38723, 83339, 83369, 211763, 195261, 340402, 154269, 260860, 53332, 98688,
    185351, 89909, 56125, 251610, 54037, 10870, 252582, 170391, 203586, 48474, 64245, 24317,
    170557, 81128, 137414, 99993, 1975, 136956, 132559, 295, 80387, 51676, 240881, 1556, 89397,
    83743, 1418, 76333, 171016, 119735, 160543, 85899, 10277, 219642, 196606, 154081, 190079,
    249283, 137639, 173336, 272473, 156071, 184672, 163445, 210111, 120891, 54423, 247156, 57132,
    109876, 135178, 242718, 147552, 101689, 207441, 88504, 101726, 235097, 105329, 261497, 130087,
    159556, 93937, 173548, 53496, 128562, 41889, 24137, 36102, 82326, 104782, 130290, 10241,
    10271, 100820, 80425, 23878, 144862, 104552, 11105, 164740, 112087, 76138, 11130, 225722,
    321442, 209217, 200877, 102805, 38797, 207169, 236098, 98682, 51467, 83831, 121515, 226798,
    163147, 203749, 144518, 253179, 156122, 203875, 252865, 77015, 153603, 12577, 105218, 189107,
    58163, 66761, 81413, 251073, 118205, 250822, 52588, 143214, 200266, 215798, 3658, 138543,
    138556, 258656, 67755, 185764, 226613, 57412, 83930, 83946, 58489, 271204, 68625, 14780,
    68089, 161791, 278032, 225164, 121782, 216205, 253426, 154398, 249312, 78544, 303418, 293917,
    14857, 25761, 191743, 24747, 66303, 348533, 290982, 175476, 287207, 238317, 211410, 226709,
    184276, 163690, 69036, 139056, 161897, 311947, 203991, 336830, 222688, 241779, 216346, 259034,
    190451, 216457, 345813, 210294, 280015, 233267, 259104, 16186, 333331, 227349, 259195, 107294,
    70059, 347214, 259292, 263869, 349141, 182132, 273256, 244469, 116801, 328607, 285830, 250869,
    95377, 45106, 88631, 228205, 272333, 349011, 261066, 230180, 311656, 324943, 308820, 265571,
    84759, 276916, 208624, 298349, 95606, 271805, 140563, 124152, 18069, 152405, 286830, 324530,
    288165, 231330, 196515, 62409, 74260, 346170, 282343, 318064, 110843, 329865, 281251, 169516,
    62617, 354677, 246462, 111788, 176191, 200717, 221241, 188462, 278439]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [22266, 54796, 40264, 63120, 22382, 31099, 119876, 31046, 113758, 30005, 30929, 222150, 242782,
    75579, 50219, 246912, 9244, 50744, 111858, 27672, 76018, 38521, 9444, 267255, 340972, 64118,
    88947, 137149, 111877, 23213, 76779, 55746, 76258, 189962, 31125, 27746, 27945, 83243, 222167,
    28719, 77170, 64741, 23713, 263187, 173160, 85578, 64784, 138364, 23963, 152045, 170625,
    25334, 11921, 11383, 232688, 226737, 247498, 87087, 93833, 90265, 67913, 148173, 209202,
    68209, 177126, 198074, 327547, 148651, 224941, 279070, 44436, 45390, 357847, 168159, 269651,
    21231, 318643]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [22266, 54796, 27434, 127017, 37825, 40264, 22382, 242793, 89247, 31099, 22495, 98431, 232513,
    50742, 91697, 340972, 50329, 296673, 100937, 64118, 38521, 75579, 137149, 23213, 1649, 88947,
    54980, 9444, 77171, 235674, 83581, 50289, 263187, 64784, 138364, 176754, 152045, 91038,
    203339, 232688, 247498, 93833, 90265, 67913, 68209, 67201, 327547, 300431, 319197, 148651,
    328792, 224941, 279070, 306537, 45390, 357847, 320985, 327347, 136501, 175083, 338526, 47517,
    109260]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [9069]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [27434, 37825, 40264, 109529, 29828, 129397, 31099, 30929, 89247, 75768, 242793, 50742, 31046,
    31574, 33571, 22495, 50219, 158964, 117801, 75579, 246912, 158981, 98431, 232513, 137149,
    158920, 38521, 75493, 34197, 52732, 296673, 9644, 100937, 162696, 50329, 88947, 88420, 55710,
    129467, 235674, 91697, 263187, 64118, 64784, 200861, 36211, 128285, 27756, 127322, 27945,
    222167, 77171, 38484, 55771, 236073, 28797, 219756, 147054, 156090, 101001, 152045, 91038,
    77322, 203339, 247498, 15292, 235085, 227022, 308855, 333734, 267502, 93833, 209312, 68734,
    257926, 67201, 327547, 319197, 87707, 328792, 335679, 306537, 123771, 178985, 320985, 337177,
    175083, 338526, 47517]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [221770, 40264, 9088, 22306, 52512, 75449, 27482, 113, 102339, 54383, 170066, 75524, 127052,
    164269, 52716, 134119, 100720, 136880, 249184, 145402, 99537, 49515, 82222, 75768, 54930,
    75670, 127114, 170268, 158920, 55074, 295, 85360, 89247, 98431, 22680, 91442, 225999, 38374,
    242816, 169973, 22495, 118890, 54980, 232497, 246958, 63325, 63390, 22732, 119960, 214894,
    75999, 30965, 9479, 9524, 88420, 158981, 196956, 145374, 146717, 162347, 163287, 63751,
    100937, 203567, 197568, 296673, 137160, 63519, 214918, 23027, 22755, 35563, 35288, 103917,
    3223, 10942, 31369, 326482, 237882, 25084, 185187, 1551, 56125, 222024, 203615, 120617,
    250934, 82326, 80481, 10474, 30166, 85899, 82363, 64525, 163435, 162696, 265291, 183851,
    235741, 160938, 1418, 32177, 55662, 83581, 28409, 91848, 52967, 11086, 28781, 342881, 54639,
    104924, 1556, 80425, 103945, 153572, 41208, 55878, 38521, 23618, 76368, 23686, 236594, 206938,
    159335, 222221, 134154, 56053, 131712, 160543, 51176, 109733, 23705, 184634, 48491, 114275,
    1800, 87016, 120891, 127493, 76724, 190079, 28797, 64860, 225722, 53054, 11492, 154239,
    251131, 28466, 272473, 258596, 1815, 78026, 101495, 13005, 159189, 92698, 327382, 232775,
    297618, 155754, 99993, 308634, 137687, 65385, 98688, 232620, 326521, 121515, 24058, 203339,
    250800, 118056, 121541, 30268, 200861, 260868, 166772, 57188, 186025, 89787, 308855, 58212,
    138543, 267582, 183297, 32417, 93832, 171436, 173520, 278032, 13639, 129539, 78544, 209217,
    118922, 41521, 164875, 88980, 101001, 152045, 242012, 195283, 12280, 131102, 171183, 272911,
    43140, 314741, 2025, 134968, 78144, 28526, 186143, 65928, 80683, 65983, 48686, 25334, 83831,
    43209, 220116, 36211, 176501, 252852, 66033, 250492, 39022, 242718, 286875, 183284, 92309,
    189107, 99772, 122938, 43801, 37682, 197016, 235085, 138498, 189123, 186044, 101726, 215798,
    235807, 333734, 42502, 93772, 122302, 88707, 128399, 279767, 297643, 110189, 154348, 91107,
    211898, 210000, 243694, 119773, 249312, 147676, 293907, 266987, 156615, 41922, 29272, 266757,
    93299, 84357, 272482, 13930, 36102, 219642, 11442, 238169, 155227, 2301, 146900, 65329, 56324,
    143128, 91038, 83499, 120682, 120689, 76708, 68481, 56878, 2050, 28237, 85938, 13035, 13041,
    57804, 251728, 220086, 90126, 161656, 93663, 128202, 226798, 163151, 226825, 156122, 247498,
    13180, 58081, 138849, 138075, 147581, 237789, 24587, 33968, 222559, 4429, 14466, 155965,
    198261, 148273, 138556, 247574, 242378, 222577, 15432, 131410, 215992, 58937, 132052, 159556,
    114616, 2927, 42600, 148146, 238129, 219890, 13705, 90306, 24747, 24137, 77626, 66303, 92431,
    78632, 166963, 290982, 122668, 114848, 192052, 122729, 51632, 156514, 106746, 127738, 57706,
    3443, 50458, 137698, 134234, 35762, 34973, 185541, 252831, 155761, 325561, 198187, 253179,
    203875, 25586, 231486, 263373, 12619, 152075, 42495, 4483, 190277, 13455, 57412, 121673, 3857,
    249394, 219879, 67194, 307515, 28677, 86478, 251839, 77771, 357912, 227070, 295199, 257088,
    162584, 319197, 197585, 203946, 100105, 305055, 160794, 342276, 341626, 197064, 87730, 334353,
    357923, 244051, 273058, 296945, 204031, 241779, 189200, 139330, 210923, 198431, 338190,
    216433, 357941, 312062, 357962, 345813, 267845, 116117, 181971, 167040, 318921, 5188, 5202,
    328792, 314515, 250548, 227349, 184342, 259214, 346520, 175903, 116362, 216567, 107294, 70059,
    216592, 107299, 211152, 334398, 171822, 16307, 357971, 250591, 116416, 318622]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [343923, 167320, 357991, 195644, 327267, 52253, 337796, 350110, 182175, 273256, 227537, 348682,
    116758, 193041, 266454, 253979, 81691, 110700, 209568, 238796, 113236, 167673, 345952, 81807,
    247881, 32854, 186788, 298157, 79263, 333957, 319993, 59298, 337734, 304212, 300915, 95237,
    285830, 128768, 289065, 351893, 84694, 274841, 358010, 238885, 157419, 59652, 340376, 143579,
    329459, 45093, 209625, 261572, 6420, 272333, 224601, 244907, 140315, 325639, 334056, 157488,
    261046, 45312, 149766, 272271, 268456, 228341, 314035, 160194, 305415, 167892, 129794, 208624,
    298297, 149911, 172034, 324324, 71997, 206949, 358025, 168035, 18017, 26501, 302842, 124152,
    18057, 172146, 288091, 312356, 326342, 278228, 312775, 245020, 72233, 273766, 288145, 18151,
    158029, 286123, 96276, 18811, 351119, 356785, 283737, 325416, 353318, 60778, 315748, 357184,
    347501, 130677, 72884, 198919, 7961, 249990, 204922, 250413, 351782, 358040, 280779, 168605,
    282193, 8298, 213032, 141236, 314718, 203020, 315818, 264515, 134444, 231281, 135769, 46793,
    221082, 348900, 230379, 292310, 79721, 73346, 179866, 191073, 107849, 208735, 318008, 251443,
    129821, 213287, 246194, 300071, 180353, 296179, 313166, 248521, 62409, 189863, 74260, 205431,
    234472, 62448, 234510, 358060, 270866, 239850, 324097, 264825, 110843, 231002, 20994, 175083,
    335423, 261201, 131296, 338526, 218980, 47517, 246462, 281312, 142353, 312874, 286611, 286639,
    358073, 172574, 180706, 126414, 318154, 319130, 292836, 349039, 356742, 264940, 310434,
    137112, 357794, 111457, 316056, 175185, 74910, 188352, 208960, 313326, 277883, 142710, 209778,
    40707, 29711, 172671, 188462, 333523, 117599, 47871, 327116, 299330, 98075, 52701]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, 2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [22266, 88360, 63103, 54796, 230814, 40280, 22396, 127017, 9122, 37825, 158848, 9141, 63117, 69,
    54814, 48236, 109549, 102364, 35516, 127188, 48277, 119925, 111520, 127056, 40821, 336, 23213,
    31422, 91408, 49584, 50866, 222151, 9678, 9311, 203530, 154022, 22750, 100234, 225904, 314635,
    170030, 55289, 200185, 111103, 144862, 190047, 263238, 303607, 119897, 120151, 51676, 185206,
    120597, 49663, 118012, 22382, 76767, 127405, 22894, 23397, 235942, 80403, 104782, 104946,
    89542, 219624, 23878, 257057, 111148, 170391, 181362, 156071, 121283, 165460, 68684, 13911,
    191784, 51306, 252656, 10271, 56006, 10227, 103461, 55895, 88674, 104352, 155780, 164785,
    138364, 309677, 207383, 28012, 207205, 101197, 24528, 252781, 58727, 138427, 163458, 54467,
    284426, 222470, 209142, 198008, 59035, 166427, 66208, 171546, 36432, 173216, 195392, 166586,
    41093, 1649, 221780, 112087, 144473, 65044, 164800, 147029, 155863, 173374, 80889, 176754,
    81165, 215628, 236843, 81216, 30438, 134956, 230874, 258639, 307473, 13149, 305014, 185628,
    94152, 101689, 110165, 24615, 138941, 3925, 283098, 237979, 122559, 171557, 165870, 329186,
    253551, 44079, 174053, 259104, 314908, 178084, 353020, 306377, 148796, 207900, 287576, 315374,
    16753, 193001, 227575, 247732, 149224, 244513, 116801, 59263, 32908, 254188, 357481, 228321,
    71710, 82926, 357847, 285876, 240645, 319074, 292706, 277710, 281230, 241936, 314852, 27114,
    88191, 88197, 102112, 319812, 219078, 180778, 133418, 236516, 219209, 333230, 299311, 255854,
    191242, 342700]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [75422, 29814, 152985, 54968, 130261, 261604, 9397, 214830, 170222, 54866, 27563, 9687, 33611,
    164533, 55746, 76367, 82346, 134932, 263228, 223560, 123219, 246913, 55001, 27608, 28440,
    76258, 29970, 210616, 306097, 25478, 32039, 38081, 188740, 78725, 189962, 63193, 215061,
    159320, 76544, 82311, 54534, 1121, 155467, 41245, 136904, 188680, 23713, 89452, 28868, 315127,
    118163, 103581, 171334, 67913, 2932, 159583, 106492, 137889, 215595, 13832, 251840, 321500,
    345802, 204147, 167122, 16647, 320985, 294960, 357898, 109061, 319855, 221264]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [75422, 29814, 27469, 27434, 152983, 130261, 75700, 257560, 9397, 86924, 22822, 127094, 63193,
    103384, 146749, 84072, 91718, 27563, 222, 105083, 82346, 263228, 123219, 246913, 33611,
    215061, 41245, 247066, 28440, 104321, 250423, 64402, 240204, 50329, 210616, 306097, 104838,
    25478, 188740, 270139, 28712, 82311, 89909, 1121, 55770, 223560, 89452, 56540, 109790, 112403,
    118163, 66091, 224891, 53183, 43571, 2932, 159583, 137889, 25779, 215595, 13832, 105712,
    238319, 90539, 216456, 345802, 84495, 204147, 167122, 332669, 110669, 302828, 132825, 168148,
    277788, 308562, 109260]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [75414, 75405, 27434, 29814, 242793, 9218, 144821, 82149, 54968, 261604, 27563, 33611, 34760,
    170222, 232513, 9397, 229977, 87110, 55001, 27608, 146749, 10241, 226160, 28076, 48474,
    210616, 128138, 38081, 159320, 76544, 28712, 89909, 54534, 38705, 10122, 155467, 76367,
    247066, 134932, 136904, 235674, 296424, 50329, 111160, 210111, 165351, 67913, 58489, 224982,
    2932, 191743, 243726, 251840, 216457, 321500, 187095, 320985, 294960, 357898, 319855, 109260]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [75422, 75405, 27434, 27469, 242793, 9218, 82149, 232513, 229977, 86924, 222128, 257560, 31574,
    9444, 22822, 34760, 84072, 27527, 55001, 146749, 104544, 263228, 240204, 123219, 119720,
    105083, 10241, 250423, 91718, 41572, 306097, 104838, 188740, 22781, 76544, 28712, 89909,
    54534, 247066, 134932, 235674, 55770, 296424, 50329, 89452, 89500, 51871, 112403, 177268,
    128247, 156143, 58489, 53183, 43581, 52071, 68211, 215595, 215928, 32520, 105712, 238319,
    216457, 321500, 345802, 84495, 16187, 302828, 319855, 265112, 109260]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [22266, 88360, 75422, 63103, 27469, 54796, 40280, 27434, 37277, 63139, 127017, 63117, 37825,
    9122, 158848, 100632, 152983, 222128, 54814, 98406, 119921, 257560, 23213, 224042, 75700,
    50866, 9444, 154018, 117769, 48277, 119897, 22822, 127094, 22577, 49584, 35527, 263238, 22773,
    170030, 303607, 109576, 22750, 146749, 232513, 22894, 91718, 235942, 34329, 23179, 105083,
    41245, 263228, 240204, 86924, 50329, 22382, 127188, 120151, 28712, 51676, 55937, 84072, 76432,
    314635, 165461, 76767, 10009, 1649, 104946, 247066, 10227, 28440, 111148, 181362, 81165,
    215628, 147073, 144876, 90994, 132380, 25779, 13784, 134673, 252676, 127405, 252656, 221780,
    38750, 257057, 34935, 114357, 309677, 306097, 2427, 144168, 162536, 87052, 104838, 87058,
    56540, 144713, 57262, 43841, 54467, 222470, 198008, 192222, 100057, 188740, 270139, 181829,
    41093, 28367, 10448, 56006, 81050, 104552, 30055, 76138, 118012, 80620, 89452, 236809, 89500,
    238187, 155863, 173374, 31541, 209238, 247320, 207205, 121283, 170648, 29049, 57066, 134956,
    197450, 24528, 215732, 66626, 185600, 92940, 57235, 66091, 67686, 156143, 224891, 223437,
    106176, 24615, 53183, 138941, 43571, 159583, 135300, 132111, 130126, 137889, 131220, 68211,
    173216, 243400, 225927, 67283, 67309, 106648, 238319, 345802, 84495, 259104, 314908, 16187,
    332669, 273274, 227575, 220539, 267981, 268001, 238776, 70848, 94928, 284239, 283195, 254188,
    206229, 300551, 318803, 30664, 302828, 353779, 168148, 240645, 95655, 145163, 256693, 245027,
    205295, 182711, 180200, 326942, 88197, 344946, 319812, 21334, 219078, 180778, 169571, 265112,
    255854, 109260]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [29814, 55, 9141, 50680, 34209, 109549, 63193, 48236, 82149, 27910, 203534, 256858, 64402,
    127085, 103384, 22396, 130261, 242886, 120597, 10271, 235668, 81056, 190047, 118163, 25478,
    13832, 69, 40821, 27929, 112087, 76561, 28170, 119533, 51719, 31846, 109790, 101689, 319967,
    105499, 138732, 171546, 211950, 215595, 49805, 184362, 193005, 313979, 107796, 319074, 81998,
    319939, 265219]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [29814, 55, 50680, 219397, 75720, 63193, 50786, 9083, 27597, 37302, 83141, 27910, 252290,
    256858, 103384, 82085, 27929, 242886, 82311, 76561, 28170, 118163, 25478, 75461, 22714,
    158866, 160922, 1378, 76214, 81056, 86990, 51719, 3298, 12533, 32279, 66751, 206461, 215595,
    226663, 176656, 13832, 112940, 115493, 78994, 157319, 313979, 126113, 107796, 319947]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [230814, 242793, 9141, 22429, 82149, 48236, 50786, 75405, 257012, 127056, 37300, 69, 22396,
    55001, 35516, 89909, 76367, 102364, 242886, 10241, 10271, 49663, 219622, 117864, 190047,
    28170, 284426, 40821, 160922, 1378, 112087, 65282, 28012, 256910, 299542, 11855, 32279,
    340903, 128247, 24703, 171546, 215595, 215928, 32520, 191784, 195392, 174053, 110677, 157319,
    45553, 326099, 191067, 329641]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [21, 242793, 219397, 9083, 50786, 48236, 50680, 55, 22429, 75405, 127056, 34162, 257012, 37300,
    27910, 40821, 35516, 143046, 82149, 206055, 82085, 22396, 80305, 89909, 160922, 10271, 76367,
    811, 164616, 206461, 319967, 105499, 209547, 134700, 341791, 47855]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [88360, 75414, 75405, 230812, 27434, 63117, 22396, 37825, 9141, 69, 54810, 75579, 102364, 75493,
    48236, 129397, 82149, 98406, 31574, 9218, 127056, 119925, 144821, 242793, 109529, 222128,
    34760, 49487, 261604, 229977, 232513, 27527, 55001, 318451, 9678, 104133, 35516, 120043,
    91408, 22781, 226002, 158964, 154018, 267327, 100820, 257034, 285105, 77171, 119720, 33611,
    164616, 119897, 100835, 63672, 202457, 296424, 303607, 240204, 89909, 38705, 10241, 171016,
    48474, 114119, 51676, 226160, 23844, 104544, 921, 64300, 196606, 240235, 137265, 155063,
    41167, 9397, 80403, 104782, 10420, 100856, 76367, 23878, 844, 243088, 191598, 101157, 257579,
    260860, 181283, 76544, 89337, 28076, 901, 64100, 83404, 317409, 50329, 156090, 256910, 41613,
    1880, 128285, 191784, 76767, 28712, 54534, 51306, 10271, 219624, 247066, 83339, 144862,
    235674, 76283, 100905, 156071, 65282, 210111, 207205, 299542, 33947, 58713, 207413, 135178,
    122880, 12577, 147552, 261497, 195450, 145967, 306013, 57445, 177517, 58489, 93937, 52850,
    13784, 89835, 132559, 195392, 105712, 41093, 38484, 114345, 11105, 112087, 41412, 111160,
    2250, 138014, 155677, 159090, 266060, 80889, 236843, 28012, 209238, 159213, 163133, 77322,
    30438, 173781, 134956, 57132, 112177, 13149, 92940, 147829, 101689, 3576, 186227, 118205,
    227022, 43343, 128304, 279831, 13427, 258656, 243377, 67755, 185764, 209142, 262343, 166870,
    253064, 132494, 226631, 161791, 257926, 225164, 154398, 52071, 191743, 192222, 38081, 68211,
    36432, 29259, 348533, 67203, 215928, 32520, 175476, 251816, 287207, 241705, 300431, 251869,
    311947, 107069, 115921, 212040, 216457, 321500, 167064, 16036, 174053, 259104, 307687, 333331,
    314665, 306377, 287576, 339278, 307793, 116801, 79213, 333938, 206303, 354336, 95379, 45106,
    228205, 306537, 6501, 337113, 349011, 230180, 276826, 324943, 276916, 358092, 338764, 326099,
    187095, 320985, 324530, 174548, 288165, 337177, 272750, 168224, 329073, 191067, 329641,
    294960, 270850, 318064, 21037, 108413, 241936, 354677, 21238, 88197, 356230, 308491, 102112,
    319855, 255869, 109260, 202141]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [54796, 40280, 246885, 214808, 158848, 40812, 163206, 54968, 127017, 50866, 27563, 22382,
    109549, 37654, 102208, 87110, 336, 111520, 671, 33571, 27756, 23213, 48277, 99599, 146749,
    10227, 225904, 241048, 263238, 75855, 27608, 127188, 31422, 51658, 221780, 89542, 49663,
    136904, 34825, 161673, 111103, 1649, 185206, 104946, 155467, 23838, 127435, 76333, 41379,
    56006, 134932, 103461, 38597, 24317, 65044, 165460, 58727, 135229, 54467, 83930, 53496,
    171546, 243726, 171557, 92449, 44079, 16186, 167132, 349141, 358102, 357847, 281230, 278371,
    264915, 191242]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [27469, 54796, 246885, 40280, 158848, 257560, 127017, 50866, 40812, 54968, 22750, 48277, 314635,
    22382, 249172, 49584, 242886, 30955, 22822, 23213, 111148, 120104, 111103, 10009, 55845,
    10227, 55770, 91065, 263238, 158893, 146749, 252676, 1649, 221780, 117864, 84072, 136904,
    257057, 263228, 241048, 86924, 104838, 171546, 173949, 31422, 104946, 22894, 49663, 41379,
    56006, 134932, 89452, 309677, 41572, 144876, 51871, 165460, 185628, 248964, 135229, 54467,
    222470, 3925, 148430, 314908, 110677, 358102, 144624, 323009, 88191, 265112, 191242]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [90931, 214808, 29828, 75721, 54968, 37654, 22525, 213, 41070, 52732, 203530, 146855, 271,
    146655, 181297, 671, 223549, 206055, 34825, 249172, 27756, 76305, 242886, 9644, 260705, 23838,
    55604, 263187, 214088, 170557, 34197, 75855, 127322, 127188, 120069, 111103, 51658, 76333,
    49663, 117864, 76424, 134932, 136904, 111149, 263228, 311117, 83930, 130087, 53496, 243726,
    176702, 31125, 55710, 10176, 1668, 63919, 155467, 127435, 89542, 10839, 114137, 93523, 137675,
    207169, 155540, 185295, 165460, 185351, 248965, 235097, 267502, 226592, 209312, 271204,
    253426, 148430, 148462, 212022, 44079, 233267, 358102, 321869, 149788, 228357, 281230, 278371,
    264915, 354729, 221241]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [40280, 246885, 214808, 90931, 257012, 22429, 158848, 257560, 29828, 37300, 100632, 22525,
    40812, 50866, 23213, 249172, 55544, 22822, 206055, 181297, 671, 242886, 146749, 27756, 120069,
    266027, 55845, 55770, 91065, 263238, 75855, 146655, 48277, 51658, 221780, 2144, 250425,
    263228, 241048, 86924, 146855, 170557, 185295, 171546, 243726, 176702, 50742, 31422, 267254,
    160922, 260705, 55710, 1649, 10176, 104946, 203226, 155467, 117864, 164731, 93523, 247272,
    309677, 103903, 98670, 2365, 12185, 135080, 185351, 248965, 260770, 39447, 267502, 209312,
    83930, 171557, 148430, 148462, 314908, 110677, 279211, 264915, 265112]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [88362, 27469, 75422, 219397, 75405, 230814, 40280, 27434, 22396, 63117, 37277, 37825, 37300,
    158848, 22429, 100632, 30955, 63139, 40812, 75579, 48236, 257012, 127056, 50786, 242793,
    98406, 257560, 249172, 129397, 222128, 22822, 82149, 102364, 158893, 75687, 23213, 22382,
    27700, 229977, 119925, 22577, 55001, 257049, 50866, 146655, 109529, 22781, 35516, 170030,
    40821, 206055, 181297, 89909, 100665, 49487, 48277, 242886, 100835, 9397, 232513, 127188,
    203551, 181283, 84072, 794, 164616, 64300, 263228, 263238, 91408, 10009, 2128, 117864, 844,
    91065, 137265, 100366, 1588, 10241, 251610, 247066, 1272, 901, 811, 64100, 240204, 41167,
    309677, 147357, 237321, 1378, 22894, 203226, 10271, 221780, 76367, 55845, 11105, 30055, 86924,
    34935, 89452, 323550, 89500, 238185, 98662, 144876, 135080, 260860, 144168, 87058, 165461,
    104884, 248964, 260770, 33998, 201699, 191784, 22750, 252676, 160922, 226151, 1649, 104519,
    55604, 100828, 23878, 63999, 257057, 104552, 112087, 146855, 297403, 89733, 2250, 138014,
    161247, 266050, 155863, 173374, 114224, 210111, 28012, 247320, 104838, 56540, 11900, 57132,
    33947, 39312, 114252, 34981, 185600, 207413, 92940, 15292, 241308, 128247, 128285, 156143,
    227022, 31987, 128312, 147609, 105337, 261497, 195450, 43465, 202670, 58829, 222470, 313351,
    93937, 237979, 257926, 24703, 226486, 13784, 34020, 215928, 247616, 134673, 270139, 251816,
    106648, 132559, 139133, 320110, 249620, 206127, 212040, 314665, 252481, 110677, 178416,
    157319, 94928, 333938, 59287, 204467, 238912, 95379, 45553, 134700, 223020, 326099, 256693,
    174548, 337177, 191067, 341985, 229470, 142138, 318064, 169571, 265112]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [246885, 54796, 127017, 154018, 75493, 33611, 54814, 119897, 303607, 9141, 49584, 9444, 10227,
    55463, 299542, 120104, 51306, 41245, 56006, 144862, 65282, 236081, 209238, 207205, 29049,
    173781, 243157, 132380, 4476, 122214, 101298, 192222, 188740, 32520, 67309, 195392, 314908,
    306377, 287576, 300551, 286948, 323009, 202423, 180778, 319855]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [21, 246885, 54796, 9083, 55, 9122, 75461, 34162, 119897, 9492, 104151, 49584, 9444, 120104,
    260705, 49574, 10227, 303607, 54814, 41245, 164731, 236081, 129620, 88474, 243157, 57164,
    143228, 4476, 122214, 101298, 188740, 358126, 332669, 300551, 286948, 323009, 202423, 180778]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [246885, 29828, 154018, 83095, 27756, 75493, 54810, 34197, 321808, 303607, 214808, 55463,
    317409, 9141, 50742, 104151, 63483, 285105, 260705, 49574, 114119, 2365, 63672, 267254, 51306,
    155467, 83339, 266027, 164731, 196606, 209238, 207205, 77322, 299550, 129620, 39447, 209312,
    192222, 175476, 287207, 148462, 287576, 45110, 324530, 85185, 319855]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [21, 29828, 9083, 75493, 170014, 83095, 158964, 9492, 34162, 40928, 104151, 23020, 100813,
    260705, 82346, 2365, 175482, 54814, 50742, 51306, 155467, 49574, 81050, 23470, 266027, 164731,
    921, 197269, 242228, 87389, 236081, 77322, 129620, 122214, 285201, 241803, 261544, 350055,
    332669, 271576, 45106, 337578, 191440, 202423, 180778]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,7,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,5,8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,3,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,1,8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,7,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,5,8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,3,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,3,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,1,8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,1,4) (1,1,0) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-1,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-3,8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-5,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,-7,8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-1,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-3,8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-1,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-5,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-7,8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-3,4) (1,1,0) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,7,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,5,8) (1,1,0) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,3,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,1,8) (1,1,0) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,7,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,5,8) (1,1,0) R04.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,3,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,3,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,1,8) (1,1,0) R04.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,1,4) (1,1,0) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-1,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-3,8) (1,1,0) R04.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-5,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-7,8) (1,1,0) R04.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-1,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-3,8) (1,1,0) R04.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-1,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (2,1,4) (-5,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-5,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (2,1,4) (-7,-7,8) (1,1,0) R04.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,-3,4) (1,1,0) R04.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,-1,2) (1,1,0) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (2,1,4) (0,0,1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo6.R04.PosZ
