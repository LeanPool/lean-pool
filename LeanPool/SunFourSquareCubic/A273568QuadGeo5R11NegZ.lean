/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R11Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R11.NegZ
/-- Packed bitset 0 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask0 : Nat := sunMask% [
  "5ff5f5d5f5577df55f55f555g12/ddffdf5ff7f5dffdddffffff55f575ffffffdfffdffffddff7f575ffff",
  "fff5f5d5ddfffdffffff5dff755fdf57d75ff77fdf5f555ff7557ff7dddfff55ff577f7ff7ffffff777f77",
  "557f7fffffffdfdfdfffdfdf57ff7f555f5f555f5ff57ff7ffffffdddfff4f64dfc4c44f6c44ff644f4f44",
  "ecffcccccf444f4f4f44cfdffddf74c44f44647fffffffdddfdffffffffeccef4f5f6f4f44ff445fffffff",
  "ff5f5fff4f5454c44f45ff464fffffff446cf6deccfccccfdcffffffdffdfd74444ff4f47fffffffdddfdd",
  "efccfc46f46c555ff5566c44f47ff4ffffff5f7f75ffe676f4cc46fcc44ff4c4c6fffffffcccccf4cf44ff",
  "e666fffdddf4c464f4e47g15/ccccffeeeef5dff4f4c444f4dff4fffffffddf756f745fe6654f7d75df646",
  "44f64fcffecfccfe46f4fef645fffffdf76666g14/dffdfefedcf77757f65ffcf6c6f4fe47g10/d7f7g121",
  "/5f4f5fc4446f6c5cff4544444cfcf6cccccc766fff4f4446ffffff7444444464fcffffffddfffdefccced",
  "fddfd455f6c666666g18/cf44f5c6c4f5ef4cffc446f5c46cffccfcfdc44ff5cf4ff5dffdfff44cfdd464f",
  "5ffffffdddffdefccfdc646f5c5dff5c444f5e67ff7g12/4f445fc444446c444f444444ccecfecccfce44c",
  "f446f444fdffdddfcccfcccecfcfffffffdffddefcccc464464655f4445c444445ff4ffffff5d5f75g120/",
  "5f5d55c44c646c4cff4ccf4fffffffdcecdc44fff45f5d55dffddf744c44ccecffffffffdddfddefccfc4f",
  "4c644f5f544f4c444f5ff4ffffff5d5ff5cfcdfcc545e47c45efcccdec446dfecdcdec444f6cff4f65dffd",
  "fdf445645d7575ffffffdfdffdffcdef564d64455f64fc55644f5fffffffffdd5ff5ffc5ffc444ff6c44ff",
  "4444ff44ecffccccff555ffffff5ffdfffffff44ff4464ffffffffdddfffefccff6e45ff455fffcfccg14/",
  "5d5fffcfcdfcffffffffdddfcccdcceeefffcccdcccccfcdefefeedffdddfccdccccfdfcg12/efefeecfcd",
  "efffffffcccdcfdcdffcffffffdddffdcff4f6e666f6fc44cfd4f4c4c46cf6ccccccc5cfc4ffffffdffddd",
  "f444c5g18/efccccc644e4f77ff7d555d5e45ff4fffffffd5ff5cfecddffffff6c644f575d55446cf7cccc",
  "cd77ff77ff444fdffdddf44445c4647dffffffdddfddffddfd464465455f55eccccd677ff7fffffffd5f7f",
  "ffffffc44fff6c4fffc44fffcfffffcfcfff444fffff4fffdfffff754fff5f6fffffffffdfdfffefcfff56",
  "5fff6f7fff666fff445fffffffffdd5fff4f44f4dddddd6c544f666667cfecf6ceccceffffff4ff44cfffd",
  "fd776666f464f4ffffffdddfdfefeccc66fe66455f44f444444c5ff4ffffff5d5f75cf6454ff66666c444f",
  "56f4f4c46cffccccce555f554f4444g12/466c7ffffffffddfddefcccc66f666455f4f444c4ff55ff5ffff",
  "ffdd5f756f6676e666766c464f444645446ef6ccceccffffffef4644ffffdd74f6444c6774ffffffdddfdf",
  "efcecc4e5664455f44444644g18/cfccdce44c4c6ced4f54cf64446cf6ceeccc564f444ffc44fffddd754c",
  "45446c74ffffffdddfdfefccecffffff555ff54f4c446e7ff7ffffff5f5f755fd557d75557fd555f555f57",
  "5ffff7dddfdf755f575f7557dffddf755557dg11/dddfffffffdf575577d75fd755ff5ffddfffffffff5d5",
  "f774ffc5fc4f4f46cfc4fffffff44fcf6ccfecc44ff6f4ff644dfffdd74ff5f44f47cffffffddffffefffe",
  "c46f4f4fdffcc46f45444fff4ffffff7dff75"]

/-- Packed bitset 1 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask1 : Nat := sunMask% [
  "5ff5f5d5f5577df55f55f555g12/ddffdf5ff7f5dffdddffffff55f575ffffffdfffdffffddff7f575ffff",
  "fff5f555ddfffdffffff5dff755f5f57d55ff77d5f5f555ff7557ff7dddfff55ff577f7f77ffffff777f77",
  "557f7fffffffdfdfdfffdfdf57ff7f555f57555f57f57ff7ffffffdddfff4f645fc4444f6c44ff444f4f44",
  "6cffcccccf444f4f4f444fdffddf74444f44647fffffffdddfdffffffffeccef4f5f6f4f44ff445fffffff",
  "ff5f5f7f4f5454c44f45ff464fffffff446cf6dcccfccccfdcffffffdffdfd74444ff4747fffffffdddfdd",
  "efccfc46f464555ff5566444f47ff4ffffff5f7f75ffe676f4c446fcc44ff4c446fffffffcccccf4cf44ff",
  "e666fffdddf4c464f4e47g15/ccccffeeeef5dff4f4c444f4dff4fffffffddf756f745fe4654f7d755f646",
  "44f64fcffecfccf646f4f6f645fffffdf76666g14/dffdfefedcf77757f657f4f646f4f647fffffffff7d7",
  "f7g121/5f4f5fc4446f6c54ff45444444fcf6cccccc766fff4f4446ffffff7444444464f4ffffffddfffde",
  "fcccedfddfd455f64666666g18/cf44f5c444f5ef44ffc446f5c46cf7ccfcfdc44ff5cf4ff5dffdfff444f",
  "5d464f5ffffffdddffdefccfdc646f5c55ff5c444f5e67ff7g12/4f445fc444446c444f444444ccecfeccc",
  "fce444f444f444fdffdddfcccfcccecfcfffffffdffddefcccc464464455f44454444445ff4ffffff5d5f7",
  "5g120/5f5d55c44c646c4cff444f4fffffffdcecdc44fff45f5d55dffddf744c44ccecffffffffdddfddef",
  "ccfc4f4c644f5f544f4c444f5ff4ffffff5d5ff5cfcdfcc545647c456fcccdec446df6cdcdec444f64ff4f",
  "65dffdfdf44564557575ffffffdfdffdffcdef564564455f64f455644f5fffffffff5d5ff5ff45ffc444ff",
  "6c44ff4444ff446cffccccff555ffffff5ffdfffffff44ff4464ffffffffdddfffefccff4645ff455fffcf",
  "ccg14/5d5fffcfcdfcfffffffddddfcccdcceeefffcccdcccccfcdefefeedffdddfccdccccfdfcg12/efef",
  "eecfcdefffffffcccdcfdcdffcffffffdddffdcff4f6e666f6fc44cfd4f4c4c46cf6ccccccc54fc4ffffff",
  "dffdddf444c5g18/efccccc644e4f77ff7d555d5c45ff4ffffffdd5ff5cfecddffffff6c644f555555446c",
  "f7cccccd77ff77ff444fdffdddf44445446475ffffffdddfddffddfd464465455f55cccccd677ff7ffffff",
  "fd5f7fffffffc44fff6c4fff444fffcfffffcfcfff444fffff4fffdfffff754fff5f6fffffffffdfdfffef",
  "cfff565fff677fff666fff445fffffffff5d5fff4f44f4dddddd6c544f6666674f6cf6ccccceffffff4ff4",
  "44fffdfd776666f464f4ffffffdddfdfefeccc667666455f44f44444445ff4ffffff5d5f754f6454ff6666",
  "6c444f54f4f4446cffccccce555f554f4444dg11/46647ffffffffddfddefcccc66f666455f4f44444ff55",
  "ff5ffffff5d5f756f6676e666766c464f444645446ef6ccceccffffff4f4644ffffdd74f644446774fffff",
  "fdddfdfefcecc465664455f44444644g18/cfccdcc44c446c6d4f544f64446cf6cceccc564f444ffc44fff",
  "ddd754c45446c74ffffffdddfdfefccecffffff555ff54f4c44667ff7ffffff5f5f755f5557d55557fd555",
  "f555f575ffff7dddfdf555f575f7557dffddf755557dg11/dddfffffffdf575577575f5755ff57fddfffff",
  "ffff5d5f774ff45fc4f4f46cf44fffffff44fcf6ccfecc44ff6f4ff644dfffdd74ff5f44f474ffffffddff",
  "ffefffec46f4f4fdffcc46f45444fff4ffffff5dff75"]

/-- Packed bitset 2 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask2 : Nat := sunMask% [
  "fffffffff7f7fff77g25/dg17/5ffd77g10/dfffffdg56/d5ff7dd7ff7g30/dg11/dfdfffffdfffffffff5",
  "f5fff5f5f7ffd7g22/6f7ff6e76ff7d5fdfefeefffeefeg19/74cf7f6f657ffffffffddfdg13/cf5f6g21/",
  "5g10/eff77ffff6ffffffffdfdfffeg19/dfdfefffffcff7g11/dg14/dfff7fefff7fffff5g11/7fffffff",
  "6fef6fef6fff5f5f7fffffffeefddg19/4dg23/ccdcfffffff5dff6f5dff5ffdff4fffffffddff7g252/7f",
  "7fff7777f7fffff7g30/7777g32/77ff77g24/e6f6ffef7efffddffff66cffeefcffffffffefcffffffdff",
  "ffeffff4f4fffffffffddg15/e7ffffe45fffe67g24/66eff7effff55fdffffffffefeeffffffffcdeffff",
  "dfdffcffcffecfeg11/dffccefffffffff5fecffdf6cff5ffcffffffff5f7dg129/e6fffffffffdg12/dfd",
  "g15/dg11/cg10/dffdfffcfcffffffff5f74ffdfe4ff7g11/dffdfffffffff7effff7effdddfdfffffffff",
  "defffffffffdfedfffdfdfcff75fd7575ffffffffdffdg13/dfff5ff5f65g13/dfff5g13/effffddfdffde",
  "fcffceecg14/dg11/dg17/efeeffffffffcdffffcg18/dg25/dddg23/edffdddfddffdcdfdfcg17/eg12/c",
  "dg31/ef6g11/7ffeefeffecccg15/ddffffff5g20/cfcfffffffff7fffff5ff5ff5ff4ffffffff7ff7g14/",
  "7f6ffffff7cf6cf7g18/dffddfff4f7fdf757fffffffdfdfddffddfdffffff4f5ff7efdfef6f7g11/5f7ff",
  "fffffe6ffff7ffffff7ffffcg19/cfffdfffff77g16/dfdfffffdfffffffff7fffff76ffff6fdg27/7e766",
  "f7777f7dffdffdefccg10/efefffdfd776f7efd75fdg14/eedcffffffd77f7ff5ff67fcfffcfffffffd7ff",
  "7g10/e6ffffff5ffff5cfffffdfffdfffffffcfffccg12/4g15/ddffffcdffffff5fffff5g10/7g11/5fff",
  "ffff6f676fffefff5d7d5ffffffdefecfffffffffceceffffdd76ff76dceffcg14/deccfffffff5df64g31",
  "/7ff7f6fff6f5fdfffc66fffdeeccfffffffcffccffffddf774fff466c7g16/dffffffff7f7fff4f5f6f6e",
  "7g255/"]

/-- Packed bitset 3 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask3 : Nat := sunMask% [
  "g42/dg33/dg62/ddfffddg46/dfdg64/dffdg32/dg17/dffdg13/dg45/eg14/eg21/dfefffffeg14/dg14/",
  "dg43/efffdg15/dg19/cg35/dg12/dffdfffffffddg375/effefffddfffffffffeefeffffffffefcg11/ef",
  "fffefefffffffffdg16/eg11/eg32/eg16/efeeffffffffcfefffffffffcffcfffefeg11/dg16/ecffffff",
  "ffdffdg11/dg140/dg14/dg38/dffdg14/dffdg40/effdfffdg10/eg20/cfffdg17/dg13/dfffdg23/dg31",
  "/efeg14/dg41/cdg23/dg26/ddg23/edffffdfdfffdfffffeg86/efccg71/dg156/dg19/cg27/dfdg183/d",
  "ffffdg18/cffffcg29/dg12/dg49/dfddfffffffffeefffffffffcffeffffddfffffeg31/ddfecg36/efff",
  "ffdfdfffdfffffdfeg23/cffffffeg38/eg257/"]

/-- Packed bitset 4 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask4 : Nat := sunMask% [
  "g15/7g26/dg33/dg62/d5ff7g50/dg23/5fffff7g22/effff7ff7ff7f5fdffffffffeefeg19/7ecfff7f77",
  "g10/dfdg13/df5feg21/5g10/efff7ffffeg14/eg21/dfefffffeg14/dg14/dfff7fefffffffff5g11/7g1",
  "1/7fff7fffdf5f7g11/dg19/ddg34/dfff7ffdffdffdff5fffffffdfff7g252/7fffff7ff7g38/7ff7g37/",
  "7g24/efffffeffefffddfffffffffeefcg10/cffffffdffffeffffef6fffffffffddg15/effffffe5fffff",
  "7g25/effffeffffd5fdffffffffefeeffffffffcfeffffdfdffcffcfffeg13/dg20/dffcffdffcg262/eff",
  "ff7efffdg13/efffffffffdfeffffffffeffffff77g10/dg23/5feg37/dffdfffffffffefcg14/dg118/ed",
  "ffffdfdfffdeffffeg86/edcdg23/dg312/7ff6ef7ff7ffffffffdefceg16/dff7g35/dfffffffffeffeg1",
  "1/dg15/7g11/5g18/cffffeg12/6g16/dg12/5g16/7g19/efffffffeffffd7d5fffffffefedfffffffffcf",
  "feffffdd7efff6fefffeg25/ddffcg36/6fffef5fdfffffffffdfefcfffffffcfffcffffddf7f4fffeffeg",
  "26/7f7fffff5fef6f7g255/"]

/-- Packed bitset 5 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask5 : Nat := sunMask% [
  "fffffffff7fffff77g25/dg17/5ffdg12/dg62/dfff7fffff7g73/dg23/6f7ff7ef7ffff5fdffffffffeef",
  "eg19/74cf7f7f757g11/dg13/df5f6g21/5g10/eff77ffff6g14/eg19/dfdfeg20/dg14/dfff7g11/5g11/",
  "7fffffff7fff7fffffff5f5f7g31/5dg34/5fff7ffffffffdff5ffffffffdg255/7f7fff7777f7fffff7g3",
  "0/7g71/ef7efffddffffffdffeefcffffffffefcffffffdffffeffffcfcfffffffffddg16/7g37/66fff7e",
  "ffff57fdffffffffefeeffffffffcfeffffffdffcffcfffefeg11/dg14/5ffcffffffff5ffcffffffff7f7",
  "g131/6g24/dg41/dg16/75g23/dfffffffff7effff7eg17/eg11/effffffffeff7fff777g68/eg16/eefeg",
  "107/ddg25/dffddfffdffdcdfdfcg65/7g11/7ffffffffedcg24/5g32/7g11/7ff5ffffffff7ff7g14/7f6",
  "ffffff7g32/6f7fff757fffffffffdfddg12/6f5ff7ffffff7f7g11/5f7g252/7ffffff5ffff5dg17/cg17",
  "/4g16/dg12/5g16/7g11/dfffffff7fe7ffffefff5d7d5fffffffffedfffffffffefdfffffdd77ff76ddff",
  "fdg25/5df74g31/7ffff6fffff5fdfffff7fffdeefffffffffcffffffffdff775fffeffeg26/7f7fffffff",
  "ff6e7g255/"]

/-- Packed bitset 6 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask6 : Nat := sunMask% [
  "g12/7ff77f57f555g18/dffffddffdddffffff5dfd75ffffffdfffdfffffdg31/5fff75g23/77ffff7g10/",
  "77g18/dg11/dg21/7g19/dg11/e6e76f6ef6g15/cfcef464f6g13/75cf7f4c6f7fffffffdfdg17/5f6ffff",
  "fffeddfffffffff5f5fffffffffe66f7fff666fffffff547cfffeecffceefdg10/dff75647g13/ddffdg14",
  "/5g11/47fffffffff7f7g10/6eff6feef7ff5d5d7fffffffeeffef6cf54g13/5cffdfdfd7g15/cddcfffff",
  "ff5fff6fffffffcdffcffffffffdf7g32/cfdg10/eeg10/eeg15/dfffffffdfffffffffdg11/dg11/dg136",
  "/7f7fff55555f7ffff7fdddff77ffffdfddfffffffffdddfd5dfffdffffffddfffdffdddffffffff55f7dg",
  "33/7ffef6ffff557ffcfedffecfdffc65fffcfdffffffdfff76ffffcf5ffffffffdddfffeffdg46/666e7f",
  "666f5f577ddfeefeffcffedfcfefffefffdffffdffcefcdfeefcg11/dffceefffffffff5f7cffffffff5ff",
  "cffffffdfdg130/efeefeefeg17/dddffffffdffdfdfffddfffffffdcfcffffffffdfffddeffcfcg10/dcf",
  "fffff6ffffcffffff5dfff5ffffffe7f7ee7ef7efffffff66fffeefffee76ffeg14/7f77e7ff77g26/7g34",
  "/e676fffe76ff7f77ff66feffeefeg22/77ff6ef6g14/effefffffffff77g21/7f7g21/dfdddfefefffffe",
  "feeefffcfefefffdffddfffcdfccdfdfcg12/efeg23/dfffffffffdddfffffffffefeffeffefffdffdddef",
  "effeefcfcccfffecffffffdffddfffddfdg20/dfcg19/efdffcg24/7f666f57fd55676ef7fffffff7ff77f",
  "fffffdffdddf7667fcd657fffffffdddfddffdffdfffffff55ff7ffffff777g10/d5f7fffffffeeefff6e6",
  "ffff77fffcfffffefcfff464fffffdfffdfffff754fff5fefffffffffdfdfffffeg11/7fffffffff6f7g10",
  "/d5g131/66e6ffffff57f5f5c46cfffddddfffdfdfdfccddg12/4f6cfffffffffdffddefdffcfffffff55f",
  "dffffffff55ff5fffffffd5ff5fffffff766f6fffeef555755776ffffdfecfffffffffeedfffffdd77f674",
  "5d6f75ffffffdddfdfffdfddfffffff55f6cg31/77fff6fefff55dffff46ffffeecff564fffcffcfffffdf",
  "f755dff6f6eg16/ddfffffffffd5fffffffff6e7g141/e6f6f6eeff6g13/edfeccc6ff6fcffedddffffdf7",
  "ff7fcfff7cg12/efffedg10/ddfffffff5fff4fffffffdff75"]

/-- Packed bitset 7 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask7 : Nat := sunMask% [
  "g12/7fff7f5ff5dg19/dfffffdffddfffffff5ffdg12/dfffffdg60/7fffff7g64/7g32/6ffff6eg40/75c",
  "f7f4f6f7g27/5f6g19/7f5g10/eff7fffff6g14/eg19/dfffdff7g17/dg14/dg35/7fff7ffff7ff5fdf7g3",
  "1/5dg23/ddddfffffff5g12/dffdffffffffdf7g253/7f7fff7555dffffff7fdfdffffffffdfddg14/5dff",
  "fdffffffddffffffdddffffffff55f7dg36/effffff55ffffffdffecfdffffffffefdffffffdffffeffffc",
  "fdfffffffffdg56/6eff7fffff57fdffffffffeffeffffffffeffffffffdffcffcffeefcg11/dffceeffff",
  "fffff5ffcffffffff5ffcg142/efeg22/dg24/dg16/dfffffcg11/dffffff6g16/dffffffefffef7effeg1",
  "3/efffeg23/7f7ff77g68/eg16/eefeg44/effeg59/ddg11/eeg15/ddfffdffdfdfdfcg38/dg26/effffff",
  "fffddfffffffffefcg24/dg22/eg21/dffcg26/7f6f7ffdd5ff7ff7g21/dddff6f7fef657g11/ddffdffdf",
  "fffffff5ff7ffffff7f7g11/5f7g251/e6ffffff5ffdf5dffdfffffddfffffffdfffddg12/4ffcg12/ddff",
  "fffdg10/dg12/5g11/5fffffff7fff6fffffff557d5fffffffdfedfffffffffefdfffffdd77ff765d6f75g",
  "14/dfddfffffff55f7cg31/7g10/5fdfffff7ffffeefffffffffcffcfffffdff75ffffefeeg17/dg10/7ff",
  "fffffff6e7g142/6fff6g22/eeg17/dffff7fffff7cg17/dg11/dg19/dfff5"]

/-- Packed bitset 8 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask8 : Nat := sunMask% [
  "c4f44c66f66e4cf44c46f44cffffff44f4ccffffff45f44c55fd5f65f55c46f4cc66ff7efdfddd5dff5dff",
  "ffff45f64ccfffcfccffec44f44c55ff4cfdd57ffff77fffdf75fddf75fff777fdd575fdd7f5fff7f7ffff",
  "fffdf77dffddfdfff7ffffddfdfdf5f5ffffffffd575ffdf75fddffffddf75fdd57544c46ff6f6ff4c54ef",
  "4f446fff666f4444ef4444efffffff46ecef55d57f4f646f66f67fddddff44456fffffff4f446f4f4f6f44",
  "ffff44446f55546ff46445f6f667fc7445f76447ff6647f46445f46fc5f46f45ff6c4df46555f46f45f6f7",
  "7ffffddg14/57555ff6f77f67f45f4f45df57447fffffff7f777fd5555f5f555ff75f7f55757f555f7ffff",
  "fff77f7ff55f55f55555f7f77ffdddddfd5555fffffff57557ff5f55f55f55ff5f55f55555f444f5ffffff",
  "6e7667ffffffcf644f55d5554444c5444445446c4d444775555f5f66667fffffff555555ffffff4544454f",
  "4f4dccdfdd6f4445555647g120/c4445766f67f4c545d454455ff6457444c55ffffffdcccdd446c5d44455",
  "54444f56766ffdddfdf444455ffffff4555554fff55445f55e66677557f5f644f446fff676c5f45644f4ce",
  "fefcee44fff645fc4644f54ff6f4c644fd4f44f4666ff7efddfdd644f44ffffff65cf44ff4fc4645f44fff",
  "fff757f4c4f446ffff66e6f546c4f446ccf646f6fef6ecfcfec4f446e4fec6c4f4ffc4f4c6cff667fdffdf",
  "d4f446fffffff4f44ec6f4f6c4f5f6c4f446c5f547c445f4f66fff64ed4444cd444ff74467e7e665454c6f",
  "c5c44c47ccc44555fcedfcc6e767eddddfd4f7fccffffff5574446f7f66445f45ffffffd5f4445cff4566f",
  "f66ccff44ffffffcfff4655ff4c44ffc444fff444ff4cccffdfccffcc6fff7eddffdd56ff44ffffff55ff7",
  "54fffc444ff4fc4ff4f55ff44c644cf66f66f5c54cfd4c44fcffcff44444f4444df64444f446c4fc4455f4",
  "c544f66667fdddddg13/454f5f5f5f5f445f6f444f4f55f46f66444467f6664e544546444fcf644666666f",
  "6644c4cecffc466d4cffffff464644eefefeffffff46f454fffffff74444cfdfcc465f44cecccc57546f45",
  "54f4fff6664d5f44677666ffffff4d544c6554c4555444c57c4f4555f4c5f46c67767effffff4f5f45ffff",
  "ffcff4444f5f44455f4f45f6f455ff4f4f45f66ff7f6ffffff4f6546cf65464f454f5ff5d54ff54fffffff",
  "5ff5554f4544efeffedfdddd6f7f66ffffff4f45cf4f4f44ffffff4f47447f77666e44446ef66ffe75446e",
  "f444ef6446ffffff6e44c4ff557fffffff7e45556e444fffffffffdddf6f44f5ffffff6f44546f4f446e5f",
  "446f44447f544cg120/644f44eefeee4c544455555fcf64664444644454c4766e76467c4c44c55cg12/ddf",
  "ddd4f4444ffffffcf4d4f4f4f454c5f44444444ff54464f6fc56ff6e64ff4cf4f5cc4cfe4c64f44dfff44c",
  "44f44c4cf6cceff67f64f4cc46f6efedffddd5f55d5ffffff5f5dd54fcfc44f5fc46f45c45f54c4766677f",
  "6f6765c5c54555555ffffffd45456dfccfc546554f46cdc54f554544f54766e7eddfddd5f4454ffffff554",
  "4545f4f5c767f76744454555456dfdddf66f67ffcd54f55555fcf644f44444f4444cf64f4cff5ec4f64455",
  "fcdcccf66667fffffff44f44fffffff55444f4f4f4f4c5f4fecdccf5f544g121/44fc5466f666cdffec55f",
  "f55cff44eeefeee44f4ef44fc4c44fcfc55ff554ef46477f77ffdfddd44f444fffffff7f4c4cfffdc55ff5",
  "567f66655f464"]

/-- Packed bitset 9 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask9 : Nat := sunMask% [
  "44f44c66f66e4cf44c44f44cffffff44f44cffffff45f44c55fd5f45f55c44f44c66ff7efdfddd55ff5dff",
  "ffff45f64ccfffcfccffec44f44c55ff4cfdd57ffff777fddf75fddf75fff777fdd575fdd7f5fff777ffff",
  "fffdf775ffddfdfff77fffddfdfdf575fffffffdd575ffdf75fddf7ffddf75fdd57544446ff6f6ff4c546f",
  "4f446fff666f44446f4444efffffff446c6f55557f4f446f66f67fddddff44456fffffff4f446f4f4f6f44",
  "ffff44446f55546ff46445f6f667fc7445f56447ff6647f46445f46fc5f46f45ff6c4df46555f46f45f6f7",
  "7ffdfddg14/57555ff6f77f47f45f4f455f57447fffffff7f777fd5555f5f555ff75f7f55757f555f7ffff",
  "fff77f7ff55f55f55555f7f77ffdddddf55555fffffff57557ff5f55f55f55ff5f55f55555f444f5ffffff",
  "6e7667ffffffcf64475555554444c5444445446c4d444775555f5f66667fffffff555555ffffff4544454f",
  "4f45ccdfdd4f4445555647g120/44445766f67f4c5455454455df6457444455ffffffdcccdd446c5d44455",
  "54444f56766ffdddfdf444455ffffff4555554fff55445f55666677557f5f644f446fff676c5f45644f44e",
  "fefce644fff645fc4644f54ff6f4c644f54f44f4666ff7efddfdd644f44ffffff654f44ff4f44645f44fff",
  "fff757f444f446ffff66e4f546c4f446ccf646f6f6f6ecfcfec4f446e4f6c6c4f4ffc4f446cff667fdfddf",
  "d4f446fffffff4f446c4f4f6c4f5f6c4f446c5f547c445f4f66ff764c5444445444ff74467676665454c6f",
  "45444447c4c44555fccdfcc66767eddddfd4f7f44ffffff5574446f7f66445f45ffffff55f44454ff4566f",
  "f664cff44ffffffcfff4655ff4444ffc444fff444ff4cccffdfccffcc6fff7eddffdd54ff44ffffff55ff7",
  "54fff4444ff4f44ff4f55ff4444444f66f66f5c544f54444fcffcff44444f4444df44444f446c4f44455f4",
  "4544f66667fdddddg13/454f5f5f5f5f445f6f444f4f55f46f46444467f6664e544546444fcf644666666f",
  "4644c4cecffc466d4cffffff464644eefefeffffff46f454fffffff74444cfdfcc465f44cecccc57546f45",
  "54f4fff6664d5f44677666ffffff4554444554c4555444457c4f4555f445f46467767effffff4f5f45ffff",
  "ff4ff4444f5f44455f4f45f6f455ff4f4f45f66ff7f6ffffff4f4546cf65464f454f5ff5d54ff54fffffff",
  "5ff5554f4544efeffedfdddd6f7f66ffffff4f454f4f4f44ffffff4f47447f77666e44446ef66ffe55446e",
  "f444ef6446ffffff6e44c4ff557fffffff7e45556e444fffffffffdddf6f44f5ffffff6f44546f4f446e5f",
  "446f44447f5444g120/444f44eefeee4c544455555fcf64664444644454c4766676447c4c444554g12/ddd",
  "ddd4f4444ffffff4f454f4f4f45445f44444444ff54464f4fc56ff6e64ff4cf4f54c4cf64c64f44dfff44c",
  "44f44c44f6cceff67f64f44c46f66fedffddd5f55d5ffffff5f55d54f4fc44f5fc44f45c45f54c4766677f",
  "6f6765c5454555555ffffff545456dfccfc544554f46c5c54f554544f5476667eddfddd5f4454ffffff554",
  "4545f4f54767f76544454555456dddddf66f67ffc554f55555fcf644f44444f4444cf44f44ff56c4f44455",
  "fcdcccf66667fffffff44f44fffffff55444f4f4f4f445f4fccdccf5f544g121/44f45466f666cdffec55f",
  "f55cff446eefeee44f4ef44f44444fcfc55ff5544f46477f77ffdfddd44f444fffffff5f444cfffdc55ff5",
  "567f66655f464"]

/-- Packed bitset 10 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask10 : Nat := sunMask% [
  "fffffffff7ff7ff77g25/dfffdg13/5ffdg11/ddg13/5fffffffffdg29/7fffffffffdff7ffffffffdg41/",
  "dg17/df7ffffff7g27/7ff7f77ef5f557g13/dfcfeg10/def7fdf7f7ff57fffff7ffffdg14/5f556g21/55",
  "g12/77ff7f6g15/efcdffefddfffffffffcfdffefffffff75fff77ffffddg15/75f7ff6f7fff7ff5ffffff",
  "ff75f7fffffffff7f7fff7fffff5f7ffffffffdfdfffddg53/5f7ffffffffdff5fffffffff5f7g12/7f777",
  "g19/efffffefffff6fff6f7f7f77ffffffff777g23/efff7f7g15/7f7g133/7fff7f5fd555ffffffdfdddd",
  "ffffffdfdddg13/5ffffdfff7ffdg17/5fd575ffff75g24/efffffef7fffffdfffffffffeg11/efcg11/cg",
  "17/dg17/dfffff4fffff7g24/66eff7effff557dffffffffefeeffffffffcdeefffd6cff4ffcfffc7fff67",
  "fffffdfdg14/56fcffcf6cff5ffcffffffff757fffffffeffff6effeefdfddddg10/eeffdcfeffdecfeffd",
  "cf5fff7fcffffcff77ffffddfdg12/5f7464ff7f66ff5ff5g10/75g129/6effff6efffdg12/eefffcfffff",
  "cfefffffeg10/7ffff67ffffdg23/5g18/7ffffffffeffeefefffefdffdffffffffeffeeg13/dffdffffff",
  "ffcg32/cffffffeg16/dg16/7f7g16/eefffdecfffdeefffff4fff5ffffff67fff777g22/eefffffffff5g",
  "26/eg20/edcg10/dcg12/dfffdfdg10/ddg15/dg42/effffddg18/dg14/cg17/dddg13/efdcffffcfcdeg1",
  "3/ddg134/6ff66f5ff55fffffffcfffeffffccffffeff5ffc4f7fff7g31/dffd7fffff6feg14/7ffffffff",
  "efffe6g10/d5g14/efcdcfcfceeffffeffffff4fffffffefffffffddg12/5fffffffcfcfff5ff4g11/dfff",
  "ffffffe76fffeff5fd5d5ffffffdfdcdfffffffffeddefffcdc5fff775fff7cffef7g19/5fd474g34/7fff",
  "ff6f5fdf5fffffffdfefcfdfdddffffccffffc4f7fcfffdffcffffef7g19/5ffdffffcf4f7fdg11/dd7g24",
  "1/"]

/-- Packed bitset 11 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask11 : Nat := sunMask% [
  "fffffffff7fffff7g26/dg17/dg15/dg63/dff7g50/dg54/7ff7f77ff5f5g33/7fdg33/5f5g23/7g14/7ff",
  "7g17/efdg16/dfdffeffffffff5fff7ffffffdg18/7ff6ffffffff5g11/7fffffffff7f7fff7fffffdf7g1",
  "0/dg60/7ffffffffdff5g11/7g12/7f77g32/7fffff7f7g11/77g190/ddddffffffdfffddffffffdfdfdg2",
  "2/7ffdg28/5g24/efffffef7g15/eg25/eg41/6fffff7g24/6ffff7effff5dfdg11/effffffffdffffffdf",
  "dffdffcffffffff77fffffffdg20/dffcff5ffcffffffff7g258/7ffffdg23/dg23/67ffffdg23/5g39/df",
  "fdg26/dg11/dg111/dg99/efdg24/dg116/cg19/dg13/efdfffffcffdg150/7ff6ff5ffddfffffffdg20/c",
  "ff7g35/dg40/7g11/5g18/dg17/cg16/dg12/dg16/5g21/efffffeffffdddfffffffdfffdg16/cff5fffff",
  "dfffffffeg69/5fdfffffffffdfefdg11/dffffcdf7fcfffdfffffffeg29/cfff7g257/"]

/-- Packed bitset 12 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask12 : Nat := sunMask% [
  "fffffffff7g32/dg17/5ffdg12/dg66/7g105/7ff7f7fffdfdg33/7fdfff7ff5g26/5f55eg21/5g14/7ff7",
  "feg15/efcdg15/dfdffeg12/7ffffffdg16/df7ff7ffffffff5g11/7g11/7fffffffffdf7g69/5f7ffffff",
  "ffdff5g11/7g12/7f7g27/eg11/7f7g11/7g25/efff7g153/7fffff7fd5d5ffffffdffdddffffffdfdddg1",
  "3/5ffffdfff7ffdg28/7g24/efffffef7fffffdfffffffffeg13/cg11/cg17/dg23/5g30/6efff7fffff55",
  "fdffffffffefeeffffffffcdfffffdfdffcffcfffcffff67fffffffdg14/56fcffdfecff5ffcffffffff7g",
  "252/7efffffefffdg23/dg18/7ffff77ffffdg23/5g39/dffdg26/dg11/dg32/dg78/dfffdg47/dg47/edc",
  "g10/dg13/dg33/dg42/eg39/cg17/dfdg15/dcffffdfefeg13/dg253/e7g11/5g18/cfcfdg13/4fffffffe",
  "fffffffddg12/7fffffffdfffff5ff5g11/dfffffffffeg10/d5d5ffffffdffcdfffffffffeddffffdfd7f",
  "fff7dffffdffeg23/d4f4g40/eg17/cg10/cdffffddg10/cg29/dffffffeg259/"]

/-- Packed bitset 13 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask13 : Nat := sunMask% [
  "g42/dg33/dg13/7g61/dg41/dg17/dg36/7ff7f7g21/dfdg15/7fdg33/5f5g23/7g14/7g22/ddffeg14/df",
  "feg12/7ffffffdg18/7ff6ffffffff5g21/7f7g20/dfdfffdg65/dff5g11/7g12/7f7g33/7fffff7f7ff7f",
  "fffffff77g46/7g153/dfdfddffffffdfdfdg18/dfff7ffdg28/5g24/efffffef7g15/eg25/eg41/6g30/6",
  "ffff7g20/effffffffdffffffffcffdffcffffffff77g28/dffcff5ffdffffffff7g252/eg28/cfffffdg2",
  "3/67ffffdg23/5g180/effffdfffffffdg126/dfffffdg10/dg99/dg19/dg13/efdfffffcffdg150/6g17/",
  "cfffffffffdfffffff5fffff7g35/dg40/7g26/efddffdffffffffeg14/efffffffdg21/cfffff5ff4g21/",
  "eg20/dfdfdg19/5g13/eg85/dfffffdfffffdfffffdg307/"]

/-- Packed bitset 14 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask14 : Nat := sunMask% [
  "g12/7fff7g25/dg109/dg41/dg17/df7g34/7ff7f7g21/dfdg15/7fdf7g31/5f577g21/7g14/7ffff6g15/",
  "efcdffefddfffffffffefdffeg12/77fffffdg16/7ffffff7fff7ff5ffffffff7g12/7f7g20/dfdg69/dff",
  "5g11/7g12/7f7g33/7fffff7f7g11/7g47/7g135/7g17/dfdfddffffffdfdfdg18/dfff7ffdg17/5fd77df",
  "fff77g24/efffffef7g15/eg25/cg17/dg17/dfffff7g30/6efff7g17/efeeffffffffdffffffffcffcffc",
  "ffffffff67fffffffdg22/6eff5ffdffffffff7f7g12/6efffeg18/effdefeffdfdfefffff5fff7feffffc",
  "ff77ffffdg15/5f766cff7f66g16/77g129/7efffffeg21/cfffffdg23/77ffffdg23/7g175/efffdfcfff",
  "dg23/777g22/eefffffffff5g26/eg20/efcg24/dg16/ddg58/eg24/dg14/dg17/dfdg15/deffffffefeg1",
  "3/dg135/6fff6g13/cfffeg13/5ffeff7fff7g31/dfff7fffff6g25/efffe6g26/efcdffdfffeffffeffff",
  "ffefffffffefffffffddg12/dfffffffffefff5ff5g21/eg20/dfdfdg11/dffffeff5fff7fffffffffef7g",
  "19/7ff67g41/6g17/dg11/dffffeg18/7g29/7g259/"]

/-- Packed bitset 15 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask15 : Nat := sunMask% [
  "f5f75df7f77f7fff7f57f75dg18/ddffddddg10/5fffddg10/ddfdffddffffff5ff7ddg18/dffffdffff7g",
  "14/ddf75fffff7fddffdffdff5g23/dg11/dfdfffdffffffffdf7fffff7g14/ddffdfffffff7f7ff7g23/5",
  "7dfffffffffdfffff75d77f7ffffff7ff7fdg17/5fd77f7fffff75g10/d5dffff5f775f6ff7ffeff67g11/",
  "7feeecdfeefddfcefdffffffdf5e77dfffffff7f77fffffdg14/5f75dffff77f6fff5fffffff5ffeffffff",
  "ff7f777ffff77f5ff57fffff7fddffff7f7f7g13/5ff7ffffffff7f7fffdffddfddfddfffffff7f7ffffff",
  "7ff5dff5ffffffffdf77f5d7ffffffff7g11/cfefffffdfff66f6ffccceffddffff77e7fff5dffff7eg11/",
  "dfffffffff55d6ff6fffffedg11/7g125/5d75fffffff7fffff55d755fffff7dddfddffffffdddfddg12/5",
  "5dffdf7f7ffddfffffddfffffffff55df5d7fff77g12/d5ff7ffdff7fffff7fefff7fe5cf5fefefffedfff",
  "ff7dfffecffdffffffff5cffff4ffdfffff7ffdffdg14/5df5g20/7ff7f5fd77ffff66e6fff6e4fc66ccfe",
  "fffefefeecfcfefcfceffdffffd7fcffc6fcefcffe6fffffffdefceefffffff5fc6fc6fff6e6fdffcfffff",
  "fdfdf7f55df5fe6fff6ffffff5cf644fffffffefefeffd6c6fcdeddddfffd75d77fcedfdcfff67fddfffde",
  "fffcfffffff55f64d6fffe67fdff5fffffff5ff645dff75eeff6feeff66ffffffcffff6dffffdffffffddf",
  "ffddg11/ccfffcffffffddfffdfeffedffffff5fff7d6fffe664g10/d5fff4f7ffffe7f66f7fffeff6fe6f",
  "efffffeefeff76f6ffeg12/7f77f6ef6fff7f67g19/77ff7fffff7g14/7g125/5d7fdg10/7ff7f76efffff",
  "ffffeccf7ffcffddeddg13/5f6fcf7f67fffffffffdfcdfffffffff65cfffffff5dg10/7ff6fffffffefff",
  "feffffffcfffceffeffecfcfcfdfffddcfffdg12/dg12/dfffddg12/dfcfcg23/ee7ff75dg10/6f7fff5dg",
  "15/7ddg12/7fc77f6fe6dg11/dfefcefdffffff7fceffefff6f6fdffdffffffffdf6dg240/7fffd5eff6e6",
  "ffffff4fdfc4cfeff6dfdfdfffdec6dfcedddg11/4fcedfffeeffffffddg12/5fdfdf6fffe66fdff4fffff",
  "fffdff57ff77ffff67fffffff5fd75fffffffdfdedg11/dfffffff7ff77f5fcfdfffef7fffffffffdfdfff",
  "ffff5fc65fffff7f7g24/7f77fffff6ffff75ffffffffcffcff6f7fffcfedffdfffff5f77ffffefff7f77f",
  "fffffffcfeeffffffffdf7ffffff7ffeg14/6g122/5ff57f6fff6fffffeffff55fffffffeffeef6ffeffff",
  "fddfdfffdfdfffffefff4f7g15/dg10/ccfffffef5fff5fffffff5ff66"]

/-- Packed bitset 16 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask16 : Nat := sunMask% [
  "g12/7fff7f5ff75dg18/dfffdddg11/5ffffdg10/ddg41/dg23/7fffff7g64/7g37/7g41/7fdf7f7ffffff",
  "fff7g19/5fd77g35/7fffff6g15/efcdg17/dffef7g11/7fffffdg18/dg11/5g23/7g11/7ffffffffdg60/",
  "7g10/dff5ffffffffdg47/eg11/eg195/7fffff5fd755fffff7dfdfddffffffdfdfddg12/5ffffdfff7ffd",
  "g17/5fdf7dg36/efffffffdfffefffffeg11/eg13/cg73/6effffffffd77dffffffffefeeffffffffcffff",
  "ffffdffcffcfffefcffe7fffffffdg14/d6fcffffffffdffcg10/7g131/6feg17/dffffdg12/dg11/cg16/",
  "dg12/5fff7dffffff6g16/5ffffffefffef7fffeg13/eg27/7f7ff7fffff7g20/7fff7g179/cfffffffffd",
  "fdg57/dg26/eg10/dfffffffffcfcg24/dg76/6f7fff5dg32/ef7ffff6g12/dg13/7fdeffffffff7g13/df",
  "7g251/e6ffffff5ffff5cfeg15/dfcfddg12/4ffeffffefffffffddg12/7g13/dff5ffffffffdff5g10/7f",
  "ffffff5fd7dg10/edg11/dfffffff7fff7f5fffffffef7g19/5fd67g35/7fffff7fffff7g11/dg10/edg16",
  "/effffff7g180/6g10/55g10/eeg29/4g29/dg11/5g10/77"]

/-- Packed bitset 17 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask17 : Nat := sunMask% [
  "fffffff7ff7f7fff7f77ff7g19/dffffddg11/dfffddg10/ddfffffdg30/dffffdg31/dg62/7g20/dg11/7",
  "ffff7g23/77g16/77df7ffffffff7ff7fdg19/d77fffffff75g23/6g26/dffeffdfffefdffffffff7g11/7",
  "g23/5g11/6g23/7fff7ffff7g12/7fffffff7fff7g13/7ff7ffffffff7f7fffdffddffdfdffffffff7g11/",
  "5dffdffffffffdf7g38/6ffffffeefffffffff7g11/7g23/5fefffffffffdg275/7efffefeffffdfffff7d",
  "fffeg12/7dffffcg11/dg56/6e7fff7f7fe66edfefffffffffdfcfefffefffdffffd7fdffdffeefcffe6ff",
  "fffffdffcg11/d6fcffffffffdffcffffffdfdf7ffffffffeg11/effeg15/dfcfffdedffffffff7df7g23/",
  "cffffffffdfecg20/dff7ffffffffeg27/dffffffdffffdg12/ccfffdffffffddfffffffffdg11/dffffff",
  "6g11/ddfff5ffffffe7ffef7ffffff6ff6feg11/76ffffeg12/7ff7ffffffff7f77g20/7ff7g161/7ff7f7",
  "6eg10/ddffffffffdfdg14/dfffcf7f77g11/ddg20/dg13/7fffffffeffffeg10/eeffffffffdfffdffffd",
  "g17/dg32/dfdg41/7f7fff7g18/dg16/7fefffdg11/dfffdg11/deffffffff7g13/df7g247/efffe6fffff",
  "f6fffe6g20/eeg14/effefffffeg49/7g34/dg11/dfffffff7fff7fdfefdfffef7fffffffffdfdg284/6ff",
  "f6g10/7g14/6ffefffffddfffffdg11/cf7g15/dg11/dfffffff5fffdfffffffdff77"]

/-- Packed bitset 18 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask18 : Nat := sunMask% [
  "g12/7fff7g25/dfffffdg11/5ffffdg11/dg41/dg32/dg59/dfffffff7g28/7ff7g23/dfdfffffffffdfff",
  "ffffdfff7fffffffff7fdg17/5fd77g35/7fffff77g11/7ffefcdffefddg11/dg15/77g22/7fdffff77fff",
  "ff5g21/7f7fffff7g14/dg36/7g34/dff5g11/7g12/7g11/efefffffffff6g65/eg149/7g17/dfdfddffff",
  "ffdfdfdg13/5ffffdfff7ffdg17/5fdf7dffff77g16/7g13/eg11/efffffeg61/dg36/66e6fff6effffffd",
  "fffffefefeecfffefdfdfffdffffdffdffdfffeffffe6fffffffdg12/7ff6fcffff7f6fdffdg10/7g12/6g",
  "23/effdee6ffdfdfffffffffdg12/7g20/5ff66dfffff6g16/75g12/effff6ffffffeffff6g30/eg29/7g1",
  "0/66g16/7fffffffff7efffffeg13/efffff7g23/7ff7fffff7g20/7g183/cfffffcfffdfdg16/6fffff67",
  "g22/eg10/dg26/eg14/effeffcfcg11/dg12/dg16/ddg14/dg68/dg14/dffffffeg12/dg15/deffffffffe",
  "g13/dg249/effee6g12/cfeg11/def7ffdfdg13/4fffffffeeffffffddg12/5g11/7ffff5g11/5ffffffff",
  "feg20/dfdfdg11/dg13/5fffffffef7g19/5fd67g35/7fffff6g17/dg11/dg23/7g29/7g17/7g132/eg22/",
  "eeffffeg24/4g35/efffff5g11/7"]

/-- Packed bitset 19 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask19 : Nat := sunMask% [
  "g152/dfffffdg53/dg39/7g43/dg13/7g31/7g22/7g11/7g11/7ffffdfffffddffffdffffffdg40/ddffff",
  "f7fffff5g23/7fffff7g21/7f7g27/7ffffffddffdfdg21/dff5g24/7g11/cfefffffffff6fffffcfffffd",
  "g19/eg11/dg11/dg159/7g19/dfddffffffdfffddg12/dffffdfff7ffdfffffffdg11/df5dffff77g16/7f",
  "ffff7fffff7feg11/efeg11/dfffefffdg17/dg11/dg41/7f7fff7fffff6e6fff6effffffcfefffffffffc",
  "fdfefefffffdffffdffdffdffffffffe7fffffffdffdg11/e7fcffff7f6fdffdffffffdfff7fffdf5fffff",
  "feg26/d6e6fffedfffffffffdg12/67g11/cg10/64ffffff6g16/777g11/effffeg11/7g30/effffeg35/6",
  "6g16/7ffffffefff6f7fffeg19/7ff6ffeg26/67g23/7g148/7fdg28/ddfffffffffeddg15/efcfff67fff",
  "ffffffdfcdfffffffff65cffffffffdg21/effffeg20/dfdfffffffcfffdg12/dg12/dfffddg14/cg43/7g",
  "22/7g20/effeg14/efeeg10/eeffffff7f7g15/7g241/7ffff7efffe6g17/7fffffffffef6fffeg14/efff",
  "ffffeeg31/67ffff7g11/77ff77g29/dg11/dg13/dfffdfffef7fffffffffdfdg17/7f7g261/57fffffeg2",
  "8/efffffddg17/cg17/dg17/efffff5g11/7"]

/-- Packed bitset 20 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask20 : Nat := sunMask% [
  "g12/5fff7g13/7g11/5g22/d7g10/dg12/7ff77g39/dg17/dg12/7g11/77g10/7ffffdffdg14/df7ffffff",
  "5g14/df77fffffffff7ff5f7g15/7f7fffdf5g15/7fdfffffffff7fffffdg17/5f57ffff7g17/7g12/6f7f",
  "fffeg15/7ffdff7ff7fffffffffefdff6775fffffffff77fffffdg16/7fdffff7fff7ff5ffffffff7g12/7",
  "f7ff7g17/dfdfff77g34/dfddg26/5ff5g10/d7g12/7f7f7g19/7fffff7ffff76fffff7f6f77ffffff6fff",
  "7g27/ef7feg13/7f77g132/5fdg15/5fdfddffffffdfdfdg18/d7ff7ffdfffdg13/dfdffdfffff5g16/dff",
  "fffff6fffffef7g15/eg11/7g13/6fffffffff7g23/7fffffff6g30/6ffff5f6g13/6fffeedfffffdfdfff",
  "cffefc5f4ffcffffeffff77ffffffdg20/4f6c6f5f6dffffffff7f7g12/7cfdfeg17/efffd7f7ffdfdfeff",
  "ffddfdfffffffcd6ff7ffffdg15/5f766dff7f67g16/77g129/effdfffeg13/cfffffdf5fdfffd7dfcffff",
  "fdff7ffffffdfeff7ffdfdg15/cfcfffff5fdfef5g165/5fffcf7f57dfffffffcffeg12/6f6ff77g19/cff",
  "eefff5f5f6f7f6g24/eg20/dfcg24/dg16/ddg58/eg21/dfddg14/dfffffffcfffffffffdfdg13/efdefff",
  "fcfcdefdfcfffffffffdg135/4fff6g13/4fffef7ff7df7fffff4ffeff5fe77g39/ef6fffff4g11/dfffff",
  "ffeffeffcg25/7fffffd7ffeffeffff67ffffffdfefffffffffdg13/dfffffffcfcfff5fcg11/dg10/eg35",
  "/7fffffeff7ff77fffffff7g23/7fe67fffef7f7fff7g29/6g17/dfffffdfffffdffffeg12/cfffff7g22/",
  "effffff4fffff4g11/5g132/eg41/efffffdffff66ffff7fffffddg16/eg11/55g11/7"]

/-- Packed bitset 21 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask21 : Nat := sunMask% [
  "g12/7g29/5g47/7g61/dg41/dg17/dffffffff5g27/7g26/dfdg17/dfffffffff7fffffdg17/5f5g23/7g1",
  "4/7g20/7ffdg17/dffeg12/7ffffffdg27/7ff5g23/7ff7g17/dg71/dff5g11/7g12/7f7g33/7fffff7f7f",
  "f7g56/7g153/5fdffdffffffdfdfdg18/d7ff7ffdfffdg24/5g24/efffffef7g15/eg25/eg41/6g30/6fff",
  "f7g20/effffffffdg11/5ffcfffffffff7g31/cff5ffdffffffff7g14/7eg35/eg17/7ff7g20/7f7fffff7",
  "ff7g17/7g129/eg35/7g23/7g28/7g189/cg17/eff7g20/cfffffff5g80/dg16/dg99/dg19/dg13/efdfff",
  "ffcffdefdfdg145/6g17/cfffffffffdf7fffff4fffff7g51/dg11/dg45/dg11/6g19/dg21/cfffff5fdg1",
  "1/dg10/eg35/7ffffffff7g171/dg11/dg241/"]

/-- Packed bitset 22 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask22 : Nat := sunMask% [
  "g12/7fff7g25/5g22/dg11/dg74/dg41/dg17/dg36/7ff7g23/dfdg15/7fdfffffffff7fffffdg17/5fd7g",
  "35/6f7g29/7fffffffffefdfffffdfffffffff77g22/7fdffff7ffffff5g21/7f7g92/dff5g10/d7g12/7f",
  "ff7g19/7g11/7fffff7fff77ffffff7fff7g29/7g17/77g132/7g17/5fdfddffffffdfdfdg18/d7ff7ffdg",
  "17/dfdffdfffff7g16/dfffffffefffffeg17/eg67/eg30/6g24/eeffffffffdffffffefcffdffdfffffff",
  "ff7fffffffdg20/ef7fffdf6dg10/7g12/7efffeg17/efffdff7ffdfdfefffffdfdfffffffff7ff7ffffdg",
  "15/5ff66dffff77g16/77g129/effffffeg13/efffffffdfffffd7ffeg17/eff7ffffdg17/cg181/efffdf",
  "dg10/eg17/77g22/eefffff7fffff6g24/eg22/cg24/dg16/ddg135/effffefffefffeg145/efff6g13/cf",
  "ffefffffdfffffffdffeg48/7fffffdg11/dfffffffeffeg35/7ffeg15/dfefffffffffdg21/efffffffcg",
  "11/dg10/eg35/7fffffeff7fff7g31/7fe67fffffff7fff7g29/6g17/dg11/dffffeg12/dfffff7g29/7ff",
  "fff4g11/5g241/"]

/-- Packed bitset 23 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask23 : Nat := sunMask% [
  "g42/5g22/d7g23/7fff7g57/dg12/7g12/7g10/7g22/df7ffffff7g27/7g26/dfdg17/dfffffffff7g23/5",
  "fdg38/7g29/7g11/dg15/77g24/dg11/5g144/7fff7g19/7g11/7fffff7fff77g10/7g199/dfdffdffffff",
  "dg22/d7ff7ffdg28/7g24/eg35/7g23/7g23/7fffffffeg30/6g46/dffdfffffffff7g34/df7dg23/7eg26",
  "/7f7ffffffeg17/6ff7g20/7fff7ffffff7g147/eg20/eg14/7ffeg20/7g20/efeg186/7ffffffffcg17/e",
  "ff77g19/cfffffffdfffffff7g24/eg47/dg150/efffffffeg171/cg17/cg80/eg35/7g52/eg30/eg35/7f",
  "fffffff7fff7g31/7fff7g11/7g29/7g53/7g35/7g253/"]

/-- Packed bitset 24 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask24 : Nat := sunMask% [
  "g12/dg52/d7g27/7g39/dg17/dg41/dg17/dg23/dg12/7g26/dfdg15/7fdfffffffff7g62/6f7g29/7ffff",
  "fffffefdfff7f5fffffffff77g24/dg11/5g21/7g29/7g92/7fff7g19/7g11/7fffff7fff77ffffff7fff7",
  "g27/eg153/5fdg15/dfdffdffffffdg22/d7ff7ffdg19/dffdfffff7g116/eg37/6g13/efffefdfffffdg1",
  "1/7fdffdffffeffff7g32/6fdf6dg23/7cg21/effff7f7ffffffeffffddg11/6ff7g24/6dfffff7g147/ef",
  "fffffeg13/eg14/7ffeffffffff7g11/7g22/efffffffffeg167/dfffeg13/dffeg12/ef7ff77g23/effff",
  "fff7fff6g24/eg22/eg24/dg124/eg33/efffefffeg145/dg17/cg17/dfffffdg43/eg27/effeffeg32/7f",
  "feffefffff7ffffffffeg31/efffffffeg22/eg35/7fffffeff7ff77fffffff7g25/ef7fffefff7fff7g29",
  "/6g34/eg12/efffff7g35/6g144/eg41/eg11/7g41/5g12/"]

/-- Packed bitset 25 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask25 : Nat := sunMask% [
  "g134/dg17/dfffffdg35/dg17/dg17/dfffffdg12/7ff5g15/7fffffffdfdg17/dfff7fffff7g11/7fd77g",
  "17/7f7fffffdfd7g11/775fff67fffff55g10/67fff77fffffc5ffffe5ffeefdfffffdfffffffff77g22/7",
  "5dffff77fffff5fffe5fffffdg10/7f7ffdfd5g15/7fffff7g19/dfffffffff7ffffdfddffdfdg21/dff5f",
  "fdfd7fffff7g12/7fff7fffffffefefffffffff6ff7f76ff7ef6feg15/6fff7fffffff7ff777g14/ef7fff",
  "ffffeff777ffff77g122/d7576ff6ff5fdf5g13/4fde5dffffffdfffdd6ffeffffffff6ffff56ff7ffdfdf",
  "ffffd6fdffffffffdf5dffff77g12/dfff5f7fff7f7fff77efffefffffffefeffeefcfffffffffeffff6ff",
  "effcfffffdffffc76fff7fffdfddffcffdffffffffdf5dffeff6g16/5d7ff77ffff76f6fff6fffffffefef",
  "6f6fff6fcfffedcfffefcfeffddfdffdffffeffff77ffffffdg14/e7fdffef7f6fdf6dffd76fdfff7g12/6",
  "4fdf54g12/7ffee65fd6f6fffec4cffffcdfdfffffffff6ff67fdfdfff6fffcg10/64dffff76g16/557fff",
  "ff7ffff6effffeffffffeffff67ffffe7ffff77ffff6fffffeffffffeg40/66fffffeg10/7fff7ff7ff66f",
  "ffffeg13/6ff6ff6ff6ff6ff6ffffefffffffff6ff7ef6ff67g23/7fffff7f6g140/7f7g26/decdfffffff",
  "ffeddfffeg11/6edfff67fffffffffdf55fffffffffeddffff77ffdf4ffff7f7g12/effffeg16/cecfdfcf",
  "ffffffcfffcfffffffdffffdefffefefffffdfffddg14/cg36/eeg25/effeeeg18/effeeg13/efeeg10/ee",
  "feffefffefffeffffeeg139/dfdf5fffffffefef76cfcf74eff6d4fffef6ffffffdffffdg20/ceddg14/ef",
  "ffffffffcfdedfffdf577fffd56ff6e66fffcfffffffefefc6eff7dffff6f4fff6c5efeefeffffff6fffc5",
  "effeffffffddg16/dfffeff66fffc4ffffc7ffffd57ff77ffff67fdfdfdg13/dfd65fffffff5ff7dfffeef",
  "fdfffffffffdf7fff7fdfffffffff5fffffffffc65fffef7f7fff7ffff67fdfdg12/77fffff4g11/4fffff",
  "4ffff6ffffffcffffeg11/ecffff77g10/e6g10/64fffff7fffff4ffffecfffff5g125/55ffff6eg28/eff",
  "fffccfffffefffffdfffff5ffff7fffffddffff65g17/efffff5g11/7"]

/-- Packed bitset 26 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask26 : Nat := sunMask% [
  "g152/dg59/dg23/dg12/7ff7g23/dfdg17/dfffffffff7g33/7g28/67fffff77g23/7fffff7fffefdfffff",
  "dfffffffff77g22/77dffff77fffff5g21/7f7fffff7g21/7g29/7ffffffddg26/dff5g11/7g12/7g23/7f",
  "f7ff7ff7ff6g17/6g185/7fff7g13/dfdfddffffffdfffdg18/d7ff7ffdg19/df7dffff77g16/7g11/7g53",
  "/dfffff7fffffdg15/df7g23/7g17/6g13/efffefdfffffdfffffcffffddfdffdffffeffff7fffffffdg22",
  "/7f6fdf6dg10/7g12/6effffeg16/e6ffd7f7ffffdfeffffddfdfffffffff6ff67g22/66dffff77g16/77g",
  "126/7ff6efffffeg13/effffffff7ff7g23/6ff6g204/cg16/eg12/effff67g22/eg10/df4g24/eg22/cg1",
  "1/dg12/dg16/ddg106/eg28/efeffffffefffeg149/7g13/cg16/7ffffffdffffdg58/77ffffff6ff6e6g2",
  "9/7fff7d7effffeg10/dfeffeffffffddg28/c4g11/7fffffffffeg20/dfdfdg10/7fffffeffdfffffffff",
  "dfffff7g29/7f7fff7g23/7fffff6g17/dg11/dffffeg12/cfffff7g22/effffff7fffff4g11/7g131/eeg",
  "41/efffffdfffff7g35/efffff5g11/7"]

/-- Packed bitset 27 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask27 : Nat := sunMask% [
  "g152/dg59/dg17/dg21/5g43/dfff7fffff7g11/7fd7g26/dfdg14/7g10/d5g11/7g10/c5fffff7fffffdf",
  "ffffdg34/ddg11/5g23/7ffdfddg41/dfffffffff7ffffffdfffdfdg21/dff5ffdfd7fffff7g12/7g11/ef",
  "efffffffff6fffff7ff7g20/6g11/7g29/eg143/5fdg17/dfddffffffdfffddg12/7ffffdffffffdffffff",
  "ff7g10/dffdg28/7g21/efffffcg31/dg11/dg15/df5g23/7f7fff7fffffff6fff6fffffffefef6fefffef",
  "cfffeddfffffdffffddfdffdffffeffff7g22/e7fdffffff6fdf6dffdf6fdfff7g12/e6fff76g15/eeffff",
  "ff6ffffd5dffffddfdfffffffff6ff67fffffff6fffcg11/4dg23/5ffffff7fffffeg11/eg17/7g17/eg41",
  "/6fffffeg14/7ff7fff6fffffeg13/effeff7fffff7ff7g14/6ff7ef6fff7g23/7fffffff6g140/7g29/ec",
  "dg27/6edfff67fffffffffdf55fffffffffeddffffffffdf4ffffff7g12/effffeg17/eefffeg31/eg25/e",
  "g87/effeg14/efeeg11/efeffffffeg166/7fffffefffff6fffff7g32/eeg37/77fffff6fffeeefffeg24/",
  "efff7g14/6fffffeffeg32/6fffeeffffefffffff7ff77fffffffdfdfdg15/dfdfffffff7ff7ffffffffdf",
  "ffffffffdf7fff7g11/5g19/7fff7g257/57ffffeeg28/efffffddg11/dfffff5g17/5g23/5g11/7"]

/-- Packed bitset 28 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask28 : Nat := sunMask% [
  "g134/dg17/dg41/dg17/dg39/5g23/dg29/7g58/dfffefffffffdg33/efdfffffdg35/dg11/dg144/7fff7",
  "g19/7fffff7fffff6g17/6fff7g171/dfffffffff5fdg15/dfdffdffffffdfffff7g16/dffffffdfdg17/d",
  "ffdg18/dfffffffff7g11/eg15/eg14/7fffffcfffffdffffe7g11/dg16/7dg24/7fff7g11/6g13/efffef",
  "dffffddg13/dffdffffeg12/dg24/6fdf6dffffffdg17/4ffff5g23/7ffffffeffffddg11/6fffffdg20/e",
  "fdg150/7ffeffffffeg13/eg11/7g23/7g35/6g171/eg16/eg12/efffff7g22/eg10/df6g24/eg22/eg24/",
  "dg17/dg51/eg54/eg28/efeg10/eg145/dfff7g13/cffff4fffff5fffff7ffffffdffffdg60/7fffff6ffe",
  "ffefffeg31/effeg14/eg39/eg13/7fff7ffffeg41/eg14/7fff7g31/7fff7g29/7g34/eg12/efffff7g22",
  "/e6g11/6g137/75fffffeg41/eg11/7g11/dg29/5g12/"]

/-- Packed bitset 29 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask29 : Nat := sunMask% [
  "g152/dg59/dg17/dg134/dfffefffffffdg22/edfffffdffeffdfffffdg35/dg11/dfffeg19/7ffdffdg41",
  "/dg20/dg23/dff5ffdff7g56/eg198/effffdg17/defdg11/dfffeg13/5g26/dffdg28/7g11/eg15/cg20/",
  "cfffffdffffeg15/dffdffffffffdf7dg28/7g11/6g17/6fffffedg14/dffdffffeg39/dffdffdf7g24/7g",
  "15/efffffff7g11/dffdg38/dg416/dfedg15/eg11/eedg14/df75fffffffffefdffffffffdf6ffffff7g1",
  "7/eg22/eg57/eg36/eg31/eg21/eg29/efeg158/dg26/4fffff7g11/dg20/dffdg26/deg132/7ffffeg23/",
  "e7g15/eeg312/75ffff6eg28/eg12/efffffdfffff7g17/5g23/5g12/"]

/-- Packed bitset 30 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask30 : Nat := sunMask% [
  "ff9f3d0fff284fdf284fcfecff8ff83f9f39ffcffc1fff398fcffaffff3fef8fa84fcf6c9fbf390f9f29ff",
  "ffffffcf284f9f3a2fffa88fcf289fffbd37b73316ff54ffffff0697800f9f02379f1106d70006f7f19f9f",
  "f9f7ff3fce9f882fb7229fbf9926b723fffffff6df88ffffff66df15c6df449fff9d1f939303ff4207fa02",
  "ffffffff8f02ffffff23e62203ff83ab8efb139f33ebaeaa038202f3b313038203fffffff3c20a438212ab",
  "9fca838f069bff9f1b9f9382ff8f1fdf912f8f800fff90339ff902df8082ff85facff893bfb1ffffff238f",
  "a0b3bg16/3df9946cfde228f908aff809bff9d13f31133fff342ff108afa988ffe5033f33f2ff63242f211",
  "aafefa13ff79dbfb9903f69017f31502f21ffffffff2ff3a42f21222ff508ff2119bfbdd1393ffffffff32",
  "faf30282f1cfcefd37b3f302c6f146f6fdcecefd139bf5ffffff4782f1ffffff038af1fffffff2d2f94a82",
  "f333fff18282f5bbfbff9b9f998aff888bda8a8a8a889f8e88bb9b9bface8fbbfb998a8eff9f9bf9ca8efa",
  "8b8a88ffffddda8a89ffffffffeaaaea8ebaaa8f8ffffffffbffbfffffff26ff2206daf062b2a22f9f8033",
  "93150fd60013f3118a9ef83bbb33ce9afc0393f013f335g13/3df3942f21222ff01829202bbfb9d57f7551",
  "2ff1002fa000282800f8e1033931122c6f402f2098acefa13fbb1fa9a8f03f6f413ff198afa89fffffff3d",
  "71962c21ffffffff2820f9bff9d1393f102fff022faf28a8af80f8ef0339ff18acef982f2f3cecefc139ff",
  "1fa8af80bf2f133b3f1468ff1fffffff6e2f86282ff228ff0f282fadfffffd7df57c6ff56c6de46c6dff6c",
  "fcff7f7d757c6c646d6f647cfcefed7df77cecfcfc7f646f7f757c6c6c7fffffff6c64fe7e676f7df57c6c",
  "646ffffdf1393395efff50fda410282830f8f013f9391ffffff02f601ffffff13db39ca8af9ffffff13b3f",
  "b128201fffffff3d31946cf57228f0fafa323dfffddb3b33367ff662ffa2222b2ab2fae2f33b3f322e6322",
  "ff623faaffa33fb33eaaaaa27f222bfb33333f3b3fffffff3f37f73b3f322af22ffffffbbffbg122/39331",
  "f2fff0f2da0ff2a2a2fffffff7931g10/221ff8ffff3db3ffe8a88f78202f3b311f28f01fffffff2c218f6",
  "c656ffcf44f2f304fbfbbd73b33302ff0402da0002f2a0ffffff73933102c600ffffff8a9ef8139bf1ffff",
  "ff4b8a0013f3110282f1fffffff2c298538316228f00828220ffffff7fb3336fffe6fffb37fff7ffffffff",
  "7fb3b3eff622ffffffefaffa7fbb33effeab6fa22f7fb33fefe2g10/ea2affa2326faf22fff262fffbbf93",
  "9f1902ff08fbdf280f8f8c2faf6a77df5df2cf0842fffd8acff81b9f39cf9f98fffffffbbf3b22af2bffff",
  "ffffcf0862af3a22af2a838ff89bfffdfb9ffbf3fff2f3daf2f693f2ff8ef6f393f3f6c6f6f2f2f3fb9ffb",
  "fbfbfbfecafaf382fff3b3f3f28afbfffffff2c2fag13/282f2fbfbff7fbfb36fffa26ffaa26fa2a26faea",
  "27ff7f76ff6a2fff2a3efaefaffffffeffaea6fa2a2ffbbfbg15/3bf6fafb26fafa6efaeaafffbbf1ff719",
  "0ffff90fda082f8288ffffff3f935fffffff0ff2098f8efd1f9b39cf8a890f8f08ffb3190f8219g12/4f82",
  "1a2f8f089f82089ffbddg120/3393ff2aff0f22de0f22828f6ffe6f33931f22c6ff22fa0faa8eff3bbb3fe",
  "ececf2f820f33b3ff33931ffffffffad20f6a821f22ff4fb2964fbffbbf1393f1f3fff112daf01292f9fff",
  "fff33b3f11ac6f09afaf99a8ef8539bf1faaffa13c2f033b3f31682f1fffffff2c2f85292f2339ff1928ff",
  "09bfbff"]

/-- Packed bitset 31 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask31 : Nat := sunMask% [
  "ff9f390fff280fdf284fcfecff8ff83f9f39ffcffc1fff398f8ff8ffff3fcf8fa84fcf6c1fbf390f9f29ff",
  "ffffffcf284f9f3a2fff288f8f289fffbd37b73316ff10ffffff0697800f9f00379f1106d70006f7f19f9f",
  "f9f7ff3fce9f882fb7229fbf9926b723fffffff6d708ffffff269f11c6df449fff9d1f931303ff0203da02",
  "ffffffff8f02ffffff23e62203ff038b8efb139f33ebaaaa038202f3b313038203fffffff3c20a438212ab",
  "9f8a838f029bfb9f139f9102ff8f1fdf910f8f800fff90339ff102df8002ff81fa8ff8139fb1ffffff038f",
  "8033bfbg14/3df9946cfd6228f9082ff809bff9d13f31133fff302ff108afa980ffe1033f33f2ff63202f2",
  "11aafefa13fb31dbfb9903f21013f31102f21ffffffff2ff3a42f21222ff108ff2119bfb9d1393ffffffff",
  "32faf30282f1cfcefd33b3f302c6f146f6f5cecefd139bf1ffffff0382f1ffffff0382f1fffffff2d2f942",
  "82f333fff18282f1bbfbff9b9b998aff888bda888a8a889f8e88bb9b99face8f9bfb998a8eff9f9bb9ca8a",
  "f88b8a88dfffdd9a8a89ffffffffeaaaca8a9aaa8f8ffffffffbfb9fffffff22ff2202daf022b2a20f9f00",
  "3393110fd60013f3118a9ef833bb33ca9af80393f013b311g13/3df1942f21222ff018292009bfb9d57f75",
  "512ff1002fa000282800f8e1033931102c6f002f2018a8ef813fb31fa9a8f03f2f013b3118afa89fffffff",
  "3d31942821ffffffff2820f9bfb9d1393f102fff022faf28a8af80f8ef0339ff18acef902f2f1cecefc139",
  "ff1fa8af803f2f113b3f1028ff1fffffff2c2f84282ff228ff0f282f0dfffffd7d757c6ff56c6de46c6dff",
  "6cfcff7f7d757c6c646d6f647cfcefed7df77cecfcfc7f646d7f757c6c647fffffff6c64fe7e676f7df57c",
  "6c646ffffdf13931156fff50fda010282810f8f013f9311ffffff02f201ffffff139b31ca8af9ffffff13b",
  "3f1128201fffffff3d31946cf57228f0fafa323dfffdd33b33367ff662ffa2222b2a32fae2f33b3f322e63",
  "22ff223faaffa33bb33eaaaaa23b2223fb33333f333fffffff3f33b73b3f322af22ffffffbbffbg122/393",
  "11f2fff0f2da0ff2a2a2fffffff3931g10/201ff8ffff39b3ffa8a88f38200f3b311f28f01fffffff2c218",
  "f6c656ffcf44f2f300fbfb9d33b33302ff0002da0002f280ffffff33931102c600ffffff8a9ef8139bf1ff",
  "ffff03820013f3110282f1fffffff2c218538312228f00828200ffffff7fb3336fff66fffb33fff7ffffff",
  "ff7fb3336ff622ffffffefaffa7fbb33effaab6fa22f7fb33f6fa2g10/e22affa2326faf22fff222fffbbf",
  "139f1902ff08f3df080f8f882faf2a77df5df2cf0802fff98a8ff8139f39cf9f98fffffff3bf3b22af2bff",
  "ffffffcf0862af3a22af2a838ff89bfffdfb9ffbf3fff2f3daf2f293f2ff8ef2f393f3f6c6f6f2f2f3fb9f",
  "fbfbfbfbfa8afaf382fff3b3f3f282f3fffffff2c2fag13/282f2fbfbff7fbfb36fffa26ffaa26fa2a26fa",
  "ea27ff7f76ff6a2fff2a3efaefaffffffeffaaa6fa2a2ffbbbbg15/3bf6fafb26fafa2efaaaafffbbf1ff3",
  "190ffff90fda080f8288ffffff3f9319ffffff0ff2098f8ef91f9b39cf8a890f8f08ffb3190f8219g12/4f",
  "821a2f8f089f82089ffb9dg120/3393ff22ff0f22da0f22828f6ffe6f33931f22c6ff22f20faa8eff33bb3",
  "feececf2f820f33b3ff33931ffffffff2d20f62821f22ff0fb2920fbffb9f1393f1f3fff112daf01292f1f",
  "fffff3393f112c6f09afaf99a8ef8139bf1faaffa1382f033b3f31282f1fffffff2c2f85292f2339ff1928",
  "ff09bfbff"]

/-- Packed bitset 32 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask32 : Nat := sunMask% [
  "ffbf3d9fff395fff397g10/9ffbfb9ffffff9ffff99ffffbffff3fffbfbdffffff9fbfb9ffff39g10/bbff",
  "ffff3fffb9ffffff9fffbd77f773d7ff55ffffff76f7e77fbf73ff9fd9d7d75576f7f3g12/df9fc9ffffff",
  "dfbfd9fef767fffffffedfcdffffff77df7dd6dff5dfffff1fd3b793ff7f1fffb7g10/37ffffff77ff77ff",
  "ffffbbffff13df3ffbffbf33f33ff3f337g13/7d33fffffffbbdffff3dfff9bffbf1f9ff382ffaf1fdf912",
  "fafa34fff93bf9ff946dfc586ffdffffff993bfbffffffff3afa3b3bg16/7ff99fffffff2afff8afff1bbf",
  "fbff7f755f3fff3fbff11fffbbbffff51fffbfffff777fffffffbfffbf3ff79ffffddf3f7b3f7f315fbf31",
  "ffffffff7fffbfffffff3fff9fffff1fffffdd79bffffffff3bffffffaaffcfeeffbfbbff77dfffc6feffd",
  "fffff139bffffffff67afffffffffaf9afffffffff6daffffffffbbffffa6cfffbbffffbfbfbb8aff989bf",
  "ffffeaaba9faed8bf9b9bfededfffffdf9bffff9fbbf9cedefebbbbfbfffffffa8a99ffffffffeafag19/b",
  "ffbg122/7f755ffff11fbff11f6a3afffafb8ff9bf9f6d7f4f6f719fbfffbf3fbb9fa9b8ffbf7f6f3ff1ff",
  "afb89g25/aeffffbffbf179ff9c6fffc3bffffaeeafa0faefabf9ff9cecffdafffffdffffd539ff9ff9af8",
  "fff6ff33b3f9eecg10/ee6fcffffff66cffcf6cffbdfffffd7df5fceffd6fffffff6fff6g12/c7d746d6ff",
  "57dfffffd7df7fffffffeff766f7f777fedfc7ffffffffdfcffffffff7df7ffeg10/1ff3ffdeffff9g11/1",
  "fffffbffbffffffff17f7ffffffff1fffffcafaffffffff53f3ffbaf6fffffffff7f3ffffffff22ffffaff",
  "fffdfffffbffbbff7ff7f3fff3f26f2af2ffeffbffbffe6f6ff2ff63ffbffffb3fb3feafaaf67f66fbfffb",
  "g14/7f37fffffff66g10/bg126/79375fffffffbdf5ff6a3f2ffffffff9bdg10/677ffffffffdb7ffefac8",
  "f7e666f7f755fa8f45fffffffff258ffffffffcf6cf2fffdfbfffffffbbb8fff8dbffff9efffefffffffff",
  "dfb9dfdffdffffff9ffff99fdbf9ffffffefebaa9ffb99g14/cb9cg26/bbbbg11/7fff7g17/667g11/b7fb",
  "b3beffeaf7fb37f7fbfbfefeag10/ee6effffff7faffbfffff3ffffbg128/bfffefffff7ffb3ffffbfffff",
  "bbfffef6f6fef6fffbfffffbfbfffefafefba2fffbb3f7faaag11/bg15/aeff7ffffff7fbfb3efffa2ffff",
  "ff6ffba2ffbff7g15/6b3fffffbffffffeffaeaffffffffbbfbg15/7ffffffff6fafaeffeffbffffbf7ff7",
  "5fffffffdfdfdg17/dfffffffcff75fffffff7ffb7fcf9fdf6fef7fffb35fff975g19/6f8f7fffcfffdg24",
  "5/57d7f5f7fff5dfdffd7g17/5fe6f4defffddffffd57dffdfefffef7f7f7f7f7f7ffc6f5fffffffecefcf",
  "fffff77dffdg12/"]

/-- Packed bitset 33 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask33 : Nat := sunMask% [
  "ffff7dg12/7g16/dffffffdffffddg16/dg11/dfffffdg30/dffffdffff7g14/effeg17/7g23/eg14/effe",
  "g11/eg14/eg22/7g23/7fff7g15/df7g10/77g22/77g19/dfffffffdffff6ffeg21/dffffedfdfffffdfff",
  "fffff7g11/7ffeg20/7g11/6fffffeg17/7fff7ffff7g12/7g10/77g13/7ff7dfffffff7f7ffffffddffff",
  "dffffffff7g15/dfffff5ffffffffdg17/eeg46/eg12/eg10/deg16/cg253/75ffff77ffff7ff6efffffef",
  "feffdffdf7dff4fffffdg13/effdg11/dffeffddg36/d7dffff6fffe7fffffffeefe7feeffffdfffdecffd",
  "ffffffdffffdf7dffdfffefcfff6fffffffdfeg12/e6fcfffffff6dffcf6eg10/7df5ffeg11/eg17/7dfcf",
  "ffffdffffffff7df7g10/76ffffffffeffcg11/cffffffff7df7ffeg10/5ffffffeg34/dg17/ceg10/dfff",
  "fffeg22/6fffffefffffdg12/7ffff7fffff66feefeffeffffffffe6g17/7ff7feefeeff7f66g20/7ff7ff",
  "fffff66g137/7d7fdg10/7ff7e7feffffffffdfdg28/eccf7ff6g33/df6ff7fffdg12/eg11/efffeffffff",
  "fffdfffdffffdffffffdfffffffdffdg10/efdfffddg14/cfdg65/7g17/7fefffeg27/eeffffffff7g257/",
  "7ffff7efffe6ffffff6fffe6g36/effeeg45/efffffffff7ff77g29/dfffffffdfffdg11/7fdfffdfffef7",
  "g11/dg21/dg255/57fffff7fff7ffffff7g17/5ffff4dffffdfffffdg11/ef7g15/dfffffffffefcffffff",
  "77fffdg12/"]

/-- Packed bitset 34 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask34 : Nat := sunMask% [
  "ffff7ffffffbffffff7g10/bfffffbg11/bg29/bfffffbg18/7ffffbg46/dfffffdg23/dg11/dg43/7ffff",
  "fdbff7f7g15/7fffffff7fff7g14/bffbffbffff7bff3ffbff3g17/3ffffffffbg10/dfffbffffffff3ffb",
  "g17/dffffffff7ffffffffdffffffffbffbffffffff3ffbff3g20/bffffffff3g17/7ff55f7fff3ffff3g1",
  "2/9g10/7g18/9ffffddfffff3f7fffdffff9ffffffff7fffbg17/5g132/dbff99fbffffffffbbdfffdffff",
  "f9g11/dg12/9dffffffbfffbfffffffbff9g12/bg19/bffbg125/55fffffffbfffff7fffffffff9fffff9f",
  "7fffdfffffbg13/bffdffbfff7f3ff5ffbfff9g37/7ffffd7ffff7bg10/7g11/dg11/dffffffbg17/3g29/",
  "7fffff7g11/7g38/dfffffdg23/7fffff7g26/7ff7g13/7fffffdg53/dbg10/7ffffffbg11/7g10/7bg10/",
  "dg17/7fffff77ffff7g12/7g17/bfffffbffff77ff7g20/7ff7fffffff77g140/75fffffffbfffffffff3g",
  "10/dg29/ddffff77fffffffbg26/7dfffffdg10/bbdfff9dg22/b9dffffdffffffdg10/9g12/dfff99g16/",
  "bg385/7fffb3ffffbfffffff7fffbg54/bg40/bg43/dfffdg13/dfffdg11/dfffffdg31/dg246/7fffff7f",
  "ff7g29/ddffffddg18/7fff7f7fff7fffffdg23/dg12/"]

/-- Packed bitset 35 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask35 : Nat := sunMask% [
  "g152/dg29/dg29/dg17/dg21/7g15/7fffffff7g17/dfdfffffffff7ff77g39/dg11/dff7ffffeffffff7g",
  "10/d7ffdfffffffd5ffffdffffffdg40/ddffffffffeffffffff7g17/7g27/7f7g17/dfffffffff7ffffff",
  "dfffffdg30/5ffffffffdfffffffff7g11/efefffffffff7fffffcffeffdfffffdfdfffffffff6feg24/eg",
  "14/efcg253/7g11/7fffffffffefffffdg13/dg15/dfdg11/dg43/7g11/7g11/efefffffdffdcffffdefff",
  "ffdffffddfdffdffdffdfff7g22/e7fdffffff6fcffdffcfffdfffffffdf5g34/7cfffffdfffffffffdg12",
  "/77g11/cfffffffffdfcg25/5g41/dg17/cg11/dg29/6fffffefffffdg17/7g23/eff6ffeg17/effeef6ff",
  "f7g23/7fffffff6g139/d7f5g10/7g15/dfdg28/ecdffe67g11/cdfffffffff65cffffffffdf6ffffffdg1",
  "2/eg41/dfffffdffffdffffffefffffdfffdg15/cg66/7g20/effeg17/eg10/eefeffffff7feg255/7ffff",
  "7efffe6g17/7g30/effeeg37/6fefeeffefffffffff7ff77g29/dfffffffdfffdg13/dfdfdf7fff7g11/dg",
  "19/7fcf7g253/dffff7g30/5ff6ffdffffdg35/dfffffffffefcffffff7ffffdg12/"]

/-- Packed bitset 36 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask36 : Nat := sunMask% [
  "g123/7g22/bfffff9ffffff7fffff7g16/9g11/bffffff7g28/dg21/7g15/bfffffff7fff7g15/dfffffff",
  "bf7ff33ffff73g27/dg13/bfff9fffefffafffdf9fffbfffefffffff9fffefffefffffdfffffffffbfbg11",
  "/efffbg19/bfffffffffafffeg22/3ffffd1g11/9fffbfffff7g19/9ffffddfff7f3fff7fffffbdg12/bg1",
  "7/5g132/efff98fffffffffbfbffaedfffbb9bg10/dfffffffffbbf9ffdeffffbbfbfffffffffadfffffff",
  "ffeafag22/bg125/75g20/effcffdffdg10/5dg14/dfcffffff6ffff5fffffedg26/eg11/bfffffffff7ff",
  "ffffffbff6fafffff9fffeg19/9fffff9bfffff7ffffbg17/e7ffffffffefcfffffcg11/dffffffffeg27/",
  "7feffff57ffffffffdg12/766g10/c7g10/efffffffffdg15/7g41/7g29/7g29/efffffeg14/bbfffffff7",
  "fffbf7ff3g14/effefffff73g11/bffffaef6fff6g23/7fffffffeg139/9bfdg10/7fffb3f3ffffffff9bd",
  "g28/ac9ffff66g10/45g20/cfecfffffdfffffffffbbbefffaffffffbg16/bg18/bfffbfbffffffeffbeff",
  "fffbg15/ebbg285/b3ffffbfffffbbfffff6g17/bfffffeg10/b7g44/7fffbfffffbfffffff7fffffffbg1",
  "8/7bg27/bg18/7g10/bg13/bf7ff77fffffffffdfdg28/75g10/bffffdfdf7fff7fffbf5ffff75g19/efcf",
  "ffffcg288/6fcfffffdfffffdfffffdg11/7fff7fffff7fdfffffffffefeg11/dg12/"]

/-- Packed bitset 37 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask37 : Nat := sunMask% [
  "g10/7a7ffffb6fffeffffffafffffbffeffefffffbg29/bfffffbg18/efffeag13/7g17/6g15/df6fffdf7",
  "g21/dg25/eg15/df6fffdffffff7fd3fffbff6f7fffbg11/3fffffff6fef6fdffffffbffffdfdffffbffbf",
  "6be22ffbf7fffffbeffffffffbf22fffffffebdfefffefefdfffbf7fbff3f2ffaf7fffff6feff26ffff2ff",
  "bffbf6ffeeffffbffbfffffbbfbfffffff63afa3f3bg16/bffbffffffffbafbffeffe6fffffff7f311f7ff",
  "f377ff31ffffffdfffd9fffbff7fff7f77f3f3ffffffdffff9dfff99fff7b377f7fdfffbdg12/bg12/dff7",
  "d5fffbg135/bffbffeabfadfffdfffbf9g11/ddfbffffffbbf9dfdffffbaafafffffffffadfffffffffeab",
  "afffffffb8g10/bffbg13/7fdffdffb2f36ffff3fffbff6fd7ffffffffdfffffffbbfbff9bfd6fb7f75ff7",
  "f5g17/bffffffeffff9effef7fffffdf7f755g13/6e2e64fff10ff9fd977dffd57ff19fbg11/b9b9ff3f6f",
  "657ff1ffffae9g25/ec6cffbffbff7dffff3ffff7bfffffffbff7fffffff9fffeecffffffbffdfffffdb9f",
  "ffff9bff6bfffff3b7g15/ee3ffffffffefcffff6cg10/7dff7fefffefffffffefffefffff7ffffffffcfc",
  "ff7f7d7ffffffffdfffffdffff7f766f7f77ffff7g12/efffffffffdffffeefceffffff77f3fffeg10/6eg",
  "13/bfffffffff7g10/dbffffdbfbffffffff7ff7fffff3fffffffffbf3ffffffffebffffeff7ffdfffffff",
  "fbbbffffff7fffbb66f3g11/bffe6fe7efff73bfffffffbffbffbfbbbfffffffff73bg15/77fffffffebff",
  "fag10/bg123/9bf9fbfff3fbdf5fffb2f3ffffffff9bdg22/bffff9bd9ffff67fbb773ffff41g20/dfedff",
  "f7cdfffffffffbbbfaff8dfbffd9g16/bbefceecffffffdbffffdbdbf9ffffffebefafdbff99fffefdffff",
  "fffeeafaffffffefcfeccefeecg248/bffffbg11/eb3g10/bfffffe7fffff3fffbfffffffbfffffbfffbf3",
  "fffbbg35/e7fffbfbff7fffbfffffbfffffbf7ff7g71/7g24/bffffff9fffff9ffdfd9g24/dfffdddfffff",
  "ffbbffdf9fd9efafebffbfd9fffedg19/efeffdffceffdffbg129/bff9f77df5fffffff7fff7fff9f9ffff",
  "fff77ff1ffffffffbbfbfffdfdfffff3ff7g17/bff3ffffffffbfffff7ffdffffffff7bffff3fff3fbdffb",
  "f6f6g10/bbfffff6fcfffff9dbffffdbbbf9fbbffbf3f3f3fbfffbfff2f9fffffffaf6fafffffffbbff9df",
  "cff4dbfbff"]

/-- Packed bitset 38 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask38 : Nat := sunMask% [
  "g11/bfffffb7g10/bfffffbg11/bg35/bg71/dfffffdg23/dg47/dffffff7ffffffbff7f7g15/7fffffff7",
  "g24/bffbf7bff3g23/3ffffffffbg10/dfffbf7ffffff3ffbf7fffff7fffff7g12/7ffffffffbffffffffb",
  "ffbffffffffbffbff7g20/bffffffffbg17/7ff55f7fff377ff31ffffffdfffd9g12/77fff3g11/9dfff99",
  "fffff3f7fffdffffdg12/bg12/dfffd5g139/bg10/dfffdfffff9g11/ddg11/9dffffffbfffbg10/dg11/b",
  "ffffffffbg11/bffbg125/d5g13/7ffffffffd9ffffd9f7fffdf7fffbg13/bffdff3fff7f7ff7ffffff9g3",
  "7/7fffff3fffffbg41/bg17/7g35/7g11/7fff7g23/7g10/dff7ffdg23/77g48/7g42/7g16/dg11/7g41/d",
  "g10/bffffff7ffffb77g17/7fffffffffbfffffffbfffffbfffbg37/bg147/3fbfffffffffbg46/77g10/7",
  "7g40/bbfbff9ffbffdg17/bbg12/dffffffbfffbfffffffbffffdfffbbg17/bg271/bg59/bg52/7fffbfff",
  "ffbfffffff7g106/9fffff9fffffbg24/dfffdddg11/dfffd9fffffbffffddffffdg24/dffffffdg135/df",
  "77ff5g17/dfffffff77ffdg17/dfffff7ff7g35/7ffdg14/7fff7g29/dfffffddg10/dfffffff7fff7g11/",
  "dg23/ddffff5ffffff"]

/-- Packed bitset 39 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask39 : Nat := sunMask% [
  "g155/dg29/dg47/dg34/7g13/dffffffbffffdffffffbffbf7fff7g23/3ffffffffbg10/dfffbg126/9f7f",
  "ff377ff79g11/9g12/77fff3g11/bdffffdfffff7g23/bg12/dffff5g139/bffbg11/dfffff9g11/dffbff",
  "fffffffbg43/bg14/bg125/ddg13/7ffffffffd9ffffd9f7fffdd7fffbfbg11/bffdff7fff7g208/dg29/7",
  "7g173/bffffff7ffffbg19/7fffffffffbfffffffbfffffbg41/bg141/bg17/bg46/77g52/bbffff9ffbff",
  "dg17/bbg12/dfffffdffffbg35/bg313/bg74/bg13/7g106/dfffffbfffffbg24/dffffddg15/ddg41/dff",
  "ffffdg135/df77ff5fffffff7fff7fffffdfffffff77ffdg17/dfffff7g23/7g17/dg18/3fbfffbg29/9db",
  "ffffdffffdfbfffff7fff7g23/bfffffffbfffddffff5dfffff"]

/-- Packed bitset 40 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask40 : Nat := sunMask% [
  "g121/7g17/7g23/7g76/7ff7ffffffff7g15/bfffffff7g24/bffbf7bf33g22/33ffffffffbdg13/bf7fbf",
  "fff6ffaf7fffff7fffff6fffffffbfffffffeg14/bffbffffffffbffeg23/bfffffffffag16/7f3f3f7fff",
  "3fffff1g11/9fffbg25/9fffffdfff7f3g23/bg15/7f5g139/bfffffffbfbffffdfffbfbg11/dfffffffff",
  "bbf9ffdffffbbafag20/eafafffffffb9g10/bffbg122/7f775g13/7f7fffffffcffdfddfffffdf7ff5dg1",
  "4/dfdff7f7f6g38/efeffffffff7g10/7bfffffffbff7fffffff9fffeffffffffbfffffffffb9fffff9bg2",
  "7/ee7ffffffffefcfffffcg11/dffffffffeg28/cffff7f7ffffffffdg12/766g22/efffffffffdfffffff",
  "cg369/9bfdffffffffdf5fffb3f3ffffffff9bdg27/dfddffff67g32/dfedfff7fdfffffffffbbbffffaff",
  "ffffbg16/bbeffeeeg15/bfbg10/eg21/ebfag284/b3g17/7fffff3g11/bfffffffffbf3g41/7ffffffff7",
  "g17/7g74/7g72/dfffffffffbbffffdfdg37/efefffffceg249/7fffff7ffffffdffff7f7g17/6fcfffffd",
  "g11/dfffffff7fff7g19/efefeg11/dffcff5ffffff"]

/-- Packed bitset 41 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask41 : Nat := sunMask% [
  "g139/7g23/7g76/7g15/bg19/7g27/bf7fff3g23/3g23/bffffff3feffag12/2effff6g10/eeffffbg11/b",
  "g35/bg18/7fffffff7fff3f7fff377fff1g11/9g12/77fff3g11/bfffffdfffff3g23/bg17/5g154/dg17/",
  "dg12/9g11/ag60/7g11/7g11/7g29/7g54/7ffd5g13/6ffeeffff74ffffddfffffff7ff5g17/dff7fff6g4",
  "0/cg132/7fffffeg28/dffffff7g22/76g413/bg10/7ffffffbg46/67g52/bbffffaffffffbg16/bbefffe",
  "eg17/bg10/ag24/ag384/7g17/7g112/bfffffbg28/dg17/dffffffbg178/9f77ff5g17/9fffffff77ff1g",
  "11/bfffffdfffff3g23/3g17/dg14/7g11/6g27/dg11/dfffffff7fff7g19/efffeg11/dfffff5ffffff"]

/-- Packed bitset 42 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask42 : Nat := sunMask% [
  "g123/7g28/dffffff7fffff7g16/dffffff7g11/7g10/dg17/dg25/bg11/bg10/7g16/9fbfffffbffff33f",
  "ffffffffd77g21/9fffff9fffffffbfffdfb3ffffafffdf91g10/b3ffdfffffff85ffffd5ffcffdffffb9g",
  "10/e3g22/ddffffffffcff5ffffb3g17/3ffffd9g11/9fff7bffff7b3g17/9ffffddfff7b3fff7ffffffdg",
  "11/bbg15/793g23/bffffffffeffdfffffffff6f9fff6fdffcefdff9bfdg20/cefdg23/9ff82g10/dfdfff",
  "fffcfffffeffffffffefcg17/dfffceffffdffdffdeffffffefffffdfffdeg10/eefeffffffffcfdg27/dg",
  "17/d7ddg10/ddffdefdffffffffdffdfffffffff7g16/dffdg15/ed7ffffdfffff7g11/efffffffffeff4f",
  "fdg13/5dfffffeffffffffdfcffffff6ffff5fffffedffffffffdf5dg14/cf4fffffddffb3g13/3fffffff",
  "faff5fffff1fffff9ffffffffcffdff9ff9ff9ff9fff3f3ffbg17/e7fdffffffff8ff1ffc3g18/deffff76",
  "g21/ef6fffe57fffffeffdg12/e6fffffdfffdfcfffffffffdf4fffffffffdf57g10/dg30/bfffffbg29/b",
  "g29/bg266/9bf9g26/9bdg11/73g14/9ac9fff662ffb75fffcf55fffffffff258ffffffffdf4ffff357fff",
  "ffffffbfbfffffeffffaag15/bbfffffbbg11/afffbfbfffffffffaaeffffbg15/eag28/bb3bg10/bg15/b",
  "bbbfff6faffffffffaffaffbbbbfffebfffffffffbfbfffe6g10/ea3affffffffeffbfff6fbffffbg135/d",
  "ff6ffffffffaff6fffffffff6f6fffaffff9ffbfffbfbffdeg16/ceg28/8afbfffbffffbfbbffffbbffffb",
  "fffffffffbfbbfff7fffff7fffff3bfffbffbfffffffffbfbffffffffbg18/7g10/bfbfffbffbffffbffff",
  "77fffffffffdfdg15/d75g10/35fff8effffbbffffdadfffff7fffb75fffff5g21/cfffffa25ffffbg245/",
  "7f5fffffdg27/6fdfffefdfffefcfffffdg11/7fff7fffff6f5fffffffffefcg11/5g12/"]

/-- Packed bitset 43 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask43 : Nat := sunMask% [
  "g123/7g28/dg12/7g16/dg18/7g10/dg17/dg25/bg11/bg27/9fbfffffbffff3bfffffffffd77g27/dffff",
  "fffbfffdfb3ffffafffdf91g10/b3ffdfffffffc5ffffdffffffdffffb9g11/bg22/ddffffffffcfffffff",
  "f7g17/7ffffd9g11/9ffffbffffff7g17/9ffffddfff7bbg10/dg11/bbg17/7g23/bffffffffeffdg11/df",
  "ffefdfffffdff9bfdg20/eeg25/9ffdeg142/dg17/dfddg10/ddg14/dffdg26/dffdg28/7g21/eg19/5g15",
  "/dfdg11/5g15/df5g27/bg23/affffffff9fffffdg11/dff9ff9ff9ffffff3fbffbg17/e7fdffffffffcff",
  "dffd7g18/deg29/6ffff57ffffffffdg25/cfffffffffdf4g54/bfffffbg29/bg29/bg266/bbg28/9bdg11",
  "/73g15/ae9fff6fbffb77fffdf55fffffffff258ffffffffdf4ffff7f7fffffffffbfbfffffeg22/bg18/b",
  "fffbfbfffffffffbbfffffbg15/ebg28/bb3bg50/bbbbfffebfffffffffbfbfffeeg10/ee7effffffffeff",
  "bfff6g142/dff7ffffffffbff7g11/6fffaffffbffbfffbfbg20/ceg28/defffffbffffbfbbffffbbffffb",
  "fffffffffbg18/3bg27/bg29/bfbg11/bffff77fffffffffdfdg15/dfdg10/75fffbffffffbffffdfdffff",
  "fffffb7ffffffdg21/cg260/5fffffdg33/efdg11/dg15/7fffff6f5g11/dg11/5g12/"]

/-- Packed bitset 44 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask44 : Nat := sunMask% [
  "g123/7g35/7fffff7g16/dg18/7g28/dg25/bg11/bg35/bfffff7g33/dg13/bfffdff3ffffefffdf9g12/3",
  "ffdfffffffefffffdfffdffdffffbg11/e3g32/cg26/3ffffd9g11/9g29/9ffffddfffff3fff7ffffffdg1",
  "2/bg15/7f7g137/cg14/efdg17/dfffdffffffffdffdeg12/dffffeg10/eefeffffffffcfdg27/dg17/dg1",
  "7/dg11/dg12/7g48/7g21/effcg16/5dg14/dfcffffff7ffff5fffffedg10/7g15/eg11/bg23/affffffff",
  "dg14/dffdff9ffdff9ffdffffffffbg17/e7g10/cffdffc7g19/eg29/efffff7ffffffffdg47/dg377/9bf",
  "dg26/9bdg11/73g14/9ac9ffffffffb77fffff55fffffffff67effffffffdfcffff7f7fffffffffbfbg11/",
  "bg16/bg18/bfffbfbg10/afffffbg15/ebg65/6g10/bffbfffffffffebfffffffffbfbffffeg10/ee7efff",
  "fffffeffbfff6ffffffbg135/dg11/bg12/efffffaffff9ffffffbffffdeg46/dffffffbffffffbfffffbf",
  "ffffbfffffffffbg23/bg23/bg18/7g10/bg13/bffff77fffffffffdfdg28/75fff9ffffffbffffdfdffff",
  "f7fffb75fffffdg21/cfffffe6fffffbg247/5fffffdg27/6fffffefdg11/dg11/7fff7fffff6f5fffffff",
  "ffefeg11/dg12/"]

/-- Packed bitset 45 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask45 : Nat := sunMask% [
  "g123/7g88/dg17/dg25/bg11/bg27/bfbfffffbfffffbg10/77g27/dfffffffbg11/efffdf99g10/bbffdf",
  "ffffff8dfffffdffcffdffffb9g34/ddffffffffdffdg23/7ffffd9g11/bfff7ffffffb3g17/9ffffddfff",
  "fbbg10/dg29/d7g23/bffffffffeg14/9fffffdffcefdff9ffdg20/eeg25/9ffdg143/dg17/d7fdg10/ddf",
  "ffeg13/dg26/dffdg28/7g11/efffffffffeg26/eg10/cg11/5ffffffdffffffffdf5dg22/ddffbg14/bff",
  "ffffffaffffffff9fffff9ffffffffcffdff9ff9g11/bffbg18/7fdffffffffcffdffd7g19/efffff6g23/",
  "6fffff7fffffeffdg35/dg389/bbfbg26/9bg29/ae9fffffbffb75fffdf55fffffffffbd9ffffffffdfcff",
  "ff7f7g17/eg28/bbg15/bfbg10/bfffffbg16/bg42/bg24/ag14/bbbbfffebg15/eeg13/bffffffffeffbg",
  "146/dg11/aff6g11/6ffffffff9ffbfffbfbg20/ceg28/dffffffbffffbfbbffffbbffffbfffffffffbfbb",
  "fff7g31/bffffffffbg29/bfbg11/bffff77g28/7g16/aefffffbg16/b7g28/eg258/7f5fffffdg39/efef",
  "ffffdg21/6f5g23/dg12/"]

/-- Packed bitset 46 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask46 : Nat := sunMask% [
  "g123/7g41/7g16/dg29/dg17/dg25/bg11/bg35/bg53/bfffffbbffffefffffbg11/bbffdfffffffcfffff",
  "ffffcffdffffb9g10/eg23/ddffffffffcg26/3fffff9g11/9fff7g25/9fffffdfffff3g23/bg15/7f7g13",
  "0/dffffffcg14/efcg17/dfffcefffffffdffdg13/dg27/cfdg27/dg47/dg12/7g16/dg31/7g21/eg19/5d",
  "fffffeffffffffdfcffffff7ffff5g15/df5dg14/df5fffffffffbg14/3ffffffffbff5fffff1g14/dffdf",
  "f9ff9ff9ffdfffffbffbg18/7g10/dff9ffd7g19/efffff7g23/efffff7fffffeffdg35/dg389/bbfbg26/",
  "9bdg11/73g14/9ac9fffffbffb7g17/359ffffffffdfcffff757g39/bbg18/bfffbfbg10/afffffbg16/bg",
  "42/bg15/bbbbfffffeffffffffaffafffffffffebfffffffffbfbg18/bffffffffeffbfff7g142/dg11/af",
  "feg11/efffaffff9ffffffbffffdeg46/dffffffbg28/bg47/bg18/7g10/bg18/77g29/7g10/77fffaefff",
  "fbbfffffag10/b7g28/effffff77g252/5fffffdg39/efefffffdg11/7fff7g19/dg11/dg12/"]

/-- Packed bitset 47 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask47 : Nat := sunMask% [
  "g123/7g35/7fffff7g77/7g11/b9g11/9g21/dg13/bfffff5g22/33fffffffffdfdfffffdfffff9fffffbf",
  "ffffafffff9g23/efffff8g11/bg11/eg23/bg28/3f3fffff3fffff9g11/9fff3fffff7fffff3f3g11/9ff",
  "fffdfffff1g23/bg15/7f5fffbg127/bfffffffffbfbffffffffafdfffbffbfffffffffbdbff8effffbbf9",
  "ffdeffffffd9g20/eafaffffffff8fdg27/dbg10/bg12/7fffff3ffff9fffffbbffff9g60/775g17/7ffef",
  "74ffdfddfff7ffffff4dfffffeffffffffdfdffffff4g21/77g15/cfcg12/7g11/7ffffffffeff5fffff5g",
  "14/cffdffdffdffdffdfffff7g20/e7g10/cffdffc7g10/dffffffffeg20/dffffffffefffff7ffdffeffd",
  "g47/dffffffff7g368/9bf9fffff2ffdb5fffbff3ffffffff9bdg11/63g14/9acdfffffeg20/e67effffff",
  "ffcfccfff7c5fffffffffb33ffff27fffbb3g15/333fff66eg11/efffbfbg10/2g21/e2bag39/bb7g14/bb",
  "bffff67effffffffaffefffffffffebg27/ea3affffffffeffafff6f7ffffbffffffdfffffdfffff9g11/a",
  "fffffdfffffefffffdfffffcfffff9fffffdg41/bfffffdg20/dfffffbg18/7fffff3ffff9ffffffbffffd",
  "g47/d7fffffbg28/bg12/7g10/bg42/7g10/bg18/77ffffffbffdb9bg16/5g10/74fff8effffbbffffde9f",
  "ffff1bg32/cfffffc6dffffbg124/dfffffff9fffdf5g15/9f1g11/bfffdfffffbfbfffdfdfffff3g23/3g",
  "11/dfffffdg12/5fffffdg27/7fffffefdfffefcfffffdg11/6g21/efeg11/dfffff5ffffff"]

/-- Packed bitset 48 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask48 : Nat := sunMask% [
  "g123/7g35/7fffff7g77/7g12/bg11/bg35/bfffff7g47/bg11/afffff9g23/efffffdg11/bg11/eg23/bg",
  "36/3fffff9g11/9fffbfffff7g19/9fffffdfffff3g23/bg15/7f5fffbg139/bffffffffafdfffbg13/dff",
  "f9fffffbbf9ffdefffffffbg20/eafaffffffff8fdg27/dg11/bg23/9fffffbbffff9g61/7g18/7ffeff4f",
  "fdfddg10/5dg14/dfdffffff6g38/cfcg33/eg23/dfffffdfffffdg29/e7g10/cfffffcg20/eg29/efffff",
  "7ffdfffffdg47/dg377/9bf9ffffffffdf5fffbff3ffffffff9bdg27/9acdfffffeg20/e67effffffffcfc",
  "cfff7c5fffffffffbbbffffaffffffbg16/bbg21/bfbg10/ag21/ebg280/dfffffbg24/3ffff9ffffffbff",
  "ffdg47/d7fffffbg95/7g40/df9g29/dfff9fffffbbffffde9fffffbg33/efffffcedffffbg247/5fffffd",
  "g27/7fffffffdg11/dg11/7g21/efeg11/dg12/"]

/-- Packed bitset 49 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask49 : Nat := sunMask% [
  "g256/bg11/bg35/bfffff7g23/3g23/bg11/efffffbg23/efffffbg11/bg35/bg28/bf3fffff3fffff9g11",
  "/9fffbg11/bf3g11/9fffffdfffff1g23/bg17/5g143/bg10/dg17/dg10/bf9ffdfffffffd9g20/eafafff",
  "fffffdg29/dg42/bffffdg61/75g17/7ffff74ffdfddg10/5dg14/dfdffffff4g38/cfcg111/dfffffdg11",
  "/dffffffffeg20/dg14/7ffffffffdg426/bfbg10/7ffffff3fffffffffbg29/bfffffffeg22/7g28/b33f",
  "fff27fffff3g16/bbfffeeeg15/bfbg10/2g21/eafag309/bg11/bffffdg188/bfffffbg28/dg10/bffffd",
  "f9fffff9bg38/cefffffbg124/dfffffff9fffdf5g15/dfdg11/bg11/bfffdfdfffff3g23/3g17/dg18/dg",
  "35/dg11/dg11/7g35/dfffff5ffffff"]

/-- Packed bitset 50 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask50 : Nat := sunMask% [
  "g123/7g41/7g90/bg11/bg35/bg53/bfffffbfffffeg29/efffffcg11/bg11/eg60/3fffff9g11/9g29/9f",
  "ffffdfffff5g23/bg15/7f7g152/efdg17/dfffcefffffffdffdfffffffddg32/cfdg27/dg30/bffff9fff",
  "ffbbffff9g61/7g21/eff4g16/4dfffffeffffffffdfdffffff6g22/7g15/dfdg24/7g11/5fffffdg14/df",
  "fdfffffdffdffdg27/7g10/dffdffd7g19/eg29/efffff7fffffeffdg425/bbg28/9bdg11/6g15/9acg28/",
  "77fffffffffcfcffff7dg23/bbg15/bbbg17/efffbfbg10/ag22/bg42/bg15/bbbfffff7effffffffaffef",
  "ffffffffebg29/7bffffffffeffbfff7g142/dg30/3ffff9ffffffbffffdg54/bg95/7g10/bg18/77g11/b",
  "g28/76fffaeffffbbfffffebfffffbg33/effffff7fffffbg247/5fffffdg41/dfffffdg11/7g35/dg12/"]

/-- Packed bitset 51 in the quad geo5r11neg z certificate. -/
noncomputable def certificateQuadGeo5R11NegZMask51 : Nat := sunMask% [
  "g256/bg11/bg35/bfffff7g47/bg11/efffffbg23/efffffdg11/bg11/eg23/bg30/3fffff3fffffdg11/9",
  "g29/9fffffdfffff5g23/bg17/5g152/efdg17/dfffeefffffffdffdfffffffddg32/dg29/dg42/bffffdg",
  "61/7g18/7ffeff4g16/5dg14/dfdffffff4g38/dfdg24/7g11/5fffff7g23/dffdffdg38/dffdffdg20/eg",
  "20/dffffffffefffff7ffffffffdg56/7g369/bg10/df7g15/dbg28/daeg29/7fffffffffdg19/77ffff27",
  "ffffb3g17/3ffff6eg15/bfbg10/2g22/bg163/9g11/eg11/efffffdg17/dg47/dg51/bg11/bffffdg227/",
  "eefffffbfffffebfffffbg46/bg132/9fffff7g17/5g11/bg11/bfffffdfffff3g23/3g17/dg12/dfffffd",
  "g35/dg11/dg11/7g35/dg12/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R11NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R11NegZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2880/"])
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R11NegZMask2
private noncomputable def m5 : Nat := certificateQuadGeo5R11NegZMask3
private noncomputable def m6 : Nat := (sunMask% ["g2880/"])
private noncomputable def m7 : Nat := certificateQuadGeo5R11NegZMask4
private noncomputable def m8 : Nat := certificateQuadGeo5R11NegZMask5
private noncomputable def m9 : Nat := certificateQuadGeo5R11NegZMask6
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := (sunMask% ["g2880/"])
private noncomputable def m12 : Nat := certificateQuadGeo5R11NegZMask7
private noncomputable def m13 : Nat := (sunMask% ["g2880/"])
private noncomputable def m14 : Nat := (sunMask% ["g2880/"])
private noncomputable def m15 : Nat := certificateQuadGeo5R11NegZMask8
private noncomputable def m15c0 : Nat := certificateQuadGeo5R11NegZMask9
private noncomputable def m16 : Nat := certificateQuadGeo5R11NegZMask10
private noncomputable def m17 : Nat := certificateQuadGeo5R11NegZMask11
private noncomputable def m18 : Nat := certificateQuadGeo5R11NegZMask12
private noncomputable def m19 : Nat := certificateQuadGeo5R11NegZMask13
private noncomputable def m20 : Nat := certificateQuadGeo5R11NegZMask14
private noncomputable def m21 : Nat := certificateQuadGeo5R11NegZMask15
private noncomputable def m22 : Nat := certificateQuadGeo5R11NegZMask16
private noncomputable def m23 : Nat := certificateQuadGeo5R11NegZMask17
private noncomputable def m24 : Nat := certificateQuadGeo5R11NegZMask18
private noncomputable def m25 : Nat := certificateQuadGeo5R11NegZMask19
private noncomputable def m26 : Nat := certificateQuadGeo5R11NegZMask20
private noncomputable def m27 : Nat := certificateQuadGeo5R11NegZMask21
private noncomputable def m28 : Nat := certificateQuadGeo5R11NegZMask22
private noncomputable def m29 : Nat := certificateQuadGeo5R11NegZMask23
private noncomputable def m30 : Nat := certificateQuadGeo5R11NegZMask24
private noncomputable def m31 : Nat := certificateQuadGeo5R11NegZMask25
private noncomputable def m32 : Nat := certificateQuadGeo5R11NegZMask26
private noncomputable def m33 : Nat := certificateQuadGeo5R11NegZMask27
private noncomputable def m34 : Nat := certificateQuadGeo5R11NegZMask28
private noncomputable def m35 : Nat := certificateQuadGeo5R11NegZMask29
private noncomputable def m36 : Nat := certificateQuadGeo5R11NegZMask30
private noncomputable def m36c0 : Nat := certificateQuadGeo5R11NegZMask31
private noncomputable def m37 : Nat := certificateQuadGeo5R11NegZMask32
private noncomputable def m38 : Nat := certificateQuadGeo5R11NegZMask33
private noncomputable def m39 : Nat := certificateQuadGeo5R11NegZMask34
private noncomputable def m40 : Nat := certificateQuadGeo5R11NegZMask35
private noncomputable def m41 : Nat := certificateQuadGeo5R11NegZMask36
private noncomputable def m42 : Nat := certificateQuadGeo5R11NegZMask37
private noncomputable def m43 : Nat := certificateQuadGeo5R11NegZMask38
private noncomputable def m44 : Nat := certificateQuadGeo5R11NegZMask39
private noncomputable def m45 : Nat := certificateQuadGeo5R11NegZMask40
private noncomputable def m46 : Nat := certificateQuadGeo5R11NegZMask41
private noncomputable def m47 : Nat := certificateQuadGeo5R11NegZMask42
private noncomputable def m48 : Nat := certificateQuadGeo5R11NegZMask43
private noncomputable def m49 : Nat := certificateQuadGeo5R11NegZMask44
private noncomputable def m50 : Nat := certificateQuadGeo5R11NegZMask45
private noncomputable def m51 : Nat := certificateQuadGeo5R11NegZMask46
private noncomputable def m52 : Nat := certificateQuadGeo5R11NegZMask47
private noncomputable def m53 : Nat := certificateQuadGeo5R11NegZMask48
private noncomputable def m54 : Nat := certificateQuadGeo5R11NegZMask49
private noncomputable def m55 : Nat := certificateQuadGeo5R11NegZMask50
private noncomputable def m56 : Nat := certificateQuadGeo5R11NegZMask51

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [76157, 78310, 70593, 42357, 31143, 134859, 131349, 27212, 18440, 134920, 85501, 78707, 42407,
    216, 43194, 47388, 100419, 107674, 43890, 47431, 100502, 113317, 126846, 35978, 183677, 68872,
    78353, 31384, 18821, 106060, 41259, 85564, 134778, 45448, 36020, 53987, 46483, 85581, 7501,
    24181, 26245, 448, 71685, 139785, 142367, 100476, 210558, 18907, 119330, 108138, 43719, 64330,
    64336, 215079, 183825, 19723, 134475, 128010, 246110, 118326, 79197, 48229, 19376, 69267,
    172839, 194778, 112844, 107736, 100691, 111648, 74691, 64412, 134211, 54552, 257361, 193418,
    64966, 149189, 64828, 79158, 144121, 64925, 32862, 71837, 69601, 48118, 923, 54435, 92539,
    27774, 77104, 19483, 68985, 131443, 1964, 131580, 21208, 118428, 96100, 34418, 41602, 1335,
    221986, 132581, 184001, 113978, 34436, 55272, 55585, 128812, 122432, 141920, 46039, 156764,
    156400, 55806, 26273, 176286, 151868, 206046, 73676, 200369, 149363, 77318, 169597, 55197,
    121968, 120831, 255732, 55970, 135901, 86189, 49990, 44242, 174942, 48842, 48064, 69286, 2049,
    10654, 211405, 2126, 134527, 194226, 144422, 133183, 66330, 109893, 55950, 140551, 55986,
    156399, 101419, 106402, 190750, 142614, 113230, 212423, 89000, 48816, 19777, 131852, 176961,
    55421, 131871, 156677, 19915, 136361, 101142, 135765, 142499, 145267, 206616, 9787, 101660,
    237256, 160043, 112005, 49421, 101671, 49461, 102047, 25284, 199595, 242344, 50169, 149614,
    155632, 154771, 50200, 12952, 128155, 98996, 247399, 66748, 65927, 188642, 66760, 102277,
    2667, 106452, 126025, 41722, 122549, 57100, 112124, 106961, 151093, 172913, 140335, 134460,
    194082, 12513, 273623, 209947, 156853, 80160, 206939, 141985, 44742, 266281, 58794, 22190,
    120463, 107047, 93175, 145567, 95369, 102665, 73559, 150441, 152228, 156427, 156710, 102745,
    145315, 102049, 69501, 128096, 152291, 154640, 171988, 66684, 151509, 89336, 169691, 95126,
    84862, 156965, 156377, 102256, 50424, 136024, 136499, 50459, 145726, 237988, 3621, 132010,
    42663, 145837, 110114, 101841, 58262, 10456, 110140, 149301, 28241, 156876, 102527, 12641,
    121582, 67013, 41838, 156740, 79563, 4228, 77734, 80216, 96047, 111722, 42696, 220449, 45727,
    131936, 127114, 166382, 113253, 114244, 152287, 95015, 102757, 107881, 157046, 112111, 110032,
    156768, 120931, 250155, 131981, 111420, 145374, 145383, 228614, 50805, 149498, 132864, 37815,
    74554, 244568, 131706, 136623, 4221, 65984, 260820, 170078, 157023, 282461, 43290, 22146,
    136719, 112379, 152378, 156899, 84868, 173341, 108387, 194792, 34782, 107076, 155475, 132048,
    240897, 271802, 157104, 157130, 134054, 223742, 115095, 132099, 152435, 242449, 268466,
    157221, 162231, 157232, 289026, 87846, 72881, 157344, 157404, 123057, 157448, 157457, 269447,
    132899, 248164, 38457, 134085, 177914, 207459, 77959, 59542, 59559, 157648, 22469, 281661,
    157706, 256271, 218543, 162449, 157737, 241254, 143166, 252967, 59894, 238913, 288529, 157797,
    149904, 38747, 91289, 157817, 133059, 214551, 14340, 157843, 157862, 282520, 183092, 60066,
    157875, 219573, 157900, 51044, 207817, 181959, 157957, 22721, 103139, 157971, 130191, 289254,
    146710, 152956, 60432, 78079, 158019, 150575, 282573, 185393, 86779, 5297, 146858, 155972,
    51328, 266334, 158090, 158110, 271778, 118797, 280811, 242925, 158202, 282590, 191573, 134685,
    158246, 246376, 141205, 149971, 245035, 158282, 130536, 60952, 158319, 243640, 282606, 158393,
    39319, 158447, 61093, 61128, 78112, 23004, 128323, 156554, 116340, 190001, 61206]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [15319, 158556, 15343, 158565, 243089, 103701, 110433, 266447, 23073, 138044, 84354, 249467,
    158581, 156052, 256712, 5977, 144639, 113014, 226290, 270426, 124272, 249041, 158602, 293843,
    159161, 52937, 282683, 179319, 82980, 93486, 182199, 53012, 159184, 112736, 117611, 148305,
    35104, 179411, 159253, 213865, 151357, 87002, 62926, 197134, 150977, 151389, 154262, 253629,
    272360, 159370, 262301, 63094, 271241, 45336, 159417, 203282, 125388, 63239, 150886, 281288,
    264152, 261869, 125485, 112757, 205181, 270915, 159494, 127984, 40747, 192466, 159514, 209486,
    197319, 159558, 63374, 159593, 205646, 23641, 159610, 148840, 148858, 179810, 291945, 139291,
    267116, 148884, 282749, 209631, 148925, 118098, 141674, 83573, 139530, 88273, 63604, 214145,
    42292, 276114, 144022, 279780, 108433, 53696, 118226, 159786, 270666]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [7272]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 20 24 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [7272]
private theorem eq3 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [27166, 56, 23861, 7312, 132554, 111630, 7363, 29617, 63903, 47333, 192589, 53843, 18482, 71525,
    105866, 200059, 35434, 31159, 76494, 70707, 107775, 96002, 142336, 63980, 64176, 134896,
    24949, 189707, 68921, 100917, 24117, 44109, 71752, 68972, 176456, 203761, 54216, 18537, 26363,
    20287, 501, 54775, 27351, 85815, 88914, 34070, 225928, 54163, 160617, 144298, 64138, 134831,
    100607, 100612, 29782, 54625, 100748, 36344, 100879, 1024, 131823, 100722, 119267, 127525,
    100687, 113662, 211895, 109866, 109125, 200082, 113612, 19761, 131525, 24462, 257348, 19946,
    20077, 77069, 112133, 19365, 106344, 47956, 45704, 113688, 139930, 79095, 24672, 65084, 79615,
    128117, 19896, 25137, 101987, 47910, 100773, 20267, 78916, 26723, 72092, 34140, 183751, 79218,
    111324, 19396, 19288, 132806, 7847, 29821, 45806, 8565, 122207, 134758, 65519, 101130, 106639,
    127210, 118537, 101175, 27809, 112943, 106262, 106787, 112091, 106899, 106959, 58216, 159887,
    133308, 111455, 42843, 69622, 106122, 75005, 159846, 24267, 78467, 113872, 135634, 151066,
    87424, 9361, 233688, 84672, 101073, 1658, 192782, 106589, 48901, 109162, 77475, 41681, 37017,
    198251, 159862, 219476, 126884, 69444, 86199, 79964, 132662, 57898, 119871, 182535, 21716,
    161822, 114795, 49668, 21831, 28751, 161847, 228599, 133269, 162109, 65316, 145497, 192861,
    67177, 56516, 136761, 176158, 100933, 268089, 113168, 36638, 101114, 125795, 216774, 142419,
    72410, 194936, 25278, 11974, 112073, 232679, 205803, 11023, 31883, 113401, 12120, 56348,
    262766, 210669, 80036, 197662, 13026, 122665, 34666, 101759, 129402, 26827, 246635, 136579,
    25376, 21918, 110997, 160009, 142889, 70037, 235499, 141973, 43172, 41567, 155402, 22074,
    110195, 222116, 122590, 237279, 129318, 12861, 77794, 99270, 256427, 129529, 223713, 146016,
    59156, 151170, 150537, 38376, 160152, 219794, 160950, 128281, 160966, 151258, 205486, 26978,
    238839, 269194, 81042, 73001, 84283, 97806, 32123, 59952, 146552, 22625, 132230, 115641,
    14361, 102969, 178219, 161018, 107123, 256568, 291711, 248227, 152823, 111155, 169236, 60275,
    107951, 14838, 182899, 268306, 247770, 256695, 130608, 265198, 67745, 221193, 249447, 260476,
    276836, 287466, 160247, 121767, 238306, 160310, 151573, 117525, 148233, 282196, 293664,
    263693, 275892, 154088, 254171, 87068, 74831, 105409, 290952, 63331, 262313, 286380, 32711,
    149052, 98534]
private theorem eq4 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 35373, 23940, 35383, 69545, 47258, 35449, 112, 35901, 18743, 181437, 27656, 407, 127068,
    24131, 48211, 161279, 24314, 210624, 41288, 85783, 7512, 64384, 77103, 71709, 3019, 238631,
    50767, 33730, 102608, 53967, 64223, 8866, 164813, 36439, 29804, 34101, 198439, 184242, 75131,
    56800, 125912, 65786, 50140, 177044, 129391, 80540, 190671, 129433, 109555, 247588, 140754,
    72828, 84709, 102629, 279551, 292379, 237288, 266318, 283302, 137777, 160233, 224379, 67833,
    228958, 174110]
private theorem eq5 : m4 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [7272]
private theorem eq6 : m4 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [35373, 18351, 35449, 68757, 35865, 35901, 27172, 105813, 105897, 7550, 24085, 24368, 53812,
    181479, 176210, 85783, 407, 19513, 18516, 77103, 31348, 24314, 139969, 85153, 7512, 24131,
    100809, 8622, 132570, 200296, 139845, 261012, 8683, 108254, 164813, 29804, 34101, 36310,
    36852, 9758, 75131, 129377, 102947, 102616, 13146, 64223, 8204, 188948, 160882, 47039, 198439,
    24348, 108211, 206660, 184242, 83854, 155629, 102703, 10993, 84053, 50767, 177044, 109542,
    142711, 151134, 28949, 242858, 115596, 14474, 283302, 217304, 265711, 280280, 270340, 160235,
    67833, 113028, 225060, 203095]
private theorem eq7 : m4 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 20 24 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [23940, 47258, 35373, 134950, 112, 105813, 31329, 53812, 181437, 64224, 24202, 407, 78811,
    30303, 169214, 85783, 118273, 7550, 140054, 31348, 24314, 210624, 1113, 113553, 24429, 8622,
    132570, 218920, 113995, 8125, 164813, 160882, 108211, 79128, 183406, 9758, 113863, 34518,
    129377, 64223, 36439, 188948, 47039, 34101, 278205, 41656, 200497, 184242, 242071, 183367,
    155629, 49303, 12134, 177044, 20832, 28731, 114697, 236926, 140824, 233752, 142711, 102947,
    113342, 12808, 151134, 279551, 123185, 242274, 81213, 248998, 112400, 152895, 270340, 160233,
    237449, 124029, 137932, 110677, 203095, 285629, 23484, 209424, 214198]
private theorem eq8 : m4 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [23940, 27166, 23861, 47258, 111630, 7363, 29631, 63903, 47333, 134950, 192589, 112802, 31329,
    64117, 24372, 200059, 70707, 181437, 24202, 47446, 7582, 68921, 144278, 47484, 64224, 142336,
    44109, 135129, 24429, 34070, 48035, 69090, 19396, 206376, 70764, 109883, 501, 100612, 119267,
    43133, 88914, 106359, 7847, 94688, 206494, 244706, 29782, 218920, 8983, 144298, 1113, 160882,
    24473, 100687, 54933, 134758, 65669, 1024, 1042, 113553, 131823, 210624, 139930, 154533,
    113662, 169624, 166333, 140054, 20267, 92503, 132806, 36260, 75005, 219489, 113935, 19896,
    200497, 195816, 101987, 106439, 48170, 78916, 106344, 70808, 149168, 65084, 9361, 113995,
    183406, 77475, 3109, 242071, 177249, 118537, 101157, 48681, 135857, 3449, 232970, 86414,
    159887, 11603, 12808, 69622, 113490, 48362, 98677, 114571, 135407, 28349, 254377, 183982,
    1658, 101283, 189403, 106639, 49831, 65556, 65253, 112943, 219476, 159948, 49303, 33052,
    126884, 69444, 122511, 79964, 216702, 84059, 132662, 262766, 120923, 20800, 20832, 108666,
    49668, 121035, 102385, 133269, 112362, 149702, 37438, 108676, 142889, 114697, 99189, 67061,
    140901, 56516, 12861, 112133, 79218, 135634, 66227, 96182, 65485, 160025, 71879, 135750,
    69340, 48485, 198974, 183367, 145615, 155629, 232679, 11023, 149295, 112975, 110031, 131620,
    195630, 2607, 37207, 133008, 119183, 72474, 34666, 21757, 89475, 72612, 28731, 107922, 80187,
    140824, 136204, 145497, 41567, 142711, 136675, 66116, 42951, 142950, 4260, 50889, 70944,
    72317, 107069, 50559, 49739, 216838, 166481, 279551, 181764, 152463, 30669, 155706, 150539,
    204775, 160154, 4678, 146221, 160950, 30091, 238791, 160179, 133888, 201477, 59525, 137364,
    289212, 137382, 242274, 273717, 59812, 178029, 291517, 81213, 155795, 137651, 254292, 22625,
    141164, 132230, 142035, 207734, 137749, 248227, 152821, 248998, 60275, 231677, 240373, 152895,
    213041, 153024, 158120, 5531, 264592, 278872, 160233, 112483, 124029, 223218, 153142, 156018,
    282164, 137932, 70275, 160247, 221219, 82108, 160310, 62572, 153857, 225060, 160424, 153925,
    108886, 263693, 154088, 171268, 163122, 160348, 255362, 87068, 228353, 239783, 260771, 209424,
    209458, 262313, 40957, 139482, 53532, 163650, 155438, 18258]
private theorem eq9 : m1 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [7272]
private theorem eq10 : m9 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [7272]
private theorem eq11 : m9 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [56, 105813, 112, 107775, 76494, 53812, 71525, 45620, 24091, 132554, 64176, 134896, 96002,
    113475, 105866, 78811, 64077, 31159, 118273, 24117, 18537, 69593, 214315, 71752, 54163,
    200082, 100722, 19365, 76520, 113688, 131525, 169214, 36344, 7550, 27351, 85815, 109125,
    36055, 176456, 8622, 79095, 54775, 108211, 8565, 128117, 142800, 74707, 30303, 109866, 164813,
    183751, 19288, 24672, 79128, 169512, 192782, 216680, 55245, 41681, 37017, 9758, 198251,
    106787, 34518, 119871, 182535, 50825, 129377, 114795, 126910, 162109, 111441, 43172, 67177,
    231588, 203761, 43109, 278205, 268089, 140681, 56800, 112091, 2475, 89938, 12134, 258126,
    197662, 41518, 25376, 106959, 101871, 113149, 133308, 235499, 114524, 110195, 136761, 99270,
    129529, 251275, 32123, 81242, 123650, 256606, 256609, 115988, 270340, 256695, 281141, 188888,
    121767, 208434, 285629, 255389, 292202, 260624]
private theorem eq12 : m9 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [7272]
private theorem eq13 : m9 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [7272]
private theorem eq14 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (1, -1, -2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [76157, 27166, 111630, 105813, 31143, 131349, 105843, 29631, 134920, 53812, 216, 47439, 18482,
    176267, 118273, 200059, 7550, 106060, 183677, 24202, 46483, 24113, 78811, 94126, 134896,
    142336, 70707, 68874, 30303, 105866, 94655, 131360, 501, 111911, 47081, 8204, 34070, 48362,
    132828, 118324, 31251, 119330, 200158, 85179, 142353, 200082, 85758, 19761, 176158, 64477,
    113688, 29782, 119267, 36260, 75005, 54775, 113662, 75010, 198871, 144889, 172749, 43719,
    8622, 128688, 169214, 100687, 108211, 112133, 45704, 132768, 24473, 144298, 142134, 8125,
    88914, 132761, 134475, 160882, 139930, 139845, 20267, 113490, 71752, 118407, 8694, 1042,
    92811, 164813, 128722, 1226, 79218, 203761, 64948, 24226, 1343, 20293, 108115, 144954, 1609,
    140129, 106620, 25137, 142195, 65568, 184059, 55986, 192818, 109948, 21510, 79316, 78916,
    106114, 135634, 133167, 66227, 140456, 142384, 98903, 135673, 168545, 128944, 212536, 1658,
    125840, 111973, 216680, 128784, 142800, 190733, 144998, 164251, 20058, 9744, 108191, 189220,
    44242, 48816, 73557, 1504, 114761, 131679, 220360, 135707, 3111, 142509, 36676, 190750, 29869,
    86189, 250167, 140681, 135386, 278205, 41467, 216123, 96182, 55131, 206616, 140645, 112929,
    199864, 144332, 183367, 145615, 87656, 109994, 33054, 106787, 240766, 11974, 232679, 145626,
    106819, 199595, 129011, 34518, 163908, 145349, 274526, 249853, 122529, 156768, 195630, 2607,
    152095, 89406, 145385, 118448, 160067, 80080, 216577, 99054, 25335, 135974, 177122, 21747,
    106899, 188368, 200833, 96515, 4149, 145417, 41489, 136589, 25390, 31699, 112124, 106975,
    142690, 142881, 136152, 72737, 233676, 216751, 111441, 180482, 142928, 233752, 96047, 102947,
    108387, 12779, 107061, 231588, 118492, 101112, 142419, 50021, 25278, 145290, 69444, 145305,
    110014, 145177, 145315, 149585, 96273, 205246, 155632, 11147, 167997, 250155, 111396, 145807,
    72453, 210685, 145366, 182535, 163931, 49599, 34666, 101739, 21765, 93940, 2659, 3485, 108666,
    121018, 127800, 136509, 142664, 106924, 72612, 94916, 127924, 41518, 161847, 110873, 2735,
    172909, 112321, 108346, 108364, 122689, 20957, 131698, 106959, 112362, 101871, 111015, 65986,
    89691, 140083, 187646, 102895, 28241, 136164, 203787, 145766, 142711, 58764, 144534, 65352,
    4260, 145548, 194792, 70944, 142963, 50551, 136761, 58548, 57646, 99270, 198974, 154616,
    112073, 122458, 75191, 50169, 156432, 66684, 145818, 21716, 80135, 238582, 136106, 30501,
    37378, 134270, 180642, 136186, 110188, 36818, 110195, 145567, 107088, 22296, 256427, 93246,
    166481, 226559, 145859, 242104, 67304, 13206, 277692, 233949, 145968, 267391, 4335, 168994,
    152435, 160115, 242449, 146016, 243115, 151170, 146053, 286454, 132124, 281943, 31272, 146122,
    146147, 146172, 146178, 175086, 149809, 220696, 251275, 123071, 262430, 123083, 160175,
    115434, 238791, 217053, 201463, 115467, 133888, 26978, 228673, 137353, 206091, 123330, 143123,
    242274, 265677, 146378, 123425, 146426, 143158, 155719, 217159, 137549, 291690, 129907, 81242,
    146499, 146534, 146556, 146565, 243382, 214551, 142277, 146585, 146597, 60066, 224085, 67634,
    102969, 146640, 161018, 152823, 123650, 107140, 51044, 248295, 282548, 201925, 14618, 112400,
    256609, 285371, 146710, 152912, 73917, 112420, 146741, 238523, 146777, 146796, 146816, 51249,
    115850, 132297, 123788, 146858, 112448, 217304, 207966, 146899, 5468, 119534, 103354, 5504,
    5547, 86853, 39105, 210736, 221099, 115988, 282158, 146938, 103485, 213225, 160235, 171746,
    130524, 112483]
private theorem eq15c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [146965, 130536, 161036, 124029, 193784, 158393, 39319, 143274, 282164, 67745, 155164, 116322,
    147045, 137993, 15251, 147056, 153292, 116384, 221219, 141322, 110447, 147114, 15469, 147129,
    74812, 147136, 144618, 178759, 239162, 82065, 27071, 23109, 82108, 103929, 281426, 281798,
    108787, 138166, 259446, 105148, 125117, 276759, 182146, 182178, 148214, 148233, 113119, 91484,
    153994, 107455, 148300, 278072, 83044, 213813, 282196, 148416, 275892, 160438, 287943, 281879,
    254171, 263219, 267430, 276237, 285629, 148474, 148480, 29494, 283911, 292167, 62926, 154201,
    231190, 150977, 148575, 148582, 148597, 237016, 125293, 161216, 264867, 271243, 281555,
    148665, 105363, 63181, 282221, 261841, 255389, 148713, 281288, 107502, 261869, 107552, 270915,
    163400, 174722, 291883, 105514, 249131, 263293, 192509, 192518, 159558, 111072, 98407, 148858,
    179810, 163495, 144227, 17960, 242781, 148915, 141640, 154355, 23731, 198223, 228545, 105525,
    105567, 286748, 149052, 98520, 18171, 154456, 18193, 181181, 29594, 267778, 149081, 254753,
    18258, 282251, 88004, 253777]
private theorem eq15c450 : m15c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1,
  0) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, -2) (1, 1, 0)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [32, 23861, 35373, 78310, 18351, 7312, 27172, 63903, 78707, 47333, 7363, 85511, 205223, 18668,
    27221, 105897, 134859, 107674, 43194, 107775, 63980, 24368, 31159, 68921, 71525, 36020, 18870,
    64077, 100476, 192589, 24949, 181479, 176210, 88754, 189707, 31384, 100607, 18537, 64223,
    134211, 64330, 215079, 100612, 100419, 257348, 85581, 139937, 128010, 112844, 100722, 151055,
    7847, 200296, 100917, 109125, 111648, 214315, 69114, 64828, 35498, 68985, 69286, 19723, 20287,
    108138, 47039, 132570, 8774, 96100, 36310, 64966, 48331, 211895, 34140, 70808, 73589, 188948,
    214273, 19184, 24267, 144121, 211405, 35531, 107691, 48118, 19680, 19365, 85815, 69267, 32862,
    246110, 34101, 108227, 101609, 42843, 69601, 100699, 220024, 176286, 100809, 19396, 79197,
    149191, 75035, 132581, 206536, 113978, 101130, 184242, 72410, 174923, 237256, 112005, 102175,
    58216, 69622, 927, 77104, 1024, 100933, 100796, 132806, 131852, 151066, 260946, 134758,
    149363, 144422, 206660, 101175, 88962, 101987, 160043, 11007, 112091, 50084, 131981, 145688,
    119871, 102239, 26803, 20832, 129377, 198765, 114795, 28751, 41722, 122343, 24831, 228599,
    57146, 110997, 101841, 140335, 4228, 22165, 66150, 106485, 13146, 100773, 41602, 1964, 27351,
    106335, 106344, 36852, 176961, 41656, 89160, 10654, 2126, 19896, 55197, 218866, 37017, 27809,
    216190, 198251, 55806, 106262, 219476, 150441, 155629, 57765, 102703, 122139, 28180, 86199,
    102039, 152002, 79964, 2500, 128096, 12134, 128155, 102769, 152404, 197662, 122665, 177435,
    50409, 110976, 101712, 120058, 101759, 136024, 57037, 229525, 215053, 114828, 109542, 244568,
    12470, 109554, 136623, 31748, 72699, 101885, 77753, 112379, 22211, 149753, 151145, 223709,
    274667, 129600, 162231, 268231, 157232, 150537, 136982, 254716, 146204, 77921, 160152, 219794,
    164660, 185261, 178219, 111155, 256606, 115769, 157971, 257579, 212075, 185393, 281766,
    150601, 249238, 282430, 263348, 115962, 242925, 213157, 123965, 270340, 103520, 149971, 34834,
    103555, 258638, 158319, 121767, 238306, 126914, 113014, 116514, 226290, 110677, 241879,
    182199, 293664, 263693, 179421, 280420, 150172, 179485, 276928, 98048, 87068, 74831, 23484,
    264152, 26055]
private theorem eq16 : m15 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [42357, 35865, 203629, 56, 100502, 7349, 41259, 33191, 180226, 7484, 76494, 163714, 257380,
    47388, 85783, 77069, 210558, 242813, 407, 19513, 176456, 27715, 31348, 68972, 54625, 198439,
    21208, 182418, 19288, 24303, 131510, 71837, 109610, 19946, 9836, 13073, 192861, 34782, 67177,
    18821, 47910, 42861, 48056, 19376, 45467, 73619, 19777, 128117, 194226, 106639, 156400, 75131,
    111420, 50767, 102179, 151509, 126025, 170004, 190853, 110064, 102616, 77804, 164913, 268153,
    107951, 288029, 51328, 256019, 170974, 103500, 191620, 116165, 208434, 159161, 73445, 188136,
    228353, 180161]
private theorem eq17 : m16 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 7, -8) (1, 1, 0) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [42357, 35865, 47258, 56, 27212, 41259, 201, 204531, 45620, 232899, 77069, 47388, 206376, 54216,
    210558, 64224, 31348, 68972, 54435, 113553, 176456, 20664, 21208, 182418, 19380, 1113, 71837,
    19946, 192861, 67177, 85501, 18821, 42861, 140052, 131580, 26363, 36097, 448, 19777, 78467,
    34436, 106585, 106639, 121968, 20077, 156400, 102179, 151509, 102827, 177044, 247399, 188642,
    56993, 126025, 170004, 190853, 128551, 77794, 155475, 279551, 290823, 205486, 115596, 256568,
    288029, 51328, 256019, 61391, 208434, 159161, 203095, 260023, 292202, 150886]
private theorem eq18 : m16 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 5, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23896, 42357, 35865, 203629, 35385, 7349, 100502, 45620, 33191, 204535, 23975, 64001, 232899,
    47378, 176398, 180226, 77069, 257380, 281, 19513, 68972, 242813, 27715, 19046, 7484, 31348,
    35545, 1113, 214257, 19093, 55956, 106239, 192861, 18748, 48056, 100879, 140052, 27686, 1241,
    187476, 2089, 3050, 9967, 10058, 156400, 106444, 200742, 50767, 102179, 151509, 173435,
    170004, 190853, 128551, 131738, 77804, 268097, 201419, 288029, 111743, 231736, 191620, 116165,
    186777, 159161, 73445, 188136, 179764, 180161]
private theorem eq19 : m16 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 7, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23896, 35385, 7349, 47421, 23975, 78347, 45620, 33191, 204535, 232899, 41259, 180226, 19513,
    54216, 35545, 149164, 8469, 242813, 88522, 18748, 33286, 7979, 7484, 74691, 1113, 1241, 64535,
    187476, 19093, 150405, 18821, 68850, 47910, 140052, 189870, 27686, 19380, 36097, 71837, 73619,
    19777, 2089, 3050, 9967, 101334, 108282, 106444, 259882, 102720, 203832, 102179, 219294,
    102827, 65927, 56993, 11397, 128551, 131738, 11754, 35747, 268097, 115176, 115283, 4498,
    93419, 290823, 231736, 191620, 221249, 171220, 188136, 248849, 179764, 41017]
private theorem eq20 : m16 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 5, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26153, 35385, 78310, 23975, 47258, 41208, 63903, 27212, 18440, 78707, 47333, 78347, 43194,
    18748, 134950, 192589, 107674, 43890, 24368, 68921, 85501, 33191, 232899, 64077, 113475,
    134895, 41259, 118297, 47484, 45620, 88754, 204531, 18821, 74707, 134211, 64334, 100612,
    109883, 36274, 47421, 135129, 7979, 149164, 206376, 26245, 19723, 54216, 69090, 36055, 7847,
    448, 108130, 149189, 64654, 118399, 7582, 19380, 85815, 1113, 1241, 27842, 1411, 144121,
    85581, 48118, 109866, 77104, 79197, 32862, 113553, 128017, 36097, 246110, 107691, 140052,
    106367, 149168, 131521, 240705, 65669, 69622, 69267, 111648, 176286, 7926, 211405, 68985,
    48331, 135318, 106344, 69286, 214315, 19396, 132806, 132581, 134758, 200369, 72159, 189403,
    101323, 114230, 112005, 128096, 21977, 29950, 34418, 19365, 24609, 47948, 36360, 219489,
    206046, 9361, 2126, 149363, 19888, 101283, 136342, 183402, 101142, 47100, 66377, 101419,
    37017, 49990, 101987, 219476, 155629, 112091, 149295, 122511, 132662, 112111, 110032, 262766,
    258126, 219294, 66760, 56993, 107905, 41722, 133269, 149529, 107922, 101841, 236926, 149301,
    41543, 260111, 98842, 43172, 22237, 149753, 44109, 1024, 48043, 140114, 41658, 112876, 194226,
    31247, 108282, 142616, 155534, 160043, 28180, 188821, 49461, 102757, 206289, 154779, 12134,
    12952, 216640, 159978, 152404, 193560, 102827, 118561, 177044, 65927, 84862, 220305, 135957,
    112278, 120058, 20832, 232970, 136024, 229525, 129377, 164407, 110101, 109554, 24866, 136623,
    149702, 31748, 77686, 134460, 142899, 246577, 21996, 31960, 114524, 96989, 114542, 102929,
    136204, 41567, 155396, 67015, 136675, 136693, 22190, 112379, 152378, 136303, 28925, 12871,
    135616, 266501, 260843, 235653, 115176, 149769, 157232, 97330, 150539, 184863, 245849, 235843,
    143036, 266167, 223851, 235970, 289212, 149878, 219113, 84251, 97747, 224034, 252967, 137651,
    254292, 172193, 137743, 60093, 149935, 178219, 248227, 237315, 118654, 257551, 231677, 157971,
    158013, 158019, 185393, 156524, 248388, 149971, 275129, 232763, 158447, 281141, 153142,
    137932, 116340, 280354, 23047, 39431, 15343, 32226, 226290, 107290, 116539, 241560, 186776,
    281860, 182199, 240653, 263693, 179421, 156265, 195319, 150172, 154126, 171800, 139108, 87068,
    125335, 159417, 159439, 292202, 246439, 262313, 159641, 265501, 139482, 95861, 125678, 278643,
    163650]
private theorem eq21 : m15 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, -4) (1, 1, 0) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [32, 42357, 23861, 56, 23940, 35373, 31159, 7363, 24091, 36020, 43133, 134863, 47388, 27221,
    18537, 100607, 71525, 18870, 100419, 54435, 112844, 257348, 189707, 64224, 21208, 64925,
    128010, 215079, 205223, 139937, 96100, 184242, 48064, 183751, 100691, 1256, 93794, 71837,
    214273, 19777, 114571, 144422, 169597, 55245, 102745, 69501, 66748, 119871, 47910, 131443,
    69601, 27351, 48170, 107736, 134831, 47956, 92503, 118428, 36439, 176961, 10654, 3050, 200497,
    2271, 106639, 35531, 55806, 150441, 49303, 102047, 128155, 247399, 197662, 95126, 122665,
    101712, 12357, 50825, 24831, 37438, 140335, 4228, 156899, 95369, 113342, 155475, 160154,
    196120, 33381, 13893, 81213, 164660, 137749, 51328, 270340, 130473, 61391, 188888, 121767,
    113014, 161072, 179485, 276928, 154262, 260023, 276114]
private theorem eq22 : m21 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 3, -8) (1, 1, 0) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [23861, 24024, 73, 23940, 139875, 43543, 188, 112802, 64083, 134943, 87340, 24091, 126846,
    36020, 43133, 134863, 113317, 47446, 68850, 74682, 139785, 105934, 70756, 134870, 46921,
    131580, 140021, 88734, 54552, 183963, 85564, 7501, 64224, 64925, 48170, 21208, 69644, 181099,
    107736, 135308, 1352, 128010, 144278, 27454, 54435, 71837, 2049, 222193, 3050, 169597, 142628,
    135948, 273623, 100419, 346, 1256, 18907, 19777, 114571, 10654, 73676, 144422, 48485, 127093,
    166333, 21812, 86459, 26225, 33286, 923, 54573, 92503, 19492, 176961, 71879, 189000, 200497,
    106639, 49175, 195816, 150441, 49303, 21559, 163890, 69501, 89938, 128155, 37718, 151509,
    168013, 72474, 12305, 21734, 30490, 160711, 2806, 37438, 34715, 99189, 4228, 49739, 93274,
    30669, 204775, 160152, 33381, 132144, 81213, 282520, 137749, 130136, 178301, 133468, 150601,
    153024, 242167, 5697, 203049, 256946, 98048, 154262, 143903, 53532, 83632]
private theorem eq23 : m21 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, 1, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [32, 23896, 23861, 35373, 109096, 7349, 47019, 105897, 134863, 27221, 100607, 18668, 36020,
    205223, 18870, 68850, 18537, 134870, 88734, 7484, 181099, 188948, 151034, 189707, 33286,
    183768, 128010, 215079, 71837, 151055, 257348, 96100, 184242, 214273, 150405, 19777, 211415,
    144422, 9967, 108227, 69720, 88962, 35531, 237256, 56265, 11007, 69501, 113275, 90177, 80228,
    100773, 42843, 27351, 96016, 100691, 100796, 134831, 118428, 64535, 176961, 150426, 10646,
    169512, 9908, 3050, 189000, 2271, 55245, 218866, 49175, 151933, 150441, 50593, 102720, 102745,
    102039, 50084, 72446, 77551, 2475, 89938, 128155, 102769, 168013, 122665, 12305, 50409, 20130,
    20860, 122343, 109542, 24831, 22211, 11748, 35747, 268097, 223711, 115283, 146101, 33381,
    13893, 164660, 201874, 137749, 150601, 263463, 270340, 238414, 137776, 108760, 5977, 113014,
    116514, 274942, 248745, 23484, 151017, 41017, 95905, 204243]
private theorem eq24 : m21 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 3, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [32, 23896, 27195, 188, 43543, 109096, 112802, 73, 47019, 87389, 105897, 134943, 134863, 24091,
    27221, 35938, 74682, 68850, 88734, 72111, 134870, 46921, 183963, 41360, 64376, 65425, 183768,
    257348, 346, 48170, 1980, 144276, 214273, 273413, 19492, 1555, 222193, 69720, 174942, 33286,
    181099, 135308, 1256, 19777, 114565, 10646, 195490, 127093, 9488, 11007, 28563, 100773,
    134831, 64535, 100906, 169512, 9908, 27883, 3050, 189000, 2271, 106639, 48485, 189921, 166333,
    161588, 122072, 49303, 50593, 56265, 163890, 102047, 89902, 77551, 215129, 2475, 125974,
    161630, 113275, 168013, 12305, 20130, 21874, 37438, 80582, 80228, 268097, 218882, 132144,
    81213, 137584, 137749, 272828, 210185, 263463, 137776, 108760, 245106, 138067, 274942, 53074,
    94073, 95905]
private theorem eq25 : m21 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 1, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 35385, 23861, 78310, 23896, 35373, 18351, 23975, 27172, 35872, 7349, 18668, 105897, 134863,
    160, 205223, 24368, 47421, 127067, 27221, 100419, 43198, 73540, 68921, 36020, 7484, 45620,
    189707, 204535, 18748, 18870, 29638, 100476, 181479, 33191, 113475, 232899, 192589, 180226,
    204498, 100607, 176398, 223097, 19513, 100612, 281351, 18537, 33286, 151645, 218273, 189870,
    257380, 8314, 48118, 109125, 139937, 24462, 257348, 74707, 64535, 214257, 246110, 187476,
    7849, 54706, 151055, 35629, 73619, 29740, 7979, 150405, 96100, 24267, 19680, 8413, 1113, 1241,
    94658, 188948, 77104, 161335, 19503, 36310, 95006, 140052, 70907, 85815, 69286, 149191,
    132581, 206660, 184242, 169634, 168589, 58216, 100773, 27686, 34140, 100699, 220024, 100796,
    113705, 8239, 79197, 32862, 132806, 176961, 41656, 89160, 149363, 189513, 9967, 101130,
    109596, 106239, 218866, 127214, 106389, 88962, 34310, 114230, 55336, 206756, 101987, 174923,
    110959, 106444, 56265, 10993, 112091, 102104, 254771, 128096, 102827, 122343, 109542, 11397,
    24831, 109554, 31748, 110997, 72699, 131738, 149753, 78552, 35747, 68985, 27351, 106335, 927,
    214273, 166360, 10654, 2089, 134758, 21260, 169512, 19896, 78408, 3050, 101283, 9941, 77313,
    127218, 2271, 55245, 108282, 79743, 37655, 37017, 160669, 21501, 189214, 259882, 79838,
    102703, 122139, 28180, 102720, 95017, 86199, 151989, 122511, 72446, 177032, 203832, 2475,
    172758, 56913, 165529, 114066, 128155, 212232, 145783, 12987, 114081, 102179, 113275, 145688,
    102204, 12329, 120058, 86414, 136481, 58056, 175890, 58093, 128551, 106937, 244568, 12470,
    90177, 107922, 30522, 101841, 4228, 112383, 22211, 152382, 232928, 11754, 28925, 268097,
    99913, 274667, 195241, 115283, 146204, 204817, 141166, 201874, 257579, 212075, 231736, 130310,
    270340, 149971, 34834, 171067, 258638, 124093, 126914, 113014, 116514, 119090, 74280, 182199,
    117536, 125213, 35100, 167634, 267880, 274942, 293664, 35190, 251867, 179475, 172828, 217971,
    98194, 287096, 23484, 151017, 73451, 188136, 274133, 107589, 274024, 144022, 95905, 144078]
private theorem eq26 : m15 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 3, -4) (1, 1, 0) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35865, 203629, 134951, 85511, 24165, 7312, 100502, 31159, 63903, 281, 71525, 19046, 64001,
    63980, 100635, 68972, 144121, 100879, 77069, 215079, 19093, 96873, 24949, 85581, 176210,
    42843, 25061, 8449, 26363, 214315, 21219, 19184, 108227, 55956, 72410, 41722, 69601, 69622,
    100917, 211895, 176286, 31348, 27715, 100722, 34101, 106047, 107727, 150426, 55197, 118520,
    216190, 198251, 155460, 184107, 57765, 200742, 2500, 109718, 28613, 219294, 173435, 228599,
    136623, 192861, 21149, 266773, 111155, 150601, 116165, 40683, 113451, 159690, 180161]
private theorem eq27 : m26 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 7, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [26153, 7312, 78347, 63903, 87389, 64077, 31159, 134870, 71525, 183768, 88057, 24485, 134211,
    151034, 144121, 68850, 19093, 64828, 273413, 108227, 85581, 69622, 100917, 181099, 8449,
    36097, 180319, 166333, 72410, 119871, 26229, 176210, 42843, 214315, 176286, 19396, 149164,
    19184, 34101, 206406, 131852, 150426, 9908, 189000, 55197, 27809, 216190, 44239, 50593, 50084,
    89902, 152404, 219294, 149498, 259063, 146101, 185261, 185393, 249238, 150172, 41017, 159690]
private theorem eq28 : m26 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 5, -8) (1, 1, 0) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [7330, 26153, 203629, 134951, 7290, 70658, 7312, 24165, 100502, 31159, 63903, 87389, 134870,
    281, 78859, 24154, 74407, 71525, 64001, 19046, 27569, 77069, 150384, 190171, 18839, 25061,
    8449, 19093, 180319, 106047, 107727, 72410, 122094, 41722, 96873, 176210, 100917, 84990,
    99736, 26363, 8886, 21219, 149164, 108138, 19184, 118520, 55956, 10058, 155460, 50593, 89902,
    152404, 119871, 21149, 122849, 266773, 244610, 81303, 172208, 14389, 172356, 159690]
private theorem eq29 : m26 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [7330, 26153, 112802, 134951, 70658, 111880, 100502, 87389, 134870, 78859, 78347, 19046, 183768,
    25057, 27569, 19231, 74407, 35938, 85581, 88833, 27506, 716, 19093, 144121, 18839, 181099,
    8449, 48286, 21219, 19759, 149164, 76216, 273413, 1596, 190527, 199583, 122094, 68850, 1980,
    84990, 180319, 206406, 114565, 9908, 55956, 136396, 44085, 89902, 152404, 96873, 90795,
    146101, 244610, 172208, 81460, 231872, 120479, 163041, 225771]
private theorem eq30 : m26 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 26153, 35385, 23896, 23975, 27195, 78347, 109096, 41208, 205223, 18748, 18668, 47019,
    24368, 33191, 134950, 64077, 134863, 113475, 87389, 47421, 232899, 112802, 134870, 118297,
    88734, 45620, 68850, 27221, 105897, 74707, 204535, 35938, 176398, 76216, 206406, 257348, 1264,
    183768, 100612, 7979, 151645, 225980, 33286, 140052, 88569, 54193, 149164, 36274, 273413,
    85581, 48118, 100796, 88833, 24485, 204498, 131782, 135308, 230963, 41364, 180319, 181099,
    64535, 7926, 111208, 71559, 214273, 8333, 135318, 36360, 32862, 94714, 76267, 1411, 8060,
    7941, 26241, 35545, 68942, 8413, 189870, 85815, 1113, 110862, 214315, 48043, 47948, 134796,
    73741, 1980, 895, 111648, 8235, 131398, 7887, 41656, 190527, 21260, 172054, 101323, 69720,
    10072, 19985, 188967, 142648, 10851, 28526, 168589, 100773, 29950, 54821, 1241, 113704,
    100906, 7847, 132581, 114565, 219489, 129352, 169512, 9908, 149363, 3050, 9928, 109596, 10767,
    101334, 166333, 136396, 47100, 56008, 9488, 88962, 44179, 140208, 34232, 55336, 112224, 89902,
    95077, 204334, 65851, 56913, 28563, 92752, 216644, 219294, 113275, 145688, 102827, 86275,
    12230, 20832, 38004, 129377, 198765, 152158, 184493, 80228, 136725, 11748, 35747, 19680, 927,
    134831, 89024, 135407, 25103, 25105, 1596, 135658, 19896, 136342, 189000, 2271, 108282, 65211,
    66377, 101568, 173422, 160669, 21501, 161588, 122072, 155629, 259882, 72423, 56265, 160043,
    163890, 102720, 11007, 72446, 177032, 77551, 177288, 71202, 206291, 215129, 2475, 112111,
    190651, 165533, 12134, 200799, 102807, 44517, 220305, 222476, 12305, 20790, 56993, 120058,
    20130, 232970, 136485, 57069, 3661, 106937, 12470, 109554, 211933, 90177, 30522, 110997,
    114657, 10443, 77686, 246577, 136693, 57498, 33345, 11667, 152382, 80582, 34782, 189563,
    12871, 25696, 114885, 260843, 195910, 152428, 149769, 30666, 38213, 122915, 269950, 90795,
    146101, 151192, 150537, 254849, 149804, 217017, 146204, 227257, 132165, 137584, 265680,
    129946, 137641, 60029, 172193, 172208, 268291, 201874, 137749, 60093, 149935, 237315, 107157,
    210185, 78078, 158019, 185393, 185482, 130310, 156524, 248388, 270340, 137776, 111042, 108760,
    124093, 126914, 119090, 74280, 209178, 172406, 35100, 198949, 274942, 263685, 179411, 209224,
    171220, 263505, 198713, 62939, 255328, 17381, 17392, 287096, 164746, 141769, 95905, 242035,
    264528, 204243]
private theorem eq31 : m15 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, 1, -4) (1, 1, 0) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [35373, 78310, 18351, 23861, 7349, 63903, 35872, 27172, 68921, 7484, 127067, 100607, 100476,
    18537, 54216, 64330, 192589, 188948, 223097, 180226, 46921, 36055, 18870, 47484, 74691, 27569,
    151055, 96100, 189707, 19513, 19396, 19759, 716, 174923, 31883, 18821, 69622, 79197, 132806,
    187476, 64654, 24462, 144121, 189403, 27785, 106239, 237256, 112005, 128096, 101841, 4234,
    149753, 78552, 68985, 27351, 48331, 19365, 19380, 69286, 94658, 176961, 10654, 134758, 77313,
    127218, 55245, 218866, 184242, 189214, 112091, 122511, 152404, 168013, 149498, 136024, 175900,
    31748, 22211, 273348, 289170, 195241, 115283, 204817, 238839, 231677, 231872, 116514, 182199,
    154126, 280155, 23484, 159690, 144022, 278915]
private theorem eq32 : m31 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 3, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [73, 23940, 27212, 7349, 188, 78707, 24091, 76465, 113314, 68921, 111260, 151703, 69170, 233212,
    42814, 183963, 192589, 46921, 47484, 65425, 36055, 803, 24462, 65037, 64334, 19434, 203702,
    189359, 222195, 145044, 19047, 190405, 346, 161335, 85501, 64376, 109866, 77160, 19380, 19759,
    144276, 64654, 211405, 65519, 119352, 27785, 121975, 258126, 182564, 135992, 149753, 68985,
    140401, 19365, 109883, 1449, 140111, 132806, 134758, 2145, 189403, 127093, 135859, 181315,
    89275, 152404, 161630, 152101, 65925, 168013, 21874, 31748, 195241, 277698, 137050, 204817,
    238839, 254292, 257551, 158013, 272828, 152958, 138067, 187835, 182199, 53074, 271226, 254155,
    83098, 154126, 293625, 280155, 179553, 273398, 23843]
private theorem eq33 : m31 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, 1, -8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [7330, 180199, 35373, 18351, 23940, 78310, 7349, 35872, 27172, 73540, 111880, 29638, 160, 7462,
    127067, 192589, 74407, 100476, 18537, 18870, 188532, 223097, 265, 7484, 188948, 27569, 54706,
    19231, 180226, 18839, 46921, 25057, 716, 24463, 257380, 161335, 144121, 190405, 19513, 187476,
    151055, 4234, 149753, 78552, 64376, 27351, 77160, 944, 140111, 132806, 8762, 176961, 19887,
    89160, 10654, 134758, 77313, 127218, 106239, 44085, 169634, 169762, 152404, 161630, 31748,
    115283, 286798, 204817, 238839, 244610, 81460, 60868, 231872, 120479, 116514, 182199, 125213,
    53074, 144022, 278915, 273396]
private theorem eq34 : m31 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [181198, 7330, 180199, 23940, 18351, 73, 7349, 46500, 111880, 7462, 86, 18546, 27172, 188,
    88825, 151703, 27830, 19047, 36055, 54706, 803, 160, 188532, 161335, 76465, 113314, 190405,
    47484, 46921, 189359, 265, 64376, 140401, 19513, 135254, 25057, 944, 19759, 140111, 65425,
    187476, 145044, 3299, 69170, 20252, 26704, 19380, 934, 94658, 1449, 27364, 192614, 9462,
    127218, 169634, 181315, 92881, 50670, 258126, 168013, 182564, 38031, 161869, 164913, 244119,
    204817, 60868, 109332, 53074, 271226]
private theorem eq35 : m31 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [27166, 73, 23975, 35385, 87176, 26153, 134863, 131349, 134870, 43543, 41208, 18622, 111880,
    134943, 85501, 112802, 47395, 188, 87389, 134950, 53928, 154506, 69170, 92558, 47484, 47431,
    24091, 118273, 233212, 64077, 35938, 105866, 47421, 301, 134895, 134896, 96003, 64141, 53987,
    346, 26225, 64376, 88870, 135262, 54821, 109883, 106367, 1449, 113553, 7926, 71752, 78836,
    139963, 7979, 135052, 492, 19175, 71559, 203702, 72111, 140052, 134236, 203761, 1256, 36055,
    150336, 109142, 105934, 206027, 150405, 19358, 20267, 107736, 111648, 183768, 7910, 73741,
    1003, 135308, 128017, 144276, 135008, 54161, 183825, 43860, 73748, 135098, 19380, 65425, 7847,
    111947, 108211, 113662, 150384, 100612, 88105, 183963, 26323, 1105, 214315, 46522, 183922,
    1140, 46921, 923, 54573, 128720, 131823, 180333, 135318, 108123, 48043, 47948, 20299, 76792,
    1024, 64477, 46825, 134796, 19209, 1264, 19434, 45814, 69267, 168286, 46015, 140114, 135386,
    135407, 41658, 238618, 135418, 200369, 106650, 131888, 190580, 142648, 107829, 135634, 278205,
    144132, 41467, 28348, 190527, 135658, 135443, 9908, 27883, 45948, 135750, 169412, 48883,
    171517, 136371, 47100, 66377, 111128, 34159, 10139, 152193, 56671, 101359, 204457, 149423,
    128132, 45979, 136425, 55723, 127585, 56189, 135859, 92586, 199864, 135930, 135948, 66489,
    200956, 206291, 226765, 94387, 161630, 156432, 13022, 34621, 261065, 193560, 65925, 168013,
    155652, 50919, 93185, 50551, 135613, 94978, 1518, 220257, 133813, 3063, 156676, 135705,
    131886, 109026, 189000, 127218, 31247, 101323, 108282, 127093, 65568, 136396, 184059, 101468,
    49870, 135475, 209993, 72038, 48764, 101637, 106787, 84756, 50593, 96680, 163890, 21568,
    200728, 92881, 76374, 151989, 145177, 56859, 76597, 114273, 177032, 145653, 127250, 156768,
    161609, 184519, 215141, 250155, 100263, 37729, 188306, 193692, 96441, 95146, 145405, 44534,
    220417, 12305, 135974, 21734, 112278, 136047, 2735, 172909, 34677, 164407, 136554, 102385,
    3689, 108364, 77686, 134456, 136636, 140091, 57367, 86531, 102929, 70111, 161934, 195838,
    136233, 155396, 135568, 152158, 93145, 152356, 80582, 93858, 226737, 72317, 95378, 136316,
    135616, 44062, 172605, 72159, 136340, 189403, 3109, 189921, 48968, 200561, 27975, 199060,
    44239, 79810, 21559, 154616, 112073, 108595, 125937, 125974, 154797, 102825, 169691, 66717,
    72466, 258501, 135957, 3449, 136499, 21812, 28731, 4151, 2718, 102352, 136579, 20929, 160711,
    2806, 190306, 106281, 37378, 58228, 66870, 86457, 25447, 282461, 31769, 206939, 96989, 136204,
    41838, 21081, 37933, 95350, 41442, 80228, 4256, 136725, 11748, 175532, 166333, 128993, 155629,
    154757, 160043, 95045, 72504, 49599, 21761, 3485, 86414, 136485, 114807, 184535, 281678,
    145417, 72658, 106937, 136623, 4217, 113149, 246577, 145754, 90246, 136649, 136693, 33345,
    237272, 136761, 238678, 22307, 13163, 260843, 226559, 279551, 204740, 250230, 70164, 273664,
    201188, 190979, 254798, 201201, 22368, 154892, 268578, 154902, 149769, 87799, 133320, 286454,
    93366, 277698, 31272, 151192, 281682, 254849, 184844, 136895, 149804, 136969, 136982, 254572,
    183221, 282355, 244134, 215572, 91016, 4778, 274236, 223851, 223895, 290823, 137237, 217084,
    239864, 235970, 132144, 191307, 240303, 252590, 137340, 97645, 289212, 91059, 137395, 100206,
    152683, 278297, 137507, 286471, 165669, 252967, 46264, 137571, 137584, 270020, 81242, 123496,
    137674, 137727, 155852, 137749, 60093, 81358, 149935]
private theorem eq36c0 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [60123, 103031, 130136, 242150, 146658, 207817, 155027, 248295, 14618, 185354, 115748, 207861,
    207885, 272828, 267869, 38812, 224133, 275611, 271565, 152956, 185393, 281730, 281761, 242167,
    220970, 287417, 51398, 156496, 137776, 116187, 137882, 124093, 138067, 178759, 51758, 84401,
    187835, 191725, 124217, 246163, 138122, 119090, 283364, 261574, 281426, 61448, 271296, 279635,
    126548, 67899, 112538, 194726, 265767, 162561, 82176, 242187, 239193, 104048, 151265, 67964,
    29225, 271874, 239219, 279656, 134718, 202444, 281822, 147534, 269958, 227802, 186257, 39668,
    147606, 206155, 234478, 164987, 162739, 82313, 232180, 116807, 258936, 274879, 238334, 198612,
    231114, 202610, 16022, 204080, 191984, 187971, 198807, 138185, 138192, 232249, 124610, 138218,
    150715, 138250, 249634, 52446, 138262, 138277, 107340, 107349, 104504, 138288, 112682, 117012,
    281851, 199182, 237796, 268923, 197995, 232331, 138400, 143629, 104636, 124751, 107360,
    104640, 134739, 70433, 239353, 190372, 202694, 208897, 138620, 117211, 16699, 230502, 29337,
    138659, 40230, 23347, 209006, 16749, 273488, 158985, 124977, 138745, 131258, 23398, 82878,
    138880, 138911, 120385, 68319, 138956, 270503, 117399, 138969, 138976, 62503, 139020, 74643,
    117479, 117512, 261733, 52969, 197027, 108894, 109332, 172406, 267872, 203049, 267690, 186863,
    17122, 281879, 248745, 234828, 263219, 171800, 148474, 87002, 32578, 278569, 154222, 91684,
    253629, 139108, 264860, 17409, 179553, 43396, 245518, 107470, 53491, 139237, 270931, 139290,
    42244, 222146, 183579, 139344, 252038, 63500, 240161, 218212, 76098, 154376, 139482, 187358,
    53585, 84578, 112779, 264520, 180119, 290075, 139573, 163650, 139658, 223345, 139702, 282251]
private theorem eq36c450 : m36c0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1,
  0) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, -2) (1, 1, 0)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [23940, 24024, 111630, 105813, 45773, 78707, 87340, 27212, 24372, 68872, 42814, 109440, 139875,
    18748, 105843, 68801, 43194, 111260, 35471, 88734, 33191, 7550, 100476, 18821, 24202, 142336,
    53812, 34418, 45620, 54962, 183867, 69248, 8383, 70849, 29850, 7582, 92811, 47674, 77146,
    29950, 79218, 131398, 31367, 100858, 100687, 48170, 25042, 1042, 119330, 151665, 142353,
    108130, 36260, 131782, 1352, 26245, 141830, 27454, 43058, 135182, 24462, 142325, 77080, 74922,
    41259, 68942, 181099, 88914, 32862, 206376, 470, 135056, 127177, 54855, 94688, 24315, 64334,
    151606, 176369, 139814, 69022, 181511, 19492, 112133, 27842, 19775, 36461, 128688, 131679,
    222193, 135205, 34070, 19396, 79197, 139860, 151070, 183297, 2065, 73676, 94147, 187563,
    140613, 160471, 119967, 119758, 101257, 174942, 73557, 36360, 8622, 160882, 219489, 114761,
    206046, 65519, 214324, 142517, 181303, 112918, 145094, 189025, 142579, 184088, 142624, 195816,
    48842, 84039, 29897, 72453, 142711, 266281, 20192, 128665, 24609, 106344, 65497, 1609, 10656,
    71879, 142495, 142509, 142195, 198974, 142403, 140146, 19802, 36713, 209876, 33006, 164251,
    142616, 85896, 55336, 140069, 183367, 140681, 101987, 190598, 69444, 212442, 102047, 220401,
    56913, 12952, 152095, 119179, 12240, 49606, 56993, 21757, 142662, 21874, 108346, 131706,
    112114, 140335, 102895, 33720, 140824, 187714, 98842, 66092, 35711, 102547, 65352, 102649,
    107088, 113490, 94714, 195490, 87548, 113995, 112876, 142777, 9967, 48485, 142800, 65592,
    142550, 260707, 48707, 212395, 35559, 194936, 122072, 44242, 145615, 239836, 80338, 232679,
    94165, 25284, 96273, 11066, 249853, 112111, 165529, 168589, 151509, 177044, 177122, 187547,
    127800, 229525, 89475, 24815, 128551, 25401, 211933, 37438, 102428, 94935, 89691, 140757,
    236926, 260111, 31960, 136186, 142928, 142736, 57498, 36818, 122562, 194792, 142755, 80269,
    25696, 261102, 277224, 67337, 251275, 160152, 143036, 266167, 97480, 133888, 262173, 143081,
    143098, 254623, 93445, 219113, 196288, 81213, 277361, 137743, 178301, 146677, 115739, 285830,
    146816, 153024, 153085, 60584, 248388, 141205, 143247, 245083, 171100, 249467, 144616, 103883,
    107290, 143445, 174132, 252792, 156095, 156104, 116674, 61604, 251551, 217547, 258164, 261586,
    202537, 239250, 68026, 186296, 6354, 280058, 235149, 291739, 29245, 141402, 117077, 6863,
    199426, 126465, 204109, 126622, 126645, 153754, 253931, 193960, 250938, 117444, 17005, 262470,
    150172, 198820, 171268, 253556, 148575, 148582, 125293, 63177, 255389, 117994, 139306, 17960,
    159641, 143903, 228545, 154456, 144022, 279780, 278920, 144058, 53696, 274994]
private theorem eq37 : m36 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, -4) (1, 1, 0) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [76157, 31143, 134920, 47333, 47258, 63903, 29631, 24113, 7358, 18440, 68850, 43133, 47446,
    113317, 88713, 107691, 30303, 88754, 74682, 64117, 64083, 183677, 64224, 131580, 64948,
    134475, 87327, 70756, 144268, 144298, 43890, 1411, 448, 75005, 100419, 78811, 43719, 139930,
    94126, 118326, 18907, 64654, 19777, 106060, 85581, 140401, 142134, 26273, 24226, 85815, 1241,
    94342, 64925, 92503, 19723, 29782, 118399, 240705, 2049, 55950, 49175, 122094, 33054, 11974,
    149614, 262766, 140278, 273623, 68985, 19365, 77104, 149189, 211405, 101283, 69340, 101142,
    76874, 55986, 154722, 65253, 206616, 114230, 49990, 144332, 106439, 49303, 112005, 34518,
    69501, 155632, 11175, 128147, 145366, 182535, 84862, 145385, 25335, 90036, 46966, 38024,
    112321, 110101, 122689, 112362, 107922, 136152, 99189, 80571, 110195, 71118, 285993, 30669,
    157236, 136923, 204775, 143063, 84251, 141113, 130169, 103139, 291156, 156524, 116068, 213225,
    34860, 51675, 53173, 150977, 154262, 237016, 159417, 159439, 63414, 198223, 53532, 154480]
private theorem eq38 : m37 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -1, -8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 20 24 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [33847, 63804, 47216, 43034, 109096, 47446, 68850, 35448, 132554, 85610, 63903, 47333, 53864,
    47258, 187534, 30302, 106161, 47289, 18440, 448, 88033, 181398, 100419, 113643, 33916, 18478,
    30356, 83749, 144268, 64083, 26273, 140111, 108156, 273412, 36206, 106056, 74682, 54094,
    94737, 54942, 181646, 94342, 192595, 30029, 131580, 180450, 64925, 54504, 28314, 70918, 55950,
    134800, 140671, 161588, 122094, 87684, 56879, 21615, 56887, 149614, 2627, 80187, 100773,
    41602, 21208, 144385, 214301, 114027, 69340, 76874, 1765, 2327, 212567, 188286, 154722,
    101608, 106439, 49301, 121724, 133263, 69501, 56359, 96751, 12194, 152335, 86305, 50364,
    188642, 177060, 84863, 232688, 260820, 34715, 140357, 80571, 152382, 22250, 89766, 152832,
    155069, 291156, 121196, 185521, 153110, 51675, 153471, 291726, 280022, 291382, 105205, 186962,
    150991, 183548, 98472, 245736, 53532, 154480]
private theorem eq39 : m37 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -3, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [76157, 32, 23896, 31143, 27195, 134920, 47333, 63903, 47258, 29631, 68921, 24113, 109096, 390,
    68850, 18440, 88713, 190405, 107691, 74682, 30303, 183677, 64948, 1411, 131360, 76216, 19047,
    64083, 78811, 94655, 41364, 29782, 43708, 106060, 94126, 1980, 24226, 134831, 7947, 7887, 803,
    118399, 9488, 199595, 85581, 140401, 33286, 85815, 200082, 64654, 257348, 69340, 2271, 69720,
    10061, 33054, 11974, 135992, 118297, 68985, 142134, 181646, 19365, 1241, 44109, 28314, 140111,
    118326, 66227, 25105, 140477, 211405, 172054, 3050, 2145, 106620, 55986, 161588, 181315,
    89902, 262766, 28563, 210685, 145366, 182535, 145385, 25335, 90036, 164218, 136024, 46966,
    112321, 57069, 110101, 122689, 106959, 57646, 118492, 157236, 136923, 137142, 130169, 158013,
    155069, 156524, 290506, 274942, 150977, 237016, 47005]
private theorem eq40 : m37 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -1, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [32, 45757, 43034, 35448, 27195, 132554, 227, 7362, 85610, 47446, 68850, 73540, 76465, 88713,
    390, 78811, 109096, 18419, 46500, 47289, 19047, 190405, 7358, 19015, 181484, 131580, 1411,
    257348, 94126, 183677, 1226, 581, 192595, 36206, 30303, 1980, 96159, 140111, 64948, 43140,
    45632, 41364, 74164, 26273, 94661, 134831, 70918, 7947, 24440, 54942, 37664, 56879, 145688,
    106060, 181646, 1241, 144385, 54504, 139801, 200685, 19820, 48779, 87684, 121724, 92943,
    149614, 2627, 25335, 46081, 140278, 135992, 18478, 43708, 8413, 94342, 64925, 28314, 19759,
    210902, 25105, 172054, 238631, 65211, 1765, 55986, 9488, 134800, 1817, 3200, 140208, 161588,
    101608, 11974, 34518, 177288, 30029, 210685, 188642, 177060, 182535, 90036, 194059, 46966,
    57069, 46661, 136923, 155069, 121196, 156524, 103505, 229615, 29208, 112632, 15955, 130887,
    291726, 178922, 147664, 291382, 138339, 275818, 16495, 275335, 198019, 95604, 274942, 53074,
    293625, 150977, 234950, 105363, 98201, 291821, 165912, 154480]
private theorem eq41 : m37 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -3, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23940, 43034, 105813, 132554, 35448, 134337, 87340, 78707, 27212, 18478, 24368, 85610, 7358,
    176200, 18419, 109096, 53864, 390, 105843, 88713, 26207, 139875, 85559, 106056, 46500, 70686,
    95977, 43708, 35471, 88734, 42406, 181484, 100476, 68801, 47289, 18770, 53812, 30302, 88033,
    73540, 108205, 141822, 24202, 181398, 45620, 33916, 171447, 19015, 26373, 70849, 187534,
    96159, 140111, 151665, 36260, 100850, 131580, 71684, 83749, 139814, 135056, 127177, 8828,
    7582, 1354, 48390, 581, 74922, 48266, 183607, 151606, 192595, 92441, 181511, 54855, 188690,
    94737, 144268, 205337, 85580, 8413, 24609, 94342, 94661, 134831, 70918, 27630, 85759, 41360,
    139801, 77080, 154533, 54942, 76494, 48170, 21208, 144385, 27842, 225975, 161358, 36461,
    24440, 27675, 139856, 199997, 1631, 135205, 28314, 46834, 64334, 47531, 743, 100773, 112133,
    69248, 100895, 64925, 30857, 113695, 139930, 19330, 114763, 129085, 48900, 140550, 113374,
    181303, 145094, 189025, 135551, 33006, 96239, 140671, 37664, 48842, 56879, 149614, 30029,
    237988, 118296, 181646, 151737, 180450, 54504, 132806, 149252, 112876, 172054, 140143, 106621,
    142495, 238631, 10061, 142205, 112174, 134800, 140613, 184270, 34174, 111339, 3200, 142540,
    36713, 101257, 56173, 142624, 140208, 220279, 55336, 140069, 195816, 161588, 101608, 140681,
    190598, 56847, 87684, 212442, 121724, 145634, 33068, 65815, 12952, 96751, 201049, 165478,
    177060, 2627, 212651, 140278, 165169, 106452, 229525, 46966, 21874, 145205, 260962, 206907,
    132027, 58273, 80187, 102547, 22250, 154848, 49737, 140399, 988, 100959, 43905, 184141,
    140460, 113935, 56563, 114027, 142180, 71025, 48485, 142499, 177249, 1765, 111705, 142403,
    49088, 36967, 35559, 165451, 122072, 42470, 274635, 239836, 10910, 220481, 220399, 102720,
    150496, 109420, 102039, 220401, 20711, 215494, 50156, 50670, 56359, 56913, 28562, 50253,
    30938, 177044, 152335, 50364, 12257, 232688, 89992, 46081, 194059, 187547, 95226, 161710,
    198765, 89475, 164884, 37306, 277117, 20906, 250192, 10470, 140757, 260820, 140357, 43308,
    66049, 75255, 22050, 142736, 127296, 21104, 152382, 11698, 28286, 3882, 70944, 95374, 2944,
    133859, 201139, 129589, 277224, 67337, 13460, 175082, 222580, 90912, 227279, 283414, 250468,
    59595, 143098, 93445, 219113, 141129, 5005, 278135, 91352, 67644, 196327, 198528, 88427,
    194112, 29028, 155069, 153024, 110277, 153110, 284518, 103505, 141194, 185691, 158299, 143247,
    229615, 5909, 51675, 153416, 214631, 153471, 124267, 279465, 241570, 208517, 156104, 153639,
    279101, 279106, 251551, 237666, 202537, 197948, 68026, 186296, 291382, 247054, 280058, 141382,
    235149, 280654, 82568, 104436, 141406, 141408, 275818, 141452, 205584, 126465, 217712, 104757,
    259412, 35013, 141497, 208977, 218768, 261675, 117444, 95604, 105205, 213813, 53074, 53140,
    118988, 150991, 148574, 216331, 42749, 100077, 98201, 117994, 141674, 63570, 143903, 291666,
    154441, 278920, 53696, 154480, 180190, 141800]
private theorem eq42 : m36 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -3, -4) (1, 1, 0) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [33847, 63804, 47216, 24024, 45773, 7613, 142108, 7405, 47446, 151695, 42814, 448, 121450,
    54094, 30356, 106161, 31159, 200315, 26273, 199828, 48294, 181118, 154549, 141830, 151642,
    188803, 184088, 165437, 183367, 131782, 47086, 142134, 87411, 88914, 64412, 1042, 19396,
    88092, 127073, 119967, 212567, 188286, 24599, 80328, 122094, 106439, 25279, 160053, 152287,
    152010, 174952, 168589, 12240, 188642, 89691, 110188, 80571, 244769, 152832, 155091, 291156,
    249467, 156095, 257013, 164047, 291926, 217547, 291726, 280022, 196930, 83045, 53187, 186962,
    253604, 17960, 228545]
private theorem eq43 : m42 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -5, -8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 20 24 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [33847, 63804, 47216, 43516, 68775, 24024, 78680, 53793, 35366, 26165, 27172, 27195, 7405, 7613,
    142108, 151695, 163699, 176472, 30356, 125781, 54684, 106161, 7887, 74164, 183367, 26259,
    48294, 100971, 47980, 154549, 141830, 151642, 134508, 3085, 188803, 195517, 11104, 43628,
    74033, 47086, 142134, 36476, 64412, 19396, 7696, 8013, 135024, 188286, 80328, 206520, 25279,
    160053, 152010, 192694, 95064, 174952, 197561, 28654, 188642, 90279, 70075, 90329, 145504,
    156882, 152832, 87905, 157990, 292013, 291156, 291926, 15926, 179007, 83045, 186962, 141769,
    193223]
private theorem eq44 : m42 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-1, -7, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 20 24 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [43516, 24024, 86, 111630, 35366, 45757, 45773, 7362, 27172, 27195, 227, 18748, 47446, 76465,
    33191, 47498, 43628, 190405, 142336, 36009, 79218, 68850, 176472, 26259, 42814, 131782, 92811,
    43140, 180506, 54094, 36387, 41259, 212567, 68872, 32862, 131398, 141830, 94688, 142777,
    188803, 165437, 183367, 122529, 214, 181099, 27830, 19759, 94714, 163699, 142353, 8622,
    210902, 141877, 9488, 156398, 140146, 119967, 1817, 184374, 142616, 192694, 249853, 168589,
    28654, 12240, 188642, 182535, 140247, 90036, 24815, 156827, 119197, 89691, 41809, 65352, 4335,
    257067, 146677, 220948, 153085, 156524, 217547, 258164, 291726, 178922, 239250, 23185, 6863,
    16495, 275335, 62028, 198019, 270465, 83045, 274942, 53195, 293625, 255389]
private theorem eq45 : m42 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -5, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63804, 47216, 45439, 43516, 45757, 86, 27195, 35366, 88016, 26165, 47498, 27172, 18748, 76465,
    142108, 45773, 227, 43628, 28062, 42397, 19110, 36009, 26259, 112845, 42814, 131398, 54841,
    36387, 205768, 36204, 127195, 180506, 163699, 214, 142336, 131782, 36476, 181118, 160053,
    11104, 47086, 8335, 48294, 31495, 7696, 88092, 242708, 262526, 36345, 25105, 223419, 136328,
    1609, 3085, 188803, 156398, 141909, 188286, 80328, 206520, 89902, 192694, 77560, 168589,
    28654, 84188, 152832, 146677, 220948, 153085, 15926, 83045, 274942, 53195, 293625, 253604,
    92266]
private theorem eq46 : m42 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -7, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [181198, 32, 23896, 23940, 86, 27195, 105813, 111630, 63865, 7418, 68850, 390, 18748, 30258,
    46500, 45773, 88734, 227, 76465, 204498, 24368, 33191, 106060, 45620, 24202, 19047, 190405,
    78811, 109096, 94126, 105843, 53812, 183677, 47019, 36260, 70849, 257348, 47081, 119330,
    19015, 100858, 151703, 131782, 198871, 76216, 41364, 8413, 79218, 64948, 85758, 803, 118399,
    65037, 189359, 161335, 72120, 141822, 92811, 27830, 24315, 19761, 8622, 1980, 24226, 140111,
    1411, 111208, 19656, 48118, 181646, 88569, 84990, 110862, 64535, 32862, 76267, 100906, 131398,
    7941, 206376, 128688, 841, 139860, 118297, 1061, 1226, 181099, 144399, 113704, 8235, 19759,
    94714, 94655, 132768, 131679, 120504, 37664, 33054, 92943, 177288, 155632, 3437, 56993,
    164218, 2867, 100773, 29950, 895, 77160, 1241, 219489, 114761, 172054, 142195, 214907, 65211,
    145044, 10072, 142403, 140146, 144970, 1817, 119758, 2373, 242446, 36713, 19985, 55336, 79316,
    112224, 169634, 102675, 10851, 11974, 89853, 10991, 94167, 89902, 77551, 56879, 71202, 95073,
    190651, 50670, 29897, 168589, 2540, 30029, 145688, 86275, 12240, 98813, 108346, 161869,
    257135, 114657, 68942, 73557, 88914, 36360, 2145, 48900, 121975, 204658, 55986, 9488, 34257,
    101024, 161987, 260707, 142616, 140208, 19820, 48779, 101568, 28161, 161588, 181315, 50021,
    73794, 87684, 232679, 110014, 219269, 28511, 34518, 274526, 205246, 50169, 215129, 172884,
    204334, 3295, 28563, 197554, 152095, 12230, 210685, 182535, 89398, 177087, 258997, 182564,
    177122, 49606, 90036, 145704, 20832, 227143, 136801, 57069, 128551, 3661, 45876, 24840,
    102428, 25696, 207164, 201164, 67304, 84187, 4335, 293917, 30666, 90795, 38273, 251275,
    137142, 4812, 146677, 257559, 155069, 156524, 248388, 110311, 185676, 290506, 61493, 249827,
    29208, 78259, 193476, 238432, 88447, 104247, 178920, 239250, 147685, 284157, 6389, 6405,
    104350, 34920, 111824, 219193, 232300, 275818, 256811, 275335, 275347, 182178, 153976, 35100,
    274942, 53074, 198820, 293625, 62939, 253556, 148575, 148582, 216331, 32637, 105363, 91925]
private theorem eq47 : m36 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -1, -4) (1, 1, 0) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [31143, 18476, 27212, 113314, 109440, 68921, 68801, 78707, 31251, 87340, 54193, 200158, 33286,
    34070, 131360, 88825, 64334, 100687, 142517, 140401, 8333, 8204, 8125, 27842, 8060, 64654,
    160882, 36461, 19492, 114565, 65519, 1683, 56008, 140613, 3225, 31845, 190598, 11007, 220401,
    200799, 21757, 21874, 112321, 131698, 41597, 142134, 113688, 211405, 106620, 2271, 10767,
    3120, 142540, 71075, 212395, 199595, 75191, 163931, 80135, 57009, 20130, 89475, 112124,
    146816, 115850, 171746, 250607, 116674, 61604, 169032, 217547, 68026, 6354, 82487, 237016,
    148620, 281288]
private theorem eq48 : m47 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [132554, 18478, 188532, 27212, 47289, 265, 109440, 88713, 181484, 68801, 78707, 64489, 87340,
    18419, 73540, 88016, 19081, 27172, 87357, 30325, 70686, 180450, 8060, 262526, 192595, 74164,
    100687, 142517, 33068, 34418, 54855, 36461, 77080, 210902, 112876, 238631, 187563, 215119,
    102047, 220401, 106861, 21747, 21874, 8335, 27842, 139801, 65519, 142777, 106621, 2271, 3120,
    140613, 181303, 31827, 3200, 142540, 71075, 212395, 195816, 183367, 190598, 119179, 46081,
    229525, 89475, 46966, 112114, 156827, 33333, 46661, 261102, 277224, 257067, 115739, 121196,
    103505, 143247, 217547, 112632, 68026, 291382, 6354, 6428, 280058, 125117, 29405, 125347,
    280182]
private theorem eq49 : m47 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 20 24 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [31143, 18476, 188532, 113314, 160, 63879, 265, 85783, 101, 7462, 27221, 106008, 200158, 27172,
    18419, 18668, 8125, 45704, 118324, 1939, 142134, 94658, 34070, 8342, 8060, 131360, 88825,
    100687, 140401, 8333, 27686, 164813, 151645, 1683, 10767, 101334, 56008, 140613, 150464, 3225,
    66418, 88962, 11007, 66516, 28526, 122529, 21747, 112321, 41597, 131442, 33286, 47997, 8204,
    934, 180450, 559, 113688, 9462, 2271, 3120, 3189, 71075, 56265, 199595, 92752, 200799, 163931,
    181211, 80135, 20130, 58045, 112124, 33333, 129748, 115850, 185482, 171746, 60868, 169036,
    6428, 82487, 47181, 217646, 39982, 53252, 40581, 148620, 174682]
private theorem eq50 : m47 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [35366, 132554, 18478, 101, 188532, 160, 265, 113314, 63879, 7462, 68801, 400, 87340, 88016,
    47498, 73540, 19081, 27172, 18419, 70686, 87357, 42379, 24079, 8060, 262526, 192595, 88825,
    267265, 66516, 934, 180450, 119841, 54962, 77080, 31541, 112876, 56008, 31845, 66418, 198745,
    21874, 41597, 33286, 559, 36461, 2067, 194973, 2271, 10767, 3120, 140582, 3189, 31827, 3200,
    3225, 142540, 28428, 266376, 190598, 220401, 33060, 200799, 106861, 20130, 132672, 136069,
    46966, 33333, 46661, 215666, 277827, 277224, 94002, 240361, 185482, 143247, 168076, 6428,
    82487, 47181, 237137, 29405, 148620]
private theorem eq51 : m47 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [181198, 32, 23940, 35366, 43516, 27172, 86, 27195, 132554, 7362, 88016, 47448, 18478, 68850,
    265, 390, 87340, 204498, 134778, 70686, 227, 106056, 188532, 47498, 45773, 73540, 68899,
    76465, 181484, 139875, 47289, 190405, 78775, 46500, 18748, 108205, 7560, 18419, 64177, 205768,
    109096, 53812, 19110, 36387, 42406, 183677, 70849, 68801, 131398, 119334, 19081, 92441, 803,
    41364, 141822, 92811, 24315, 163699, 192595, 76216, 54855, 161358, 94688, 77080, 131782,
    140111, 36461, 27675, 139801, 72120, 87357, 27830, 119841, 96159, 48390, 7947, 262526, 215724,
    581, 139860, 8335, 8413, 113704, 187563, 142540, 102675, 37664, 121724, 56879, 50670, 106861,
    164218, 2867, 100773, 181646, 24226, 144385, 194017, 1352, 127195, 27842, 79197, 19759, 94714,
    30857, 72130, 112876, 112174, 9488, 215119, 36713, 28161, 112224, 10991, 11066, 177288,
    168589, 30938, 232688, 20832, 24815, 161869, 118296, 988, 131442, 181099, 180450, 181118,
    31495, 54504, 210902, 2005, 25105, 2067, 194973, 199997, 223419, 172054, 71879, 2145, 122212,
    2236, 48900, 121975, 140550, 65211, 55635, 156398, 140582, 134800, 242401, 181303, 3191,
    31827, 1817, 145094, 119758, 184374, 3200, 49088, 56173, 260707, 1897, 142616, 20081, 169634,
    161588, 181315, 206520, 42470, 145149, 102002, 205402, 150496, 219269, 25284, 192694, 204334,
    29897, 258997, 140247, 227151, 106452, 229525, 132672, 136069, 164884, 46966, 21874, 37306,
    93059, 156827, 114657, 140335, 46661, 215666, 119197, 67220, 272572, 277224, 146013, 4335,
    280993, 235710, 251275, 283414, 100189, 268884, 146677, 194112, 108724, 103264, 121196,
    220948, 153085, 60584, 153110, 156524, 103505, 143247, 141260, 229615, 241570, 241650, 15926,
    174180, 39765, 291382, 186308, 82568, 23185, 275818, 256811, 275335, 205584, 144722, 239436,
    29405, 274942, 53074, 53195, 293625, 62939, 253556, 154230, 179577, 179610]
private theorem eq52 : m36 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-3, -3, -4) (1, 1, 0) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [35448, 111630, 105813, 24368, 85610, 27212, 24079, 88033, 45620, 7358, 105843, 1980, 79218,
    64948, 33191, 94126, 76494, 94661, 32862, 131679, 68942, 48266, 189025, 11974, 95073, 78707,
    181398, 48170, 198871, 76267, 114763, 238631, 142195, 33006, 195816, 172884, 28563, 86275,
    89992, 89475, 257067, 185691, 279101, 239250, 247054, 280058, 125347]
private theorem eq53 : m52 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [180199, 35448, 32791, 105813, 142108, 85610, 27212, 24079, 31250, 42397, 45620, 7358, 134337,
    78707, 64062, 42379, 88033, 94661, 212516, 11104, 176200, 95977, 88092, 151606, 188803,
    189025, 181398, 367, 33287, 48164, 28062, 88892, 48266, 43905, 70918, 238631, 256412, 36991,
    9723, 33006, 65815, 28562, 2642, 235111, 89475, 111438, 37373, 129591, 84188, 185691, 279101,
    210427, 247054, 280058, 91655]
private theorem eq54 : m52 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-5, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [111630, 105813, 30258, 18870, 101, 24368, 160, 113314, 24079, 63879, 45616, 64062, 1980, 79218,
    64948, 23896, 78707, 42379, 33191, 64535, 559, 3120, 66418, 94126, 68942, 88825, 841, 118399,
    131679, 95073, 145374, 367, 41597, 47081, 33287, 934, 1324, 76267, 74964, 111208, 142195,
    267265, 56008, 3225, 3264, 19985, 266376, 79316, 11974, 86275, 111438, 37373, 24840, 25696,
    94002, 103127, 15718, 239250, 6428, 47181, 16544]
private theorem eq55 : m52 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [180199, 35448, 32791, 18870, 101, 160, 30258, 24079, 181398, 63879, 31250, 42397, 7358, 45616,
    85798, 88033, 26571, 841, 33191, 1980, 3120, 66418, 64062, 42379, 68942, 48027, 79218, 151606,
    95073, 11235, 113314, 64391, 33287, 48164, 94661, 48266, 43905, 76267, 74964, 36677, 267265,
    56008, 256412, 1861, 36991, 266376, 176602, 11974, 96713, 28563, 86275, 2642, 89475, 111438,
    37373, 94002, 32148, 277720, 5356, 15718, 67970, 239250, 210427, 280058]
private theorem eq56 : m52 ||| fastAccum 6555 maskTab 15 pool (5, 3, 3) (-7, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,3,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,1,-4) (1,1,0) R11.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,7,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,5,-8) (1,1,0) R11.union m4 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,3,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (5,3,3) (3,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,3,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,1,-8) (1,1,0) R11.union m9 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,1,-4) (1,1,0) R11.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 19 23 dirs19 dirs23 (5,3,3) (1,-1,-2) (1,1,0) R11.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,7,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,5,-8) (1,1,0) R11.union m16 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,3,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,1,-8) (1,1,0) R11.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,7,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,5,-8) (1,1,0) R11.union m26 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,3,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,3,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,1,-8) (1,1,0) R11.union m31 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,1,-4) (1,1,0) R11.union m15 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-1,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-3,-8) (1,1,0) R11.union m37 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-5,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-7,-8) (1,1,0) R11.union m42 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,-1,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,-3,-8) (1,1,0) R11.union m47 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-1,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 19 23 dirs19 dirs23 (5,3,3) (-5,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,-5,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (5,3,3) (-7,-7,-8) (1,1,0) R11.union m52 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 19 23 dirs19 dirs23 (5,3,3) (-3,-3,-4) (1,1,0) R11.union m36 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 19 23 dirs19 dirs23 (5,3,3) (-1,-1,-2) (1,1,0) R11.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 19 23 dirs19 dirs23 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 19 23 dirs19 dirs23 (5,3,3) (0,0,-1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo5.R11.NegZ
